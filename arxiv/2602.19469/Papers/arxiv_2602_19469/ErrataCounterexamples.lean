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

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Papers.arxiv_2602_19469.CirculantWalk
public import Papers.arxiv_2602_19469.CountSpaceWalk
public import Papers.arxiv_2602_19469.DeFinettiWalk
public import Papers.arxiv_2602_19469.KilledGreenFunction
public import Papers.arxiv_2602_19469.LimitPolynomials
public import Papers.arxiv_2602_19469.MultivariateKrawtchouk
public import Papers.arxiv_2602_19469.RealGaussianFields
public import Papers.arxiv_2602_19469.TorusAndContinuousWalk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2602_19469.GaussianFreeFields
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.Polynomial.Hermite.Real

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies

Formalizes genuine-carrier counterexamples and sharp repairs for fourteen compiled mathematical
discrepancies in Robert Griffiths and Shuhei Mano, *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*,
`arXiv:2602.19469v2` (`GaussianCircle21SPARevision.tex`), documented in
`Papers/arxiv_2602_19469/README.md`.

## Main declarations

- `pcircLiteralKernel`, `erratum1_pcirc_diag_ne_one`, `erratum1_pcirc_not_representable`:
  `pcirc` (line 239), showing that summing over $r \in \mathbb{Z}_q$
  instead of $r \in \mathbb{Z}_q^d$ fails at $q = 2, d = 2$.
- `truncOneLiteralKernel`, `truncTwoLiteralKernel`, `erratum2_truncOne_counterexample`,
  `erratum2_truncTwo_counterexample`: spectral-truncation Remark/Example ($c = 1, 2$, lines
  247–265), showing the subset-factor overcounting at $q = 2, d = 2$ (including a genuine
  stochastic $c = 1$ walk giving $3/8 \neq 1/2$).
- `erratum3_torusCharFun_neg_one`, `erratum3_mFourier_neg_one_orthogonal_nat`:
  `torusprop` (line 280), `PropB` (lines 524, 537), and `GFTorus` (lines 1372, 1379), showing
  that restricting torus frequencies to $\mathbb{N}^d$ omits the $r = -1$ character.
- `levyRateLiteralOffDiag`, `erratum4_ctstime_offDiag_mismatch`:
  `\label{ctstime}` (line 389), showing that the spurious factor $\exp(\tau \psi_r)$ inside
  $Q_{xy}$ disagrees with the Markov generator at $q = 2, d = 1$.
- `resolventKernel`, `erratum6_poissonRem_negQ_ne_resolvent`,
  `erratum6_resolvent_left_inv_q2`:
  `Remark \ref{PoissonRem}` (line 516), showing $(-Q)_{xy} \neq u^\varkappa(x,y)$ and verifying
  $(\varkappa I - Q) u^\varkappa = I$.
- `limitDensityQTwo`, `erratum8_limitDensityQTwo_fourier`, `erratum8_gftransform_doubled_density`:
  `Proposition \ref{gftransform:00}` (lines 1616–1618), showing that multiplying
  $g_{\mathfrak{m}_+}^\infty$ by an extra $\varphi(\mathfrak{m}_+; q)$ halves the Gaussian variance
  and scales the $0$-frequency integral by $1/\sqrt{\pi} \neq 1$.
- `erratum9_finallimit_counterexample`, `finallimit_exponent_identity`:
  `\label{final:88}` (lines 1776–1795), showing the exponent equals $-|z|$ rather than
  $-\frac{2q-1}{q}|z|$.
- `erratum10_nonexchangeable_counterexample`, `erratum10_exchangeable_counterexample`:
  `\label{killed:00a}` (lines 457–465), showing fiber non-constancy even under exchangeability.
- `erratum11_gn00_counterexample`:
  `\label{GN:00}` (lines 1331–1337), showing on a genuine $\Delta_2$-Dirac de Finetti
  realization that `GN:00` omits $q^{-d} = 1/4$ ($61/21 \neq 61/84$) and replaces
  $\prod_i \sum_k Y_k \theta_1^{(x_i-y_i)k}$ by $(\sum_k Y_k \theta_1^{(x_k-y_k)k})^d$ ($5/21$
  and $5/84$ vs true $3/28$).
- `erratum12_neg_pow_zero`, `mvHermiteLimit_two_even_zero`,
  `erratum12_limitG_series_not_summable`:
  `Corollary \ref{Greenlimit}` (`\label{limitG:00}`, lines 1533–1547), showing
  $d^{-(q-1)/2} p \to 0$ and pointwise series divergence.
- `erratum13_finallimit_macroscopic_zero`:
  `\label{final:88}` (lines 1772–1795), showing macroscopic count scaling gives $0$.
- `pottsRemarkLiteral`, `erratum15_potts_remark_counterexample`:
  `Remark` in `\label{Pottssection}` (lines 1849, 1854, 1856).
- `erratum16_gfclt_neg_pow_zero`, `erratum16_cov55_series_not_summable`:
  `Proposition \ref{gfclt:00}` (`\label{cov:55}`, lines 1571, 1582–1591), showing
  $d^{-(q-1)/2} \mathfrak{p} \sqrt{h_0} Q_0 \to 0$ and pointwise divergence of the covariance
  series (`cov:55`).
- `erratum_complextoreal01_cross_cov_mismatch`:
  `Proposition \ref{complextoreal:01}` (lines 1135, 1162–1177), showing
  $\mathrm{Cov}(h^+_x, h^-_y) \neq (1-\alpha) G(x, y; \alpha)$ for an asymmetric clockwise shift
  on $\mathbb{Z}_3$ while verifying the sharp repair $\mathrm{Cov}(h^-_x, h^+_y) =
  (1-\alpha) G(x, y; \alpha)$.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix ProbabilityTheory ENNReal Topology

public section

/-! ### Helper evaluations at $q = 2$ -/

private lemma rootOfUnityPow_two_apply (z : ZMod 2) :
    rootOfUnityPow 2 z = if z = 0 then 1 else -1 :=
  rootOfUnityPow_two z

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ z : ZMod 2, f z = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma sum_fin1_zmod2 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ZMod 2) → M) :
    ∑ v : Fin 1 → ZMod 2, f v = f 0 + f (fun _ ↦ 1) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) f (fun z ↦ f fun _ ↦ z)
    (fun v ↦ congrArg f (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)), sum_zmod2]
  rfl

private lemma sum_fin2_zmod2 {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ZMod 2) → M) :
    ∑ v : Fin 2 → ZMod 2, f v =
      f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv (ZMod 2)) f (fun p ↦ f ![p.1, p.2])
    (fun v ↦ congrArg f (by ext i; fin_cases i <;> rfl)),
    Fintype.sum_prod_type]
  simp only [sum_zmod2]
  abel

private lemma fin1_zmod2_cases (v : Fin 1 → ZMod 2) :
    v = 0 ∨ v = fun _ ↦ 1 := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (v 0) with h0 | h1
  · left; ext i; rw [Fin.eq_zero i]; exact h0
  · right; ext i; rw [Fin.eq_zero i]; exact h1

/-! ### Erratum 1: `pcirc` (`GaussianCircle21SPARevision.tex:239`) -/

/-- Literal formula from `GaussianCircle21SPARevision.tex:239`, which
sums over $r \in \mathbb{Z}_q$ (paired via the diagonal embedding $k \mapsto r$) rather than
$r \in \mathbb{Z}_q^d$. -/
@[expose] noncomputable def pcircLiteralKernel {q d : ℕ} [NeZero q] (ρ : ZMod q → ℂ)
    (x y : Fin d → ZMod q) : ℂ :=
  (1 / (q : ℂ) ^ d) * ∑ r : ZMod q, ρ r * rootOfUnityPow q (innerZMod (x - y) fun _ ↦ r)

theorem pcircLiteralKernel_def {q d : ℕ} [NeZero q] (ρ : ZMod q → ℂ)
    (x y : Fin d → ZMod q) :
    pcircLiteralKernel ρ x y =
      (1 / (q : ℂ) ^ d) * ∑ r : ZMod q, ρ r * rootOfUnityPow q (innerZMod (x - y) fun _ ↦ r) :=
  rfl

/-- **Erratum 1 counterexample (`pcirc`, line 239)**: at $q = 2, d = 2$ with $\rho \equiv 1$
(corresponding to the identity walk on $\mathbb{Z}_2^2$), the literal formula gives diagonal entry
$1/2$ instead of $1 = \mathrm{circulantKernel}\ (\mathrm{fun}\ \_ \mapsto 1)\ 0\ 0$. -/
theorem erratum1_pcirc_diag_ne_one :
    pcircLiteralKernel (fun _ : ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 = 1 / 2 ∧
      circulantKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 = 1 ∧
      pcircLiteralKernel (fun _ : ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 ≠
        circulantKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 := by
  have hlit : pcircLiteralKernel (fun _ : ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 = 1 / 2 := by
    rw [pcircLiteralKernel_def]
    simp only [sub_self, innerZMod_zero_left, rootOfUnityPow_zero, mul_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  have htrue : circulantKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 = 1 := by
    rw [circulantKernel_def]
    simp only [sub_self, innerZMod_zero_left, rootOfUnityPow_zero, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨hlit, htrue, ?_⟩
  rw [hlit, htrue]
  norm_num

/-- **Erratum 1 impossibility (`pcirc`, line 239)**: no function $\rho : \mathrm{ZMod}\ 2 \to
\mathbb{C}$ makes `pcircLiteralKernel ρ` equal to the identity circulant kernel on
$\mathbb{Z}_2^2$, because $(0 - (1, 1)) \cdot (r, r) = 0 \in \mathrm{ZMod}\ 2$ forces equal
values at $(0, 0)$ and $(1, 1)$. -/
theorem erratum1_pcirc_not_representable (ρ : ZMod 2 → ℂ) :
    pcircLiteralKernel ρ ≠ circulantKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) := by
  intro h
  have h00 := congrFun (congrFun h (0 : Fin 2 → ZMod 2)) 0
  have h01 := congrFun (congrFun h (0 : Fin 2 → ZMod 2)) (fun _ : Fin 2 ↦ (1 : ZMod 2))
  have heq : pcircLiteralKernel ρ (0 : Fin 2 → ZMod 2) 0 =
      pcircLiteralKernel ρ (0 : Fin 2 → ZMod 2) (fun _ : Fin 2 ↦ (1 : ZMod 2)) := by
    simp only [pcircLiteralKernel_def, sub_self, zero_sub]
    refine congrArg ((1 / (2 : ℂ) ^ 2) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hinner : innerZMod (-(fun _ : Fin 2 ↦ (1 : ZMod 2))) (fun _ : Fin 2 ↦ r) = 0 := by
      rw [innerZMod_def, Fin.sum_univ_two]
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz r with rfl | rfl <;> decide
    rw [innerZMod_zero_left, hinner]
  have hc01 : circulantKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2)
      (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 0 := by
    rw [circulantKernel_def]
    simp only [one_mul, zero_sub, innerZMod_neg_left]
    have hsum : ∑ r : Fin 2 → ZMod 2,
        rootOfUnityPow 2 (-innerZMod (fun _ : Fin 2 ↦ (1 : ZMod 2)) r) = 0 := by
      rw [sum_fin2_zmod2]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [Fin.sum_univ_two, innerZMod_def, rootOfUnityPow_two_apply, h10, h11]
    rw [hsum, mul_zero]
  rw [erratum1_pcirc_diag_ne_one.2.1] at h00
  rw [hc01, ← heq, h00] at h01
  norm_num at h01

/-! ### Erratum 2: Spectral-truncation Example (`GaussianCircle21SPARevision.tex:259, 265`) -/

/-- Literal $c = 1$ spectral truncation formula from `GaussianCircle21SPARevision.tex:259`, which
multiplies each coordinate term by $1/d$. -/
@[expose] noncomputable def truncOneLiteralKernel {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ)
    (x y : Fin d → ZMod q) : ℂ :=
  (1 / (q : ℂ) ^ d) *
    ∑ k : Fin d, (1 / (d : ℂ)) *
      ∑ z : ZMod q, ρ (Pi.single k z) * rootOfUnityPow q ((x k - y k) * z)

theorem truncOneLiteralKernel_def {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ)
    (x y : Fin d → ZMod q) :
    truncOneLiteralKernel ρ x y =
      (1 / (q : ℂ) ^ d) *
        ∑ k : Fin d, (1 / (d : ℂ)) *
          ∑ z : ZMod q, ρ (Pi.single k z) * rootOfUnityPow q ((x k - y k) * z) :=
  rfl

/-- Literal $c = 2$ spectral truncation formula from `GaussianCircle21SPARevision.tex:265`, which
sums over ordered pairs $j \ne k$ with prefactor $2 / (d(d - 1))$. -/
@[expose] noncomputable def truncTwoLiteralKernel {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ)
    (x y : Fin d → ZMod q) : ℂ :=
  (1 / (q : ℂ) ^ d) *
    ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (· ≠ j),
      (2 / ((d : ℂ) * ((d : ℂ) - 1))) *
        ∑ a : ZMod q, ∑ b : ZMod q,
          ρ (Pi.single j a + Pi.single k b) *
            rootOfUnityPow q ((x j - y j) * a + (x k - y k) * b)

theorem truncTwoLiteralKernel_def {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℂ)
    (x y : Fin d → ZMod q) :
    truncTwoLiteralKernel ρ x y =
      (1 / (q : ℂ) ^ d) *
        ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (· ≠ j),
          (2 / ((d : ℂ) * ((d : ℂ) - 1))) *
            ∑ a : ZMod q, ∑ b : ZMod q,
              ρ (Pi.single j a + Pi.single k b) *
                rootOfUnityPow q ((x j - y j) * a + (x k - y k) * b) :=
  rfl

/-- **Erratum 2a counterexample (spectral-truncation Remark/Example, $c = 1$, lines 247–262)**:
at $q = 2, d = 2, x = y = 0$ with the genuine stochastic $c = 1$ kernel $\rho_0 = 1$,
$\rho_r = 1/2$ for $|r| = 1$, and $\rho_r = 0$ for $|r| = 2$ (lazy single-coordinate walk
$p_1 = \delta_0$), the literal formula evaluates to $3/8$, whereas the true `circulantKernel ρ 0 0`
(repaired in `circulantKernel_trunc_one`) equals $1/2$. -/
theorem erratum2_truncOne_counterexample :
    let ρ : (Fin 2 → ZMod 2) → ℂ := fun r ↦
      if r = 0 then 1 else if (Finset.univ.filter fun k ↦ r k ≠ 0).card = 1 then 1 / 2 else 0
    ProbabilityTheory.IsStochasticMatrix
        (Matrix.of fun x y : Fin 2 → ZMod 2 ↦ (circulantKernel ρ x y).re) ∧
      (∀ x y, ((circulantKernel ρ x y).re : ℂ) = circulantKernel ρ x y) ∧
      truncOneLiteralKernel ρ (0 : Fin 2 → ZMod 2) 0 = 3 / 8 ∧
      circulantKernel ρ (0 : Fin 2 → ZMod 2) 0 = 1 / 2 ∧
      truncOneLiteralKernel ρ (0 : Fin 2 → ZMod 2) 0 ≠
        circulantKernel ρ (0 : Fin 2 → ZMod 2) 0 := by
  intro ρ
  let kernelReal : (Fin 2 → ZMod 2) → ℝ := fun v ↦
    (1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) * (if v 1 = 0 then 1 else -1) +
      (1 / 2 : ℝ) * (if v 0 = 0 then 1 else -1))
  have hρ00 : ρ ![0, 0] = 1 := by
    dsimp only [ρ]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by ext i; fin_cases i <;> rfl) h
  have hρ01 : ρ ![0, 1] = 1 / 2 := by
    dsimp only [ρ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrFun h 1) (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
  have hρ10 : ρ ![1, 0] = 1 / 2 := by
    dsimp only [ρ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrFun h 0) (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
  have hρ11 : ρ ![1, 1] = 0 := by
    dsimp only [ρ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrFun h 0) (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hcirc (x y : Fin 2 → ZMod 2) : circulantKernel ρ x y = (kernelReal (x - y) : ℂ) := by
    rw [circulantKernel_def, sum_fin2_zmod2, hρ00, hρ01, hρ10, hρ11,
      show innerZMod (x - y) ![0, 0] = 0 by rw [innerZMod_def, Fin.sum_univ_two]; simp,
      show innerZMod (x - y) ![0, 1] = x 1 - y 1 by
        rw [innerZMod_def, Fin.sum_univ_two]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply],
      show innerZMod (x - y) ![1, 0] = x 0 - y 0 by
        rw [innerZMod_def, Fin.sum_univ_two]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply],
      rootOfUnityPow_zero, zero_mul, add_zero]
    simp_rw [rootOfUnityPow_two_apply]
    dsimp only [kernelReal]; simp only [Pi.sub_apply]; push_cast; split_ifs <;> norm_num
  have hreal : ∀ x y, ((circulantKernel ρ x y).re : ℂ) = circulantKernel ρ x y :=
    fun x y ↦ by rw [hcirc x y, Complex.ofReal_re]
  have hstoch : ProbabilityTheory.IsStochasticMatrix
      (Matrix.of fun x y : Fin 2 → ZMod 2 ↦ (circulantKernel ρ x y).re) := by
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [Matrix.of_apply, hcirc x y, Complex.ofReal_re, kernelReal]; split_ifs <;> norm_num
    · simp_rw [Matrix.of_apply, hcirc x, Complex.ofReal_re]
      refine (Equiv.sum_comp (Equiv.subLeft x) kernelReal).trans ?_
      rw [sum_fin2_zmod2]; have h10 : (1 : ZMod 2) ≠ 0 := by decide
      dsimp only [kernelReal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, h10, ↓reduceIte]; norm_num
  have hsingle0 (k : Fin 2) : ρ (Pi.single k 0) = 1 := by
    dsimp only [ρ]; simp only [Pi.single_zero, ↓reduceIte]
  have hsingle1 (k : Fin 2) : ρ (Pi.single k 1) = 1 / 2 := by
    rcases (by revert k; decide : k = 0 ∨ k = 1) with rfl | rfl
    · rw [show Pi.single 0 (1 : ZMod 2) = ![1, 0] by ext i; fin_cases i <;> decide, hρ10]
    · rw [show Pi.single 1 (1 : ZMod 2) = ![0, 1] by ext i; fin_cases i <;> decide, hρ01]
  have hlit : truncOneLiteralKernel ρ (0 : Fin 2 → ZMod 2) 0 = 3 / 8 := by
    rw [truncOneLiteralKernel_def, Fin.sum_univ_two]
    simp only [Pi.zero_apply, sub_self, zero_mul, rootOfUnityPow_zero, mul_one, sum_zmod2,
      hsingle0, hsingle1]; norm_num
  have htrue : circulantKernel ρ (0 : Fin 2 → ZMod 2) 0 = 1 / 2 := by
    rw [hcirc 0 0]; dsimp only [kernelReal]; simp only [sub_self, Pi.zero_apply,
      ↓reduceIte]; norm_num
  refine ⟨hstoch, hreal, hlit, htrue, ?_⟩
  rw [hlit, htrue]; norm_num

/-- **Erratum 2b counterexample (spectral-truncation Example, $c = 2$, line 265)**: at
$q = 2, d = 2, x = y = 0$ with $\rho \equiv 1$, the literal ordered-pair sum evaluates to $2$,
whereas the true `circulantKernel (fun _ ↦ 1) 0 0` (repaired in `circulantKernel_trunc_two`)
equals $1$. -/
theorem erratum2_truncTwo_counterexample :
    truncTwoLiteralKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 = 2 ∧
      circulantKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 = 1 ∧
      truncTwoLiteralKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 ≠
        circulantKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 := by
  have hlit :
      truncTwoLiteralKernel (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℂ)) (0 : Fin 2 → ZMod 2) 0 = 2 := by
    rw [truncTwoLiteralKernel_def]
    simp only [Pi.zero_apply, sub_self, zero_mul, add_zero, rootOfUnityPow_zero, mul_one,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [Fin.sum_univ_two]
    have hf0 : (Finset.univ.filter (· ≠ (0 : Fin 2))).card = 1 := by decide
    have hf1 : (Finset.univ.filter (· ≠ (1 : Fin 2))).card = 1 := by decide
    simp only [hf0, hf1, Nat.cast_ofNat]
    norm_num
  refine ⟨hlit, erratum1_pcirc_diag_ne_one.2.1, ?_⟩
  rw [hlit, erratum1_pcirc_diag_ne_one.2.1]
  norm_num

/-! ### Erratum 3: $\mathbb{N}^d$ vs $\mathbb{Z}^d$ torus modes (`torusprop`, `PropB`, `GFTorus`) -/

/-- **Erratum 3a (`torusprop`, line 280; `PropB`, lines 524, 537; `GFTorus`, lines 1372, 1379)**:
for the point mass $\delta_{1/4}$ on `UnitAddTorus (Fin 1)`, the negative-frequency Fourier
character at $r = (-1)$ evaluates to $-i$. -/
theorem erratum3_torusCharFun_neg_one :
    let v : UnitAddTorus (Fin 1) := fun _ ↦ ((1 / 4 : ℝ) : UnitAddCircle)
    torusCharFun (MeasureTheory.Measure.dirac v) (fun _ : Fin 1 ↦ (-1 : ℤ)) = -Complex.I := by
  intro v
  rw [torusCharFun_def, MeasureTheory.integral_dirac]
  change UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (-1 : ℤ))
    (fun _ : Fin 1 ↦ ((1 / 4 : ℝ) : UnitAddCircle)) = -Complex.I
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_neg,
    Int.cast_one]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (-1 * ((1 / 4 : ℝ) : ℂ))) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  simp

/-- **Erratum 3b (`torusprop`, line 280; `PropB`, lines 524, 537; `GFTorus`, lines 1372, 1379)**:
the negative-frequency mode $r = (-1)$ on `UnitAddTorus (Fin 1)` is orthogonal in
$L^2(\mathbb{T}^1)$ to every nonnegative-frequency mode $r = (n)$ ($n \in \mathbb{N}$), so
restricting indices to $\mathbb{N}^d$ omits a linearly independent orthogonal eigenspace. -/
theorem erratum3_mFourier_neg_one_orthogonal_nat (n : Fin 1 → ℕ) :
    inner ℂ (UnitAddTorus.mFourierBasis (fun _ : Fin 1 ↦ (-1 : ℤ)))
      (UnitAddTorus.mFourierBasis (fun i : Fin 1 ↦ (n i : ℤ))) = 0 := by
  refine UnitAddTorus.mFourierBasis.orthonormal.inner_eq_zero ?_
  intro heq
  have h0 : (-1 : ℤ) = (n 0 : ℤ) := congrFun heq 0
  omega

/-! ### Erratum 4: `\label{ctstime}` (`GaussianCircle21SPARevision.tex:389`) -/

/-- Literal off-diagonal rate formula from Subsection `\label{ctstime}`
(`GaussianCircle21SPARevision.tex:389`), which erroneously inserts $\exp(\tau \psi_r)$ inside the
infinitesimal rate matrix $Q_{xy}$. -/
@[expose] noncomputable def levyRateLiteralOffDiag {q d : ℕ} [NeZero q] (β : (Fin d → ZMod q) → ℝ)
    (τ : ℝ) (x y : Fin d → ZMod q) : ℂ :=
  (1 / (q : ℂ) ^ d) *
    ∑ r ∈ Finset.univ.filter (· ≠ (0 : Fin d → ZMod q)),
      Complex.exp ((τ : ℂ) * ∑ v ∈ Finset.univ.filter (· ≠ (0 : Fin d → ZMod q)),
        (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) *
        rootOfUnityPow q (innerZMod (x - y) r)

theorem levyRateLiteralOffDiag_def {q d : ℕ} [NeZero q] (β : (Fin d → ZMod q) → ℝ)
    (τ : ℝ) (x y : Fin d → ZMod q) :
    levyRateLiteralOffDiag β τ x y =
      (1 / (q : ℂ) ^ d) *
        ∑ r ∈ Finset.univ.filter (· ≠ (0 : Fin d → ZMod q)),
          Complex.exp ((τ : ℂ) * ∑ v ∈ Finset.univ.filter (· ≠ (0 : Fin d → ZMod q)),
            (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) *
            rootOfUnityPow q (innerZMod (x - y) r) :=
  rfl

/-- **Erratum 4 counterexample (`ctstime`, line 389)**: at $q = 2, d = 1$, jump rate $\beta(1) = 1$,
and $\tau = 1$, the off-diagonal entry at $(0, 1)$ in `ctstime` (line 389) is $-\frac{1}{2} e^{-2}$,
whereas the true generator `levyRateMatrix` has off-diagonal entry $1$. -/
theorem erratum4_ctstime_offDiag_mismatch :
    let β : (Fin 1 → ZMod 2) → ℝ := fun v ↦ if v = 0 then 0 else 1
    let x0 : Fin 1 → ZMod 2 := 0
    let x1 : Fin 1 → ZMod 2 := fun _ ↦ 1
    levyRateLiteralOffDiag β 1 x0 x1 = -(1 / 2) * Complex.exp (-2) ∧
      (levyRateMatrix β x0 x1 : ℂ) = 1 ∧
      levyRateLiteralOffDiag β 1 x0 x1 ≠ (levyRateMatrix β x0 x1 : ℂ) := by
  intro β x0 x1
  have hne : x1 ≠ x0 := fun h ↦ by have := congrFun h 0; simp [x0, x1] at this
  have hne0 : x1 ≠ (0 : Fin 1 → ZMod 2) := hne
  have hfilt : (Finset.univ.filter (· ≠ (0 : Fin 1 → ZMod 2))) = {x1} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hv ↦ (fin1_zmod2_cases v).elim (fun h ↦ absurd h hv) id, by rintro rfl; exact hne0⟩
  have hlit : levyRateLiteralOffDiag β 1 x0 x1 = -(1 / 2) * Complex.exp (-2) := by
    rw [levyRateLiteralOffDiag_def, hfilt, Finset.sum_singleton]
    have hβ1 : (β x1 : ℂ) = 1 := by simp [β, hne0]
    have hinner1 : innerZMod x1 x1 = 1 := by rw [innerZMod_def, Fin.sum_univ_one]; rfl
    have hinner01 : innerZMod (x0 - x1) x1 = 1 := by rw [innerZMod_def, Fin.sum_univ_one]; rfl
    have hpow1 : rootOfUnityPow 2 (1 : ZMod 2) = -1 := by
      rw [rootOfUnityPow_two_apply, ite_eq_right_iff.mpr (by decide)]
    rw [Finset.sum_singleton, hβ1, hinner1, hinner01, hpow1]; norm_num
  have htrue : (levyRateMatrix β x0 x1 : ℂ) = 1 := by
    rw [levyRateMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)]
    simp [β, sub_ne_zero.mpr hne]
  refine ⟨hlit, htrue, ?_⟩
  rw [hlit, htrue]
  intro heq
  have hre' : -(1 / 2 : ℝ) * (Complex.exp (-2 : ℂ)).re = 1 := by simpa using congrArg Complex.re heq
  have hc : (Complex.exp (-2 : ℂ)).re = Real.exp (-2) := by
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hc] at hre'
  linarith [Real.exp_pos (-2)]

/-! ### Erratum 6: `PoissonRem` (`GaussianCircle21SPARevision.tex:516`) -/

/-- Spectral $\varkappa$-resolvent kernel $u^\varkappa(x, y) = \frac{1}{\varkappa q^d}
\sum_{r \in \mathbb{Z}_q^d} \big(1 + \varkappa^{-1}(1 - \rho_r)\big)^{-1}
\theta_1^{(x-y)\cdot r}$ from Remark `PoissonRem`
(`GaussianCircle21SPARevision.tex:509-512`). -/
@[expose] noncomputable def resolventKernel {q d : ℕ} [NeZero q] (κ : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) : ℂ :=
  (1 / (κ : ℂ)) * (1 / (q : ℂ) ^ d) *
    ∑ r : Fin d → ZMod q,
      (1 + (1 / (κ : ℂ)) * (1 - ρ r))⁻¹ * rootOfUnityPow q (innerZMod (x - y) r)

theorem resolventKernel_def {q d : ℕ} [NeZero q] (κ : ℝ)
    (ρ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) :
    resolventKernel κ ρ x y =
      (1 / (κ : ℂ)) * (1 / (q : ℂ) ^ d) *
        ∑ r : Fin d → ZMod q,
          (1 + (1 / (κ : ℂ)) * (1 - ρ r))⁻¹ * rootOfUnityPow q (innerZMod (x - y) r) :=
  rfl

/-- **Erratum 6 counterexample (`PoissonRem`, line 516)**: at $q = 2, d = 1$, jump rate
$\beta(1) = 1/2$, $\varkappa = 1$, and $(x, y) = (0, 1)$, the literal LHS $(-Q)_{01} = -1/2 < 0$,
whereas the spectral resolvent entry $u^1(0, 1) = 1/4 > 0$. -/
theorem erratum6_poissonRem_negQ_ne_resolvent :
    let β : (Fin 1 → ZMod 2) → ℝ := fun v ↦ if v = 0 then 0 else 1 / 2
    let ρ : (Fin 1 → ZMod 2) → ℂ := fun r ↦ if r = 0 then 1 else 0
    let x0 : Fin 1 → ZMod 2 := 0
    let x1 : Fin 1 → ZMod 2 := fun _ ↦ 1
    ((-levyRateMatrix β) x0 x1 : ℂ) = -(1 / 2) ∧
      resolventKernel 1 ρ x0 x1 = 1 / 4 ∧
      ((-levyRateMatrix β) x0 x1 : ℂ) ≠ resolventKernel 1 ρ x0 x1 := by
  intro β ρ x0 x1
  have hne : x1 ≠ x0 := by
    intro h
    have := congrFun h 0
    simp [x0, x1] at this
  have hne0 : x1 ≠ (0 : Fin 1 → ZMod 2) := hne
  have hnegQ : ((-levyRateMatrix β) x0 x1 : ℂ) = -(1 / 2) := by
    rw [Matrix.neg_apply, levyRateMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)]
    have hsub0 : x1 - x0 ≠ (0 : Fin 1 → ZMod 2) := sub_ne_zero.mpr hne
    simp [β, hsub0]
  have hres : resolventKernel 1 ρ x0 x1 = 1 / 4 := by
    rw [resolventKernel_def, sum_fin1_zmod2]
    have h0 : ρ 0 = 1 := by simp [ρ]
    have h1 : ρ (fun _ : Fin 1 ↦ (1 : ZMod 2)) = 0 := by
      change ρ x1 = 0
      simp [ρ, hne0]
    have hin0 : innerZMod (x0 - x1) 0 = 0 := innerZMod_zero_right _
    have hin1 : innerZMod (x0 - x1) (fun _ : Fin 1 ↦ (1 : ZMod 2)) = 1 := by
      rw [innerZMod_def, Fin.sum_univ_one]; rfl
    have hpow1 : rootOfUnityPow 2 (1 : ZMod 2) = -1 := by
      rw [rootOfUnityPow_two_apply, ite_eq_right_iff.mpr (by decide)]
    rw [h0, h1, hin0, hin1, rootOfUnityPow_zero, hpow1]
    norm_num
  refine ⟨hnegQ, hres, ?_⟩
  rw [hnegQ, hres]
  norm_num

/-- **Erratum 6 sharp repair (`PoissonRem`, line 516)**: $u^\varkappa$ is the resolvent matrix
$(\varkappa I - Q)^{-1}$, verified directly at $q = 2, d = 1, \varkappa = 1, \beta(1) = 1/2$. -/
theorem erratum6_resolvent_left_inv_q2 :
    let β : (Fin 1 → ZMod 2) → ℝ := fun v ↦ if v = 0 then 0 else 1 / 2
    let ρ : (Fin 1 → ZMod 2) → ℂ := fun r ↦ if r = 0 then 1 else 0
    ((1 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) -
        (levyRateMatrix β).map Complex.ofReal) * Matrix.of (resolventKernel 1 ρ) = 1 := by
  intro β ρ
  let x0 : Fin 1 → ZMod 2 := 0; let x1 : Fin 1 → ZMod 2 := fun _ ↦ 1
  have hne : x1 ≠ x0 := fun h ↦ by have := congrFun h 0; simp [x0, x1] at this
  have hne0 : x1 ≠ (0 : Fin 1 → ZMod 2) := hne
  have hfilt : (Finset.univ.filter (· ≠ (0 : Fin 1 → ZMod 2))) = {x1} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hv ↦ (fin1_zmod2_cases v).elim (fun h ↦ absurd h hv) id, by rintro rfl; exact hne0⟩
  have hQ00 : levyRateMatrix β x0 x0 = -(1 / 2) := by
    rw [levyRateMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hfilt,
      Finset.sum_singleton]
    simp [β, hne0]
  have hQ11 : levyRateMatrix β x1 x1 = -(1 / 2) := by
    rw [levyRateMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hfilt,
      Finset.sum_singleton]
    simp [β, hne0]
  have hQ01 : levyRateMatrix β x0 x1 = 1 / 2 := by
    rw [levyRateMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)]
    simp [β, sub_ne_zero.mpr hne]
  have hQ10 : levyRateMatrix β x1 x0 = 1 / 2 := by
    rw [levyRateMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    simp [β, sub_ne_zero.mpr hne.symm]
  have hres00 : resolventKernel 1 ρ x0 x0 = 3 / 4 := by
    rw [resolventKernel_def, sum_fin1_zmod2]
    simp only [sub_self, innerZMod_zero_left, rootOfUnityPow_zero, mul_one]
    have h0 : ρ 0 = 1 := by simp [ρ]
    have h1 : ρ (fun _ : Fin 1 ↦ (1 : ZMod 2)) = 0 := by change ρ x1 = 0; simp [ρ, hne0]
    rw [h0, h1]; norm_num
  have hres11 : resolventKernel 1 ρ x1 x1 = 3 / 4 := by
    rw [resolventKernel_def, sub_self]; simpa [resolventKernel_def] using hres00
  have hres10 : resolventKernel 1 ρ x1 x0 = 1 / 4 := by
    rw [resolventKernel_def, show x1 - x0 = x0 - x1 by ext i; fin_cases i; rfl,
      ← resolventKernel_def]
    exact erratum6_poissonRem_negQ_ne_resolvent.2.1
  have hres01 : resolventKernel 1 ρ x0 x1 = 1 / 4 := erratum6_poissonRem_negQ_ne_resolvent.2.1
  have hite01 : (if x0 = x1 then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.mpr (absurd · hne.symm)
  have hite10 : (if x1 = x0 then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.mpr (absurd · hne)
  dsimp only [x0, x1] at hQ00 hQ11 hQ01 hQ10 hres00 hres11 hres01 hres10 hite01 hite10
  ext a b; rw [Matrix.mul_apply, sum_fin1_zmod2]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply]
  rcases fin1_zmod2_cases a with rfl | rfl <;> rcases fin1_zmod2_cases b with rfl | rfl <;>
    simp only [↓reduceIte, hite01, hite10, hQ00, hQ11, hQ01, hQ10, hres00, hres11, hres01,
      hres10] <;>
    norm_num

/-! ### Erratum 8: `gftransform:00` (`GaussianCircle21SPARevision.tex:1616-1618`) -/

/-- The 1D ($q = 2$) asymptotic count density $\varphi(m; 2) = \sqrt{2/\pi}\, e^{-2m^2}$ from
`GaussianCircle21SPARevision.tex:1415-1417`. -/
@[expose] noncomputable def limitDensityQTwo (m : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.exp (-2 * m ^ 2)

theorem limitDensityQTwo_def (m : ℝ) :
    limitDensityQTwo m = Real.sqrt (2 / Real.pi) * Real.exp (-2 * m ^ 2) :=
  rfl

/-- **Erratum 8a (true single-density Fourier transform matching
`GaussianCircle21SPARevision.tex:1648-1650`)**: integrating $e^{i\omega m} \varphi(m; 2)$
against a single copy of $\varphi(m; 2)$ gives $\exp(-\omega^2 / 8)$. -/
theorem erratum8_limitDensityQTwo_fourier (ω : ℝ) :
    (∫ m : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (m : ℂ)) * (limitDensityQTwo m : ℂ)) =
      Complex.exp (-((ω : ℂ) ^ 2) / 8) := by
  have hcast (m : ℝ) :
      Complex.exp (Complex.I * (ω : ℂ) * (m : ℂ)) * (limitDensityQTwo m : ℂ) =
        (Real.sqrt (2 / Real.pi) : ℂ) *
          (Complex.exp (Complex.I * (ω : ℂ) * (m : ℂ)) * Complex.exp (-(2 : ℂ) * (m : ℂ) ^ 2)) := by
    rw [limitDensityQTwo_def]; push_cast; ring
  simp_rw [hcast]
  rw [MeasureTheory.integral_const_mul,
    fourierIntegral_gaussian (b := (2 : ℂ)) (t := (ω : ℂ)) (by norm_num)]
  have hcpow : ((Real.pi : ℂ) / 2) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / 2) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have hpref : (Real.sqrt (2 / Real.pi) : ℂ) * ((Real.pi : ℂ) / 2) ^ (1 / 2 : ℂ) = 1 := by
    rw [hcpow]
    have hreal : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
    exact_mod_cast hreal
  rw [← mul_assoc, hpref, one_mul]; congr 1; ring

/-- **Erratum 8b counterexample (`gftransform:00`, lines 1616–1618)**: multiplying by an extra
$\varphi(m; 2)$ inside the Fourier transform gives $\frac{1}{\sqrt{\pi}} \exp(-\omega^2 / 16)$,
which at $\omega = 0$ evaluates to $\frac{1}{\sqrt{\pi}} \neq 1$. -/
theorem erratum8_gftransform_doubled_density :
    (∫ m : ℝ, Complex.exp (Complex.I * (0 : ℂ) * (m : ℂ)) *
        (limitDensityQTwo m : ℂ) ^ 2) = 1 / (Real.sqrt Real.pi : ℂ) ∧
      (∫ m : ℝ, Complex.exp (Complex.I * (0 : ℂ) * (m : ℂ)) *
        (limitDensityQTwo m : ℂ) ^ 2) ≠
      (∫ m : ℝ, Complex.exp (Complex.I * (0 : ℂ) * (m : ℂ)) *
        (limitDensityQTwo m : ℂ)) := by
  have hcast : ∀ m : ℝ,
      Complex.exp (Complex.I * (0 : ℂ) * (m : ℂ)) * (limitDensityQTwo m : ℂ) ^ 2 =
        ((2 / Real.pi : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (0 : ℂ) * (m : ℂ)) * Complex.exp (-(4 : ℂ) * (m : ℂ) ^ 2)) := by
    intro m
    have hsq : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
    have hexp : Real.exp (-2 * m ^ 2) ^ 2 = Real.exp (-4 * m ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hreal : (limitDensityQTwo m) ^ 2 = (2 / Real.pi) * Real.exp (-4 * m ^ 2) := by
      rw [limitDensityQTwo_def, mul_pow, hsq, hexp]
    have hc : (limitDensityQTwo m : ℂ) ^ 2 = ((2 / Real.pi : ℝ) : ℂ) *
        Complex.exp (-(4 : ℂ) * (m : ℂ) ^ 2) := by
      exact_mod_cast hreal
    rw [hc]
    ring
  have hval : (∫ m : ℝ, Complex.exp (Complex.I * (0 : ℂ) * (m : ℂ)) *
      (limitDensityQTwo m : ℂ) ^ 2) = 1 / (Real.sqrt Real.pi : ℂ) := by
    simp_rw [hcast]
    rw [MeasureTheory.integral_const_mul,
      fourierIntegral_gaussian (b := (4 : ℂ)) (t := (0 : ℂ)) (by norm_num)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Complex.exp_zero, mul_one]
    have hcpow : ((Real.pi : ℂ) / 4) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / 4) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    have h4 : Real.sqrt (Real.pi / 4) = Real.sqrt Real.pi / 2 := by
      rw [Real.sqrt_div (le_of_lt Real.pi_pos),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hcpow, h4]
    push_cast
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
    have hsq_pi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (le_of_lt Real.pi_pos)
    calc ((2 : ℂ) / (Real.pi : ℂ)) * ((Real.sqrt Real.pi : ℂ) / 2)
        = (Real.sqrt Real.pi : ℂ) / (Real.pi : ℂ) := by ring
      _ = (Real.sqrt Real.pi : ℂ) / ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
          rw [hsq_pi]
      _ = 1 / (Real.sqrt Real.pi : ℂ) := by field_simp [hsqrt_ne]
  refine ⟨hval, ?_⟩
  have hsingle0 := erratum8_limitDensityQTwo_fourier 0
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Complex.exp_zero] at hsingle0
  rw [hval, hsingle0]
  intro heq
  have h1 : (Real.sqrt Real.pi : ℂ) = 1 := by
    have hne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
    field_simp [hne] at heq
    exact heq.symm
  have hreal : Real.sqrt Real.pi = 1 := Complex.ofReal_injective h1
  have hpi : Real.pi = 1 := by
    calc Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
          (Real.mul_self_sqrt (le_of_lt Real.pi_pos)).symm
      _ = 1 * 1 := by rw [hreal]
      _ = 1 := mul_one 1
  linarith [Real.pi_gt_three]

/-! ### Erratum 9: `\label{final:88}` (`GaussianCircle21SPARevision.tex:1776-1795`) -/

/-- **Erratum 9 counterexample (`final:88`, lines 1776–1795)**: at $q = 2$ and $z[1] = 1$,
$\frac{1}{2}(-|z| + z[1]\theta_1^1) = -1$, whereas the literal expression
$-\frac{2q - 1}{q}|z|$ from lines 1778, 1789, 1795 evaluates to $-3/2 \neq -1$. -/
theorem erratum9_finallimit_counterexample :
    let z : {j : ZMod 2 // j ≠ 0} → ℂ := fun _ ↦ 1
    let absZ : ℂ := ∑ j : {j : ZMod 2 // j ≠ 0}, z j
    (1 / (2 : ℂ)) *
        ∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod 2)),
          (-absZ + ∑ j : {j : ZMod 2 // j ≠ 0}, z j * rootOfUnityPow 2 (k * j.1)) = -1 ∧
      -((2 * (2 : ℂ) - 1) / 2) * absZ = -(3 / 2) ∧
      (1 / (2 : ℂ)) *
          ∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod 2)),
            (-absZ + ∑ j : {j : ZMod 2 // j ≠ 0}, z j * rootOfUnityPow 2 (k * j.1)) ≠
        -((2 * (2 : ℂ) - 1) / 2) * absZ := by
  intro z absZ
  have hfilt : Finset.univ.filter (· ≠ (0 : ZMod 2)) = {(1 : ZMod 2)} := by decide
  have hsub : (Finset.univ : Finset {j : ZMod 2 // j ≠ 0}) = {⟨1, by decide⟩} := by decide
  have habsZ : absZ = 1 := by simp [absZ, z, hsub]
  have hpow1 : rootOfUnityPow 2 (1 : ZMod 2) = -1 := by
    rw [rootOfUnityPow_two_apply, ite_eq_right_iff.mpr (by decide)]
  have hlhs : (1 / (2 : ℂ)) *
      ∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod 2)),
        (-absZ + ∑ j : {j : ZMod 2 // j ≠ 0}, z j * rootOfUnityPow 2 (k * j.1)) = -1 := by
    rw [hfilt, Finset.sum_singleton, hsub, Finset.sum_singleton, habsZ]
    simp only [z, one_mul]
    rw [hpow1]
    norm_num
  have hrhs : -((2 * (2 : ℂ) - 1) / 2) * absZ = -(3 / 2) := by
    rw [habsZ]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- **Erratum 9 sharp repair (`final:88`, `GaussianCircle21SPARevision.tex:1776-1795`)**: for
every $q \ge 2$ and every $z : \{j : \mathrm{ZMod}\ q // j \ne 0\} \to \mathbb{C}$,
$$\frac{1}{q} \sum_{k=1}^{q-1} \Big(-|z| + \sum_{j=1}^{q-1} z[j]\theta_k^j\Big) = -|z|.$$ -/
theorem finallimit_exponent_identity (q : ℕ) [NeZero q] (hq : 1 < q)
    (z : {j : ZMod q // j ≠ 0} → ℂ) :
    (1 / (q : ℂ)) *
      ∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod q)),
        (-(∑ j : {j : ZMod q // j ≠ 0}, z j) +
          ∑ j : {j : ZMod q // j ≠ 0}, z j * rootOfUnityPow q (k * j.1)) =
      -(∑ j : {j : ZMod q // j ≠ 0}, z j) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hfilt_card : (Finset.univ.filter (· ≠ (0 : ZMod q))).card = q - 1 := by
    have herase : Finset.univ.filter (· ≠ (0 : ZMod q)) = Finset.univ.erase (0 : ZMod q) := by
      ext k; simp [Finset.mem_erase, Finset.mem_filter]
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hsum_k : ∀ j : {j : ZMod q // j ≠ 0},
      ∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod q)), rootOfUnityPow q (k * j.1) = -1 := by
    intro j
    have hfull : ∑ k : ZMod q, rootOfUnityPow q (k * j.1) = 0 := by
      have hcomm : ∀ k : ZMod q, rootOfUnityPow q (k * j.1) = rootOfUnityPow q (j.1 * k) :=
        fun k ↦ by rw [mul_comm]
      simp_rw [hcomm, sum_rootOfUnityPow_mul_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h j.2]
    have hsplit : ∑ k : ZMod q, rootOfUnityPow q (k * j.1) =
        rootOfUnityPow q ((0 : ZMod q) * j.1) +
          ∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod q)), rootOfUnityPow q (k * j.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod q)) (· = 0)]
      have hf0 : Finset.univ.filter (· = (0 : ZMod q)) = {(0 : ZMod q)} := by
        ext k; simp
      rw [hf0, Finset.sum_singleton]
    rw [hsplit, zero_mul, rootOfUnityPow_zero] at hfull
    linear_combination hfull
  rw [Finset.sum_add_distrib, Finset.sum_const, hfilt_card, nsmul_eq_mul, Finset.sum_comm]
  have hinner : ∑ j : {j : ZMod q // j ≠ 0},
      ∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod q)), z j * rootOfUnityPow q (k * j.1) =
      -(∑ j : {j : ZMod q // j ≠ 0}, z j) := by
    simp_rw [← Finset.mul_sum, hsum_k, mul_neg_one, Finset.sum_neg_distrib]
  rw [hinner]
  have hqsub : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.cast_sub (Nat.le_of_lt hq)]
    norm_num
  rw [hqsub]
  field_simp [hq0]
  ring

private lemma rootOfUnityPow_two_one : rootOfUnityPow 2 (1 : ZMod 2) = -1 := by
  rw [rootOfUnityPow_two_apply, ite_eq_right_iff.mpr (by decide)]
private lemma prod_zmod2 {M : Type*} [CommMonoid M] (f : ZMod 2 → M) :
    ∏ z : ZMod 2, f z = f 0 * f 1 := by
  rw [(by decide : (Finset.univ : Finset (ZMod 2)) = {0, 1}), Finset.prod_pair (by decide)]
private lemma counts_01_eq_10 :
    counts (![0, 1] : Fin 2 → ZMod 2) = counts (![1, 0] : Fin 2 → ZMod 2) := by
  rw [← show (![0, 1] : Fin 2 → ZMod 2) ∘ Equiv.swap 0 1 = ![1, 0] by ext i; fin_cases i <;> rfl,
    counts_comp_equiv]
private lemma innerZMod_fin2_zmod2 (u v : Fin 2 → ZMod 2) :
    innerZMod u v = u 0 * v 0 + u 1 * v 1 := by rw [innerZMod_def, Fin.sum_univ_two]
private lemma zmod2_nz_eq (k : {k : ZMod 2 // k ≠ 0}) : k = ⟨1, by decide⟩ :=
  Subtype.ext (by revert k; decide)
private lemma sum_zmod2_nz {M : Type*} [AddCommMonoid M] (f : {k : ZMod 2 // k ≠ 0} → M) :
    ∑ k, f k = f ⟨1, by decide⟩ := Fintype.sum_eq_single _ fun k hk ↦ absurd (zmod2_nz_eq k) hk
private lemma prod_zmod2_nz {M : Type*} [CommMonoid M] (f : {k : ZMod 2 // k ≠ 0} → M) :
    ∏ k, f k = f ⟨1, by decide⟩ := Fintype.prod_eq_single _ fun k hk ↦ absurd (zmod2_nz_eq k) hk

/-! ### Erratum 10: `killed:00a` (`GaussianCircle21SPARevision.tex:457-465`) -/

/-- **Erratum 10a (`killed:00a`, non-exchangeable failure)**: at $q = 2, d = 2, \alpha = 1/2$
with non-exchangeable $\rho_r = (-1)^{r_0}$, the states `![0, 1]` and `![1, 0]` share the same
count vector, yet `killedGreenSpectral (1/2) ρ ![0, 0]` takes distinct values $0 \neq 1/3$. -/
theorem erratum10_nonexchangeable_counterexample :
    let ρ : (Fin 2 → ZMod 2) → ℂ := fun r ↦ rootOfUnityPow 2 (r 0)
    counts (![0, 1] : Fin 2 → ZMod 2) = counts (![1, 0] : Fin 2 → ZMod 2) ∧
      killedGreenSpectral (1 / 2) ρ ![0, 0] ![0, 1] = 0 ∧
      killedGreenSpectral (1 / 2) ρ ![0, 0] ![1, 0] = 1 / 3 ∧
      killedGreenSpectral (1 / 2) ρ ![0, 0] ![0, 1] ≠
        killedGreenSpectral (1 / 2) ρ ![0, 0] ![1, 0] := by
  intro ρ
  have h01 : killedGreenSpectral (1 / 2) ρ ![0, 0] ![0, 1] = 0 := by
    rw [killedGreenSpectral_def, show (![0, 0] : Fin 2 → ZMod 2) - ![0, 1] = ![0, 1] by decide,
      sum_fin2_zmod2]; simp [ρ, innerZMod_fin2_zmod2, rootOfUnityPow_two_one]
  have h10 : killedGreenSpectral (1 / 2) ρ ![0, 0] ![1, 0] = 1 / 3 := by
    rw [killedGreenSpectral_def, show (![0, 0] : Fin 2 → ZMod 2) - ![1, 0] = ![1, 0] by decide,
      sum_fin2_zmod2]; simp [ρ, innerZMod_fin2_zmod2, rootOfUnityPow_two_one]; norm_num
  exact ⟨counts_01_eq_10, h01, h10, by rw [h01, h10]; norm_num⟩

/-- **Erratum 10b (`killed:00a`, fiber non-constancy under exchangeability,
`GaussianCircle21SPARevision.tex:457-465`)**: even for an exchangeable step distribution `p` at
$q = 2, d = 2, \alpha = 1/2$, `killedGreenSpectral` is not constant on `counts` fibers
($7/12 \neq 1/12$), so `killed:00a` requires fiber averaging. -/
theorem erratum10_exchangeable_counterexample :
    let p : (Fin 2 → ZMod 2) → ℝ := fun v ↦ if v = ![1, 0] ∨ v = ![0, 1] then 1 / 2 else 0
    IsExchangeableProbDist 2 2 p ∧
      counts (![0, 1] : Fin 2 → ZMod 2) = counts (![1, 0] : Fin 2 → ZMod 2) ∧
      killedGreenSpectral (1 / 2) (charFuncZMod p) ![0, 1] ![0, 1] = 7 / 12 ∧
      killedGreenSpectral (1 / 2) (charFuncZMod p) ![0, 1] ![1, 0] = 1 / 12 ∧
      killedGreenSpectral (1 / 2) (charFuncZMod p) ![0, 1] ![0, 1] ≠
        killedGreenSpectral (1 / 2) (charFuncZMod p) ![0, 1] ![1, 0] := by
  intro p
  have hp00 : p ![0, 0] = 0 := ite_eq_right_iff.mpr (by decide)
  have hp01 : p ![0, 1] = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h
  have hp10 : p ![1, 0] = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
  have hp11 : p ![1, 1] = 0 := ite_eq_right_iff.mpr (by decide)
  have hc (w : Fin 2 → ZMod 2) :
      charFuncZMod p w = (rootOfUnityPow 2 (w 0) + rootOfUnityPow 2 (w 1)) / 2 := by
    rw [charFuncZMod_def, sum_fin2_zmod2, hp00, hp01, hp10, hp11]
    simp [innerZMod_fin2_zmod2]; ring
  have hsame : killedGreenSpectral (1 / 2) (charFuncZMod p) ![0, 1] ![0, 1] = 7 / 12 := by
    rw [killedGreenSpectral_def, sum_fin2_zmod2]
    simp [hc, innerZMod_zero_left, rootOfUnityPow_two_one]; norm_num
  have hdiff : killedGreenSpectral (1 / 2) (charFuncZMod p) ![0, 1] ![1, 0] = 1 / 12 := by
    rw [killedGreenSpectral_def, show (![0, 1] : Fin 2 → ZMod 2) - ![1, 0] = ![1, 1] by decide,
      sum_fin2_zmod2]
    simp [hc, innerZMod_fin2_zmod2, show (1 : ZMod 2) + 1 = 0 by decide,
      rootOfUnityPow_two_one]; norm_num
  refine ⟨?_, counts_01_eq_10, hsame, hdiff, by rw [hsame, hdiff]; norm_num⟩
  rw [isExchangeableProbDist_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨⟨fun v ↦ by dsimp only [p]; split_ifs <;> norm_num,
    by rw [sum_fin2_zmod2, hp00, hp01, hp10, hp11]; norm_num⟩, fun σ v ↦ ?_⟩
  rcases (by revert σ; decide : σ = 1 ∨ σ = Equiv.swap 0 1) with rfl | rfl
  · simp
  · have hsw (a b : ZMod 2) : (v ∘ Equiv.swap 0 1 = ![a, b]) ↔ v = ![b, a] := by
      constructor <;> intro h <;> ext i <;> fin_cases i <;>
        first | exact congrFun h 1 | exact congrFun h 0
    simp only [p, hsw, or_comm]

/-! ### Erratum 11: `GN:00` (`GaussianCircle21SPARevision.tex:1331-1337`) -/

section
attribute [local instance] stdSimplexMeasurableSpace stdSimplexBorelSpace

/-- **Erratum 11 counterexample (`GN:00`, lines 1331–1337)**: on the canonical de Finetti
realization `killedGreenSpectral_deFinetti_realization` for the single-atom measure
$\mu = \delta_{p_0}$ on $\Delta_2$ with $p_0 = (3/4, 1/4)$ ($q = 2, d = 2, \alpha = 1/2$, so
$\kappa_l = (1/2)^{l_1}$), literal `GN:00` omits $q^{-d} = 1/4$ ($61/21 \neq 61/84$ at
$x = y = 0$) and replaces $\prod_i \sum_k Y_k \theta_1^{(x_i-y_i)k}$ by
$(\sum_k Y_k \theta_1^{(x_k-y_k)k})^2$ ($5/21$ and $5/84$ vs true $3/28$ at $x = (1,0), y = 0$). -/
theorem erratum11_gn00_counterexample :
    let p0 : Convexity.StdSimplex ℝ (ZMod 2) :=
      { weights := Finsupp.equivFunOnFinite.symm fun j : ZMod 2 ↦ if j = 0 then 3 / 4 else 1 / 4
        nonneg := fun j ↦ by
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
          split_ifs <;> norm_num
        total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), sum_zmod2]; norm_num }
    let μ : MeasureTheory.Measure (Convexity.StdSimplex ℝ (ZMod 2)) :=
      MeasureTheory.Measure.dirac p0
    let ΩY := Σ t : ℕ, (Fin t → Convexity.StdSimplex ℝ (ZMod 2))
    let PY : MeasureTheory.Measure ΩY := MeasureTheory.Measure.sum fun t : ℕ ↦
      (ENNReal.ofReal ((1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ t) •
          (MeasureTheory.Measure.pi fun _ : Fin t ↦ μ)).map
        (@Sigma.mk ℕ (fun t ↦ Fin t → Convexity.StdSimplex ℝ (ZMod 2)) t)
    let Y : ΩY → ZMod 2 → ℂ := fun ω k ↦ meanPointProd 2 ω.1 ω.2 k
    MeasureTheory.IsProbabilityMeasure μ ∧
      MeasureTheory.IsProbabilityMeasure PY ∧ (∀ ω, Y ω 0 = 1) ∧
      (∀ r : Fin 2 → ZMod 2,
        (1 + (((1 / 2 : ℝ) / (1 - 1 / 2) : ℝ) : ℂ) *
            (1 - deFinettiKappa 2 μ (nonzeroCounts r)))⁻¹ =
          ∫ ω, ∏ k : {k : ZMod 2 // k ≠ 0}, (Y ω k.1) ^ (nonzeroCounts r k) ∂PY) ∧
      killedGreenSpectral (1 / 2)
        (fun r : Fin 2 → ZMod 2 ↦ deFinettiKappa 2 μ (nonzeroCounts r))
        (0 : Fin 2 → ZMod 2) 0 = 61 / 84 ∧
      (∫ ω, (∑ k : ZMod 2, Y ω k * rootOfUnityPow 2 0) ^ 2 ∂PY) = 61 / 21 ∧
      (∫ ω, (∑ k : ZMod 2, Y ω k * rootOfUnityPow 2 0) ^ 2 ∂PY) ≠ 61 / 84 ∧
      killedGreenSpectral (1 / 2)
        (fun r : Fin 2 → ZMod 2 ↦ deFinettiKappa 2 μ (nonzeroCounts r)) ![1, 0] 0 = 3 / 28 ∧
      (∫ ω, (∑ k : ZMod 2,
          Y ω k * rootOfUnityPow 2 ((![1, 0] : Fin 2 → ZMod 2) ⟨k.val, ZMod.val_lt k⟩)) ^ 2
        ∂PY) = 5 / 21 ∧
      (∫ ω, (∑ k : ZMod 2,
          Y ω k * rootOfUnityPow 2 ((![1, 0] : Fin 2 → ZMod 2) ⟨k.val, ZMod.val_lt k⟩)) ^ 2
        ∂PY) ≠ 3 / 28 ∧
      (1 / (4 : ℂ)) * (∫ ω, (∑ k : ZMod 2,
          Y ω k * rootOfUnityPow 2 ((![1, 0] : Fin 2 → ZMod 2) ⟨k.val, ZMod.val_lt k⟩)) ^ 2
        ∂PY) = 5 / 84 ∧
      (1 / (4 : ℂ)) * (∫ ω, (∑ k : ZMod 2,
          Y ω k * rootOfUnityPow 2 ((![1, 0] : Fin 2 → ZMod 2) ⟨k.val, ZMod.val_lt k⟩)) ^ 2
        ∂PY) ≠ 3 / 28 := by
  intro p0 μ ΩY PY Y
  have hμ : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨by rw [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply]⟩
  have ⟨hPY, hY0, hY_mom⟩ :=
    killedGreenSpectral_deFinetti_realization 2 2 μ (α := 1 / 2) (by norm_num) (by norm_num)
  have hκ_val (l : {k : ZMod 2 // k ≠ 0} → ℕ) :
      deFinettiKappa 2 μ l = (1 / 2 : ℂ) ^ (l ⟨1, by decide⟩) := by
    have hcont : Continuous (fun p : Convexity.StdSimplex ℝ (ZMod 2) ↦
        ((1 - 2 * p.weights 1 : ℝ) : ℂ) ^ (l ⟨1, by decide⟩)) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul
        ((continuous_apply (1 : ZMod 2)).comp
          (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (ZMod 2)).continuous)))).pow _
    rw [deFinettiKappa_two, MeasureTheory.integral_dirac' _ p0 hcont.stronglyMeasurable]
    have hp1 : p0.weights 1 = 1 / 4 := by dsimp only [p0]; simp [show (1 : ZMod 2) ≠ 0 by decide]
    rw [hp1]; push_cast; norm_num
  have hnc00 : nonzeroCounts (![0, 0] : Fin 2 → ZMod 2) ⟨1, by decide⟩ = 0 := by
    rw [nonzeroCounts_def]; decide
  have hnc01 : nonzeroCounts (![0, 1] : Fin 2 → ZMod 2) ⟨1, by decide⟩ = 1 := by
    rw [nonzeroCounts_def]; decide
  have hnc10 : nonzeroCounts (![1, 0] : Fin 2 → ZMod 2) ⟨1, by decide⟩ = 1 := by
    rw [nonzeroCounts_def]; decide
  have hnc11 : nonzeroCounts (![1, 1] : Fin 2 → ZMod 2) ⟨1, by decide⟩ = 2 := by
    rw [nonzeroCounts_def]; decide
  have hGS00 : killedGreenSpectral (1 / 2)
      (fun r : Fin 2 → ZMod 2 ↦ deFinettiKappa 2 μ (nonzeroCounts r))
      (0 : Fin 2 → ZMod 2) 0 = 61 / 84 := by
    rw [killedGreenSpectral_def, sum_fin2_zmod2]
    simp only [sub_self, innerZMod_zero_left, rootOfUnityPow_zero, mul_one, hκ_val,
      hnc00, hnc01, hnc10, hnc11]; norm_num
  have hGS10 : killedGreenSpectral (1 / 2)
      (fun r : Fin 2 → ZMod 2 ↦ deFinettiKappa 2 μ (nonzeroCounts r)) ![1, 0] 0 = 3 / 28 := by
    rw [killedGreenSpectral_def, sum_fin2_zmod2,
      show innerZMod ((![1, 0] : Fin 2 → ZMod 2) - 0) ![0, 0] = 0 by
        rw [innerZMod_def, Fin.sum_univ_two]; decide,
      show innerZMod ((![1, 0] : Fin 2 → ZMod 2) - 0) ![0, 1] = 0 by
        rw [innerZMod_def, Fin.sum_univ_two]; decide,
      show innerZMod ((![1, 0] : Fin 2 → ZMod 2) - 0) ![1, 0] = 1 by
        rw [innerZMod_def, Fin.sum_univ_two]; decide,
      show innerZMod ((![1, 0] : Fin 2 → ZMod 2) - 0) ![1, 1] = 1 by
        rw [innerZMod_def, Fin.sum_univ_two]; decide]
    simp only [rootOfUnityPow_zero, rootOfUnityPow_two_one, mul_one, mul_neg, hκ_val,
      hnc00, hnc01, hnc10, hnc11]; norm_num
  have hI0 : (∫ _ω : ΩY, (1 : ℂ) ∂PY) = 1 := by simp
  have hI1 : (∫ ω : ΩY, Y ω 1 ∂PY) = 2 / 3 := by
    have h1 := (hY_mom ![1, 0]).symm
    simp_rw [prod_zmod2_nz, hnc10, pow_one] at h1
    change (∫ ω : ΩY, Y ω 1 ∂PY) = _ at h1; rw [h1, hκ_val, hnc10]; norm_num
  have hI2 : (∫ ω : ΩY, (Y ω 1) ^ 2 ∂PY) = 4 / 7 := by
    have h2 := (hY_mom ![1, 1]).symm
    simp_rw [prod_zmod2_nz, hnc11] at h2
    change (∫ ω : ΩY, (Y ω 1) ^ 2 ∂PY) = _ at h2; rw [h2, hκ_val, hnc11]; norm_num
  have hint0 : MeasureTheory.Integrable (fun _ : ΩY ↦ (1 : ℂ)) PY :=
    MeasureTheory.integrable_const 1
  have hint1 : MeasureTheory.Integrable (fun ω : ΩY ↦ Y ω 1) PY := by
    by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hI1; norm_num at hI1
  have hint2 : MeasureTheory.Integrable (fun ω : ΩY ↦ (Y ω 1) ^ 2) PY := by
    by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hI2; norm_num at hI2
  have hadd (f g : ΩY → ℂ) (hf : MeasureTheory.Integrable f PY)
      (hg : MeasureTheory.Integrable g PY) :
      (∫ ω, f ω + g ω ∂PY) = (∫ ω, f ω ∂PY) + ∫ ω, g ω ∂PY := MeasureTheory.integral_add hf hg
  have hsub (f g : ΩY → ℂ) (hf : MeasureTheory.Integrable f PY)
      (hg : MeasureTheory.Integrable g PY) :
      (∫ ω, f ω - g ω ∂PY) = (∫ ω, f ω ∂PY) - ∫ ω, g ω ∂PY := MeasureTheory.integral_sub hf hg
  have hlit00 : (∫ ω, (∑ k : ZMod 2, Y ω k * rootOfUnityPow 2 0) ^ 2 ∂PY) = 61 / 21 := by
    have heq (ω : ΩY) : (∑ k : ZMod 2, Y ω k * rootOfUnityPow 2 0) ^ 2 =
        (1 : ℂ) + 2 * Y ω 1 + (Y ω 1) ^ 2 := by
      have h0 : Y ω 0 = 1 := hY0 ω
      rw [sum_zmod2, rootOfUnityPow_zero, mul_one, mul_one, h0]; ring
    simp_rw [heq]
    rw [hadd (fun ω ↦ (1 : ℂ) + 2 * Y ω 1) (fun ω ↦ (Y ω 1) ^ 2)
        (hint0.add (hint1.const_mul 2)) hint2,
      hadd (fun _ ↦ (1 : ℂ)) (fun ω ↦ 2 * Y ω 1) hint0 (hint1.const_mul 2),
      MeasureTheory.integral_const_mul, hI0, hI1, hI2]; norm_num
  have hlit10 : (∫ ω, (∑ k : ZMod 2, Y ω k *
      rootOfUnityPow 2 ((![1, 0] : Fin 2 → ZMod 2) ⟨k.val, ZMod.val_lt k⟩)) ^ 2 ∂PY) = 5 / 21 := by
    have heq (ω : ΩY) : (∑ k : ZMod 2, Y ω k *
          rootOfUnityPow 2 ((![1, 0] : Fin 2 → ZMod 2) ⟨k.val, ZMod.val_lt k⟩)) ^ 2 =
        (Y ω 1) ^ 2 - 2 * Y ω 1 + 1 := by
      have h0 : Y ω 0 = 1 := hY0 ω
      rw [sum_zmod2, show (⟨(0 : ZMod 2).val, ZMod.val_lt 0⟩ : Fin 2) = 0 from rfl,
        show (⟨(1 : ZMod 2).val, ZMod.val_lt 1⟩ : Fin 2) = 1 from rfl,
        show (![1, 0] : Fin 2 → ZMod 2) 0 = 1 from rfl,
        show (![1, 0] : Fin 2 → ZMod 2) 1 = 0 from rfl,
        rootOfUnityPow_two_one, rootOfUnityPow_zero, h0]; ring
    simp_rw [heq]
    rw [hadd (fun ω ↦ (Y ω 1) ^ 2 - 2 * Y ω 1) (fun _ ↦ (1 : ℂ))
        (hint2.sub (hint1.const_mul 2)) hint0,
      hsub (fun ω ↦ (Y ω 1) ^ 2) (fun ω ↦ 2 * Y ω 1) hint2 (hint1.const_mul 2),
      MeasureTheory.integral_const_mul, hI0, hI1, hI2]; norm_num
  refine ⟨hμ, hPY, hY0, hY_mom, hGS00, hlit00, ?_, hGS10, hlit10, ?_, ?_, ?_⟩
  · rw [hlit00]; norm_num
  · rw [hlit10]; norm_num
  · rw [hlit10]; norm_num
  · rw [hlit10]; norm_num

end

/-! ### Erratum 12: `Greenlimit` (`GaussianCircle21SPARevision.tex:1533-1547`) -/

/-- **Erratum 12a (`Greenlimit`, line 1547, negative exponent)**: for $q = 2$ and balanced counts
$m_d = (d - \lfloor d/2 \rfloor, \lfloor d/2 \rfloor)$, literal $d^{-(q-1)/2} p(m_d; d) \to 0$,
whereas true local CLT scaling $d^{+(q-1)/2} p(m_d; d) \to \varphi(0; 2) > 0$. -/
theorem erratum12_neg_pow_zero :
    let mSeq : ℕ → ZMod 2 → ℕ := fun d j ↦ if j = 0 then d - d / 2 else d / 2
    Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(((2 : ℝ) - 1) / 2)) *
        uniformMultinomialProb 2 d (mSeq d)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (((2 : ℝ) - 1) / 2) *
        uniformMultinomialProb 2 d (mSeq d)) Filter.atTop (𝓝 (limitDensity 2 0)) ∧
      0 < limitDensity 2 0 := by
  intro mSeq
  have hmSeq (d : ℕ) : ∑ j : ZMod 2, mSeq d j = d := by
    rw [sum_zmod2]; simp only [mSeq, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]; omega
  have hmLim (j : ZMod 2) :
      Filter.Tendsto (fun d : ℕ ↦ ((mSeq d j : ℝ) - (d : ℝ) / 2) / Real.sqrt d)
        Filter.atTop (𝓝 0) := by
    have hbd (d : ℕ) : |(mSeq d j : ℝ) - (d : ℝ) / 2| ≤ 1 := by
      have hm : 2 * mSeq d j ≤ d + 1 ∧ d ≤ 2 * mSeq d j + 1 := by
        rcases (by revert j; decide : j = 0 ∨ j = 1) with rfl | rfl <;>
          simp only [mSeq, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide] <;> omega
      rw [abs_le]; constructor <;> linarith [show (2 : ℝ) * mSeq d j ≤ d + 1 from
        by exact_mod_cast hm.1, show (d : ℝ) ≤ 2 * mSeq d j + 1 from by exact_mod_cast hm.2]
    have hU : Filter.Tendsto (fun d : ℕ ↦ (1 : ℝ) / Real.sqrt d) Filter.atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr' (Filter.eventually_ge_atTop 1 |>.mono fun d _ ↦ by
          simp [one_div, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg d)])
    refine squeeze_zero_norm' (Filter.eventually_ge_atTop 1 |>.mono fun d _ ↦ ?_) hU
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg d)]
    exact div_le_div_of_nonneg_right (hbd d) (Real.sqrt_nonneg d)
  refine ⟨by simpa [show -(((2 : ℝ) - 1) / 2) = -((2 : ℝ) - 1) / 2 by ring] using
      tendsto_neg_pow_uniformMultinomialProb_zero (q := 2) (le_refl 2) mSeq 0 hmSeq hmLim,
    tendsto_uniformMultinomialProb_localCLT (q := 2) mSeq 0 hmSeq hmLim,
    limitDensity_pos 2 _⟩

private lemma hermite_aeval_zero_odd (j : ℕ) :
    Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * j + 1)) = 0 := by
  have h := Polynomial.hermite_aeval_neg (2 * j + 1) (0 : ℝ)
  rw [neg_zero, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h; linarith

private lemma hermite_aeval_zero_even (i : ℕ) :
    Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * i)) =
      (-1 : ℝ) ^ i * ((2 * i).factorial : ℝ) / ((2 : ℝ) ^ i * (i.factorial : ℝ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, Polynomial.hermite_add_two, map_sub, map_mul,
        map_nsmul, Polynomial.aeval_X, zero_mul, zero_sub, nsmul_eq_mul, ih,
        Nat.factorial_succ (2 * i + 1), Nat.factorial_succ (2 * i), Nat.factorial_succ i,
        pow_succ (-1 : ℝ) i, pow_succ (2 : ℝ) i]; push_cast
      field_simp [pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))]; ring

private lemma hermiteChebyshev_two_zero_even (i : ℕ) :
    hermiteChebyshev 2 (2 * i) 0 / ((2 * i).factorial : ℝ) =
      (-1 : ℝ) ^ i / ((4 : ℝ) ^ i * (i.factorial : ℝ)) := by
  rw [hermiteChebyshev_def, mul_zero, TauCeti.eval_hermiteℝ, hermite_aeval_zero_even,
    show -((2 * i : ℕ) : ℝ) / 2 = -((i : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast,
    show (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i by rw [← mul_pow]; norm_num]
  push_cast at *; field_simp [pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * i))]

private lemma mvKrawtchouk_two_lead {n : ℕ} (a : ZMod 2 → ℕ) (ha : a 0 + a 1 = n) :
    mvKrawtchouk 2 (fun _ ↦ n) a = (-1 : ℂ) ^ (a 1) := by
  have h := prod_linear_eq_sum_mvKrawtchouk a (fun _ ↦ 1)
  have hlhs : ∏ j : ZMod 2, (∑ k : {k : ZMod 2 // k ≠ 0},
      (1 : ℂ) * rootOfUnityPow 2 (k.1 * j)) ^ (a j) = (-1 : ℂ) ^ (a 1) := by
    rw [prod_zmod2]; simp [sum_zmod2_nz, rootOfUnityPow_two_one]
  have hrhs : ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset {k : ZMod 2 // k ≠ 0}) n,
      mvKrawtchouk 2 l a * ∏ k : {k : ZMod 2 // k ≠ 0}, (1 : ℂ) ^ (l k) =
      mvKrawtchouk 2 (fun _ ↦ n) a := by
    rw [Finset.sum_eq_single (fun _ ↦ n) (fun l hl hne ↦ absurd (by
        ext k; rw [zmod2_nz_eq k]
        simpa [sum_zmod2_nz] using (mem_piAntidiag_univ_iff l n).mp hl) hne)
      (fun hn ↦ absurd ((mem_piAntidiag_univ_iff (fun _ ↦ n) n).mpr (sum_zmod2_nz _)) hn)]; simp
  rw [hlhs, sum_zmod2, ha, hrhs] at h; exact h.symm

/-- Exact value of the $q = 2$ limit polynomial `mvHermiteLimit 2 (fun _ ↦ 2 * k) 0` at the
origin: $(-1)^k / (2^k k!)$. -/
theorem mvHermiteLimit_two_even_zero (k : ℕ) :
    mvHermiteLimit 2 (fun _ ↦ 2 * k) 0 = (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * (k.factorial : ℂ)) := by
  rw [mvHermiteLimit_eq_dual, sum_zmod2_nz]; simp only [Pi.zero_apply]
  have ha_sum (a : ZMod 2 → ℕ) (ha : a ∈ Finset.piAntidiag Finset.univ (2 * k)) :
      a 0 + a 1 = 2 * k := by simpa [sum_zmod2] using (mem_piAntidiag_univ_iff a (2 * k)).mp ha
  have hterm (a : ZMod 2 → ℕ) (ha : a ∈ Finset.piAntidiag Finset.univ (2 * k)) :
      (∏ j : ZMod 2, (hermiteChebyshev 2 (a j) 0 : ℂ) / ((a j).factorial : ℂ)) *
          mvKrawtchouk 2 (fun _ ↦ 2 * k) a =
        if a 0 % 2 = 0 then (-1 : ℂ) ^ k / ((4 : ℂ) ^ k * ((a 0 / 2).factorial : ℂ) *
          ((k - a 0 / 2).factorial : ℂ)) else 0 := by
    have hsum := ha_sum a ha
    rw [prod_zmod2, mvKrawtchouk_two_lead a hsum]; split_ifs with heven
    · have ⟨ha0, ha1, hk⟩ : a 0 = 2 * (a 0 / 2) ∧ a 1 = 2 * (k - a 0 / 2) ∧
          a 0 / 2 + (k - a 0 / 2) = k := by omega
      conv_lhs => rw [ha0, ha1]
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, hermiteChebyshev_two_zero_even]
      push_cast; rw [show (-1 : ℂ) ^ (2 * (k - a 0 / 2)) = 1 by rw [pow_mul]; norm_num, mul_one,
        div_mul_div_comm, ← pow_add, hk, mul_mul_mul_comm, ← pow_add, hk, mul_assoc]
    · rw [show a 0 = 2 * (a 0 / 2) + 1 by omega, hermiteChebyshev_def, mul_zero,
        TauCeti.eval_hermiteℝ, hermite_aeval_zero_odd]; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hbij : ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (ZMod 2)) (2 * k)).filter
        (fun a ↦ a 0 % 2 = 0), (-1 : ℂ) ^ k / ((4 : ℂ) ^ k * ((a 0 / 2).factorial : ℂ) *
        ((k - a 0 / 2).factorial : ℂ)) = ∑ i ∈ Finset.range (k + 1),
      ((-1 : ℂ) ^ k / ((4 : ℂ) ^ k * (k.factorial : ℂ))) * ((k.choose i : ℕ) : ℂ) := by
    refine Finset.sum_bij (fun a _ ↦ a 0 / 2)
      (fun a ha ↦ Finset.mem_range.mpr (by have := ha_sum a (Finset.mem_filter.mp ha).1; omega))
      (fun a₁ ha₁ a₂ ha₂ hdiv ↦ by
        have := ha_sum a₁ (Finset.mem_filter.mp ha₁).1
        have := ha_sum a₂ (Finset.mem_filter.mp ha₂).1
        have := (Finset.mem_filter.mp ha₁).2; have := (Finset.mem_filter.mp ha₂).2
        ext j; rcases (by revert j; decide : j = 0 ∨ j = 1) with rfl | rfl <;> omega)
      (fun i hi ↦ ⟨fun j ↦ if j = 0 then 2 * i else 2 * (k - i), Finset.mem_filter.mpr
        ⟨(mem_piAntidiag_univ_iff _ _).mpr (by
          rw [sum_zmod2]; simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
          have := Finset.mem_range.mp hi; omega), by simp⟩, by simp⟩) fun a ha ↦ ?_
    have hik : a 0 / 2 ≤ k := by have := ha_sum a (Finset.mem_filter.mp ha).1; omega
    rw [← (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik :
      ((k.choose (a 0 / 2) : ℂ) * ((a 0 / 2).factorial : ℂ) * ((k - a 0 / 2).factorial : ℂ)) =
        (k.factorial : ℂ))]
    field_simp [pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0), Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero (a 0 / 2)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne']
  rw [hbij, ← Finset.mul_sum, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ)) = (2 : ℂ) ^ k
      from by exact_mod_cast Nat.sum_range_choose k,
    show (4 : ℂ) ^ k = (2 : ℂ) ^ k * (2 : ℂ) ^ k by rw [← mul_pow]; norm_num]
  field_simp [pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- **Erratum 12b (`Greenlimit`,
`GaussianCircle21SPARevision.tex:1533-1539`)**: at $q = 2, \alpha = 0, \mathfrak{m} = \mathfrak{n}
= 0$, the even terms $(2k)! \|Q_{2k}(0; \infty)\|^2 = \binom{2k}{k} 4^{-k} \ge (2k + 1)^{-1}$ are
not summable (`¬ Summable`), showing `limitG:00` diverges pointwise. -/
theorem erratum12_limitG_series_not_summable :
    (∀ k : ℕ, ((2 * k).factorial : ℝ) * ‖mvHermiteLimit 2 (fun _ ↦ 2 * k) 0‖ ^ 2 =
        ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k) ∧
      ¬ Summable (fun k : ℕ ↦ ((2 * k).factorial : ℝ) *
        ‖mvHermiteLimit 2 (fun _ ↦ 2 * k) 0‖ ^ 2) := by
  have hterm (k : ℕ) : ((2 * k).factorial : ℝ) * ‖mvHermiteLimit 2 (fun _ ↦ 2 * k) 0‖ ^ 2 =
      ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k := by
    rw [mvHermiteLimit_two_even_zero, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul,
      norm_pow, Complex.norm_ofNat, Complex.norm_natCast, div_pow, one_pow, mul_pow, ← pow_mul,
      show (2 : ℝ) ^ (k * 2) = (4 : ℝ) ^ k by rw [mul_comm, pow_mul]; norm_num,
      ← show (((2 * k).choose k : ℝ) * (k.factorial : ℝ) ^ 2) = ((2 * k).factorial : ℝ) by
        have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        rw [show 2 * k - k = k by omega, mul_assoc, ← sq] at h; exact_mod_cast h]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      (by positivity : (4 : ℝ) ^ k ≠ 0)]
  refine ⟨hterm, ?_⟩; simp_rw [hterm]; intro hsum
  have hle (k : ℕ) : (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹ ≤ ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k := by
    have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hreal : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by exact_mod_cast
      (by simpa [Nat.centralBinom_eq_two_mul_choose] using
        Nat.four_pow_le_two_mul_add_one_mul_centralBinom k : 4 ^ k ≤ (2 * k + 1) * _)
    refine le_trans ?_ (show ((2 * (k : ℝ) + 1)⁻¹ : ℝ) ≤ ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k
      by rw [inv_eq_one_div, div_le_div_iff₀ hpos (by positivity : (0 : ℝ) < 4 ^ k)]; linarith)
    rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, one_mul,
      div_le_div_iff₀ (by positivity) hpos]; linarith
  exact ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).not.mpr
    Real.not_summable_natCast_inv) (by simpa [Nat.cast_add, Nat.cast_one] using
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum).mul_left 2)

/-! ### Erratum 13: `\label{final:88}` scaling (`GaussianCircle21SPARevision.tex:1772-1795`) -/

private lemma nat_multinomial_zmod2 (m : ZMod 2 → ℕ) :
    Nat.multinomial Finset.univ m = (m 0 + m 1).choose (m 0) := by
  have hspec := Nat.multinomial_spec Finset.univ m; rw [sum_zmod2, prod_zmod2] at hspec
  have hch := Nat.choose_mul_factorial_mul_factorial (show m 0 ≤ m 0 + m 1 by omega)
  have hfac : 0 < (m 0).factorial * (m 1).factorial := by positivity
  rw [Nat.add_sub_cancel_left] at hch
  nlinarith [mul_assoc (Nat.multinomial Finset.univ m) (m 0).factorial (m 1).factorial]

private lemma mvKrawtchouk_two_balanced (k : ℕ) :
    mvKrawtchouk 2 (fun _ ↦ 2 * k) (fun _ ↦ 2 * k) =
      (-1 : ℂ) ^ k * ((2 * k).choose k : ℂ) := by
  let k₁ : {k : ZMod 2 // k ≠ 0} := ⟨1, by decide⟩
  let x : MvPolynomial {k : ZMod 2 // k ≠ 0} ℂ := MvPolynomial.X k₁
  have hgen : krawtchoukGenFun 2 (fun _ ↦ 2 * k) = (1 - x ^ 2) ^ (2 * k) := by
    rw [krawtchoukGenFun_def, prod_zmod2]; simp_rw [sum_zmod2_nz, mul_zero, mul_one,
      rootOfUnityPow_zero, rootOfUnityPow_two_one, map_one, map_neg, map_one, mul_one,
      mul_neg_one, ← sub_eq_add_neg, ← mul_pow]; congr 1; ring
  have hpow : (1 - x ^ 2) ^ (2 * k) = ∑ i ∈ Finset.range (2 * k + 1),
      MvPolynomial.monomial (Finsupp.single k₁ (2 * i))
        ((-1 : ℂ) ^ i * ((2 * k).choose i : ℂ)) := by
    rw [sub_eq_add_neg, add_comm 1, add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, ← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_1,
      ← map_neg, ← map_pow, MvPolynomial.X_pow_eq_monomial, mul_right_comm, ← MvPolynomial.C_mul,
      MvPolynomial.C_mul_monomial, mul_one]
  have hf_eq : (Finsupp.equivFunOnFinite.symm (fun _ ↦ 2 * k) : {k : ZMod 2 // k ≠ 0} →₀ ℕ) =
      Finsupp.single k₁ (2 * k) := by ext j; rw [zmod2_nz_eq j]; simp [k₁]
  rw [mvKrawtchouk_def, hgen, hpow, hf_eq, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]; rw [Finset.sum_eq_single k (fun i _ hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (by have := DFunLike.congr_fun h k₁; simp at this; omega)
      hi) (fun hk ↦ absurd (Finset.mem_range.mpr (by omega)) hk)]; simp

/-- **Erratum 13 (`final:88`, `GaussianCircle21SPARevision.tex:1772-1795`, macroscopic count
scaling)**: for $q = 2, d = 4k$ and the exchangeable distribution uniform on vectors with $2k$
zeros and $2k$ ones (so $V^{(d)}[1]/d = 1/2$), the exact grouped eigenvalue at $l = d/2$ is
$(-1)^k \binom{2k}{k}/\binom{4k}{2k} \to 0 \ne e^{-1/2}$. -/
theorem erratum13_finallimit_macroscopic_zero :
    let pSeq (k : ℕ) : (Fin (4 * k) → ZMod 2) → ℝ := fun v ↦
      if counts v = (fun _ ↦ 2 * k) then ((Nat.choose (4 * k) (2 * k) : ℝ))⁻¹ else 0
    (∀ k : ℕ, IsExchangeableProbDist 2 (4 * k) (pSeq k)) ∧
      (∀ k : ℕ, groupedEigenval (pSeq k) (fun _ ↦ 2 * k) =
        (-1 : ℂ) ^ k * ((2 * k).choose k : ℂ) / ((4 * k).choose (2 * k) : ℂ)) ∧
      Filter.Tendsto (fun k : ℕ ↦ groupedEigenval (pSeq k) (fun _ ↦ 2 * k))
        Filter.atTop (𝓝 0) ∧
      (0 : ℂ) ≠ Complex.exp (-((1 / 2 : ℝ) : ℂ)) := by
  intro pSeq
  have hsum_m (k : ℕ) : ∑ _j : ZMod 2, (2 * k : ℕ) = 4 * k := by rw [sum_zmod2]; omega
  have hmn (k : ℕ) : Nat.multinomial Finset.univ (fun _ : ZMod 2 ↦ 2 * k) =
      (4 * k).choose (2 * k) := by rw [nat_multinomial_zmod2, show 2 * k + 2 * k = 4 * k by omega]
  have heval (k : ℕ) : groupedEigenval (pSeq k) (fun _ ↦ 2 * k) =
      (-1 : ℂ) ^ k * ((2 * k).choose k : ℂ) / ((4 * k).choose (2 * k) : ℂ) := by
    have hl : ∑ j : {j : ZMod 2 // j ≠ 0}, (fun _ ↦ 2 * k) j ≤ 4 * k := by
      rw [sum_zmod2_nz]; omega
    rw [groupedEigenval_def]; simp only [hl, ↓reduceDIte, charFuncZMod_def]
    simp_rw [pSeq, apply_ite Complex.ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.mul_sum]
    have hfib := sum_fiber_counts_rootOfUnityPow (canonicalIndexVec 2 (4 * k) (fun _ ↦ 2 * k) hl)
      (hsum_m k)
    rw [nonzeroCounts_canonicalIndexVec, hmn] at hfib
    have hscale : ((4 * k).choose (2 * k) : ℂ) *
        (mvKrawtchoukScale 2 (4 * k) (fun _ ↦ 2 * k) : ℂ) = 1 := by
      have hi := mvKrawtchoukScale_inv_eq_multinomial (q := 2) (d := 4 * k) hl
      rw [show extendZero (4 * k) (fun _ ↦ 2 * k) = fun _ : ZMod 2 ↦ 2 * k by
        ext j; rcases (by revert j; decide : j = 0 ∨ j = 1) with rfl | rfl
        · rw [extendZero_zero, sum_zmod2_nz]; omega
        · rw [extendZero_of_ne_zero _ _ (by decide)], hmn] at hi
      rw [← (by exact_mod_cast hi : (mvKrawtchoukScale 2 (4 * k) (fun _ ↦ 2 * k) : ℂ)⁻¹ =
        ((4 * k).choose (2 * k) : ℂ)), inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr (mvKrawtchoukScale_ne_zero _ _ _))]
    rw [hfib, mvKrawtchouk_two_balanced, hscale, one_mul, div_eq_mul_inv]; ring
  refine ⟨fun k ↦ ?_, heval, ?_, (Complex.exp_ne_zero _).symm⟩
  · rw [isExchangeableProbDist_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨⟨fun v ↦ by dsimp only [pSeq]; split_ifs <;> positivity, ?_⟩,
      fun σ v ↦ by simp only [pSeq, counts_comp_equiv]⟩
    simp only [pSeq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      card_fiber_counts (hsum_m k), hmn, mul_zero, add_zero]
    exact mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.choose_pos (by omega)).ne')
  · refine squeeze_zero_norm (fun k ↦ ?_) (by
      simpa only [mul_zero] using Filter.Tendsto.const_mul (5 : ℝ)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)))
    rw [heval k, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
    have ha_le : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
      exact_mod_cast (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.centralBinom_le_four_pow k)
    have hb_ge : (16 : ℝ) ^ k ≤ (4 * (k : ℝ) + 1) * ((4 * k).choose (2 * k) : ℝ) := by
      have hnat := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2 * k)
      rw [Nat.centralBinom_eq_two_mul_choose, pow_mul, show 4 ^ 2 = 16 by norm_num,
        show 2 * (2 * k) = 4 * k by omega] at hnat; exact_mod_cast hnat
    have hk_le : 4 * (k : ℝ) + 1 ≤ 5 * (2 : ℝ) ^ k := by
      linarith [show (k : ℝ) ≤ (2 : ℝ) ^ k from by exact_mod_cast Nat.lt_two_pow_self.le,
        show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * (k : ℝ) + 1)
    calc (4 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ)
        ≤ (5 * (2 : ℝ) ^ k) * (4 : ℝ) ^ k :=
          mul_le_mul hk_le ha_le (by positivity) (by positivity)
      _ = 5 * (2⁻¹ : ℝ) ^ k * (16 : ℝ) ^ k := by rw [mul_assoc, show (2 : ℝ) ^ k * (4 : ℝ) ^ k =
          (2⁻¹ : ℝ) ^ k * (16 : ℝ) ^ k by rw [← mul_pow, ← mul_pow]; norm_num]; ring
      _ ≤ (4 * (k : ℝ) + 1) * (5 * (2⁻¹ : ℝ) ^ k * ((4 * k).choose (2 * k) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hb_ge (by positivity : (0 : ℝ) ≤ 5 * (2⁻¹ : ℝ) ^ k)
          linarith

/-! ### Erratum 15: `Pottssection` Remark (`GaussianCircle21SPARevision.tex:1849, 1854, 1856`) -/

/-- Literal 9-term expansion written in the `Pottssection` Remark
(`GaussianCircle21SPARevision.tex:1849-1855`), containing the `+ J_{02}` sign error and the
duplicate $(\theta_1^{y_2})^2 (\theta_1^{y_2})^2$ final monomial. -/
noncomputable def pottsRemarkLiteral (J : ZMod 3 → ZMod 3 → ℂ) (y : Fin 2 → ZMod 3) : ℂ :=
  let θ₁ := rootOfUnityPow 3 (y 0); let θ₂ := rootOfUnityPow 3 (y 1);
  -(J 0 0) - J 0 1 * θ₂ + J 0 2 * θ₂ ^ 2 - J 1 0 * θ₁ - J 1 1 * θ₁ * θ₂ -
    J 1 2 * θ₁ * θ₂ ^ 2 - J 2 0 * θ₁ ^ 2 - J 2 1 * θ₁ ^ 2 * θ₂ - J 2 2 * θ₂ ^ 2 * θ₂ ^ 2
theorem pottsRemarkLiteral_def (J : ZMod 3 → ZMod 3 → ℂ) (y : Fin 2 → ZMod 3) :
    pottsRemarkLiteral J y =
      let θ₁ := rootOfUnityPow 3 (y 0); let θ₂ := rootOfUnityPow 3 (y 1);
      -(J 0 0) - J 0 1 * θ₂ + J 0 2 * θ₂ ^ 2 - J 1 0 * θ₁ - J 1 1 * θ₁ * θ₂ -
        J 1 2 * θ₁ * θ₂ ^ 2 - J 2 0 * θ₁ ^ 2 - J 2 1 * θ₁ ^ 2 * θ₂ -
        J 2 2 * θ₂ ^ 2 * θ₂ ^ 2 := (rfl)

/-- **Erratum 15 counterexample (`Pottssection` Remark, lines 1849, 1854, 1856)**:
exhibits (1) the `+ J_{02}` sign mismatch at $y = (1, 1)$, (2) the $(\theta_1^{y_2})^4$ vs
$(\theta_1^{y_1})^2 (\theta_1^{y_2})^2$ mismatch at $y = (1, 2)$, and (3) `rootOfUnity 3 ≠ -1`. -/
theorem erratum15_potts_remark_counterexample :
    let J02 : ZMod 3 → ZMod 3 → ℂ := fun r₀ r₁ ↦ if r₀ = 0 ∧ r₁ = 2 then 1 else 0
    let J22 : ZMod 3 → ZMod 3 → ℂ := fun r₀ r₁ ↦ if r₀ = 2 ∧ r₁ = 2 then 1 else 0
    let trueSum : (ZMod 3 → ZMod 3 → ℂ) → (Fin 2 → ZMod 3) → ℂ := fun J y ↦
      -∑ r₀ : ZMod 3, ∑ r₁ : ZMod 3, J r₀ r₁ * rootOfUnityPow 3 (innerZMod y ![r₀, r₁])
    pottsRemarkLiteral J02 ![1, 1] ≠ trueSum J02 ![1, 1] ∧
      pottsRemarkLiteral J22 ![1, 2] ≠ trueSum J22 ![1, 2] ∧
      rootOfUnity 3 ≠ -1 := by
  intro J02 J22 trueSum
  have ⟨h02, h12⟩ : (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 := by decide
  have hsum_pt (a b : ZMod 3) (y : Fin 2 → ZMod 3) : trueSum (fun r₀ r₁ ↦ if r₀ = a ∧ r₁ = b
      then 1 else 0) y = -rootOfUnityPow 3 (innerZMod y ![a, b]) := by
    dsimp only [trueSum]
    rw [Finset.sum_eq_single a (fun r _ hr ↦ by simp [hr]) (by simp),
      Finset.sum_eq_single b (fun s _ hs ↦ by simp [hs]) (by simp)]; simp
  refine ⟨?_, ?_, fun h ↦ by have h3 := rootOfUnity_pow_eq_one 3; rw [h] at h3; norm_num at h3⟩
  · rw [pottsRemarkLiteral_def, hsum_pt 0 2 ![1, 1]]; dsimp only
    rw [show (![1, 1] : Fin 2 → ZMod 3) 0 = 1 from rfl, show (![1, 1] : Fin 2 → ZMod 3) 1 = 1 from
      rfl, rootOfUnityPow_one (by norm_num : 1 < 3), show innerZMod (![1, 1] : Fin 2 → ZMod 3)
        ![0, 2] = 2 by rw [innerZMod_def]; decide,
      rootOfUnityPow_def, show ((2 : ZMod 3).val) = 2 by decide]
    simp only [J02, h02, h12, h02.symm, show (1 : ZMod 3) ≠ 0 by decide, and_self, ↓reduceIte,
      and_false, false_and, zero_mul, neg_zero, sub_zero, one_mul]; intro h
    exact pow_ne_zero 2 ((isPrimitiveRoot_rootOfUnity 3).ne_zero (by norm_num))
      (by linear_combination h / 2)
  · have hlit : pottsRemarkLiteral J22 ![1, 2] = -(rootOfUnity 3 ^ 2) := by
      rw [pottsRemarkLiteral_def]; dsimp only
      rw [show (![1, 2] : Fin 2 → ZMod 3) 0 = 1 from rfl, show (![1, 2] : Fin 2 → ZMod 3) 1 = 2
        from rfl, rootOfUnityPow_one (by norm_num : 1 < 3), rootOfUnityPow_def,
        show ((2 : ZMod 3).val) = 2 by decide]
      simp only [J22, h02, h12, and_self, ↓reduceIte, and_false, false_and, zero_mul, neg_zero,
        sub_zero, zero_sub, add_zero, one_mul]
      rw [show -((rootOfUnity 3 ^ 2) ^ 2 * (rootOfUnity 3 ^ 2) ^ 2) =
        -(rootOfUnity 3 ^ 3) ^ 2 * rootOfUnity 3 ^ 2 by ring, rootOfUnity_pow_eq_one 3]; ring
    rw [hlit, hsum_pt 2 2 ![1, 2], show innerZMod (![1, 2] : Fin 2 → ZMod 3) ![2, 2] = 0
      by rw [innerZMod_def]; decide, rootOfUnityPow_zero]; intro h
    have hle := (isPrimitiveRoot_rootOfUnity 3).dvd_of_pow_eq_one 2 (by linear_combination -h)
    norm_num at hle

/-! ### Erratum 16: `gfclt:00` (`GaussianCircle21SPARevision.tex:1571, 1582-1591`) -/

/-- **Erratum 16a (`gfclt:00`, line 1571, negative exponent on `g_{m_+}`)**: for $q = 2$ and
balanced counts $m^{(d)} = (d - \lfloor d/2 \rfloor, \lfloor d/2 \rfloor)$, the literal scaling
$d^{-(q-1)/2} \mathfrak{p}(m^{(d)}; d) \sqrt{h_0} Q_0(m^{(d)}; (\theta_k))$ at $l = 0$ converges
to $0$ as $d \to \infty$, whereas the repaired $d^{+(q-1)/2}$ scaling converges to
$\varphi(0; 2) > 0$. -/
theorem erratum16_gfclt_neg_pow_zero :
    let mSeq : ℕ → ZMod 2 → ℕ := fun d j ↦ if j = 0 then d - d / 2 else d / 2
    Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(((2 : ℝ) - 1) / 2)) *
        uniformMultinomialProb 2 d (mSeq d) *
        Real.sqrt (mvKrawtchoukScale 2 d 0) * (mvKrawtchouk 2 0 (mSeq d)).re)
      Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (((2 : ℝ) - 1) / 2) *
        uniformMultinomialProb 2 d (mSeq d) *
        Real.sqrt (mvKrawtchoukScale 2 d 0) * (mvKrawtchouk 2 0 (mSeq d)).re)
      Filter.atTop (𝓝 (limitDensity 2 0)) ∧
      0 < limitDensity 2 0 := by
  intro mSeq; simpa [mvKrawtchoukScale_zero, mvKrawtchouk_zero_left] using erratum12_neg_pow_zero

section
attribute [local instance] stdSimplexMeasurableSpace stdSimplexBorelSpace

/-- **Erratum 16b (`gfclt:00`, divergent `cov:55` covariance series)**: for $q = 2$, any
$\alpha \in [0, 1)$, and any probability measure $\mu$ on `StdSimplex ℝ (ZMod 2)`, the covariance
series (`\label{cov:55}`, `GaussianCircle21SPARevision.tex:1582-1591`) at
$\mathfrak{m} = \mathfrak{n} = 0$ is not summable (`¬ Summable`), reducing to
`erratum12_limitG_series_not_summable`. -/
theorem erratum16_cov55_series_not_summable {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : MeasureTheory.Measure (Convexity.StdSimplex ℝ (ZMod 2)))
    [MeasureTheory.IsProbabilityMeasure μ] :
    ¬ Summable (fun l : {k : ZMod 2 // k ≠ 0} → ℕ ↦
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa 2 μ l))⁻¹ *
        (∏ j : {k : ZMod 2 // k ≠ 0}, ((l j).factorial : ℂ)) *
        mvHermiteLimit 2 l 0 * star (mvHermiteLimit 2 l 0)) := by
  intro hsum
  have hinj : Function.Injective (fun k : ℕ ↦ (fun _ : {k : ZMod 2 // k ≠ 0} ↦ 2 * k)) :=
    fun k₁ k₂ h ↦ by have h1 := congrFun h ⟨1, by decide⟩; dsimp only at h1; omega
  have hcomp : Summable (fun k : ℕ ↦
      (1 + (α / (1 - α)) * (1 - (deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re))⁻¹ *
        (((2 * k).factorial : ℝ) * ‖mvHermiteLimit 2 (fun _ ↦ 2 * k) 0‖ ^ 2)) := by
    refine (Complex.reCLM.summable (hsum.comp_injective hinj)).congr fun k ↦ ?_
    have him : (deFinettiKappa 2 μ (fun _ ↦ 2 * k)).im = 0 := by
      rw [deFinettiKappa_two]
      simp_rw [← Complex.ofReal_pow]
      rw [integral_complex_ofReal, Complex.ofReal_im]
    have hκ : deFinettiKappa 2 μ (fun _ ↦ 2 * k) =
        ((deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re : ℂ) := Complex.ext rfl (by simp [him])
    have hmul : mvHermiteLimit 2 (fun _ ↦ 2 * k) 0 * star (mvHermiteLimit 2 (fun _ ↦ 2 * k) 0) =
        ((‖mvHermiteLimit 2 (fun _ ↦ 2 * k) 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    change (Complex.reCLM ((1 + ((α / (1 - α) : ℝ) : ℂ) *
        (1 - deFinettiKappa 2 μ (fun _ ↦ 2 * k)))⁻¹ *
        (∏ j : {k : ZMod 2 // k ≠ 0}, ((2 * k).factorial : ℂ)) *
        mvHermiteLimit 2 (fun _ ↦ 2 * k) 0 * star (mvHermiteLimit 2 (fun _ ↦ 2 * k) 0))) = _
    rw [Complex.reCLM_apply, prod_zmod2_nz, mul_assoc _ (mvHermiteLimit 2 _ 0), hmul]
    conv_lhs =>
      rw [hκ, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [Complex.ofReal_re, mul_assoc]
  have hc_pos : 0 < (1 - α) / (1 + α) := div_pos (sub_pos.mpr hα1) (by linarith)
  have hle (k : ℕ) : ((1 - α) / (1 + α)) *
      (((2 * k).factorial : ℝ) * ‖mvHermiteLimit 2 (fun _ ↦ 2 * k) 0‖ ^ 2) ≤
      (1 + (α / (1 - α)) * (1 - (deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re))⁻¹ *
        (((2 * k).factorial : ℝ) * ‖mvHermiteLimit 2 (fun _ ↦ 2 * k) 0‖ ^ 2) := by
    have hbd : |(deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (norm_deFinettiKappa_le_one 2 μ _)
    have hden_pos : 0 < 1 + (α / (1 - α)) * (1 - (deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re) := by
      have : 0 ≤ 1 - (deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re := by linarith [(abs_le.mp hbd).2]
      nlinarith [div_nonneg hα0 (sub_pos.mpr hα1).le]
    have hden_le : 1 + (α / (1 - α)) * (1 - (deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re) ≤
        (1 + α) / (1 - α) := by
      have h1 : 1 - (deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re ≤ 2 := by linarith [(abs_le.mp hbd).1]
      have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
      calc 1 + (α / (1 - α)) * (1 - (deFinettiKappa 2 μ (fun _ ↦ 2 * k)).re)
          ≤ 1 + (α / (1 - α)) * 2 := by gcongr
        _ = (1 + α) / (1 - α) := by field_simp [h1α]; ring
    rw [← inv_div]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (div_pos (by linarith) (sub_pos.mpr hα1))
      hden_pos).mpr hden_le) (by positivity)
  have h1 := (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hcomp).mul_left
    (((1 - α) / (1 + α))⁻¹)
  exact erratum12_limitG_series_not_summable.2 (h1.congr fun k ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul])
end

/-! ### Proposition `complextoreal:01` (`GaussianCircle21SPARevision.tex:1135, 1162-1177`) -/

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ z : ZMod 3, f z = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private lemma sum_fin1_zmod3 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ZMod 3) → M) :
    ∑ v : Fin 1 → ZMod 3, f v = f 0 + f (fun _ ↦ 1) + f (fun _ ↦ 2) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3)) f (fun z ↦ f fun _ ↦ z)
    (fun v ↦ congrArg f (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)), sum_zmod3]
  rfl

/-- **Proposition `complextoreal:01` cross-covariance counterexample and sharp repair
(`GaussianCircle21SPARevision.tex:1121-1137, 1160-1180`)**: for the asymmetric clockwise $+1$
shift on $\mathbb{Z}_3$ ($q = 3, d = 1, \alpha = 1/2$), the literal claim
$\mathrm{Cov}(h^+_x, h^-_y) = (1 - \alpha) G(x, y; \alpha)$ at $(x_0, x_1) = (0, 1)$ fails
($1/7 \neq 2/7$), whereas the transposed cross-covariance satisfies
$\mathrm{Cov}(h^-_{x_0}, h^+_{x_1}) = (1 - \alpha) G(x_0, x_1; \alpha) = 2/7$ and
$\mathrm{Cov}(h^+_{x_0}, h^-_{x_1}) = (1 - \alpha) G(x_1, x_0; \alpha) = 1/7$. -/
theorem erratum_complextoreal01_cross_cov_mismatch :
    let P : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℝ :=
      Matrix.of fun x y ↦ if y = x + (fun _ ↦ 1) then 1 else 0
    let ρ : (Fin 1 → ZMod 3) → ℂ := fun r ↦ rootOfUnityPow 3 (r 0)
    let Ω := (Fin 1 → ZMod 3) → ℝ
    let P_gauss : MeasureTheory.Measure Ω :=
      MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1
    let g : (Fin 1 → ZMod 3) → Ω → ℝ := fun r ω ↦ ω r
    let x0 : Fin 1 → ZMod 3 := 0
    let x1 : Fin 1 → ZMod 3 := fun _ ↦ 1
    ProbabilityTheory.IsStochasticMatrix P ∧
      (∀ x y, circulantKernel ρ x y = (P x y : ℂ)) ∧
      (1 - (1 / 2 : ℝ)) * killedGreenMatrix P (1 / 2) x0 x1 = 2 / 7 ∧
      (1 - (1 / 2 : ℝ)) * killedGreenMatrix P (1 / 2) x1 x0 = 1 / 7 ∧
      (∫ ω, realFieldPlus (1 / 2) ρ g x0 ω * realFieldMinus (1 / 2) ρ g x1 ω ∂P_gauss) =
        1 / 7 ∧
      (∫ ω, realFieldMinus (1 / 2) ρ g x0 ω * realFieldPlus (1 / 2) ρ g x1 ω ∂P_gauss) =
        2 / 7 ∧
      (∫ ω, realFieldPlus (1 / 2) ρ g x0 ω * realFieldMinus (1 / 2) ρ g x1 ω ∂P_gauss) ≠
        (1 - (1 / 2 : ℝ)) * killedGreenMatrix P (1 / 2) x0 x1 ∧
      (∫ ω, realFieldMinus (1 / 2) ρ g x0 ω * realFieldPlus (1 / 2) ρ g x1 ω ∂P_gauss) =
        (1 - (1 / 2 : ℝ)) * killedGreenMatrix P (1 / 2) x0 x1 := by
  intro P ρ Ω P_gauss g x0 x1
  have hP_stoch : ProbabilityTheory.IsStochasticMatrix P := by
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun x y ↦ by dsimp only [P, Matrix.of_apply]; split_ifs <;> norm_num, fun x ↦ ?_⟩
    simp only [P, Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hP_circ : ∀ x y, circulantKernel ρ x y = (P x y : ℂ) := fun x y ↦ by
    rw [circulantKernel_def]
    have hsum : ∑ r : Fin 1 → ZMod 3, ρ r * rootOfUnityPow 3 (innerZMod (x - y) r) =
        ∑ z : ZMod 3, rootOfUnityPow 3 ((1 + (x 0 - y 0)) * z) := by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3)) _
        (fun z ↦ rootOfUnityPow 3 ((1 + (x 0 - y 0)) * z)) fun r ↦ ?_]
      dsimp only [ρ]
      rw [innerZMod_def, Fin.sum_univ_one, Pi.sub_apply, ← rootOfUnityPow_add]
      congr 1; rw [Equiv.funUnique_apply]; change r 0 + (x 0 - y 0) * r 0 = (1 + (x 0 - y 0)) * r 0
      ring
    rw [hsum, sum_rootOfUnityPow_mul_eq_ite]
    have hiff : (1 + (x 0 - y 0) = 0) ↔ (y = x + (fun _ ↦ 1)) := by
      constructor
      · intro h; ext i; rw [Fin.eq_zero i, Pi.add_apply]; linear_combination -h
      · intro h; have h0 := congrFun h 0; rw [Pi.add_apply] at h0; linear_combination -h0
    simp only [P, Matrix.of_apply, hiff]
    split_ifs <;> norm_num
  have hρ_bd : ∀ r, ‖ρ r‖ ≤ 1 := fun r ↦ by dsimp only [ρ]; rw [norm_rootOfUnityPow]
  have hρ_herm : ∀ r, star (ρ (-r)) = ρ r := fun r ↦ by
    dsimp only [ρ]; rw [Pi.neg_apply, rootOfUnityPow_neg, star_star]
  let θ : ℂ := rootOfUnity 3
  have hθ3 : θ ^ 3 = 1 := rootOfUnity_pow_eq_one 3
  have hθ_1 : rootOfUnityPow 3 (1 : ZMod 3) = θ := rootOfUnityPow_one (by norm_num)
  have hθ_2 : rootOfUnityPow 3 (2 : ZMod 3) = θ ^ 2 := by
    rw [rootOfUnityPow_def, show (2 : ZMod 3).val = 2 by decide]
  have hθ_sum : 1 + θ + θ ^ 2 = 0 := by
    have h0 := sum_rootOfUnityPow_mul_eq_ite (q := 3) (1 : ZMod 3)
    rw [ite_eq_right_iff.mpr (by decide), sum_zmod3] at h0
    simp only [mul_zero, one_mul, rootOfUnityPow_zero, hθ_1, hθ_2] at h0
    exact h0
  have hprod_7 : (2 - θ) * (2 - θ ^ 2) = 7 := by linear_combination -2 * hθ_sum + hθ3
  have h2θ_ne : 2 - θ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hprod_7; norm_num at hprod_7
  have h2θ2_ne : 2 - θ ^ 2 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hprod_7; norm_num at hprod_7
  have hinv1 : (2 - θ)⁻¹ = (2 - θ ^ 2) / 7 := by field_simp [h2θ_ne]; exact hprod_7.symm
  have hinv2 : (2 - θ ^ 2)⁻¹ = (2 - θ) / 7 := by
    field_simp [h2θ2_ne]; rw [mul_comm]; exact hprod_7.symm
  have hdiv : (((1 / 2 : ℝ) / (1 - 1 / 2) : ℝ) : ℂ) = 1 := by norm_num
  have h2θ : (1 : ℂ) + (1 - θ) = 2 - θ := by ring
  have h2θ2 : (1 : ℂ) + (1 - θ ^ 2) = 2 - θ ^ 2 := by ring
  have hK01 : killedGreenSpectral (1 / 2) ρ x0 x1 = 2 / 7 := by
    rw [killedGreenSpectral_def, sum_fin1_zmod3]
    have hin1 : innerZMod (x0 - x1) (fun _ ↦ 1) = 2 := by
      rw [innerZMod_def, Fin.sum_univ_one]; simp only [Pi.sub_apply, Pi.zero_apply, x0, x1]; decide
    have hin2 : innerZMod (x0 - x1) (fun _ ↦ 2) = 1 := by
      rw [innerZMod_def, Fin.sum_univ_one]; simp only [Pi.sub_apply, Pi.zero_apply, x0, x1]; decide
    simp only [hdiv, one_mul, ρ, Pi.zero_apply, rootOfUnityPow_zero, innerZMod_zero_right,
      sub_self, mul_one, hin1, hin2, hθ_1, hθ_2]
    rw [h2θ, h2θ2, hinv1, hinv2]; linear_combination (1 / 21 : ℂ) * hθ_sum - (θ / 21) * hθ3
  have hK10 : killedGreenSpectral (1 / 2) ρ x1 x0 = 1 / 7 := by
    rw [killedGreenSpectral_def, sum_fin1_zmod3]
    have hin1 : innerZMod (x1 - x0) (fun _ ↦ 1) = 1 := by
      rw [innerZMod_def, Fin.sum_univ_one]; simp [x0, x1]
    have hin2 : innerZMod (x1 - x0) (fun _ ↦ 2) = 2 := by
      rw [innerZMod_def, Fin.sum_univ_one]; simp [x0, x1]
    simp only [hdiv, one_mul, ρ, Pi.zero_apply, rootOfUnityPow_zero, innerZMod_zero_right,
      sub_self, mul_one, hin1, hin2, hθ_1, hθ_2]
    rw [h2θ, h2θ2, hinv1, hinv2]; linear_combination (2 / 21 : ℂ) * hθ_sum - (2 / 21 : ℂ) * hθ3
  have hG01 : (1 - (1 / 2 : ℝ)) * killedGreenMatrix P (1 / 2) x0 x1 = 2 / 7 := by
    apply Complex.ofReal_injective
    have hc := killedGreenMatrix_circulant ρ P hP_stoch hP_circ (α := 1 / 2)
      (by norm_num) (by norm_num) x0 x1
    push_cast at hc ⊢; rw [hc, hK01]
  have hG10 : (1 - (1 / 2 : ℝ)) * killedGreenMatrix P (1 / 2) x1 x0 = 1 / 7 := by
    apply Complex.ofReal_injective
    have hc := killedGreenMatrix_circulant ρ P hP_stoch hP_circ (α := 1 / 2)
      (by norm_num) (by norm_num) x1 x0
    push_cast at hc ⊢; rw [hc, hK10]
  have hcov_pm : (∫ ω, realFieldPlus (1 / 2) ρ g x0 ω *
      realFieldMinus (1 / 2) ρ g x1 ω ∂P_gauss) = 1 / 7 := by
    rw [cov_realFieldPlus_realFieldMinus (gaussianReal_pi_iIndepFun (ι := Fin 1 → ZMod 3))
      (gaussianReal_pi_hasLaw (ι := Fin 1 → ZMod 3)) (by norm_num) (by norm_num) hρ_bd hρ_herm
      x0 x1, hK10]; norm_num
  have hcov_mp : (∫ ω, realFieldMinus (1 / 2) ρ g x0 ω *
      realFieldPlus (1 / 2) ρ g x1 ω ∂P_gauss) = 2 / 7 := by
    rw [cov_realFieldMinus_realFieldPlus (gaussianReal_pi_iIndepFun (ι := Fin 1 → ZMod 3))
      (gaussianReal_pi_hasLaw (ι := Fin 1 → ZMod 3)) (by norm_num) (by norm_num) hρ_bd hρ_herm
      x0 x1, hK01]; norm_num
  refine ⟨hP_stoch, hP_circ, hG01, hG10, hcov_pm, hcov_mp, ?_, ?_⟩
  · rw [hcov_pm, hG01]; norm_num
  · rw [hcov_mp, hG01]
end
end Papers.arxiv_2602_19469
