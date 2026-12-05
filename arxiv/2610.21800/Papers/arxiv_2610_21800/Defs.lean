module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P2.DedekindStripGrowth
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Definitions for the Number Field Extension of Ramanujan's Identity

This module defines the analytic and number-theoretic objects studied in Bansal
(`arXiv:2610.21800`) directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
the ideal norm counts $\mathtt{a}_{\mathbb{F}}(n)$ and $k$-fold divisor counts
$\mathtt{a}_{\mathbb{F}, k}(n)$, the completed Dedekind zeta function $\Omega_{\mathbb{F}}(s)$,
the entire function $\xi_{\mathbb{F}}(s)$ and generalized Riemann $\Xi$-function
$\Xi_{\mathbb{F}}(t)$, the Steen function $V(x \mid a_1, \dots, a_n)$ and Koshliakov's
Mellin–Barnes integral $\tilde{Z}_{r_1, r_2}(x)$, the digamma combination $\lambda(x)$ and its
number-field analogue $\lambda_{\mathbb{F}}(x)$, the residue terms, and the transformation sums
$G(x)$, $G_{\mathbb{F}}(x)$, $\mathcal{H}_{\mathbb{F}, k}(x)$,
$\widetilde{\mathcal{H}}_{\mathbb{F}, k}(x)$, $\mathcal{H}_1(x)$, and $\mathcal{H}_2(x)$.

## Main declarations

* `Papers.arxiv_2610_21800.idealNormCount`, `Papers.arxiv_2610_21800.idealDivisorCount`
* `Papers.arxiv_2610_21800.completedDedekindZetaOmega`, `Papers.arxiv_2610_21800.entireXi`,
  `Papers.arxiv_2610_21800.generalizedRiemannXi`
* `Papers.arxiv_2610_21800.steenFunction`, `Papers.arxiv_2610_21800.koshliakovZ`
* `Papers.arxiv_2610_21800.ramanujanLambda`, `Papers.arxiv_2610_21800.numberFieldLambda`
* `Papers.arxiv_2610_21800.numberFieldG`, `Papers.arxiv_2610_21800.numberFieldH`,
  `Papers.arxiv_2610_21800.numberFieldHInt`, `Papers.arxiv_2610_21800.ramanujanG`,
  `Papers.arxiv_2610_21800.jacobiThetaH1`, `Papers.arxiv_2610_21800.ramanujanKoshliakovH2`

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex`:
  - Eq. `\eqref{Series Lambda}`: `ramanujanLambda`
  - Eq. `\eqref{Id 220}`: `ramanujanG`
  - Eq. `\eqref{Jacobi relation}`: `jacobiThetaH1`
  - Eq. `\eqref{Extended Koshliakov formula}`: `ramanujanKoshliakovH2`
  - Eqs. `\eqref{Dedekind zeta}`–`\eqref{Xi_F(t)}`: `idealNormCount`, `completedDedekindZetaOmega`,
    `dedekindZetaResidueH`, `entireXi`, `generalizedRiemannXi`
  - Eqs. `\eqref{Coeff a_k}`–`\eqref{New W}` and `\eqref{One side with beta}`: `idealDivisorCount`,
    `residueTermH`, `seriesTermH`, `numberFieldH`, `numberFieldHInt`
  - Eq. `\eqref{Defn of Z}`: `steenFunction`, `koshliakovZ`
  - Eq. `\eqref{Generalized Lambda}`: `numberFieldLambda`
  - Eq. `\eqref{G(x) for no field}`: `residueTermG`, `numberFieldG`
  - Eqs. `\eqref{zeta around 1}`, `\eqref{Laurent series for Omega at s=1}`: `eulerKroneckerConst`

## Formalization notes

See `Papers/arxiv_2610_21800/README.md` (`## Formalization Notes`) for the two repairable
display/hypothesis notes in `arXiv:2610.21800v2` (including the missing $H_{\mathbb{F}}$ factor
in eq. `\eqref{zeta around 1}` relative to Ihara's Euler–Kronecker constant used in eq.
`\eqref{Laurent series for Omega at s=1}`). Note also the sign/algebraic conventions relative to
`arXiv:2610.21800v2`: `numberFieldHInt K k x = -\mathcal{H}_{K, k}(x)` (negative of eq.
`\eqref{New W}`), `ramanujanKoshliakovH2 x = -\mathcal{H}_2(x)` (negative of the display before
eq. `\eqref{Extended Koshliakov formula}`), and `jacobiThetaH1 x = \sqrt{x} + x^{-1/2} -
\mathcal{H}_1(x)` (classical positive Jacobi theta sum).
-/

public section

noncomputable section

open Complex MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace Set
  TauCeti.Contour TauCeti.LFunctions
open scoped BigOperators NumberField Real

namespace Papers.arxiv_2610_21800

/-! ### 1. Number Field Invariants and Dedekind Zeta Completions -/

/-- The absolute value $D = \lvert \Delta_K \rvert$ of the discriminant of a number field $K$. -/
def absDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  ((NumberField.discr K).natAbs : ℝ)

theorem absDiscr_def (K : Type*) [Field K] [NumberField K] :
    absDiscr K = ((NumberField.discr K).natAbs : ℝ) := by
  rfl

theorem absDiscr_pos (K : Type*) [Field K] [NumberField K] : 0 < absDiscr K := by
  rw [absDiscr_def]
  exact Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))

/-- The number $\mathtt{a}_K(n)$ of nonzero integral ideals of $\mathcal{O}_K$ of absolute norm
$n$, guarded to `0` at `n = 0`. -/
def idealNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

theorem idealNormCount_zero (K : Type*) [Field K] [NumberField K] : idealNormCount K 0 = 0 := by
  rfl

theorem idealNormCount_of_ne_zero (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : n ≠ 0) :
    idealNormCount K n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  simp [idealNormCount, hn]

/-- The Dirichlet convolution coefficients $\mathtt{a}_{K, k}(n)$ of $\zeta_K^k(s)$ for $k \ge 1$,
defined recursively by $k$-fold Dirichlet convolution of `idealNormCount K`. -/
def idealDivisorCount (K : Type*) [Field K] [NumberField K] : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, idealDivisorCount K k d * idealNormCount K (n / d)

@[simp]
theorem idealDivisorCount_zero (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealDivisorCount K 0 n = if n = 1 then 1 else 0 := by
  rfl

theorem idealDivisorCount_succ (K : Type*) [Field K] [NumberField K] (k n : ℕ) :
    idealDivisorCount K (k + 1) n =
      ∑ d ∈ n.divisors, idealDivisorCount K k d * idealNormCount K (n / d) := by
  rfl

@[simp]
theorem idealDivisorCount_one (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealDivisorCount K 1 n = idealNormCount K n := by
  rw [idealDivisorCount_succ]
  by_cases hn : n = 0
  · subst hn; simp [idealNormCount_zero]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd
      simp [hd]
    · intro h1
      exact absurd (Nat.one_mem_divisors.mpr hn) h1

/-! ### 2. Completed Dedekind Zeta Function $\Omega_K(s)$, $\xi_K(s)$, and $\Xi_K(t)$ -/

/-- The completed Dedekind zeta function
$\Omega_K(s) = \left(\frac{D}{4^{r_2}\pi^d}\right)^{s/2} \Gamma^{r_1}(s/2) \Gamma^{r_2}(s)
\zeta_K(s)$, using the meromorphic continuation `NumberField.Hecke.dedekindZetaCont K`. -/
def completedDedekindZetaOmega (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^
      (s / 2) *
    Complex.Gamma (s / 2) ^ nrRealPlaces K *
    Complex.Gamma s ^ nrComplexPlaces K *
    dedekindZetaCont K s

theorem completedDedekindZetaOmega_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    completedDedekindZetaOmega K s =
      ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^
          (s / 2) *
        Complex.Gamma (s / 2) ^ nrRealPlaces K *
        Complex.Gamma s ^ nrComplexPlaces K *
        dedekindZetaCont K s := by
  rfl

/-- The residue $H_K = \lim_{s \to 1} (s - 1)\zeta_K(s)$ given by the class number formula. -/
def dedekindZetaResidueH (K : Type*) [Field K] [NumberField K] : ℝ :=
  NumberField.dedekindZeta_residue K

theorem dedekindZetaResidueH_def (K : Type*) [Field K] [NumberField K] :
    dedekindZetaResidueH K = NumberField.dedekindZeta_residue K := by
  rfl

/-- The Euler–Kronecker constant $\gamma_K = c_0(K) / H_K$, where
$(s - 1)\zeta_K(s) = H_K + c_0(K)(s - 1) + O((s - 1)^2)$ at $s = 1$, matching eq.
`\eqref{Laurent series for Omega at s=1}` and Ihara's standard normalization. -/
def eulerKroneckerConst (K : Type*) [Field K] [NumberField K] : ℂ :=
  deriv (dedekindZetaMulSubOne K) 1 / (dedekindZetaResidueH K : ℂ)

theorem eulerKroneckerConst_def (K : Type*) [Field K] [NumberField K] :
    eulerKroneckerConst K =
      deriv (dedekindZetaMulSubOne K) 1 / (dedekindZetaResidueH K : ℂ) := by
  rfl

/-- The entire completed Dedekind zeta function
$\xi_K(s) = 2^{-r_2} \cdot \mathrm{dedekindXi}\ K\ s$, satisfying
$\xi_K(s) = \frac{1}{2} s(s - 1)\Omega_K(s)$ off $\{0, 1\}$ and $\xi_K(1 - s) = \xi_K(s)$. -/
def entireXi (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * NumberField.dedekindXi K s

theorem entireXi_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    entireXi K s = ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * NumberField.dedekindXi K s := by
  rfl

/-- The generalized Riemann $\Xi$-function $\Xi_K(t) = \xi_K(\frac{1}{2} + i t)$. -/
def generalizedRiemannXi (K : Type*) [Field K] [NumberField K] (t : ℂ) : ℂ :=
  entireXi K ((1 / 2 : ℂ) + t * I)

theorem generalizedRiemannXi_def (K : Type*) [Field K] [NumberField K] (t : ℂ) :
    generalizedRiemannXi K t = entireXi K ((1 / 2 : ℂ) + t * I) := by
  rfl

/-! ### 3. Steen Function, Koshliakov's $\tilde{Z}_{r_1, r_2}$, and $\lambda_K$ -/

/-- The vertical-line contour integral $\frac{1}{2\pi i} \int_{(c)} f(s)\,ds :=
\frac{1}{2\pi} \int_{-\infty}^{\infty} f(c + it)\,dt$. -/
def verticalLineIntegral (c : ℝ) (f : ℂ → ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)

theorem verticalLineIntegral_def (c : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegral c f =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I) := by
  rfl

/-- The Steen function
$V(x \mid a_1, \dots, a_n) = \frac{1}{2\pi i} \int_{(c)} \prod_{j=1}^n \Gamma(s + a_j) x^{-s}\,ds$.
-/
def steenFunction (x : ℂ) (a : List ℂ) (c : ℝ) : ℂ :=
  verticalLineIntegral c fun s ↦ (a.map fun α ↦ Complex.Gamma (s + α)).prod * x ^ (-s)

theorem steenFunction_def (x : ℂ) (a : List ℂ) (c : ℝ) :
    steenFunction x a c =
      verticalLineIntegral c fun s ↦ (a.map fun α ↦ Complex.Gamma (s + α)).prod * x ^ (-s) := by
  rfl

/-- Koshliakov's Mellin–Barnes function
$\tilde{Z}_{r_1, r_2}(x) = \frac{1}{2\pi i} \int_{(c)} \Gamma^{r_1}(s/2)\Gamma^{r_2}(s)
x^{-s}\,ds$. -/
def koshliakovZ (r₁ r₂ : ℕ) (x : ℂ) (c : ℝ) : ℂ :=
  verticalLineIntegral c fun s ↦
    Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * x ^ (-s)

theorem koshliakovZ_def (r₁ r₂ : ℕ) (x : ℂ) (c : ℝ) :
    koshliakovZ r₁ r₂ x c =
      verticalLineIntegral c fun s ↦
        Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * x ^ (-s) := by
  rfl

/-- Ramanujan's digamma combination $\lambda(x) = \psi(x) + \frac{1}{2x} - \log x$. -/
def ramanujanLambda (x : ℂ) : ℂ :=
  Complex.digamma x + (2 * x)⁻¹ - Complex.log x

theorem ramanujanLambda_def (x : ℂ) :
    ramanujanLambda x = Complex.digamma x + (2 * x)⁻¹ - Complex.log x := by
  rfl

/-- The number-field analogue
$\lambda_K(x) = \frac{1}{2\pi i} \int_{(1+\delta)} \frac{\zeta_K(1 - s)}{\sin^d(\pi s)}
x^{-s}\,ds$. -/
def numberFieldLambda (K : Type*) [Field K] [NumberField K] (x : ℂ) (δ : ℝ) : ℂ :=
  verticalLineIntegral (1 + δ) fun s ↦
    dedekindZetaCont K (1 - s) / Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ (-s)

theorem numberFieldLambda_def (K : Type*) [Field K] [NumberField K] (x : ℂ) (δ : ℝ) :
    numberFieldLambda K x δ =
      verticalLineIntegral (1 + δ) fun s ↦
        dedekindZetaCont K (1 - s) / Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K *
          x ^ (-s) := by
  rfl

/-! ### 4. Residue Terms and Transformation Functions $G_K$ and $\mathcal{H}_{K, k}$ -/

/-- The residue term
$\mathcal{R}_1^{(r_2 + 2)}(x) = \mathrm{Res}_{s = 1}\left(
\frac{\zeta_K(s)\zeta_K(1 - s)}{\sin^d(\pi s)} x^s\right)$. -/
def residueTermG (K : Type*) [Field K] [NumberField K] (x : ℂ) : ℂ :=
  residue (fun s ↦ dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
    Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ s) 1

theorem residueTermG_def (K : Type*) [Field K] [NumberField K] (x : ℂ) :
    residueTermG K x =
      residue (fun s ↦ dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ s) 1 := by
  rfl

/-- The classical function $G(x)$ in Ramanujan's Lost Notebook identity (p. 220). -/
def ramanujanG (x : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) *
    (((Real.eulerMascheroniConstant - Real.log (2 * Real.pi * x)) / (2 * x) : ℝ) +
      ∑' m : ℕ, ramanujanLambda ((m + 1 : ℕ) * x))

theorem ramanujanG_def (x : ℝ) :
    ramanujanG x =
      (Real.sqrt x : ℂ) *
        (((Real.eulerMascheroniConstant - Real.log (2 * Real.pi * x)) / (2 * x) : ℝ) +
          ∑' m : ℕ, ramanujanLambda ((m + 1 : ℕ) * x)) := by
  rfl

/-- The number-field analogue
$G_K(x) = \sqrt{x}\left\{\sum_{m=1}^\infty \mathtt{a}_K(m)\lambda_K(mx) -
\mathcal{R}_1^{(r_2+2)}(1/x)\right\}$. -/
def numberFieldG (K : Type*) [Field K] [NumberField K] (x : ℂ) (δ : ℝ) : ℂ :=
  x ^ (1 / 2 : ℂ) *
    ((∑' m : ℕ, (idealNormCount K (m + 1) : ℂ) * numberFieldLambda K ((m + 1 : ℕ) * x) δ) -
      residueTermG K x⁻¹)

theorem numberFieldG_def (K : Type*) [Field K] [NumberField K] (x : ℂ) (δ : ℝ) :
    numberFieldG K x δ =
      x ^ (1 / 2 : ℂ) *
        ((∑' m : ℕ, (idealNormCount K (m + 1) : ℂ) * numberFieldLambda K ((m + 1 : ℕ) * x) δ) -
          residueTermG K x⁻¹) := by
  rfl

/-- The residue term $R_1^{(k)}(x) = \mathrm{Res}_{s = 1}(\Omega_K^k(s) x^s)$. -/
def residueTermH (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) : ℂ :=
  residue (fun s ↦ completedDedekindZetaOmega K s ^ k * x ^ s) 1

theorem residueTermH_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) :
    residueTermH K k x = residue (fun s ↦ completedDedekindZetaOmega K s ^ k * x ^ s) 1 := by
  rfl

/-- The infinite series
$S_{K, k}(x) = \sum_{n=1}^\infty \mathtt{a}_{K, k}(n)
\tilde{Z}_{k r_1, k r_2}\left(\frac{2^{k r_2}\pi^{k d / 2} n \sqrt{x}}{\sqrt{D^k}}\right)$
evaluated at vertical contour abscissa `c = 1`. -/
def seriesTermH (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, (idealDivisorCount K k (n + 1) : ℂ) *
    koshliakovZ (k * nrRealPlaces K) (k * nrComplexPlaces K)
      (((2 : ℂ) ^ (k * nrComplexPlaces K) *
        ((Real.pi : ℝ) : ℂ) ^ ((k * Module.finrank ℚ K : ℕ) / (2 : ℂ)) *
        ((n + 1 : ℕ) : ℂ) * x ^ (1 / 2 : ℂ)) /
        ((absDiscr K : ℂ) ^ ((k : ℂ) / 2))) 1

theorem seriesTermH_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) :
    seriesTermH K k x =
      ∑' n : ℕ, (idealDivisorCount K k (n + 1) : ℂ) *
        koshliakovZ (k * nrRealPlaces K) (k * nrComplexPlaces K)
          (((2 : ℂ) ^ (k * nrComplexPlaces K) *
            ((Real.pi : ℝ) : ℂ) ^ ((k * Module.finrank ℚ K : ℕ) / (2 : ℂ)) *
            ((n + 1 : ℕ) : ℂ) * x ^ (1 / 2 : ℂ)) /
            ((absDiscr K : ℂ) ^ ((k : ℂ) / 2))) 1 := by
  rfl

/-- The auxiliary positive-sign modular partner
$\sqrt{x}\, S_{K, k}(x^2) + \frac{R_1^{(k)}(x)}{\sqrt{x}}$. Note that eq. `\eqref{New W}` of
`arXiv:2610.21800v2` defines $\mathcal{H}_{K, k}(x) = -\mathrm{numberFieldHInt}\ K\ k\ x$. -/
def numberFieldH (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) : ℂ :=
  x ^ (1 / 2 : ℂ) * seriesTermH K k (x ^ 2) + residueTermH K k x / x ^ (1 / 2 : ℂ)

theorem numberFieldH_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) :
    numberFieldH K k x =
      x ^ (1 / 2 : ℂ) * seriesTermH K k (x ^ 2) + residueTermH K k x / x ^ (1 / 2 : ℂ) := by
  rfl

/-- The negated transformation function
$\widetilde{\mathcal{H}}_{K, k}(x) = \sqrt{x}\left(S_{K, k}(x^2) - R_1^{(k)}(1/x)\right) =
-\mathcal{H}_{K, k}(x)$, the exact negative of eq. `\eqref{New W}` of `arXiv:2610.21800v2`,
satisfying both $\widetilde{\mathcal{H}}_{K, k}(\alpha) = \widetilde{\mathcal{H}}_{K, k}(\beta)$
and equality with the negated generalized Riemann $\Xi$-integral for $\alpha\beta = 1$. -/
def numberFieldHInt (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) : ℂ :=
  x ^ (1 / 2 : ℂ) * (seriesTermH K k (x ^ 2) - residueTermH K k x⁻¹)

theorem numberFieldHInt_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℂ) :
    numberFieldHInt K k x =
      x ^ (1 / 2 : ℂ) * (seriesTermH K k (x ^ 2) - residueTermH K k x⁻¹) := by
  rfl

/-- The classical positive Jacobi theta sum
$\sqrt{x}\left(1 + 2\sum_{n=1}^\infty e^{-\pi n^2 x^2}\right)$, related to the function
$\mathcal{H}_1(x) = \sqrt{x}\left(\frac{1}{x} - 2\sum_{n=1}^\infty e^{-\pi n^2 x^2}\right)$
of `arXiv:2610.21800v2` (eq. `\eqref{Jacobi relation}`) by
`jacobiThetaH1 x - √x - (√x)⁻¹ = -\mathcal{H}_1(x)`. -/
def jacobiThetaH1 (x : ℝ) : ℝ :=
  Real.sqrt x * (1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2))

theorem jacobiThetaH1_def (x : ℝ) :
    jacobiThetaH1 x =
      Real.sqrt x * (1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) := by
  rfl

/-- The negated Ramanujan–Koshliakov function
$-\mathcal{H}_2(x) = \sqrt{x}\left(4\sum_{n=1}^\infty d(n) K_0(2 n \pi x) -
\frac{\gamma - \log(4\pi x)}{x}\right)$, the exact negative of $\mathcal{H}_2(x)$ in
`arXiv:2610.21800v2` (eq. `\eqref{Extended Koshliakov formula}`). -/
def ramanujanKoshliakovH2 (x : ℝ) : ℝ :=
  Real.sqrt x *
    (4 * (∑' n : ℕ, (Nat.divisors (n + 1)).card *
        Real.besselK 0 (2 * ((n + 1 : ℕ) : ℝ) * Real.pi * x)) -
      (Real.eulerMascheroniConstant - Real.log (4 * Real.pi * x)) / x)

theorem ramanujanKoshliakovH2_def (x : ℝ) :
    ramanujanKoshliakovH2 x =
      Real.sqrt x *
        (4 * (∑' n : ℕ, (Nat.divisors (n + 1)).card *
            Real.besselK 0 (2 * ((n + 1 : ℕ) : ℝ) * Real.pi * x)) -
          (Real.eulerMascheroniConstant - Real.log (4 * Real.pi * x)) / x) := by
  rfl

end Papers.arxiv_2610_21800
