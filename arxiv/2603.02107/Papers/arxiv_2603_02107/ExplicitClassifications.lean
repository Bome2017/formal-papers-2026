module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın and Rafael López,
   "Generalization of the catenary in the Dual plane", arXiv:2603.02107 (v1),
   https://arxiv.org/abs/2603.02107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02107.DualCurvatureTheorem
public import Papers.arxiv_2603_02107.ODEClassifications

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Variational Classifications of Dual Catenaries, Reversed Specializations, and Concrete Witnesses

Complete variational classification theorems under standard Lean axioms for dual catenaries
($\alpha = 1$) and dual $(-1)$-catenaries ($\alpha = -1$) in the dual plane $\mathbb{D}^2$,
explicit `dualAlphaEnergyPart` formulation of the splitting principle, specialization of the
five-parameter families to reversed catenaries when $d_1 = d_2 = d_3 = 0$, and concrete
non-degenerate curves verifying joint hypothesis consistency (`arXiv:2603.02107v1`):

1. **Direct `dualAlphaEnergyPart` splitting equivalence (Proposition 2.1, Eq. `\eqref{eqsplit}`)**:
   `isDualAlphaCatenaryOn_iff_dualAlphaEnergyPart_of_ne_zero` characterizes dual $\alpha$-catenaries
   ($\alpha \neq 0$) directly in terms of Euclidean stationarity of $\psi = \mathrm{Re}(\gamma)$ and
   vanishing first variation of `dualAlphaEnergyPart` ($\mathcal{E}_1[\psi, \phi]$).
2. **Variational classification of dual catenaries ($\alpha = 1$, Proposition 2.4, Eq.
   `\eqref{s1}`)**: `catenaryProfile`, `isDualCatenaryOn_dualGraphCurve_iff`, and
   `isDualCatenaryOn_catenaryProfile` establish that a dual graph curve is a dual catenary on
   $[a, b]$ in direction $\mathbf{u} = (0, 1) + \varepsilon (v, 0)$ if and only if its coordinate
   functions belong to the explicit five-parameter hyperbolic family with $c > 0$ and
   $m, d_1, d_2, d_3 \in \mathbb{R}$.
3. **Variational classification of dual $(-1)$-catenaries and maximal domain ($\alpha = -1$,
   Proposition 2.5, Eq. `\eqref{s2}`)**: `negOneCatenaryProfile`,
   `isDualNegOneCatenaryOn_dualGraphCurve_iff`, and `isDualNegOneCatenaryOn_profile_iff_subset`
   establish the complete variational classification in terms of circular arcs and $\arcsin$, and
   prove that `negOneCatenaryProfile R m v d₁ d₂ d₃` ($R > 0$) is a dual $(-1)$-catenary on $[a, b]$
   ($a < b$) if and only if $[a, b] \subseteq \{x \in \mathbb{R} : |x - m| < R\}$.
4. **Reversed-catenary specializations (Example 2.6, Eq. `\eqref{reverse}`)**: setting
   $d_1 = d_2 = d_3 = 0$ in `catenaryProfile` and `negOneCatenaryProfile` recovers
   `reversedCatenary` on $\frac{1}{c}\cosh(c x + m)$ and $\sqrt{R^2 - (x - m)^2}$, which are
   stationary dual $1$- and $(-1)$-catenaries (`catenaryProfile_zero_constants_eq_reversedCatenary`,
   `isDualCatenaryOn_reversedCatenary_cosh`,
   `negOneCatenaryProfile_zero_constants_eq_reversedCatenary`,
   `isDualNegOneCatenaryOn_reversedCatenary_semicircle`).
5. **Non-degenerate intended-domain witnesses**:
   - `nondegenerateDualCatenaryWitness` and `exists_nondegenerate_dualCatenary_witness`: the
     explicit $\alpha = 1$ curve on $[0, 1]$ with $c = 1, m = 0, v = 1, d_1 = 1, d_2 = d_3 = 0$
     simultaneously satisfies admissibility, half-plane positivity, normal transversality (from
     Theorem 3.2), stationarity, and genuinely non-real dual curvature
     $\kappa_\gamma(0) = 1 - \varepsilon$.
   - `exists_nondegenerate_reversed_negOneCatenary_witness`: the reversed semicircular
     $(-1)$-catenary on $[-1, 1]$ with $R = 2, m = 0, v = 1$ is a stationary dual $(-1)$-catenary
     with purely real curvature $\kappa_\gamma(0) = -1/2$.

## Main declarations

- `Papers.arxiv_2603_02107.isDualAlphaCatenaryOn_iff_dualAlphaEnergyPart_of_ne_zero`
- `Papers.arxiv_2603_02107.catenaryProfile`,
  `Papers.arxiv_2603_02107.isDualCatenaryOn_dualGraphCurve_iff`,
  `Papers.arxiv_2603_02107.isDualCatenaryOn_catenaryProfile`
- `Papers.arxiv_2603_02107.negOneCatenaryProfile`,
  `Papers.arxiv_2603_02107.isDualNegOneCatenaryOn_dualGraphCurve_iff`,
  `Papers.arxiv_2603_02107.isDualNegOneCatenaryOn_profile_iff_subset`
- `Papers.arxiv_2603_02107.catenaryProfile_zero_constants_eq_reversedCatenary`,
  `Papers.arxiv_2603_02107.isDualCatenaryOn_reversedCatenary_cosh`,
  `Papers.arxiv_2603_02107.negOneCatenaryProfile_zero_constants_eq_reversedCatenary`,
  `Papers.arxiv_2603_02107.isDualNegOneCatenaryOn_reversedCatenary_semicircle`
- `Papers.arxiv_2603_02107.nondegenerateDualCatenaryWitness`,
  `Papers.arxiv_2603_02107.nondegenerateDualCatenaryWitness_spec`,
  `Papers.arxiv_2603_02107.exists_nondegenerate_dualCatenary_witness`,
  `Papers.arxiv_2603_02107.reversed_negOneCatenary_semicircle_spec`,
  `Papers.arxiv_2603_02107.exists_nondegenerate_reversed_negOneCatenary_witness`

## Source correspondence

- `dualstationary.tex`: Section 2 (lines 150–179, Proposition 2.1,
   Eq. `\eqref{eqsplit}`; lines 277–311, Proposition 2.4, Eq. `\eqref{s1}`; lines 315–360,
   Proposition 2.5, Eq. `\eqref{s2}`; lines 364–367, Example 2.6) and Section 3 (Theorem 3.2 and
   Corollary 3.3 instantiated on concrete curves).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_02107

open Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### 1. Direct `dualAlphaEnergyPart` Formulation of the Splitting Principle -/

/-- **Splitting characterization via `dualAlphaEnergyPart`**: for $\alpha \neq 0$, a unit dual
vector $\mathbf{u} \in \mathbb{D}^2$, and an admissible curve $\gamma : [a, b] \to \mathbb{D}^2$
($a < b$) with $\mathrm{Re}(\gamma([a, b])) \subset \mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$,
$\gamma$ is a dual $\alpha$-catenary on $[a, b]$ in direction $\mathbf{u}$ if and only if
$\mathrm{Re}(\gamma)$ is a real $\alpha$-catenary on $[a, b]$ in direction $\mathrm{Re}(\mathbf{u})$
and the dual energy component $\mathcal{E}_1$ has zero derivative at $\rho = 0$ along every smooth
fixed-endpoint admissible variation of $\gamma$. -/
theorem isDualAlphaCatenaryOn_iff_dualAlphaEnergyPart_of_ne_zero {u : DualPlane} {α a b : ℝ}
    (hab : a < b) (hα : α ≠ 0) (hu : IsUnitDualVec u) {γ : ℝ → DualPlane}
    (hγ : IsAdmissibleCurveOn a b γ)
    (hpos : ∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u)) :
    IsDualAlphaCatenaryOn u α a b γ ↔
      IsRealAlphaCatenaryOn (realPart u) α a b (fun t ↦ realPart (γ t)) ∧
        ∀ Γ : ℝ → ℝ → DualPlane, IsSmoothAdmissibleVariationOn a b γ Γ →
          HasDerivAt (fun ρ ↦
            dualAlphaEnergyPart u α a b (fun t ↦ realPart (Γ ρ t)) (fun t ↦ dualPart (Γ ρ t)))
            0 0 := by
  refine (isDualAlphaCatenaryOn_iff_split_of_ne_zero hab hα hu hγ hpos).trans
    (and_congr_right' (forall₂_congr fun Γ hΓ ↦ ?_))
  obtain ⟨δ', hδ', _, hprop, hmem⟩ := hΓ.exists_mem_openHalfPlane hab hpos
  refine Filter.EventuallyEq.hasDerivAt_iff ?_
  filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.mpr hδ', hδ'⟩ : (0 : ℝ) ∈ Ioo (-δ') δ')]
    with ρ hρ
  rw [dualAlphaEnergy_eq_dualNum hab (hprop ρ hρ).2.2 (hmem ρ hρ), snd_dualNum]

/-! ### 2. Variational Classification of Dual Catenaries ($\alpha = 1$) -/

/-- Explicit five-parameter dual catenary profile ($\alpha = 1$) in direction
$\mathbf{u} = (0, 1) + \varepsilon (v, 0)$, with real coordinate $y(x) = \frac{1}{c}\cosh(c x + m)$
and dual coordinates
$w(x) = \frac{v}{c}\cosh(c x + m) + c d_1 x - d_1 \tanh(c x + m) + d_2 \mathrm{sech}(c x + m) + d_3$
and $z(x) = -v x + d_1 \mathrm{sech}(c x + m) + d_2 \tanh(c x + m)$. -/
noncomputable def catenaryProfile (c m v d₁ d₂ d₃ x : ℝ) : DualPlane :=
  dualGraphCurve
    (fun t ↦ (1 / c) * Real.cosh (c * t + m))
    (fun t ↦ (v / c) * Real.cosh (c * t + m) + c * d₁ * t -
      d₁ * Real.tanh (c * t + m) + d₂ * sech (c * t + m) + d₃)
    (fun t ↦ -v * t + d₁ * sech (c * t + m) + d₂ * Real.tanh (c * t + m))
    x

theorem catenaryProfile_def (c m v d₁ d₂ d₃ x : ℝ) :
    catenaryProfile c m v d₁ d₂ d₃ x =
      dualGraphCurve
        (fun t ↦ (1 / c) * Real.cosh (c * t + m))
        (fun t ↦ (v / c) * Real.cosh (c * t + m) + c * d₁ * t -
          d₁ * Real.tanh (c * t + m) + d₂ * sech (c * t + m) + d₃)
        (fun t ↦ -v * t + d₁ * sech (c * t + m) + d₂ * Real.tanh (c * t + m))
        x := rfl

@[simp, grind =] theorem realPart_catenaryProfile (c m v d₁ d₂ d₃ x : ℝ) :
    realPart (catenaryProfile c m v d₁ d₂ d₃ x) =
      vec2 x ((1 / c) * Real.cosh (c * x + m)) := by
  simp [catenaryProfile_def]

@[simp, grind =] theorem dualPart_catenaryProfile (c m v d₁ d₂ d₃ x : ℝ) :
    dualPart (catenaryProfile c m v d₁ d₂ d₃ x) =
      vec2 ((v / c) * Real.cosh (c * x + m) + c * d₁ * x -
        d₁ * Real.tanh (c * x + m) + d₂ * sech (c * x + m) + d₃)
        (-v * x + d₁ * sech (c * x + m) + d₂ * Real.tanh (c * x + m)) := by
  simp [catenaryProfile_def]

/-- **Complete variational classification of dual catenaries ($\alpha = 1$)**: for $a < b$ and
$v \in \mathbb{R}$, a dual graph curve $\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ is a dual
catenary on $[a, b]$ in direction $\mathbf{u} = (0, 1) + \varepsilon (v, 0)$ if and only if there
exist $c > 0$ and $m, d_1, d_2, d_3 \in \mathbb{R}$ such that on $[a, b]$,
$y(x) = \frac{1}{c}\cosh(c x + m)$,
$w(x) = \frac{v}{c}\cosh(c x + m) + c d_1 x - d_1 \tanh(c x + m) + d_2 \mathrm{sech}(c x + m) +
d_3$, and $z(x) = -v x + d_1 \mathrm{sech}(c x + m) + d_2 \tanh(c x + m)$. -/
theorem isDualCatenaryOn_dualGraphCurve_iff {a b : ℝ} (hab : a < b) (v : ℝ) (y w z : ℝ → ℝ) :
    IsDualCatenaryOn (canonicalUnitDualVec v) a b (dualGraphCurve y w z) ↔
      ∃ c > 0, ∃ m d₁ d₂ d₃ : ℝ, ∀ x ∈ Set.Icc a b,
        y x = (1 / c) * Real.cosh (c * x + m) ∧
        w x = (v / c) * Real.cosh (c * x + m) + c * d₁ * x -
          d₁ * Real.tanh (c * x + m) + d₂ * sech (c * x + m) + d₃ ∧
        z x = -v * x + d₁ * sech (c * x + m) + d₂ * Real.tanh (c * x + m) :=
  (isDualCatenaryOn_iff (canonicalUnitDualVec v) a b (dualGraphCurve y w z)).trans <|
    (isDualAlphaCatenaryOn_dualGraphCurve_iff_coord_ode hab one_ne_zero v).trans
      (catenary_ode_dualGraphCurve_iff hab v y w z)

/-- Every `catenaryProfile c m v d₁ d₂ d₃` with $c > 0$ is a dual catenary on every compact interval
$[a, b]$ ($a < b$) in direction $\mathbf{u} = (0, 1) + \varepsilon (v, 0)$. -/
theorem isDualCatenaryOn_catenaryProfile {c : ℝ} (hc : 0 < c) (m v d₁ d₂ d₃ : ℝ)
    {a b : ℝ} (hab : a < b) :
    IsDualCatenaryOn (canonicalUnitDualVec v) a b (catenaryProfile c m v d₁ d₂ d₃) := by
  rw [show catenaryProfile c m v d₁ d₂ d₃ = dualGraphCurve
      (fun t ↦ (1 / c) * Real.cosh (c * t + m))
      (fun t ↦ (v / c) * Real.cosh (c * t + m) + c * d₁ * t -
        d₁ * Real.tanh (c * t + m) + d₂ * sech (c * t + m) + d₃)
      (fun t ↦ -v * t + d₁ * sech (c * t + m) + d₂ * Real.tanh (c * t + m)) from
    funext (catenaryProfile_def c m v d₁ d₂ d₃)]
  exact (isDualCatenaryOn_dualGraphCurve_iff hab v _ _ _).mpr
    ⟨c, hc, m, d₁, d₂, d₃, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-! ### 3. Variational Classification of Dual $(-1)$-Catenaries and Maximal Interval Domain -/

/-- Explicit five-parameter dual $(-1)$-catenary profile in direction
$\mathbf{u} = (0, 1) + \varepsilon (v, 0)$, with circular-arc real coordinate
$y(x) = \sqrt{R^2 - (x - m)^2}$ and dual coordinates
$w(x) = (v - d_1) y(x) + d_2 (x - m) - d_2 y(x) \arcsin\left(\frac{x - m}{R}\right) + d_3$ and
$z(x) = -v x + d_1 (x - m) + d_2 \left(y(x) + (x - m) \arcsin\left(\frac{x - m}{R}\right)\right)$.
-/
noncomputable def negOneCatenaryProfile (R m v d₁ d₂ d₃ x : ℝ) : DualPlane :=
  dualGraphCurve
    (fun t ↦ √(R ^ 2 - (t - m) ^ 2))
    (fun t ↦ (v - d₁) * √(R ^ 2 - (t - m) ^ 2) + d₂ * (t - m) -
      d₂ * √(R ^ 2 - (t - m) ^ 2) * Real.arcsin ((t - m) / R) + d₃)
    (fun t ↦ -v * t + d₁ * (t - m) +
      d₂ * (√(R ^ 2 - (t - m) ^ 2) + (t - m) * Real.arcsin ((t - m) / R)))
    x

theorem negOneCatenaryProfile_def (R m v d₁ d₂ d₃ x : ℝ) :
    negOneCatenaryProfile R m v d₁ d₂ d₃ x =
      dualGraphCurve
        (fun t ↦ √(R ^ 2 - (t - m) ^ 2))
        (fun t ↦ (v - d₁) * √(R ^ 2 - (t - m) ^ 2) + d₂ * (t - m) -
          d₂ * √(R ^ 2 - (t - m) ^ 2) * Real.arcsin ((t - m) / R) + d₃)
        (fun t ↦ -v * t + d₁ * (t - m) +
          d₂ * (√(R ^ 2 - (t - m) ^ 2) + (t - m) * Real.arcsin ((t - m) / R)))
        x := rfl

@[simp, grind =] theorem realPart_negOneCatenaryProfile (R m v d₁ d₂ d₃ x : ℝ) :
    realPart (negOneCatenaryProfile R m v d₁ d₂ d₃ x) =
      vec2 x √(R ^ 2 - (x - m) ^ 2) := by
  simp [negOneCatenaryProfile_def]

@[simp, grind =] theorem dualPart_negOneCatenaryProfile (R m v d₁ d₂ d₃ x : ℝ) :
    dualPart (negOneCatenaryProfile R m v d₁ d₂ d₃ x) =
      vec2 ((v - d₁) * √(R ^ 2 - (x - m) ^ 2) + d₂ * (x - m) -
          d₂ * √(R ^ 2 - (x - m) ^ 2) * Real.arcsin ((x - m) / R) + d₃)
        (-v * x + d₁ * (x - m) +
          d₂ * (√(R ^ 2 - (x - m) ^ 2) + (x - m) * Real.arcsin ((x - m) / R))) := by
  simp [negOneCatenaryProfile_def]

/-- **Complete variational classification of dual $(-1)$-catenaries**: for $a < b$ and
$v \in \mathbb{R}$, a dual graph curve $\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ is a dual
$(-1)$-catenary on $[a, b]$ in direction $\mathbf{u} = (0, 1) + \varepsilon (v, 0)$ if and only if
there exist $R > 0$ and $m, d_1, d_2, d_3 \in \mathbb{R}$ such that on $[a, b]$, $|x - m| < R$,
$y(x) = \sqrt{R^2 - (x - m)^2}$,
$w(x) = (v - d_1) y(x) + d_2 (x - m) - d_2 y(x) \arcsin\left(\frac{x - m}{R}\right) + d_3$, and
$z(x) = -v x + d_1 (x - m) + d_2 \left(y(x) + (x - m) \arcsin\left(\frac{x - m}{R}\right)\right)$.
-/
theorem isDualNegOneCatenaryOn_dualGraphCurve_iff {a b : ℝ} (hab : a < b) (v : ℝ)
    (y w z : ℝ → ℝ) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) (-1) a b (dualGraphCurve y w z) ↔
      ∃ R > 0, ∃ m d₁ d₂ d₃ : ℝ, ∀ x ∈ Set.Icc a b,
        |x - m| < R ∧
        y x = √(R ^ 2 - (x - m) ^ 2) ∧
        w x = (v - d₁) * y x + d₂ * (x - m) -
          d₂ * y x * Real.arcsin ((x - m) / R) + d₃ ∧
        z x = -v * x + d₁ * (x - m) +
          d₂ * (y x + (x - m) * Real.arcsin ((x - m) / R)) :=
  (isDualAlphaCatenaryOn_dualGraphCurve_iff_coord_ode hab (neg_ne_zero.mpr one_ne_zero) v).trans
    (negOneCatenary_ode_dualGraphCurve_iff hab v y w z)

/-- **Maximal interval domain of `negOneCatenaryProfile`**: for $R > 0$,
$m, v, d_1, d_2, d_3 \in \mathbb{R}$, and $a < b$, `negOneCatenaryProfile R m v d₁ d₂ d₃` is a dual
$(-1)$-catenary on $[a, b]$ in direction $\mathbf{u} = (0, 1) + \varepsilon (v, 0)$ if and only if
$[a, b] \subseteq \{x \in \mathbb{R} : |x - m| < R\}$. -/
theorem isDualNegOneCatenaryOn_profile_iff_subset {R : ℝ} (hR : 0 < R) (m v d₁ d₂ d₃ : ℝ)
    {a b : ℝ} (hab : a < b) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) (-1) a b
        (negOneCatenaryProfile R m v d₁ d₂ d₃) ↔
      Set.Icc a b ⊆ {x : ℝ | |x - m| < R} := by
  constructor
  · intro hcat x hx
    have hpos := ((isDualAlphaCatenaryOn_iff _ _ _ _ _).mp hcat).2.1 x hx
    rw [realPart_negOneCatenaryProfile, realPart_canonicalUnitDualVec,
      mem_openHalfPlane_vec2_zero_one] at hpos
    have hmem : x ∈ {t : ℝ | 0 < √(R ^ 2 - (t - m) ^ 2)} := hpos
    rwa [maximalDomain_negOneCatenary hR m] at hmem
  · intro hsub
    rw [show negOneCatenaryProfile R m v d₁ d₂ d₃ = dualGraphCurve
        (fun t ↦ √(R ^ 2 - (t - m) ^ 2))
        (fun t ↦ (v - d₁) * √(R ^ 2 - (t - m) ^ 2) + d₂ * (t - m) -
          d₂ * √(R ^ 2 - (t - m) ^ 2) * Real.arcsin ((t - m) / R) + d₃)
        (fun t ↦ -v * t + d₁ * (t - m) +
          d₂ * (√(R ^ 2 - (t - m) ^ 2) + (t - m) * Real.arcsin ((t - m) / R))) from
      funext (negOneCatenaryProfile_def R m v d₁ d₂ d₃)]
    exact (isDualNegOneCatenaryOn_dualGraphCurve_iff hab v _ _ _).mpr
      ⟨R, hR, m, d₁, d₂, d₃, fun x hx ↦ ⟨hsub hx, rfl, rfl, rfl⟩⟩

/-! ### 4. Specialization $d_1 = d_2 = d_3 = 0$ Recovering Reversed Catenaries -/

/-- Setting the integration constants $d_1 = d_2 = d_3 = 0$ in `catenaryProfile` recovers the
reversed catenary associated to $y(x) = \frac{1}{c}\cosh(c x + m)$. -/
theorem catenaryProfile_zero_constants_eq_reversedCatenary (c m v : ℝ) :
    catenaryProfile c m v 0 0 0 =
      reversedCatenary v (fun x ↦ (1 / c) * Real.cosh (c * x + m)) := by
  funext x
  apply dualSpace_ext
  · simp
  · simp only [dualPart_catenaryProfile, dualPart_reversedCatenary, vec2_eq_iff]
    constructor <;> ring

/-- For $c > 0$, $m, v \in \mathbb{R}$, and $a < b$, the reversed hyperbolic catenary
$\gamma(x) = \left(x, \frac{1}{c}\cosh(c x + m)\right) +
\varepsilon v \left(\frac{1}{c}\cosh(c x + m), -x\right)$ is a dual catenary on $[a, b]$ in
direction $\mathbf{u} = (0, 1) + \varepsilon (v, 0)$. -/
theorem isDualCatenaryOn_reversedCatenary_cosh {c : ℝ} (hc : 0 < c) (m v : ℝ)
    {a b : ℝ} (hab : a < b) :
    IsDualCatenaryOn (canonicalUnitDualVec v) a b
      (reversedCatenary v (fun x ↦ (1 / c) * Real.cosh (c * x + m))) := by
  rw [← catenaryProfile_zero_constants_eq_reversedCatenary]
  exact isDualCatenaryOn_catenaryProfile hc m v 0 0 0 hab

/-- Setting the integration constants $d_1 = d_2 = d_3 = 0$ in `negOneCatenaryProfile` recovers the
reversed catenary associated to the circular arc $y(x) = \sqrt{R^2 - (x - m)^2}$. -/
theorem negOneCatenaryProfile_zero_constants_eq_reversedCatenary (R m v : ℝ) :
    negOneCatenaryProfile R m v 0 0 0 =
      reversedCatenary v (fun x ↦ √(R ^ 2 - (x - m) ^ 2)) := by
  funext x
  apply dualSpace_ext <;> simp

/-- For $R > 0$, $m, v \in \mathbb{R}$, and $a < b$ with $|x - m| < R$ on $[a, b]$, the reversed
circular-arc curve $\gamma(x) = \left(x, \sqrt{R^2 - (x - m)^2}\right) +
\varepsilon v \left(\sqrt{R^2 - (x - m)^2}, -x\right)$ is a dual $(-1)$-catenary on $[a, b]$ in
direction $\mathbf{u} = (0, 1) + \varepsilon (v, 0)$. -/
theorem isDualNegOneCatenaryOn_reversedCatenary_semicircle {R : ℝ} (hR : 0 < R) (m v : ℝ)
    {a b : ℝ} (hab : a < b) (hdom : ∀ x ∈ Set.Icc a b, |x - m| < R) :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec v) (-1) a b
      (reversedCatenary v (fun x ↦ √(R ^ 2 - (x - m) ^ 2))) := by
  rw [← negOneCatenaryProfile_zero_constants_eq_reversedCatenary]
  exact (isDualNegOneCatenaryOn_profile_iff_subset hR m v 0 0 0 hab).mpr hdom

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete non-degenerate dual catenary ($\alpha = 1$) on $[0, 1]$ with parameters
$c = 1, m = 0, v = 1, d_1 = 1, d_2 = 0, d_3 = 0$:
$\gamma(x) = (x, \cosh x) + \varepsilon (\cosh x + x - \tanh x, -x + \mathrm{sech}\, x)$. -/
noncomputable def nondegenerateDualCatenaryWitness (x : ℝ) : DualPlane :=
  dualGraphCurve Real.cosh (fun t ↦ Real.cosh t + t - Real.tanh t) (fun t ↦ -t + sech t) x

theorem nondegenerateDualCatenaryWitness_def (x : ℝ) :
    nondegenerateDualCatenaryWitness x =
      dualGraphCurve Real.cosh (fun t ↦ Real.cosh t + t - Real.tanh t)
        (fun t ↦ -t + sech t) x := rfl

@[simp, grind =] theorem realPart_nondegenerateDualCatenaryWitness (x : ℝ) :
    realPart (nondegenerateDualCatenaryWitness x) = vec2 x (Real.cosh x) := by
  simp [nondegenerateDualCatenaryWitness_def]

@[simp, grind =] theorem dualPart_nondegenerateDualCatenaryWitness (x : ℝ) :
    dualPart (nondegenerateDualCatenaryWitness x) =
      vec2 (Real.cosh x + x - Real.tanh x) (-x + sech x) := by
  simp [nondegenerateDualCatenaryWitness_def]

theorem nondegenerateDualCatenaryWitness_eq_catenaryProfile :
    nondegenerateDualCatenaryWitness = catenaryProfile 1 0 1 1 0 0 := by
  funext x
  apply dualSpace_ext
  · simp
  · simp only [dualPart_nondegenerateDualCatenaryWitness, dualPart_catenaryProfile, one_mul,
      add_zero, vec2_eq_iff]
    constructor <;> ring

/-- Explicit properties of `nondegenerateDualCatenaryWitness` on $[0, 1]$: admissibility,
half-plane positivity, normal transversality in direction $\mathbf{u} = (0, 1) +
\varepsilon (1, 0)$, variational stationarity as a dual catenary, and dual curvature
$\kappa_\gamma(0) = 1 - \varepsilon$. -/
theorem nondegenerateDualCatenaryWitness_spec :
    IsAdmissibleCurveOn 0 1 nondegenerateDualCatenaryWitness ∧
      (∀ t ∈ Set.Icc 0 1,
        realPart (nondegenerateDualCatenaryWitness t) ∈
          openHalfPlane (realPart (canonicalUnitDualVec 1))) ∧
      (∃ t ∈ Set.Icc 0 1,
        ⟪realUnitNormal 0 1 (fun s ↦ realPart (nondegenerateDualCatenaryWitness s)) t,
          realPart (canonicalUnitDualVec 1)⟫_ℝ ≠ 0) ∧
      IsDualCatenaryOn (canonicalUnitDualVec 1) 0 1 nondegenerateDualCatenaryWitness ∧
      (dualCurvature 0 1 nondegenerateDualCatenaryWitness 0).fst = 1 ∧
      (dualCurvature 0 1 nondegenerateDualCatenaryWitness 0).snd = -1 ∧
      (dualCurvature 0 1 nondegenerateDualCatenaryWitness 0).snd ≠ 0 := by
  have hcat : IsDualCatenaryOn (canonicalUnitDualVec 1) 0 1 nondegenerateDualCatenaryWitness := by
    rw [nondegenerateDualCatenaryWitness_eq_catenaryProfile]
    exact isDualCatenaryOn_catenaryProfile zero_lt_one 0 1 1 0 0 zero_lt_one
  have hcat₁ : IsDualAlphaCatenaryOn (canonicalUnitDualVec 1) 1 0 1
      nondegenerateDualCatenaryWitness :=
    (isDualCatenaryOn_iff _ _ _ _).mp hcat
  obtain ⟨hadm, hpos, _⟩ := (isDualAlphaCatenaryOn_iff _ _ _ _ _).mp hcat₁
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hy_sm : ContDiffOn ℝ ∞ Real.cosh (Icc 0 1) := Real.contDiff_cosh.contDiffOn
  have hd_cosh0 : derivWithin Real.cosh (Icc 0 1) 0 = 0 := by
    rw [(Real.hasDerivAt_cosh 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 h0), Real.sinh_zero]
  have hd_z0 : derivWithin (fun x : ℝ ↦ -x + sech x) (Icc 0 1) 0 = -1 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).neg.add (hasDerivAt_sech 0)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 h0)
    change derivWithin (fun x : ℝ ↦ -x + sech x) (Icc 0 1) 0 = _ at hd
    rw [hd, Real.tanh_zero, mul_zero, add_zero]
  have hN0 : realUnitNormal 0 1 (fun s ↦ vec2 s (Real.cosh s)) 0 = vec2 0 1 := by
    rw [realUnitNormal_vec2_graph zero_lt_one hy_sm h0, hd_cosh0]
    norm_num
  have hT0 : realUnitTangent 0 1 (fun s ↦ vec2 s (Real.cosh s)) 0 = vec2 1 0 := by
    rw [realUnitTangent_vec2_graph zero_lt_one hy_sm h0, hd_cosh0]
    norm_num
  have htrans : ∃ t ∈ Icc (0 : ℝ) 1,
      ⟪realUnitNormal 0 1 (fun s ↦ realPart (nondegenerateDualCatenaryWitness s)) t,
        realPart (canonicalUnitDualVec 1)⟫_ℝ ≠ 0 := by
    refine ⟨0, h0, ?_⟩
    simp only [realPart_nondegenerateDualCatenaryWitness, realPart_canonicalUnitDualVec, hN0,
      inner_vec2]
    norm_num
  have hγ_def : nondegenerateDualCatenaryWitness =
      dualGraphCurve Real.cosh (fun t ↦ Real.cosh t + t - Real.tanh t) (fun t ↦ -t + sech t) :=
    funext nondegenerateDualCatenaryWitness_def
  have hadm' : IsAdmissibleCurveOn 0 1
      (dualGraphCurve Real.cosh (fun t ↦ Real.cosh t + t - Real.tanh t) (fun t ↦ -t + sech t)) :=
    hγ_def ▸ hadm
  have hcat₁' : IsDualAlphaCatenaryOn (canonicalUnitDualVec 1) 1 0 1
      (dualGraphCurve Real.cosh (fun t ↦ Real.cosh t + t - Real.tanh t) (fun t ↦ -t + sech t)) :=
    hγ_def ▸ hcat₁
  have hcurv_eq := (isDualAlphaCatenaryOn_dualGraphCurve_iff_curvature_eq zero_lt_one one_ne_zero 1
    hadm' fun x _ ↦ Real.cosh_pos x).mp hcat₁' 0 h0
  rw [← hγ_def] at hcurv_eq
  have hNu : dualInner (dualUnitNormal 0 1 nondegenerateDualCatenaryWitness 0)
      (canonicalUnitDualVec 1) = dualNum 1 0 := by
    rw [hγ_def, dualUnitNormal_dualGraphCurve zero_lt_one hadm' h0, hd_z0, hN0, hT0, dualInner_eq]
    ext <;> simp [inner_vec2]
  have hγu : dualInner (nondegenerateDualCatenaryWitness 0) (canonicalUnitDualVec 1) =
      dualNum 1 1 := by
    rw [dualInner_eq]
    simp [inner_vec2]
  have hκ0 : dualCurvature 0 1 nondegenerateDualCatenaryWitness 0 = dualNum 1 (-1) := by
    rw [hcurv_eq, hNu, hγu, dual_mul_inv_eq one_ne_zero]
    ext <;> norm_num
  refine ⟨hadm, hpos, htrans, hcat, ?_, ?_, ?_⟩
  · rw [hκ0, fst_dualNum]
  · rw [hκ0, snd_dualNum]
  · rw [hκ0, snd_dualNum]; norm_num

/-- **Joint intended-domain non-vacuity for dual catenaries**: there exists an explicit dual
catenary $\gamma(x) = (x, \cosh x) + \varepsilon (\cosh x + x - \tanh x, -x + \mathrm{sech}\, x)$
on $[0, 1]$ simultaneously satisfying admissibility, half-plane positivity, normal transversality in
direction $\mathbf{u} = (0, 1) + \varepsilon (1, 0)$, variational stationarity, and genuinely
non-real dual curvature $\kappa_\gamma(0) = 1 - \varepsilon$. -/
theorem exists_nondegenerate_dualCatenary_witness :
    ∃ γ : ℝ → DualPlane,
      γ = dualGraphCurve Real.cosh (fun x ↦ Real.cosh x + x - Real.tanh x)
            (fun x ↦ -x + sech x) ∧
      IsAdmissibleCurveOn 0 1 γ ∧
      (∀ t ∈ Set.Icc 0 1,
        realPart (γ t) ∈ openHalfPlane (realPart (canonicalUnitDualVec 1))) ∧
      (∃ t ∈ Set.Icc 0 1,
        ⟪realUnitNormal 0 1 (fun s ↦ realPart (γ s)) t,
          realPart (canonicalUnitDualVec 1)⟫_ℝ ≠ 0) ∧
      IsDualCatenaryOn (canonicalUnitDualVec 1) 0 1 γ ∧
      (dualCurvature 0 1 γ 0).fst = 1 ∧
      (dualCurvature 0 1 γ 0).snd = -1 ∧
      (dualCurvature 0 1 γ 0).snd ≠ 0 :=
  ⟨nondegenerateDualCatenaryWitness, funext nondegenerateDualCatenaryWitness_def,
    nondegenerateDualCatenaryWitness_spec⟩

/-- Explicit properties of the reversed circular-arc $(-1)$-catenary
$\gamma(x) = \left(x, \sqrt{4 - x^2}\right) + \varepsilon \left(\sqrt{4 - x^2}, -x\right)$ on
$[-1, 1]$: it is a stationary dual $(-1)$-catenary in direction
$\mathbf{u} = (0, 1) + \varepsilon (1, 0)$ with $\kappa_\gamma(0) = -1/2$. -/
theorem reversed_negOneCatenary_semicircle_spec :
    IsDualAlphaCatenaryOn (canonicalUnitDualVec 1) (-1) (-1) 1
        (reversedCatenary 1 (fun x ↦ √(4 - x ^ 2))) ∧
      (dualCurvature (-1) 1 (reversedCatenary 1 (fun x ↦ √(4 - x ^ 2))) 0).fst = -(1 / 2) ∧
      (dualCurvature (-1) 1 (reversedCatenary 1 (fun x ↦ √(4 - x ^ 2))) 0).snd = 0 := by
  let γ : ℝ → DualPlane := reversedCatenary 1 (fun x ↦ √(4 - x ^ 2))
  have hab : (-1 : ℝ) < 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdom : ∀ x ∈ Icc (-1 : ℝ) 1, |x - 0| < 2 := fun x hx ↦ by
    rw [sub_zero, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcat₀ := isDualNegOneCatenaryOn_reversedCatenary_semicircle (by norm_num : (0 : ℝ) < 2)
    0 1 hab hdom
  have hy_eq : (fun x : ℝ ↦ √(2 ^ 2 - (x - 0) ^ 2)) = fun x ↦ √(4 - x ^ 2) :=
    funext fun x ↦ by congr 1; ring
  rw [hy_eq] at hcat₀
  have hcat : IsDualAlphaCatenaryOn (canonicalUnitDualVec 1) (-1) (-1) 1 γ := hcat₀
  have hadm : IsAdmissibleCurveOn (-1) 1 γ := ((isDualAlphaCatenaryOn_iff _ _ _ _ _).mp hcat).1
  have hy_sm : ContDiffOn ℝ ∞ (fun x : ℝ ↦ √(4 - x ^ 2)) (Icc (-1) 1) :=
    (contDiffOn_vec2_iff.mp (by simpa [γ] using hadm.contDiffOn_realPart)).2
  have hsnd : (dualCurvature (-1) 1 γ 0).snd = 0 :=
    snd_dualCurvature_reversedCatenary hab 1 hy_sm h0
  have hψ : IsRealAlphaCatenaryOn (vec2 0 1) (-1) (-1) 1 (fun x ↦ vec2 x √(4 - x ^ 2)) := by
    simpa [γ] using hcat.isRealAlphaCatenaryOn hab (neg_ne_zero.mpr one_ne_zero)
      (isUnitDualVec_canonicalUnitDualVec 1)
  obtain ⟨hψ_reg, hψ_pos, _⟩ := (isRealAlphaCatenaryOn_iff _ _ _ _ _).mp hψ
  have hκψ := (isRealAlphaCatenaryOn_iff_curvature hab (by simp : ‖vec2 0 1‖ = 1)
    hψ_reg hψ_pos).mp hψ 0 h0
  have hdy0 : derivWithin (fun x : ℝ ↦ √(4 - x ^ 2)) (Icc (-1) 1) 0 = 0 := by
    have hrad : HasDerivAt (fun x : ℝ ↦ 4 - x ^ 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).sub (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)
    have hsqd : HasDerivAt (fun x : ℝ ↦ √(4 - x ^ 2)) 0 0 :=
      (hrad.sqrt (by norm_num)).congr_deriv (by norm_num)
    exact hsqd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab 0 h0)
  have hsqrt4 : √(4 - (0 : ℝ) ^ 2) = 2 := by
    rw [show (4 - (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfst : (dualCurvature (-1) 1 γ 0).fst = -(1 / 2) := by
    dsimp only [γ]
    rw [dualCurvature_reversedCatenary hab 1 hy_sm h0, TrivSqZeroExt.fst_inl, hκψ,
      realUnitNormal_vec2_graph hab hy_sm h0, hdy0, hsqrt4]
    simp only [real_inner_smul_left, inner_vec2]
    norm_num
  exact ⟨hcat, hfst, hsnd⟩

/-- **Joint intended-domain non-vacuity for reversed $(-1)$-catenaries**: on $[-1, 1]$ with
$R = 2, m = 0, v = 1$, the reversed circular-arc curve
$\gamma(x) = \left(x, \sqrt{4 - x^2}\right) + \varepsilon \left(\sqrt{4 - x^2}, -x\right)$ is a
stationary dual $(-1)$-catenary in direction $\mathbf{u} = (0, 1) + \varepsilon (1, 0)$ whose dual
curvature at $x = 0$ has real part $-1/2$ and dual part $0$. -/
theorem exists_nondegenerate_reversed_negOneCatenary_witness :
    ∃ γ : ℝ → DualPlane,
      γ = reversedCatenary 1 (fun x ↦ √(4 - x ^ 2)) ∧
      IsDualAlphaCatenaryOn (canonicalUnitDualVec 1) (-1) (-1) 1 γ ∧
      (dualCurvature (-1) 1 γ 0).fst = -(1 / 2) ∧
      (dualCurvature (-1) 1 γ 0).snd = 0 :=
  ⟨reversedCatenary 1 (fun x ↦ √(4 - x ^ 2)), rfl, reversed_negOneCatenary_semicircle_spec⟩

end Papers.arxiv_2603_02107
