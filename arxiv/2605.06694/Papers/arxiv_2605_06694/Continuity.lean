module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Fabiano, Sedigheh Barootkoob,
   Hossein Lakzian, "Discontinuity at the fixed point in suprametric spaces", arXiv:2605.06694
   (v1), https://arxiv.org/abs/2605.06694v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Suprametric
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic

/-!
# Continuity Relaxations, $T$-Orbits, and Introductory Examples in Suprametric Spaces

This module formalizes the continuity and semicontinuity conditions along Picard orbits and the
foundational examples from Sections 1–2 of Fabiano, Barootkoob, and Lakzian (`arXiv:2605.06694v1`):

1. **$k$-continuity**: `Papers.arxiv_2605_06694.IsKContinuous`, persistence under increasing $k$,
   and deduction from Lipschitz continuity.
2. **$T$-orbits, displacement functional, orbital lower semicontinuity, and conditions $(C; k)$ /
   $(C)$**: `Papers.arxiv_2605_06694.orbitSet`, `Papers.arxiv_2605_06694.disp`,
   `Papers.arxiv_2605_06694.IsTOrbitallyContinuousAt`,
   `Papers.arxiv_2605_06694.IsTOrbitallyLowerSemicontinuousAt`,
   `Papers.arxiv_2605_06694.SatisfiesConditionCK`,
   `Papers.arxiv_2605_06694.SatisfiesConditionCAt`, and their implications.
3. **Section 1 examples**: Berzig's quadratic-linear suprametric deformation and
   Istrătescu's order-2 convex contraction $T(x) = (x^2 + 1/2)^2$ on $[0, 1]$ that fails to be a
   Banach contraction.

## Main declarations

- `Papers.arxiv_2605_06694.IsKContinuous`, `Papers.arxiv_2605_06694.IsKContinuous.succ`,
  `Papers.arxiv_2605_06694.isKContinuous_one_of_lipschitz`.
- `Papers.arxiv_2605_06694.orbitSet`, `Papers.arxiv_2605_06694.disp`,
  `Papers.arxiv_2605_06694.IsTOrbitallyContinuousAt`,
  `Papers.arxiv_2605_06694.IsTOrbitallyLowerSemicontinuousAt`,
  `Papers.arxiv_2605_06694.SatisfiesConditionCK`,
  `Papers.arxiv_2605_06694.SatisfiesConditionCAt`.
- `Papers.arxiv_2605_06694.berzig_mulAdd_example`, `Papers.arxiv_2605_06694.istratescuMap`,
  `Papers.arxiv_2605_06694.istratescuMap_convex_order_two`,
  `Papers.arxiv_2605_06694.istratescuMap_not_contraction`.

## Source correspondence

- `supra-net-nsh.tex`:
  - Lines 90–103: `Suprametric.IsSuprametric`,
    `Papers.arxiv_2605_06694.berzig_mulAdd_example`.
  - Lines 118–139 (Istrătescu convex contraction of order 2 & example):
    `Papers.arxiv_2605_06694.istratescuMap`,
    `Papers.arxiv_2605_06694.istratescuMap_identity`,
    `Papers.arxiv_2605_06694.istratescuMap_convex_order_two`,
    `Papers.arxiv_2605_06694.istratescuMap_not_contraction`.
  - Lines 149–154 ($k$-continuity): `Papers.arxiv_2605_06694.IsKContinuous`.
  - Lines 191–203 (`\label{D4}`, condition $(C; k)$): `Papers.arxiv_2605_06694.orbitSet`,
    `Papers.arxiv_2605_06694.disp`, `Papers.arxiv_2605_06694.IsTOrbitallyContinuousAt`,
    `Papers.arxiv_2605_06694.IsTOrbitallyLowerSemicontinuousAt`,
    `Papers.arxiv_2605_06694.SatisfiesConditionCK`.
  - Line 233 (condition $(C)$): `Papers.arxiv_2605_06694.SatisfiesConditionCAt`.

## Formalization Notes

  - In Example `\ref{Berzig1}` (`supra-net-nsh.tex`, lines 100–103), the paper states that
    $\delta^\lambda(x, y) = d(x, y)(d(x, y) + \lambda)$ is a suprametric with constant
    $\rho = 2/\lambda$ for all $\lambda > 0$; this holds for $\lambda \ge 1$, whereas for
    $0 < \lambda < 1$ the sharp suprametric constant is $\rho = 2/\lambda^2$
    (`berzig_mulAdd_two_div_not_suprametric`; see `README.md#formalization-notes`).
  - In Istrătescu's example on $X = [0, 1]$ (`supra-net-nsh.tex`, lines 130–139), the source writes
    $T(x) = (x^2 + 1/2)^2$, which does not map $[0, 1]$ into $[0, 1]$ ($T(1) = 9/4 > 1$) nor
    satisfy the claimed identity on line 137; we record $T(1) > 1$ and formalize the intended
    self-mapping $T(x) = x^2 / 2$ on $[0, 1]$, which is an order-2 convex contraction that is not
    a Banach contraction for any $\alpha < 1$ (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Function Set Suprametric
open scoped Topology ENNReal

namespace Papers.arxiv_2605_06694

/-! ### $k$-Continuity, $T$-Orbits, and Conditions $(C; k)$ / $(C)$ -/

section ContinuityDefinitions

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is *$k$-continuous* ($k \ge 1$) with respect to $d$ if for every
sequence $(y_n)$ in $X$, $d$-convergence $T^{k-1} y_n \to z$ implies $T^k y_n \to T z$. -/
def IsKContinuous (d : X → X → ℝ) (k : ℕ) (T : X → X) : Prop :=
  1 ≤ k ∧ ∀ (y : ℕ → X) (z : X),
    ConvergesTo d (fun n ↦ T^[k - 1] (y n)) z → ConvergesTo d (fun n ↦ T^[k] (y n)) (T z)

/-- Definitional unfolding of `IsKContinuous`. -/
lemma isKContinuous_def (d : X → X → ℝ) (k : ℕ) (T : X → X) :
    IsKContinuous d k T =
      (1 ≤ k ∧ ∀ (y : ℕ → X) (z : X),
        ConvergesTo d (fun n ↦ T^[k - 1] (y n)) z → ConvergesTo d (fun n ↦ T^[k] (y n)) (T z)) :=
  rfl

/-- Unfolding characterization of `IsKContinuous`. -/
@[simp, grind =]
lemma isKContinuous_iff {d : X → X → ℝ} {k : ℕ} {T : X → X} :
    IsKContinuous d k T ↔
      1 ≤ k ∧ ∀ (y : ℕ → X) (z : X),
        ConvergesTo d (fun n ↦ T^[k - 1] (y n)) z → ConvergesTo d (fun n ↦ T^[k] (y n)) (T z) :=
  Iff.rfl

/-- If $T$ is $k$-continuous, then $T$ is also $(k + 1)$-continuous. -/
theorem IsKContinuous.succ {d : X → X → ℝ} {k : ℕ} {T : X → X} (h : IsKContinuous d k T) :
    IsKContinuous d (k + 1) T := by
  rcases h with ⟨hk, hcont⟩
  refine ⟨Nat.le_add_right_of_le hk, fun y z hy ↦ ?_⟩
  have h1 : ∀ n : ℕ, T^[k] (y n) = T^[k - 1] (T (y n)) := by
    intro n
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk) with ⟨m, rfl⟩
    simp [Function.iterate_succ_apply]
  have h2 : ∀ n : ℕ, T^[k + 1] (y n) = T^[k] (T (y n)) := fun n ↦
    Function.iterate_succ_apply T k (y n)
  have hy' : ConvergesTo d (fun n ↦ T^[k - 1] (T (y n))) z := by
    simpa [h1] using hy
  simpa [h2] using hcont (fun n ↦ T (y n)) z hy'

/-- Every Lipschitz self-mapping on a suprametric space is $1$-continuous. -/
theorem isKContinuous_one_of_lipschitz {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {L : ℝ} (hL : 0 ≤ L) {T : X → X} (hT : ∀ x y, d (T x) (T y) ≤ L * d x y) :
    IsKContinuous d 1 T := by
  refine ⟨le_rfl, fun y z hy ↦ ?_⟩
  rw [hd.convergesTo_iff_eps] at hy ⊢
  intro ε hε
  have hL1 : 0 < L + 1 := by linarith
  rcases hy (ε / (L + 1)) (div_pos hε hL1) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hyn : d (y n) z < ε / (L + 1) := by simpa using hN n hn
  simp only [Function.iterate_one]
  calc
    d (T (y n)) (T z) ≤ L * d (y n) z := hT (y n) z
    _ ≤ (L + 1) * d (y n) z := mul_le_mul_of_nonneg_right (by linarith) (hd.nonneg _ _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hyn hL1
    _ = ε := mul_div_cancel₀ ε hL1.ne'

/-- The forward $T$-orbit $O(x; \infty) = \{T^n x : n \in \mathbb{N}\}$. -/
def orbitSet (T : X → X) (x : X) : Set X := Set.range (fun n : ℕ ↦ T^[n] x)

/-- Definitional unfolding of `orbitSet`. -/
lemma orbitSet_def (T : X → X) (x : X) :
    orbitSet T x = Set.range (fun n : ℕ ↦ T^[n] x) := rfl

/-- Membership characterization for `orbitSet`. -/
@[simp, grind =]
lemma mem_orbitSet_iff {T : X → X} {x y : X} :
    y ∈ orbitSet T x ↔ ∃ n : ℕ, T^[n] x = y := Iff.rfl

/-- Every iterate $T^n x$ lies in `orbitSet T x`. -/
lemma iterate_mem_orbitSet (T : X → X) (x : X) (n : ℕ) : T^[n] x ∈ orbitSet T x := ⟨n, rfl⟩

/-- The displacement functional $\mathfrak{D}(x) = d(x, T x)$. -/
def disp (d : X → X → ℝ) (T : X → X) (x : X) : ℝ := d x (T x)

/-- Definitional unfolding of `disp`. -/
lemma disp_def (d : X → X → ℝ) (T : X → X) : disp d T = fun x ↦ d x (T x) := rfl

/-- Pointwise evaluation of `disp`. -/
@[simp, grind =]
lemma disp_apply (d : X → X → ℝ) (T : X → X) (x : X) : disp d T x = d x (T x) := rfl

/-- Nonnegativity of `disp` on a suprametric space. -/
lemma disp_nonneg {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) (T : X → X) (x : X) :
    0 ≤ disp d T x := hd.nonneg x (T x)

/-- Vanishing of `disp` characterizes fixed points of $T$. -/
lemma disp_eq_zero_iff {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) (T : X → X) (x : X) :
    disp d T x = 0 ↔ T x = x := by
  rw [disp_apply, hd.eq_zero_iff, eq_comm]

/-- $T$ is *$T$-orbitally continuous at $x_0$* if every $d$-convergent sequence $(y_n)$ in
$O(x_0; \infty)$ with $y_n \to z$ satisfies $T y_n \to T z$. -/
def IsTOrbitallyContinuousAt (d : X → X → ℝ) (T : X → X) (x₀ : X) : Prop :=
  ∀ (y : ℕ → X) (z : X),
    (∀ n, y n ∈ orbitSet T x₀) → ConvergesTo d y z → ConvergesTo d (fun n ↦ T (y n)) (T z)

/-- A nonnegative real function $f : X \to \mathbb{R}$ is *$T$-orbitally lower semi-continuous
at $x_0$* if for every sequence $(y_n)$ in $O(x_0; \infty)$ with $y_n \to z$,
$f(z) \le \liminf_{n \to \infty} f(y_n)$ in $[0, \infty]$. -/
def IsTOrbitallyLowerSemicontinuousAt (d : X → X → ℝ) (T : X → X) (f : X → ℝ) (x₀ : X) : Prop :=
  ∀ (y : ℕ → X) (z : X),
    (∀ n, y n ∈ orbitSet T x₀) → ConvergesTo d y z →
      ENNReal.ofReal (f z) ≤ Filter.liminf (fun n ↦ ENNReal.ofReal (f (y n))) Filter.atTop

/-- Condition $(C; k)$: there exists $k \ge 0$ such that $y_n \to z$ implies
$\mathfrak{D}(z) \le k \cdot \limsup_{n \to \infty} \mathfrak{D}(y_n)$ in $[0, \infty]$. -/
def SatisfiesConditionCK (d : X → X → ℝ) (k : ℝ) (T : X → X) : Prop :=
  0 ≤ k ∧ ∀ (y : ℕ → X) (z : X),
    ConvergesTo d y z →
      ENNReal.ofReal (disp d T z) ≤
        ENNReal.ofReal k * Filter.limsup (fun n ↦ ENNReal.ofReal (disp d T (y n))) Filter.atTop

/-- Condition $(C)$ along the orbit of $x_0$: for every sequence $(y_n) \subseteq O(x_0; \infty)$
with $y_n \to z$ and $\mathfrak{D}(y_n) \to 0$, we have $T z = z$. -/
def SatisfiesConditionCAt (d : X → X → ℝ) (T : X → X) (x₀ : X) : Prop :=
  ∀ (y : ℕ → X) (z : X),
    (∀ n, y n ∈ orbitSet T x₀) → ConvergesTo d y z →
      Tendsto (fun n ↦ disp d T (y n)) atTop (𝓝 0) → T z = z

/-- Condition $(C; k)$ implies condition $(C)$ at every initial point $x_0 \in X$. -/
theorem satisfiesConditionCAt_of_conditionCK {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) {k : ℝ} {T : X → X} (hck : SatisfiesConditionCK d k T) (x₀ : X) :
    SatisfiesConditionCAt d T x₀ := by
  intro y z _ hy hdisp
  have hlim0 : Tendsto (fun n ↦ ENNReal.ofReal (disp d T (y n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hdisp
  have hlimsup : Filter.limsup (fun n ↦ ENNReal.ofReal (disp d T (y n))) Filter.atTop = 0 :=
    hlim0.limsup_eq
  have hle : ENNReal.ofReal (disp d T z) ≤ 0 := by
    calc
      ENNReal.ofReal (disp d T z) ≤
          ENNReal.ofReal k * Filter.limsup (fun n ↦ ENNReal.ofReal (disp d T (y n))) Filter.atTop :=
        hck.2 y z hy
      _ = ENNReal.ofReal k * 0 := by rw [hlimsup]
      _ = 0 := mul_zero _
  have h0 : disp d T z = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)) (disp_nonneg hd T z)
  exact (disp_eq_zero_iff hd T z).mp h0

/-- $T$-orbital lower semicontinuity of the displacement functional $\mathfrak{D}(x) = d(x, T x)$ at
$x_0$ implies condition $(C)$ at $x_0$. -/
theorem satisfiesConditionCAt_of_orbitallyLsc {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) {T : X → X} {x₀ : X}
    (hlsc : IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) :
    SatisfiesConditionCAt d T x₀ := by
  intro y z horb hy hdisp
  have hlim0 : Tendsto (fun n ↦ ENNReal.ofReal (disp d T (y n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hdisp
  have hliminf : Filter.liminf (fun n ↦ ENNReal.ofReal (disp d T (y n))) Filter.atTop = 0 :=
    hlim0.liminf_eq
  have hle : ENNReal.ofReal (disp d T z) ≤ 0 := by
    calc
      ENNReal.ofReal (disp d T z) ≤
          Filter.liminf (fun n ↦ ENNReal.ofReal (disp d T (y n))) Filter.atTop :=
        hlsc y z horb hy
      _ = 0 := hliminf
  have h0 : disp d T z = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)) (disp_nonneg hd T z)
  exact (disp_eq_zero_iff hd T z).mp h0

end ContinuityDefinitions

/-! ### Section 1 Examples: Berzig Suprametric and Istrătescu Order-2 Convex Contraction -/

section IntroductoryExamples

/-- Berzig's quadratic-linear suprametric example: on any metric space $(X, d)$,
$\delta^\lambda(x, y) = d(x, y)(d(x, y) + \lambda)$ is a suprametric with constant $2/\lambda^2$ for
every $\lambda > 0$, and with constant $2/\lambda$ whenever $\lambda \ge 1$. -/
theorem berzig_mulAdd_example {X : Type*} [MetricSpace X] {lam : ℝ} (hlam : 0 < lam) :
    IsSuprametric (2 / lam ^ 2) (mulAddDist lam (dist : X → X → ℝ)) ∧
      (1 ≤ lam → IsSuprametric (2 / lam) (mulAddDist lam (dist : X → X → ℝ))) :=
  ⟨isSuprametric_mulAddDist_dist hlam,
    fun h1 ↦ isSuprametric_mulAddDist_of_one_le h1 isSuprametric_dist⟩

/-- Counterexample showing that $\delta^\lambda(x, y) = |x - y|(|x - y| + \lambda)$ on $\mathbb{R}$
with $\lambda = 1/2 \in (0, 1)$ does not satisfy the suprametric triangle inequality with constant
$\rho = 2 / \lambda = 4$ (evaluated at $x = 0, y = 1/5, z = 1/10$, where $7/50 > 84/625$). -/
theorem berzig_mulAdd_two_div_not_suprametric :
    ¬ IsSuprametric (2 / (1 / 2 : ℝ)) (mulAddDist (1 / 2 : ℝ) (dist : ℝ → ℝ → ℝ)) := by
  intro h
  have htri := h.triangle 0 (1 / 5) (1 / 10)
  simp only [mulAddDist_apply, Real.dist_eq] at htri
  norm_num at htri

/-- Witness that the raw polynomial $x \mapsto (x^2 + 1/2)^2$ printed on line 133 of
`supra-net-nsh.tex` maps $1 \in [0, 1]$ outside $[0, 1]$. -/
theorem istratescu_printed_formula_not_self_map :
    (1 : ℝ) < ((1 : ℝ) ^ 2 + 1 / 2) ^ 2 := by
  norm_num

/-- Istrătescu's self-mapping $T(x) = x^2 / 2$ on $[0, 1]$ (`supra-net-nsh.tex`, lines 130–139,
corrected self-mapping on $[0, 1]$). -/
noncomputable def istratescuMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 ^ 2 / 2, by
    refine ⟨by positivity, ?_⟩
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx1 : x.1 ≤ 1 := x.2.2
    nlinarith⟩

/-- Real value of `istratescuMap`. -/
@[simp, grind =]
lemma istratescuMap_val (x : Set.Icc (0 : ℝ) 1) :
    (istratescuMap x).1 = x.1 ^ 2 / 2 := rfl

/-- Exact algebraic factorization for $T^2$ on Istrătescu's map $T(x) = x^2 / 2$:
$d(T^2 x, T^2 y) = \frac{x^2 + y^2}{4} d(T x, T y)$. -/
theorem istratescuMap_identity (x y : Set.Icc (0 : ℝ) 1) :
    dist (istratescuMap (istratescuMap x)) (istratescuMap (istratescuMap y)) =
      ((x.1 ^ 2 + y.1 ^ 2) / 4) * dist (istratescuMap x) (istratescuMap y) := by
  have hx0 : 0 ≤ x.1 := x.2.1
  have hy0 : 0 ≤ y.1 := y.2.1
  have hfac :
      (istratescuMap x).1 ^ 2 / 2 - (istratescuMap y).1 ^ 2 / 2 =
        ((x.1 ^ 2 + y.1 ^ 2) / 4) * (x.1 ^ 2 / 2 - y.1 ^ 2 / 2) := by
    rw [istratescuMap_val, istratescuMap_val]
    ring
  simp only [Subtype.dist_eq, Real.dist_eq]
  change |(istratescuMap x).1 ^ 2 / 2 - (istratescuMap y).1 ^ 2 / 2| =
    ((x.1 ^ 2 + y.1 ^ 2) / 4) * |x.1 ^ 2 / 2 - y.1 ^ 2 / 2|
  rw [hfac, abs_mul, abs_of_nonneg (by positivity)]

/-- Istrătescu's map $T(x) = x^2 / 2$ on $[0, 1]$ is a convex contraction of order $2$ with
$a = 1/2$, $b = 1/4$ ($a + b = 3/4 < 1$). -/
theorem istratescuMap_convex_order_two (x y : Set.Icc (0 : ℝ) 1) :
    dist (istratescuMap (istratescuMap x)) (istratescuMap (istratescuMap y)) ≤
      (1 / 2 : ℝ) * dist (istratescuMap x) (istratescuMap y) + (1 / 4 : ℝ) * dist x y := by
  rw [istratescuMap_identity]
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  have hy0 : 0 ≤ y.1 := y.2.1
  have hy1 : y.1 ≤ 1 := y.2.2
  have hc1 : (x.1 ^ 2 + y.1 ^ 2) / 4 ≤ 1 / 2 := by nlinarith
  have hle1 : ((x.1 ^ 2 + y.1 ^ 2) / 4) * dist (istratescuMap x) (istratescuMap y) ≤
      (1 / 2 : ℝ) * dist (istratescuMap x) (istratescuMap y) :=
    mul_le_mul_of_nonneg_right hc1 dist_nonneg
  linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * dist x y by positivity]

/-- Istrătescu's map $T(x) = x^2 / 2$ on $[0, 1]$ is not a Banach contraction for any $\alpha < 1$:
for every $\alpha < 1$, there exist $x, y \in [0, 1]$ with $\alpha d(x, y) < d(T x, T y)$. -/
theorem istratescuMap_not_contraction {α : ℝ} (hα : α < 1) :
    ∃ x y : Set.Icc (0 : ℝ) 1, α * dist x y < dist (istratescuMap x) (istratescuMap y) := by
  by_cases hα0 : α ≤ 0
  · refine ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      istratescuMap_val, istratescuMap_val]
    norm_num
    linarith
  · push Not at hα0
    set yval : ℝ := max (1 / 2) α
    have hy0 : 0 ≤ yval := le_trans (by norm_num) (le_max_left _ _)
    have hy1 : yval ≤ 1 := max_le (by norm_num) hα.le
    refine ⟨⟨1, by norm_num⟩, ⟨yval, ⟨hy0, hy1⟩⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      istratescuMap_val, istratescuMap_val]
    have hlt1 : yval < 1 := max_lt (by norm_num) hα
    have hpos : 0 < 1 - yval := by linarith
    rw [abs_of_pos hpos, abs_of_pos (by nlinarith : 0 < 1 ^ 2 / 2 - yval ^ 2 / 2)]
    have hyα : α ≤ yval := le_max_right _ _
    have havg : α < (1 + yval) / 2 := by linarith
    have hfac : 1 ^ 2 / 2 - yval ^ 2 / 2 = ((1 + yval) / 2) * (1 - yval) := by ring
    rw [hfac]
    exact mul_lt_mul_of_pos_right havg hpos

end IntroductoryExamples

end Papers.arxiv_2605_06694
