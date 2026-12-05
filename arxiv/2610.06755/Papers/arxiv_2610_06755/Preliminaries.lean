module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Preliminaries: XOR Games, Strategies, and the Grothendieck Game

This module formalizes Section 2 of arXiv:2610.06755v1 on two-player
XOR games over measurable question spaces, deterministic/classical/quantum/vector strategies, and
the $n$-dimensional Grothendieck game $G_n$:

1. **Unit Sphere, Normalized Uniform Measure, and Sign Function**:
   - `Sphere n`: the Euclidean unit sphere $S^{n-1} \subset \mathbb{R}^n$.
   - `sigmaMeasure n`: the normalized uniform probability measure $\sigma_n$ on $S^{n-1}$.
   - `sgn`: the binary sign function $\mathrm{sgn} : \mathbb{R} \to \{\pm 1\}$ with
     $\mathrm{sgn}(0) = 1$.
2. **XOR Games and Strategies**:
   - `XORGame`: two-player XOR games $G = (\mathcal{X}, \mathcal{Y}, V, \mu, \pi)$ with measurable
     question spaces, reference measure $\mu$, probability density $\pi$, and binary predicate $g$.
   - `DetStrategy`, `XORGame.detBias`, `XORGame.detWinProb`, `XORGame.optDetBias`: deterministic
     strategies and deterministic bias $\beta_{\mathrm{det}}(G)$.
   - `ClassicalStrategy`, `XORGame.classicalBias`, `XORGame.optClassicalBias`,
     `XORGame.optClassicalBias_eq_optDetBias`: classical strategies with shared randomness and the
     equality $\beta_{\mathrm{cl}}(G) = \beta_{\mathrm{det}}(G)$.
   - `QuantumStrategy`, `QuantumStrategy.corr`, `QuantumStrategy.aliceVec`,
     `QuantumStrategy.bobVec`, `XORGame.quantumBias`, `XORGame.optQuantumBias`: finite-dimensional
     quantum strategies $S = (A, B, |\psi\rangle)$ and quantum bias $\beta_{\mathrm{q}}(G)$.
   - `VectorStrategy`, `VectorStrategy.corr`, `XORGame.vectorBias`, `XORGame.optVectorBias`:
     unit-sphere vector strategies $a : \mathcal{X} \to S^{N-1}$, $b : \mathcal{Y} \to S^{N-1}$
     and vector bias $\beta_{\mathrm{vec}}(G)$.
   - `XORGame.IsEpsOptimalDet`, `XORGame.IsEpsOptimalClassical`, `XORGame.IsEpsOptimalQuantum`,
     `XORGame.IsEpsOptimalVector`: $\varepsilon$-optimality of strategies.
3. **The Grothendieck Game $G_n$ and Normalization Constant $z_n$**:
   - `zConst`, `zConst_pos`, `zConst_one`, `zConst_two`, `integral_abs_eval_sigmaMeasure`,
     `integral_abs_inner_sigmaMeasure`, `integral_prod_abs_inner_sigmaMeasure`: the spherical
     absolute projection moment $z_n = \mathbb{E}_{x \sim \sigma_n}[|\langle x, c \rangle|] =
     \frac{\Gamma(n/2)}{\sqrt{\pi}\,\Gamma((n+1)/2)}$.
   - `grothendieckGame`, `grothendieckGame_π_mul_g`, `grothendieckGame_detBias_eq`,
     `grothendieckGame_vectorBias_eq`, `grothendieckGame_quantumBias_eq`: the Grothendieck game
     $G_n$ on $S^{n-1} \times S^{n-1}$ and its bilinear inner-product bias formulas.

## Source correspondence

- `preliminaries.tex`:
  - Section 2.1 (lines 22–133): `XORGame`, `DetStrategy`, `ClassicalStrategy`, `QuantumStrategy`,
    `VectorStrategy`, `XORGame.IsEpsOptimalClassical`,
    `XORGame.IsEpsOptimalQuantum`, `XORGame.IsEpsOptimalVector`.
  - Section 2.2 (lines 134–150): `Sphere`, `sigmaMeasure`, `sgn`, `zConst`,
    `integral_abs_eval_sigmaMeasure`, `integral_abs_inner_sigmaMeasure`,
    `integral_prod_abs_inner_sigmaMeasure`, `grothendieckGame`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2610_06755

/-! ### 1. Unit Sphere, Uniform Spherical Measure, and Binary Sign Function -/

/-- The unit sphere $S^{n-1} = \{x \in \mathbb{R}^n : \|x\|_2 = 1\}$ in $n$-dimensional Euclidean
space. -/
abbrev Sphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The normalized uniform probability measure $\sigma_n$ on the unit sphere $S^{n-1}$. -/
noncomputable abbrev sigmaMeasure (n : ℕ) : Measure (Sphere n) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Every point on `Sphere n` has Euclidean norm equal to $1$. -/
lemma norm_coe_sphere {n : ℕ} (x : Sphere n) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 :=
  norm_eq_of_mem_sphere x

/-- The real inner product of any point on `Sphere n` with itself equals $1$. -/
lemma inner_coe_sphere_self {n : ℕ} (x : Sphere n) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_sphere, one_pow]

/-- The absolute value of the inner product of any two points on `Sphere n` is at most $1$. -/
lemma abs_inner_coe_sphere_le_one {n : ℕ} (x y : Sphere n) :
    |⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ| ≤ 1 := by
  calc |⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ|
      ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ * ‖(y : EuclideanSpace ℝ (Fin n))‖ :=
        abs_real_inner_le_norm _ _
    _ = 1 := by simp

/-- For $n \ge 1$, the uniform measure `sigmaMeasure n` on $S^{n-1}$ is a probability measure. -/
lemma isProbabilityMeasure_sigmaMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (sigmaMeasure n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  infer_instance

/-- The binary sign function $\mathrm{sgn} : \mathbb{R} \to \{\pm 1\}$ with the convention
$\mathrm{sgn}(t) = 1$ for $t \ge 0$ (in particular $\mathrm{sgn}(0) = 1$) and
$\mathrm{sgn}(t) = -1$ for $t < 0$. -/
noncomputable def sgn (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Definitional expansion of `sgn`. -/
lemma sgn_def (t : ℝ) : sgn t = if 0 ≤ t then 1 else -1 :=
  rfl

/-- At zero, $\mathrm{sgn}(0) = 1$. -/
@[simp, grind =]
lemma sgn_zero : sgn 0 = 1 := by
  simp [sgn]

/-- For $t \ge 0$, $\mathrm{sgn}(t) = 1$. -/
lemma sgn_of_nonneg {t : ℝ} (ht : 0 ≤ t) : sgn t = 1 := by
  simp [sgn, ht]

/-- For $t > 0$, $\mathrm{sgn}(t) = 1$. -/
lemma sgn_of_pos {t : ℝ} (ht : 0 < t) : sgn t = 1 :=
  sgn_of_nonneg ht.le

/-- For $t < 0$, $\mathrm{sgn}(t) = -1$. -/
lemma sgn_of_neg {t : ℝ} (ht : t < 0) : sgn t = -1 := by
  have hnot : ¬ (0 ≤ t) := not_le.mpr ht
  simp [sgn, hnot]

/-- The binary sign function `sgn` is Borel measurable. -/
@[fun_prop]
lemma measurable_sgn : Measurable sgn :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The binary sign function takes only the values $1$ and $-1$. -/
lemma sgn_eq_one_or_neg_one (t : ℝ) : sgn t = 1 ∨ sgn t = -1 := by
  unfold sgn
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For every real number $t$, $|\mathrm{sgn}(t)| = 1$. -/
@[simp, grind =]
lemma abs_sgn (t : ℝ) : |sgn t| = 1 := by
  rcases sgn_eq_one_or_neg_one t with h | h <;> simp [h]

/-- For every real number $t$, $\mathrm{sgn}(t) \cdot \mathrm{sgn}(t) = 1$. -/
@[simp, grind =]
lemma sgn_mul_self (t : ℝ) : sgn t * sgn t = 1 := by
  rcases sgn_eq_one_or_neg_one t with h | h <;> simp [h]

/-- For every real number $t$, $\mathrm{sgn}(t)^2 = 1$. -/
@[simp, grind =]
lemma sgn_sq (t : ℝ) : sgn t ^ 2 = 1 := by
  rw [sq, sgn_mul_self]

/-- Decomposing a real number into its absolute value times its binary sign:
$|t| \cdot \mathrm{sgn}(t) = t$. -/
@[simp, grind =]
lemma abs_mul_sgn (t : ℝ) : |t| * sgn t = t := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, sgn_of_nonneg ht, mul_one]
  · have ht' : t < 0 := not_le.mp ht
    rw [abs_of_neg ht', sgn_of_neg ht', mul_neg_one, neg_neg]

/-- Decomposing a real number into its binary sign times its absolute value:
$\mathrm{sgn}(t) \cdot |t| = t$. -/
@[simp, grind =]
lemma sgn_mul_abs (t : ℝ) : sgn t * |t| = t := by
  rw [mul_comm, abs_mul_sgn]

/-! ### 2. XOR Games and Deterministic, Classical, Quantum, and Vector Strategies -/

/-- A two-player XOR game $G = (\mathcal{X}, \mathcal{Y}, V, \mu, \pi)$ with measurable question
spaces $\mathcal{X}$ and $\mathcal{Y}$, a reference measure $\mu$ on $\mathcal{X} \times
\mathcal{Y}$, a measurable nonnegative probability density $\pi : \mathcal{X} \times \mathcal{Y}
\to [0, \infty)$ integrating to $1$ with respect to $\mu$, and a measurable target sign function
$g : \mathcal{X} \times \mathcal{Y} \to \{\pm 1\}$. -/
structure XORGame (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  /-- The reference measure on the joint question space $\mathcal{X} \times \mathcal{Y}$. -/
  μ : Measure (X × Y)
  /-- The question probability density with respect to $\mu$. -/
  π : X × Y → ℝ
  /-- The target XOR sign predicate $g : \mathcal{X} \times \mathcal{Y} \to \{\pm 1\}$. -/
  g : X × Y → ℝ
  /-- Measurability of the question density $\pi$. -/
  measurable_π : Measurable π
  /-- Pointwise nonnegativity of the question density $\pi$. -/
  nonneg_π : ∀ p, 0 ≤ π p
  /-- Normalization $\int \pi \, d\mu = 1$ of the question density. -/
  integral_π : ∫ p, π p ∂μ = 1
  /-- Bochner integrability of $\pi$ with respect to $\mu$. -/
  integrable_π : Integrable π μ
  /-- Measurability of the target sign predicate $g$. -/
  measurable_g : Measurable g
  /-- The target predicate $g$ takes values in $\{\pm 1\}$. -/
  abs_g : ∀ p, |g p| = 1

section XORGameStrategies

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The XOR winning predicate $V(a, b \mid x, y) = \frac{1}{2}(1 + a b g(x, y))$. -/
noncomputable def XORGame.winPred (G : XORGame X Y) (a b : ℝ) (p : X × Y) : ℝ :=
  (1 + a * b * G.g p) / 2

/-- Evaluation of the XOR winning predicate `XORGame.winPred`. -/
@[simp, grind =]
lemma XORGame.winPred_apply (G : XORGame X Y) (a b : ℝ) (p : X × Y) :
    G.winPred a b p = (1 + a * b * G.g p) / 2 :=
  rfl

/-- Helper lemma: for any measurable correlation function $c : \mathcal{X} \times \mathcal{Y} \to
\mathbb{R}$ bounded in absolute value by $1$, the weighted payoff $\pi(p) g(p) c(p)$ is integrable
with respect to $\mu$. -/
private lemma XORGame.integrable_π_mul_g_mul (G : XORGame X Y) {c : X × Y → ℝ}
    (hc_meas : Measurable c) (hc_abs : ∀ p, |c p| ≤ 1) :
    Integrable (fun p ↦ G.π p * G.g p * c p) G.μ := by
  refine G.integrable_π.mono'
    ((G.measurable_π.mul G.measurable_g).mul hc_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (G.nonneg_π p), G.abs_g p, mul_one]
  exact mul_le_of_le_one_right (G.nonneg_π p) (hc_abs p)

/-- Helper lemma: for any measurable correlation function $c : \mathcal{X} \times \mathcal{Y} \to
\mathbb{R}$ bounded in absolute value by $1$, the integral $\int \pi(p) g(p) c(p) \, d\mu(p)$ has
absolute value at most $1$. -/
private lemma XORGame.abs_integral_π_mul_g_mul_le_one (G : XORGame X Y) {c : X × Y → ℝ}
    (hc_abs : ∀ p, |c p| ≤ 1) :
    |∫ p, G.π p * G.g p * c p ∂G.μ| ≤ 1 := by
  calc |∫ p, G.π p * G.g p * c p ∂G.μ|
      ≤ ∫ p, |G.π p * G.g p * c p| ∂G.μ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun p ↦ G.π p * G.g p * c p)
    _ ≤ ∫ p, G.π p ∂G.μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          G.integrable_π (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (G.nonneg_π p), G.abs_g p, mul_one]
        exact mul_le_of_le_one_right (G.nonneg_π p) (hc_abs p)
    _ = 1 := G.integral_π

end XORGameStrategies

/-- A deterministic strategy $S = (a, b)$ for an XOR game on $\mathcal{X} \times \mathcal{Y}$
consists of measurable functions $a : \mathcal{X} \to \{\pm 1\}$ and
$b : \mathcal{Y} \to \{\pm 1\}$. -/
structure DetStrategy (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  /-- Alice's deterministic response map $a : \mathcal{X} \to \{\pm 1\}$. -/
  a : X → ℝ
  /-- Bob's deterministic response map $b : \mathcal{Y} \to \{\pm 1\}$. -/
  b : Y → ℝ
  /-- Measurability of Alice's response map $a$. -/
  measurable_a : Measurable a
  /-- Measurability of Bob's response map $b$. -/
  measurable_b : Measurable b
  /-- Alice's outputs lie in $\{\pm 1\}$. -/
  abs_a : ∀ x, |a x| = 1
  /-- Bob's outputs lie in $\{\pm 1\}$. -/
  abs_b : ∀ y, |b y| = 1

/-- The constant deterministic strategy in which both Alice and Bob always output $+1$. -/
def DetStrategy.constOne (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    DetStrategy X Y where
  a _ := 1
  b _ := 1
  measurable_a := measurable_const
  measurable_b := measurable_const
  abs_a _ := abs_one
  abs_b _ := abs_one

section XORGameStrategies

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

instance : Inhabited (DetStrategy X Y) :=
  ⟨DetStrategy.constOne X Y⟩

/-- The bias $\beta(G, S) = \mathbb{E}_{(x, y) \sim \pi}[g(x, y) a(x) b(y)]$ of a deterministic
strategy $S = (a, b)$ in an XOR game $G$. -/
noncomputable def XORGame.detBias (G : XORGame X Y) (S : DetStrategy X Y) : ℝ :=
  ∫ p, G.π p * G.g p * (S.a p.1 * S.b p.2) ∂G.μ

/-- Definitional expansion of `XORGame.detBias`. -/
lemma XORGame.detBias_def (G : XORGame X Y) (S : DetStrategy X Y) :
    G.detBias S = ∫ p, G.π p * G.g p * (S.a p.1 * S.b p.2) ∂G.μ :=
  rfl

/-- The winning probability $\omega(G, S) = \frac{1}{2}(1 + \beta(G, S))$ of a deterministic
strategy $S$ in an XOR game $G$. -/
noncomputable def XORGame.detWinProb (G : XORGame X Y) (S : DetStrategy X Y) : ℝ :=
  (1 + G.detBias S) / 2

/-- Definitional expansion of `XORGame.detWinProb`. -/
lemma XORGame.detWinProb_def (G : XORGame X Y) (S : DetStrategy X Y) :
    G.detWinProb S = (1 + G.detBias S) / 2 :=
  rfl

/-- The bias of a deterministic strategy satisfies $\beta(G, S) = 2\omega(G, S) - 1$. -/
lemma XORGame.detBias_eq_two_mul_detWinProb_sub_one (G : XORGame X Y) (S : DetStrategy X Y) :
    G.detBias S = 2 * G.detWinProb S - 1 := by
  rw [detWinProb_def]
  ring

/-- The winning probability $\omega(G, S)$ equals the expectation of the winning predicate
$V(a(x), b(y) \mid x, y)$ with respect to the question density $\pi$. -/
lemma XORGame.detWinProb_eq_integral_winPred (G : XORGame X Y) (S : DetStrategy X Y) :
    G.detWinProb S = ∫ p, G.π p * G.winPred (S.a p.1) (S.b p.2) p ∂G.μ := by
  have hint : Integrable (fun p : X × Y ↦ G.π p * G.g p * (S.a p.1 * S.b p.2)) G.μ :=
    G.integrable_π_mul_g_mul
      ((S.measurable_a.comp measurable_fst).mul (S.measurable_b.comp measurable_snd))
      (fun p ↦ by rw [abs_mul, S.abs_a, S.abs_b, mul_one])
  have hrew : (fun p : X × Y ↦ G.π p * G.winPred (S.a p.1) (S.b p.2) p) =
      fun p ↦ (1 / 2 : ℝ) * (G.π p + G.π p * G.g p * (S.a p.1 * S.b p.2)) := by
    ext p
    simp only [winPred_apply]
    ring
  rw [hrew, integral_const_mul, integral_add G.integrable_π hint, G.integral_π, detWinProb_def,
    detBias_def]
  ring

/-- The bias of any deterministic strategy has absolute value at most $1$. -/
lemma XORGame.abs_detBias_le_one (G : XORGame X Y) (S : DetStrategy X Y) :
    |G.detBias S| ≤ 1 :=
  G.abs_integral_π_mul_g_mul_le_one fun p ↦ by rw [abs_mul, S.abs_a, S.abs_b, mul_one]

/-- The optimal deterministic bias $\beta_{\mathrm{det}}(G) = \sup_S \beta(G, S)$ of an XOR game
$G$. -/
noncomputable def XORGame.optDetBias (G : XORGame X Y) : ℝ :=
  sSup (Set.range G.detBias)

/-- Definitional expansion of `XORGame.optDetBias`. -/
lemma XORGame.optDetBias_def (G : XORGame X Y) :
    G.optDetBias = sSup (Set.range G.detBias) :=
  rfl

/-- The set of deterministic biases of an XOR game is bounded above by $1$. -/
lemma XORGame.bddAbove_range_detBias (G : XORGame X Y) :
    BddAbove (Set.range G.detBias) :=
  ⟨1, by rintro _ ⟨S, rfl⟩; exact (abs_le.mp (G.abs_detBias_le_one S)).2⟩

/-- Every deterministic strategy has bias at most the optimal deterministic bias
$\beta_{\mathrm{det}}(G)$. -/
lemma XORGame.detBias_le_optDetBias (G : XORGame X Y) (S : DetStrategy X Y) :
    G.detBias S ≤ G.optDetBias :=
  le_csSup G.bddAbove_range_detBias ⟨S, rfl⟩

end XORGameStrategies

/-- A classical strategy with shared randomness for an XOR game on $\mathcal{X} \times \mathcal{Y}$
consists of a probability space $(\Omega, \nu)$ and jointly measurable response families
$a : \Omega \to \mathcal{X} \to \{\pm 1\}$ and $b : \Omega \to \mathcal{Y} \to \{\pm 1\}$. -/
structure ClassicalStrategy (X Y Ω : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] where
  /-- The shared-randomness probability measure on $\Omega$. -/
  ν : Measure Ω
  /-- Proof that $\nu$ is a probability measure on $\Omega$. -/
  isProb : IsProbabilityMeasure ν
  /-- Alice's response family $a_w(x)$ indexed by shared randomness $w \in \Omega$. -/
  a : Ω → X → ℝ
  /-- Bob's response family $b_w(y)$ indexed by shared randomness $w \in \Omega$. -/
  b : Ω → Y → ℝ
  /-- Joint measurability of $(w, x) \mapsto a_w(x)$. -/
  measurable_a : Measurable (Function.uncurry a)
  /-- Joint measurability of $(w, y) \mapsto b_w(y)$. -/
  measurable_b : Measurable (Function.uncurry b)
  /-- Alice's outputs lie in $\{\pm 1\}$ for all $w \in \Omega$ and $x \in \mathcal{X}$. -/
  abs_a : ∀ w x, |a w x| = 1
  /-- Bob's outputs lie in $\{\pm 1\}$ for all $w \in \Omega$ and $y \in \mathcal{Y}$. -/
  abs_b : ∀ w y, |b w y| = 1

attribute [local instance] ClassicalStrategy.isProb

section XORGameStrategies

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The fiber deterministic strategy $S_w = (a_w, b_w)$ obtained by fixing the shared randomness
$w \in \Omega$ of a classical strategy $S$. -/
def ClassicalStrategy.component {Ω : Type*} [MeasurableSpace Ω]
    (S : ClassicalStrategy X Y Ω) (w : Ω) : DetStrategy X Y where
  a := S.a w
  b := S.b w
  measurable_a := S.measurable_a.of_uncurry_left
  measurable_b := S.measurable_b.of_uncurry_left
  abs_a := S.abs_a w
  abs_b := S.abs_b w

/-- Evaluating Alice's map in `S.component w` gives `S.a w x`. -/
@[simp, grind =]
lemma ClassicalStrategy.component_a {Ω : Type*} [MeasurableSpace Ω]
    (S : ClassicalStrategy X Y Ω) (w : Ω) (x : X) :
    (S.component w).a x = S.a w x :=
  rfl

/-- Evaluating Bob's map in `S.component w` gives `S.b w y`. -/
@[simp, grind =]
lemma ClassicalStrategy.component_b {Ω : Type*} [MeasurableSpace Ω]
    (S : ClassicalStrategy X Y Ω) (w : Ω) (y : Y) :
    (S.component w).b y = S.b w y :=
  rfl

/-- Embedding a deterministic strategy $S = (a, b)$ as a classical strategy with shared randomness
on $\mathbb{R}$ equipped with the Dirac point mass $\delta_0$. -/
noncomputable def DetStrategy.toClassicalStrategy (S : DetStrategy X Y) :
    ClassicalStrategy X Y ℝ where
  ν := Measure.dirac 0
  isProb := inferInstance
  a _ := S.a
  b _ := S.b
  measurable_a := S.measurable_a.comp measurable_snd
  measurable_b := S.measurable_b.comp measurable_snd
  abs_a _ := S.abs_a
  abs_b _ := S.abs_b

/-- The bias $\beta(G, S) = \mathbb{E}_{w \sim \nu}[\beta(G, S_w)]$ of a classical strategy $S$
with shared randomness $(\Omega, \nu)$ in an XOR game $G$. -/
noncomputable def XORGame.classicalBias {Ω : Type*} [MeasurableSpace Ω]
    (G : XORGame X Y) (S : ClassicalStrategy X Y Ω) : ℝ :=
  ∫ w, G.detBias (S.component w) ∂S.ν

/-- Definitional expansion of `XORGame.classicalBias`. -/
lemma XORGame.classicalBias_def {Ω : Type*} [MeasurableSpace Ω]
    (G : XORGame X Y) (S : ClassicalStrategy X Y Ω) :
    G.classicalBias S = ∫ w, G.detBias (S.component w) ∂S.ν :=
  rfl

/-- Helper lemma: the fiber bias $w \mapsto \beta(G, S_w)$ is integrable with respect to the
shared-randomness measure $\nu$, and its integral satisfies Fubini's theorem. -/
private lemma XORGame.integrable_and_fubini_classicalBias {Ω : Type*} [MeasurableSpace Ω]
    (G : XORGame X Y) (S : ClassicalStrategy X Y Ω) :
    Integrable (fun w ↦ G.detBias (S.component w)) S.ν ∧
      G.classicalBias S =
        ∫ p, G.π p * G.g p * (∫ w, S.a w p.1 * S.b w p.2 ∂S.ν) ∂G.μ := by
  let fπ : X × Y → ℝ≥0 := fun p ↦ Real.toNNReal (G.π p)
  have hfπ_meas : Measurable fπ := G.measurable_π.real_toNNReal
  have hfπ_coe : ∀ p, (fπ p : ℝ) = G.π p := fun p ↦ Real.coe_toNNReal (G.π p) (G.nonneg_π p)
  let μπ : Measure (X × Y) := G.μ.withDensity (fun p ↦ (fπ p : ℝ≥0∞))
  have hμπ_univ : μπ Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : (fun p ↦ (fπ p : ℝ≥0∞)) = fun p ↦ ENNReal.ofReal (G.π p) := by ext p; rfl
    rw [h1]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall G.nonneg_π)).mp
      G.integrable_π.hasFiniteIntegral
  have : IsFiniteMeasure μπ := ⟨hμπ_univ⟩
  let F : Ω → X × Y → ℝ := fun w p ↦ G.g p * (S.a w p.1 * S.b w p.2)
  have hF_meas : Measurable (Function.uncurry F) := by
    refine (G.measurable_g.comp measurable_snd).mul ?_
    exact (S.measurable_a.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (S.measurable_b.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hF_int : Integrable (Function.uncurry F) (S.ν.prod μπ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun wp ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, G.abs_g, S.abs_a, S.abs_b, mul_one, mul_one]
  have hdet (w : Ω) : G.detBias (S.component w) = ∫ p, F w p ∂μπ := by
    rw [detBias_def, integral_withDensity_eq_integral_smul hfπ_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [F, ClassicalStrategy.component]
    rw [NNReal.smul_def, hfπ_coe, smul_eq_mul, mul_assoc]
  have hdet_fun : (fun w ↦ G.detBias (S.component w)) = fun w ↦ ∫ p, F w p ∂μπ :=
    funext hdet
  refine ⟨?_, ?_⟩
  · rw [hdet_fun]
    exact hF_int.integral_prod_left
  · have hswap := integral_integral_swap hF_int
    have hrhs : (∫ p, G.π p * G.g p * (∫ w, S.a w p.1 * S.b w p.2 ∂S.ν) ∂G.μ) =
        ∫ p, (∫ w, F w p ∂S.ν) ∂μπ := by
      rw [integral_withDensity_eq_integral_smul hfπ_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp [F]
      rw [NNReal.smul_def, hfπ_coe, smul_eq_mul, integral_const_mul, mul_assoc]
    rw [classicalBias_def, hrhs, ← hswap, hdet_fun]

/-- Fubini identity for the bias of a classical strategy: exchanging the order of integration over
the shared randomness $w \sim \nu$ and the question pair $(x, y) \sim \pi\,d\mu$. -/
theorem XORGame.classicalBias_eq_integral_question_first {Ω : Type*} [MeasurableSpace Ω]
    (G : XORGame X Y) (S : ClassicalStrategy X Y Ω) :
    G.classicalBias S =
      ∫ p, G.π p * G.g p * (∫ w, S.a w p.1 * S.b w p.2 ∂S.ν) ∂G.μ :=
  (G.integrable_and_fubini_classicalBias S).2

/-- The classical bias of `S.toClassicalStrategy` equals the deterministic bias of `S`. -/
@[simp, grind =]
lemma XORGame.classicalBias_toClassicalStrategy (G : XORGame X Y) (S : DetStrategy X Y) :
    G.classicalBias S.toClassicalStrategy = G.detBias S := by
  rw [classicalBias_def, DetStrategy.toClassicalStrategy]
  simp only [integral_dirac]
  rfl

/-- For any probability space $(\Omega, \nu)$ and classical strategy $S$, the classical bias
$\beta(G, S)$ is at most the optimal deterministic bias $\beta_{\mathrm{det}}(G)$. -/
theorem XORGame.classicalBias_le_optDetBias {Ω : Type*} [MeasurableSpace Ω]
    (G : XORGame X Y) (S : ClassicalStrategy X Y Ω) :
    G.classicalBias S ≤ G.optDetBias := by
  rw [classicalBias_def]
  calc ∫ w, G.detBias (S.component w) ∂S.ν
      ≤ ∫ _, G.optDetBias ∂S.ν :=
        integral_mono (G.integrable_and_fubini_classicalBias S).1 (integrable_const _)
          (fun w ↦ G.detBias_le_optDetBias (S.component w))
    _ = G.optDetBias := by simp

/-- The optimal classical bias $\beta_{\mathrm{cl}}(G) = \sup_S \beta(G, S)$ of an XOR game $G$,
taken over all probability spaces $(\Omega, \mathcal{F}, \nu)$ and classical strategies $S$. -/
noncomputable def XORGame.optClassicalBias (G : XORGame X Y) : ℝ :=
  sSup {r : ℝ | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (S : @ClassicalStrategy X Y Ω _ _ mΩ),
    @XORGame.classicalBias X Y _ _ Ω mΩ G S = r}

/-- Definitional expansion of `XORGame.optClassicalBias`. -/
lemma XORGame.optClassicalBias_def (G : XORGame X Y) :
    G.optClassicalBias =
      sSup {r : ℝ | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (S : @ClassicalStrategy X Y Ω _ _ mΩ),
        @XORGame.classicalBias X Y _ _ Ω mΩ G S = r} :=
  rfl

/-- Shared randomness does not increase the optimal bias of an XOR game:
$\beta_{\mathrm{cl}}(G) = \beta_{\mathrm{det}}(G)$. -/
theorem XORGame.optClassicalBias_eq_optDetBias (G : XORGame X Y) :
    G.optClassicalBias = G.optDetBias := by
  have hbdd : BddAbove
      {r : ℝ | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (S : @ClassicalStrategy X Y Ω _ _ mΩ),
        @XORGame.classicalBias X Y _ _ Ω mΩ G S = r} :=
    ⟨G.optDetBias, by
      rintro _ ⟨Ω, mΩ, S, rfl⟩
      exact @XORGame.classicalBias_le_optDetBias X Y _ _ Ω mΩ G S⟩
  have hne : ({r : ℝ | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω)
      (S : @ClassicalStrategy X Y Ω _ _ mΩ),
      @XORGame.classicalBias X Y _ _ Ω mΩ G S = r}).Nonempty :=
    ⟨G.classicalBias (DetStrategy.constOne X Y).toClassicalStrategy,
      ℝ, inferInstance, (DetStrategy.constOne X Y).toClassicalStrategy, rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨Ω, mΩ, S, rfl⟩
    exact @XORGame.classicalBias_le_optDetBias X Y _ _ Ω mΩ G S
  · refine csSup_le (Set.range_nonempty G.detBias) ?_
    rintro _ ⟨S, rfl⟩
    exact le_csSup hbdd ⟨ℝ, inferInstance, S.toClassicalStrategy,
      G.classicalBias_toClassicalStrategy S⟩

/-- Every classical strategy $S$ on any probability space $(\Omega, \nu)$ has bias at most
$\beta_{\mathrm{cl}}(G)$. -/
theorem XORGame.classicalBias_le_optClassicalBias {Ω : Type*} [MeasurableSpace Ω]
    (G : XORGame X Y) (S : ClassicalStrategy X Y Ω) :
    G.classicalBias S ≤ G.optClassicalBias := by
  rw [G.optClassicalBias_eq_optDetBias]
  exact G.classicalBias_le_optDetBias S

/-- Helper lemma: a square complex matrix $U$ is unitary and involutive ($U^2 = I$) if and only if
it is Hermitian ($U^\dagger = U$) and involutive ($U^2 = I$). -/
theorem mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one
    {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix d d ℂ) :
    (U ∈ Matrix.unitaryGroup d ℂ ∧ U * U = 1) ↔ (U.IsHermitian ∧ U * U = 1) := by
  constructor
  · rintro ⟨hU, hsq⟩
    refine ⟨?_, hsq⟩
    have hstar : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    calc Uᴴ = Uᴴ * 1 := (Matrix.mul_one Uᴴ).symm
      _ = Uᴴ * (U * U) := by rw [hsq]
      _ = (Uᴴ * U) * U := (Matrix.mul_assoc Uᴴ U U).symm
      _ = 1 * U := by rw [hstar]
      _ = U := Matrix.one_mul U
  · rintro ⟨hH, hsq⟩
    refine ⟨?_, hsq⟩
    rw [Matrix.mem_unitaryGroup_iff]
    change U * Uᴴ = 1
    rw [hH.eq, hsq]

end XORGameStrategies

/-- A finite-dimensional quantum strategy $S = (A, B, |\psi\rangle)$ for an XOR game on
$\mathcal{X} \times \mathcal{Y}$ with local basis index types `dA` and `dB` consists of a unit state
vector $\psi \in \mathbb{C}^{d_A \times d_B}$ and measurable families of Hermitian involutions
(equivalently self-adjoint unitaries with $A(x)^2 = I$ and $B(y)^2 = I$)
$A : \mathcal{X} \to \mathrm{M}_{d_A}(\mathbb{C})$ and
$B : \mathcal{Y} \to \mathrm{M}_{d_B}(\mathbb{C})$. -/
structure QuantumStrategy (X Y dA dB : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] where
  /-- The shared bipartite pure quantum state $|\psi\rangle \in \mathbb{C}^{d_A \times d_B}$. -/
  ψ : EuclideanSpace ℂ (dA × dB)
  /-- Unit-norm normalization $\|\psi\|_2 = 1$ of the shared state. -/
  norm_ψ : ‖ψ‖ = 1
  /-- Alice's binary observable family $A : \mathcal{X} \to \mathrm{M}_{d_A}(\mathbb{C})$. -/
  A : X → Matrix dA dA ℂ
  /-- Bob's binary observable family $B : \mathcal{Y} \to \mathrm{M}_{d_B}(\mathbb{C})$. -/
  B : Y → Matrix dB dB ℂ
  /-- Measurability of Alice's observable map $A$. -/
  measurable_A : Measurable A
  /-- Measurability of Bob's observable map $B$. -/
  measurable_B : Measurable B
  /-- Each $A(x)$ is Hermitian ($A(x)^\dagger = A(x)$). -/
  isHermitian_A : ∀ x, (A x).IsHermitian
  /-- Each $A(x)$ is an involution ($A(x)^2 = I$). -/
  sq_A : ∀ x, A x * A x = 1
  /-- Each $B(y)$ is Hermitian ($B(y)^\dagger = B(y)$). -/
  isHermitian_B : ∀ y, (B y).IsHermitian
  /-- Each $B(y)$ is an involution ($B(y)^2 = I$). -/
  sq_B : ∀ y, B y * B y = 1

section XORGameStrategies

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

section QuantumStrategyProperties

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Helper lemma: coordinate evaluation of `Matrix.toEuclideanLin M v`. -/
private lemma toEuclideanLin_ofLp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    (Matrix.toEuclideanLin M v).ofLp i = ∑ j : ι, M i j * v.ofLp j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Helper lemma: `Matrix.toEuclideanLin 1 v = v`. -/
private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) v = v := by
  ext i
  simp

/-- Helper lemma: composition of `Matrix.toEuclideanLin` corresponds to matrix multiplication. -/
private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) = Matrix.toEuclideanLin (M * N) v := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Helper lemma: adjoint relation for `Matrix.toEuclideanLin` with respect to the complex inner
product on `EuclideanSpace ℂ ι`. -/
private lemma inner_toEuclideanLin_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℂ = ⟪Matrix.toEuclideanLin Mᴴ u, v⟫_ℂ := by
  simp only [PiLp.inner_apply, toEuclideanLin_ofLp_apply, RCLike.inner_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul,
    starRingEnd_apply, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper lemma: if $M$ is Hermitian and $M^2 = I$, then `Matrix.toEuclideanLin M` preserves the
Euclidean norm. -/
private lemma norm_toEuclideanLin_of_isHermitian_of_sq_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℂ} (hH : M.IsHermitian) (hsq : M * M = 1)
    (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin M v‖ = ‖v‖ := by
  have hinner : ⟪Matrix.toEuclideanLin M v, Matrix.toEuclideanLin M v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [inner_toEuclideanLin_right, hH.eq, toEuclideanLin_mul_apply, hsq, toEuclideanLin_one_apply]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Helper lemma: if $M$ is Hermitian, the quadratic form $\langle v, M v \rangle_{\mathbb{C}}$ has
zero imaginary part. -/
private lemma im_inner_toEuclideanLin_self_of_isHermitian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℂ} (hH : M.IsHermitian) (v : EuclideanSpace ℂ ι) :
    (⟪v, Matrix.toEuclideanLin M v⟫_ℂ).im = 0 := by
  have hconj :
      starRingEnd ℂ ⟪v, Matrix.toEuclideanLin M v⟫_ℂ = ⟪v, Matrix.toEuclideanLin M v⟫_ℂ := by
    rw [inner_conj_symm, inner_toEuclideanLin_right, hH.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The quantum correlation function
$c_S(x, y) = \mathrm{Re}\langle \psi | A(x) \otimes B(y) | \psi \rangle$ of a quantum strategy $S$
on question pair $(x, y)$. -/
noncomputable def QuantumStrategy.corr (S : QuantumStrategy X Y dA dB) (x : X) (y : Y) : ℝ :=
  (⟪S.ψ, Matrix.toEuclideanLin (S.A x ⊗ₖ S.B y) S.ψ⟫_ℂ).re

/-- Definitional expansion of `QuantumStrategy.corr`. -/
@[simp, grind =]
lemma QuantumStrategy.corr_apply (S : QuantumStrategy X Y dA dB) (x : X) (y : Y) :
    S.corr x y = (⟪S.ψ, Matrix.toEuclideanLin (S.A x ⊗ₖ S.B y) S.ψ⟫_ℂ).re :=
  rfl

/-- The Kronecker product observable $A(x) \otimes B(y)$ of a quantum strategy is Hermitian. -/
lemma QuantumStrategy.isHermitian_kronecker (S : QuantumStrategy X Y dA dB) (x : X) (y : Y) :
    (S.A x ⊗ₖ S.B y).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (S.isHermitian_A x).eq,
    (S.isHermitian_B y).eq]

/-- The complex expectation $\langle \psi | A(x) \otimes B(y) | \psi \rangle$ has vanishing
imaginary part. -/
@[simp, grind =]
lemma QuantumStrategy.im_inner_kronecker (S : QuantumStrategy X Y dA dB) (x : X) (y : Y) :
    (⟪S.ψ, Matrix.toEuclideanLin (S.A x ⊗ₖ S.B y) S.ψ⟫_ℂ).im = 0 :=
  im_inner_toEuclideanLin_self_of_isHermitian (S.isHermitian_kronecker x y) S.ψ

/-- Coercing the real quantum correlation `S.corr x y` to $\mathbb{C}$ recovers the full complex
inner product $\langle \psi | A(x) \otimes B(y) | \psi \rangle$. -/
lemma QuantumStrategy.coe_corr_eq_inner (S : QuantumStrategy X Y dA dB) (x : X) (y : Y) :
    (S.corr x y : ℂ) = ⟪S.ψ, Matrix.toEuclideanLin (S.A x ⊗ₖ S.B y) S.ψ⟫_ℂ := by
  apply Complex.ext
  · rfl
  · simp

/-- Alice's local action vector $|\alpha_x\rangle = (A(x) \otimes I)|\psi\rangle \in
\mathbb{C}^{d_A \times d_B}$ in a quantum strategy $S$. -/
noncomputable def QuantumStrategy.aliceVec (S : QuantumStrategy X Y dA dB) (x : X) :
    EuclideanSpace ℂ (dA × dB) :=
  Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ)) S.ψ

/-- Definitional expansion of `QuantumStrategy.aliceVec`. -/
lemma QuantumStrategy.aliceVec_def (S : QuantumStrategy X Y dA dB) (x : X) :
    S.aliceVec x = Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ)) S.ψ :=
  rfl

/-- Bob's local action vector $|\beta_y\rangle = (I \otimes B(y))|\psi\rangle \in
\mathbb{C}^{d_A \times d_B}$ in a quantum strategy $S$. -/
noncomputable def QuantumStrategy.bobVec (S : QuantumStrategy X Y dA dB) (y : Y) :
    EuclideanSpace ℂ (dA × dB) :=
  Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ S.B y) S.ψ

/-- Definitional expansion of `QuantumStrategy.bobVec`. -/
lemma QuantumStrategy.bobVec_def (S : QuantumStrategy X Y dA dB) (y : Y) :
    S.bobVec y = Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ S.B y) S.ψ :=
  rfl

/-- Alice's local action vector $(A(x) \otimes I)|\psi\rangle$ has unit Euclidean norm. -/
@[simp, grind =]
lemma QuantumStrategy.norm_aliceVec (S : QuantumStrategy X Y dA dB) (x : X) :
    ‖S.aliceVec x‖ = 1 := by
  rw [aliceVec_def, norm_toEuclideanLin_of_isHermitian_of_sq_eq_one, S.norm_ψ]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (S.isHermitian_A x).eq,
      Matrix.conjTranspose_one]
  · rw [← Matrix.mul_kronecker_mul, S.sq_A x, Matrix.mul_one, Matrix.one_kronecker_one]

/-- Bob's local action vector $(I \otimes B(y))|\psi\rangle$ has unit Euclidean norm. -/
@[simp, grind =]
lemma QuantumStrategy.norm_bobVec (S : QuantumStrategy X Y dA dB) (y : Y) :
    ‖S.bobVec y‖ = 1 := by
  rw [bobVec_def, norm_toEuclideanLin_of_isHermitian_of_sq_eq_one, S.norm_ψ]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (S.isHermitian_B y).eq]
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, S.sq_B y, Matrix.one_kronecker_one]

/-- The inner product $\langle \alpha_x, \beta_y \rangle_{\mathbb{C}}$ of Alice's and Bob's local
action vectors equals $\langle \psi | A(x) \otimes B(y) | \psi \rangle = c_S(x, y)$. -/
lemma QuantumStrategy.inner_aliceVec_bobVec (S : QuantumStrategy X Y dA dB) (x : X) (y : Y) :
    ⟪S.aliceVec x, S.bobVec y⟫_ℂ = (S.corr x y : ℂ) := by
  calc ⟪S.aliceVec x, S.bobVec y⟫_ℂ
      = ⟪Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ S.ψ, S.bobVec y⟫_ℂ := by
        rw [aliceVec_def, Matrix.conjTranspose_kronecker, (S.isHermitian_A x).eq,
          Matrix.conjTranspose_one]
    _ = ⟪S.ψ, Matrix.toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ)) (S.bobVec y)⟫_ℂ :=
        (inner_toEuclideanLin_right _ _ _).symm
    _ = (S.corr x y : ℂ) := by
        rw [bobVec_def, toEuclideanLin_mul_apply, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul, coe_corr_eq_inner]

/-- The quantum correlation $c_S(x, y)$ equals the real part of the inner product of Alice's and
Bob's local action vectors: $c_S(x, y) = \mathrm{Re}\langle \alpha_x, \beta_y \rangle_{\mathbb{C}}$.
-/
lemma QuantumStrategy.corr_eq_re_inner_aliceVec_bobVec (S : QuantumStrategy X Y dA dB)
    (x : X) (y : Y) :
    S.corr x y = (⟪S.aliceVec x, S.bobVec y⟫_ℂ).re := by
  rw [inner_aliceVec_bobVec, Complex.ofReal_re]

/-- Every quantum correlation value $c_S(x, y)$ lies in $[-1, 1]$. -/
lemma QuantumStrategy.abs_corr_le_one (S : QuantumStrategy X Y dA dB) (x : X) (y : Y) :
    |S.corr x y| ≤ 1 := by
  rw [corr_eq_re_inner_aliceVec_bobVec]
  calc |(⟪S.aliceVec x, S.bobVec y⟫_ℂ).re|
      ≤ ‖⟪S.aliceVec x, S.bobVec y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖S.aliceVec x‖ * ‖S.bobVec y‖ := norm_inner_le_norm _ _
    _ = 1 := by simp

/-- The quantum correlation function $(x, y) \mapsto c_S(x, y)$ of a quantum strategy $S$ is
jointly measurable on $\mathcal{X} \times \mathcal{Y}$. -/
@[fun_prop]
lemma QuantumStrategy.measurable_corr (S : QuantumStrategy X Y dA dB) :
    Measurable (fun p : X × Y ↦ S.corr p.1 p.2) := by
  simp only [corr_apply, PiLp.inner_apply, toEuclideanLin_ofLp_apply, RCLike.inner_apply,
    Matrix.kroneckerMap_apply]
  refine Complex.continuous_re.measurable.comp ?_
  refine Finset.measurable_sum Finset.univ fun p _ ↦ ?_
  refine (Finset.measurable_sum Finset.univ fun q _ ↦ ?_).mul measurable_const
  exact (((S.measurable_A.comp measurable_fst).eval_matrix).mul
    ((S.measurable_B.comp measurable_snd).eval_matrix)).mul measurable_const

end QuantumStrategyProperties

/-- The quantum bias $\beta(G, S) = \mathbb{E}_{(x, y) \sim \pi}[g(x, y)
\langle \psi | A(x) \otimes B(y) | \psi \rangle]$ of a quantum strategy $S$ in an XOR game $G$. -/
noncomputable def XORGame.quantumBias {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (G : XORGame X Y) (S : QuantumStrategy X Y dA dB) : ℝ :=
  ∫ p, G.π p * G.g p * S.corr p.1 p.2 ∂G.μ

/-- Definitional expansion of `XORGame.quantumBias`. -/
lemma XORGame.quantumBias_def {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (G : XORGame X Y) (S : QuantumStrategy X Y dA dB) :
    G.quantumBias S = ∫ p, G.π p * G.g p * S.corr p.1 p.2 ∂G.μ :=
  rfl

/-- The bias of any quantum strategy has absolute value at most $1$. -/
lemma XORGame.abs_quantumBias_le_one {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (G : XORGame X Y) (S : QuantumStrategy X Y dA dB) :
    |G.quantumBias S| ≤ 1 :=
  G.abs_integral_π_mul_g_mul_le_one fun p ↦ S.abs_corr_le_one p.1 p.2

/-- The optimal quantum bias $\beta_{\mathrm{q}}(G) = \sup_S \beta(G, S)$ of an XOR game $G$,
taken over all finite-dimensional quantum strategies. -/
noncomputable def XORGame.optQuantumBias (G : XORGame X Y) : ℝ :=
  sSup {r : ℝ | ∃ (nA nB : ℕ) (S : QuantumStrategy X Y (Fin nA) (Fin nB)), G.quantumBias S = r}

/-- Definitional expansion of `XORGame.optQuantumBias`. -/
lemma XORGame.optQuantumBias_def (G : XORGame X Y) :
    G.optQuantumBias =
      sSup {r : ℝ |
        ∃ (nA nB : ℕ) (S : QuantumStrategy X Y (Fin nA) (Fin nB)), G.quantumBias S = r} :=
  rfl

end XORGameStrategies

/-- A vector strategy $S = (a, b)$ of dimension $N$ for an XOR game on $\mathcal{X} \times
\mathcal{Y}$ consists of measurable maps $a : \mathcal{X} \to S^{N-1}$ and
$b : \mathcal{Y} \to S^{N-1}$ into the unit sphere in $\mathbb{R}^N$. -/
structure VectorStrategy (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (N : ℕ) where
  /-- Alice's unit-vector response map $a : \mathcal{X} \to S^{N-1}$. -/
  a : X → Sphere N
  /-- Bob's unit-vector response map $b : \mathcal{Y} \to S^{N-1}$. -/
  b : Y → Sphere N
  /-- Measurability of Alice's unit-vector map $a$. -/
  measurable_a : Measurable a
  /-- Measurability of Bob's unit-vector map $b$. -/
  measurable_b : Measurable b

section XORGameStrategies

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The inner-product correlation function $c_S(x, y) = \langle a(x), b(y) \rangle_{\mathbb{R}}$ of
a vector strategy $S = (a, b)$. -/
noncomputable def VectorStrategy.corr {N : ℕ} (S : VectorStrategy X Y N) (x : X) (y : Y) : ℝ :=
  ⟪(S.a x : EuclideanSpace ℝ (Fin N)), (S.b y : EuclideanSpace ℝ (Fin N))⟫_ℝ

/-- Definitional expansion of `VectorStrategy.corr`. -/
@[simp, grind =]
lemma VectorStrategy.corr_apply {N : ℕ} (S : VectorStrategy X Y N) (x : X) (y : Y) :
    S.corr x y = ⟪(S.a x : EuclideanSpace ℝ (Fin N)), (S.b y : EuclideanSpace ℝ (Fin N))⟫_ℝ :=
  rfl

/-- Every vector strategy correlation value $c_S(x, y)$ lies in $[-1, 1]$. -/
lemma VectorStrategy.abs_corr_le_one {N : ℕ} (S : VectorStrategy X Y N) (x : X) (y : Y) :
    |S.corr x y| ≤ 1 :=
  abs_inner_coe_sphere_le_one (S.a x) (S.b y)

/-- The correlation function $(x, y) \mapsto \langle a(x), b(y) \rangle_{\mathbb{R}}$ of a vector
strategy $S$ is jointly measurable on $\mathcal{X} \times \mathcal{Y}$. -/
@[fun_prop]
lemma VectorStrategy.measurable_corr {N : ℕ} (S : VectorStrategy X Y N) :
    Measurable (fun p : X × Y ↦ S.corr p.1 p.2) :=
  continuous_inner.measurable.comp
    ((measurable_subtype_coe.comp (S.measurable_a.comp measurable_fst)).prodMk
      (measurable_subtype_coe.comp (S.measurable_b.comp measurable_snd)))

/-- The bias $\beta(G, S) = \mathbb{E}_{(x, y) \sim \pi}[g(x, y) \langle a(x), b(y) \rangle]$ of a
vector strategy $S$ in an XOR game $G$. -/
noncomputable def XORGame.vectorBias (G : XORGame X Y) {N : ℕ} (S : VectorStrategy X Y N) : ℝ :=
  ∫ p, G.π p * G.g p * S.corr p.1 p.2 ∂G.μ

/-- Definitional expansion of `XORGame.vectorBias`. -/
lemma XORGame.vectorBias_def (G : XORGame X Y) {N : ℕ} (S : VectorStrategy X Y N) :
    G.vectorBias S = ∫ p, G.π p * G.g p * S.corr p.1 p.2 ∂G.μ :=
  rfl

/-- The bias of any vector strategy has absolute value at most $1$. -/
lemma XORGame.abs_vectorBias_le_one (G : XORGame X Y) {N : ℕ} (S : VectorStrategy X Y N) :
    |G.vectorBias S| ≤ 1 :=
  G.abs_integral_π_mul_g_mul_le_one fun p ↦ S.abs_corr_le_one p.1 p.2

/-- The optimal vector bias $\beta_{\mathrm{vec}}(G) = \sup_{N \ge 1, S} \beta(G, S)$ of an XOR
game $G$. -/
noncomputable def XORGame.optVectorBias (G : XORGame X Y) : ℝ :=
  sSup {r : ℝ | ∃ (N : ℕ) (_ : 1 ≤ N) (S : VectorStrategy X Y N), G.vectorBias S = r}

/-- Definitional expansion of `XORGame.optVectorBias`. -/
lemma XORGame.optVectorBias_def (G : XORGame X Y) :
    G.optVectorBias =
      sSup {r : ℝ | ∃ (N : ℕ) (_ : 1 ≤ N) (S : VectorStrategy X Y N), G.vectorBias S = r} :=
  rfl

/-- The set of vector strategy biases of an XOR game is bounded above by $1$. -/
lemma XORGame.bddAbove_vectorBias (G : XORGame X Y) :
    BddAbove {r : ℝ | ∃ (N : ℕ) (_ : 1 ≤ N) (S : VectorStrategy X Y N), G.vectorBias S = r} :=
  ⟨1, by rintro _ ⟨N, _, S, rfl⟩; exact (abs_le.mp (G.abs_vectorBias_le_one S)).2⟩

/-- Every vector strategy of dimension $N \ge 1$ has bias at most $\beta_{\mathrm{vec}}(G)$. -/
lemma XORGame.vectorBias_le_optVectorBias (G : XORGame X Y) {N : ℕ} (hN : 1 ≤ N)
    (S : VectorStrategy X Y N) :
    G.vectorBias S ≤ G.optVectorBias :=
  le_csSup G.bddAbove_vectorBias ⟨N, hN, S, rfl⟩

/-- A deterministic strategy $S$ for an XOR game $G$ is $\varepsilon$-optimal if
$\beta(G, S) \ge (1 - \varepsilon)\beta_{\mathrm{det}}(G)$. -/
def XORGame.IsEpsOptimalDet (G : XORGame X Y) (ε : ℝ) (S : DetStrategy X Y) : Prop :=
  (1 - ε) * G.optDetBias ≤ G.detBias S

/-- Unfolding characterization of `XORGame.IsEpsOptimalDet`. -/
@[simp, grind =]
lemma XORGame.isEpsOptimalDet_iff (G : XORGame X Y) (ε : ℝ) (S : DetStrategy X Y) :
    G.IsEpsOptimalDet ε S ↔ (1 - ε) * G.optDetBias ≤ G.detBias S :=
  Iff.rfl

/-- A classical strategy $S$ for an XOR game $G$ is $\varepsilon$-optimal if
$\beta(G, S) \ge (1 - \varepsilon)\beta_{\mathrm{cl}}(G)$. -/
def XORGame.IsEpsOptimalClassical {Ω : Type*} [MeasurableSpace Ω]
    (G : XORGame X Y) (ε : ℝ) (S : ClassicalStrategy X Y Ω) : Prop :=
  (1 - ε) * G.optClassicalBias ≤ G.classicalBias S

/-- Unfolding characterization of `XORGame.IsEpsOptimalClassical`. -/
@[simp, grind =]
lemma XORGame.isEpsOptimalClassical_iff {Ω : Type*} [MeasurableSpace Ω]
    (G : XORGame X Y) (ε : ℝ) (S : ClassicalStrategy X Y Ω) :
    G.IsEpsOptimalClassical ε S ↔ (1 - ε) * G.optClassicalBias ≤ G.classicalBias S :=
  Iff.rfl

/-- A quantum strategy $S$ for an XOR game $G$ is $\varepsilon$-optimal if
$\beta(G, S) \ge (1 - \varepsilon)\beta_{\mathrm{q}}(G)$. -/
def XORGame.IsEpsOptimalQuantum {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (G : XORGame X Y) (ε : ℝ) (S : QuantumStrategy X Y dA dB) :
    Prop :=
  (1 - ε) * G.optQuantumBias ≤ G.quantumBias S

/-- Unfolding characterization of `XORGame.IsEpsOptimalQuantum`. -/
@[simp, grind =]
lemma XORGame.isEpsOptimalQuantum_iff {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (G : XORGame X Y) (ε : ℝ) (S : QuantumStrategy X Y dA dB) :
    G.IsEpsOptimalQuantum ε S ↔ (1 - ε) * G.optQuantumBias ≤ G.quantumBias S :=
  Iff.rfl

/-- A vector strategy $S$ for an XOR game $G$ is $\varepsilon$-optimal if
$\beta(G, S) \ge (1 - \varepsilon)\beta_{\mathrm{vec}}(G)$. -/
def XORGame.IsEpsOptimalVector (G : XORGame X Y) (ε : ℝ) {N : ℕ} (S : VectorStrategy X Y N) :
    Prop :=
  (1 - ε) * G.optVectorBias ≤ G.vectorBias S

/-- Unfolding characterization of `XORGame.IsEpsOptimalVector`. -/
@[simp, grind =]
lemma XORGame.isEpsOptimalVector_iff (G : XORGame X Y) (ε : ℝ) {N : ℕ}
    (S : VectorStrategy X Y N) :
    G.IsEpsOptimalVector ε S ↔ (1 - ε) * G.optVectorBias ≤ G.vectorBias S :=
  Iff.rfl

end XORGameStrategies

/-! ### 3. The Grothendieck Game $G_n$ and Normalization Constant $z_n$ -/

/-- The spherical normalization constant
$z_n = \frac{\Gamma(n/2)}{\sqrt{\pi}\,\Gamma((n+1)/2)}$ for the $n$-dimensional Grothendieck game
$G_n$. -/
noncomputable def zConst (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))

/-- Definitional expansion of `zConst`. -/
lemma zConst_def (n : ℕ) :
    zConst n = Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) :=
  rfl

/-- For every $n \ge 1$, the spherical normalization constant $z_n$ is strictly positive. -/
theorem zConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < zConst n := by
  rw [zConst_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- At $n = 1$, $z_1 = 1$. -/
@[simp, grind =]
theorem zConst_one : zConst 1 = 1 := by
  rw [zConst_def]
  have h12 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  have h22 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h12, h22, Real.Gamma_one_half_eq, Real.Gamma_one, mul_one]
  exact div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- At $n = 2$, $z_2 = \frac{2}{\pi}$. -/
theorem zConst_two : zConst 2 = 2 / Real.pi := by
  rw [zConst_def]
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
  have h22 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h22, h32, Real.Gamma_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc (1 : ℝ) / (Real.sqrt Real.pi * (1 / 2 * Real.sqrt Real.pi))
      = 1 / ((1 / 2) * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
    _ = 1 / ((1 / 2) * Real.pi) := by rw [hsq]
    _ = 2 / Real.pi := by ring

/-- The expected absolute value of any coordinate $x_i$ of a uniform unit vector $x \sim \sigma_n$
on $S^{n-1}$ ($n \ge 1$) equals $z_n$:
$\mathbb{E}_{x \sim \sigma_n}[|x_i|] = \frac{\Gamma(n/2)}{\sqrt{\pi}\,\Gamma((n+1)/2)}$. -/
theorem integral_abs_eval_sigmaMeasure {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (∫ x : Sphere n, |(x : EuclideanSpace ℝ (Fin n)) i| ∂sigmaMeasure n) = zConst n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  by_cases hn1 : n = 1
  · subst hn1
    have hnorm (x : Sphere 1) : |(x : EuclideanSpace ℝ (Fin 1)) i| = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 1))
      rw [norm_coe_sphere, one_pow, Fintype.sum_unique, Real.norm_eq_abs] at hsq
      have hi : (default : Fin 1) = i := Subsingleton.elim _ _
      rw [hi] at hsq
      nlinarith [abs_nonneg ((x : EuclideanSpace ℝ (Fin 1)) i)]
    simp_rw [hnorm, integral_const, probReal_univ, smul_eq_mul, mul_one, zConst_one]
  · have hn2 : 2 ≤ n := by omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    have hrew (x : Sphere n) :
        |(x : EuclideanSpace ℝ (Fin n)) i| =
          ((x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ (1 / 2 : ℝ) *
            (1 - (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    simp_rw [hrew]
    let f : Sphere n → ℝ := fun u ↦ (u : EuclideanSpace ℝ (Fin n)) i ^ 2
    let g : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ) * (1 - t) ^ (0 : ℝ)
    have hf : Measurable f := by fun_prop
    have hg : Measurable g := by fun_prop
    have hmap : ∫ x : Sphere n, g (f x) ∂sigmaMeasure n =
        ∫ t : ℝ, g t ∂((sigmaMeasure n).map f) :=
      (integral_map hf.aemeasurable hg.aestronglyMeasurable).symm
    rw [hmap]
    change (∫ t : ℝ, t ^ (1 / 2 : ℝ) * (1 - t) ^ (0 : ℝ)
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
          (fun u ↦ (u.val i) ^ 2))) = zConst n
    rw [TauCeti.Probability.map_sq_eval_uniformSphereMeasure i, Fintype.card_fin]
    have hα : (0 : ℝ) < 1 / 2 := by norm_num
    have hβ : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      linarith
    rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ
      (by linarith) (by linarith)]
    simp only [ProbabilityTheory.beta, zConst_def]
    have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hadd1 : (1 : ℝ) + (((n : ℝ) - 1) / 2 + 0) = ((n : ℝ) + 1) / 2 := by ring
    have hadd2 : (1 / 2 : ℝ) + ((n : ℝ) - 1) / 2 = (n : ℝ) / 2 := by ring
    rw [h12, hadd1, hadd2, add_zero, Real.Gamma_one, Real.Gamma_one_half_eq, one_mul]
    have hG1 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hG2 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp

/-- By orthogonal invariance of $\sigma_n$, for every unit vector $c \in S^{n-1}$ ($n \ge 1$),
$\mathbb{E}_{x \sim \sigma_n}[|\langle x, c \rangle_{\mathbb{R}}|] = z_n$. -/
theorem integral_abs_inner_sigmaMeasure {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    (∫ x : Sphere n,
      |⟪(x : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ| ∂sigmaMeasure n) =
      zConst n := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, by omega⟩
  obtain ⟨f, hf⟩ :=
    TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval
      (c : EuclideanSpace ℝ (Fin n)) i₀
  let eFin : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n := finCongr hfin
  let f' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    f.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin)
  let fs : Sphere n → Sphere n := Subtype.map f' fun x hx ↦ by simpa using hx
  have hfs_meas : Measurable fs := f'.continuous.measurable.subtype_map _
  have hmap : (sigmaMeasure n).map fs = sigmaMeasure n := f'.map_uniformSphereMeasure
  let j₀ : Fin n := ⟨0, hn⟩
  have hcoord (x : Sphere n) :
      |⟪(x : EuclideanSpace ℝ (Fin n)), (c : EuclideanSpace ℝ (Fin n))⟫_ℝ| =
        |(fs x : EuclideanSpace ℝ (Fin n)) j₀| := by
    rw [real_inner_comm, hf (x : EuclideanSpace ℝ (Fin n)), norm_coe_sphere, one_mul]
    rfl
  simp_rw [hcoord]
  have hg_meas : Measurable (fun y : Sphere n ↦ |(y : EuclideanSpace ℝ (Fin n)) j₀|) :=
    continuous_abs.measurable.comp
      (((PiLp.continuous_apply 2 _ j₀).comp continuous_subtype_val).measurable)
  have hint : (∫ x : Sphere n, |(fs x : EuclideanSpace ℝ (Fin n)) j₀| ∂sigmaMeasure n) =
      ∫ y : Sphere n, |(y : EuclideanSpace ℝ (Fin n)) j₀| ∂((sigmaMeasure n).map fs) :=
    (integral_map hfs_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
  rw [hint, hmap, integral_abs_eval_sigmaMeasure hn j₀]

/-- Helper lemma: $|\langle x, y \rangle_{\mathbb{R}}|$ is integrable on $S^{n-1} \times S^{n-1}$
with respect to $\sigma_n \otimes \sigma_n$. -/
lemma integrable_prod_abs_inner_sigmaMeasure (n : ℕ) :
    Integrable
      (fun p : Sphere n × Sphere n ↦
        |⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ|)
      ((sigmaMeasure n).prod (sigmaMeasure n)) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_inner_coe_sphere_le_one p.1 p.2

/-- For $n \ge 1$, the joint expectation of $|\langle x, y \rangle_{\mathbb{R}}|$ over independent
uniform unit vectors $(x, y) \sim \sigma_n \otimes \sigma_n$ equals $z_n$:
$\mathbb{E}_{(x, y) \sim \sigma_n \otimes \sigma_n}[|\langle x, y \rangle_{\mathbb{R}}|] = z_n$. -/
theorem integral_prod_abs_inner_sigmaMeasure {n : ℕ} (hn : 1 ≤ n) :
    (∫ p : Sphere n × Sphere n,
      |⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ|
      ∂(sigmaMeasure n).prod (sigmaMeasure n)) = zConst n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  rw [integral_prod_symm _ (integrable_prod_abs_inner_sigmaMeasure n)]
  simp_rw [integral_abs_inner_sigmaMeasure hn, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The $n$-dimensional Grothendieck XOR game $G_n$ ($n \ge 1$) on $S^{n-1} \times S^{n-1}$, with
reference product measure $\sigma_n \otimes \sigma_n$, question density
$q_n(x, y) = \frac{1}{z_n}|\langle x, y \rangle_{\mathbb{R}}|$, and target sign predicate
$g(x, y) = \mathrm{sgn}\langle x, y \rangle_{\mathbb{R}}$. -/
noncomputable def grothendieckGame (n : ℕ) (hn : 1 ≤ n) : XORGame (Sphere n) (Sphere n) where
  μ := (sigmaMeasure n).prod (sigmaMeasure n)
  π p := |⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ| / zConst n
  g p := sgn ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ
  measurable_π := by
    refine Measurable.div_const ?_ _
    exact Continuous.measurable
      (continuous_abs.comp (continuous_inner.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  nonneg_π p := div_nonneg (abs_nonneg _) (zConst_pos hn).le
  integral_π := by
    rw [integral_div, integral_prod_abs_inner_sigmaMeasure hn,
      div_self (zConst_pos hn).ne']
  integrable_π := (integrable_prod_abs_inner_sigmaMeasure n).div_const (zConst n)
  measurable_g :=
    measurable_sgn.comp
      (Continuous.measurable (continuous_inner.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  abs_g p := abs_sgn _

/-- In the Grothendieck game $G_n$, the product of the question density $q_n(x, y) =
|\langle x, y \rangle|/z_n$ and the winning sign predicate $\mathrm{sgn}\langle x, y \rangle$
simplifies to the signed inner product $\langle x, y \rangle / z_n$. -/
@[simp, grind =]
theorem grothendieckGame_π_mul_g (n : ℕ) (hn : 1 ≤ n) (p : Sphere n × Sphere n) :
    (grothendieckGame n hn).π p * (grothendieckGame n hn).g p =
      ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ / zConst n := by
  dsimp [grothendieckGame]
  rw [div_mul_eq_mul_div, abs_mul_sgn]

/-- Simplified bilinear formula for the bias of a deterministic strategy $S = (a, b)$ in the
Grothendieck game $G_n$:
$\beta(G_n, S) = \frac{1}{z_n} \mathbb{E}_{(x, y) \sim \sigma_n \otimes \sigma_n}
[\langle x, y \rangle a(x) b(y)]$. -/
theorem grothendieckGame_detBias_eq (n : ℕ) (hn : 1 ≤ n) (S : DetStrategy (Sphere n) (Sphere n)) :
    (grothendieckGame n hn).detBias S =
      ∫ p : Sphere n × Sphere n,
        (⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ / zConst n) *
          (S.a p.1 * S.b p.2)
        ∂(sigmaMeasure n).prod (sigmaMeasure n) := by
  simp only [XORGame.detBias_def, grothendieckGame_π_mul_g]
  rfl

/-- Simplified bilinear formula for the bias of a vector strategy $S = (a, b)$ in the Grothendieck
game $G_n$:
$\beta(G_n, S) = \frac{1}{z_n} \mathbb{E}_{(x, y) \sim \sigma_n \otimes \sigma_n}
[\langle x, y \rangle \langle a(x), b(y) \rangle]$. -/
theorem grothendieckGame_vectorBias_eq (n : ℕ) (hn : 1 ≤ n) {N : ℕ}
    (S : VectorStrategy (Sphere n) (Sphere n) N) :
    (grothendieckGame n hn).vectorBias S =
      ∫ p : Sphere n × Sphere n,
        (⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ / zConst n) *
          ⟪(S.a p.1 : EuclideanSpace ℝ (Fin N)), (S.b p.2 : EuclideanSpace ℝ (Fin N))⟫_ℝ
        ∂(sigmaMeasure n).prod (sigmaMeasure n) := by
  simp only [XORGame.vectorBias_def, grothendieckGame_π_mul_g, VectorStrategy.corr_apply]
  rfl

/-- Simplified bilinear formula for the bias of a quantum strategy $S = (A, B, |\psi\rangle)$ in the
Grothendieck game $G_n$:
$\beta(G_n, S) = \frac{1}{z_n} \mathbb{E}_{(x, y) \sim \sigma_n \otimes \sigma_n}
[\langle x, y \rangle \mathrm{Re}\langle \psi | A(x) \otimes B(y) | \psi \rangle]$. -/
theorem grothendieckGame_quantumBias_eq (n : ℕ) (hn : 1 ≤ n)
    {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) :
    (grothendieckGame n hn).quantumBias S =
      ∫ p : Sphere n × Sphere n,
        (⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ / zConst n) *
          S.corr p.1 p.2
        ∂(sigmaMeasure n).prod (sigmaMeasure n) := by
  simp only [XORGame.quantumBias_def, grothendieckGame_π_mul_g]
  rfl

end Papers.arxiv_2610_06755
