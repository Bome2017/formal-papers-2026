module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Rayna Andreeva, Vladimir A.
   Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie, "Neural collapse in the
   orthoplex regime", arXiv:2603.20587 (v1), https://arxiv.org/abs/2603.20587. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.SphericalCode
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Combination
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Core Definitions for Neural Collapse in the Orthoplex Regime

This module defines the Euclidean spherical configurations, cross-entropy loss, hardmax loss,
softmax separation, spherical-code separation, softmax and Tammes rattlers, low- and high-entropy
softmax codes, and reduced batch objectives studied in `arXiv:2603.20587v1`.

## Main declarations

- `IsSphericalConfig`: unit-norm spherical configuration $X = \{x_i\}_{i \in [n]}$ in $S^{d-1}$.
- `crossEntropyLoss` and `selfCrossEntropyLoss`: cross-entropy objective
  $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, H)$ and its self-dual specialization
  $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$.
- `hardmaxLoss` and `IsHardmaxCode`: hardmax objective $\mathcal{L}_{\mathrm{HM}}(W, H)$ and
  global minimizers (hardmax codes).
- `softmaxSep`, `IsSoftmaxCode`, and `softmaxCodes`: softmax separation $\delta(X)$ and
  maximizers $\mathrm{SMC}(d, n)$.
- `sphericalMaxInner` and `IsSphericalCodeMin`: maximum off-diagonal inner product $\alpha(X)$
  and minimizers (spherical codes).
- `IsSoftmaxRattler` and `IsTammesRattler`: rattler indices for softmax and spherical codes.
- `IsOriginRegularSimplex`, `IsOrthoplexOn`, `IsLowEntropySoftmaxCode`, and
  `IsHighEntropySoftmaxCode`: structural decompositions of softmax codes in the orthoplex regime.
- `batchLoss` and `scalarBatchObj`: reduced batch objective $\mathcal{L}_{\tau, c}(X)$ and
  scalar simplex-dimension objective $f_{n,\tau}(x)$.

## Source correspondence

- `nc_submitted_version.tex`, Section 1 (cross-entropy loss, hardmax loss, $\delta(X)$, softmax
  codes), Section 2 ($\alpha(X)$, spherical codes), Section 3 (softmax and Tammes rattlers), and
  Section 4 (low- and high-entropy softmax codes, $\mathrm{SMC}(d,n)$,
  $\mathcal{L}_{\tau,c}$, $f_{n,\tau}$).

## Formalization notes

- In `nc_submitted_version.tex`, Section 1 (line 133), $\mathcal{L}_{\mathrm{HM}}(W,H)$ is printed
  with $\langle w_k - w_{k'}, h_{k,i} \rangle$ instead of $\langle w_{k'} - w_k, h_{k,i} \rangle$,
  which reverses the sign of the $\tau \to 0^+$ limit of $\tau \mathcal{L}_{\mathrm{CE}}^{(\tau)}$
  and falsifies self-duality (`hardmaxLossLiteral` retains the printed sign for counterexample
  verification in `SelfDuality.lean`).
-/

namespace Papers.arxiv_2603_20587

open scoped InnerProductSpace
open Finset Set

@[expose] public section

/-- An `n`-point spherical configuration in $S^{d-1} \subset \mathbb{R}^d$, represented as a map
`Fin n → EuclideanSpace ℝ (Fin d)` taking values on the unit sphere. -/
def IsSphericalConfig {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n, ‖X i‖ = 1

theorem isSphericalConfig_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSphericalConfig X = ∀ i : Fin n, ‖X i‖ = 1 :=
  rfl

@[simp]
theorem isSphericalConfig_iff {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsSphericalConfig X ↔ ∀ i : Fin n, ‖X i‖ = 1 :=
  Iff.rfl

theorem IsSphericalConfig.norm_eq_one {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : IsSphericalConfig X) (i : Fin n) : ‖X i‖ = 1 :=
  hX i

theorem IsSphericalConfig.inner_self_eq_one {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : IsSphericalConfig X) (i : Fin n) : ⟪X i, X i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hX.norm_eq_one i, one_pow]

theorem IsSphericalConfig.inner_le_one {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : IsSphericalConfig X) (i j : Fin n) : ⟪X i, X j⟫_ℝ ≤ 1 := by
  calc ⟪X i, X j⟫_ℝ ≤ ‖X i‖ * ‖X j‖ := real_inner_le_norm (X i) (X j)
    _ = 1 := by rw [hX.norm_eq_one i, hX.norm_eq_one j, mul_one]

/-- The set of all `n`-point spherical configurations in $S^{d-1} \subset \mathbb{R}^d$. -/
def sphericalConfigSet (d n : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {X | @IsSphericalConfig d n X}

theorem sphericalConfigSet_def (d n : ℕ) :
    sphericalConfigSet d n = {X | IsSphericalConfig X} :=
  rfl

@[simp]
theorem mem_sphericalConfigSet_iff {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} :
    X ∈ sphericalConfigSet d n ↔ IsSphericalConfig X :=
  Iff.rfl

theorem isCompact_sphericalConfigSet (d n : ℕ) : IsCompact (sphericalConfigSet d n) := by
  have h_eq : sphericalConfigSet d n = Set.pi Set.univ fun _ : Fin n ↦
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext X
    simp [IsSphericalConfig]
  rw [h_eq]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1

theorem nonempty_sphericalConfigSet {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (sphericalConfigSet d n).Nonempty := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  refine ⟨fun _ ↦ e0, fun _ ↦ ?_⟩
  simp [e0]

/-- The cross-entropy loss $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, H)$ at temperature $\tau > 0$
for weights $W = \{w_k\}_{k \in [n]}$ and features $H = \{h_{k,i}\}_{k \in [n], i \in [m]}$. -/
noncomputable def crossEntropyLoss {d n m : ℕ} (τ : ℝ)
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((m * n : ℕ) : ℝ)⁻¹ * ∑ k : Fin n, ∑ i : Fin m,
    -Real.log (Real.exp (⟪W k, H k i⟫_ℝ / τ) / ∑ j : Fin n, Real.exp (⟪W j, H k i⟫_ℝ / τ))

theorem crossEntropyLoss_def {d n m : ℕ} (τ : ℝ)
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) :
    crossEntropyLoss τ W H = ((m * n : ℕ) : ℝ)⁻¹ * ∑ k : Fin n, ∑ i : Fin m,
      -Real.log (Real.exp (⟪W k, H k i⟫_ℝ / τ) /
        ∑ j : Fin n, Real.exp (⟪W j, H k i⟫_ℝ / τ)) :=
  rfl

/-- The self-dual cross-entropy loss $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$ evaluated with
identical features $h_{k,i} = w_k$. -/
noncomputable def selfCrossEntropyLoss {d n : ℕ} (τ : ℝ)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n,
    -Real.log (Real.exp (⟪W k, W k⟫_ℝ / τ) / ∑ j : Fin n, Real.exp (⟪W j, W k⟫_ℝ / τ))

theorem selfCrossEntropyLoss_def {d n : ℕ} (τ : ℝ)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) :
    selfCrossEntropyLoss τ W = (n : ℝ)⁻¹ * ∑ k : Fin n,
      -Real.log (Real.exp (⟪W k, W k⟫_ℝ / τ) /
        ∑ j : Fin n, Real.exp (⟪W j, W k⟫_ℝ / τ)) :=
  rfl

theorem crossEntropyLoss_self_eq {d n m : ℕ} (hm : 0 < m) (τ : ℝ)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) :
    crossEntropyLoss τ W (fun k (_ : Fin m) ↦ W k) = selfCrossEntropyLoss τ W := by
  rw [crossEntropyLoss_def, selfCrossEntropyLoss_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    mul_inv_rev]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.mul_sum]
  calc ((n : ℝ)⁻¹ * (m : ℝ)⁻¹) * ((m : ℝ) * ∑ x : Fin n,
        -Real.log (Real.exp (⟪W x, W x⟫_ℝ / τ) / ∑ j : Fin n, Real.exp (⟪W j, W x⟫_ℝ / τ)))
      = (n : ℝ)⁻¹ * (((m : ℝ)⁻¹ * (m : ℝ)) * ∑ x : Fin n,
          -Real.log (Real.exp (⟪W x, W x⟫_ℝ / τ) /
            ∑ j : Fin n, Real.exp (⟪W j, W x⟫_ℝ / τ))) := by ring
    _ = (n : ℝ)⁻¹ * ∑ x : Fin n,
          -Real.log (Real.exp (⟪W x, W x⟫_ℝ / τ) /
            ∑ j : Fin n, Real.exp (⟪W j, W x⟫_ℝ / τ)) := by
          rw [inv_mul_cancel₀ hm', one_mul]

/-- The hardmax objective $\mathcal{L}_{\mathrm{HM}}(W, H) = \max_{k, i, k' \neq k}
\langle w_{k'} - w_k, h_{k,i} \rangle$, corresponding to the $\tau \to 0^+$ limit of
$\tau \mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, H)$. -/
noncomputable def hardmaxLoss {d n m : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ (k : Fin n) (i : Fin m) (k' : Fin n), k' ≠ k ∧ r = ⟪W k' - W k, H k i⟫_ℝ}

theorem hardmaxLoss_def {d n m : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) :
    hardmaxLoss W H = sSup {r : ℝ | ∃ (k : Fin n) (i : Fin m) (k' : Fin n),
      k' ≠ k ∧ r = ⟪W k' - W k, H k i⟫_ℝ} :=
  rfl

/-- The literal printed expression $\max_{k, i, k' \neq k} \langle w_k - w_{k'}, h_{k,i} \rangle$
from line 133 of `nc_submitted_version.tex`, retained solely to verify the sign-reversal
divergence. -/
noncomputable def hardmaxLossLiteral {d n m : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ (k : Fin n) (i : Fin m) (k' : Fin n), k' ≠ k ∧ r = ⟪W k - W k', H k i⟫_ℝ}

theorem hardmaxLossLiteral_def {d n m : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) :
    hardmaxLossLiteral W H = sSup {r : ℝ | ∃ (k : Fin n) (i : Fin m) (k' : Fin n),
      k' ≠ k ∧ r = ⟪W k - W k', H k i⟫_ℝ} :=
  rfl

/-- A pair `(W, H)` of spherical configurations is a **hardmax code** if it globally minimizes
`hardmaxLoss` over all spherical configurations `W'` and `H'`. -/
def IsHardmaxCode {d n m : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSphericalConfig W ∧ (∀ k : Fin n, IsSphericalConfig (H k)) ∧
    ∀ (W' : Fin n → EuclideanSpace ℝ (Fin d))
      (H' : Fin n → Fin m → EuclideanSpace ℝ (Fin d)),
      IsSphericalConfig W' → (∀ k : Fin n, IsSphericalConfig (H' k)) →
      hardmaxLoss W H ≤ hardmaxLoss W' H'

theorem isHardmaxCode_def {d n m : ℕ}
    (W : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Fin n → Fin m → EuclideanSpace ℝ (Fin d)) :
    IsHardmaxCode W H = (IsSphericalConfig W ∧ (∀ k : Fin n, IsSphericalConfig (H k)) ∧
      ∀ (W' : Fin n → EuclideanSpace ℝ (Fin d))
        (H' : Fin n → Fin m → EuclideanSpace ℝ (Fin d)),
        IsSphericalConfig W' → (∀ k : Fin n, IsSphericalConfig (H' k)) →
        hardmaxLoss W H ≤ hardmaxLoss W' H') :=
  rfl

/-- The softmax separation $\delta(X) := \min_{j \in [n]} \mathrm{dist}(x_j,
\mathrm{conv}\{x_i\}_{i \in [n] \setminus \{j\}})$ of a configuration $X$. -/
noncomputable def softmaxSep {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (Set.range fun j : Fin n ↦ Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})))

theorem softmaxSep_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    softmaxSep X =
      sInf (Set.range fun j : Fin n ↦ Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j}))) :=
  rfl

/-- A spherical configuration `X` is a **softmax code** if it globally maximizes `softmaxSep`
over all `n`-point spherical configurations in $S^{d-1}$. -/
def IsSoftmaxCode {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSphericalConfig X ∧
    ∀ Y : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalConfig Y → softmaxSep Y ≤ softmaxSep X

theorem isSoftmaxCode_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSoftmaxCode X = (IsSphericalConfig X ∧
      ∀ Y : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalConfig Y → softmaxSep Y ≤ softmaxSep X) :=
  rfl

/-- The set $\mathrm{SMC}(d, n)$ of all `n`-point softmax codes in $S^{d-1}$. -/
def softmaxCodes (d n : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {W | @IsSoftmaxCode d n W}

theorem softmaxCodes_def (d n : ℕ) :
    softmaxCodes d n = {W | IsSoftmaxCode W} :=
  rfl

@[simp]
theorem mem_softmaxCodes_iff {d n : ℕ} {W : Fin n → EuclideanSpace ℝ (Fin d)} :
    W ∈ softmaxCodes d n ↔ IsSoftmaxCode W :=
  Iff.rfl

/-- The maximum off-diagonal inner product $\alpha(X) := \max_{i \neq j} \langle x_i, x_j \rangle$
of an `n`-point configuration $X$. -/
noncomputable def sphericalMaxInner {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ (i j : Fin n), i ≠ j ∧ r = ⟪X i, X j⟫_ℝ}

theorem sphericalMaxInner_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    sphericalMaxInner X = sSup {r : ℝ | ∃ (i j : Fin n), i ≠ j ∧ r = ⟪X i, X j⟫_ℝ} :=
  rfl

/-- A spherical configuration `X` is a **spherical code** (Tammes minimizer) if it globally
minimizes `sphericalMaxInner` over all `n`-point spherical configurations in $S^{d-1}$. -/
def IsSphericalCodeMin {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSphericalConfig X ∧
    ∀ Y : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalConfig Y →
      sphericalMaxInner X ≤ sphericalMaxInner Y

theorem isSphericalCodeMin_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSphericalCodeMin X = (IsSphericalConfig X ∧
      ∀ Y : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalConfig Y →
        sphericalMaxInner X ≤ sphericalMaxInner Y) :=
  rfl

/-- An index `j` is a **softmax rattler** of $X$ if
$\mathrm{dist}(x_j, \mathrm{conv}\{x_i\}_{i \neq j}) > \delta(X)$. -/
def IsSoftmaxRattler {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) : Prop :=
  softmaxSep X < Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j}))

theorem isSoftmaxRattler_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    IsSoftmaxRattler X j =
      (softmaxSep X < Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j}))) :=
  rfl

/-- An index `j` is a **Tammes rattler** of $X$ if
$\max_{i \neq j} \langle x_i, x_j \rangle < \alpha(X)$. -/
def IsTammesRattler {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) : Prop :=
  sSup {r : ℝ | ∃ i : Fin n, i ≠ j ∧ r = ⟪X i, X j⟫_ℝ} < sphericalMaxInner X

theorem isTammesRattler_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    IsTammesRattler X j =
      (sSup {r : ℝ | ∃ i : Fin n, i ≠ j ∧ r = ⟪X i, X j⟫_ℝ} < sphericalMaxInner X) :=
  rfl

/-- A subset `S` of indices of `W` forms the vertices of a `p`-point origin-centered regular
simplex on $S^{d-1}$ if $|S| = p \ge 2$, every vertex has unit norm, and distinct vertices have
pairwise inner product $-1/(p - 1)$. -/
def IsOriginRegularSimplex {d n : ℕ} (S : Finset (Fin n))
    (W : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  2 ≤ S.card ∧ (∀ i ∈ S, ‖W i‖ = 1) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪W i, W j⟫_ℝ = -((S.card - 1 : ℕ) : ℝ)⁻¹

theorem isOriginRegularSimplex_def {d n : ℕ} (S : Finset (Fin n))
    (W : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsOriginRegularSimplex S W = (2 ≤ S.card ∧ (∀ i ∈ S, ‖W i‖ = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪W i, W j⟫_ℝ = -((S.card - 1 : ℕ) : ℝ)⁻¹) :=
  rfl

/-- A subset `S` of indices of `W` forms the vertices of an orthoplex (cross-polytope) on
$S^{d-1}$ if `S` partitions into $r \ge 1$ pairwise orthogonal antipodal pairs of unit vectors. -/
def IsOrthoplexOn {d n : ℕ} (S : Finset (Fin n))
    (W : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (r : ℕ) (P : Fin r → Finset (Fin n)),
    1 ≤ r ∧
    (∀ a b : Fin r, a ≠ b → Disjoint (P a) (P b)) ∧
    Finset.univ.biUnion P = S ∧
    (∀ a : Fin r, IsOriginRegularSimplex (P a) W ∧ (P a).card = 2) ∧
    (∀ a b : Fin r, a ≠ b →
      Submodule.span ℝ (W '' (P a : Set (Fin n))) ⟂
        Submodule.span ℝ (W '' (P b : Set (Fin n))))

theorem isOrthoplexOn_def {d n : ℕ} (S : Finset (Fin n))
    (W : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsOrthoplexOn S W = (∃ (r : ℕ) (P : Fin r → Finset (Fin n)),
      1 ≤ r ∧
      (∀ a b : Fin r, a ≠ b → Disjoint (P a) (P b)) ∧
      Finset.univ.biUnion P = S ∧
      (∀ a : Fin r, IsOriginRegularSimplex (P a) W ∧ (P a).card = 2) ∧
      (∀ a b : Fin r, a ≠ b →
        Submodule.span ℝ (W '' (P a : Set (Fin n))) ⟂
          Submodule.span ℝ (W '' (P b : Set (Fin n))))) :=
  rfl

/-- A softmax code `W` is **low-entropy** with parameter `p` if it consists of the vertices of a
`p`-point origin-centered regular simplex along with an orthoplex, both orthogonal to each other
and together spanning $\mathbb{R}^d$. -/
def IsLowEntropySoftmaxCode {d n : ℕ} (p : ℕ)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSoftmaxCode W ∧
    ∃ (S_simp S_orth : Finset (Fin n)),
      Disjoint S_simp S_orth ∧
      S_simp ∪ S_orth = Finset.univ ∧
      S_simp.card = p ∧
      IsOriginRegularSimplex S_simp W ∧
      IsOrthoplexOn S_orth W ∧
      Submodule.span ℝ (W '' (S_simp : Set (Fin n))) ⟂
        Submodule.span ℝ (W '' (S_orth : Set (Fin n))) ∧
      Submodule.span ℝ (Set.range W) = ⊤

theorem isLowEntropySoftmaxCode_def {d n : ℕ} (p : ℕ)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsLowEntropySoftmaxCode p W = (IsSoftmaxCode W ∧
      ∃ (S_simp S_orth : Finset (Fin n)),
        Disjoint S_simp S_orth ∧
        S_simp ∪ S_orth = Finset.univ ∧
        S_simp.card = p ∧
        IsOriginRegularSimplex S_simp W ∧
        IsOrthoplexOn S_orth W ∧
        Submodule.span ℝ (W '' (S_simp : Set (Fin n))) ⟂
          Submodule.span ℝ (W '' (S_orth : Set (Fin n))) ∧
        Submodule.span ℝ (Set.range W) = ⊤) :=
  rfl

/-- A softmax code `W` is **high-entropy** with parameter `p` if it consists of the vertices of
mutually orthogonal `p`- or `(p + 1)`-point origin-centered regular simplices that together span
$\mathbb{R}^d$. -/
def IsHighEntropySoftmaxCode {d n : ℕ} (p : ℕ)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSoftmaxCode W ∧
    ∃ (l : ℕ) (S : Fin l → Finset (Fin n)),
      1 ≤ l ∧
      (∀ a b : Fin l, a ≠ b → Disjoint (S a) (S b)) ∧
      Finset.univ.biUnion S = Finset.univ ∧
      (∀ a : Fin l, ((S a).card = p ∨ (S a).card = p + 1) ∧ IsOriginRegularSimplex (S a) W) ∧
      (∀ a b : Fin l, a ≠ b →
        Submodule.span ℝ (W '' (S a : Set (Fin n))) ⟂
          Submodule.span ℝ (W '' (S b : Set (Fin n)))) ∧
      Submodule.span ℝ (Set.range W) = ⊤

theorem isHighEntropySoftmaxCode_def {d n : ℕ} (p : ℕ)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsHighEntropySoftmaxCode p W = (IsSoftmaxCode W ∧
      ∃ (l : ℕ) (S : Fin l → Finset (Fin n)),
        1 ≤ l ∧
        (∀ a b : Fin l, a ≠ b → Disjoint (S a) (S b)) ∧
        Finset.univ.biUnion S = Finset.univ ∧
        (∀ a : Fin l, ((S a).card = p ∨ (S a).card = p + 1) ∧ IsOriginRegularSimplex (S a) W) ∧
        (∀ a b : Fin l, a ≠ b →
          Submodule.span ℝ (W '' (S a : Set (Fin n))) ⟂
            Submodule.span ℝ (W '' (S b : Set (Fin n)))) ∧
        Submodule.span ℝ (Set.range W) = ⊤) :=
  rfl

/-- The reduced batch objective $\mathcal{L}_{\tau, c}(X) := \sum_k \log\bigl(c + \sum_{j \neq k}
\exp(\langle x_j, x_k \rangle / \tau)\bigr)$. -/
noncomputable def batchLoss {d n : ℕ} (τ c : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin n, Real.log (c + ∑ j ∈ Finset.univ.erase k, Real.exp (⟪X j, X k⟫_ℝ / τ))

theorem batchLoss_def {d n : ℕ} (τ c : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    batchLoss τ c X =
      ∑ k : Fin n, Real.log (c + ∑ j ∈ Finset.univ.erase k, Real.exp (⟪X j, X k⟫_ℝ / τ)) :=
  rfl

/-- The scalar objective $f_{n,\tau}(x) := (x + 1) \log(n - x - 1 + e^{1/\tau} + x e^{-1/(\tau x)})$
governing the cross-entropy loss of orthogonal regular-simplex configurations. -/
noncomputable def scalarBatchObj (n : ℕ) (τ x : ℝ) : ℝ :=
  (x + 1) * Real.log ((n : ℝ) - x - 1 + Real.exp (1 / τ) + x * Real.exp (-1 / (τ * x)))

theorem scalarBatchObj_def (n : ℕ) (τ x : ℝ) :
    scalarBatchObj n τ x =
      (x + 1) * Real.log ((n : ℝ) - x - 1 + Real.exp (1 / τ) + x * Real.exp (-1 / (τ * x))) :=
  rfl

end

/-! ### Basic API for `softmaxSep` and `sphericalMaxInner` -/

public section

theorem softmaxSep_le_infDist {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    softmaxSep X ≤ Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})) := by
  rw [softmaxSep_def]
  exact csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self j)

theorem exists_eq_softmaxSep {d n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ j : Fin n, Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})) = softmaxSep X := by
  have : NeZero n := ⟨hn.ne'⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨j, _, hj_min⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin n ↦ Metric.infDist (X k) (convexHull ℝ (X '' {i | i ≠ k}))) hne
  refine ⟨j, le_antisymm ?_ (softmaxSep_le_infDist X j)⟩
  rw [softmaxSep_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  exact hj_min k (Finset.mem_univ k)

theorem le_softmaxSep_iff {d n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    r ≤ softmaxSep X ↔ ∀ j : Fin n, r ≤ Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})) := by
  refine ⟨fun h j ↦ h.trans (softmaxSep_le_infDist X j), fun h ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_eq_softmaxSep hn X
  rw [← hj]
  exact h j

theorem softmaxSep_nonneg {d n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ softmaxSep X :=
  (le_softmaxSep_iff hn X 0).mpr fun _ ↦ Metric.infDist_nonneg

private def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

private lemma offDiagPairs_nonempty {n : ℕ} (hn : 2 ≤ n) : (offDiagPairs n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [offDiagPairs, Fin.ext_iff]

private lemma sphericalMaxInner_eq_image {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    sphericalMaxInner X =
      sSup ((fun p : Fin n × Fin n ↦ ⟪X p.1, X p.2⟫_ℝ) '' (offDiagPairs n : Set _)) := by
  rw [sphericalMaxInner_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Prod.exists, offDiagPairs]
  tauto

theorem inner_le_sphericalMaxInner {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {i j : Fin n} (hij : i ≠ j) :
    ⟪X i, X j⟫_ℝ ≤ sphericalMaxInner X := by
  rw [sphericalMaxInner_eq_image]
  exact le_csSup ((offDiagPairs n).finite_toSet.image _).bddAbove
    ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

theorem exists_eq_sphericalMaxInner {d n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ (i j : Fin n), i ≠ j ∧ ⟪X i, X j⟫_ℝ = sphericalMaxInner X := by
  obtain ⟨⟨i, j⟩, hp_mem, hp_max⟩ := Finset.exists_max_image (offDiagPairs n)
    (fun p : Fin n × Fin n ↦ ⟪X p.1, X p.2⟫_ℝ) (offDiagPairs_nonempty hn)
  rw [offDiagPairs, Finset.mem_filter] at hp_mem
  refine ⟨i, j, hp_mem.2, le_antisymm (inner_le_sphericalMaxInner X hp_mem.2) ?_⟩
  rw [sphericalMaxInner_eq_image]
  refine csSup_le ((offDiagPairs_nonempty hn).to_set.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hp_max q hq

theorem sphericalMaxInner_le_iff {d n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    sphericalMaxInner X ≤ r ↔ ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ ≤ r := by
  refine ⟨fun h i j hij ↦ (inner_le_sphericalMaxInner X hij).trans h, fun h ↦ ?_⟩
  obtain ⟨i, j, hij, heq⟩ := exists_eq_sphericalMaxInner hn X
  rw [← heq]
  exact h i j hij

theorem sphericalMaxInner_le_cos_iff_isSphericalCode {d n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) (θ : ℝ) :
    sphericalMaxInner X ≤ Real.cos θ ↔ InnerProductGeometry.IsSphericalCode θ X := by
  rw [sphericalMaxInner_le_iff hn X, InnerProductGeometry.isSphericalCode_iff]
  exact ⟨fun h ↦ ⟨hX, h⟩, fun ⟨_, h⟩ ↦ h⟩

theorem IsSphericalConfig.sphericalMaxInner_le_one {d n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) :
    sphericalMaxInner X ≤ 1 :=
  (sphericalMaxInner_le_iff hn X 1).mpr fun i j _ ↦ hX.inner_le_one i j

private def probSimplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private lemma isCompact_probSimplexSet (ι : Type*) [Fintype ι] :
    IsCompact (probSimplexSet ι) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have heq : probSimplexSet ι =
        (⋂ i : ι, {w : ι → ℝ | 0 ≤ w i}) ∩ {w : ι → ℝ | ∑ i, w i = 1} := by
      ext w
      simp [probSimplexSet]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_eq (by fun_prop) continuous_const
  · intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : ι, w j := Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2

private lemma convexHull_offDiag_eq_range_probSimplex {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    convexHull ℝ (X '' {i | i ≠ j}) =
      Set.range fun w : probSimplexSet {i : Fin n // i ≠ j} ↦ ∑ i, w.1 i • X i.1 := by
  apply le_antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨⟨Pi.single ⟨i, hi⟩ 1, ?_⟩, ?_⟩
      · refine ⟨fun k ↦ ?_, ?_⟩
        · by_cases hk : k = ⟨i, hi⟩ <;> simp [hk]
        · simp
      · simp
    · have hconv : Convex ℝ (probSimplexSet {i : Fin n // i ≠ j}) := by
        intro u hu v hv a b ha hb hab
        refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, hv.2, hab]
      let L : ({i : Fin n // i ≠ j} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        { toFun := fun w ↦ ∑ i, w i • X i.1
          map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by simp [mul_smul, Finset.smul_sum] }
      have hlin : Convex ℝ (L '' probSimplexSet {i : Fin n // i ≠ j}) := hconv.linear_image L
      convert hlin using 1
      ext y
      simp [L]
  · rintro _ ⟨w, rfl⟩
    exact (convex_convexHull ℝ (X '' {i | i ≠ j})).sum_mem (fun i _ ↦ w.2.1 i) w.2.2 fun i _ ↦
      subset_convexHull ℝ _ ⟨i.1, i.2, rfl⟩

private lemma continuous_finset_inf'_of_continuous {α β : Type*}
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    {s : Finset α} (hs : s.Nonempty) {X : Type*} [TopologicalSpace X]
    {f : α → X → β} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ s.inf' hs fun a ↦ f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).inf' hs fun b ↦ f b x) =
          fun x ↦ min (f a x) (t.inf' ht fun b ↦ f b x) := by
        ext x
        exact Finset.inf'_insert (f := fun b ↦ f b x) (H := ht)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sup'_of_continuous {α β : Type*}
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    {s : Finset α} (hs : s.Nonempty) {X : Type*} [TopologicalSpace X]
    {f : α → X → β} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ s.sup' hs fun a ↦ f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).sup' hs fun b ↦ f b x) =
          fun x ↦ max (f a x) (t.sup' ht fun b ↦ f b x) := by
        ext x
        exact Finset.sup'_insert (f := fun b ↦ f b x) (H := ht)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sum_of_continuous {α β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Finset α} {X : Type*} [TopologicalSpace X]
    {f : α → X → β} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a t, f b x) = fun x ↦ f a x + ∑ b ∈ t, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem continuous_softmaxSep (d n : ℕ) :
    Continuous (softmaxSep (d := d) (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · have hconst : (softmaxSep (d := d) (n := 0)) = fun _ ↦ sInf ∅ := by
      ext X
      simp [softmaxSep_def]
    rw [hconst]
    exact continuous_const
  · by_cases hn2 : n = 1
    · subst hn2
      have hconst : (softmaxSep (d := d) (n := 1)) = fun _ ↦ 0 := by
        ext X
        have h1 : ∀ j : Fin 1, Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})) = 0 := by
          intro j
          have hempty : ({i : Fin 1 | i ≠ j} : Set (Fin 1)) = ∅ := by
            ext i
            simp [Subsingleton.elim i j]
          simp [hempty]
        simp [softmaxSep_def, h1]
      rw [hconst]
      exact continuous_const
    · have hn2' : 2 ≤ n := by omega
      have : NeZero n := ⟨hn'.ne'⟩
      have heq : (softmaxSep (d := d) (n := n)) =
          fun X ↦ Finset.univ.inf' Finset.univ_nonempty
            fun j : Fin n ↦ Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})) := by
        ext X
        apply le_antisymm
        · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ softmaxSep_le_infDist X j
        · obtain ⟨j, hj⟩ := exists_eq_softmaxSep hn' X
          rw [← hj]
          exact Finset.inf'_le _ (Finset.mem_univ j)
      rw [heq]
      refine continuous_finset_inf'_of_continuous Finset.univ_nonempty fun j _ ↦ ?_
      have hne : Nonempty {i : Fin n // i ≠ j} := by
        by_cases hj0 : j = ⟨0, hn'⟩
        · refine ⟨⟨⟨1, by omega⟩, ?_⟩⟩
          subst hj0
          simp [Fin.ext_iff]
        · exact ⟨⟨⟨0, hn'⟩, Ne.symm hj0⟩⟩
      have : CompactSpace (probSimplexSet {i : Fin n // i ≠ j}) :=
        isCompact_iff_compactSpace.mp (isCompact_probSimplexSet _)
      have : Nonempty (probSimplexSet {i : Fin n // i ≠ j}) :=
        ⟨⟨Pi.single (Classical.arbitrary _) 1,
          fun k ↦ by by_cases hk : k = Classical.arbitrary _ <;> simp [hk], by simp⟩⟩
      have hdist : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
          Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j}))) =
          fun X ↦ ⨅ w : probSimplexSet {i : Fin n // i ≠ j}, ‖X j - ∑ i, w.1 i • X i.1‖ := by
        ext X
        rw [convexHull_offDiag_eq_range_probSimplex, Metric.infDist_eq_iInf]
        refine le_antisymm ?_ ?_
        · refine le_ciInf fun w ↦ ?_
          have hle := ciInf_le
            (f := fun y : Set.range (fun w : probSimplexSet {i : Fin n // i ≠ j} ↦
              ∑ i, w.1 i • X i.1) ↦ dist (X j) y.1)
            ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩ ⟨_, ⟨w, rfl⟩⟩
          simpa [dist_eq_norm] using hle
        · refine le_ciInf fun y ↦ ?_
          obtain ⟨w, hw⟩ := y.2
          have hle := ciInf_le (f := fun w : probSimplexSet {i : Fin n // i ≠ j} ↦
              ‖X j - ∑ i, w.1 i • X i.1‖)
            ⟨0, by rintro _ ⟨w', rfl⟩; exact norm_nonneg _⟩ w
          simpa [dist_eq_norm, ← hw] using hle
      rw [hdist]
      refine Continuous.iInf_of_compactSpace
        (f := fun p : probSimplexSet {i : Fin n // i ≠ j} ×
            (Fin n → EuclideanSpace ℝ (Fin d)) ↦ ‖p.2 j - ∑ i, p.1.1 i • p.2 i.1‖) ?_
      refine (((continuous_apply j).comp continuous_snd).sub ?_).norm
      refine continuous_finset_sum_of_continuous fun i _ ↦ ?_
      exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_apply i.1).comp continuous_snd)

theorem isClosed_softmaxCodes (d n : ℕ) : IsClosed (softmaxCodes d n) := by
  have heq : softmaxCodes d n = sphericalConfigSet d n ∩
      ⋂ (Y : Fin n → EuclideanSpace ℝ (Fin d)) (_ : IsSphericalConfig Y),
        {X | softmaxSep Y ≤ softmaxSep X} := by
    ext X
    simp [softmaxCodes_def, IsSoftmaxCode]
  rw [heq]
  refine (isCompact_sphericalConfigSet d n).isClosed.inter ?_
  refine isClosed_iInter fun Y ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le continuous_const (continuous_softmaxSep d n)

theorem isCompact_softmaxCodes (d n : ℕ) : IsCompact (softmaxCodes d n) :=
  (isCompact_sphericalConfigSet d n).of_isClosed_subset (isClosed_softmaxCodes d n)
    fun _ hW ↦ hW.1

theorem exists_isSoftmaxCode {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ W : Fin n → EuclideanSpace ℝ (Fin d), IsSoftmaxCode W := by
  obtain ⟨W, hW_mem, hW_max⟩ := (isCompact_sphericalConfigSet d n).exists_isMaxOn
    (nonempty_sphericalConfigSet hd n) (continuous_softmaxSep d n).continuousOn
  exact ⟨W, hW_mem, fun Y hY ↦ hW_max hY⟩

theorem exists_isSphericalCodeMin {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    ∃ X : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalCodeMin X := by
  have hcont : Continuous (sphericalMaxInner (d := d) (n := n)) := by
    have heq : (sphericalMaxInner (d := d) (n := n)) =
        fun X ↦ (offDiagPairs n).sup' (offDiagPairs_nonempty hn) fun p ↦ ⟪X p.1, X p.2⟫_ℝ := by
      ext X
      apply le_antisymm
      · refine (sphericalMaxInner_le_iff hn X _).mpr fun i j hij ↦ ?_
        have hmem : (i, j) ∈ offDiagPairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
        exact Finset.le_sup' (fun p : Fin n × Fin n ↦ ⟪X p.1, X p.2⟫_ℝ) hmem
      · refine Finset.sup'_le _ _ fun p hp ↦ ?_
        rw [offDiagPairs, Finset.mem_filter] at hp
        exact inner_le_sphericalMaxInner X hp.2
    rw [heq]
    refine continuous_finset_sup'_of_continuous (offDiagPairs_nonempty hn) fun p _ ↦ ?_
    fun_prop
  obtain ⟨X, hX_mem, hX_min⟩ := (isCompact_sphericalConfigSet d n).exists_isMinOn
    (nonempty_sphericalConfigSet hd n) hcont.continuousOn
  exact ⟨X, hX_mem, fun Y hY ↦ hX_min hY⟩

theorem exists_selfCrossEntropyLoss_minimizer_on_softmaxCodes {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) (τ : ℝ) :
    ∃ W ∈ softmaxCodes d n, ∀ W' ∈ softmaxCodes d n,
      selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W' := by
  obtain ⟨W₀, hW₀⟩ := exists_isSoftmaxCode hd n
  have hcont : Continuous (selfCrossEntropyLoss (d := d) (n := n) τ) := by
    unfold selfCrossEntropyLoss
    refine continuous_const.mul ?_
    refine continuous_finset_sum_of_continuous fun k _ ↦ Continuous.neg ?_
    have hnum : Continuous fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
        Real.exp (⟪X k, X k⟫_ℝ / τ) := by fun_prop
    have hden : Continuous fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin n, Real.exp (⟪X j, X k⟫_ℝ / τ) :=
      continuous_finset_sum_of_continuous fun j _ ↦ by fun_prop
    refine (hnum.div hden fun X ↦ ?_).log fun X ↦ ?_
    · have : Nonempty (Fin n) := ⟨k⟩
      exact (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    · have : Nonempty (Fin n) := ⟨k⟩
      exact div_ne_zero (Real.exp_ne_zero _)
        (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  obtain ⟨W, hW_mem, hW_min⟩ := (isCompact_softmaxCodes d n).exists_isMinOn
    ⟨W₀, hW₀⟩ hcont.continuousOn
  exact ⟨W, hW_mem, fun W' hW' ↦ hW_min hW'⟩

end

end Papers.arxiv_2603_20587
