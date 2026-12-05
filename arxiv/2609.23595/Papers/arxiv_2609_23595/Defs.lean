module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, "On Kahn's flow conjecture",
   arXiv:2609.23595, https://arxiv.org/abs/2609.23595. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.Combinatorics.Network.BipartiteCoupling

/-!
# Core Definitions for "On Kahn's flow conjecture"

Core definitions on the discrete hypercube $\Omega = 2^{[n]}$ (`Finset (Fin n)`) and
two-subspace geometry used throughout the formalization of Peter Keevash's paper
*On Kahn's flow conjecture* (`arXiv:2609.23595`).

## Main definitions
- `downsetStar`: the star $\mathcal{D}(i) = \{A \in \mathcal{D} : i \in A\}$.
- `FlowsUpward`: upward flow relation between nonnegative functions on $2^{[n]}$.
- `IsAntipodal`, `IsBoolValued`, `IsBoolAntipodal`, `posPart`, `dualFamily`, `dualBool`.
- `expect`, `cov`, `chi`, `fourierCoeff`, `coordIndicator`, `indicator`, `monomial`.
- `kahnWeight`, `kahnLinear`: the linear function $L_\lambda(x) = \sum_i \lambda_i x_i$.
- `inf`, `flipEnergy`, `energy`, `maxInfWeight`: influences, $L^p$ flip energies, and $W(f, g)$.
- `IsJunta`, `IsFamilyJunta`, `condExpectOn`, `disagreeProb`.
- `compression`, `halmosRemainder`: two-subspace compression $C = PQP|_U$ and remainder $U_*$.
- `supportFamily`, `supportSubspace`, `fourierSubspace`, `hadamardMatrix`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_23595

open scoped BigOperators RealInnerProductSpace

/-! ### Families, Stars, and Upward Flows -/

/-- The star $\mathcal{D}(i) = \{A \in \mathcal{D} : i \in A\}$ of a family $\mathcal{D}$ at
coordinate $i \in [n]$. -/
def downsetStar {n : ℕ} (D : Finset (Finset (Fin n))) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  D.filter fun A => i ∈ A

lemma downsetStar_def {n : ℕ} (D : Finset (Finset (Fin n))) (i : Fin n) :
    downsetStar D i = D.filter fun A => i ∈ A := by rfl

@[simp]
lemma mem_downsetStar {n : ℕ} {D : Finset (Finset (Fin n))} {i : Fin n}
    {A : Finset (Fin n)} : A ∈ downsetStar D i ↔ A ∈ D ∧ i ∈ A := by
  simp [downsetStar_def]

/-- Given $p, q : 2^{[n]} \to \mathbb{R}$, $p$ flows upward to $q$ if there exists a nonnegative
coupling $\beta(x, y) \ge 0$, supported on pairs $x \subseteq y$, with marginals
$\sum_y \beta(x, y) = p(x)$ and $\sum_x \beta(x, y) = q(y)$. -/
def FlowsUpward {n : ℕ} (p q : Finset (Fin n) → ℝ) : Prop :=
  ∃ β : Finset (Fin n) → Finset (Fin n) → ℝ,
    TauCeti.IsEdgeSupportedCoupling (· ⊆ ·) p q β

lemma flowsUpward_def {n : ℕ} (p q : Finset (Fin n) → ℝ) :
    FlowsUpward p q = ∃ β : Finset (Fin n) → Finset (Fin n) → ℝ,
      TauCeti.IsEdgeSupportedCoupling (· ⊆ ·) p q β := by rfl

lemma flowsUpward_iff {n : ℕ} {p q : Finset (Fin n) → ℝ} :
    FlowsUpward p q ↔
      ∃ β : Finset (Fin n) → Finset (Fin n) → ℝ,
        (∀ x y, 0 ≤ β x y) ∧
        (∀ x y, ¬ x ⊆ y → β x y = 0) ∧
        (∀ x, ∑ y, β x y = p x) ∧
        (∀ y, ∑ x, β x y = q y) := by
  simp [flowsUpward_def, TauCeti.isEdgeSupportedCoupling_iff]

/-! ### Boolean and Antipodal Functions -/

/-- A real-valued function $h : 2^{[n]} \to \mathbb{R}$ is antipodal if $h(\bar{x}) = -h(x)$
for all $x \subseteq [n]$. -/
def IsAntipodal {n : ℕ} (h : Finset (Fin n) → ℝ) : Prop :=
  ∀ x : Finset (Fin n), h xᶜ = -h x

lemma isAntipodal_def {n : ℕ} (h : Finset (Fin n) → ℝ) :
    IsAntipodal h = ∀ x : Finset (Fin n), h xᶜ = -h x := by rfl

@[simp]
lemma isAntipodal_iff {n : ℕ} {h : Finset (Fin n) → ℝ} :
    IsAntipodal h ↔ ∀ x : Finset (Fin n), h xᶜ = -h x := by rfl

/-- A function $f : 2^{[n]} \to \mathbb{R}$ is $\{0, 1\}$-valued (Boolean). -/
def IsBoolValued {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ x : Finset (Fin n), f x = 0 ∨ f x = 1

lemma isBoolValued_def {n : ℕ} (f : Finset (Fin n) → ℝ) :
    IsBoolValued f = ∀ x : Finset (Fin n), f x = 0 ∨ f x = 1 := by rfl

@[simp]
lemma isBoolValued_iff {n : ℕ} {f : Finset (Fin n) → ℝ} :
    IsBoolValued f ↔ ∀ x : Finset (Fin n), f x = 0 ∨ f x = 1 := by rfl

/-- A $\{0, 1\}$-valued function $g : 2^{[n]} \to \{0, 1\}$ is antipodal if
$g(x) + g(\bar{x}) = 1$ for all $x \subseteq [n]$. -/
def IsBoolAntipodal {n : ℕ} (g : Finset (Fin n) → ℝ) : Prop :=
  ∀ x : Finset (Fin n), g x + g xᶜ = 1

lemma isBoolAntipodal_def {n : ℕ} (g : Finset (Fin n) → ℝ) :
    IsBoolAntipodal g = ∀ x : Finset (Fin n), g x + g xᶜ = 1 := by rfl

@[simp]
lemma isBoolAntipodal_iff {n : ℕ} {g : Finset (Fin n) → ℝ} :
    IsBoolAntipodal g ↔ ∀ x : Finset (Fin n), g x + g xᶜ = 1 := by rfl

/-- Positive part $h_+(x) = \max(h(x), 0)$. -/
def posPart {n : ℕ} (h : Finset (Fin n) → ℝ) (x : Finset (Fin n)) : ℝ :=
  max (h x) 0

lemma posPart_def {n : ℕ} (h : Finset (Fin n) → ℝ) :
    posPart h = fun x => max (h x) 0 := by rfl

@[simp]
lemma posPart_apply {n : ℕ} (h : Finset (Fin n) → ℝ) (x : Finset (Fin n)) :
    posPart h x = max (h x) 0 := by rfl

/-- The indicator function $1_{\mathcal{A}} : 2^{[n]} \to \{0, 1\}$ of a set family
$\mathcal{A} \subseteq 2^{[n]}$. -/
def indicator {n : ℕ} (A : Finset (Finset (Fin n))) (x : Finset (Fin n)) : ℝ :=
  if x ∈ A then 1 else 0

lemma indicator_def {n : ℕ} (A : Finset (Finset (Fin n))) :
    indicator A = fun x => if x ∈ A then 1 else 0 := by rfl

@[simp]
lemma indicator_apply {n : ℕ} (A : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    indicator A x = if x ∈ A then 1 else 0 := by rfl

/-- The coordinate indicator $x_i = 1_{\{i \in x\}}$. -/
def coordIndicator {n : ℕ} (i : Fin n) (x : Finset (Fin n)) : ℝ :=
  if i ∈ x then 1 else 0

lemma coordIndicator_def {n : ℕ} (i : Fin n) :
    coordIndicator i = fun x => if i ∈ x then 1 else 0 := by rfl

@[simp]
lemma coordIndicator_apply {n : ℕ} (i : Fin n) (x : Finset (Fin n)) :
    coordIndicator i x = if i ∈ x then 1 else 0 := by rfl

/-- The support family $\{x \in 2^{[n]} : f(x) = 1\}$ of a Boolean function $f$. -/
def supportFamily {n : ℕ} (f : Finset (Fin n) → ℝ) : Finset (Finset (Fin n)) :=
  by classical exact Finset.univ.filter fun x => f x = 1

lemma supportFamily_def {n : ℕ} (f : Finset (Fin n) → ℝ) :
    supportFamily f = by classical exact Finset.univ.filter fun x => f x = 1 := by rfl

@[simp]
lemma mem_supportFamily {n : ℕ} {f : Finset (Fin n) → ℝ} {x : Finset (Fin n)} :
    x ∈ supportFamily f ↔ f x = 1 := by
  classical simp [supportFamily_def]

/-- The dual family $\mathcal{G}^\dagger = \Omega \setminus \{\bar{S} : S \in \mathcal{G}\}
= \{S \in \Omega : \bar{S} \notin \mathcal{G}\}$. -/
def dualFamily {n : ℕ} (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => Sᶜ ∉ G

lemma dualFamily_def {n : ℕ} (G : Finset (Finset (Fin n))) :
    dualFamily G = Finset.univ.filter fun S => Sᶜ ∉ G := by rfl

@[simp]
lemma mem_dualFamily {n : ℕ} {G : Finset (Finset (Fin n))} {S : Finset (Fin n)} :
    S ∈ dualFamily G ↔ Sᶜ ∉ G := by
  simp [dualFamily_def]

/-- The dual Boolean function $r^\dagger(x) = 1 - r(\bar{x})$. -/
def dualBool {n : ℕ} (r : Finset (Fin n) → ℝ) (x : Finset (Fin n)) : ℝ :=
  1 - r xᶜ

lemma dualBool_def {n : ℕ} (r : Finset (Fin n) → ℝ) :
    dualBool r = fun x => 1 - r xᶜ := by rfl

@[simp]
lemma dualBool_apply {n : ℕ} (r : Finset (Fin n) → ℝ) (x : Finset (Fin n)) :
    dualBool r x = 1 - r xᶜ := by rfl

/-- The monomial $M_S(x) = \prod_{i \in S} x_i = 1_{\{S \subseteq x\}}$. -/
def monomial {n : ℕ} (S x : Finset (Fin n)) : ℝ :=
  if S ⊆ x then 1 else 0

lemma monomial_def {n : ℕ} (S : Finset (Fin n)) :
    monomial S = fun x => if S ⊆ x then 1 else 0 := by rfl

@[simp]
lemma monomial_apply {n : ℕ} (S x : Finset (Fin n)) :
    monomial S x = if S ⊆ x then 1 else 0 := by rfl

/-! ### Uniform Expectation, Covariance, and Fourier Analysis -/

/-- Uniform expectation $\mathbb{E}[f(X)] = 2^{-n} \sum_{x \subseteq [n]} f(x)$. -/
def expect {n : ℕ} (f : Finset (Fin n) → ℝ) : ℝ :=
  (∑ x : Finset (Fin n), f x) / (2 : ℝ) ^ n

lemma expect_def {n : ℕ} (f : Finset (Fin n) → ℝ) :
    expect f = (∑ x : Finset (Fin n), f x) / (2 : ℝ) ^ n := by rfl

/-- Uniform covariance $\mathrm{Cov}(f, g) = \mathbb{E}[fg] - \mathbb{E}[f]\mathbb{E}[g]$. -/
def cov {n : ℕ} (f g : Finset (Fin n) → ℝ) : ℝ :=
  expect (fun x => f x * g x) - expect f * expect g

lemma cov_def {n : ℕ} (f g : Finset (Fin n) → ℝ) :
    cov f g = expect (fun x => f x * g x) - expect f * expect g := by rfl

/-- The Walsh–Fourier character $\chi_S(x) = (-1)^{|S \cap x|}$. -/
def chi {n : ℕ} (S x : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ (S ∩ x).card

lemma chi_def {n : ℕ} (S : Finset (Fin n)) :
    chi S = fun x => (-1 : ℝ) ^ (S ∩ x).card := by rfl

@[simp]
lemma chi_apply {n : ℕ} (S x : Finset (Fin n)) :
    chi S x = (-1 : ℝ) ^ (S ∩ x).card := by rfl

/-- The Fourier coefficient $\widehat{f}(S) = \mathbb{E}[f(X)\chi_S(X)]$. -/
def fourierCoeff {n : ℕ} (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  expect fun x => f x * chi S x

lemma fourierCoeff_def {n : ℕ} (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff f S = expect fun x => f x * chi S x := by rfl

/-- The linear weight $\lambda_i = \sum_{T \ni i} \lambda_T(i)$ for a family of weights
$\lambda_T(i)$. -/
def kahnWeight {n : ℕ} (lam : Finset (Fin n) → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), lam T i

lemma kahnWeight_def {n : ℕ} (lam : Finset (Fin n) → Fin n → ℝ) (i : Fin n) :
    kahnWeight lam i =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), lam T i := by rfl

/-- The linear function $L_\lambda(x) = \sum_{i=1}^n \lambda_i x_i$ in Kahn's flow conjecture. -/
def kahnLinear {n : ℕ} (lam : Finset (Fin n) → Fin n → ℝ) (x : Finset (Fin n)) : ℝ :=
  ∑ i : Fin n, kahnWeight lam i * coordIndicator i x

lemma kahnLinear_def {n : ℕ} (lam : Finset (Fin n) → Fin n → ℝ) (x : Finset (Fin n)) :
    kahnLinear lam x = ∑ i : Fin n, kahnWeight lam i * coordIndicator i x := by rfl

/-! ### Influences, Flip Energies, and Juntas -/

/-- The coordinate influence $\mathrm{Inf}_i[f] = \mathbb{P}(f(X) \ne f(X \triangle \{i\}))$. -/
def inf {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  by classical
  exact ((Finset.univ.filter fun x : Finset (Fin n) => f x ≠ f (symmDiff x {i})).card : ℝ) /
    (2 : ℝ) ^ n

lemma inf_def {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    inf f i =
      by classical
      exact ((Finset.univ.filter fun x : Finset (Fin n) =>
        f x ≠ f (symmDiff x {i})).card : ℝ) / (2 : ℝ) ^ n := by rfl

/-- The $L^p$ flip energy $\mathcal{E}_T^{(p)}(f) = \mathbb{E}|f(X) - f(X \triangle T)|^p$. -/
def flipEnergy {n : ℕ} (p : ℕ) (T : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : ℝ :=
  expect fun x => |f x - f (symmDiff x T)| ^ p

lemma flipEnergy_def {n : ℕ} (p : ℕ) (T : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    flipEnergy p T f = expect fun x => |f x - f (symmDiff x T)| ^ p := by rfl

/-- The weighted flip energy
$\mathcal{E}_g(f) = \sum_{T \ne \emptyset} \widehat{g}(T)^2 \mathcal{E}_T^{(2)}(f)$. -/
def energy {n : ℕ} (g f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))),
    fourierCoeff g T ^ 2 * flipEnergy 2 T f

lemma energy_def {n : ℕ} (g f : Finset (Fin n) → ℝ) :
    energy g f =
      ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))),
        fourierCoeff g T ^ 2 * flipEnergy 2 T f := by rfl

/-- The weighted maximum-influence functional
$W(f, g) = \sum_{T \ne \emptyset} \widehat{g}(T)^2 \max_{i \in T} \mathrm{Inf}_i[f]$. -/
def maxInfWeight {n : ℕ} (f g : Finset (Fin n) → ℝ) : ℝ :=
  ∑ T : Finset (Fin n),
    if hT : T.Nonempty then fourierCoeff g T ^ 2 * T.sup' hT (inf f) else 0

lemma maxInfWeight_def {n : ℕ} (f g : Finset (Fin n) → ℝ) :
    maxInfWeight f g =
      ∑ T : Finset (Fin n),
        if hT : T.Nonempty then fourierCoeff g T ^ 2 * T.sup' hT (inf f) else 0 := by rfl

/-- A function $g : 2^{[n]} \to \mathbb{R}$ is a $J$-junta if $g(x)$ depends only on
$x \cap J$. -/
def IsJunta {n : ℕ} (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ) : Prop :=
  ∀ x y : Finset (Fin n), x ∩ J = y ∩ J → g x = g y

lemma isJunta_def {n : ℕ} (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    IsJunta J g = ∀ x y : Finset (Fin n), x ∩ J = y ∩ J → g x = g y := by rfl

@[simp]
lemma isJunta_iff {n : ℕ} {J : Finset (Fin n)} {g : Finset (Fin n) → ℝ} :
    IsJunta J g ↔ ∀ x y : Finset (Fin n), x ∩ J = y ∩ J → g x = g y := by rfl

/-- A set family $\mathcal{B} \subseteq 2^{[n]}$ is a $J$-junta if membership $x \in \mathcal{B}$
depends only on $x \cap J$. -/
def IsFamilyJunta {n : ℕ} (J : Finset (Fin n)) (B : Finset (Finset (Fin n))) : Prop :=
  ∀ x y : Finset (Fin n), x ∩ J = y ∩ J → (x ∈ B ↔ y ∈ B)

lemma isFamilyJunta_def {n : ℕ} (J : Finset (Fin n)) (B : Finset (Finset (Fin n))) :
    IsFamilyJunta J B = ∀ x y : Finset (Fin n), x ∩ J = y ∩ J → (x ∈ B ↔ y ∈ B) := by rfl

@[simp]
lemma isFamilyJunta_iff {n : ℕ} {J : Finset (Fin n)} {B : Finset (Finset (Fin n))} :
    IsFamilyJunta J B ↔ ∀ x y : Finset (Fin n), x ∩ J = y ∩ J → (x ∈ B ↔ y ∈ B) := by rfl

/-- The conditional expectation $\mathbb{E}[g(X) \mid X_J = x_J]$, computed by averaging $g$ over
all $z \subseteq [n]$ agreeing with $x$ on $J$. -/
def condExpectOn {n : ℕ} (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ)
    (x : Finset (Fin n)) : ℝ :=
  (∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = x ∩ J), g z) /
    (2 : ℝ) ^ (n - J.card)

lemma condExpectOn_def {n : ℕ} (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ)
    (x : Finset (Fin n)) :
    condExpectOn J g x =
      (∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = x ∩ J), g z) /
        (2 : ℝ) ^ (n - J.card) := by rfl

/-- Disagreement probability $\mathbb{P}(f(X) \ne g(X))$ under the uniform distribution on
$2^{[n]}$. -/
def disagreeProb {n : ℕ} (f g : Finset (Fin n) → ℝ) : ℝ :=
  by classical
  exact ((Finset.univ.filter fun x : Finset (Fin n) => f x ≠ g x).card : ℝ) / (2 : ℝ) ^ n

lemma disagreeProb_def {n : ℕ} (f g : Finset (Fin n) → ℝ) :
    disagreeProb f g =
      by classical
      exact ((Finset.univ.filter fun x : Finset (Fin n) => f x ≠ g x).card : ℝ) /
        (2 : ℝ) ^ n := by rfl

/-! ### Two-Subspace Compression and Hypercube Subspaces -/

/-- Given subspaces $U, V$ of a finite-dimensional real inner product space $E$ with orthogonal
projections $P, Q$, the compression operator $C = PQP|_U : U \to U$. -/
def compression {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) : U →ₗ[ℝ] U :=
  U.orthogonalProjectionOnto.toLinearMap ∘ₗ V.starProjection.toLinearMap ∘ₗ U.subtype

lemma compression_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) :
    compression U V =
      U.orthogonalProjectionOnto.toLinearMap ∘ₗ V.starProjection.toLinearMap ∘ₗ
        U.subtype := by rfl

@[simp]
lemma compression_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (u : U) :
    compression U V u = U.orthogonalProjectionOnto (V.starProjection (u : E)) := by rfl

/-- The Halmos remainder subspace $U_* = U \cap ((U \cap V) \oplus (U \cap V^\perp))^\perp$. -/
def halmosRemainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V : Submodule ℝ E) : Submodule ℝ E :=
  U ⊓ ((U ⊓ V) ⊔ (U ⊓ Vᗮ))ᗮ

lemma halmosRemainder_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V : Submodule ℝ E) :
    halmosRemainder U V = U ⊓ ((U ⊓ V) ⊔ (U ⊓ Vᗮ))ᗮ := by rfl

/-- The subspace $U = \{\phi \in \mathbb{R}^\Omega : \mathrm{supp}(\phi) \subseteq \mathcal{F}\}$
of functions supported on $\mathcal{F} \subseteq 2^{[n]}$. -/
def supportSubspace {n : ℕ} (F : Finset (Finset (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Finset (Fin n))) where
  carrier := {φ | ∀ x, x ∉ F → φ.ofLp x = 0}
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := by simp
  smul_mem' c _ ha x hx := by simp [ha x hx]

@[simp]
lemma mem_supportSubspace {n : ℕ} {F : Finset (Finset (Fin n))}
    {φ : EuclideanSpace ℝ (Finset (Fin n))} :
    φ ∈ supportSubspace F ↔ ∀ x, x ∉ F → φ.ofLp x = 0 := by rfl

/-- The subspace $V = \mathrm{span}\{\chi_T : T \in \mathcal{G}\}$ of functions with Fourier
support contained in $\mathcal{G} \subseteq 2^{[n]}$. -/
def fourierSubspace {n : ℕ} (G : Finset (Finset (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Finset (Fin n))) :=
  Submodule.span ℝ ((fun T => WithLp.toLp 2 (chi T)) '' (G : Set (Finset (Fin n))))

lemma fourierSubspace_def {n : ℕ} (G : Finset (Finset (Fin n))) :
    fourierSubspace G =
      Submodule.span ℝ ((fun T => WithLp.toLp 2 (chi T)) '' (G : Set (Finset (Fin n)))) := by rfl

/-- The orthogonal Walsh–Hadamard matrix $H_{x, S} = N^{-1/2} \chi_S(x)$ with $N = 2^n$. -/
def hadamardMatrix (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.of fun x S => (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S x

lemma hadamardMatrix_def (n : ℕ) :
    hadamardMatrix n = Matrix.of fun x S => (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S x := by rfl

@[simp]
lemma hadamardMatrix_apply (n : ℕ) (x S : Finset (Fin n)) :
    hadamardMatrix n x S = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S x := by rfl

end Papers.arxiv_2609_23595

end
end
