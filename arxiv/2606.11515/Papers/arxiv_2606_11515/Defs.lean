module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Asness, Brendan Keith, Boyan Lazarov,
   Anton Malandii, Stan Uryasev, "Exponential Adaptive Smoothing and Importance Sampling for
   Optimization of the Conditional Value-at-Risk", arXiv:2606.11515,
   https://arxiv.org/abs/2606.11515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


/-!
# Core Definitions for Exponential Adaptive Smoothing and Importance Sampling (EASIeST)

This module defines the shared mathematical objects from Will Asness, Brendan Keith, Boyan Lazarov,
Anton Malandii, and Stan Uryasev, *"Exponential Adaptive Smoothing and Importance Sampling for
Optimization of the Conditional Value-at-Risk"* (`arXiv:2606.11515`), using canonical carriers from
`Mathlib`, `TauCeti`, and `PaperLib`:

- Legendre functions and Bregman divergences (`IsPaperLegendre`, `bregmanDivEReal`,
  `bregmanDivSep`), reusing `Optimization.erealBregmanDiv`;
- Linear convergence rates (`ConvergesWithOrderRate`, `ConvergesQLinearly`, `ConvergesRLinearly`);
- Discrete probability distributions, CVaR risk envelopes (`cvarBox`, `cvarEnvelope`,
  `cvarEnvelopeInt`, `cvarBlockSlice`), coherent regret (`cvarRegret`), and primal CVaR
  (`cvarPrimalObj`, `cvarPrimal`);
- Generalized Fermi–Dirac entropy (`fermiDiracEntropy`, `fermiDiracEReal`), its gradient and
  inverse gradient / sigmoid (`fermiDiracGrad`, `fermiDiracSigmoid`), its Bregman divergence
  (`fermiDiracDiv`), finite KL divergence (`klDivFinite`), and $\ell_1$ norm (`l1Norm`);
- Epi-smoothed regret and CVaR (`expSmoothedRegret`, `bregmanRegretExplicit`, `bregmanCVaRObj`,
  `bregmanCVaR`), the dual objective $\varphi$ (`dualObjective`), full and block Bregman update
  maps (`qUpdateMap`, `qBlockUpdateMap`, `blockSubproblemObj`, `blockBregmanCVaR`), and the
  projected-gradient and proximal stationarity mappings (`projectedGradientMap`,
  `proxStationarityMap`) via `Optimization.metricProj`.
-/

public section

namespace Papers.arxiv_2606_11515

open Filter Metric PaperLib Set Topology
open scoped InnerProductSpace

/-! ### Legendre Functions, Bregman Divergences, and Convergence Rates -/

/-- A function $\psi : \mathbb{R}^n \to (-\infty, \infty]$ with domain $\mathcal{P}$ is Legendre
in the sense of Section 2.1 of `arXiv:2606.11515`: $\mathcal{P}$ is closed convex with nonempty
interior, $\psi$ is convex and takes $+\infty$ outside $\mathcal{P}$ (finite on $\mathcal{P}$),
continuous on $\mathcal{P}$, $C^1$ on $\mathrm{int} \mathcal{P}$ with boundary directional
derivatives tending to $-\infty$, and strictly convex on $\mathrm{int} \mathcal{P}$. -/
def IsPaperLegendre {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  IsClosed P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
  Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | ψ z.1 ≤ (z.2 : EReal)} ∧
  (∀ q, q ∉ P → ψ q = ⊤) ∧
  (∀ q ∈ P, ψ q ≠ ⊥ ∧ ψ q ≠ ⊤) ∧
  ContinuousOn (fun q ↦ (ψ q).toReal) P ∧
  ContDiffOn ℝ 1 (fun q ↦ (ψ q).toReal) (interior P) ∧
  (∀ p ∈ frontier P, ∀ q ∈ interior P,
    Tendsto (fun t : ℝ ↦
      ⟪gradient (fun z ↦ (ψ z).toReal) (p + t • (q - p)), q - p⟫_ℝ)
      (𝓝[>] 0) atBot) ∧
  StrictConvexOn ℝ (interior P) (fun q ↦ (ψ q).toReal)

/-- Definitional unfolding of `IsPaperLegendre`. -/
theorem isPaperLegendre_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → EReal) :
    IsPaperLegendre P ψ =
      (IsClosed P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
      Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | ψ z.1 ≤ (z.2 : EReal)} ∧
      (∀ q, q ∉ P → ψ q = ⊤) ∧
      (∀ q ∈ P, ψ q ≠ ⊥ ∧ ψ q ≠ ⊤) ∧
      ContinuousOn (fun q ↦ (ψ q).toReal) P ∧
      ContDiffOn ℝ 1 (fun q ↦ (ψ q).toReal) (interior P) ∧
      (∀ p ∈ frontier P, ∀ q ∈ interior P,
        Tendsto (fun t : ℝ ↦
          ⟪gradient (fun z ↦ (ψ z).toReal) (p + t • (q - p)), q - p⟫_ℝ)
          (𝓝[>] 0) atBot) ∧
      StrictConvexOn ℝ (interior P) (fun q ↦ (ψ q).toReal)) := by rfl

/-- Extended-real Bregman divergence $D_\psi(p, q)$ (`eq:bregmandivgen`), defined via
`Optimization.erealBregmanDiv` on $\mathcal{P} \times \mathrm{int} \mathcal{P}$ and $+\infty$
otherwise. -/
noncomputable def bregmanDivEReal {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → EReal)
    (p q : EuclideanSpace ℝ (Fin n)) : EReal :=
  @ite EReal (p ∈ P ∧ q ∈ interior P) (Classical.propDecidable _)
    (Optimization.erealBregmanDiv ψ p q : EReal) ⊤

/-- Definitional unfolding of `bregmanDivEReal`. -/
theorem bregmanDivEReal_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → EReal) (p q : EuclideanSpace ℝ (Fin n)) :
    bregmanDivEReal P ψ p q =
      @ite EReal (p ∈ P ∧ q ∈ interior P) (Classical.propDecidable _)
        (Optimization.erealBregmanDiv ψ p q : EReal) ⊤ := by rfl

/-- Evaluation of `bregmanDivEReal` on $\mathcal{P} \times \mathrm{int} \mathcal{P}$. -/
@[simp] theorem bregmanDivEReal_of_mem {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {p q : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ P) (hq : q ∈ interior P) :
    bregmanDivEReal P ψ p q = (Optimization.erealBregmanDiv ψ p q : EReal) := by
  rw [bregmanDivEReal_def]
  split_ifs with h'
  · rfl
  · exact absurd ⟨hp, hq⟩ h'

/-- Evaluation of `bregmanDivEReal` outside $\mathcal{P} \times \mathrm{int} \mathcal{P}$. -/
@[simp] theorem bregmanDivEReal_of_notMem {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {p q : EuclideanSpace ℝ (Fin n)}
    (h : ¬ (p ∈ P ∧ q ∈ interior P)) :
    bregmanDivEReal P ψ p q = ⊤ := by
  rw [bregmanDivEReal_def]
  split_ifs
  rfl

/-- Separable Bregman divergence (`eq:bregmandivsep`) generated by component functions
$\psi_i : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def bregmanDivSep {n : ℕ} (ψi : Fin n → ℝ → ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (ψi i (p i) - ψi i (q i) - deriv (ψi i) (q i) * (p i - q i))

/-- Definitional unfolding of `bregmanDivSep`. -/
theorem bregmanDivSep_def {n : ℕ} (ψi : Fin n → ℝ → ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) :
    bregmanDivSep ψi p q =
      ∑ i : Fin n, (ψi i (p i) - ψi i (q i) - deriv (ψi i) (q i) * (p i - q i)) := by rfl

/-- Convergence of a sequence $x^k$ to $x^\star$ with order $q \ge 1$ and rate $r \ge 0$
(Definition of linear convergence rates, Section 2.2 of `arXiv:2606.11515`). -/
def ConvergesWithOrderRate {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (xStar : E) (q r : ℝ) : Prop :=
  1 ≤ q ∧ 0 ≤ r ∧
    Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ ^ q) atTop (𝓝 r)

/-- Definitional unfolding of `ConvergesWithOrderRate`. -/
theorem convergesWithOrderRate_def {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (xStar : E) (q r : ℝ) :
    ConvergesWithOrderRate x xStar q r =
      (1 ≤ q ∧ 0 ≤ r ∧
        Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ ^ q) atTop (𝓝 r)) := by rfl

/-- Q-linear convergence of $x^k$ to $x^\star$ with rate $r \in (0, 1)$. -/
def ConvergesQLinearly {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (xStar : E) (r : ℝ) : Prop :=
  r ∈ Set.Ioo 0 1 ∧ ConvergesWithOrderRate x xStar 1 r

/-- Definitional unfolding of `ConvergesQLinearly`. -/
theorem convergesQLinearly_def {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (xStar : E) (r : ℝ) :
    ConvergesQLinearly x xStar r =
      (r ∈ Set.Ioo 0 1 ∧ ConvergesWithOrderRate x xStar 1 r) := by rfl

/-- R-linear convergence of $x^k$ to $x^\star$ with rate $r \in (0, 1)$: there exists a sequence
$\varepsilon_k$ converging Q-linearly to $0$ with rate $r$ such that
$\|x^k - x^\star\| \le \varepsilon_k$ for all $k$. -/
def ConvergesRLinearly {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (xStar : E) (r : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ k, ‖x k - xStar‖ ≤ ε k) ∧ ConvergesQLinearly ε 0 r

/-- Definitional unfolding of `ConvergesRLinearly`. -/
theorem convergesRLinearly_def {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (xStar : E) (r : ℝ) :
    ConvergesRLinearly x xStar r =
      (∃ ε : ℕ → ℝ, (∀ k, ‖x k - xStar‖ ≤ ε k) ∧ ConvergesQLinearly ε 0 r) := by rfl

/-! ### Discrete Probability Distributions, CVaR Risk Envelope, and Regret -/

/-- A strictly positive probability mass function $\bm{p} = (p_1, \dots, p_n)$ on $\mathrm{Fin}\,n$:
$p_i > 0$ for all $i$ and $\sum_{i=1}^n p_i = 1$. -/
def IsPositiveProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- Definitional unfolding of `IsPositiveProbVec`. -/
theorem isPositiveProbVec_def {n : ℕ} (p : Fin n → ℝ) :
    IsPositiveProbVec p = ((∀ i, 0 < p i) ∧ ∑ i, p i = 1) := by rfl

/-- Membership characterization of `IsPositiveProbVec`. -/
@[simp] theorem isPositiveProbVec_iff {n : ℕ} {p : Fin n → ℝ} :
    IsPositiveProbVec p ↔ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := by exact Iff.rfl

/-- The CVaR box $\mathcal{Q}_\alpha = \{q \in \mathbb{R}^n : 0 \le q_i \le p_i / (1 - \alpha)\}$
(Section 1.3 of `arXiv:2606.11515`). -/
def cvarBox {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {q | ∀ i, 0 ≤ q i ∧ q i ≤ p i / (1 - α)}

/-- Definitional unfolding of `cvarBox`. -/
theorem cvarBox_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    cvarBox p α = {q | ∀ i, 0 ≤ q i ∧ q i ≤ p i / (1 - α)} := by rfl

/-- Membership characterization of `cvarBox`. -/
@[simp] theorem mem_cvarBox_iff {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ cvarBox p α ↔ ∀ i, 0 ≤ q i ∧ q i ≤ p i / (1 - α) := by exact Iff.rfl

/-- The CVaR risk envelope $\mathcal{Q} = \{q \in \mathcal{Q}_\alpha : \mathbf{1}^\top q = 1\}$
(Section 1.3 of `arXiv:2606.11515`). -/
def cvarEnvelope {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {q | q ∈ cvarBox p α ∧ ∑ i, q i = 1}

/-- Definitional unfolding of `cvarEnvelope`. -/
theorem cvarEnvelope_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    cvarEnvelope p α = {q | q ∈ cvarBox p α ∧ ∑ i, q i = 1} := by rfl

/-- Membership characterization of `cvarEnvelope`. -/
@[simp] theorem mem_cvarEnvelope_iff {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ cvarEnvelope p α ↔ (∀ i, 0 ≤ q i ∧ q i ≤ p i / (1 - α)) ∧ ∑ i, q i = 1 := by exact Iff.rfl

/-- The relative interior $\mathrm{int} \mathcal{Q}$ of the CVaR risk envelope in the
probability simplex hyperplane, consisting of $q \in \mathcal{Q}$ with
$0 < q_i < p_i / (1 - \alpha)$ for every $i$. -/
def cvarEnvelopeInt {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {q | (∀ i, 0 < q i ∧ q i < p i / (1 - α)) ∧ ∑ i, q i = 1}

/-- Definitional unfolding of `cvarEnvelopeInt`. -/
theorem cvarEnvelopeInt_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    cvarEnvelopeInt p α = {q | (∀ i, 0 < q i ∧ q i < p i / (1 - α)) ∧ ∑ i, q i = 1} := by rfl

/-- Membership characterization of `cvarEnvelopeInt`. -/
@[simp] theorem mem_cvarEnvelopeInt_iff {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ cvarEnvelopeInt p α ↔ (∀ i, 0 < q i ∧ q i < p i / (1 - α)) ∧ ∑ i, q i = 1 := by
  exact Iff.rfl

/-- Every point of `cvarEnvelopeInt p α` lies in `cvarEnvelope p α`. -/
theorem cvarEnvelopeInt_subset_cvarEnvelope {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    cvarEnvelopeInt p α ⊆ cvarEnvelope p α :=
  fun _ hq ↦ ⟨fun i ↦ ⟨(hq.1 i).1.le, (hq.1 i).2.le⟩, hq.2⟩

/-- The block feasible slice $\mathcal{Q}_{\mathcal{B}}(r) = \{q \in \mathcal{Q} :
\forall i \notin \mathcal{B}, q_i = r_i\}$ used in the block Bregman step. -/
def cvarBlockSlice {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {q | q ∈ cvarEnvelope p α ∧ ∀ i, i ∉ B → q i = r i}

/-- Definitional unfolding of `cvarBlockSlice`. -/
theorem cvarBlockSlice_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (r : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) :
    cvarBlockSlice p α r B = {q | q ∈ cvarEnvelope p α ∧ ∀ i, i ∉ B → q i = r i} := by rfl

/-- Membership characterization of `cvarBlockSlice`. -/
@[simp] theorem mem_cvarBlockSlice_iff {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {r q : EuclideanSpace ℝ (Fin n)} {B : Finset (Fin n)} :
    q ∈ cvarBlockSlice p α r B ↔ q ∈ cvarEnvelope p α ∧ ∀ i, i ∉ B → q i = r i := by exact Iff.rfl

/-- Discrete expectation $\mathbb{E}_q[X] = \sum_{i=1}^n q_i X_i$ (Section 1.2 of
`arXiv:2606.11515`). -/
def discreteExpectation {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, q i * X i

/-- Definitional unfolding of `discreteExpectation`. -/
theorem discreteExpectation_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) :
    discreteExpectation q X = ∑ i : Fin n, q i * X i := by rfl

/-- Application lemma for `discreteExpectation`. -/
@[simp] theorem discreteExpectation_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) :
    discreteExpectation q X = ∑ i : Fin n, q i * X i := by rfl

/-- Coherent regret $\mathcal{V}_\alpha(X) = \frac{1}{1-\alpha} \mathbb{E}_p[X_+]$ associated
with CVaR (`ex:ExpSmoothCVaR`). -/
noncomputable def cvarRegret {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (X : Fin n → ℝ) : ℝ :=
  (1 - α)⁻¹ * ∑ i : Fin n, p i * max (X i) 0

/-- Definitional unfolding of `cvarRegret`. -/
theorem cvarRegret_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (X : Fin n → ℝ) :
    cvarRegret p α X = (1 - α)⁻¹ * ∑ i : Fin n, p i * max (X i) 0 := by rfl

/-- Application lemma for `cvarRegret`. -/
@[simp] theorem cvarRegret_apply {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (X : Fin n → ℝ) :
    cvarRegret p α X = (1 - α)⁻¹ * ∑ i : Fin n, p i * max (X i) 0 := by rfl

/-- Rockafellar–Uryasev primal objective $t + \frac{1}{1-\alpha} \mathbb{E}_p[(X - t)_+]$
(Rockafellar–Uryasev representation). -/
noncomputable def cvarPrimalObj {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (X : Fin n → ℝ) (t : ℝ) : ℝ :=
  t + (1 - α)⁻¹ * ∑ i : Fin n, p i * max (X i - t) 0

/-- Definitional unfolding of `cvarPrimalObj`. -/
theorem cvarPrimalObj_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (X : Fin n → ℝ) (t : ℝ) :
    cvarPrimalObj p α X t = t + (1 - α)⁻¹ * ∑ i : Fin n, p i * max (X i - t) 0 := by rfl

/-- Application lemma for `cvarPrimalObj`. -/
@[simp] theorem cvarPrimalObj_apply {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (X : Fin n → ℝ) (t : ℝ) :
    cvarPrimalObj p α X t = t + (1 - α)⁻¹ * ∑ i : Fin n, p i * max (X i - t) 0 := by rfl

/-- Primal CVaR $\mathrm{CVaR}_\alpha(X) = \inf_{t \in \mathbb{R}} \{ t + \frac{1}{1-\alpha}
\mathbb{E}_p[(X - t)_+] \}$ (Rockafellar–Uryasev representation). -/
noncomputable def cvarPrimal {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (X : Fin n → ℝ) : ℝ :=
  sInf (Set.range (cvarPrimalObj p α X))

/-- Definitional unfolding of `cvarPrimal`. -/
theorem cvarPrimal_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (X : Fin n → ℝ) :
    cvarPrimal p α X = sInf (Set.range (cvarPrimalObj p α X)) := by rfl

/-! ### Generalized Fermi–Dirac Entropy, Sigmoid, Divergence, KL, and $\ell_1$ Norm -/

/-- Scalar generalized Fermi–Dirac entropy component $q \ln q + (u - q) \ln(u - q)$
(with the convention $0 \ln 0 = 0$, matching Lean's `0 * Real.log 0 = 0`). -/
noncomputable def fermiDiracComp (u q : ℝ) : ℝ :=
  q * Real.log q + (u - q) * Real.log (u - q)

/-- Definitional unfolding of `fermiDiracComp`. -/
theorem fermiDiracComp_def (u q : ℝ) :
    fermiDiracComp u q = q * Real.log q + (u - q) * Real.log (u - q) := by rfl

/-- Application lemma for `fermiDiracComp`. -/
@[simp] theorem fermiDiracComp_apply (u q : ℝ) :
    fermiDiracComp u q = q * Real.log q + (u - q) * Real.log (u - q) := by rfl

/-- Generalized Fermi–Dirac binary entropy $\psi(q) = \sum_{i=1}^n [q_i \ln q_i +
(p_i/(1-\alpha) - q_i) \ln(p_i/(1-\alpha) - q_i)]$ (`eq:FermiDirac`). -/
noncomputable def fermiDiracEntropy {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fermiDiracComp (p i / (1 - α)) (q i)

/-- Definitional unfolding of `fermiDiracEntropy`. -/
theorem fermiDiracEntropy_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    fermiDiracEntropy p α q = ∑ i : Fin n, fermiDiracComp (p i / (1 - α)) (q i) := by rfl

/-- Extended-real generalized Fermi–Dirac entropy, equal to `fermiDiracEntropy p α q` on
$\mathcal{Q}_\alpha$ and $+\infty$ outside (`eq:FermiDirac`). -/
noncomputable def fermiDiracEReal {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : EReal :=
  @ite EReal (q ∈ cvarBox p α) (Classical.propDecidable _) (fermiDiracEntropy p α q : EReal) ⊤

/-- Definitional unfolding of `fermiDiracEReal`. -/
theorem fermiDiracEReal_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    fermiDiracEReal p α q =
      @ite EReal (q ∈ cvarBox p α) (Classical.propDecidable _)
        (fermiDiracEntropy p α q : EReal) ⊤ := by rfl

/-- Evaluation of `fermiDiracEReal` on `cvarBox p α`. -/
@[simp] theorem fermiDiracEReal_of_mem {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α) :
    fermiDiracEReal p α q = (fermiDiracEntropy p α q : EReal) := by
  rw [fermiDiracEReal_def]
  split_ifs
  rfl

/-- Evaluation of `fermiDiracEReal` outside `cvarBox p α`. -/
@[simp] theorem fermiDiracEReal_of_notMem {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∉ cvarBox p α) :
    fermiDiracEReal p α q = ⊤ := by
  rw [fermiDiracEReal_def]
  split_ifs
  rfl

/-- Analytic gradient $\nabla \psi(r)$ of the generalized Fermi–Dirac entropy on
$\mathrm{int} \mathcal{Q}_\alpha$, with $i$-th component
$\ln\bigl(\frac{r_i}{p_i / (1-\alpha) - r_i}\bigr)$. -/
noncomputable def fermiDiracGrad {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ Real.log (r i / (p i / (1 - α) - r i)))

/-- Definitional unfolding of `fermiDiracGrad`. -/
theorem fermiDiracGrad_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    fermiDiracGrad p α r =
      WithLp.toLp 2 (fun i : Fin n ↦ Real.log (r i / (p i / (1 - α) - r i))) := by rfl

/-- Coordinate evaluation of `fermiDiracGrad`. -/
@[simp] theorem fermiDiracGrad_apply {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fermiDiracGrad p α r i = Real.log (r i / (p i / (1 - α) - r i)) := by rfl

/-- Scaled sigmoid map $\nabla \psi^{-1}(s) = \bm{\sigma}(s)$ with $i$-th component
$\frac{p_i}{1-\alpha} \frac{e^{s_i}}{1 + e^{s_i}}$ (`ex:ExpSmoothCVaR`, `alg:block_prox_update`). -/
noncomputable def fermiDiracSigmoid {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ (p i / (1 - α)) * (Real.exp (s i) / (1 + Real.exp (s i))))

/-- Definitional unfolding of `fermiDiracSigmoid`. -/
theorem fermiDiracSigmoid_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    fermiDiracSigmoid p α s =
      WithLp.toLp 2
        (fun i : Fin n ↦ (p i / (1 - α)) * (Real.exp (s i) / (1 + Real.exp (s i)))) := by rfl

/-- Coordinate evaluation of `fermiDiracSigmoid`. -/
@[simp] theorem fermiDiracSigmoid_apply {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fermiDiracSigmoid p α s i =
      (p i / (1 - α)) * (Real.exp (s i) / (1 + Real.exp (s i))) := by rfl

/-- Scalar component of the generalized Fermi–Dirac Bregman divergence. -/
noncomputable def fermiDiracDivComp (u q r : ℝ) : ℝ :=
  q * Real.log (q / r) + (u - q) * Real.log ((u - q) / (u - r))

/-- Definitional unfolding of `fermiDiracDivComp`. -/
theorem fermiDiracDivComp_def (u q r : ℝ) :
    fermiDiracDivComp u q r =
      q * Real.log (q / r) + (u - q) * Real.log ((u - q) / (u - r)) := by rfl

/-- Application lemma for `fermiDiracDivComp`. -/
@[simp] theorem fermiDiracDivComp_apply (u q r : ℝ) :
    fermiDiracDivComp u q r =
      q * Real.log (q / r) + (u - q) * Real.log ((u - q) / (u - r)) := by rfl

/-- Explicit generalized Fermi–Dirac Bregman divergence $D_\psi(q, r)$
(`eq:Bregman_div_formula`). -/
noncomputable def fermiDiracDiv {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (q r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fermiDiracDivComp (p i / (1 - α)) (q i) (r i)

/-- Definitional unfolding of `fermiDiracDiv`. -/
theorem fermiDiracDiv_def {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (q r : EuclideanSpace ℝ (Fin n)) :
    fermiDiracDiv p α q r = ∑ i : Fin n, fermiDiracDivComp (p i / (1 - α)) (q i) (r i) := by rfl

/-- Finite discrete Kullback–Leibler divergence $D_{\mathrm{KL}}(q, r) = \sum_{i=1}^n
q_i \ln(q_i / r_i)$ (`lem:gen-pinsker`). -/
noncomputable def klDivFinite {n : ℕ} (q r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, q i * Real.log (q i / r i)

/-- Definitional unfolding of `klDivFinite`. -/
theorem klDivFinite_def {n : ℕ} (q r : EuclideanSpace ℝ (Fin n)) :
    klDivFinite q r = ∑ i : Fin n, q i * Real.log (q i / r i) := by rfl

/-- The $\ell_1$ norm $\|v\|_1 = \sum_{i=1}^n |v_i|$ on $\mathbb{R}^n$. -/
def l1Norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |v i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1Norm v = ∑ i : Fin n, |v i| := by rfl

/-- Application lemma for `l1Norm`. -/
@[simp] theorem l1Norm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1Norm v = ∑ i : Fin n, |v i| := by rfl

/-! ### Epi-Smoothed Regret, Bregman CVaR, Dual Objective, Block Update, and Stationarity -/

/-- Additive constant $C_\alpha^{\gamma, p} = -\frac{1}{\gamma(1-\alpha)} \mathbb{E}_p[\ln(p /
(1-\alpha))]$ (`ex:ExpSmoothCVaR`, `eq:expsmoothedcvar`). -/
noncomputable def expSmoothedConst {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ) : ℝ :=
  -(1 / (γ * (1 - α))) * ∑ i : Fin n, p i * Real.log (p i / (1 - α))

/-- Definitional unfolding of `expSmoothedConst`. -/
theorem expSmoothedConst_def {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ) :
    expSmoothedConst p α γ =
      -(1 / (γ * (1 - α))) * ∑ i : Fin n, p i * Real.log (p i / (1 - α)) := by rfl

/-- Explicit exponentially smoothed regret $\widetilde{\mathcal{V}}_\alpha^\gamma(X)$
(`eq:epiregret`). -/
noncomputable def expSmoothedRegret {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ) (X : Fin n → ℝ) : ℝ :=
  (1 / (γ * (1 - α))) * ∑ i : Fin n, p i * Real.log (1 + Real.exp (γ * X i)) +
    expSmoothedConst p α γ

/-- Definitional unfolding of `expSmoothedRegret`. -/
theorem expSmoothedRegret_def {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ) (X : Fin n → ℝ) :
    expSmoothedRegret p α γ X =
      (1 / (γ * (1 - α))) * ∑ i : Fin n, p i * Real.log (1 + Real.exp (γ * X i)) +
        expSmoothedConst p α γ := by rfl

/-- Additive constant $C_\alpha^{p, r, \gamma}$ (`prop:Bregman epi-regularized CVaR`). -/
noncomputable def bregmanConst {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (γ * (1 - α))) *
    ∑ i : Fin n, p i * Real.log ((p i / (1 - α) - r i) / (p i / (1 - α)))

/-- Definitional unfolding of `bregmanConst`. -/
theorem bregmanConst_def {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    bregmanConst p α γ r =
      (1 / (γ * (1 - α))) *
        ∑ i : Fin n, p i * Real.log ((p i / (1 - α) - r i) / (p i / (1 - α))) := by rfl

/-- Explicit Bregman epi-regularized regret $\widetilde{\mathcal{V}}_\alpha^{\gamma, r}(X)$
(`prop:Bregman epi-regularized CVaR`). -/
noncomputable def bregmanRegretExplicit {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) : ℝ :=
  (1 / (γ * (1 - α))) *
    ∑ i : Fin n, p i * Real.log (1 + Real.exp (fermiDiracGrad p α r i + γ * X i)) +
    bregmanConst p α γ r

/-- Definitional unfolding of `bregmanRegretExplicit`. -/
theorem bregmanRegretExplicit_def {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) :
    bregmanRegretExplicit p α γ r X =
      (1 / (γ * (1 - α))) *
        ∑ i : Fin n, p i * Real.log (1 + Real.exp (fermiDiracGrad p α r i + γ * X i)) +
        bregmanConst p α γ r := by rfl

/-- Scalar $t$-objective inside Bregman epi-smoothed CVaR (`eq:Bregman CVaR`). -/
noncomputable def bregmanCVaRObj {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) (t : ℝ) : ℝ :=
  t + bregmanRegretExplicit p α γ r (fun i ↦ X i - t)

/-- Definitional unfolding of `bregmanCVaRObj`. -/
theorem bregmanCVaRObj_def {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) (t : ℝ) :
    bregmanCVaRObj p α γ r X t = t + bregmanRegretExplicit p α γ r (fun i ↦ X i - t) := by rfl

/-- Bregman epi-smoothed CVaR $\widetilde{\mathrm{CVaR}}_\alpha^{\gamma, r}(X) =
\inf_{t \in \mathbb{R}} \{ t + \widetilde{\mathcal{V}}_\alpha^{\gamma, r}(X - t) \}$
(`prop:Bregman epi-regularized CVaR`, `eq:Bregman CVaR`). -/
noncomputable def bregmanCVaR {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) : ℝ :=
  sInf (Set.range (bregmanCVaRObj p α γ r X))

/-- Definitional unfolding of `bregmanCVaR`. -/
theorem bregmanCVaR_def {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) :
    bregmanCVaR p α γ r X = sInf (Set.range (bregmanCVaRObj p α γ r X)) := by rfl

/-- Dual objective $\varphi(q) = -\inf_{x \in \mathcal{X}} \mathbb{E}_q[F(x, \omega)]$ when
$\mathbf{1}^\top q = 1$, and $+\infty$ otherwise (`eq:phi_for_sub`). -/
noncomputable def dualObjective {n d : ℕ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (q : EuclideanSpace ℝ (Fin n)) : EReal :=
  @ite EReal (∑ i, q i = 1) (Classical.propDecidable _)
    (-(sInf ((fun x ↦ (discreteExpectation q (F x) : EReal)) '' X_set))) ⊤

/-- Definitional unfolding of `dualObjective`. -/
theorem dualObjective_def {n d : ℕ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    dualObjective X_set F q =
      @ite EReal (∑ i, q i = 1) (Classical.propDecidable _)
        (-(sInf ((fun x ↦ (discreteExpectation q (F x) : EReal)) '' X_set))) ⊤ := by rfl

/-- Full dual update map $\bm{q}_{\gamma, r}(x, t) = \nabla \psi^{-1}(\nabla \psi(r) +
\gamma(F(x, \omega) - t))$ (`eq:Prox_Formula`). -/
noncomputable def qUpdateMap {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  fermiDiracSigmoid p α
    (WithLp.toLp 2 (fun i : Fin n ↦ fermiDiracGrad p α r i + γ * (F x i - t)))

/-- Definitional unfolding of `qUpdateMap`. -/
theorem qUpdateMap_def {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qUpdateMap p α γ r F x t =
      fermiDiracSigmoid p α
        (WithLp.toLp 2 (fun i : Fin n ↦ fermiDiracGrad p α r i + γ * (F x i - t))) := by rfl

/-- Coordinate evaluation of `qUpdateMap`. -/
@[simp] theorem qUpdateMap_apply {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin n) :
    qUpdateMap p α γ r F x t i =
      (p i / (1 - α)) *
        (Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)) /
          (1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))) := by rfl

/-- Block dual update map $\bm{q}_{\gamma, r}^{\mathcal{B}}(x, t)$ (`eq:Prox_Formula_block`),
updating coordinates in $\mathcal{B}$ and keeping $r_i$ for
$i \notin \mathcal{B}$. -/
noncomputable def qBlockUpdateMap {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ B then qUpdateMap p α γ r F x t i else r i)

/-- Definitional unfolding of `qBlockUpdateMap`. -/
theorem qBlockUpdateMap_def {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qBlockUpdateMap p α γ r B F x t =
      WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ B then qUpdateMap p α γ r F x t i else r i) := by rfl

/-- Coordinate evaluation of `qBlockUpdateMap`. -/
@[simp] theorem qBlockUpdateMap_apply {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i : Fin n) :
    qBlockUpdateMap p α γ r B F x t i =
      if i ∈ B then qUpdateMap p α γ r F x t i else r i := by rfl

/-- Log-exponential component $h_i(x, t; r) = \ln(1 + \exp(\nabla_i \psi(r_i) +
\gamma(F_i(x) - t)))$ (`eq:Logexp`). -/
noncomputable def logexpComp {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin n) : ℝ :=
  Real.log (1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))

/-- Definitional unfolding of `logexpComp`. -/
theorem logexpComp_def {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin n) :
    logexpComp p α γ r F x t i =
      Real.log (1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t))) := by rfl

/-- Block logistic component $h_i^{\mathcal{B}}(x, t; r)$ (`cor:BlockBregmanStep`). -/
noncomputable def blockLogexpComp {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i : Fin n) : ℝ :=
  if i ∈ B then (1 / (γ * (1 - α))) * (p i / r i) * logexpComp p α γ r F x t i
  else F x i - t

/-- Definitional unfolding of `blockLogexpComp`. -/
theorem blockLogexpComp_def {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i : Fin n) :
    blockLogexpComp p α γ r B F x t i =
      if i ∈ B then (1 / (γ * (1 - α))) * (p i / r i) * logexpComp p α γ r F x t i
      else F x i - t := by rfl

/-- Block regularized subproblem objective $f^{\mathcal{B}}(x, t; r) = t +
\mathbb{E}_r[h^{\mathcal{B}}(x, t; r)]$ (`eq:ProxSubObj_block`). -/
noncomputable def blockSubproblemObj {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  t + ∑ i : Fin n, r i * blockLogexpComp p α γ r B F x t i

/-- Definitional unfolding of `blockSubproblemObj`. -/
theorem blockSubproblemObj_def {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    blockSubproblemObj p α γ r B F x t =
      t + ∑ i : Fin n, r i * blockLogexpComp p α γ r B F x t i := by rfl

/-- Block-Bregman epi-smoothed CVaR $\widetilde{\mathrm{CVaR}}_{\alpha, \mathcal{B}}^{\gamma, r}
(F(x, \omega)) = \inf_{t \in \mathbb{R}} f^{\mathcal{B}}(x, t; r)$ (`eq:block_epi_cvar`). -/
noncomputable def blockBregmanCVaR {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (Set.range (blockSubproblemObj p α γ r B F x))

/-- Definitional unfolding of `blockBregmanCVaR`. -/
theorem blockBregmanCVaR_def {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    blockBregmanCVaR p α γ r B F x =
      sInf (Set.range (blockSubproblemObj p α γ r B F x)) := by rfl

/-- Projected-gradient mapping $\mathcal{G}_\beta(x; q) = \frac{1}{\beta}(x -
\mathrm{proj}_{\mathcal{X}}(x - \beta \nabla f_q(x)))$ (Section 4.1 of `arXiv:2606.11515`),
defined via `Optimization.metricProj`. -/
noncomputable def projectedGradientMap {n d : ℕ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  β⁻¹ • (x - Optimization.metricProj X_set (x - β • ∑ i : Fin n, q i • gradF x i))

/-- Definitional unfolding of `projectedGradientMap`. -/
theorem projectedGradientMap_def {n d : ℕ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin n)) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projectedGradientMap X_set gradF q β x =
      β⁻¹ • (x - Optimization.metricProj X_set (x - β • ∑ i : Fin n, q i • gradF x i)) := by rfl

/-- Proximal stationarity mapping $\mathcal{P}_\beta(x; v) = \frac{1}{\beta}(x -
\mathrm{proj}_{\mathcal{X}}(x - \beta v))$ (Remark 4.2 of `arXiv:2606.11515`). -/
noncomputable def proxStationarityMap {d : ℕ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  β⁻¹ • (x - Optimization.metricProj X_set (x - β • v))

/-- Definitional unfolding of `proxStationarityMap`. -/
theorem proxStationarityMap_def {d : ℕ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    proxStationarityMap X_set v β x =
      β⁻¹ • (x - Optimization.metricProj X_set (x - β • v)) := by rfl

/-! ### Basic Structural Lemmas for `cvarBox`, `cvarEnvelope`, and Subproblems -/

/-- `cvarBox p α` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_cvarBox {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : IsClosed (cvarBox p α) := by
  have h : cvarBox p α = ⋂ i : Fin n, {q : EuclideanSpace ℝ (Fin n) |
      0 ≤ q i ∧ q i ≤ p i / (1 - α)} := by
    ext q; simp [mem_cvarBox_iff]
  rw [h]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) ↦ q i) :=
    PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- `cvarBox p α` is convex. -/
theorem convex_cvarBox {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : Convex ℝ (cvarBox p α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_cvarBox_iff] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

/-- `cvarBox p α` is compact. -/
theorem isCompact_cvarBox {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : IsCompact (cvarBox p α) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
      continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ) }
  have hpre : cvarBox p α = e ⁻¹' Set.pi Set.univ (fun i ↦ Set.Icc 0 (p i / (1 - α))) := by
    ext q
    simp [e, mem_cvarBox_iff, Pi.le_def, forall_and]
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The topological interior of `cvarBox p α` consists of vectors strictly inside every coordinate
interval `(0, p i / (1 - α))`. -/
theorem interior_cvarBox {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    interior (cvarBox p α) =
      {q : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < q i ∧ q i < p i / (1 - α)} := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
      continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ) }
  have hpre : cvarBox p α = e ⁻¹' Set.pi Set.univ (fun i ↦ Set.Icc 0 (p i / (1 - α))) := by
    ext q
    simp [e, mem_cvarBox_iff, Pi.le_def, forall_and]
  rw [hpre, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext q
  simp [e, interior_Icc]

/-- `cvarEnvelope p α` is closed. -/
theorem isClosed_cvarEnvelope {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : IsClosed (cvarEnvelope p α) := by
  have hsum : Continuous (fun q : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, q i) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, q i) =
        fun q ↦ ⟪WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), q⟫_ℝ := by
      ext q
      simp [PiLp.inner_apply]
    rw [heq]
    exact continuous_const.inner continuous_id
  have h : cvarEnvelope p α =
      cvarBox p α ∩ {q : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, q i = 1} := by
    ext q; simp [mem_cvarEnvelope_iff, mem_cvarBox_iff]
  rw [h]
  exact (isClosed_cvarBox p α).inter (isClosed_eq hsum continuous_const)

/-- `cvarEnvelope p α` is compact. -/
theorem isCompact_cvarEnvelope {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : IsCompact (cvarEnvelope p α) :=
  (isCompact_cvarBox p α).of_isClosed_subset (isClosed_cvarEnvelope p α) fun _ hq ↦
    (mem_cvarEnvelope_iff.mp hq).1

/-- `cvarEnvelope p α` is convex. -/
theorem convex_cvarEnvelope {n : ℕ} (p : Fin n → ℝ) (α : ℝ) : Convex ℝ (cvarEnvelope p α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_cvarEnvelope_iff] at hx hy ⊢
  refine ⟨convex_cvarBox p α hx.1 hy.1 ha hb hab, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- `cvarBlockSlice p α r B` is compact. -/
theorem isCompact_cvarBlockSlice {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n)) :
    IsCompact (cvarBlockSlice p α r B) := by
  have hcl : IsClosed {q : EuclideanSpace ℝ (Fin n) | ∀ i, i ∉ B → q i = r i} := by
    have h : {q : EuclideanSpace ℝ (Fin n) | ∀ i, i ∉ B → q i = r i} =
        ⋂ (i : Fin n) (_ : i ∉ B), {q : EuclideanSpace ℝ (Fin n) | q i = r i} := by
      ext q; simp
    rw [h]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i) continuous_const
  have heq : cvarBlockSlice p α r B =
      cvarEnvelope p α ∩ {q : EuclideanSpace ℝ (Fin n) | ∀ i, i ∉ B → q i = r i} := by
    ext q; simp [mem_cvarBlockSlice_iff]
  rw [heq]
  exact (isCompact_cvarEnvelope p α).of_isClosed_subset
    ((isClosed_cvarEnvelope p α).inter hcl) fun _ hq ↦ hq.1

/-- `cvarBlockSlice p α r B` is convex. -/
theorem convex_cvarBlockSlice {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n)) :
    Convex ℝ (cvarBlockSlice p α r B) := by
  intro x hx y hy a b ha hb hab
  rw [mem_cvarBlockSlice_iff] at hx hy ⊢
  refine ⟨convex_cvarEnvelope p α hx.1 hy.1 ha hb hab, fun i hi ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2 i hi, hy.2 i hi]
  rw [← add_mul, hab, one_mul]

/-- The baseline distribution `p` lies in `cvarEnvelopeInt p α` whenever `IsPositiveProbVec p` and
`α ∈ Set.Ioo 0 1`. -/
theorem probVec_mem_cvarEnvelopeInt {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) :
    WithLp.toLp 2 p ∈ cvarEnvelopeInt p α := by
  rw [isPositiveProbVec_iff] at hp
  rw [mem_cvarEnvelopeInt_iff]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine ⟨fun i ↦ ⟨hp.1 i, ?_⟩, hp.2⟩
  rw [lt_div_iff₀ h1α]
  nlinarith [hp.1 i, hα.1]

/-- `fermiDiracSigmoid p α s` always lies in `interior (cvarBox p α)` when `p > 0` and
`α ∈ Set.Ioo 0 1`. -/
theorem fermiDiracSigmoid_mem_interior_cvarBox {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (s : EuclideanSpace ℝ (Fin n)) :
    fermiDiracSigmoid p α s ∈ interior (cvarBox p α) := by
  rw [interior_cvarBox]
  intro i
  have hu : 0 < p i / (1 - α) := div_pos (hp i) (sub_pos.mpr hα.2)
  have he : 0 < Real.exp (s i) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (s i) := by linarith
  simp only [fermiDiracSigmoid_apply]
  refine ⟨mul_pos hu (div_pos he hden), ?_⟩
  have hfrac : Real.exp (s i) / (1 + Real.exp (s i)) < 1 := by
    rw [div_lt_one hden]; linarith
  nlinarith

/-- Left inverse identity: `fermiDiracGrad p α (fermiDiracSigmoid p α s) = s`. -/
theorem fermiDiracGrad_comp_sigmoid {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (s : EuclideanSpace ℝ (Fin n)) :
    fermiDiracGrad p α (fermiDiracSigmoid p α s) = s := by
  ext i
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hu : 0 < p i / (1 - α) := div_pos (hp i) h1α
  have hden : 0 < 1 + Real.exp (s i) := by positivity
  simp only [fermiDiracGrad_apply, fermiDiracSigmoid_apply]
  have hsub : p i / (1 - α) - p i / (1 - α) * (Real.exp (s i) / (1 + Real.exp (s i))) =
      p i / (1 - α) * (1 / (1 + Real.exp (s i))) := by
    field_simp [h1α.ne', hden.ne']; ring
  rw [hsub]
  have hquot :
      p i / (1 - α) * (Real.exp (s i) / (1 + Real.exp (s i))) /
        (p i / (1 - α) * (1 / (1 + Real.exp (s i)))) = Real.exp (s i) := by
    field_simp [(hp i).ne', h1α.ne', hden.ne']
  rw [hquot, Real.log_exp]

/-- Right inverse identity: `fermiDiracSigmoid p α (fermiDiracGrad p α r) = r` for
$r \in \mathrm{int} \mathcal{Q}_\alpha$. -/
theorem fermiDiracSigmoid_comp_grad {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) :
    fermiDiracSigmoid p α (fermiDiracGrad p α r) = r := by
  rw [interior_cvarBox] at hr
  ext i
  have hri := hr i
  have hdiff : 0 < p i / (1 - α) - r i := sub_pos.mpr hri.2
  have hquot : 0 < r i / (p i / (1 - α) - r i) := div_pos hri.1 hdiff
  simp only [fermiDiracSigmoid_apply, fermiDiracGrad_apply, Real.exp_log hquot]
  have hpos : 0 < p i / (1 - α) := lt_trans hri.1 hri.2
  field_simp [hdiff.ne', hpos.ne']; ring

/-- Explicit expanded form of `blockSubproblemObj` matching `eq:Prox_RegularizedSubproblem_block`
for $r \in \mathrm{int} \mathcal{Q}_\alpha$. -/
theorem blockSubproblemObj_eq_sum {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : ∀ i, r i ≠ 0) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    blockSubproblemObj p α γ r B F x t =
      t + ∑ i ∈ Bᶜ, r i * (F x i - t) +
        (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * logexpComp p α γ r F x t i := by
  rw [blockSubproblemObj_def]
  have hsplit : ∑ i : Fin n, r i * blockLogexpComp p α γ r B F x t i =
      (∑ i ∈ B, r i * blockLogexpComp p α γ r B F x t i) +
      (∑ i ∈ Bᶜ, r i * blockLogexpComp p α γ r B F x t i) :=
    (Finset.sum_add_sum_compl B _).symm
  rw [hsplit]
  have hB : ∑ i ∈ B, r i * blockLogexpComp p α γ r B F x t i =
      (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * logexpComp p α γ r F x t i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [blockLogexpComp_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hri := hr i
    field_simp [hri]
  have hBc : ∑ i ∈ Bᶜ, r i * blockLogexpComp p α γ r B F x t i =
      ∑ i ∈ Bᶜ, r i * (F x i - t) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_compl] at hi
    rw [blockLogexpComp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  rw [hB, hBc]
  ring

/-- On the full block `B = Finset.univ`, `blockSubproblemObj` equals `bregmanCVaRObj` minus the
constant `bregmanConst`. -/
theorem blockSubproblemObj_univ_eq {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : ∀ i, r i ≠ 0)
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    blockSubproblemObj p α γ r Finset.univ F x t =
      bregmanCVaRObj p α γ r (F x) t - bregmanConst p α γ r := by
  rw [blockSubproblemObj_eq_sum hr Finset.univ, Finset.compl_univ, Finset.sum_empty, add_zero,
    bregmanCVaRObj_def, bregmanRegretExplicit_def]
  simp only [logexpComp_def]
  ring

end Papers.arxiv_2606_11515

end
