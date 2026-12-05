module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Interaction Potentials, Correlations, Dobrushin-Sokal Products, and Polymer Gas

This module defines multi-body interaction potentials, conditional and unconditional Mayer
functions, Boltzmann factors, Ursell functions, convolutional Boltzmann factors, Kirkwood-Salsburg
kernels, partition functions, Mayer series, correlations, effective activities, Dobrushin-Sokal
parameter pairs and weight products, and the subset polymer gas from `arXiv:2606.29404v1`.

## Main declarations

* `Papers.«arxiv-2606.29404».Potential`, `expNeg`, `mayerFun`, `condPotential`, `condMayerFun`,
  `condBoltzmann`, `boltzmannFactor`, `IsSimplePotential`, `condUrsell`, `ursellFun`:
  potentials, Mayer functions, Boltzmann factors, simplicity, and Ursell functions.
* `Papers.«arxiv-2606.29404».convBoltzmann`, `ksKernel`, `condPartitionFun`, `condMayerSeries`,
  `condCorrelation`, `partitionFun`, `mayerSeries`, `correlation`, `volPartitionFun`,
  `volMayerSeries`, `volCorrelation`, `effectiveActivity`, `absCorrSeries`:
  convolutional Boltzmann factors, Kirkwood-Salsburg kernels, correlations, and effective
  activities.
* `Papers.«arxiv-2606.29404».IsDobrushinPair`, `IsWeightFinite`, `condMaxFactor`,
  `dobrushinFactor`, `dobrushinProd`, `gammaProd`, `stabilityBound`, `potentialNormSite`,
  `expENNReal`, `expNegENNReal`: Dobrushin-Sokal parameters and infinite products.
* `Papers.«arxiv-2606.29404».Polymer`, `polymersIn`, `polymerPotential`, `polymerBoltzmann`,
  `polymerUrsell`, `polymerPartitionFun`, `polymerMayerSeries`, `polymerPartitionFunReal`,
  `polymerMayerSeriesReal`, `inducedPolymerWeight`: subset polymer gas and induced activities.

## Source correspondence

* `arXiv:2606.29404v1`, Subsections 2.2--2.8, Subsections 4.1--4.3, and Section 5.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

/-! ### 1. Interaction Potentials, Boltzmann Factors, Ursell Functions, and Correlations -/

/-- Extended complex interaction potential $V : \mathbf N(\mathbb X) \to \mathbb C \cup
\{+\infty\}$. -/
abbrev Potential (X : Type*) : Type _ :=
  (X →₀ ℕ) → WithTop ℂ

/-- Exponential $e^{-w}$ of a negated extended complex number, with $e^{-\infty} = 0$. -/
noncomputable def expNeg : WithTop ℂ → ℂ
  | ⊤ => 0
  | (c : ℂ) => Complex.exp (-c)

@[simp]
lemma expNeg_top : expNeg ⊤ = 0 := by
  unfold expNeg; rfl

@[simp]
lemma expNeg_coe (c : ℂ) : expNeg (c : WithTop ℂ) = Complex.exp (-c) := by
  unfold expNeg; rfl

@[simp]
lemma expNeg_zero : expNeg (0 : WithTop ℂ) = 1 := by
  rw [← WithTop.coe_zero, expNeg_coe, neg_zero, Complex.exp_zero]

lemma expNeg_add (a b : WithTop ℂ) : expNeg (a + b) = expNeg a * expNeg b := by
  cases a with
  | top => simp
  | coe ca =>
    cases b with
    | top => simp
    | coe cb =>
      rw [← WithTop.coe_add, expNeg_coe, expNeg_coe, expNeg_coe, neg_add, Complex.exp_add]

lemma expNeg_nsmul (k : ℕ) (a : WithTop ℂ) : expNeg (k • a) = expNeg a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, expNeg_add, ih, pow_succ]

lemma expNeg_sum {ι : Type*} (s : Finset ι) (f : ι → WithTop ℂ) :
    expNeg (∑ i ∈ s, f i) = ∏ i ∈ s, expNeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, expNeg_add, ih, Finset.prod_insert hi]

/-- Mayer function $f(\mathbf n) = e^{-V(\mathbf n)} - 1$. -/
noncomputable def mayerFun {X : Type*} (V : Potential X) (n : X →₀ ℕ) : ℂ :=
  expNeg (V n) - 1

lemma mayerFun_apply {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    mayerFun V n = expNeg (V n) - 1 := by
  unfold mayerFun; rfl

@[simp]
lemma one_add_mayerFun {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    1 + mayerFun V n = expNeg (V n) := by
  rw [mayerFun_apply, add_sub_cancel]

/-- Conditional interaction potential $V(\mathbf n \mid \mathbf b) =
\sum_{\mathbf c \in \mathbf N} \binom{\mathbf b}{\mathbf c} V(\mathbf n + \mathbf c)$. -/
noncomputable def condPotential {X : Type*} (V : Potential X) (n b : X →₀ ℕ) : WithTop ℂ :=
  ∑ cd ∈ poissonAntidiag b, multiChoose b cd.1 • V (n + cd.1)

lemma condPotential_apply {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    condPotential V n b = ∑ cd ∈ poissonAntidiag b, multiChoose b cd.1 • V (n + cd.1) := by
  unfold condPotential; rfl

@[simp]
lemma condPotential_zero_right {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    condPotential V n 0 = V n := by
  simp [condPotential]

/-- Conditional Mayer function $f(\mathbf n \mid \mathbf b) = e^{-V(\mathbf n \mid \mathbf b)}
- 1$. -/
noncomputable def condMayerFun {X : Type*} (V : Potential X) (n b : X →₀ ℕ) : ℂ :=
  expNeg (condPotential V n b) - 1

lemma condMayerFun_apply {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    condMayerFun V n b = expNeg (condPotential V n b) - 1 := by
  unfold condMayerFun; rfl

@[simp]
lemma condMayerFun_zero_right {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    condMayerFun V n 0 = mayerFun V n := by
  simp [condMayerFun_apply, mayerFun_apply]

@[simp]
lemma one_add_condMayerFun {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    1 + condMayerFun V n b = expNeg (condPotential V n b) := by
  rw [condMayerFun_apply, add_sub_cancel]

/-- Conditional Boltzmann factor $\kappa(\mathbf n \mid \mathbf b) =
\exp\big(-\sum_{\mathbf k \ne 0} \binom{\mathbf n}{\mathbf k} V(\mathbf k \mid \mathbf b)\big)$. -/
noncomputable def condBoltzmann {X : Type*} (V : Potential X) (n b : X →₀ ℕ) : ℂ :=
  expNeg (∑ kl ∈ @Finset.filter _ (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.1 ≠ 0)
    (Classical.decPred _) (poissonAntidiag n), multiChoose n kl.1 • condPotential V kl.1 b)

lemma condBoltzmann_apply {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    condBoltzmann V n b =
      expNeg (∑ kl ∈ @Finset.filter _ (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.1 ≠ 0)
        (Classical.decPred _) (poissonAntidiag n),
        multiChoose n kl.1 • condPotential V kl.1 b) := by
  unfold condBoltzmann; rfl

@[simp]
lemma condBoltzmann_zero_left {X : Type*} (V : Potential X) (b : X →₀ ℕ) :
    condBoltzmann V 0 b = 1 := by
  classical
  rw [condBoltzmann_apply, poissonAntidiag_zero]
  have hemp :
      @Finset.filter _ (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.1 ≠ 0)
        (Classical.decPred _) {(0, 0)} = ∅ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, ne_eq,
      Finset.notMem_empty, iff_false, not_and, not_not]
    exact And.left
  rw [hemp, Finset.sum_empty, expNeg_zero]

/-- Unconditional Boltzmann factor $\kappa(\mathbf n) = \kappa(\mathbf n \mid 0)$. -/
noncomputable def boltzmannFactor {X : Type*} (V : Potential X) (n : X →₀ ℕ) : ℂ :=
  condBoltzmann V n 0

lemma boltzmannFactor_def {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    boltzmannFactor V n = condBoltzmann V n 0 := by
  unfold boltzmannFactor; rfl

@[simp]
lemma boltzmannFactor_zero {X : Type*} (V : Potential X) : boltzmannFactor V 0 = 1 := by
  rw [boltzmannFactor_def, condBoltzmann_zero_left]

/-- Simplicity of an interaction potential: site-wise hard-core self-repulsion
$\kappa(2 \delta_x) = 0$ for every site $x \in \mathbb X$. -/
def IsSimplePotential {X : Type*} (V : Potential X) : Prop :=
  ∀ x : X, boltzmannFactor V (2 • diracConfig x) = 0

lemma isSimplePotential_def {X : Type*} (V : Potential X) :
    IsSimplePotential V = ∀ x : X, boltzmannFactor V (2 • diracConfig x) = 0 := by
  unfold IsSimplePotential; rfl

@[simp]
lemma isSimplePotential_iff {X : Type*} {V : Potential X} :
    IsSimplePotential V ↔ ∀ x : X, boltzmannFactor V (2 • diracConfig x) = 0 := by
  unfold IsSimplePotential; exact Iff.rfl

/-- Conditional Ursell function $\varphi(\mathbf n \mid \mathbf b) =
(\log_\ast \kappa(\bullet \mid \mathbf b))(\mathbf n)$. -/
noncomputable def condUrsell {X : Type*} (V : Potential X) (n b : X →₀ ℕ) : ℂ :=
  convLog (fun k ↦ condBoltzmann V k b) n

lemma condUrsell_apply {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    condUrsell V n b = convLog (fun k ↦ condBoltzmann V k b) n := by
  unfold condUrsell; rfl

/-- Unconditional Ursell function $\varphi(\mathbf n) = \varphi(\mathbf n \mid 0)$. -/
noncomputable def ursellFun {X : Type*} (V : Potential X) (n : X →₀ ℕ) : ℂ :=
  condUrsell V n 0

lemma ursellFun_def {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    ursellFun V n = condUrsell V n 0 := by
  unfold ursellFun; rfl

/-- Convolutional Boltzmann factor $\psi(\mathbf m, \mathbf n \mid \mathbf b) =
\big(\kappa(\bullet \mid \mathbf b)^{\ast -1} \ast D^{\mathbf m} \kappa(\bullet \mid
\mathbf b)\big)(\mathbf n)$. -/
noncomputable def convBoltzmann {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) : ℂ :=
  poissonConv (convInv (fun k ↦ condBoltzmann V k b)) (shiftDeriv m (fun k ↦ condBoltzmann V k b)) n

lemma convBoltzmann_apply {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) :
    convBoltzmann V m n b =
      poissonConv (convInv (fun k ↦ condBoltzmann V k b))
        (shiftDeriv m (fun k ↦ condBoltzmann V k b)) n := by
  unfold convBoltzmann; rfl

/-- Alternating sign character $(-1)^{|\mathbf n|}$, the $\ast$-reciprocal of the constant
function $1$. -/
def alternatingSign {X : Type*} (n : X →₀ ℕ) : ℂ :=
  (-1 : ℂ) ^ configCard n

@[simp]
lemma alternatingSign_apply {X : Type*} (n : X →₀ ℕ) :
    alternatingSign n = (-1 : ℂ) ^ configCard n := by
  unfold alternatingSign; rfl

/-- Kirkwood-Salsburg kernel $\gamma(\mathbf m, \mathbf n \mid \mathbf b) =
\big(\kappa(\mathbf m \mid \bullet + \mathbf b) \ast (-1)^{|\bullet|}\big)(\mathbf n)$. -/
noncomputable def ksKernel {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) : ℂ :=
  poissonConv (fun k ↦ condBoltzmann V m (k + b)) alternatingSign n

lemma ksKernel_apply {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) :
    ksKernel V m n b = poissonConv (fun k ↦ condBoltzmann V m (k + b)) alternatingSign n := by
  unfold ksKernel; rfl

/-- Rooted conditional partition function $Z(\mathbf m, z \mid \mathbf b) =
\pi^z[D^{\mathbf m} \kappa(\bullet \mid \mathbf b)]$. -/
noncomputable def condPartitionFun {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) : ℂ :=
  poissonEval z (shiftDeriv m (fun k ↦ condBoltzmann V k b))

lemma condPartitionFun_def {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) :
    condPartitionFun V m z b = poissonEval z (shiftDeriv m (fun k ↦ condBoltzmann V k b)) := by
  unfold condPartitionFun; rfl

/-- Rooted conditional Mayer series $M(\mathbf m, z \mid \mathbf b) =
\pi^z[D^{\mathbf m} \varphi(\bullet \mid \mathbf b)]$. -/
noncomputable def condMayerSeries {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) : ℂ :=
  poissonEval z (shiftDeriv m (fun k ↦ condUrsell V k b))

lemma condMayerSeries_def {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) :
    condMayerSeries V m z b = poissonEval z (shiftDeriv m (fun k ↦ condUrsell V k b)) := by
  unfold condMayerSeries; rfl

/-- Rooted conditional correlation $\rho(\mathbf m, z \mid \mathbf b) =
\pi^z[\psi(\mathbf m, \bullet \mid \mathbf b)]$. -/
noncomputable def condCorrelation {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) : ℂ :=
  poissonEval z (fun k ↦ convBoltzmann V m k b)

lemma condCorrelation_def {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) :
    condCorrelation V m z b = poissonEval z (fun k ↦ convBoltzmann V m k b) := by
  unfold condCorrelation; rfl

/-- Grand partition function $Z(z) = \sum_{\mathbf n} \frac{z^{\mathbf n}}{\mathbf n!}
\kappa(\mathbf n)$. -/
noncomputable def partitionFun {X : Type*} (V : Potential X) (z : X → ℂ) : ℂ :=
  poissonEval z (boltzmannFactor V)

lemma partitionFun_def {X : Type*} (V : Potential X) (z : X → ℂ) :
    partitionFun V z = poissonEval z (boltzmannFactor V) := by
  unfold partitionFun; rfl

/-- Mayer series $M(z) = \sum_{\mathbf n} \frac{z^{\mathbf n}}{\mathbf n!} \varphi(\mathbf n)$. -/
noncomputable def mayerSeries {X : Type*} (V : Potential X) (z : X → ℂ) : ℂ :=
  poissonEval z (ursellFun V)

lemma mayerSeries_def {X : Type*} (V : Potential X) (z : X → ℂ) :
    mayerSeries V z = poissonEval z (ursellFun V) := by
  unfold mayerSeries; rfl

/-- One-point reduced correlation $\rho(x, z) = \sum_{\mathbf n} \frac{z^{\mathbf n}}{\mathbf n!}
\varphi(\delta_x + \mathbf n)$. -/
noncomputable def correlation {X : Type*} (V : Potential X) (x : X) (z : X → ℂ) : ℂ :=
  poissonEval z (shiftDeriv (diracConfig x) (ursellFun V))

lemma correlation_def {X : Type*} (V : Potential X) (x : X) (z : X → ℂ) :
    correlation V x z = poissonEval z (shiftDeriv (diracConfig x) (ursellFun V)) := by
  unfold correlation; rfl

/-- Volume-restricted partition function $Z_\Lambda(z) = Z(z \mathbf 1_\Lambda)$. -/
noncomputable def volPartitionFun {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) : ℂ :=
  partitionFun V (restrictActivity Λ z)

lemma volPartitionFun_def {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) :
    volPartitionFun V z Λ = partitionFun V (restrictActivity Λ z) := by
  unfold volPartitionFun; rfl

/-- Volume-restricted Mayer series $M_\Lambda(z) = M(z \mathbf 1_\Lambda)$. -/
noncomputable def volMayerSeries {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) : ℂ :=
  mayerSeries V (restrictActivity Λ z)

lemma volMayerSeries_def {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) :
    volMayerSeries V z Λ = mayerSeries V (restrictActivity Λ z) := by
  unfold volMayerSeries; rfl

/-- Volume-restricted one-point correlation $\rho_\Lambda(x, z) = \rho(x, z \mathbf 1_\Lambda)$. -/
noncomputable def volCorrelation {X : Type*} (V : Potential X) (x : X) (z : X → ℂ)
    (Λ : Set X) : ℂ :=
  correlation V x (restrictActivity Λ z)

lemma volCorrelation_def {X : Type*} (V : Potential X) (x : X) (z : X → ℂ) (Λ : Set X) :
    volCorrelation V x z Λ = correlation V x (restrictActivity Λ z) := by
  unfold volCorrelation; rfl

/-- Effective activity $\widehat z_\Lambda(x, z) = z(x) \rho_\Lambda(x, z)$. -/
noncomputable def effectiveActivity {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X)
    (x : X) : ℂ :=
  z x * volCorrelation V x z Λ

lemma effectiveActivity_def {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) (x : X) :
    effectiveActivity V z Λ x = z x * volCorrelation V x z Λ := by
  unfold effectiveActivity; rfl

/-- Dominating absolute correlation series $\xi_\Lambda(\mathbf m \mid \mathbf b) =
|z|^{\mathbf m} \pi^{|z| \mathbf 1_\Lambda}[|\psi(\mathbf m, \bullet \mid \mathbf b)|]$ in
$\overline{\mathbb R}_+$. -/
noncomputable def absCorrSeries {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X)
    (m b : X →₀ ℕ) : ℝ≥0∞ :=
  configPow (fun x ↦ ‖z x‖ₑ) m *
    poissonEvalENNReal (restrictActivity Λ fun x ↦ ‖z x‖ₑ) (fun k ↦ ‖convBoltzmann V m k b‖ₑ)

lemma absCorrSeries_def {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) (m b : X →₀ ℕ) :
    absCorrSeries V z Λ m b =
      configPow (fun x ↦ ‖z x‖ₑ) m *
        poissonEvalENNReal (restrictActivity Λ fun x ↦ ‖z x‖ₑ)
          (fun k ↦ ‖convBoltzmann V m k b‖ₑ) := by
  unfold absCorrSeries; rfl

/-! ### 2. Dobrushin-Sokal Parameters, Weight Finiteness, and Infinite Products -/

/-- Function $r(x) = \frac{\alpha(x)}{1 + \alpha(x)}$ associated to $\alpha : \mathbb X \to
\mathbb R_+$. -/
noncomputable def dobrushinR {X : Type*} (α : X → ℝ) (x : X) : ℝ :=
  α x / (1 + α x)

lemma dobrushinR_apply {X : Type*} (α : X → ℝ) (x : X) :
    dobrushinR α x = α x / (1 + α x) := by
  unfold dobrushinR; rfl

/-- Function $\alpha(x) = \frac{r(x)}{1 - r(x)}$ associated to $r : \mathbb X \to [0, 1)$. -/
noncomputable def dobrushinAlpha {X : Type*} (r : X → ℝ) (x : X) : ℝ :=
  r x / (1 - r x)

lemma dobrushinAlpha_apply {X : Type*} (r : X → ℝ) (x : X) :
    dobrushinAlpha r x = r x / (1 - r x) := by
  unfold dobrushinAlpha; rfl

/-- Standing Dobrushin-Sokal parameter relation between $r : \mathbb X \to [0, 1)$ and
$\alpha : \mathbb X \to [0, \infty)$: $0 \le \alpha$ and $r = \frac{\alpha}{1 + \alpha}$. -/
def IsDobrushinPair {X : Type*} (r α : X → ℝ) : Prop :=
  ∀ x : X, 0 ≤ α x ∧ r x = α x / (1 + α x)

lemma isDobrushinPair_def {X : Type*} (r α : X → ℝ) :
    IsDobrushinPair r α = ∀ x : X, 0 ≤ α x ∧ r x = α x / (1 + α x) := by
  unfold IsDobrushinPair; rfl

@[simp]
lemma isDobrushinPair_iff {X : Type*} {r α : X → ℝ} :
    IsDobrushinPair r α ↔ ∀ x : X, 0 ≤ α x ∧ r x = α x / (1 + α x) := by
  unfold IsDobrushinPair; exact Iff.rfl

lemma isDobrushinPair_dobrushinR {X : Type*} {α : X → ℝ} (hα : ∀ x, 0 ≤ α x) :
    IsDobrushinPair (dobrushinR α) α :=
  fun x ↦ ⟨hα x, dobrushinR_apply α x⟩

lemma IsDobrushinPair.alpha_nonneg {X : Type*} {r α : X → ℝ} (h : IsDobrushinPair r α) (x : X) :
    0 ≤ α x :=
  (isDobrushinPair_iff.mp h x).1

lemma IsDobrushinPair.r_nonneg {X : Type*} {r α : X → ℝ} (h : IsDobrushinPair r α) (x : X) :
    0 ≤ r x := by
  rcases isDobrushinPair_iff.mp h x with ⟨hα, hr⟩
  rw [hr]
  positivity

lemma IsDobrushinPair.r_lt_one {X : Type*} {r α : X → ℝ} (h : IsDobrushinPair r α) (x : X) :
    r x < 1 := by
  rcases isDobrushinPair_iff.mp h x with ⟨hα, hr⟩
  rw [hr, div_lt_one (by linarith)]
  linarith

lemma IsDobrushinPair.alpha_eq {X : Type*} {r α : X → ℝ} (h : IsDobrushinPair r α) (x : X) :
    α x = r x / (1 - r x) := by
  rcases isDobrushinPair_iff.mp h x with ⟨hα, hr⟩
  have hpos : (1 : ℝ) + α x ≠ 0 := by linarith
  rw [hr]
  field_simp
  ring

/-- Weight-finiteness ($w$-finiteness) of a reference volume $\Lambda \subseteq \mathbb X$:
$0 \le w(x)$ on $\Lambda$ and $\sum_{x \in \Lambda} w(x) < \infty$. -/
def IsWeightFinite {X : Type*} (w : X → ℝ) (Λ : Set X) : Prop :=
  (∀ x ∈ Λ, 0 ≤ w x) ∧ ∑' x : Λ, ENNReal.ofReal (w x.1) < ⊤

lemma isWeightFinite_def {X : Type*} (w : X → ℝ) (Λ : Set X) :
    IsWeightFinite w Λ = ((∀ x ∈ Λ, 0 ≤ w x) ∧ ∑' x : Λ, ENNReal.ofReal (w x.1) < ⊤) := by
  unfold IsWeightFinite; rfl

@[simp]
lemma isWeightFinite_iff {X : Type*} {w : X → ℝ} {Λ : Set X} :
    IsWeightFinite w Λ ↔ (∀ x ∈ Λ, 0 ≤ w x) ∧ ∑' x : Λ, ENNReal.ofReal (w x.1) < ⊤ := by
  unfold IsWeightFinite; exact Iff.rfl

/-- Conditional maximum factor
$\mathrm{m}(x, e \mid B) = \max\{|e^{-V(x + e)}|, 1 + |f(x + e)| \alpha^S \mid
\varnothing \ne S \subseteq e \setminus B\}$. -/
noncomputable def condMaxFactor {X : Type*} (V : Potential X) (α : X → ℝ≥0∞) (x : X)
    (e B : Finset X) : ℝ≥0∞ :=
  let c := diracConfig x + finsetConfig e
  let subs := (@Finset.filter X (· ∉ B) (Classical.decPred _) e).powerset.filter Finset.Nonempty
  max ‖expNeg (V c)‖ₑ (subs.sup fun S ↦ 1 + ‖mayerFun V c‖ₑ * finsetPow α S)

lemma condMaxFactor_def {X : Type*} (V : Potential X) (α : X → ℝ≥0∞) (x : X) (e B : Finset X) :
    condMaxFactor V α x e B =
      max ‖expNeg (V (diracConfig x + finsetConfig e))‖ₑ
        (((@Finset.filter X (· ∉ B) (Classical.decPred _) e).powerset.filter Finset.Nonempty).sup
          fun S ↦ 1 + ‖mayerFun V (diracConfig x + finsetConfig e)‖ₑ * finsetPow α S) := by
  unfold condMaxFactor; rfl

/-- Dobrushin-Sokal factor $\max\{|e^{-V(S)}|, 1 + |f(S)| \alpha^T \mid \varnothing \ne T
\subseteq S \setminus \{x\}\}$ for a finite subset $S \Subset \mathbb X$ containing $x$. -/
noncomputable def dobrushinFactor {X : Type*} (V : Potential X) (α : X → ℝ) (S : Finset X)
    (x : X) : ℝ≥0∞ :=
  let subs := (@Finset.erase X (Classical.decEq X) S x).powerset.filter Finset.Nonempty
  max ‖expNeg (V (finsetConfig S))‖ₑ
    (subs.sup fun T ↦
      1 + ‖mayerFun V (finsetConfig S)‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (α y)) T)

lemma dobrushinFactor_def {X : Type*} (V : Potential X) (α : X → ℝ) (S : Finset X) (x : X) :
    dobrushinFactor V α S x =
      max ‖expNeg (V (finsetConfig S))‖ₑ
        (((@Finset.erase X (Classical.decEq X) S x).powerset.filter Finset.Nonempty).sup fun T ↦
          1 + ‖mayerFun V (finsetConfig S)‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (α y)) T) := by
  unfold dobrushinFactor; rfl

/-- Full Dobrushin-Sokal product over all finite subsets $S \Subset \mathbb X$ with $x \in S$. -/
noncomputable def dobrushinProd {X : Type*} (V : Potential X) (α : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∏' S : {S : Finset X // x ∈ S}, dobrushinFactor V α S.1 x

lemma dobrushinProd_def {X : Type*} (V : Potential X) (α : X → ℝ) (x : X) :
    dobrushinProd V α x = ∏' S : {S : Finset X // x ∈ S}, dobrushinFactor V α S.1 x := by
  unfold dobrushinProd; rfl

/-- Multi-body Dobrushin-Sokal product $\Gamma_A(x)$ over all finite subsets $S \Subset \mathbb X$
strictly containing $\{x\}$. -/
noncomputable def gammaProd {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∏' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, dobrushinFactor V A S.1 x

lemma gammaProd_def {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    gammaProd V A x = ∏' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, dobrushinFactor V A S.1 x := by
  unfold gammaProd; rfl

/-- Non-repulsive negative real part $\max\{-\mathrm{Re}\,V(\mathbf n), 0\}$ of an extended
complex potential value, vanishing at $+\infty$. -/
noncomputable def negRePart : WithTop ℂ → ℝ≥0∞
  | ⊤ => 0
  | (c : ℂ) => ENNReal.ofReal (max (-c.re) 0)

@[simp]
lemma negRePart_top : negRePart ⊤ = 0 := by
  unfold negRePart; rfl

@[simp]
lemma negRePart_coe (c : ℂ) : negRePart (c : WithTop ℂ) = ENNReal.ofReal (max (-c.re) 0) := by
  unfold negRePart; rfl

/-- Local stability sum $c(x) = \sum_{S \Subset \mathbb X : \{x\} \subsetneq S}
\max\{-\mathrm{Re}\,V(S), 0\}$. -/
noncomputable def stabilityBound {X : Type*} (V : Potential X) (x : X) : ℝ≥0∞ :=
  ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, negRePart (V (finsetConfig S.1))

lemma stabilityBound_def {X : Type*} (V : Potential X) (x : X) :
    stabilityBound V x =
      ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, negRePart (V (finsetConfig S.1)) := by
  unfold stabilityBound; rfl

/-- Extended modulus $|w| \in \overline{\mathbb R}_+$ of $w \in \mathbb C \cup \{+\infty\}$. -/
noncomputable def potentialAbs : WithTop ℂ → ℝ≥0∞
  | ⊤ => ⊤
  | (c : ℂ) => ‖c‖ₑ

@[simp]
lemma potentialAbs_top : potentialAbs ⊤ = ⊤ := by
  unfold potentialAbs; rfl

@[simp]
lemma potentialAbs_coe (c : ℂ) : potentialAbs (c : WithTop ℂ) = ‖c‖ₑ := by
  unfold potentialAbs; rfl

/-- Weighted potential sum $D_A(x) = \sum_{S \Subset \mathbb X : \{x\} \subsetneq S}
|V(S)| A^S$. -/
noncomputable def potentialNormSite {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
    potentialAbs (V (finsetConfig S.1)) * finsetPow (fun y ↦ ENNReal.ofReal (A y)) S.1

lemma potentialNormSite_def {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    potentialNormSite V A x =
      ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
        potentialAbs (V (finsetConfig S.1)) * finsetPow (fun y ↦ ENNReal.ofReal (A y)) S.1 := by
  unfold potentialNormSite; rfl

/-- Extended-real exponential $e^u \in \overline{\mathbb R}_+$ with $e^{+\infty} = +\infty$. -/
noncomputable def expENNReal : ℝ≥0∞ → ℝ≥0∞
  | ⊤ => ⊤
  | (c : ℝ≥0) => ENNReal.ofReal (Real.exp c)

@[simp]
lemma expENNReal_top : expENNReal ⊤ = ⊤ := by
  unfold expENNReal; rfl

@[simp]
lemma expENNReal_coe (c : ℝ≥0) : expENNReal (c : ℝ≥0∞) = ENNReal.ofReal (Real.exp c) := by
  unfold expENNReal; rfl

/-- Extended-real decaying exponential $e^{-u} \in \overline{\mathbb R}_+$ with
$e^{-\infty} = 0$. -/
noncomputable def expNegENNReal : ℝ≥0∞ → ℝ≥0∞
  | ⊤ => 0
  | (c : ℝ≥0) => ENNReal.ofReal (Real.exp (-(c : ℝ)))

@[simp]
lemma expNegENNReal_top : expNegENNReal ⊤ = 0 := by
  unfold expNegENNReal; rfl

@[simp]
lemma expNegENNReal_coe (c : ℝ≥0) :
    expNegENNReal (c : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
  unfold expNegENNReal; rfl

/-! ### 3. Subset Polymer Gas -/

/-- Polymer over $\mathbb X$: a non-empty finite subset $P \in \mathbf F(\mathbb X) \setminus
\{\varnothing\}$. -/
abbrev Polymer (X : Type*) : Type _ :=
  {P : Finset X // P.Nonempty}

/-- Reference-volume subset of polymers $\mathbb P(\Lambda) = \{P \in \mathbb P(\mathbb X) \mid
P \subseteq \Lambda\}$. -/
def polymersIn {X : Type*} (Λ : Set X) : Set (Polymer X) :=
  {P : Polymer X | (P.1 : Set X) ⊆ Λ}

@[simp]
lemma mem_polymersIn {X : Type*} {Λ : Set X} {P : Polymer X} :
    P ∈ polymersIn Λ ↔ (P.1 : Set X) ⊆ Λ := by
  unfold polymersIn; exact Iff.rfl

/-- Pairwise hard-core overlap potential $V_{\mathbb P} : \mathbf N(\mathbb P) \to
\{0, +\infty\}$ on polymers. -/
noncomputable def polymerPotential {X : Type*} (n : Polymer X →₀ ℕ) : WithTop ℂ :=
  @ite _ (configCard n = 2 ∧
      (¬ IsSimpleConfig n ∨ ¬ (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val))
    (Classical.propDecidable _) ⊤ 0

lemma polymerPotential_apply {X : Type*} (n : Polymer X →₀ ℕ) :
    polymerPotential n =
      @ite _ (configCard n = 2 ∧
          (¬ IsSimpleConfig n ∨ ¬ (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val))
        (Classical.propDecidable _) ⊤ 0 := by
  unfold polymerPotential; rfl

/-- Polymer Boltzmann factor $\kappa_{\mathbb P} : \mathbf N(\mathbb P) \to \mathbb C$. -/
noncomputable def polymerBoltzmann {X : Type*} (n : Polymer X →₀ ℕ) : ℂ :=
  boltzmannFactor polymerPotential n

lemma polymerBoltzmann_def {X : Type*} (n : Polymer X →₀ ℕ) :
    polymerBoltzmann n = boltzmannFactor polymerPotential n := by
  unfold polymerBoltzmann; rfl

/-- Polymer Ursell function $\varphi_{\mathbb P} : \mathbf N(\mathbb P) \to \mathbb C$. -/
noncomputable def polymerUrsell {X : Type*} (n : Polymer X →₀ ℕ) : ℂ :=
  ursellFun polymerPotential n

lemma polymerUrsell_def {X : Type*} (n : Polymer X →₀ ℕ) :
    polymerUrsell n = ursellFun polymerPotential n := by
  unfold polymerUrsell; rfl

/-- Volume-restricted polymer partition function $\Xi_\Lambda(w) = Z_{\mathbb P}(w
\mathbf 1_{\mathbb P(\Lambda)})$. -/
noncomputable def polymerPartitionFun {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) : ℂ :=
  volPartitionFun polymerPotential w (polymersIn Λ)

lemma polymerPartitionFun_def {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) :
    polymerPartitionFun w Λ = volPartitionFun polymerPotential w (polymersIn Λ) := by
  unfold polymerPartitionFun; rfl

/-- Volume-restricted polymer Mayer series $\Omega_\Lambda(w) = M_{\mathbb P}(w
\mathbf 1_{\mathbb P(\Lambda)})$. -/
noncomputable def polymerMayerSeries {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) : ℂ :=
  volMayerSeries polymerPotential w (polymersIn Λ)

lemma polymerMayerSeries_def {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) :
    polymerMayerSeries w Λ = volMayerSeries polymerPotential w (polymersIn Λ) := by
  unfold polymerMayerSeries; rfl

/-- Real-valued polymer partition function $\Xi_\Lambda(u)$ for real polymer activities
$u : \mathbb P \to \mathbb R$ (such as $\pm |w|$). -/
noncomputable def polymerPartitionFunReal {X : Type*} (u : Polymer X → ℝ) (Λ : Set X) : ℝ :=
  (polymerPartitionFun (fun P ↦ (u P : ℂ)) Λ).re

lemma polymerPartitionFunReal_def {X : Type*} (u : Polymer X → ℝ) (Λ : Set X) :
    polymerPartitionFunReal u Λ = (polymerPartitionFun (fun P ↦ (u P : ℂ)) Λ).re := by
  unfold polymerPartitionFunReal; rfl

/-- Real-valued polymer Mayer series $\Omega_\Lambda(u)$ for real polymer activities
$u : \mathbb P \to \mathbb R$ (such as $-|w|$). -/
noncomputable def polymerMayerSeriesReal {X : Type*} (u : Polymer X → ℝ) (Λ : Set X) : ℝ :=
  (polymerMayerSeries (fun P ↦ (u P : ℂ)) Λ).re

lemma polymerMayerSeriesReal_def {X : Type*} (u : Polymer X → ℝ) (Λ : Set X) :
    polymerMayerSeriesReal u Λ = (polymerMayerSeries (fun P ↦ (u P : ℂ)) Λ).re := by
  unfold polymerMayerSeriesReal; rfl

/-- Induced polymer activity $w(P) = \big(\frac{z}{1 + z}\big)^P \varphi(P)
\mathbf 1_{\{|P| \ge 2\}}$ of a lattice gas. -/
noncomputable def inducedPolymerWeight {X : Type*} (V : Potential X) (z : X → ℂ)
    (P : Polymer X) : ℂ :=
  if 2 ≤ P.1.card then finsetPow (fun x ↦ z x / (1 + z x)) P.1 * ursellFun V (finsetConfig P.1)
  else 0

lemma inducedPolymerWeight_apply {X : Type*} (V : Potential X) (z : X → ℂ) (P : Polymer X) :
    inducedPolymerWeight V z P =
      if 2 ≤ P.1.card then
        finsetPow (fun x ↦ z x / (1 + z x)) P.1 * ursellFun V (finsetConfig P.1)
      else 0 := by
  unfold inducedPolymerWeight; rfl

end Papers.arxiv_2606_29404
