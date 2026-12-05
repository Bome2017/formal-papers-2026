module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, Wei
   Chen, "Revealing dynamics of non-autonomous complex systems from data", arXiv:2605.13878
   (v1), https://arxiv.org/abs/2605.13878. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Network-Coupled Dynamics, Cusp Bifurcation, and Kuramoto Oscillators

Formalization of the dynamical systems models and analytical properties from Chengzuo Zhuge,
Zheng Jiang, Zhefan Xu, and Wei Chen, *"Revealing dynamics of non-autonomous complex systems from
data"* (`arXiv:2605.13878v1`):

* **Network-coupled non-autonomous dynamical systems** (`3paper.tex:175-185`): heterogeneous and
  homogeneous network vector fields decomposing into self-dynamics `F` and pairwise interaction
  dynamics `G` over an adjacency matrix `A`, together with total-state conservation for symmetric
  couplings and skew-symmetric interactions.
* **Cusp bifurcation normal form** (`3paper.tex:88-93`): the normal form
  `ẋ = φ₁ + φ₂ x - x³`, its equilibrium-degeneracy characterization, the exact bifurcation curve
  `4 φ₂³ - 27 φ₁² = 0`, and a counterexample demonstrating that the paper's transposed-exponent
  formula `4 φ₂² - 27 φ₁³ = 0` (`3paper.tex:92`) does not vanish at genuine cusp points.
* **Coupled Kuramoto oscillators** (`3paper.tex:94-98`): phase-shift invariance, mean-frequency
  centering in a corotating frame, and total-phase velocity conservation on symmetric networks.
-/

public section

namespace Papers.arxiv_2605_13878

/-! ### Network-coupled non-autonomous dynamical systems -/

/-- Heterogeneous network-coupled vector field
`F_i(x_i) + ∑_j A_{ij} G_{ij}(x_i, x_j)` (`3paper.tex:177`). -/
def networkVectorField {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F : ι → V → V) (G : ι → ι → V → V → V) (A : Matrix ι ι ℝ) (x : ι → V) (i : ι) : V :=
  F i (x i) + ∑ j : ι, A i j • G i j (x i) (x j)

theorem networkVectorField_def {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F : ι → V → V) (G : ι → ι → V → V → V) (A : Matrix ι ι ℝ) (x : ι → V) (i : ι) :
    networkVectorField F G A x i = F i (x i) + ∑ j : ι, A i j • G i j (x i) (x j) := by
  unfold networkVectorField
  rfl

@[simp]
theorem networkVectorField_apply {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F : ι → V → V) (G : ι → ι → V → V → V) (A : Matrix ι ι ℝ) (x : ι → V) (i : ι) :
    networkVectorField F G A x i = F i (x i) + ∑ j : ι, A i j • G i j (x i) (x j) :=
  networkVectorField_def F G A x i

/-- Homogeneous network-coupled vector field `F(x_i) + ∑_j A_{ij} G(x_i, x_j)` in which all
nodes share identical self-dynamics `F` and identical pairwise interaction `G`
(`3paper.tex:179`). -/
def homogeneousNetworkVectorField {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F : V → V) (G : V → V → V) (A : Matrix ι ι ℝ) (x : ι → V) (i : ι) : V :=
  F (x i) + ∑ j : ι, A i j • G (x i) (x j)

theorem homogeneousNetworkVectorField_def {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F : V → V) (G : V → V → V) (A : Matrix ι ι ℝ) (x : ι → V) (i : ι) :
    homogeneousNetworkVectorField F G A x i = F (x i) + ∑ j : ι, A i j • G (x i) (x j) := by
  unfold homogeneousNetworkVectorField
  rfl

@[simp]
theorem homogeneousNetworkVectorField_apply {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F : V → V) (G : V → V → V) (A : Matrix ι ι ℝ) (x : ι → V) (i : ι) :
    homogeneousNetworkVectorField F G A x i = F (x i) + ∑ j : ι, A i j • G (x i) (x j) :=
  homogeneousNetworkVectorField_def F G A x i

/-- Homogeneous network dynamics is the specialization `F_i ≡ F` and `G_{ij} ≡ G` of
heterogeneous network dynamics (`3paper.tex:179`). -/
theorem homogeneousNetworkVectorField_eq_networkVectorField {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (F : V → V) (G : V → V → V) (A : Matrix ι ι ℝ)
    (x : ι → V) (i : ι) :
    homogeneousNetworkVectorField F G A x i =
      networkVectorField (fun _ => F) (fun _ _ => G) A x i := by
  rw [homogeneousNetworkVectorField_def, networkVectorField_def]

/-- When the adjacency matrix is zero, every node evolves solely under its self-dynamics `F_i`. -/
theorem networkVectorField_zero_adj {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F : ι → V → V) (G : ι → ι → V → V → V) (x : ι → V) (i : ι) :
    networkVectorField F G 0 x i = F i (x i) := by
  simp

/-- Additivity of the network vector field in the self and interaction maps `(F, G)`. -/
theorem networkVectorField_add {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F₁ F₂ : ι → V → V) (G₁ G₂ : ι → ι → V → V → V) (A : Matrix ι ι ℝ) (x : ι → V) (i : ι) :
    networkVectorField (fun k u => F₁ k u + F₂ k u) (fun k l u v => G₁ k l u v + G₂ k l u v)
        A x i =
      networkVectorField F₁ G₁ A x i + networkVectorField F₂ G₂ A x i := by
  simp only [networkVectorField_def, smul_add, Finset.sum_add_distrib]
  abel

/-- Double sum of `W i j` vanishes in a real vector space whenever `W i j = -W j i`. -/
private theorem sum_double_skew_eq_zero {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (W : ι → ι → V) (hskew : ∀ i j : ι, W i j = -W j i) :
    ∑ i : ι, ∑ j : ι, W i j = 0 := by
  have hswap : ∑ i : ι, ∑ j : ι, W i j = ∑ j : ι, ∑ i : ι, W i j := Finset.sum_comm
  have hneg : ∑ j : ι, ∑ i : ι, W i j = -(∑ i : ι, ∑ j : ι, W i j) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact hskew j i
  have hdouble : (2 : ℝ) • (∑ i : ι, ∑ j : ι, W i j) = 0 := by
    calc
      (2 : ℝ) • (∑ i : ι, ∑ j : ι, W i j)
          = (∑ i : ι, ∑ j : ι, W i j) + (∑ i : ι, ∑ j : ι, W i j) := two_smul ℝ _
      _ = (∑ i : ι, ∑ j : ι, W i j) + (∑ j : ι, ∑ i : ι, W i j) := by
          conv_lhs => rhs; rw [hswap]
      _ = (∑ i : ι, ∑ j : ι, W i j) + -(∑ i : ι, ∑ j : ι, W i j) := by rw [hneg]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp hdouble).resolve_left two_ne_zero

/-- For a symmetric adjacency matrix `A` and skew-symmetric pairwise interaction `G u v = -G v u`,
the net interaction across all nodes cancels so the total vector field equals `∑ i, F (x i)`. -/
theorem sum_homogeneousNetworkVectorField_eq_sum_self {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] {F : V → V} {G : V → V → V} {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hG : ∀ u v : V, G u v = -G v u) (x : ι → V) :
    ∑ i : ι, homogeneousNetworkVectorField F G A x i = ∑ i : ι, F (x i) := by
  simp only [homogeneousNetworkVectorField_def, Finset.sum_add_distrib]
  have hinter : ∑ i : ι, ∑ j : ι, A i j • G (x i) (x j) = 0 := by
    refine sum_double_skew_eq_zero (fun i j => A i j • G (x i) (x j)) fun i j => ?_
    have hAij : A i j = A j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA j) i
    rw [hAij, hG (x i) (x j), smul_neg]
  rw [hinter, add_zero]

/-! ### Cusp bifurcation normal form and discriminant -/

/-- Right-hand side `φ₁ + φ₂ x - x³` of the cusp bifurcation normal form (`3paper.tex:90`). -/
def cuspRhs (φ₁ φ₂ x : ℝ) : ℝ :=
  φ₁ + φ₂ * x - x ^ 3

theorem cuspRhs_def (φ₁ φ₂ x : ℝ) : cuspRhs φ₁ φ₂ x = φ₁ + φ₂ * x - x ^ 3 := by
  unfold cuspRhs
  rfl

@[simp]
theorem cuspRhs_apply (φ₁ φ₂ x : ℝ) : cuspRhs φ₁ φ₂ x = φ₁ + φ₂ * x - x ^ 3 :=
  cuspRhs_def φ₁ φ₂ x

/-- Spatial derivative `∂_x (φ₁ + φ₂ x - x³) = φ₂ - 3 x²` governing equilibrium stability. -/
def cuspDeriv (φ₂ x : ℝ) : ℝ :=
  φ₂ - 3 * x ^ 2

theorem cuspDeriv_def (φ₂ x : ℝ) : cuspDeriv φ₂ x = φ₂ - 3 * x ^ 2 := by
  unfold cuspDeriv
  rfl

@[simp]
theorem cuspDeriv_apply (φ₂ x : ℝ) : cuspDeriv φ₂ x = φ₂ - 3 * x ^ 2 :=
  cuspDeriv_def φ₂ x

/-- Exact cusp bifurcation discriminant `4 φ₂³ - 27 φ₁²` of the depressed cubic
`x³ - φ₂ x - φ₁ = 0`. -/
def cuspDiscriminant (φ₁ φ₂ : ℝ) : ℝ :=
  4 * φ₂ ^ 3 - 27 * φ₁ ^ 2

theorem cuspDiscriminant_def (φ₁ φ₂ : ℝ) : cuspDiscriminant φ₁ φ₂ = 4 * φ₂ ^ 3 - 27 * φ₁ ^ 2 := by
  unfold cuspDiscriminant
  rfl

@[simp]
theorem cuspDiscriminant_apply (φ₁ φ₂ : ℝ) : cuspDiscriminant φ₁ φ₂ = 4 * φ₂ ^ 3 - 27 * φ₁ ^ 2 :=
  cuspDiscriminant_def φ₁ φ₂

/-- The paper's printed bifurcation-curve expression `4 φ₂² - 27 φ₁³` (`3paper.tex:92`), in which
the exponents of `φ₁` and `φ₂` are swapped relative to `cuspDiscriminant`. -/
def paperCuspCurveVariant (φ₁ φ₂ : ℝ) : ℝ :=
  4 * φ₂ ^ 2 - 27 * φ₁ ^ 3

theorem paperCuspCurveVariant_def (φ₁ φ₂ : ℝ) :
    paperCuspCurveVariant φ₁ φ₂ = 4 * φ₂ ^ 2 - 27 * φ₁ ^ 3 := by
  unfold paperCuspCurveVariant
  rfl

@[simp]
theorem paperCuspCurveVariant_apply (φ₁ φ₂ : ℝ) :
    paperCuspCurveVariant φ₁ φ₂ = 4 * φ₂ ^ 2 - 27 * φ₁ ^ 3 :=
  paperCuspCurveVariant_def φ₁ φ₂

/-- Odd-reflection symmetry `cuspRhs (-φ₁) φ₂ (-x) = -cuspRhs φ₁ φ₂ x`. -/
theorem cuspRhs_neg (φ₁ φ₂ x : ℝ) : cuspRhs (-φ₁) φ₂ (-x) = -cuspRhs φ₁ φ₂ x := by
  simp only [cuspRhs_def]
  ring

/-- Evenness of `cuspDeriv φ₂` in `x`. -/
theorem cuspDeriv_neg (φ₂ x : ℝ) : cuspDeriv φ₂ (-x) = cuspDeriv φ₂ x := by
  simp only [cuspDeriv_def]
  ring

/-- Reflection invariance of `cuspDiscriminant` under `φ₁ ↦ -φ₁`. -/
theorem cuspDiscriminant_neg_fst (φ₁ φ₂ : ℝ) :
    cuspDiscriminant (-φ₁) φ₂ = cuspDiscriminant φ₁ φ₂ := by
  simp only [cuspDiscriminant_def]
  ring

/-- A state `x` is a degenerate equilibrium of the cusp normal form (`cuspRhs φ₁ φ₂ x = 0` and
`cuspDeriv φ₂ x = 0`) if and only if `(φ₁, φ₂)` lies on the standard semicubical cusp curve
`φ₂ = 3 x²`, `φ₁ = -2 x³`. -/
theorem cusp_degenerate_equilibrium_iff (φ₁ φ₂ x : ℝ) :
    cuspRhs φ₁ φ₂ x = 0 ∧ cuspDeriv φ₂ x = 0 ↔ φ₂ = 3 * x ^ 2 ∧ φ₁ = -2 * x ^ 3 := by
  simp only [cuspRhs_def, cuspDeriv_def]
  constructor
  · rintro ⟨hrhs, hderiv⟩
    have hφ₂ : φ₂ = 3 * x ^ 2 := by linarith
    have hφ₁ : φ₁ = -2 * x ^ 3 := by
      rw [hφ₂] at hrhs
      linarith [show 3 * x ^ 2 * x - x ^ 3 = 2 * x ^ 3 by ring]
    exact ⟨hφ₂, hφ₁⟩
  · rintro ⟨hφ₂, hφ₁⟩
    subst hφ₂ hφ₁
    constructor <;> ring

/-- Every degenerate equilibrium `(φ₁, φ₂, x)` lies on the zero locus of `cuspDiscriminant`. -/
theorem cuspDiscriminant_eq_zero_of_degenerate {φ₁ φ₂ x : ℝ}
    (hrhs : cuspRhs φ₁ φ₂ x = 0) (hderiv : cuspDeriv φ₂ x = 0) :
    cuspDiscriminant φ₁ φ₂ = 0 := by
  obtain ⟨hφ₂, hφ₁⟩ := (cusp_degenerate_equilibrium_iff φ₁ φ₂ x).mp ⟨hrhs, hderiv⟩
  simp only [cuspDiscriminant_def, hφ₂, hφ₁]
  ring

/-- Conversely, every parameter pair `(φ₁, φ₂)` with `cuspDiscriminant φ₁ φ₂ = 0` admits a
degenerate equilibrium `x : ℝ` of `cuspRhs φ₁ φ₂`. -/
theorem cuspDiscriminant_eq_zero_iff_exists_degenerate (φ₁ φ₂ : ℝ) :
    cuspDiscriminant φ₁ φ₂ = 0 ↔ ∃ x : ℝ, cuspRhs φ₁ φ₂ x = 0 ∧ cuspDeriv φ₂ x = 0 := by
  constructor
  · intro hdisc
    simp only [cuspDiscriminant_def] at hdisc
    by_cases hφ₂ : φ₂ = 0
    · have hφ₁ : φ₁ = 0 := by
        rw [hφ₂] at hdisc
        nlinarith [sq_nonneg φ₁]
      refine ⟨0, ?_⟩
      rw [cusp_degenerate_equilibrium_iff]
      simp [hφ₁, hφ₂]
    · refine ⟨-(3 * φ₁) / (2 * φ₂), ?_⟩
      rw [cusp_degenerate_equilibrium_iff]
      have h2φ₂ : 2 * φ₂ ≠ 0 := mul_ne_zero two_ne_zero hφ₂
      have h8φ₂ : 8 * φ₂ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hφ₂)
      constructor
      · field_simp [h2φ₂]
        linear_combination hdisc
      · field_simp [h8φ₂]
        linear_combination φ₁ * hdisc
  · rintro ⟨x, hrhs, hderiv⟩
    exact cuspDiscriminant_eq_zero_of_degenerate hrhs hderiv

/-- For `φ₂ ≤ 0`, the cusp normal form is strictly decreasing in `x` and hence has at most one
equilibrium (no bistable regime). -/
theorem cusp_equilibrium_unique_of_nonpos {φ₁ φ₂ x y : ℝ} (hφ₂ : φ₂ ≤ 0)
    (hx : cuspRhs φ₁ φ₂ x = 0) (hy : cuspRhs φ₁ φ₂ y = 0) : x = y := by
  simp only [cuspRhs_def] at hx hy
  have hdiff : (x - y) * (x ^ 2 + x * y + y ^ 2 - φ₂) = 0 := by
    calc
      (x - y) * (x ^ 2 + x * y + y ^ 2 - φ₂)
          = (φ₁ + φ₂ * y - y ^ 3) - (φ₁ + φ₂ * x - x ^ 3) := by ring
      _ = 0 - 0 := by rw [hy, hx]
      _ = 0 := sub_self 0
  rcases mul_eq_zero.mp hdiff with hxy | hquad
  · exact sub_eq_zero.mp hxy
  · have hsum : (x + y / 2) ^ 2 + 3 / 4 * y ^ 2 + (-φ₂) = 0 := by linarith
    have hy0 : y = 0 := by
      nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    have hx0 : x = 0 := by
      nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    rw [hx0, hy0]

/-- Explicit counterexample to the printed bifurcation-curve formula `4 φ₂² - 27 φ₁³ = 0` at
`3paper.tex:92`: at `(φ₁, φ₂) = (-2, 3)`, `x = 1` is a genuine degenerate equilibrium of
`ẋ = φ₁ + φ₂ x - x³` (`cuspRhs (-2) 3 1 = 0`, `cuspDeriv 3 1 = 0`) and
`cuspDiscriminant (-2) 3 = 0`, whereas `paperCuspCurveVariant (-2) 3 = 252 ≠ 0`. -/
theorem counterexample_paperCuspCurveVariant :
    cuspRhs (-2) 3 1 = 0 ∧ cuspDeriv 3 1 = 0 ∧ cuspDiscriminant (-2) 3 = 0 ∧
      paperCuspCurveVariant (-2) 3 ≠ 0 := by
  simp only [cuspRhs_def, cuspDeriv_def, cuspDiscriminant_def, paperCuspCurveVariant_def]
  norm_num

/-! ### Coupled Kuramoto oscillators -/

/-- Right-hand side `ω_i + σ ∑_j A_{ij} sin(θ_j - θ_i)` of the coupled Kuramoto phase-oscillator
model (`3paper.tex:96`). -/
noncomputable def kuramotoRhs {ι : Type*} [Fintype ι] (ω : ι → ℝ) (σ : ℝ)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  ω i + σ * ∑ j : ι, A i j * Real.sin (θ j - θ i)

theorem kuramotoRhs_def {ι : Type*} [Fintype ι] (ω : ι → ℝ) (σ : ℝ)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (i : ι) :
    kuramotoRhs ω σ A θ i = ω i + σ * ∑ j : ι, A i j * Real.sin (θ j - θ i) := by
  unfold kuramotoRhs
  rfl

@[simp]
theorem kuramotoRhs_apply {ι : Type*} [Fintype ι] (ω : ι → ℝ) (σ : ℝ)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (i : ι) :
    kuramotoRhs ω σ A θ i = ω i + σ * ∑ j : ι, A i j * Real.sin (θ j - θ i) :=
  kuramotoRhs_def ω σ A θ i

/-- Corotating-frame natural frequency `ω_i - (1 / |ι|) ∑_k ω_k` obtained by shifting all
natural frequencies by their mean so that the shifted frequencies sum to zero (`3paper.tex:98`). -/
noncomputable def corotatingFreq {ι : Type*} [Fintype ι] (ω : ι → ℝ) (i : ι) : ℝ :=
  ω i - (∑ k : ι, ω k) / (Fintype.card ι : ℝ)

theorem corotatingFreq_def {ι : Type*} [Fintype ι] (ω : ι → ℝ) (i : ι) :
    corotatingFreq ω i = ω i - (∑ k : ι, ω k) / (Fintype.card ι : ℝ) := by
  unfold corotatingFreq
  rfl

@[simp]
theorem corotatingFreq_apply {ι : Type*} [Fintype ι] (ω : ι → ℝ) (i : ι) :
    corotatingFreq ω i = ω i - (∑ k : ι, ω k) / (Fintype.card ι : ℝ) :=
  corotatingFreq_def ω i

/-- Global phase-shift invariance of the Kuramoto dynamics: translating every oscillator phase by
a uniform angle `c` leaves the phase velocities unchanged. -/
theorem kuramotoRhs_add_const {ι : Type*} [Fintype ι] (ω : ι → ℝ) (σ : ℝ)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (c : ℝ) (i : ι) :
    kuramotoRhs ω σ A (fun j => θ j + c) i = kuramotoRhs ω σ A θ i := by
  simp only [kuramotoRhs_def, add_sub_add_right_eq_sub]

/-- At zero coupling (`σ = 0`), each Kuramoto oscillator rotates independently at its natural
frequency `ω_i` (`3paper.tex:98`). -/
theorem kuramotoRhs_zero_coupling {ι : Type*} [Fintype ι] (ω : ι → ℝ)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (i : ι) :
    kuramotoRhs ω 0 A θ i = ω i := by
  simp

/-- When all oscillators share a common phase `θ₀`, all interaction terms vanish and the phase
velocity of node `i` reduces to `ω_i`. -/
theorem kuramotoRhs_of_all_eq {ι : Type*} [Fintype ι] (ω : ι → ℝ) (σ : ℝ)
    (A : Matrix ι ι ℝ) (θ₀ : ℝ) (i : ι) :
    kuramotoRhs ω σ A (fun _ => θ₀) i = ω i := by
  simp

/-- The Kuramoto vector field is an instance of `networkVectorField` with constant node
self-dynamics `F_i(u) = ω_i` and pairwise coupling `G_{ij}(u, v) = σ sin(v - u)`
(`3paper.tex:96, 177`). -/
theorem kuramotoRhs_eq_networkVectorField {ι : Type*} [Fintype ι] (ω : ι → ℝ) (σ : ℝ)
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (i : ι) :
    kuramotoRhs ω σ A θ i =
      networkVectorField (fun k _ => ω k) (fun _ _ u v => σ * Real.sin (v - u)) A θ i := by
  simp only [kuramotoRhs_def, networkVectorField_def, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Shifting to the corotating frame centers the natural frequencies to zero sum
(`3paper.tex:98`). -/
theorem sum_corotatingFreq_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (ω : ι → ℝ) :
    ∑ i : ι, corotatingFreq ω i = 0 := by
  simp only [corotatingFreq_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_cancel₀ _ hcard, sub_self]

/-- On an undirected network (`A.IsSymm`), the sum of all Kuramoto phase velocities is conserved
and equals `∑ i, ω_i` for every coupling strength `σ` and phase configuration `θ`. -/
theorem sum_kuramotoRhs_eq_sum_omega {ι : Type*} [Fintype ι] (ω : ι → ℝ) (σ : ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (θ : ι → ℝ) :
    ∑ i : ι, kuramotoRhs ω σ A θ i = ∑ i : ι, ω i := by
  simp only [kuramotoRhs_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hinter : ∑ i : ι, ∑ j : ι, A i j * Real.sin (θ j - θ i) = 0 := by
    refine sum_double_skew_eq_zero (fun i j => A i j * Real.sin (θ j - θ i)) fun i j => ?_
    have hAij : A i j = A j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA j) i
    have hsin : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by
      rw [← Real.sin_neg, neg_sub]
    rw [hAij, hsin, mul_neg]
  rw [hinter, mul_zero, add_zero]

/-- In the corotating frame on an undirected network (`A.IsSymm`), the total phase velocity
`∑ i, θ̇_i` vanishes identically (`3paper.tex:98`). -/
theorem sum_kuramotoRhs_corotating_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (ω : ι → ℝ)
    (σ : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) (θ : ι → ℝ) :
    ∑ i : ι, kuramotoRhs (corotatingFreq ω) σ A θ i = 0 := by
  rw [sum_kuramotoRhs_eq_sum_omega _ σ hA θ, sum_corotatingFreq_eq_zero]

end Papers.arxiv_2605_13878
