module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Diffusion Preliminaries and Spectral-Gap Mixing on Weighted Graphs

Formalization of Sections 2.1–2.3 of Cadavid, Hoyos, Jorgenson, Smajlović, and Vélez
(`arXiv:2601.02518v1`): finite undirected loopless weighted graphs modeled via
`ElectricalNetwork.ResistorNetwork`, adjacency, simple-walk, half-lazy (`Matrix.lazyChain`), and
probabilistic Laplacian operators, the discrete heat equation, spectral bounds `spec(P) ⊆ [-1, 1]`
and `spec(W) ⊆ [0, 1]`, simplicity of eigenvalue `1` on connected regular networks, and the
uniform spectral-gap mixing bound `|p_n(x) - 1/|V|| ≤ λ_1^n`.

## Main declarations

- `Papers.arxiv_2601_02518.adjMatrix`,
  `Papers.arxiv_2601_02518.walkMatrix`,
  `Papers.arxiv_2601_02518.halfLazyMatrix`,
  `Papers.arxiv_2601_02518.probLaplacian`: adjacency matrix $A_X$, random-walk matrix
  $P = d^{-1} A_X$, half-lazy matrix $W = \frac{1}{2}(I + P)$, and probabilistic Laplacian
  $\Delta = W - I$.
- `Papers.arxiv_2601_02518.degree`,
  `Papers.arxiv_2601_02518.IsRegular`,
  `Papers.arxiv_2601_02518.heatKernel`,
  `Papers.arxiv_2601_02518.heatKernel_sub_eq_probLaplacian_mulVec`: vertex degree $d(x)$,
  $d$-regularity, discrete-time heat kernel $p_n = W^n p_0$, and the discrete heat equation
  $p_{n+1} - p_n = \Delta p_n$.
- `Papers.arxiv_2601_02518.mem_Icc_of_mem_spectrum_walkMatrix`,
  `Papers.arxiv_2601_02518.mem_spectrum_halfLazyMatrix_iff`,
  `Papers.arxiv_2601_02518.mem_Icc_of_mem_spectrum_halfLazyMatrix`: spectral enclosures
  $\mathrm{spec}(P) \subseteq [-1, 1]$ and $\mathrm{spec}(W) \subseteq [0, 1]$.
- `Papers.arxiv_2601_02518.eq_const_of_halfLazyMatrix_mulVec_eq`: connectedness implies that every
  $1$-eigenvector of $W$ is constant.
- `Papers.arxiv_2601_02518.secondEigenvalue`,
  `Papers.arxiv_2601_02518.secondEigenvalue_mem_Ico`,
  `Papers.arxiv_2601_02518.abs_heatKernel_sub_inv_card_le_of_le`,
  `Papers.arxiv_2601_02518.abs_heatKernel_sub_inv_card_le`: uniform spectral-gap mixing bound
  $|p_n(x) - 1/|V|| \le \lambda_1^n$ for connected $d$-regular weighted graphs.

## Source correspondence

Corresponds to Subsections 2.1–2.3 (, ,
, , , Proposition )
of `main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open scoped BigOperators Matrix RealInnerProductSpace
open ElectricalNetwork Finset Matrix ProbabilityTheory

section Basic

variable {V : Type*} (N : ResistorNetwork V)

/-- The weighted adjacency matrix $A_X$ of a resistor network `N`, with $(x, y)$-entry
`N.conductance x y`. -/
def adjMatrix : Matrix V V ℝ :=
  Matrix.of fun x y ↦ N.conductance x y

/-- Unfolding formula for `adjMatrix`. -/
lemma adjMatrix_def : adjMatrix N = Matrix.of fun x y ↦ N.conductance x y := by
  unfold adjMatrix; rfl

/-- Entrywise evaluation of `adjMatrix`. -/
@[simp, grind =]
lemma adjMatrix_apply (x y : V) : adjMatrix N x y = N.conductance x y := by
  unfold adjMatrix; rfl

/-- The adjacency matrix of a resistor network is symmetric. -/
lemma adjMatrix_isSymm : (adjMatrix N).IsSymm := by
  ext x y
  exact N.conductance_symm y x

/-- The adjacency matrix of a resistor network is Hermitian. -/
lemma adjMatrix_isHermitian : (adjMatrix N).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (adjMatrix_isSymm N)

/-- The simple random-walk matrix $P = d^{-1} A_X$ associated to a parameter $d \in \mathbb{R}$. -/
noncomputable def walkMatrix (d : ℝ) : Matrix V V ℝ :=
  d⁻¹ • adjMatrix N

/-- Unfolding formula for `walkMatrix`. -/
lemma walkMatrix_def (d : ℝ) : walkMatrix N d = d⁻¹ • adjMatrix N := by
  unfold walkMatrix; rfl

/-- Entrywise evaluation of `walkMatrix`. -/
@[simp, grind =]
lemma walkMatrix_apply (d : ℝ) (x y : V) : walkMatrix N d x y = d⁻¹ * N.conductance x y := by
  unfold walkMatrix; rfl

/-- The random-walk matrix `walkMatrix N d` is symmetric. -/
lemma walkMatrix_isSymm (d : ℝ) : (walkMatrix N d).IsSymm := by
  ext x y
  simp [N.conductance_symm y x]

/-- The random-walk matrix `walkMatrix N d` is Hermitian. -/
lemma walkMatrix_isHermitian (d : ℝ) : (walkMatrix N d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (walkMatrix_isSymm N d)

/-- The half-lazy random-walk matrix $W = \frac{1}{2}(I + P)$ defined via `Matrix.lazyChain`. -/
noncomputable def halfLazyMatrix [DecidableEq V] (d : ℝ) : Matrix V V ℝ :=
  (walkMatrix N d).lazyChain

/-- Unfolding formula for `halfLazyMatrix`. -/
lemma halfLazyMatrix_def [DecidableEq V] (d : ℝ) :
    halfLazyMatrix N d = (1 / 2 : ℝ) • (1 + walkMatrix N d) := by
  unfold halfLazyMatrix; rfl

/-- Bridge between `halfLazyMatrix` and `Matrix.lazyChain`. -/
lemma halfLazyMatrix_eq_lazyChain [DecidableEq V] (d : ℝ) :
    halfLazyMatrix N d = (walkMatrix N d).lazyChain := by
  unfold halfLazyMatrix; rfl

/-- Entrywise evaluation of `halfLazyMatrix`. -/
@[simp, grind =]
lemma halfLazyMatrix_apply [DecidableEq V] (d : ℝ) (x y : V) :
    halfLazyMatrix N d x y =
      (1 / 2 : ℝ) * ((if x = y then 1 else 0) + d⁻¹ * N.conductance x y) := by
  simp [halfLazyMatrix_eq_lazyChain]

/-- The half-lazy walk matrix `halfLazyMatrix N d` is symmetric. -/
lemma halfLazyMatrix_isSymm [DecidableEq V] (d : ℝ) : (halfLazyMatrix N d).IsSymm := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx, N.conductance_symm y x]

/-- The half-lazy walk matrix `halfLazyMatrix N d` is Hermitian. -/
lemma halfLazyMatrix_isHermitian [DecidableEq V] (d : ℝ) : (halfLazyMatrix N d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (halfLazyMatrix_isSymm N d)

/-- The discrete probabilistic Laplacian $\Delta = W - I$ of a resistor network `N`. -/
noncomputable def probLaplacian [DecidableEq V] (d : ℝ) : Matrix V V ℝ :=
  halfLazyMatrix N d - 1

/-- Unfolding formula for `probLaplacian`. -/
lemma probLaplacian_def [DecidableEq V] (d : ℝ) :
    probLaplacian N d = halfLazyMatrix N d - 1 := by
  unfold probLaplacian; rfl

/-- Entrywise evaluation of `probLaplacian`. -/
@[simp, grind =]
lemma probLaplacian_apply [DecidableEq V] (d : ℝ) (x y : V) :
    probLaplacian N d x y =
      (1 / 2 : ℝ) * ((if x = y then 1 else 0) + d⁻¹ * N.conductance x y) -
        if x = y then 1 else 0 := by
  simp [probLaplacian_def, Matrix.one_apply]

end Basic

section Finite

variable {V : Type*} [Fintype V] (N : ResistorNetwork V)

/-- The weighted degree $d(x) = \sum_{y \in V} w(x, y)$ of a vertex `x` in `N`. -/
def degree (x : V) : ℝ :=
  ∑ y : V, N.conductance x y

/-- Unfolding formula for `degree`. -/
lemma degree_def (x : V) : degree N x = ∑ y : V, N.conductance x y := by
  unfold degree; rfl

/-- Every vertex degree of a resistor network is nonnegative. -/
lemma degree_nonneg (x : V) : 0 ≤ degree N x :=
  Finset.sum_nonneg fun y _ ↦ N.conductance_nonneg x y

/-- A resistor network `N` is regular of degree `d` if every vertex has weighted degree `d`. -/
def IsRegular (d : ℝ) : Prop :=
  ∀ x : V, degree N x = d

/-- Unfolding formula for `IsRegular`. -/
lemma isRegular_def (d : ℝ) : IsRegular N d = ∀ x : V, degree N x = d := by
  unfold IsRegular; rfl

/-- Characterization of `IsRegular` by constant vertex degree. -/
@[simp, grind =]
lemma isRegular_iff (d : ℝ) : IsRegular N d ↔ ∀ x : V, degree N x = d :=
  Iff.rfl

/-- Matrix-vector action of `adjMatrix N`: $(A_X f)(x) = \sum_{y \in V} w(x, y) f(y)$. -/
@[simp]
lemma adjMatrix_mulVec_apply (f : V → ℝ) (x : V) :
    (adjMatrix N *ᵥ f) x = ∑ y : V, N.conductance x y * f y := by
  simp [mulVec, dotProduct]

/-- Matrix-vector action of `walkMatrix N d`. -/
@[simp]
lemma walkMatrix_mulVec_apply (d : ℝ) (f : V → ℝ) (x : V) :
    (walkMatrix N d *ᵥ f) x = d⁻¹ * ∑ y : V, N.conductance x y * f y := by
  simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- For a $d$-regular network with $d > 0$, the walk matrix $P = d^{-1} A_X$ is
row-stochastic. -/
lemma isStochasticMatrix_walkMatrix {d : ℝ} (hreg : IsRegular N d) (hd : 0 < d) :
    IsStochasticMatrix (walkMatrix N d) := by
  refine ⟨fun x y ↦ mul_nonneg (inv_nonneg.mpr hd.le) (N.conductance_nonneg x y), fun x ↦ ?_⟩
  simp only [walkMatrix_apply, ← Finset.mul_sum]
  rw [← degree_def, hreg x, inv_mul_cancel₀ hd.ne']

/-- For a $d$-regular network with $d > 0$, $P \mathbf{1} = \mathbf{1}$. -/
lemma walkMatrix_mulVec_one {d : ℝ} (hreg : IsRegular N d) (hd : 0 < d) :
    walkMatrix N d *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  ext x
  simp only [walkMatrix_mulVec_apply, mul_one]
  rw [← degree_def, hreg x, inv_mul_cancel₀ hd.ne']

/-- The discrete-time heat kernel $p_n = W^n p_0$ after `n` steps from initial vector `p₀`. -/
noncomputable def heatKernel [DecidableEq V] (d : ℝ) (p₀ : V → ℝ) (n : ℕ) : V → ℝ :=
  (halfLazyMatrix N d ^ n) *ᵥ p₀

/-- Unfolding formula for `heatKernel`. -/
lemma heatKernel_def [DecidableEq V] (d : ℝ) (p₀ : V → ℝ) (n : ℕ) :
    heatKernel N d p₀ n = (halfLazyMatrix N d ^ n) *ᵥ p₀ := by
  unfold heatKernel; rfl

/-- At time $n = 0$, the discrete-time heat kernel equals the initial vector $p_0$. -/
@[simp]
lemma heatKernel_zero [DecidableEq V] (d : ℝ) (p₀ : V → ℝ) :
    heatKernel N d p₀ 0 = p₀ := by
  simp [heatKernel_def]

/-- Recurrence relation $p_{n+1} = W p_n$ for the discrete-time heat kernel. -/
lemma heatKernel_succ [DecidableEq V] (d : ℝ) (p₀ : V → ℝ) (n : ℕ) :
    heatKernel N d p₀ (n + 1) = halfLazyMatrix N d *ᵥ heatKernel N d p₀ n := by
  rw [heatKernel_def, heatKernel_def, pow_succ', Matrix.mulVec_mulVec]

/-- Discrete heat equation: $p_{n+1} - p_n = \Delta p_n$, where $\Delta = W - I$. -/
theorem heatKernel_sub_eq_probLaplacian_mulVec [DecidableEq V] (d : ℝ) (p₀ : V → ℝ) (n : ℕ) :
    heatKernel N d p₀ (n + 1) - heatKernel N d p₀ n =
      probLaplacian N d *ᵥ heatKernel N d p₀ n := by
  rw [heatKernel_succ, probLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- For a $d$-regular network with $d > 0$, the half-lazy matrix $W = \frac{1}{2}(I + P)$ is
row-stochastic. -/
lemma isStochasticMatrix_halfLazyMatrix [DecidableEq V] {d : ℝ}
    (hreg : IsRegular N d) (hd : 0 < d) :
    IsStochasticMatrix (halfLazyMatrix N d) :=
  isStochasticMatrix_lazyChain (isStochasticMatrix_walkMatrix N hreg hd)

/-- For a $d$-regular network with $d > 0$, $W \mathbf{1} = \mathbf{1}$. -/
lemma halfLazyMatrix_mulVec_one [DecidableEq V] {d : ℝ} (hreg : IsRegular N d) (hd : 0 < d) :
    halfLazyMatrix N d *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  rw [halfLazyMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    walkMatrix_mulVec_one N hreg hd]
  ext x
  norm_num

/-- The heat kernel preserves probability distributions on a $d$-regular network with $d > 0$. -/
lemma isProbDist_heatKernel [DecidableEq V] {d : ℝ} (hreg : IsRegular N d) (hd : 0 < d)
    {p₀ : V → ℝ} (hp₀ : IsProbDist p₀) (n : ℕ) :
    IsProbDist (heatKernel N d p₀ n) := by
  have hW := (isStochasticMatrix_halfLazyMatrix N hreg hd).pow n
  have hsym : ((halfLazyMatrix N d ^ n)ᵀ) = halfLazyMatrix N d ^ n := by
    rw [Matrix.transpose_pow, halfLazyMatrix_isSymm N d]
  have heq : heatKernel N d p₀ n = p₀ ᵥ* (halfLazyMatrix N d ^ n) := by
    rw [heatKernel_def, ← Matrix.mulVec_transpose, hsym]
  rw [heq]
  exact hW.vecMul_isProbDist hp₀

/-! ### Spectral bounds and simplicity of the eigenvalue $1$ -/

/-- Every real eigenvalue $\theta$ of the random-walk matrix $P = d^{-1} A_X$ of a $d$-regular
network ($d > 0$) satisfies $\theta \in [-1, 1]$. -/
theorem mem_Icc_of_mem_spectrum_walkMatrix [DecidableEq V] {d : ℝ}
    (hreg : IsRegular N d) (hd : 0 < d) {θ : ℝ} (hθ : θ ∈ spectrum ℝ (walkMatrix N d)) :
    θ ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨v, hv0, hPv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hθ
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv0
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image Finset.univ (fun x ↦ |v x|) huniv
  have hvm_pos : 0 < |v m| := lt_of_lt_of_le (abs_pos.mpr hx₀) (hm_max x₀ (Finset.mem_univ x₀))
  have hrow := congr_fun hPv m
  simp only [walkMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hbound : |θ| * |v m| ≤ |v m| := by
    calc
      |θ| * |v m| = |θ * v m| := (abs_mul θ (v m)).symm
      _ = |d⁻¹ * ∑ y : V, N.conductance m y * v y| := by rw [← hrow]
      _ = d⁻¹ * |∑ y : V, N.conductance m y * v y| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hd.le)]
      _ ≤ d⁻¹ * ∑ y : V, |N.conductance m y * v y| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hd.le)
      _ ≤ d⁻¹ * ∑ y : V, N.conductance m y * |v m| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (inv_nonneg.mpr hd.le)
        rw [abs_mul, abs_of_nonneg (N.conductance_nonneg m y)]
        exact mul_le_mul_of_nonneg_left (hm_max y (Finset.mem_univ y)) (N.conductance_nonneg m y)
      _ = (d⁻¹ * degree N m) * |v m| := by
        rw [← Finset.sum_mul, ← degree_def, mul_assoc]
      _ = |v m| := by rw [hreg m, inv_mul_cancel₀ hd.ne', one_mul]
  have habs : |θ| ≤ 1 := by nlinarith
  exact abs_le.mp habs

/-- Spectral correspondence between the random-walk matrix $P$ and the half-lazy matrix
$W = \frac{1}{2}(I + P)$: $\mu \in \mathrm{spec}_{\mathbb{R}}(W)$ iff
$2\mu - 1 \in \mathrm{spec}_{\mathbb{R}}(P)$. -/
theorem mem_spectrum_halfLazyMatrix_iff [DecidableEq V] (d : ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ (halfLazyMatrix N d) ↔ 2 * μ - 1 ∈ spectrum ℝ (walkMatrix N d) := by
  simp only [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨v, hv, hWv⟩
    refine ⟨v, hv, funext fun x ↦ ?_⟩
    have hx := congr_fun hWv x
    rw [halfLazyMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at hx
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
    linarith
  · rintro ⟨v, hv, hPv⟩
    refine ⟨v, hv, funext fun x ↦ ?_⟩
    have hx := congr_fun hPv x
    rw [halfLazyMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
    linarith

/-- If $\theta \in \mathrm{spec}_{\mathbb{R}}(P)$, then
$\frac{1}{2}(1 + \theta) \in \mathrm{spec}_{\mathbb{R}}(W)$. -/
lemma half_one_add_mem_spectrum_halfLazyMatrix [DecidableEq V] (d : ℝ) {θ : ℝ}
    (hθ : θ ∈ spectrum ℝ (walkMatrix N d)) :
    (1 / 2 : ℝ) * (1 + θ) ∈ spectrum ℝ (halfLazyMatrix N d) := by
  rw [mem_spectrum_halfLazyMatrix_iff]
  convert hθ using 1
  ring

/-- Every real eigenvalue $\lambda$ of the half-lazy walk matrix $W = \frac{1}{2}(I + P)$ of a
$d$-regular network ($d > 0$) satisfies $\lambda \in [0, 1]$. -/
theorem mem_Icc_of_mem_spectrum_halfLazyMatrix [DecidableEq V] {d : ℝ}
    (hreg : IsRegular N d) (hd : 0 < d) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (halfLazyMatrix N d)) :
    μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ := mem_Icc_of_mem_spectrum_walkMatrix N hreg hd
    ((mem_spectrum_halfLazyMatrix_iff N d μ).mp hμ)
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- For a $d$-regular network with $d > 0$ on a nonempty vertex set, $1$ belongs to the real
spectrum of $W$. -/
lemma one_mem_spectrum_halfLazyMatrix [DecidableEq V] [Nonempty V] {d : ℝ}
    (hreg : IsRegular N d) (hd : 0 < d) :
    (1 : ℝ) ∈ spectrum ℝ (halfLazyMatrix N d) := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro h
    obtain ⟨x⟩ := ‹Nonempty V›
    have hx := congr_fun h x
    norm_num at hx
  · rw [halfLazyMatrix_mulVec_one N hreg hd, one_smul]

/-- For a connected $d$-regular network with $d > 0$, any eigenvector of $W$ with eigenvalue $1$
is constant. -/
theorem eq_const_of_halfLazyMatrix_mulVec_eq [DecidableEq V] {d : ℝ}
    (hconn : N.Connected) (hreg : IsRegular N d) (hd : 0 < d)
    {v : V → ℝ} (hv : halfLazyMatrix N d *ᵥ v = v) :
    ∃ c : ℝ, v = fun _ ↦ c := by
  have hPv : walkMatrix N d *ᵥ v = v := by
    ext x
    have hx := congr_fun hv x
    rw [halfLazyMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at hx
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx
    linarith
  have : Nonempty V := hconn.nonempty
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hadj_eq : ∀ {x y : V}, v x = v m → N.supportGraph.Adj x y → v y = v m := by
    intro x y hxm hxy
    have hxrow := congr_fun hPv x
    simp only [walkMatrix_mulVec_apply] at hxrow
    have hsum_zero : ∑ z : V, N.conductance x z * (v m - v z) = 0 := by
      have hmul : ∑ z : V, N.conductance x z * v z = d * v x := by
        have h' := congrArg (d * ·) hxrow
        simpa [← mul_assoc, mul_inv_cancel₀ hd.ne'] using h'
      calc
        ∑ z : V, N.conductance x z * (v m - v z)
          = (∑ z : V, N.conductance x z) * v m - ∑ z : V, N.conductance x z * v z := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = d * v m - d * v x := by rw [← degree_def, hreg x, hmul]
        _ = 0 := by rw [hxm, sub_self]
    have hterm_nonneg : ∀ z ∈ (Finset.univ : Finset V), 0 ≤ N.conductance x z * (v m - v z) :=
      fun z _ ↦
        mul_nonneg (N.conductance_nonneg x z) (sub_nonneg.mpr (hm_max z (Finset.mem_univ z)))
    have hy0 : N.conductance x y * (v m - v y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero y (Finset.mem_univ y)
    have hwy : 0 < N.conductance x y := hxy
    have hsub0 : v m - v y = 0 := (mul_eq_zero.mp hy0).resolve_left hwy.ne'
    linarith
  have hwalk_eq : ∀ {u w : V} (p : N.supportGraph.Walk u w), v u = v m → v w = v m := by
    intro u w p
    induction p with
    | nil => intro hu; exact hu
    | @cons a b c hab p ih => intro ha; exact ih (hadj_eq ha hab)
  refine ⟨v m, funext fun x ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected m x
  exact hwalk_eq p rfl

/-! ### Spectral expansion and uniform mixing bound -/

/-- The second largest eigenvalue $\lambda_1$ of the half-lazy walk matrix $W$ of `N`, defined as
the supremum of all real eigenvalues of $W$ strictly less than $1$. -/
noncomputable def secondEigenvalue [DecidableEq V] (d : ℝ) : ℝ :=
  sSup {μ : ℝ | μ ∈ spectrum ℝ (halfLazyMatrix N d) ∧ μ < 1}

/-- Unfolding formula for `secondEigenvalue`. -/
lemma secondEigenvalue_def [DecidableEq V] (d : ℝ) :
    secondEigenvalue N d = sSup {μ : ℝ | μ ∈ spectrum ℝ (halfLazyMatrix N d) ∧ μ < 1} := by
  unfold secondEigenvalue; rfl

/-- Every eigenvalue $\mu < 1$ of $W$ is bounded above by `secondEigenvalue N d`. -/
lemma le_secondEigenvalue_of_mem_spectrum [DecidableEq V] (d : ℝ) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (halfLazyMatrix N d)) (hμ_lt : μ < 1) :
    μ ≤ secondEigenvalue N d := by
  have hfin : {r : ℝ | r ∈ spectrum ℝ (halfLazyMatrix N d) ∧ r < 1}.Finite :=
    (halfLazyMatrix N d).finite_real_spectrum.subset fun _ h ↦ h.1
  exact le_csSup hfin.bddAbove ⟨hμ, hμ_lt⟩

/-- For a $d$-regular network with $d > 0$, `secondEigenvalue N d` lies in $[0, 1)$. -/
theorem secondEigenvalue_mem_Ico [DecidableEq V] {d : ℝ}
    (hreg : IsRegular N d) (hd : 0 < d) :
    secondEigenvalue N d ∈ Set.Ico (0 : ℝ) 1 := by
  set S : Set ℝ := {μ : ℝ | μ ∈ spectrum ℝ (halfLazyMatrix N d) ∧ μ < 1}
  have hnn : 0 ≤ secondEigenvalue N d :=
    Real.sSup_nonneg fun μ hμ ↦ (mem_Icc_of_mem_spectrum_halfLazyMatrix N hreg hd hμ.1).1
  refine ⟨hnn, ?_⟩
  by_cases hS : S.Nonempty
  · have hfin : S.Finite := (halfLazyMatrix N d).finite_real_spectrum.subset fun _ h ↦ h.1
    obtain ⟨μ₀, hμ₀, hmax⟩ := hfin.exists_maximal hS
    have hle : secondEigenvalue N d ≤ μ₀ :=
      Real.sSup_le (fun μ hμ ↦ by
        by_contra hgt
        exact (hmax hμ (le_of_not_ge hgt)).not_gt (lt_of_not_ge hgt))
        (mem_Icc_of_mem_spectrum_halfLazyMatrix N hreg hd hμ₀.1).1
    exact lt_of_le_of_lt hle hμ₀.2
  · rw [secondEigenvalue_def]
    change sSup S < 1
    rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact zero_lt_one

private lemma sum_sq_orthonormalBasis_apply
    (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (x : V) :
    ∑ j : V, b j x ^ 2 = 1 := by
  classical
  set δx : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single x (1 : ℝ))
  have hinner_δ : ∀ j : V, ⟪b j, δx⟫ = b j x := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, δx, Pi.single_apply]
  have hnorm_δ : ‖δx‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [δx, Pi.single_apply]
  calc
    ∑ j : V, b j x ^ 2 = ∑ j : V, ⟪b j, δx⟫ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hinner_δ j]
    _ = ‖δx‖ ^ 2 := b.sum_sq_inner_right δx
    _ = 1 := hnorm_δ

private lemma norm_sq_toLp_le_one_of_isProbDist
    {p₀ : V → ℝ} (hp₀ : IsProbDist p₀) :
    ‖(WithLp.toLp 2 p₀ : EuclideanSpace ℝ V)‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ y : V, ‖(WithLp.toLp 2 p₀ : EuclideanSpace ℝ V) y‖ ^ 2 = ∑ y : V, p₀ y ^ 2 :=
      Finset.sum_congr rfl fun y _ ↦ by simp
    _ ≤ ∑ y : V, p₀ y := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have h0 := hp₀.nonneg y
      have h1 := hp₀.le_one y
      nlinarith
    _ = 1 := hp₀.sum_eq_one

/-- Spectral-gap mixing bound for a connected $d$-regular network ($d > 0$): if `μ₁ ≥ 0`
upper-bounds every eigenvalue $\mu < 1$ of the half-lazy walk matrix $W$, then for every initial
probability distribution `p₀`, every vertex `x`, and every step count `n`,
$|p_n(x) - 1/|V|| \le \mu_1^n$. -/
theorem abs_heatKernel_sub_inv_card_le_of_le [DecidableEq V] {d μ₁ : ℝ}
    (hconn : N.Connected) (hreg : IsRegular N d) (hd : 0 < d)
    (hμ₁_nonneg : 0 ≤ μ₁)
    (hμ₁_ge : ∀ μ ∈ spectrum ℝ (halfLazyMatrix N d), μ < 1 → μ ≤ μ₁)
    {p₀ : V → ℝ} (hp₀ : IsProbDist p₀) (x : V) (n : ℕ) :
    |heatKernel N d p₀ n x - (Fintype.card V : ℝ)⁻¹| ≤ μ₁ ^ n := by
  have : Nonempty V := hconn.nonempty
  set W : Matrix V V ℝ := halfLazyMatrix N d
  have hW_herm : W.IsHermitian := halfLazyMatrix_isHermitian N d
  set b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V) := hW_herm.eigenvectorBasis
  set lam : V → ℝ := hW_herm.eigenvalues
  have hlam_mem : ∀ j : V, lam j ∈ spectrum ℝ W := hW_herm.eigenvalues_mem_spectrum_real
  have hlam_Icc : ∀ j : V, lam j ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ mem_Icc_of_mem_spectrum_halfLazyMatrix N hreg hd (hlam_mem j)
  have hW_eig : ∀ j : V, W *ᵥ (⇑(b j)) = lam j • ⇑(b j) := hW_herm.mulVec_eigenvectorBasis
  have hW_pow_eig : ∀ (m : ℕ) (j : V), (W ^ m) *ᵥ (⇑(b j)) = (lam j ^ m) • ⇑(b j) := by
    intro m j
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hW_eig j, smul_smul,
        pow_succ]
  set p₀E : EuclideanSpace ℝ V := WithLp.toLp 2 p₀
  have hp₀_repr : p₀ = ∑ j : V, ⟪b j, p₀E⟫ • (⇑(b j) : V → ℝ) := by
    have h := b.sum_repr' p₀E
    ext y
    have hy := congrArg (fun u : EuclideanSpace ℝ V ↦ u y) h
    simpa [p₀E, Finset.sum_apply, Pi.smul_apply] using hy.symm
  have hpn_repr : heatKernel N d p₀ n x = ∑ j : V, ⟪b j, p₀E⟫ * lam j ^ n * b j x := by
    rw [heatKernel_def]
    change ((W ^ n) *ᵥ p₀) x = _
    rw [hp₀_repr, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hW_pow_eig n, smul_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  set k : ℝ := (Fintype.card V : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  set oneE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  set e₀ : EuclideanSpace ℝ V := (Real.sqrt k)⁻¹ • oneE
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖oneE‖ ^ 2 = k := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [oneE, k]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg k)),
      show ‖oneE‖ = Real.sqrt k by rw [← Real.sqrt_sq (norm_nonneg oneE), hsq],
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hk_pos).ne']
  set S₁ : Finset V := Finset.univ.filter (fun j ↦ lam j = 1)
  set Slt : Finset V := Finset.univ.filter (fun j ↦ lam j ≠ 1)
  have horth_lt : ∀ j ∈ Slt, ⟪b j, oneE⟫ = 0 := by
    intro j hj
    have hne : lam j ≠ 1 := (Finset.mem_filter.mp hj).2
    have h1 : ⟪b j, oneE⟫ = ∑ y : V, b j y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, oneE]
    have h2 : lam j * ⟪b j, oneE⟫ = ⟪b j, oneE⟫ := by
      have hW1 : W *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ 1 := halfLazyMatrix_mulVec_one N hreg hd
      have hsym : Wᵀ = W := halfLazyMatrix_isSymm N d
      calc
        lam j * ⟪b j, oneE⟫ = dotProduct (lam j • ⇑(b j)) (fun _ ↦ 1) := by
          rw [smul_dotProduct, h1, dotProduct]; simp
        _ = dotProduct (W *ᵥ ⇑(b j)) (fun _ ↦ 1) := by rw [hW_eig j]
        _ = dotProduct (fun _ ↦ 1) (W *ᵥ ⇑(b j)) := dotProduct_comm _ _
        _ = dotProduct ((fun _ ↦ 1) ᵥ* W) (⇑(b j)) := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (Wᵀ *ᵥ (fun _ ↦ 1)) (⇑(b j)) := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct (fun _ ↦ 1) (⇑(b j)) := by rw [hsym, hW1]
        _ = ⟪b j, oneE⟫ := by rw [h1, dotProduct]; simp
    exact (mul_eq_zero.mp (by linarith : (lam j - 1) * ⟪b j, oneE⟫ = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  have hsum_S₁ : ∑ j ∈ S₁, ⟪b j, p₀E⟫ * lam j ^ n * b j x = k⁻¹ := by
    have hterm : ∀ j ∈ S₁, ⟪b j, p₀E⟫ * lam j ^ n * b j x = ⟪b j, e₀⟫ ^ 2 * k⁻¹ := by
      intro j hj
      have hlam1 : lam j = 1 := (Finset.mem_filter.mp hj).2
      obtain ⟨c, hc⟩ := eq_const_of_halfLazyMatrix_mulVec_eq N hconn hreg hd
        (by rw [hW_eig j, hlam1, one_smul] : W *ᵥ ⇑(b j) = ⇑(b j))
      have hinner_p₀ : ⟪b j, p₀E⟫ = c := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, p₀E, hc, ← Finset.sum_mul, hp₀.sum_eq_one]
      have hinner_e₀ : ⟪b j, e₀⟫ = (Real.sqrt k)⁻¹ * (k * c) := by
        rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, oneE, hc, k, mul_comm]
      have hcalc : ((Real.sqrt k)⁻¹ * (k * c)) ^ 2 * k⁻¹ = c ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne']
      rw [hlam1, one_pow, mul_one, hinner_p₀, congr_fun hc x, hinner_e₀]
      linarith
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hparseval_e₀ : ∑ j : V, ⟪b j, e₀⟫ ^ 2 = 1 := by
      have h := b.sum_sq_inner_right e₀
      rw [he₀_norm, one_pow] at h
      simpa [real_inner_comm] using h
    have hsum_split : ∑ j ∈ S₁, ⟪b j, e₀⟫ ^ 2 + ∑ j ∈ Slt, ⟪b j, e₀⟫ ^ 2 = 1 := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : V ↦ lam j = 1) (fun j ↦ ⟪b j, e₀⟫ ^ 2)
      rw [hparseval_e₀] at hpart
      exact hpart
    have hsum_Slt_zero : ∑ j ∈ Slt, ⟪b j, e₀⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [inner_smul_right, horth_lt j hj, mul_zero, zero_pow two_ne_zero]
    rw [hsum_Slt_zero, add_zero] at hsum_split
    rw [hsum_split, one_mul]
  have hpn_split : heatKernel N d p₀ n x - k⁻¹ = ∑ j ∈ Slt, ⟪b j, p₀E⟫ * lam j ^ n * b j x := by
    have htot : ∑ j ∈ S₁, ⟪b j, p₀E⟫ * lam j ^ n * b j x +
        ∑ j ∈ Slt, ⟪b j, p₀E⟫ * lam j ^ n * b j x = heatKernel N d p₀ n x := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : V ↦ lam j = 1) (fun j ↦ ⟪b j, p₀E⟫ * lam j ^ n * b j x)
      rw [← hpn_repr] at hpart
      exact hpart
    linarith [hsum_S₁, htot]
  rw [hpn_split]
  set a : V → ℝ := fun j ↦ ⟪b j, p₀E⟫
  set c_vec : V → ℝ := fun j ↦ lam j ^ n * b j x
  rw [show ∑ j ∈ Slt, ⟪b j, p₀E⟫ * lam j ^ n * b j x = ∑ j ∈ Slt, a j * c_vec j from
    Finset.sum_congr rfl fun j _ ↦ by simp only [a, c_vec, mul_assoc]]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Slt a c_vec
  have ha_le : ∑ j ∈ Slt, a j ^ 2 ≤ 1 := by
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := Slt) fun j ↦ sq_nonneg (a j)
    have hparseval_p₀ : ∑ j : V, a j ^ 2 = ‖p₀E‖ ^ 2 := by
      simpa [a, real_inner_comm] using b.sum_sq_inner_right p₀E
    linarith [norm_sq_toLp_le_one_of_isProbDist hp₀]
  have hc_le : ∑ j ∈ Slt, c_vec j ^ 2 ≤ (μ₁ ^ n) ^ 2 := by
    have hlam_bound : ∀ j ∈ Slt, (lam j ^ n) ^ 2 ≤ (μ₁ ^ n) ^ 2 := fun j hj ↦ by
      have hIcc := hlam_Icc j
      have hle := hμ₁_ge (lam j) (hlam_mem j) (lt_of_le_of_ne hIcc.2 (Finset.mem_filter.mp hj).2)
      exact pow_le_pow_left₀ (pow_nonneg hIcc.1 n) (pow_le_pow_left₀ hIcc.1 hle n) 2
    calc
      ∑ j ∈ Slt, c_vec j ^ 2 = ∑ j ∈ Slt, (lam j ^ n) ^ 2 * b j x ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [c_vec, mul_pow]
      _ ≤ ∑ j ∈ Slt, (μ₁ ^ n) ^ 2 * b j x ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hlam_bound j hj) (sq_nonneg _)
      _ = (μ₁ ^ n) ^ 2 * ∑ j ∈ Slt, b j x ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (μ₁ ^ n) ^ 2 * ∑ j : V, b j x ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (b j x)) (sq_nonneg _)
      _ = (μ₁ ^ n) ^ 2 := by rw [sum_sq_orthonormalBasis_apply b x, mul_one]
  have hsq_le : |∑ j ∈ Slt, a j * c_vec j| ^ 2 ≤ (μ₁ ^ n) ^ 2 := by
    rw [sq_abs]
    have hprod := mul_le_mul ha_le hc_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
    linarith
  nlinarith [abs_nonneg (∑ j ∈ Slt, a j * c_vec j), pow_nonneg hμ₁_nonneg n]

/-- Uniform mixing bound for a connected $d$-regular network ($d > 0$): for every initial
probability distribution `p₀`, every vertex `x`, and every step count `n`,
$|p_n(x) - 1/|V|| \le \lambda_1^n$, where $\lambda_1$ is `secondEigenvalue N d`. -/
theorem abs_heatKernel_sub_inv_card_le [DecidableEq V] {d : ℝ}
    (hconn : N.Connected) (hreg : IsRegular N d) (hd : 0 < d)
    {p₀ : V → ℝ} (hp₀ : IsProbDist p₀) (x : V) (n : ℕ) :
    |heatKernel N d p₀ n x - (Fintype.card V : ℝ)⁻¹| ≤ (secondEigenvalue N d) ^ n :=
  abs_heatKernel_sub_inv_card_le_of_le N hconn hreg hd
    (secondEigenvalue_mem_Ico N hreg hd).1
    (fun _ hμ hlt ↦ le_secondEigenvalue_of_mem_spectrum N d hμ hlt)
    hp₀ x n

end Finite

end Papers.arxiv_2601_02518
