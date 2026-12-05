module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Juan Zhang, "Data-driven
   accelerated multigrid method for Riesz space fractional diffusion equations",
   arXiv:2610.27017v1, https://arxiv.org/abs/2610.27017. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27017.FractionalDiscretization
public import Papers.arxiv_2610_27017.GaussianProcessRegression

/-!
# Benchmark Riesz Space Fractional Diffusion Problems and Exact Solutions

Formalizes, under standard Lean axioms, the benchmark two-dimensional Riesz space fractional
diffusion initial-boundary value problems, manufactured source terms, exact classical solutions,
Caputo–Riemann–Liouville fractional derivative coincidence, diffusion-coefficient bounds,
discrete symmetric positive definite system matrices, and multigrid test-grid Gaussian process
regression (GPR) relaxation-parameter admissibility from
`Fde_arxiv.tex` (`arXiv:2610.27017v1`, Sections 3 and 5).

## Main declarations

1. **Manufactured Source Terms, Spatial Frontier, Caputo $y$-Bridge, and Grid Sampling**:
   `manufacturedRieszSource`, `frontier_Ioo_prod_Ioo_eq`,
   `eq_endpoint_of_mem_frontier_Ioo_prod_Ioo`, `isClassicalRieszSolution_of_manufacturedSource`,
   `rieszDerivY_eq_caputo`, `gridPointX_succ_mem_Ioo`, `gridPointY_succ_mem_Ioo`,
   `benchmarkDiffusionVec`, `posDef_systemMatrix_of_nonneg_on_Icc`.
2. **Quartic-Exponential Benchmark Problem**:
   `example31Sol`, `example31Init`, `example31VarDiff`, `example31ZeroPDE`, `example31VarPDE`,
   `isClassicalRieszSolution_example31ZeroPDE`, `isClassicalRieszSolution_example31VarPDE`,
   `example31Sol_rieszDeriv_eq_caputo`, `example31VarDiff_bounds`,
   `systemMatrix_example31ZeroPDE_eq_zeroDiffusionMatrix`, `posDef_example31_matrices`.
3. **Polynomial-Time Logarithmic-Diffusion Benchmark Problem**:
   `example51Sol`, `example51Init`, `example51Diff`, `example51PDE`, `example51PDE_pair1`,
   `example51PDE_pair2`, `example51PDE_pair3`, `isClassicalRieszSolution_example51PDE`,
   `example51Diff_bounds`, `example51Diff_pos`, `posDef_example51_systemMatrix`.
4. **Trigonometric-Exponential Benchmark Problem and Multigrid GPR Test Grid**:
   `example52Sol`, `example52Init`, `example52Diff`, `example52PDE`, `example52PDE_pair1`,
   `example52PDE_pair2`, `example52PDE_pair3`, `isClassicalRieszSolution_example52PDE`,
   `example52Diff_bounds`, `example52Diff_pos`, `posDef_example52_systemMatrix`,
   `benchmarkTestGrid`, `benchmarkGPRRelaxation`, `benchmarkGPRRelaxation_admissible`.

## Source correspondence

- `Fde_arxiv.tex` (`arXiv:2610.27017v1`, Sections 3 and 5):
  - Manufactured exact-solution source term and rectangular lateral boundary:
    `manufacturedRieszSource`, `frontier_Ioo_prod_Ioo_eq`,
    `eq_endpoint_of_mem_frontier_Ioo_prod_Ioo`, `isClassicalRieszSolution_of_manufacturedSource`,
    `rieszDerivY_eq_caputo`.
  - Section 3, Example 3.1 (`Fde_arxiv.tex` lines 1100–1160; $u = e^{-t}(x - x^2)^2(y - y^2)^2$
    on $(0, 1)^2 \times (0, 1)$, $\gamma_1 = 1.1$, $\gamma_2 = 1.7$, $N = 64$, $M = 4$, $m = 1$,
    Case (1) $d = 0$ and Case (2) $d = (1 + x)^7(1 + y)^7$): `example31Sol`, `example31Init`,
    `example31VarDiff`, `deriv_example31Sol_time`, `example31ZeroPDE`, `example31VarPDE`,
    `isClassicalRieszSolution_example31ZeroPDE`, `isClassicalRieszSolution_example31VarPDE`,
    `example31Sol_rieszDeriv_eq_caputo`, `example31VarDiff_bounds`, `example31VarDiff_endpoints`,
    `systemMatrix_example31ZeroPDE_eq_zeroDiffusionMatrix`, `posDef_example31_matrices`.
  - Section 5, Example 5.1 (`Fde_arxiv.tex` lines 1346–1416, Table 2;
    $u = 2(t^3 + 0.01)xy(1 - x)(1 - y)$, $u_0 = 0.02 xy(1 - x)(1 - y)$,
    $d = \ln(1 + x)(y + 1)^2$ on $(0, 1)^3$, $(\gamma_1, \gamma_2) \in \{(1.4, 1.4), (1.5, 1.6),
    (1.7, 1.9)\}$): `example51Sol`, `example51Init`, `example51Diff`, `deriv_example51Sol_time`,
    `example51PDE`, `example51PDE_pair1`, `example51PDE_pair2`, `example51PDE_pair3`,
    `isClassicalRieszSolution_example51PDE`, `example51Diff_bounds`, `example51Diff_pos`,
    `posDef_example51_systemMatrix`.
  - Section 5, Example 5.2 (`Fde_arxiv.tex` lines 1421–1482, Table 3;
    $u = e^{-2t}\sin(\pi x)\sin(\pi y)$, $u_0 = \sin(\pi x)\sin(\pi y)$, $d = 10^{-6}$ on
    $(0, 1)^3$, $(\gamma_1, \gamma_2) \in \{(1.2, 1.2), (1.5, 1.5), (1.8, 1.8)\}$, test meshes
    $N \in \{64, 128, 256, 512\}$): `example52Sol`, `example52Init`, `example52Diff`,
    `deriv_example52Sol_time`, `example52PDE`, `example52PDE_pair1`, `example52PDE_pair2`,
    `example52PDE_pair3`, `isClassicalRieszSolution_example52PDE`, `example52Diff_bounds`,
    `example52Diff_pos`, `posDef_example52_systemMatrix`, `benchmarkTestGrid`,
    `benchmarkGPRRelaxation`, `benchmarkGPRRelaxation_admissible`.
  - Empirical MATLAB iteration counts and CPU runtimes in Figures 1–2 and Tables 2–3 are
    hardware-dependent benchmark measurements rather than mathematical claims.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2610_27017

/-! ### 1. Manufactured Source Terms, Spatial Frontier, and Grid Diffusion Sampling -/

section ManufacturedFoundation

/-- Manufactured source term $f(x, y, t) = d(x, y, t)\,\partial_t u(x, y, t) -
\mathrm{rieszDerivX}_{\gamma_1}(u)(x, y, t) - \mathrm{rieszDerivY}_{\gamma_2}(u)(x, y, t)$
associated with a candidate solution $u$ and diffusion coefficient $d$. -/
noncomputable def manufacturedRieszSource (γ₁ γ₂ xL xR yL yR : ℝ)
    (d u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  d x y t * deriv (fun τ ↦ u x y τ) t -
    rieszDerivX γ₁ xL xR u x y t - rieszDerivY γ₂ yL yR u x y t

theorem manufacturedRieszSource_def (γ₁ γ₂ xL xR yL yR : ℝ) (d u : ℝ → ℝ → ℝ → ℝ) :
    manufacturedRieszSource γ₁ γ₂ xL xR yL yR d u = fun x y t ↦
      d x y t * deriv (fun τ ↦ u x y τ) t -
        rieszDerivX γ₁ xL xR u x y t - rieszDerivY γ₂ yL yR u x y t := by rfl

@[simp, grind =]
theorem manufacturedRieszSource_apply (γ₁ γ₂ xL xR yL yR : ℝ)
    (d u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    manufacturedRieszSource γ₁ γ₂ xL xR yL yR d u x y t =
      d x y t * deriv (fun τ ↦ u x y τ) t -
        rieszDerivX γ₁ xL xR u x y t - rieszDerivY γ₂ yL yR u x y t := by rfl

/-- Topological boundary of a non-degenerate open rectangle $(x_L, x_R) \times (y_L, y_R)$ in
$\mathbb{R}^2$ as the union of its four closed edges. -/
theorem frontier_Ioo_prod_Ioo_eq {xL xR yL yR : ℝ} (hx : xL < xR) (hy : yL < yR) :
    frontier (Set.Ioo xL xR ×ˢ Set.Ioo yL yR) =
      Set.Icc xL xR ×ˢ ({yL, yR} : Set ℝ) ∪ ({xL, xR} : Set ℝ) ×ˢ Set.Icc yL yR := by
  rw [frontier_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne, frontier_Ioo hx, frontier_Ioo hy]

/-- Every point on the lateral boundary $\partial((x_L, x_R) \times (y_L, y_R)) \times (0, T)$
of a non-degenerate space–time cylinder lies on one of the four spatial boundary lines
$x = x_L$, $x = x_R$, $y = y_L$, or $y = y_R$. -/
theorem eq_endpoint_of_mem_frontier_Ioo_prod_Ioo {xL xR yL yR T x y t : ℝ}
    (hx : xL < xR) (hy : yL < yR)
    (hmem : ((x, y), t) ∈ frontier (Set.Ioo xL xR ×ˢ Set.Ioo yL yR) ×ˢ Set.Ioo 0 T) :
    x = xL ∨ x = xR ∨ y = yL ∨ y = yR := by
  have hfr : (x, y) ∈ frontier (Set.Ioo xL xR ×ˢ Set.Ioo yL yR) := hmem.1
  rw [frontier_Ioo_prod_Ioo_eq hx hy] at hfr
  rcases hfr with ⟨_, hy_end⟩ | ⟨hx_end, _⟩
  · rcases Set.mem_insert_iff.mp hy_end with rfl | hyR
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mp hyR)))
  · rcases Set.mem_insert_iff.mp hx_end with rfl | hxR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hxR))

/-- Classical-solution verification criterion for a `RieszDiffusionPDE` driven by
`manufacturedRieszSource` when $u$ vanishes on the four spatial boundary lines and matches $u_0$
at $t = 0$. -/
theorem isClassicalRieszSolution_of_manufacturedSource (P : RieszDiffusionPDE)
    (u : ℝ → ℝ → ℝ → ℝ)
    (hf : P.f = manufacturedRieszSource P.γ₁ P.γ₂ P.xL P.xR P.yL P.yR P.d u)
    (hbc : ∀ x y t, t ∈ Set.Ioo 0 P.T →
      (x = P.xL ∨ x = P.xR ∨ y = P.yL ∨ y = P.yR) → u x y t = 0)
    (hic : ∀ x y, (x, y) ∈ Set.Icc P.xL P.xR ×ˢ Set.Icc P.yL P.yR → u x y 0 = P.u₀ x y) :
    IsClassicalRieszSolution P u := by
  rw [isClassicalRieszSolution_iff]
  refine ⟨fun x y t _ ↦ ?_, fun x y t hmem ↦ ?_, hic⟩
  · rw [hf, manufacturedRieszSource_apply]
  · exact hbc x y t hmem.2 (eq_endpoint_of_mem_frontier_Ioo_prod_Ioo P.hx P.hy hmem)

/-- Caputo–Riemann–Liouville coincidence bridge for `rieszDerivY`: for $\gamma_2 \in (1, 2)$,
$y \in (y_L, y_R)$, and $g \in C^2(\mathbb{R})$ vanishing to order $1$ at $y_L$ and $y_R$, the
Riemann–Liouville directional Riesz derivative in $y$ coincides with the Caputo Riesz derivative. -/
theorem rieszDerivY_eq_caputo {γ₂ yL yR x y t : ℝ} {g : ℝ → ℝ}
    (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hy : y ∈ Set.Ioo yL yR) (hg : ContDiff ℝ 2 g)
    (hgL : g yL = 0) (hdgL : deriv g yL = 0) (hgR : g yR = 0) (hdgR : deriv g yR = 0) :
    rieszDerivY γ₂ yL yR (fun _ η _ ↦ g η) x y t =
      rieszDiffusionCoeff γ₂ *
        (MeasureTheory.caputoDerivOrder 2 γ₂ yL g y +
          MeasureTheory.caputoDerivRightOrder 2 γ₂ yR g y) := by
  have hL : ∀ k < 2, iteratedDeriv k g yL = 0 := by
    intro k hk; rcases k with _ | _ | k
    · simpa using hgL
    · simpa using hdgL
    · omega
  have hR : ∀ k < 2, iteratedDeriv k g yR = 0 := by
    intro k hk; rcases k with _ | _ | k
    · simpa using hgR
    · simpa using hdgR
    · omega
  rw [rieszDerivY_apply,
    MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero
      (n := 2) (by omega) (by norm_num; exact hγ₂.1) (by norm_num; exact hγ₂.2) hy.1 hg hL,
    MeasureTheory.riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_of_iteratedDeriv_eq_zero
      (n := 2) (by omega) (by norm_num; exact hγ₂.1) (by norm_num; exact hγ₂.2) hy.2 hg hR]

/-- Every interior $x$-grid node $x_{i+1} = x_L + (i + 1)\,\Delta x$ lies strictly inside
$(x_L, x_R)$ whenever $x_L < x_R$. -/
theorem gridPointX_succ_mem_Ioo {xL xR : ℝ} (hx : xL < xR) {N : ℕ} (i : Fin N) :
    gridPointX xL xR N (i.1 + 1) ∈ Set.Ioo xL xR := by
  rw [gridPointX_apply, gridStepX_apply, Set.mem_Ioo]
  have hlen : 0 < xR - xL := sub_pos.mpr hx
  have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hi_lt : ((i.1 + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right i.2 1
  refine ⟨?_, ?_⟩
  · have hmul : 0 < ((i.1 + 1 : ℕ) : ℝ) * ((xR - xL) / ((N + 1 : ℕ) : ℝ)) := by positivity
    linarith
  · have hmul := mul_lt_mul_of_pos_right hi_lt (div_pos hlen hden)
    rw [mul_div_cancel₀ _ hden.ne'] at hmul
    linarith

/-- Every interior $y$-grid node $y_{j+1} = y_L + (j + 1)\,\Delta y$ lies strictly inside
$(y_L, y_R)$ whenever $y_L < y_R$. -/
theorem gridPointY_succ_mem_Ioo {yL yR : ℝ} (hy : yL < yR) {N : ℕ} (j : Fin N) :
    gridPointY yL yR N (j.1 + 1) ∈ Set.Ioo yL yR :=
  gridPointX_succ_mem_Ioo hy j

/-- Interior spatial grid evaluation $d^{(m)}_{(j, i)} = d(x_{i+1}, y_{j+1}, t_m)$ of the
diffusion coefficient of `P` in outer-$y$, inner-$x$ order on `Fin N × Fin N`. -/
noncomputable def benchmarkDiffusionVec (P : RieszDiffusionPDE) (N M m : ℕ) :
    Fin N × Fin N → ℝ :=
  fun p ↦ P.d (gridPointX P.xL P.xR N (p.2.1 + 1))
    (gridPointY P.yL P.yR N (p.1.1 + 1)) (gridPointT P.T M m)

theorem benchmarkDiffusionVec_def (P : RieszDiffusionPDE) (N M m : ℕ) :
    benchmarkDiffusionVec P N M m = fun p ↦ P.d (gridPointX P.xL P.xR N (p.2.1 + 1))
      (gridPointY P.yL P.yR N (p.1.1 + 1)) (gridPointT P.T M m) := by rfl

@[simp, grind =]
theorem benchmarkDiffusionVec_apply (P : RieszDiffusionPDE) (N M m : ℕ) (p : Fin N × Fin N) :
    benchmarkDiffusionVec P N M m p = P.d (gridPointX P.xL P.xR N (p.2.1 + 1))
      (gridPointY P.yL P.yR N (p.1.1 + 1)) (gridPointT P.T M m) := by rfl

/-- Symmetric positive definiteness of `systemMatrix` for a `RieszDiffusionPDE` whose diffusion
coefficient is nonnegative on $[x_L, x_R] \times [y_L, y_R]$ at time level $m$. -/
theorem posDef_systemMatrix_of_nonneg_on_Icc (P : RieszDiffusionPDE) (N : ℕ) {M : ℕ}
    (hM : 0 < M) (m : ℕ)
    (hd : ∀ x ∈ Set.Icc P.xL P.xR, ∀ y ∈ Set.Icc P.yL P.yR,
      0 ≤ P.d x y (gridPointT P.T M m)) :
    (systemMatrix N P.γ₁ P.γ₂ (etaX P.xL P.xR P.T P.γ₁ N M)
      (etaY P.yL P.yR P.T P.γ₂ N M) (benchmarkDiffusionVec P N M m)).PosDef := by
  refine posDef_systemMatrix N P.hγ₁ P.hγ₂
    (etaX_pos P.hx P.hT P.hγ₁ N hM) (etaY_pos P.hy P.hT P.hγ₂ N hM) fun p ↦ ?_
  rw [benchmarkDiffusionVec_apply]
  exact hd _ (Set.Ioo_subset_Icc_self (gridPointX_succ_mem_Ioo P.hx p.2))
    _ (Set.Ioo_subset_Icc_self (gridPointY_succ_mem_Ioo P.hy p.1))

end ManufacturedFoundation

/-! ### 2. Quartic-Exponential Benchmark Problem -/

section QuarticExponentialBenchmark

/-- Exact solution $u(x, y, t) = e^{-t} (x - x^2)^2 (y - y^2)^2$ on $(0, 1)^2 \times (0, 1)$
with homogeneous first-order spatial boundary conditions. -/
noncomputable def example31Sol (x y t : ℝ) : ℝ :=
  Real.exp (-t) * (x - x ^ 2) ^ 2 * (y - y ^ 2) ^ 2

theorem example31Sol_def :
    example31Sol = fun x y t ↦ Real.exp (-t) * (x - x ^ 2) ^ 2 * (y - y ^ 2) ^ 2 := by rfl

@[simp, grind =]
theorem example31Sol_apply (x y t : ℝ) :
    example31Sol x y t = Real.exp (-t) * (x - x ^ 2) ^ 2 * (y - y ^ 2) ^ 2 := by rfl

/-- Initial spatial profile $u_0(x, y) = (x - x^2)^2 (y - y^2)^2$ for `example31Sol`. -/
def example31Init (x y : ℝ) : ℝ := (x - x ^ 2) ^ 2 * (y - y ^ 2) ^ 2

theorem example31Init_def : example31Init = fun x y ↦ (x - x ^ 2) ^ 2 * (y - y ^ 2) ^ 2 := by rfl

@[simp, grind =]
theorem example31Init_apply (x y : ℝ) :
    example31Init x y = (x - x ^ 2) ^ 2 * (y - y ^ 2) ^ 2 := by rfl

/-- Separable polynomial diffusion coefficient $d(x, y, t) = (1 + x)^7 (1 + y)^7$. -/
def example31VarDiff (x y _t : ℝ) : ℝ := (1 + x) ^ 7 * (1 + y) ^ 7

theorem example31VarDiff_def : example31VarDiff = fun x y _t ↦ (1 + x) ^ 7 * (1 + y) ^ 7 := by rfl

@[simp, grind =]
theorem example31VarDiff_apply (x y t : ℝ) :
    example31VarDiff x y t = (1 + x) ^ 7 * (1 + y) ^ 7 := by rfl

/-- Time derivative of `example31Sol`: $\partial_t u(x, y, t) = -u(x, y, t)$. -/
theorem deriv_example31Sol_time (x y t : ℝ) :
    deriv (fun τ ↦ example31Sol x y τ) t = -example31Sol x y t := by
  have hd := (((hasDerivAt_id' t).neg.exp).mul_const ((x - x ^ 2) ^ 2 * (y - y ^ 2) ^ 2)).deriv
  have hfun : (fun τ ↦ example31Sol x y τ) =
      fun τ ↦ Real.exp (-τ) * ((x - x ^ 2) ^ 2 * (y - y ^ 2) ^ 2) := by ext τ; simp [mul_assoc]
  rw [hfun]
  exact hd.trans (by simp [example31Sol_apply]; ring)

/-- Zero-diffusion benchmark `RieszDiffusionPDE` on $(0, 1)^2 \times (0, 1)$ with fractional
orders $\gamma_1 = 11/10$, $\gamma_2 = 17/10$, $d \equiv 0$, initial profile `example31Init`,
and manufactured source derived from `example31Sol`. -/
noncomputable def example31ZeroPDE : RieszDiffusionPDE where
  xL := 0; xR := 1; yL := 0; yR := 1; T := 1; γ₁ := 11 / 10; γ₂ := 17 / 10
  hx := zero_lt_one; hy := zero_lt_one; hT := zero_lt_one
  hγ₁ := by rw [Set.mem_Ioo]; norm_num
  hγ₂ := by rw [Set.mem_Ioo]; norm_num
  d := fun _ _ _ ↦ 0
  f := manufacturedRieszSource (11 / 10) (17 / 10) 0 1 0 1 (fun _ _ _ ↦ 0) example31Sol
  u₀ := example31Init

theorem example31ZeroPDE_def : example31ZeroPDE =
    { xL := 0, xR := 1, yL := 0, yR := 1, T := 1, γ₁ := 11 / 10, γ₂ := 17 / 10
      hx := zero_lt_one, hy := zero_lt_one, hT := zero_lt_one
      hγ₁ := by rw [Set.mem_Ioo]; norm_num, hγ₂ := by rw [Set.mem_Ioo]; norm_num
      d := fun _ _ _ ↦ 0
      f := manufacturedRieszSource (11 / 10) (17 / 10) 0 1 0 1 (fun _ _ _ ↦ 0) example31Sol
      u₀ := example31Init } := by rfl

/-- Variable-diffusion benchmark `RieszDiffusionPDE` on $(0, 1)^2 \times (0, 1)$ with fractional
orders $\gamma_1 = 11/10$, $\gamma_2 = 17/10$, diffusion coefficient `example31VarDiff`, initial
profile `example31Init`, and manufactured source derived from `example31Sol`. -/
noncomputable def example31VarPDE : RieszDiffusionPDE where
  xL := 0; xR := 1; yL := 0; yR := 1; T := 1; γ₁ := 11 / 10; γ₂ := 17 / 10
  hx := zero_lt_one; hy := zero_lt_one; hT := zero_lt_one
  hγ₁ := by rw [Set.mem_Ioo]; norm_num
  hγ₂ := by rw [Set.mem_Ioo]; norm_num
  d := example31VarDiff
  f := manufacturedRieszSource (11 / 10) (17 / 10) 0 1 0 1 example31VarDiff example31Sol
  u₀ := example31Init

theorem example31VarPDE_def : example31VarPDE =
    { xL := 0, xR := 1, yL := 0, yR := 1, T := 1, γ₁ := 11 / 10, γ₂ := 17 / 10
      hx := zero_lt_one, hy := zero_lt_one, hT := zero_lt_one
      hγ₁ := by rw [Set.mem_Ioo]; norm_num, hγ₂ := by rw [Set.mem_Ioo]; norm_num
      d := example31VarDiff
      f := manufacturedRieszSource (11 / 10) (17 / 10) 0 1 0 1 example31VarDiff example31Sol
      u₀ := example31Init } := by rfl

private lemma example31Sol_eq_zero_of_boundary {x y : ℝ} (t : ℝ)
    (h : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) : example31Sol x y t = 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma deriv_const_mul_quarticProfile (c s : ℝ) :
    deriv (fun ξ : ℝ ↦ c * (ξ - ξ ^ 2) ^ 2) s = c * (2 * (s - s ^ 2) * (1 - 2 * s)) := by
  have hd := ((((hasDerivAt_id' s).sub (hasDerivAt_pow 2 s)).pow 2).const_mul c).deriv
  exact hd.trans (by simp)

/-- Classical solution verification for `example31ZeroPDE` with exact solution `example31Sol`. -/
theorem isClassicalRieszSolution_example31ZeroPDE :
    IsClassicalRieszSolution example31ZeroPDE example31Sol := by
  refine isClassicalRieszSolution_of_manufacturedSource example31ZeroPDE example31Sol rfl
    (fun _ _ t _ hbd ↦ example31Sol_eq_zero_of_boundary t hbd) fun x y _ ↦ ?_
  simp [example31ZeroPDE]

/-- Classical solution verification for `example31VarPDE` with exact solution `example31Sol`. -/
theorem isClassicalRieszSolution_example31VarPDE :
    IsClassicalRieszSolution example31VarPDE example31Sol := by
  refine isClassicalRieszSolution_of_manufacturedSource example31VarPDE example31Sol rfl
    (fun _ _ t _ hbd ↦ example31Sol_eq_zero_of_boundary t hbd) fun x y _ ↦ ?_
  simp [example31VarPDE]

/-- Caputo coincidence for `example31Sol`: because $s \mapsto (s - s^2)^2$ and its first
derivative vanish at $s = 0$ and $s = 1$, both directional Riesz fractional derivatives
`rieszDerivX` and `rieszDerivY` of `example31Sol` coincide with the Caputo Riesz fractional
derivatives at every interior point $(x, y) \in (0, 1)^2$ and $t \in \mathbb{R}$. -/
theorem example31Sol_rieszDeriv_eq_caputo {γ₁ γ₂ x y : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2)
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (t : ℝ) :
    rieszDerivX γ₁ 0 1 example31Sol x y t =
      rieszDiffusionCoeff γ₁ *
        (MeasureTheory.caputoDerivOrder 2 γ₁ 0 (fun ξ ↦ example31Sol ξ y t) x +
          MeasureTheory.caputoDerivRightOrder 2 γ₁ 1 (fun ξ ↦ example31Sol ξ y t) x) ∧
    rieszDerivY γ₂ 0 1 example31Sol x y t =
      rieszDiffusionCoeff γ₂ *
        (MeasureTheory.caputoDerivOrder 2 γ₂ 0 (fun η ↦ example31Sol x η t) y +
          MeasureTheory.caputoDerivRightOrder 2 γ₂ 1 (fun η ↦ example31Sol x η t) y) := by
  have hcd_x : ContDiff ℝ 2 (fun ξ ↦ example31Sol ξ y t) := by
    simp only [example31Sol_apply]; fun_prop
  have hcd_y : ContDiff ℝ 2 (fun η ↦ example31Sol x η t) := by
    simp only [example31Sol_apply]; fun_prop
  have hfx : (fun ξ ↦ example31Sol ξ y t) =
      fun ξ ↦ (Real.exp (-t) * (y - y ^ 2) ^ 2) * (ξ - ξ ^ 2) ^ 2 := by
    ext ξ; simp [example31Sol_apply, mul_right_comm]
  have hfy : (fun η ↦ example31Sol x η t) =
      fun η ↦ (Real.exp (-t) * (x - x ^ 2) ^ 2) * (η - η ^ 2) ^ 2 := by
    ext η; simp [example31Sol_apply]
  refine ⟨?_, ?_⟩
  · change rieszDerivX γ₁ 0 1 (fun ξ _ _ ↦ example31Sol ξ y t) x y t = _
    exact rieszDerivX_eq_caputo (y := y) (t := t) (g := fun ξ ↦ example31Sol ξ y t) hγ₁ hx hcd_x
      (by simp) (by rw [hfx, deriv_const_mul_quarticProfile]; norm_num)
      (by simp) (by rw [hfx, deriv_const_mul_quarticProfile]; norm_num)
  · change rieszDerivY γ₂ 0 1 (fun _ η _ ↦ example31Sol x η t) x y t = _
    exact rieszDerivY_eq_caputo (x := x) (t := t) (g := fun η ↦ example31Sol x η t) hγ₂ hy hcd_y
      (by simp) (by rw [hfy, deriv_const_mul_quarticProfile]; norm_num)
      (by simp) (by rw [hfy, deriv_const_mul_quarticProfile]; norm_num)

/-- Uniform nonnegativity, strict positivity ($\ge 1$), and upper bound ($\le 2^{14} = 16384$)
for `example31VarDiff` on $[0, 1]^2 \times \mathbb{R}$. -/
theorem example31VarDiff_bounds {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (t : ℝ) :
    0 ≤ example31VarDiff x y t ∧
      1 ≤ example31VarDiff x y t ∧
      example31VarDiff x y t ≤ 16384 := by
  rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy1⟩
  rw [example31VarDiff_apply]
  have hx_lo : 1 ≤ (1 + x) ^ 7 := one_le_pow₀ (by linarith)
  have hy_lo : 1 ≤ (1 + y) ^ 7 := one_le_pow₀ (by linarith)
  have hx_hi : (1 + x) ^ 7 ≤ 128 :=
    (pow_le_pow_left₀ (b := 2) (by linarith) (by linarith) 7).trans (by norm_num)
  have hy_hi : (1 + y) ^ 7 ≤ 128 :=
    (pow_le_pow_left₀ (b := 2) (by linarith) (by linarith) 7).trans (by norm_num)
  have hlo : 1 ≤ (1 + x) ^ 7 * (1 + y) ^ 7 :=
    (mul_le_mul hx_lo hy_lo zero_le_one (by linarith)).trans_eq' (one_mul 1)
  have hhi : (1 + x) ^ 7 * (1 + y) ^ 7 ≤ 16384 :=
    (mul_le_mul hx_hi hy_hi (by linarith) (by norm_num)).trans (by norm_num)
  exact ⟨by linarith, hlo, hhi⟩

/-- Attainment of the lower bound $1$ at $(0, 0)$ and upper bound $16384$ at $(1, 1)$ by
`example31VarDiff`. -/
theorem example31VarDiff_endpoints (t : ℝ) :
    example31VarDiff 0 0 t = 1 ∧ example31VarDiff 1 1 t = 16384 := by
  simp only [example31VarDiff_apply]; norm_num

/-- For `example31ZeroPDE`, the normalized implicit system matrix at any spatial partition `N`,
temporal partition `0 < M`, and time level `m` degenerates identically to `zeroDiffusionMatrix`. -/
theorem systemMatrix_example31ZeroPDE_eq_zeroDiffusionMatrix (N : ℕ) {M : ℕ} (hM : 0 < M)
    (m : ℕ) :
    systemMatrix N example31ZeroPDE.γ₁ example31ZeroPDE.γ₂
      (etaX example31ZeroPDE.xL example31ZeroPDE.xR example31ZeroPDE.T example31ZeroPDE.γ₁ N M)
      (etaY example31ZeroPDE.yL example31ZeroPDE.yR example31ZeroPDE.T example31ZeroPDE.γ₂ N M)
      (benchmarkDiffusionVec example31ZeroPDE N M m) =
    zeroDiffusionMatrix N (11 / 10) (17 / 10) (etaRatio 0 1 0 1 (11 / 10) (17 / 10) N) := by
  have hd0 : benchmarkDiffusionVec example31ZeroPDE N M m = 0 := by ext p; simp [example31ZeroPDE]
  have hdiv := etaY_div_etaX_eq zero_lt_one zero_lt_one zero_lt_one
    (by rw [Set.mem_Ioo]; norm_num : (11 / 10 : ℝ) ∈ Set.Ioo 1 2)
    (by rw [Set.mem_Ioo]; norm_num : (17 / 10 : ℝ) ∈ Set.Ioo 1 2) N hM
  rw [systemMatrix_eq_zeroDiffusionMatrix_add_diag, hd0]
  simp only [example31ZeroPDE, hdiv]
  ext p q; simp [Matrix.diagonal]

/-- Symmetric positive definiteness of both the zero-diffusion matrix and the variable-diffusion
matrix for $\gamma_1 = 11/10$, $\gamma_2 = 17/10$ at $N = 64$, $M = 4$, and $m = 1$. -/
theorem posDef_example31_matrices :
    (zeroDiffusionMatrix 64 (11 / 10) (17 / 10)
      (etaRatio 0 1 0 1 (11 / 10) (17 / 10) 64)).PosDef ∧
    (systemMatrix 64 (11 / 10) (17 / 10)
      (etaX 0 1 1 (11 / 10) 64 4) (etaY 0 1 1 (17 / 10) 64 4)
      (benchmarkDiffusionVec example31VarPDE 64 4 1)).PosDef := by
  have hγ₁ : (11 / 10 : ℝ) ∈ Set.Ioo 1 2 := by rw [Set.mem_Ioo]; norm_num
  have hγ₂ : (17 / 10 : ℝ) ∈ Set.Ioo 1 2 := by rw [Set.mem_Ioo]; norm_num
  refine ⟨posDef_zeroDiffusionMatrix 64 hγ₁ hγ₂
    (etaRatio_pos zero_lt_one zero_lt_one hγ₁ hγ₂ 64), ?_⟩
  refine posDef_systemMatrix_of_nonneg_on_Icc example31VarPDE 64 (by decide : 0 < 4) 1
    fun x hx y hy ↦ ?_
  dsimp [example31VarPDE] at hx hy ⊢
  exact (example31VarDiff_bounds hx hy (gridPointT 1 4 1)).1

end QuarticExponentialBenchmark

/-! ### 3. Polynomial-Time Logarithmic-Diffusion Benchmark Problem -/

section LogarithmicDiffusionBenchmark

/-- Exact solution $u(x, y, t) = 2(t^3 + 1/100) x y (1 - x) (1 - y)$ on $(0, 1)^3$. -/
noncomputable def example51Sol (x y t : ℝ) : ℝ :=
  2 * (t ^ 3 + 1 / 100) * x * y * (1 - x) * (1 - y)

theorem example51Sol_def :
    example51Sol = fun x y t ↦ 2 * (t ^ 3 + 1 / 100) * x * y * (1 - x) * (1 - y) := by rfl

@[simp, grind =]
theorem example51Sol_apply (x y t : ℝ) :
    example51Sol x y t = 2 * (t ^ 3 + 1 / 100) * x * y * (1 - x) * (1 - y) := by rfl

/-- Initial condition $u_0(x, y) = \frac{2}{100} x y (1 - x) (1 - y)$ for `example51Sol`. -/
noncomputable def example51Init (x y : ℝ) : ℝ := (2 / 100) * x * y * (1 - x) * (1 - y)

theorem example51Init_def :
    example51Init = fun x y ↦ (2 / 100) * x * y * (1 - x) * (1 - y) := by rfl

@[simp, grind =]
theorem example51Init_apply (x y : ℝ) :
    example51Init x y = (2 / 100) * x * y * (1 - x) * (1 - y) := by rfl

/-- Logarithmic-quadratic diffusion coefficient $d(x, y, t) = \log(1 + x)\,(y + 1)^2$. -/
noncomputable def example51Diff (x y _t : ℝ) : ℝ := Real.log (1 + x) * (y + 1) ^ 2

theorem example51Diff_def : example51Diff = fun x y _t ↦ Real.log (1 + x) * (y + 1) ^ 2 := by rfl

@[simp, grind =]
theorem example51Diff_apply (x y t : ℝ) :
    example51Diff x y t = Real.log (1 + x) * (y + 1) ^ 2 := by rfl

/-- Time derivative of `example51Sol`: $\partial_t u(x, y, t) = 6 t^2 x y (1 - x) (1 - y)$. -/
theorem deriv_example51Sol_time (x y t : ℝ) :
    deriv (fun τ ↦ example51Sol x y τ) t = 6 * t ^ 2 * x * y * (1 - x) * (1 - y) := by
  have hd := (((hasDerivAt_pow 3 t).add_const (1 / 100 : ℝ)).mul_const
    (2 * x * y * (1 - x) * (1 - y))).deriv
  have hfun : (fun τ ↦ example51Sol x y τ) =
      fun τ ↦ (τ ^ 3 + 1 / 100) * (2 * x * y * (1 - x) * (1 - y)) := by
    ext τ; simp only [example51Sol_apply]; ring
  rw [hfun, hd]; ring

/-- Parametric `RieszDiffusionPDE` on $(0, 1)^3$ with fractional orders
$\gamma_1, \gamma_2 \in (1, 2)$, diffusion coefficient `example51Diff`, initial condition
`example51Init`, and manufactured source derived from `example51Sol`. -/
noncomputable def example51PDE (γ₁ γ₂ : ℝ) (hγ₁ : γ₁ ∈ Set.Ioo 1 2)
    (hγ₂ : γ₂ ∈ Set.Ioo 1 2) : RieszDiffusionPDE where
  xL := 0; xR := 1; yL := 0; yR := 1; T := 1; γ₁ := γ₁; γ₂ := γ₂
  hx := zero_lt_one; hy := zero_lt_one; hT := zero_lt_one; hγ₁ := hγ₁; hγ₂ := hγ₂
  d := example51Diff
  f := manufacturedRieszSource γ₁ γ₂ 0 1 0 1 example51Diff example51Sol
  u₀ := example51Init

theorem example51PDE_def (γ₁ γ₂ : ℝ) (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) :
    example51PDE γ₁ γ₂ hγ₁ hγ₂ =
      { xL := 0, xR := 1, yL := 0, yR := 1, T := 1, γ₁ := γ₁, γ₂ := γ₂
        hx := zero_lt_one, hy := zero_lt_one, hT := zero_lt_one, hγ₁ := hγ₁, hγ₂ := hγ₂
        d := example51Diff
        f := manufacturedRieszSource γ₁ γ₂ 0 1 0 1 example51Diff example51Sol
        u₀ := example51Init } := by rfl

/-- Concrete instantiation of `example51PDE` at $(\gamma_1, \gamma_2) = (7/5, 7/5)$. -/
noncomputable def example51PDE_pair1 : RieszDiffusionPDE :=
  example51PDE (7 / 5) (7 / 5) (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num)

theorem example51PDE_pair1_def : example51PDE_pair1 = example51PDE (7 / 5) (7 / 5)
    (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num) := by rfl

/-- Concrete instantiation of `example51PDE` at $(\gamma_1, \gamma_2) = (3/2, 8/5)$. -/
noncomputable def example51PDE_pair2 : RieszDiffusionPDE :=
  example51PDE (3 / 2) (8 / 5) (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num)

theorem example51PDE_pair2_def : example51PDE_pair2 = example51PDE (3 / 2) (8 / 5)
    (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num) := by rfl

/-- Concrete instantiation of `example51PDE` at $(\gamma_1, \gamma_2) = (17/10, 19/10)$. -/
noncomputable def example51PDE_pair3 : RieszDiffusionPDE :=
  example51PDE (17 / 10) (19 / 10)
    (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num)

theorem example51PDE_pair3_def : example51PDE_pair3 = example51PDE (17 / 10) (19 / 10)
    (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num) := by rfl

/-- Classical solution verification for `example51PDE` across all
$\gamma_1, \gamma_2 \in (1, 2)$. -/
theorem isClassicalRieszSolution_example51PDE {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) :
    IsClassicalRieszSolution (example51PDE γ₁ γ₂ hγ₁ hγ₂) example51Sol := by
  refine isClassicalRieszSolution_of_manufacturedSource (example51PDE γ₁ γ₂ hγ₁ hγ₂)
    example51Sol rfl (fun x y t _ hbd ↦ ?_) fun x y _ ↦ ?_
  · rcases hbd with rfl | rfl | rfl | rfl <;> simp [example51PDE]
  · simp only [example51PDE, example51Sol_apply, example51Init_apply]; ring

/-- Uniform nonnegativity and sharp upper bound $4 \log 2$ for `example51Diff` on
$[0, 1]^2 \times \mathbb{R}$. -/
theorem example51Diff_bounds {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (t : ℝ) :
    0 ≤ example51Diff x y t ∧ example51Diff x y t ≤ 4 * Real.log 2 := by
  rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy1⟩
  rw [example51Diff_apply]
  have hlog_nonneg : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + x) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hsq_nonneg : 0 ≤ (y + 1) ^ 2 := sq_nonneg _
  have hsq_le : (y + 1) ^ 2 ≤ 4 := by nlinarith
  refine ⟨mul_nonneg hlog_nonneg hsq_nonneg, ?_⟩
  exact (mul_le_mul hlog_le hsq_le hsq_nonneg (Real.log_nonneg (by norm_num))).trans_eq
    (mul_comm _ _)

/-- Strict positivity of `example51Diff` on $(0, 1)^2 \times \mathbb{R}$. -/
theorem example51Diff_pos {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (t : ℝ) :
    0 < example51Diff x y t := by
  rcases hx with ⟨hx0, _⟩; rcases hy with ⟨hy0, _⟩
  rw [example51Diff_apply]
  exact mul_pos (Real.log_pos (by linarith)) (sq_pos_of_pos (by linarith))

/-- Symmetric positive definiteness of the normalized implicit system matrix for `example51PDE`
for all $\gamma_1, \gamma_2 \in (1, 2)$, spatial partitions $N$, temporal partitions $M > 0$,
and time levels $m$. -/
theorem posDef_example51_systemMatrix {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2)
    (N : ℕ) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    (systemMatrix N γ₁ γ₂ (etaX 0 1 1 γ₁ N M) (etaY 0 1 1 γ₂ N M)
      (benchmarkDiffusionVec (example51PDE γ₁ γ₂ hγ₁ hγ₂) N M m)).PosDef := by
  refine posDef_systemMatrix_of_nonneg_on_Icc (example51PDE γ₁ γ₂ hγ₁ hγ₂) N hM m
    fun x hx y hy ↦ ?_
  dsimp [example51PDE] at hx hy ⊢
  exact (example51Diff_bounds hx hy (gridPointT 1 M m)).1

end LogarithmicDiffusionBenchmark

/-! ### 4. Trigonometric-Exponential Benchmark Problem and Multigrid GPR Test Grid -/

section TrigonometricBenchmarkAndGPRGrid

/-- Exact solution $u(x, y, t) = e^{-2t} \sin(\pi x) \sin(\pi y)$ on $(0, 1)^3$. -/
noncomputable def example52Sol (x y t : ℝ) : ℝ :=
  Real.exp (-2 * t) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

theorem example52Sol_def : example52Sol = fun x y t ↦
    Real.exp (-2 * t) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

@[simp, grind =]
theorem example52Sol_apply (x y t : ℝ) : example52Sol x y t =
    Real.exp (-2 * t) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

/-- Initial condition $u_0(x, y) = \sin(\pi x) \sin(\pi y)$ for `example52Sol`. -/
noncomputable def example52Init (x y : ℝ) : ℝ := Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

theorem example52Init_def :
    example52Init = fun x y ↦ Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

@[simp, grind =]
theorem example52Init_apply (x y : ℝ) :
    example52Init x y = Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

/-- Small constant diffusion coefficient $d(x, y, t) = 10^{-6}$. -/
noncomputable def example52Diff (_x _y _t : ℝ) : ℝ := 1e-6

theorem example52Diff_def : example52Diff = fun _x _y _t ↦ (1e-6 : ℝ) := by rfl

@[simp, grind =]
theorem example52Diff_apply (x y t : ℝ) : example52Diff x y t = 1e-6 := by rfl

/-- Time derivative of `example52Sol`: $\partial_t u(x, y, t) = -2\,u(x, y, t)$. -/
theorem deriv_example52Sol_time (x y t : ℝ) :
    deriv (fun τ ↦ example52Sol x y τ) t = -2 * example52Sol x y t := by
  have hd := ((((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).mul_const
    (Real.sin (Real.pi * x) * Real.sin (Real.pi * y))).deriv
  have hfun : (fun τ ↦ example52Sol x y τ) =
      fun τ ↦ Real.exp (-2 * τ) * (Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) := by
    ext τ; simp [mul_assoc]
  rw [hfun, hd, example52Sol_apply]; ring

/-- Parametric `RieszDiffusionPDE` on $(0, 1)^3$ with fractional orders
$\gamma_1, \gamma_2 \in (1, 2)$, constant diffusion `example52Diff`, initial condition
`example52Init`, and manufactured source derived from `example52Sol`. -/
noncomputable def example52PDE (γ₁ γ₂ : ℝ) (hγ₁ : γ₁ ∈ Set.Ioo 1 2)
    (hγ₂ : γ₂ ∈ Set.Ioo 1 2) : RieszDiffusionPDE where
  xL := 0; xR := 1; yL := 0; yR := 1; T := 1; γ₁ := γ₁; γ₂ := γ₂
  hx := zero_lt_one; hy := zero_lt_one; hT := zero_lt_one; hγ₁ := hγ₁; hγ₂ := hγ₂
  d := example52Diff
  f := manufacturedRieszSource γ₁ γ₂ 0 1 0 1 example52Diff example52Sol
  u₀ := example52Init

theorem example52PDE_def (γ₁ γ₂ : ℝ) (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) :
    example52PDE γ₁ γ₂ hγ₁ hγ₂ =
      { xL := 0, xR := 1, yL := 0, yR := 1, T := 1, γ₁ := γ₁, γ₂ := γ₂
        hx := zero_lt_one, hy := zero_lt_one, hT := zero_lt_one, hγ₁ := hγ₁, hγ₂ := hγ₂
        d := example52Diff
        f := manufacturedRieszSource γ₁ γ₂ 0 1 0 1 example52Diff example52Sol
        u₀ := example52Init } := by rfl

/-- Concrete instantiation of `example52PDE` at $(\gamma_1, \gamma_2) = (6/5, 6/5)$. -/
noncomputable def example52PDE_pair1 : RieszDiffusionPDE :=
  example52PDE (6 / 5) (6 / 5) (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num)

theorem example52PDE_pair1_def : example52PDE_pair1 = example52PDE (6 / 5) (6 / 5)
    (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num) := by rfl

/-- Concrete instantiation of `example52PDE` at $(\gamma_1, \gamma_2) = (3/2, 3/2)$. -/
noncomputable def example52PDE_pair2 : RieszDiffusionPDE :=
  example52PDE (3 / 2) (3 / 2) (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num)

theorem example52PDE_pair2_def : example52PDE_pair2 = example52PDE (3 / 2) (3 / 2)
    (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num) := by rfl

/-- Concrete instantiation of `example52PDE` at $(\gamma_1, \gamma_2) = (9/5, 9/5)$. -/
noncomputable def example52PDE_pair3 : RieszDiffusionPDE :=
  example52PDE (9 / 5) (9 / 5) (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num)

theorem example52PDE_pair3_def : example52PDE_pair3 = example52PDE (9 / 5) (9 / 5)
    (by rw [Set.mem_Ioo]; norm_num) (by rw [Set.mem_Ioo]; norm_num) := by rfl

/-- Classical solution verification for `example52PDE` across all
$\gamma_1, \gamma_2 \in (1, 2)$. -/
theorem isClassicalRieszSolution_example52PDE {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) :
    IsClassicalRieszSolution (example52PDE γ₁ γ₂ hγ₁ hγ₂) example52Sol := by
  refine isClassicalRieszSolution_of_manufacturedSource (example52PDE γ₁ γ₂ hγ₁ hγ₂)
    example52Sol rfl (fun x y t _ hbd ↦ ?_) fun x y _ ↦ ?_
  · rcases hbd with rfl | rfl | rfl | rfl <;> simp [example52PDE, Real.sin_pi]
  · simp [example52PDE]

/-- Nonnegativity and exact $10^{-6}$ upper bound for `example52Diff`. -/
theorem example52Diff_bounds (x y t : ℝ) :
    0 ≤ example52Diff x y t ∧ example52Diff x y t ≤ 1e-6 := by
  rw [example52Diff_apply]; norm_num

/-- Strict positivity of `example52Diff`. -/
theorem example52Diff_pos (x y t : ℝ) : 0 < example52Diff x y t := by
  rw [example52Diff_apply]; norm_num

/-- Symmetric positive definiteness of the normalized implicit system matrix for `example52PDE`
for all $\gamma_1, \gamma_2 \in (1, 2)$, spatial partitions $N$, temporal partitions $M > 0$,
and time levels $m$. -/
theorem posDef_example52_systemMatrix {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2)
    (N : ℕ) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    (systemMatrix N γ₁ γ₂ (etaX 0 1 1 γ₁ N M) (etaY 0 1 1 γ₂ N M)
      (benchmarkDiffusionVec (example52PDE γ₁ γ₂ hγ₁ hγ₂) N M m)).PosDef := by
  refine posDef_systemMatrix_of_nonneg_on_Icc (example52PDE γ₁ γ₂ hγ₁ hγ₂) N hM m
    fun x _ y _ ↦ ?_
  dsimp [example52PDE]
  exact (example52Diff_bounds x y (gridPointT 1 M m)).1

/-- Dyadic benchmark test mesh sequence $N_k = 64 \cdot 2^k$ for $k \in \{0, 1, 2, 3\}$,
enumerating the four fine test problem sizes $64, 128, 256, 512$. -/
def benchmarkTestGrid : Fin 4 → ℕ := fun k ↦ 64 * 2 ^ k.1

theorem benchmarkTestGrid_def : benchmarkTestGrid = fun k : Fin 4 ↦ 64 * 2 ^ k.1 := by rfl

@[simp, grind =]
theorem benchmarkTestGrid_apply (k : Fin 4) : benchmarkTestGrid k = 64 * 2 ^ k.1 := by rfl

/-- Explicit values of `benchmarkTestGrid`: $64, 128, 256, 512$. -/
theorem benchmarkTestGrid_values :
    benchmarkTestGrid 0 = 64 ∧ benchmarkTestGrid 1 = 128 ∧
      benchmarkTestGrid 2 = 256 ∧ benchmarkTestGrid 3 = 512 := by decide

/-- Clamped GPR relaxation-parameter prediction at dyadic benchmark test mesh size
`benchmarkTestGrid k`, trained on `paperTrainingGrid` with noise level `paperNoiseStd` and
training relaxation labels drawn from `paperOmegaGrid`. -/
noncomputable def benchmarkGPRRelaxation (δF δL : ℝ) (ω_idx : Fin 10 → Fin 1000)
    (k : Fin 4) : ℝ :=
  gprClampedOmega δF δL paperNoiseStd paperTrainingGrid
    (fun i ↦ paperOmegaGrid (ω_idx i)) (benchmarkTestGrid k : ℝ)

theorem benchmarkGPRRelaxation_def (δF δL : ℝ) (ω_idx : Fin 10 → Fin 1000) :
    benchmarkGPRRelaxation δF δL ω_idx = fun k ↦
      gprClampedOmega δF δL paperNoiseStd paperTrainingGrid
        (fun i ↦ paperOmegaGrid (ω_idx i)) (benchmarkTestGrid k : ℝ) := by rfl

@[simp, grind =]
theorem benchmarkGPRRelaxation_apply (δF δL : ℝ) (ω_idx : Fin 10 → Fin 1000) (k : Fin 4) :
    benchmarkGPRRelaxation δF δL ω_idx k =
      gprClampedOmega δF δL paperNoiseStd paperTrainingGrid
        (fun i ↦ paperOmegaGrid (ω_idx i)) (benchmarkTestGrid k : ℝ) := by rfl

/-- Out-of-sample extrapolation and weighted-Jacobi smoothing admissibility of
`benchmarkGPRRelaxation`: every test mesh size in `benchmarkTestGrid` strictly exceeds every
training mesh size in `paperTrainingGrid`, every grid-searched training label lies in
$[1/1000, 1]$, and every predicted relaxation parameter lies in $[1/1000, 1] \subseteq (0, 1]$. -/
theorem benchmarkGPRRelaxation_admissible (δF δL : ℝ) (ω_idx : Fin 10 → Fin 1000) :
    (∀ (i : Fin 10) (k : Fin 4), paperTrainingGrid i < (benchmarkTestGrid k : ℝ)) ∧
    (∀ i : Fin 10, paperOmegaGrid (ω_idx i) ∈ Set.Icc (1 / 1000 : ℝ) 1) ∧
    (∀ k : Fin 4, benchmarkGPRRelaxation δF δL ω_idx k ∈ Set.Icc (1 / 1000 : ℝ) 1) ∧
    (∀ k : Fin 4, benchmarkGPRRelaxation δF δL ω_idx k ∈ Set.Ioc (0 : ℝ) 1) := by
  refine ⟨fun i k ↦ ?_, fun i ↦ paperOmegaGrid_subset_Icc (ω_idx i),
    fun k ↦ gprClampedOmega_mem_Icc _ _ _ _ _ _,
    fun k ↦ gprClampedOmega_mem_Ioc _ _ _ _ _ _⟩
  rw [paperTrainingGrid_apply, benchmarkTestGrid_apply]
  have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast i.2
  have hk : (1 : ℕ) ≤ 2 ^ k.1 := Nat.one_le_pow k.1 2 (by decide)
  have hk_real : (64 : ℝ) ≤ ((64 * 2 ^ k.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right 64 hk
  linarith

end TrigonometricBenchmarkAndGPRGrid

end Papers.arxiv_2610_27017
