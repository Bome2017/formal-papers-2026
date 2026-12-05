module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, and
   Zenan Šabanac, "Discrete space-time wave kernels on regular trees", arXiv:2606.27083 (v1),
   https://arxiv.org/abs/2606.27083. Original paper copyright (c) 2026 Amar Bašić, Lejla
   Smajlović, and Zenan Šabanac, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section
   5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_27083/README.md.
-/

public import Papers.arxiv_2606_27083.ArbitraryParameters
public import Papers.arxiv_2606_27083.BoundaryCase
public import Papers.arxiv_2606_27083.SphericalFourier

/-!
# Explicit Discrete Space-Time Wave Kernels and the General Cauchy Problem on Regular Trees

Main explicit discrete $I$-Bessel fundamental wave-kernel theorems, bridges connecting radial
step-convolution, boundary $J$-Bessel, and pure-adjacency wave kernels, concrete cubic-tree
specialization, and the radial-shell solution formula for the general discrete-time wave initial
value problem from Amar Bašić, Lejla Smajlović, and Zenan Šabanac, *"Discrete space-time wave
kernels on regular trees"* (`arXiv:2606.27083v1`), proved under standard Lean axioms.

## Main declarations
* `convWaveKernelW_eq_treeWaveKernelW_of_paramD_ne_zero`,
  `convWaveKernelV_eq_treeWaveKernelV_of_paramD_ne_zero`,
  `convWaveKernelW_eq_adjWaveKernelW`, `convWaveKernelV_eq_adjWaveKernelV`,
  `convWaveKernelW_boundary_eq`, `convWaveKernelV_boundary_eq`,
  `isDiscreteWaveSolution_boundaryWaveKernelWJ`, `isDiscreteWaveSolution_boundaryWaveKernelVJ`.
* `main_theorem_waveKernelW`, `main_theorem_waveKernelV`, `main_theorem_wave_kernels`,
  `main_theorem_cubic_tree_combinatorial`.
* `generalWaveSolution`, `generalWaveSolution_eq_radialConv`,
  `generalWaveSolution_eq_sum_ballFinset`,
  `isDiscreteWaveSolution_generalWaveSolution_of_paramD_ne_zero`,
  `isDiscreteWaveSolution_generalWaveSolution`, `generalWaveSolution_coe_lp_eq_waveOp_add`.

## Source correspondence
Corresponds to `arXiv_Wave_Kernels_on_Trees.tex`
(`arXiv:2606.27083v1`): Section 1.4 Theorem 1.1 (`\label{Tqkernel_a}`, `\eqref{wave_kernel_a}`,
`\eqref{wave_kernel_b}`), Section 4.1, Section 4.2 Corollary 4.1 (`\eqref{initial cond general}`),
and Section 5 Proposition 5.1.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2606_27083
open Finset SimpleGraph

/-! ### 1. Fundamental Wave Kernel Bridges and Main Theorem -/
/-- Equality between `convWaveKernelW` and `treeWaveKernelW` whenever $b(q + 1) - a \neq 0$. -/
theorem convWaveKernelW_eq_treeWaveKernelW_of_paramD_ne_zero {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (x₀ : V) {a b : ℝ} (hd : b * ((q : ℝ) + 1) - a ≠ 0) (x : V) (t : ℕ) :
    convWaveKernelW G q x₀ a b x t = treeWaveKernelW q a b (G.dist x₀ x) t := by
  classical
  exact (convWaveKernelW_eq_waveOpW_single G hG hreg x₀ a b x t).trans
    (waveOpW_single_eq_treeWaveKernelW_of_paramD_ne_zero G hG hq hreg x₀ hd x t)
/-- Equality between `convWaveKernelV` and `treeWaveKernelV` whenever $b(q + 1) - a \neq 0$. -/
theorem convWaveKernelV_eq_treeWaveKernelV_of_paramD_ne_zero {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (x₀ : V) {a b : ℝ} (hd : b * ((q : ℝ) + 1) - a ≠ 0) (x : V) (t : ℕ) :
    convWaveKernelV G q x₀ a b x t = treeWaveKernelV q a b (G.dist x₀ x) t := by
  classical
  exact (convWaveKernelV_eq_waveOpV_single G hG hreg x₀ a b x t).trans
    (waveOpV_single_eq_treeWaveKernelV_of_paramD_ne_zero G hG hq hreg x₀ hd x t)
/-- Equality between `convWaveKernelW` at $a = b(q + 1)$ and `adjWaveKernelW`. -/
theorem convWaveKernelW_eq_adjWaveKernelW {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (b : ℝ)
    (x : V) (t : ℕ) :
    convWaveKernelW G q x₀ (b * ((q : ℝ) + 1)) b x t = adjWaveKernelW q b (G.dist x₀ x) t := by
  classical
  exact (convWaveKernelW_eq_waveOpW_single G hG hreg x₀ (b * ((q : ℝ) + 1)) b x t).trans
    (waveOpW_single_eq_adjWaveKernelW G hG hq hreg x₀ b x t)
/-- Equality between `convWaveKernelV` at $a = b(q + 1)$ and `adjWaveKernelV`. -/
theorem convWaveKernelV_eq_adjWaveKernelV {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (b : ℝ)
    (x : V) (t : ℕ) :
    convWaveKernelV G q x₀ (b * ((q : ℝ) + 1)) b x t = adjWaveKernelV q b (G.dist x₀ x) t := by
  classical
  exact (convWaveKernelV_eq_waveOpV_single G hG hreg x₀ (b * ((q : ℝ) + 1)) b x t).trans
    (waveOpV_single_eq_adjWaveKernelV G hG hq hreg x₀ b x t)
/-- Equality between `convWaveKernelW` at $a = b(q + 1 - 2\sqrt{q})$ ($b > 0$) and
`boundaryWaveKernelWJ`. -/
theorem convWaveKernelW_boundary_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {b : ℝ}
    (hb : 0 < b) (x : V) (t : ℕ) :
    convWaveKernelW G q x₀ (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b x t =
      boundaryWaveKernelWJ q b (G.dist x₀ x) t := by
  have hd : b * ((q : ℝ) + 1) - b * ((q : ℝ) + 1 - 2 * Real.sqrt q) ≠ 0 := by
    linarith [mul_pos (mul_pos zero_lt_two hb) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq))]
  rw [convWaveKernelW_eq_treeWaveKernelW_of_paramD_ne_zero G hG hq hreg x₀ hd x t,
    treeWaveKernelW_boundary_eq hq hb]
/-- Equality between `convWaveKernelV` at $a = b(q + 1 - 2\sqrt{q})$ ($b > 0$) and
`boundaryWaveKernelVJ`. -/
theorem convWaveKernelV_boundary_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {b : ℝ}
    (hb : 0 < b) (x : V) (t : ℕ) :
    convWaveKernelV G q x₀ (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b x t =
      boundaryWaveKernelVJ q b (G.dist x₀ x) t := by
  have hd : b * ((q : ℝ) + 1) - b * ((q : ℝ) + 1 - 2 * Real.sqrt q) ≠ 0 := by
    linarith [mul_pos (mul_pos zero_lt_two hb) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq))]
  rw [convWaveKernelV_eq_treeWaveKernelV_of_paramD_ne_zero G hG hq hreg x₀ hd x t,
    treeWaveKernelV_boundary_eq hq hb]
/-- Initial value problem characterization and Cauchy uniqueness of `boundaryWaveKernelWJ` on any
$(q + 1)$-regular tree ($b > 0$). -/
theorem isDiscreteWaveSolution_boundaryWaveKernelWJ {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (x₀ : V) {b : ℝ} (hb : 0 < b) :
    let a : ℝ := b * ((q : ℝ) + 1 - 2 * Real.sqrt q)
    let W : V → ℕ → ℝ := fun x t ↦ boundaryWaveKernelWJ q b (G.dist x₀ x) t
    IsDiscreteWaveSolution G a b W ∧
      (∀ x : V, W x 0 = by classical exact if x = x₀ then 1 else 0) ∧
      (∀ x : V, fwdDiff 1 (W x) 0 = 0) ∧
      ∀ W' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b W' →
        (∀ x : V, W' x 0 = by classical exact if x = x₀ then 1 else 0) →
        (∀ x : V, fwdDiff 1 (W' x) 0 = 0) → W' = W := by
  intro a W
  have heq : W = convWaveKernelW G q x₀ a b :=
    funext fun x ↦ funext fun t ↦ (convWaveKernelW_boundary_eq G hG hq hreg x₀ hb x t).symm
  exact heq ▸ isDiscreteWaveSolution_convWaveKernelW G hG hreg x₀ a b
/-- Initial value problem characterization and Cauchy uniqueness of `boundaryWaveKernelVJ` on any
$(q + 1)$-regular tree ($b > 0$). -/
theorem isDiscreteWaveSolution_boundaryWaveKernelVJ {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (x₀ : V) {b : ℝ} (hb : 0 < b) :
    let a : ℝ := b * ((q : ℝ) + 1 - 2 * Real.sqrt q)
    let Vfn : V → ℕ → ℝ := fun x t ↦ boundaryWaveKernelVJ q b (G.dist x₀ x) t
    IsDiscreteWaveSolution G a b Vfn ∧ (∀ x : V, Vfn x 0 = 0) ∧
      (∀ x : V, fwdDiff 1 (Vfn x) 0 = by classical exact if x = x₀ then 1 else 0) ∧
      ∀ V' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b V' → (∀ x : V, V' x 0 = 0) →
        (∀ x : V, fwdDiff 1 (V' x) 0 = by classical exact if x = x₀ then 1 else 0) → V' = Vfn := by
  intro a Vfn
  have heq : Vfn = convWaveKernelV G q x₀ a b :=
    funext fun x ↦ funext fun t ↦ (convWaveKernelV_boundary_eq G hG hq hreg x₀ hb x t).symm
  exact heq ▸ isDiscreteWaveSolution_convWaveKernelV G hG hreg x₀ a b
/-- Explicit discrete $I$-Bessel characterization of the even fundamental wave kernel
$W_{q+1}^{a,b}(d(x_0, x); t)$ on any $(q + 1)$-regular tree under $b \neq 0$ and spectral
nonnegativity $b(q + 1) - a \ge 2|b|\sqrt{q}$, with Cauchy uniqueness and operator bridges. -/
theorem main_theorem_waveKernelW {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {a b : ℝ} (hb : b ≠ 0)
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) :
    let W : V → ℕ → ℝ := fun x t ↦ treeWaveKernelW q a b (G.dist x₀ x) t
    IsDiscreteWaveSolution G a b W ∧
      (∀ x : V, W x 0 = by classical exact if x = x₀ then 1 else 0) ∧
      (∀ x : V, fwdDiff 1 (W x) 0 = 0) ∧
      (∀ W' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b W' →
        (∀ x : V, W' x 0 = by classical exact if x = x₀ then 1 else 0) →
        (∀ x : V, fwdDiff 1 (W' x) 0 = 0) → W' = W) ∧
      ∀ (x : V) (t : ℕ), convWaveKernelW G q x₀ a b x t = W x t ∧
        (waveOpW G hreg a b t (by classical exact lp.single 2 x₀ 1) : V → ℝ) x = W x t := by
  intro W; have hd : b * ((q : ℝ) + 1) - a ≠ 0 := paramD_def q a b ▸ paramD_ne_zero hq hb hab
  have hconv : W = convWaveKernelW G q x₀ a b := funext fun x ↦ funext fun t ↦
    (convWaveKernelW_eq_treeWaveKernelW_of_paramD_ne_zero G hG hq hreg x₀ hd x t).symm
  have hIVP := hconv ▸ isDiscreteWaveSolution_convWaveKernelW G hG hreg x₀ a b
  refine ⟨hIVP.1, hIVP.2.1, hIVP.2.2.1, hIVP.2.2.2, fun x t ↦ ⟨by rw [hconv], ?_⟩⟩
  classical
  exact waveOpW_single_eq_treeWaveKernelW_of_paramD_ne_zero G hG hq hreg x₀ hd x t
/-- Explicit discrete $I$-Bessel characterization of the odd fundamental wave kernel
$V_{q+1}^{a,b}(d(x_0, x); t)$ on any $(q + 1)$-regular tree under $b \neq 0$ and spectral
nonnegativity $b(q + 1) - a \ge 2|b|\sqrt{q}$, with Cauchy uniqueness and operator bridges. -/
theorem main_theorem_waveKernelV {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {a b : ℝ} (hb : b ≠ 0)
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) :
    let Vfn : V → ℕ → ℝ := fun x t ↦ treeWaveKernelV q a b (G.dist x₀ x) t
    IsDiscreteWaveSolution G a b Vfn ∧ (∀ x : V, Vfn x 0 = 0) ∧
      (∀ x : V, fwdDiff 1 (Vfn x) 0 = by classical exact if x = x₀ then 1 else 0) ∧
      (∀ V' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b V' → (∀ x : V, V' x 0 = 0) →
        (∀ x : V, fwdDiff 1 (V' x) 0 = by classical exact if x = x₀ then 1 else 0) → V' = Vfn) ∧
      ∀ (x : V) (t : ℕ), convWaveKernelV G q x₀ a b x t = Vfn x t ∧
        (waveOpV G hreg a b t (by classical exact lp.single 2 x₀ 1) : V → ℝ) x = Vfn x t := by
  intro Vfn; have hd : b * ((q : ℝ) + 1) - a ≠ 0 := paramD_def q a b ▸ paramD_ne_zero hq hb hab
  have hconv : Vfn = convWaveKernelV G q x₀ a b := funext fun x ↦ funext fun t ↦
    (convWaveKernelV_eq_treeWaveKernelV_of_paramD_ne_zero G hG hq hreg x₀ hd x t).symm
  have hIVP := hconv ▸ isDiscreteWaveSolution_convWaveKernelV G hG hreg x₀ a b
  refine ⟨hIVP.1, hIVP.2.1, hIVP.2.2.1, hIVP.2.2.2, fun x t ↦ ⟨by rw [hconv], ?_⟩⟩
  classical
  exact waveOpV_single_eq_treeWaveKernelV_of_paramD_ne_zero G hG hq hreg x₀ hd x t
/-- Combined explicit discrete $I$-Bessel characterization of both fundamental space-time wave
kernels $W_{q+1}^{a,b}$ and $V_{q+1}^{a,b}$ on any $(q + 1)$-regular tree ($q \ge 1$). -/
theorem main_theorem_wave_kernels {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {a b : ℝ} (hb : b ≠ 0)
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) :
    let W : V → ℕ → ℝ := fun x t ↦ treeWaveKernelW q a b (G.dist x₀ x) t
    let Vfn : V → ℕ → ℝ := fun x t ↦ treeWaveKernelV q a b (G.dist x₀ x) t
    IsDiscreteWaveSolution G a b W ∧
      (∀ x : V, W x 0 = (by classical exact if x = x₀ then 1 else 0) ∧ fwdDiff 1 (W x) 0 = 0) ∧
      (∀ W' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b W' →
        (∀ x : V, W' x 0 = by classical exact if x = x₀ then 1 else 0) →
        (∀ x : V, fwdDiff 1 (W' x) 0 = 0) → W' = W) ∧
      IsDiscreteWaveSolution G a b Vfn ∧
      (∀ x : V, Vfn x 0 = 0 ∧
        fwdDiff 1 (Vfn x) 0 = by classical exact if x = x₀ then 1 else 0) ∧
      (∀ V' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b V' → (∀ x : V, V' x 0 = 0) →
        (∀ x : V, fwdDiff 1 (V' x) 0 = by classical exact if x = x₀ then 1 else 0) → V' = Vfn) ∧
      ∀ (x : V) (t : ℕ), convWaveKernelW G q x₀ a b x t = W x t ∧
        (waveOpW G hreg a b t (by classical exact lp.single 2 x₀ 1) : V → ℝ) x = W x t ∧
        convWaveKernelV G q x₀ a b x t = Vfn x t ∧
        (waveOpV G hreg a b t (by classical exact lp.single 2 x₀ 1) : V → ℝ) x = Vfn x t := by
  have hW := main_theorem_waveKernelW G hG hq hreg x₀ hb hab
  have hV := main_theorem_waveKernelV G hG hq hreg x₀ hb hab
  exact ⟨hW.1, fun x ↦ ⟨hW.2.1 x, hW.2.2.1 x⟩, hW.2.2.2.1, hV.1,
    fun x ↦ ⟨hV.2.1 x, hV.2.2.1 x⟩, hV.2.2.2.1,
    fun x t ↦ ⟨(hW.2.2.2.2 x t).1, (hW.2.2.2.2 x t).2, (hV.2.2.2.2 x t).1, (hV.2.2.2.2 x t).2⟩⟩
/-- Unconditional concrete instantiation of the fundamental wave-kernel theorem on the homogeneous
cubic tree $T_3$ (`SimpleGraph.regularTreeGraph 3`, $q = 2$) for the standard combinatorial
Laplacian ($a = 0$, $b = 1$). -/
theorem main_theorem_cubic_tree_combinatorial :
    let G := regularTreeGraph 3; let x₀ := regularTreeRoot 3
    let hreg := isRegularOfDegree_regularTreeGraph 3
    let W : RegularTreeVertex 3 → ℕ → ℝ := fun x t ↦ treeWaveKernelW 2 0 1 (G.dist x₀ x) t
    let Vfn : RegularTreeVertex 3 → ℕ → ℝ := fun x t ↦ treeWaveKernelV 2 0 1 (G.dist x₀ x) t
    IsDiscreteWaveSolution G 0 1 W ∧
      (∀ x, W x 0 = (if x = x₀ then 1 else 0) ∧ fwdDiff 1 (W x) 0 = 0) ∧
      IsDiscreteWaveSolution G 0 1 Vfn ∧
      (∀ x, Vfn x 0 = 0 ∧ fwdDiff 1 (Vfn x) 0 = if x = x₀ then 1 else 0) ∧
      ∀ x t, convWaveKernelW G 2 x₀ 0 1 x t = W x t ∧
        (waveOpW G hreg 0 1 t (lp.single 2 x₀ 1) : RegularTreeVertex 3 → ℝ) x = W x t ∧
        convWaveKernelV G 2 x₀ 0 1 x t = Vfn x t ∧
        (waveOpV G hreg 0 1 t (lp.single 2 x₀ 1) : RegularTreeVertex 3 → ℝ) x = Vfn x t := by
  intro G x₀ hreg W Vfn
  have hab : 2 * |(1 : ℝ)| * Real.sqrt (2 : ℕ) ≤ 1 * (((2 : ℕ) : ℝ) + 1) - 0 := by
    have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
    norm_num; nlinarith [sq_nonneg (Real.sqrt 2 - 1)]
  have h := main_theorem_wave_kernels G (isTree_regularTreeGraph 3)
    (by omega : 1 ≤ 2) hreg x₀ one_ne_zero hab
  have hite (x : RegularTreeVertex 3) :
      (@ite ℝ (x = x₀) (Classical.propDecidable _) 1 0) = if x = x₀ then 1 else 0 := by
    split_ifs <;> rfl
  have hsingle : @lp.single (RegularTreeVertex 3) (fun _ ↦ ℝ) _
      (fun a b ↦ Classical.propDecidable (a = b)) 2 x₀ 1 = lp.single 2 x₀ 1 := by
    congr 1; exact Subsingleton.elim _ _
  refine ⟨h.1, fun x ↦ ⟨(h.2.1 x).1.trans (hite x), (h.2.1 x).2⟩, h.2.2.2.1,
    fun x ↦ ⟨(h.2.2.2.2.1 x).1, (h.2.2.2.2.1 x).2.trans (hite x)⟩, fun x t ↦ ?_⟩
  have hxt := h.2.2.2.2.2.2 x t
  exact ⟨hxt.1, hsingle ▸ hxt.2.1, hxt.2.2.1, hsingle ▸ hxt.2.2.2⟩

/-! ### 2. General Initial Value Problem on $(q + 1)$-Regular Trees -/
/-- Radial-shell solution formula $w_{q+1}^{a,b}(x; t)$ for the general discrete space-time wave
initial value problem on a tree `G` with arbitrary initial data `w v : V → ℝ`. -/
noncomputable def generalWaveSolution {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) (q : ℕ) (a b : ℝ) (w v : V → ℝ) (x : V) (t : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (t / 2 + 1), ∑ y ∈ hG.sphereFinset x r,
    (treeWaveKernelW q a b r t * w y + treeWaveKernelV q a b r t * v y)
/-- Definitional formula for `generalWaveSolution`. -/
theorem generalWaveSolution_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    (q : ℕ) (a b : ℝ) (w v : V → ℝ) (x : V) (t : ℕ) :
    generalWaveSolution G hG q a b w v x t = ∑ r ∈ Finset.range (t / 2 + 1),
      ∑ y ∈ hG.sphereFinset x r,
        (treeWaveKernelW q a b r t * w y + treeWaveKernelV q a b r t * v y) := by rfl
/-- Radial graph convolution representation
$w_{q+1}^{a,b}(\cdot; t) = W_{q+1}^{a,b}(\cdot; t) \ast w + V_{q+1}^{a,b}(\cdot; t) \ast v$. -/
theorem generalWaveSolution_eq_radialConv {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) (q : ℕ) (a b : ℝ) (w v : V → ℝ) (x : V) (t : ℕ) :
    generalWaveSolution G hG q a b w v x t =
      radialConv G (fun r ↦ treeWaveKernelW q a b r t) w x +
        radialConv G (fun r ↦ treeWaveKernelV q a b r t) v x := by
  have hW_supp : ∀ r > t / 2, treeWaveKernelW q a b r t = 0 := fun _ hr ↦
    treeWaveKernelW_eq_zero_of_lt q a b hr
  have hV_supp : ∀ r > t / 2, treeWaveKernelV q a b r t = 0 := fun _ hr ↦
    treeWaveKernelV_eq_zero_of_lt q a b (by omega)
  rw [radialConv_eq_sum_sphereFinset G hG _ w x (t / 2) hW_supp,
    radialConv_eq_sum_sphereFinset G hG _ v x (t / 2) hV_supp, generalWaveSolution_def,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_add_distrib
/-- Finite-ball superposition formula for `generalWaveSolution` over `hG.ballFinset x (t / 2)`. -/
theorem generalWaveSolution_eq_sum_ballFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) (q : ℕ) (a b : ℝ) (w v : V → ℝ) (x : V) (t : ℕ) :
    generalWaveSolution G hG q a b w v x t = ∑ y ∈ hG.ballFinset x (t / 2),
      (w y * treeWaveKernelW q a b (G.dist y x) t +
        v y * treeWaveKernelV q a b (G.dist y x) t) := by
  have hW_supp : ∀ r > t / 2, treeWaveKernelW q a b r t = 0 := fun _ hr ↦
    treeWaveKernelW_eq_zero_of_lt q a b hr
  have hV_supp : ∀ r > t / 2, treeWaveKernelV q a b r t = 0 := fun _ hr ↦
    treeWaveKernelV_eq_zero_of_lt q a b (by omega)
  rw [generalWaveSolution_eq_radialConv,
    radialConv_eq_sum_ballFinset G hG _ w x (t / 2) hW_supp,
    radialConv_eq_sum_ballFinset G hG _ v x (t / 2) hV_supp, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [G.dist_comm (u := x) (v := y)]; ring
/-- Solution and Cauchy uniqueness of `generalWaveSolution` for arbitrary initial functions
`w v : V → ℝ` whenever $1 \le q$ and $b(q + 1) - a \neq 0$. -/
theorem isDiscreteWaveSolution_generalWaveSolution_of_paramD_ne_zero {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) {a b : ℝ} (hd : b * ((q : ℝ) + 1) - a ≠ 0)
    (w v : V → ℝ) :
    let u : V → ℕ → ℝ := generalWaveSolution G hG q a b w v
    IsDiscreteWaveSolution G a b u ∧ (∀ x : V, u x 0 = w x) ∧
      (∀ x : V, fwdDiff 1 (u x) 0 = v x) ∧
      ∀ u' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b u' →
        (∀ x : V, u' x 0 = w x) → (∀ x : V, fwdDiff 1 (u' x) 0 = v x) → u' = u := by
  intro u
  have hu0 (x : V) : u x 0 = w x := by simp [u, generalWaveSolution_def, hG.sphereFinset_zero]
  have hu1 (x : V) : u x 1 = w x + v x := by
    simp [u, generalWaveSolution_def, hG.sphereFinset_zero]
  have hu0' (x : V) : fwdDiff 1 (u x) 0 = v x := by
    rw [fwdDiff_one_apply, zero_add, hu1 x, hu0 x]; ring
  have hsol : IsDiscreteWaveSolution G a b u := by
    rw [isDiscreteWaveSolution_iff]; intro x t
    let B : Finset V := hG.ballFinset x ((t + 2) / 2 + 1)
    let term (y : V) : V → ℕ → ℝ :=
      (w y • fun z s ↦ treeWaveKernelW q a b (G.dist y z) s) +
        (v y • fun z s ↦ treeWaveKernelV q a b (G.dist y z) s)
    let uB : V → ℕ → ℝ := ∑ y ∈ B, term y
    have hterm_sol (y : V) : IsDiscreteWaveSolution G a b (term y) :=
      isDiscreteWaveSolution_add
        (isDiscreteWaveSolution_smul (w y)
          ((isDiscreteWaveSolution_comp_dist_iff_isRadialWaveSolution G hG hq hreg y a b _).mpr
            (isRadialWaveSolution_treeWaveKernelW hq hd)))
        (isDiscreteWaveSolution_smul (v y)
          ((isDiscreteWaveSolution_comp_dist_iff_isRadialWaveSolution G hG hq hreg y a b _).mpr
            (isRadialWaveSolution_treeWaveKernelV hq hd)))
    have huB_sol : IsDiscreteWaveSolution G a b uB :=
      isDiscreteWaveSolution_finset_sum G B fun y _ ↦ hterm_sol y
    have hloc (z : V) (s : ℕ) (hz : G.dist x z ≤ 1) (hs : s ≤ t + 2) : u z s = uB z s := by
      dsimp only [u, uB, term]
      rw [Finset.sum_apply, Finset.sum_apply, generalWaveSolution_eq_sum_ballFinset]
      have hsub : hG.ballFinset z (s / 2) ⊆ B := fun y hy ↦ by
        have hzy : G.dist z y ≤ s / 2 := by
          simpa only [vertexLength_def] using (hG.mem_ballFinset_iff).mp hy
        have htri : G.dist x y ≤ G.dist x z + G.dist z y := hG.connected.dist_triangle
        exact (hG.mem_ballFinset_iff).mpr (by rw [vertexLength_def]; omega)
      refine (sum_subset hsub fun y _ hnot ↦ ?_).trans
        (sum_congr rfl fun y _ ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      have hgt : s / 2 < G.dist y z := by
        rw [hG.mem_ballFinset_iff, vertexLength_def, G.dist_comm (u := z) (v := y)] at hnot; omega
      rw [treeWaveKernelW_eq_zero_of_lt q a b hgt,
        treeWaveKernelV_eq_zero_of_lt q a b (by omega), mul_zero, mul_zero, add_zero]
    have hlap : G.genCombLaplacian a b (fun z ↦ u z t) x =
        G.genCombLaplacian a b (fun z ↦ uB z t) x := by
      rw [G.genCombLaplacian_def, G.genCombLaplacian_def, G.combLaplacian_def,
        G.combLaplacian_def, G.adjOp_def, G.adjOp_def, hloc x t (by simp) (by omega),
        sum_congr rfl fun z hz ↦ hloc z t
          (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x z).mp hz)).le (by omega)]
    rw [hlap, hloc x (t + 2) (by simp) le_rfl, hloc x (t + 1) (by simp) (by omega),
      hloc x t (by simp) (by omega)]
    exact (isDiscreteWaveSolution_iff G a b uB).mp huB_sol x t
  exact ⟨hsol, hu0, hu0', fun u' hu' h0 h0' ↦ eq_of_isDiscreteWaveSolution hu' hsol
    (fun x ↦ (h0 x).trans (hu0 x).symm) fun x ↦ (h0' x).trans (hu0' x).symm⟩
/-- Unique solution of the general discrete space-time wave Cauchy problem on any $(q + 1)$-regular
tree ($q \ge 1$) under $b \neq 0$ and spectral nonnegativity $b(q + 1) - a \ge 2|b|\sqrt{q}$, for
arbitrary initial functions `w v : V → ℝ`. -/
theorem isDiscreteWaveSolution_generalWaveSolution {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    {a b : ℝ} (hb : b ≠ 0) (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) (w v : V → ℝ) :
    let u : V → ℕ → ℝ := generalWaveSolution G hG q a b w v
    IsDiscreteWaveSolution G a b u ∧ (∀ x : V, u x 0 = w x) ∧
      (∀ x : V, fwdDiff 1 (u x) 0 = v x) ∧
      ∀ u' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b u' →
        (∀ x : V, u' x 0 = w x) → (∀ x : V, fwdDiff 1 (u' x) 0 = v x) → u' = u :=
  isDiscreteWaveSolution_generalWaveSolution_of_paramD_ne_zero G hG hq hreg
    (paramD_def q a b ▸ paramD_ne_zero hq hb hab) w v
/-- Pointwise agreement between `generalWaveSolution` and the bounded $\ell^2$ wave operator
solution `waveOpW G hreg a b t w + waveOpV G hreg a b t v` for `w v : lp (fun _ : V ↦ ℝ) 2`. -/
theorem generalWaveSolution_coe_lp_eq_waveOp_add {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {a b : ℝ}
    (hb : b ≠ 0) (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a)
    (w v : lp (fun _ : V ↦ ℝ) 2) (x : V) (t : ℕ) :
    generalWaveSolution G hG q a b w v x t =
      ((waveOpW G hreg a b t w + waveOpV G hreg a b t v) : V → ℝ) x := by
  have hgen := isDiscreteWaveSolution_generalWaveSolution G hG hq hreg hb hab w v
  have hop := isDiscreteWaveSolution_waveOp_add G hreg a b w v
  exact congrFun (congrFun (hgen.2.2.2 _ hop.1 hop.2.1 hop.2.2.1).symm x) t
end Papers.arxiv_2606_27083
