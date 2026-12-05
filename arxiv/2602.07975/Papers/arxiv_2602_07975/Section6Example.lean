module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07975.ConsensusMain
public import Papers.arxiv_2602_07975.DualObserver

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Section VI Numerical Examples: 3D Unstable System over an 8-Follower Switching Network

This module formalizes the Section VI numerical example (,
,  / `figures/Network_1.jpg` and `Network_2.jpg`) of
`arXiv:2602.07975v1` under standard Lean axioms:

1. **System matrices (`exampleA`, `exampleB`, `exampleC`)**: verification of controllability
   (`example_isControllable`) and observability (`example_isObservable`), exact characteristic
   polynomial (`exampleA_charpoly_aeval`), root localization (`r₁ ∈ (0.195, 0.196)` and complex
   conjugate pair `re ± j * im` with `re ∈ (0.3185, 0.3195)`, `im ∈ (2.40, 2.41)`), and
   spectral-abscissa enclosure `exampleA.spectralAbscissa ∈ (0.3185, 0.3195)` (`0 < λ_max(A)`).
2. **Eight-follower switching network (`exampleNetwork`, `exampleSignal`)**: piecewise-constant
   switching with `T_c = 1 / 10` and `τ = 1 / 20`, undirected follower subgraphs, and joint
   connectivity over `[2k, 2(k+1))`.
3. **Exact kernel projection contraction**: explicit orthogonal projections `exampleP1` and
   `exampleP2`, exact operator norm `‖exampleP2 * exampleP1‖ = (Real.sqrt 11 + 1) / 5`
   (`∈ (0.863, 0.864)`), least upper bound `IsLUB ... ((Real.sqrt 11 + 1) / 5)`, and exact margin
   bounds `1.46 < -Real.log δmax / (1 / 10) < 1.48` verifying `\eqref{eq-restriction-A}`.
4. **Solvability of Problems 1 and 2**: `example_consensus_solvable` (`IsSolvableConsensusProblem`)
   and `example_observer_solvable` (`IsSolvableObserverProblem`).

## Main declarations (`Papers.arxiv_2602_07975`)

- `exampleA`, `exampleB`, `exampleC`, `example_isControllable`, `example_isObservable`,
  `exampleA_charpoly_aeval`, `exampleA_spectrum_and_spectralAbscissa`.
- `exampleModeGraph`, `exampleNetwork`, `exampleSignal`, `exampleSignal_isPiecewiseConstant`,
  `exampleNetwork_isUndirected`, `exampleNetwork_isJointlyConnected`.
- `exampleP1`, `exampleP2`, `orthProjKer_exampleModeGraph_zero`, `orthProjKer_exampleModeGraph_one`,
  `kernelProjProd_example_eq`, `exampleDelta`, `l2_opNorm_exampleP2_mul_exampleP1`,
  `example_deltaMax_mem`, `example_instability_margin_bounds`.
- `example_consensus_solvable`, `example_observer_solvable`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`), Section VI (, ,
  , , `figures/Network_1.jpg`, `figures/Network_2.jpg`).

## Formalization notes

Section VI matches exact theoretical quantities to the precision printed:
`0.1954...`, `0.3190... ± j 2.4028...`, `(√11 + 1) / 5 ≈ 0.8633`, and `-ln δ / 0.1 ≈ 1.4696`.
-/

public section

open Filter Finset Function Matrix Polynomial
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Section VI Plant Matrices, Controllability, Observability, and Spectrum -/

section PlantExample

/-- System matrix `A ∈ ℝ^{3×3}` from . -/
noncomputable def exampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 / 3
    | 0, 1 => -25 / 6
    | 1, 0 => 4 / 3
    | 1, 2 => 1 / 3
    | 2, 1 => -1
    | 2, 2 => 1 / 6
    | _, _ => 0

/-- Definitional unfolding of `exampleA`. -/
theorem exampleA_def : exampleA = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 / 3
    | 0, 1 => -25 / 6
    | 1, 0 => 4 / 3
    | 1, 2 => 1 / 3
    | 2, 1 => -1
    | 2, 2 => 1 / 6
    | _, _ => 0 := by rfl

/-- Input matrix `B = [0, 0, 1]ᵀ ∈ ℝ^{3×1}` from . -/
def exampleB : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 2 then 1 else 0

/-- Definitional unfolding of `exampleB`. -/
theorem exampleB_def : exampleB = Matrix.of fun i _ ↦ if i = 2 then 1 else 0 := by rfl

/-- Output matrix `C = Bᵀ = [0, 0, 1] ∈ ℝ^{1×3}` from . -/
def exampleC : Matrix (Fin 1) (Fin 3) ℝ := exampleBᵀ

/-- Definitional unfolding of `exampleC`. -/
theorem exampleC_def : exampleC = exampleBᵀ := by rfl

/-- Controllability of `(exampleA, exampleB)`. -/
theorem example_isControllable : Matrix.IsControllable exampleA exampleB := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  let e₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hv0 : exampleB *ᵥ e₀ ∈ Matrix.reachableSubmodule exampleA exampleB :=
    Matrix.mulVec_mem_reachableSubmodule exampleA exampleB e₀
  have hv1 : (exampleA ^ 1 * exampleB) *ᵥ e₀ ∈ Matrix.reachableSubmodule exampleA exampleB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule exampleA exampleB 1 e₀
  have hv2 : (exampleA ^ 2 * exampleB) *ᵥ e₀ ∈ Matrix.reachableSubmodule exampleA exampleB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule exampleA exampleB 2 e₀
  have hs2 : Pi.single (2 : Fin 3) (1 : ℝ) ∈ Matrix.reachableSubmodule exampleA exampleB := by
    convert hv0 using 1
    ext i; fin_cases i <;> simp [exampleB, e₀, Matrix.mulVec, dotProduct]
  have hs1 : Pi.single (1 : Fin 3) (1 : ℝ) ∈ Matrix.reachableSubmodule exampleA exampleB := by
    have hmem := Submodule.sub_mem _ (Submodule.smul_mem _ (3 : ℝ) hv1)
      (Submodule.smul_mem _ (1 / 2 : ℝ) hv0)
    convert hmem using 1
    ext i; fin_cases i <;>
      simp [exampleA, exampleB, e₀, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.of_apply]; norm_num
  have hs0 : Pi.single (0 : Fin 3) (1 : ℝ) ∈ Matrix.reachableSubmodule exampleA exampleB := by
    have hmem := Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ (-18 / 25 : ℝ) hv2)
        (Submodule.smul_mem _ (1 / 25 : ℝ) hs1))
      (Submodule.smul_mem _ (11 / 50 : ℝ) hs2)
    convert hmem using 1
    ext i; fin_cases i <;>
      simp [sq, exampleA, exampleB, e₀, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.of_apply] <;> norm_num
  intro x _
  have hx : x = x 0 • Pi.single (0 : Fin 3) (1 : ℝ) + x 1 • Pi.single (1 : Fin 3) (1 : ℝ) +
      x 2 • Pi.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hs0)
    (Submodule.smul_mem _ _ hs1)) (Submodule.smul_mem _ _ hs2)

/-- Observability of `(exampleA, exampleC)`. -/
theorem example_isObservable : Matrix.IsObservable exampleA exampleC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := congrFun (hx 0) 0
  have h1 := congrFun (hx 1) 0
  have h2 := congrFun (hx 2) 0
  simp only [pow_zero, pow_one, sq, exampleC, exampleB, exampleA, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    Fin.sum_univ_three, Pi.zero_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  have hx2 : x 2 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx0 : x 0 = 0 := by linarith
  ext i; fin_cases i <;> simp [hx0, hx1, hx2]

/-- Characteristic polynomial identity for `exampleA`:
`aeval z exampleA.charpoly = z ^ 3 - (5 / 6) * z ^ 2 + 6 * z - 31 / 27`. -/
theorem exampleA_charpoly_aeval (z : ℂ) :
    aeval z exampleA.charpoly = z ^ 3 - (5 / 6 : ℂ) * z ^ 2 + 6 * z - 31 / 27 := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
    exampleA, Matrix.of_apply]
  norm_num
  ring

private noncomputable def exampleCubic (x : ℝ) : ℝ :=
  x ^ 3 - (5 / 6 : ℝ) * x ^ 2 + 6 * x - 31 / 27

private lemma exampleCubic_strictMono : StrictMono exampleCubic := by
  intro x y hxy
  have hquad : 0 < y ^ 2 + x * y + x ^ 2 - (5 / 6 : ℝ) * (x + y) + 6 := by
    have heq : y ^ 2 + x * y + x ^ 2 - (5 / 6 : ℝ) * (x + y) + 6 =
        (x + y / 2 - 5 / 12) ^ 2 + (3 / 4 : ℝ) * (y - 5 / 18) ^ 2 + 623 / 108 := by ring
    rw [heq]; positivity
  have hdiff : exampleCubic y - exampleCubic x =
      (y - x) * (y ^ 2 + x * y + x ^ 2 - (5 / 6 : ℝ) * (x + y) + 6) := by
    dsimp only [exampleCubic]; ring
  linarith [mul_pos (sub_pos.mpr hxy) hquad]

private lemma exampleCubic_neg_lo : exampleCubic (195 / 1000) < 0 := by
  dsimp only [exampleCubic]; norm_num

private lemma exampleCubic_pos_hi : 0 < exampleCubic (196 / 1000) := by
  dsimp only [exampleCubic]; norm_num

private lemma exampleCubic_root_mem {r : ℝ} (hr : exampleCubic r = 0) :
    r ∈ Set.Ioo (195 / 1000 : ℝ) (196 / 1000) := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    linarith [exampleCubic_strictMono.monotone hle, exampleCubic_neg_lo]
  · by_contra hge; push Not at hge
    linarith [exampleCubic_strictMono.monotone hge, exampleCubic_pos_hi]

private lemma exists_exampleCubic_root :
    ∃ r₁ ∈ Set.Ioo (195 / 1000 : ℝ) (196 / 1000), exampleCubic r₁ = 0 := by
  have hcont_all : Continuous exampleCubic := by unfold exampleCubic; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (exampleCubic (195 / 1000)) (exampleCubic (196 / 1000)) :=
    ⟨exampleCubic_neg_lo.le, exampleCubic_pos_hi.le⟩
  obtain ⟨r₁, _, hr₁⟩ := intermediate_value_Icc (by norm_num) hcont_all.continuousOn h0
  exact ⟨r₁, exampleCubic_root_mem hr₁, hr₁⟩

private lemma exampleCubic_complex_eq (a b : ℝ) :
    ((⟨a, b⟩ : ℂ) ^ 3 - (5 / 6 : ℂ) * (⟨a, b⟩ : ℂ) ^ 2 + 6 * (⟨a, b⟩ : ℂ) - 31 / 27) =
      ⟨a ^ 3 - 3 * a * b ^ 2 - (5 / 6 : ℝ) * (a ^ 2 - b ^ 2) + 6 * a - 31 / 27,
        (3 * a ^ 2 - b ^ 2 - (5 / 3 : ℝ) * a + 6) * b⟩ := by
  have heta : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have h56 : (5 / 6 : ℂ) = ((5 / 6 : ℝ) : ℂ) := by push_cast; rfl
  have h31 : (31 / 27 : ℂ) = ((31 / 27 : ℝ) : ℂ) := by push_cast; rfl
  rw [heta, h56, h31]
  apply Complex.ext <;>
    simp [pow_three, pow_two, Complex.I_re, Complex.I_im] <;> ring

private lemma exampleA_root_cases {z : ℂ} (hz : aeval z exampleA.charpoly = 0) :
    (z.im = 0 ∧ z.re ∈ Set.Ioo (195 / 1000 : ℝ) (196 / 1000)) ∨
    (z.im ≠ 0 ∧ z.re ∈ Set.Ioo (3185 / 10000 : ℝ) (3195 / 10000) ∧
      |z.im| ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100)) := by
  rw [exampleA_charpoly_aeval] at hz
  have hz' : (⟨z.re, z.im⟩ : ℂ) ^ 3 - (5 / 6 : ℂ) * (⟨z.re, z.im⟩ : ℂ) ^ 2 +
      6 * (⟨z.re, z.im⟩ : ℂ) - 31 / 27 = 0 := hz
  rw [exampleCubic_complex_eq] at hz'
  have hre : z.re ^ 3 - 3 * z.re * z.im ^ 2 - (5 / 6 : ℝ) * (z.re ^ 2 - z.im ^ 2) +
      6 * z.re - 31 / 27 = 0 := congrArg Complex.re hz'
  have him : (3 * z.re ^ 2 - z.im ^ 2 - (5 / 3 : ℝ) * z.re + 6) * z.im = 0 :=
    congrArg Complex.im hz'
  rcases eq_or_ne z.im 0 with him0 | him_ne
  · left
    have hcubic : exampleCubic z.re = 0 := by
      dsimp only [exampleCubic]; rw [him0] at hre; linarith
    exact ⟨him0, exampleCubic_root_mem hcubic⟩
  · right
    have him_sq : z.im ^ 2 = 3 * z.re ^ 2 - (5 / 3 : ℝ) * z.re + 6 := by
      have hfac := (mul_eq_zero.mp him).resolve_right him_ne
      linarith
    have hthird : exampleCubic (5 / 6 - 2 * z.re) = 0 := by
      dsimp only [exampleCubic]
      linear_combination hre + (3 * z.re - 5 / 6) * him_sq
    have h3_mem := exampleCubic_root_mem hthird
    have hre_mem : z.re ∈ Set.Ioo (3185 / 10000 : ℝ) (3195 / 10000) := by
      constructor <;> linarith [h3_mem.1, h3_mem.2]
    have him_sq_lo : (240 / 100 : ℝ) ^ 2 < z.im ^ 2 := by
      rw [him_sq]
      nlinarith [hre_mem.1, hre_mem.2]
    have him_sq_hi : z.im ^ 2 < (241 / 100 : ℝ) ^ 2 := by
      rw [him_sq]
      nlinarith [hre_mem.1, hre_mem.2]
    refine ⟨him_ne, hre_mem, ?_, ?_⟩
    · exact (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp (by simpa [sq_abs] using him_sq_lo)
    · exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa [sq_abs] using him_sq_hi)

/-- Root localization and instability verification for `exampleA`: it possesses one real
eigenvalue in `(0.195, 0.196)`, a complex-conjugate pair in `(0.3185, 0.3195) ± j(2.40, 2.41)`,
and `exampleA.spectralAbscissa ∈ (0.3185, 0.3195)`. -/
theorem exampleA_spectrum_and_spectralAbscissa :
    (∃ r₁ ∈ Set.Ioo (195 / 1000 : ℝ) (196 / 1000), aeval (r₁ : ℂ) exampleA.charpoly = 0) ∧
    (∃ (re im : ℝ), re ∈ Set.Ioo (3185 / 10000 : ℝ) (3195 / 10000) ∧
      im ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100) ∧
      aeval (⟨re, im⟩ : ℂ) exampleA.charpoly = 0 ∧
      aeval (⟨re, -im⟩ : ℂ) exampleA.charpoly = 0) ∧
    exampleA.spectralAbscissa ∈ Set.Ioo (3185 / 10000 : ℝ) (3195 / 10000) := by
  obtain ⟨r₁, hr₁_mem, hr₁_root⟩ := exists_exampleCubic_root
  let re : ℝ := (5 / 6 - r₁) / 2
  let im2 : ℝ := 3 * re ^ 2 - (5 / 3 : ℝ) * re + 6
  have him2_pos : 0 < im2 := by
    have heq : im2 = 3 * (re - 5 / 18) ^ 2 + (6 - 25 / 108) := by dsimp only [im2]; ring
    rw [heq]; positivity
  let im : ℝ := Real.sqrt im2
  have him_sq : im ^ 2 = im2 := Real.sq_sqrt him2_pos.le
  have hre_mem : re ∈ Set.Ioo (3185 / 10000 : ℝ) (3195 / 10000) := by
    dsimp only [re]; constructor <;> linarith [hr₁_mem.1, hr₁_mem.2]
  have him2_lo : (240 / 100 : ℝ) ^ 2 < im2 := by
    dsimp only [im2]; nlinarith [hre_mem.1, hre_mem.2]
  have him2_hi : im2 < (241 / 100 : ℝ) ^ 2 := by
    dsimp only [im2]; nlinarith [hre_mem.1, hre_mem.2]
  have him_mem : im ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100) := by
    constructor
    · exact (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (him_sq.symm ▸ him2_lo)
    · exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (him_sq.symm ▸ him2_hi)
  have hpair : ∀ s : ℝ, s ^ 2 = im2 → aeval (⟨re, s⟩ : ℂ) exampleA.charpoly = 0 := fun s hs ↦ by
    rw [exampleA_charpoly_aeval, exampleCubic_complex_eq]
    have hr₁_eq : r₁ = 5 / 6 - 2 * re := by dsimp only [re]; ring
    have hp : (5 / 6 - 2 * re) ^ 3 - (5 / 6 : ℝ) * (5 / 6 - 2 * re) ^ 2 +
        6 * (5 / 6 - 2 * re) - 31 / 27 = 0 := by
      dsimp only [exampleCubic] at hr₁_root; rwa [← hr₁_eq]
    apply Complex.ext
    · change re ^ 3 - 3 * re * s ^ 2 - (5 / 6 : ℝ) * (re ^ 2 - s ^ 2) + 6 * re - 31 / 27 = 0
      dsimp only [im2] at hs
      linear_combination hp - (3 * re - 5 / 6) * hs
    · change (3 * re ^ 2 - s ^ 2 - (5 / 3 : ℝ) * re + 6) * s = 0
      dsimp only [im2] at hs
      linear_combination -s * hs
  have hr₁_char : aeval (r₁ : ℂ) exampleA.charpoly = 0 := by
    rw [exampleA_charpoly_aeval]
    have hc : (r₁ : ℂ) = ⟨r₁, 0⟩ := rfl
    rw [hc, exampleCubic_complex_eq]
    apply Complex.ext
    · dsimp only [exampleCubic] at hr₁_root
      simpa using hr₁_root
    · simp
  have hmax_lo : 3185 / 10000 < exampleA.spectralAbscissa := by
    have hz_spec : (⟨re, im⟩ : ℂ) ∈ spectrum ℂ exampleA.toComplex :=
      (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero exampleA _).mpr (hpair im him_sq)
    exact hre_mem.1.trans_le (Matrix.re_le_spectralAbscissa hz_spec)
  have hmax_hi : exampleA.spectralAbscissa < 3195 / 10000 := by
    obtain ⟨z, hz_spec, hre_eq⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa exampleA
    have hz := (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero exampleA z).mp hz_spec
    rw [← hre_eq]
    rcases exampleA_root_cases hz with ⟨_, h1⟩ | ⟨_, h2, _⟩
    · linarith [h1.2]
    · exact h2.2
  exact ⟨⟨r₁, hr₁_mem, hr₁_char⟩,
    ⟨re, im, hre_mem, him_mem, hpair im him_sq, hpair (-im) (by simpa using him_sq)⟩,
    hmax_lo, hmax_hi⟩

end PlantExample

/-! ### 2. Section VI Eight-Follower Switching Network -/

section SwitchingExample

/-- Two-mode digraph family on `Fin 9` (leader `0`, followers `1..8`) from Figure 1
(, `figures/Network_1.jpg` and `Network_2.jpg`): mode `0` has `0 → 3` and
undirected edges `1 ↔ 2, 1 ↔ 7, 5 ↔ 7, 5 ↔ 6`; mode `1` has `0 → 1` and undirected edges
`3 ↔ 4, 3 ↔ 5, 5 ↔ 7, 7 ↔ 8`. -/
def exampleModeGraph : Fin 2 → Digraph (Fin 9)
  | 0 => ⟨fun u v ↦
      (u = 0 ∧ v = 3) ∨
      ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∨
      ((u = 1 ∧ v = 7) ∨ (u = 7 ∧ v = 1)) ∨
      ((u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5)) ∨
      ((u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5))⟩
  | 1 => ⟨fun u v ↦
      (u = 0 ∧ v = 1) ∨
      ((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) ∨
      ((u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)) ∨
      ((u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5)) ∨
      ((u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7))⟩

/-- Eight-follower, two-mode switching network from Section VI (`N = 8`, `n₀ = 2`). -/
def exampleNetwork : SwitchingNetwork 8 2 := ⟨exampleModeGraph⟩

/-- Alternating switching signal from Section VI with period `T_c = 0.1 = 1 / 10` and dwell time
`τ = 0.05 = 1 / 20`, active on mode `0` over `[s T_c, (s + 1/2) T_c)` and mode `1` over
`[(s + 1/2) T_c, (s + 1) T_c)`. -/
noncomputable def exampleSignal : SwitchingSignal 2 where
  mode t := ⟨Nat.floor (t / (1 / 20 : ℝ)) % 2, Nat.mod_lt _ (by decide)⟩
  instants j := (j : ℝ) * (1 / 20)
  dwellTime := 1 / 20

/-- Definitional unfolding of `exampleSignal`. -/
theorem exampleSignal_def : exampleSignal =
    ⟨fun t ↦ ⟨Nat.floor (t / (1 / 20 : ℝ)) % 2, Nat.mod_lt _ (by decide)⟩,
      fun j ↦ (j : ℝ) * (1 / 20), 1 / 20⟩ := by rfl

/-- `exampleSignal` satisfies `IsPiecewiseConstant`. -/
theorem exampleSignal_isPiecewiseConstant : IsPiecewiseConstant exampleSignal := by
  rw [isPiecewiseConstant_iff]
  refine ⟨by norm_num [exampleSignal], by simp [exampleSignal], fun j ↦ ?_, fun j s ⟨hs0, hs1⟩ ↦ ?_⟩
  · simp only [exampleSignal]; push_cast; linarith
  · have hs_nn : 0 ≤ s / (1 / 20 : ℝ) := by
      dsimp only [exampleSignal] at hs0
      exact div_nonneg (le_trans (by positivity) hs0) (by norm_num)
    have hs_le : (j : ℝ) ≤ s / (1 / 20 : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]; dsimp only [exampleSignal] at hs0; exact hs0
    have hs_lt : s / (1 / 20 : ℝ) < (j : ℝ) + 1 := by
      rw [div_lt_iff₀ (by norm_num)]; dsimp only [exampleSignal] at hs1; push_cast at hs1; linarith
    have hfl_s : Nat.floor (s / (1 / 20 : ℝ)) = j := (Nat.floor_eq_iff hs_nn).mpr ⟨hs_le, hs_lt⟩
    have hfl_j : Nat.floor ((exampleSignal.instants j) / (1 / 20 : ℝ)) = j := by
      dsimp only [exampleSignal]; rw [mul_div_cancel_right₀ _ (by norm_num), Nat.floor_natCast]
    ext
    change Nat.floor (s / (1 / 20 : ℝ)) % 2 =
        Nat.floor ((exampleSignal.instants j) / (1 / 20 : ℝ)) % 2
    rw [hfl_s, hfl_j]

private lemma exampleModeGraph_follower_isSymmetric (p : Fin 2) :
    (followerDigraph (exampleModeGraph p)).IsSymmetric := by
  intro i j hij
  rw [followerDigraph_adj] at hij ⊢
  fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [exampleModeGraph] at hij ⊢

/-- `exampleNetwork` has undirected follower graphs along `exampleSignal`. -/
theorem exampleNetwork_isUndirected : IsUndirectedFollowerGraph exampleNetwork exampleSignal := by
  rw [isUndirectedFollowerGraph_iff]
  intro t _
  exact exampleModeGraph_follower_isSymmetric (exampleSignal.mode t)

private lemma exampleSignal_mode_even (k : ℕ) :
    exampleSignal.mode (exampleSignal.instants (2 * k)) = 0 := by
  ext
  simp only [exampleSignal, Fin.val_mk, Fin.val_zero]
  rw [mul_div_cancel_right₀ _ (by norm_num), Nat.floor_natCast]
  omega

private lemma exampleSignal_mode_odd (k : ℕ) :
    exampleSignal.mode (exampleSignal.instants (2 * k + 1)) = 1 := by
  ext
  simp only [exampleSignal, Fin.val_mk, Fin.val_one]
  rw [mul_div_cancel_right₀ _ (by norm_num), Nat.floor_natCast]
  omega

/-- `exampleNetwork` is jointly connected along `exampleSignal` over `[2k, 2(k+1))` with joint
connectivity horizon `T_c = 1 / 10`. -/
theorem exampleNetwork_isJointlyConnected :
    IsJointlyConnectedSwitching exampleNetwork exampleSignal (fun k ↦ 2 * k) (1 / 10) := by
  rw [isJointlyConnectedSwitching_iff]
  refine ⟨by norm_num, strictMono_nat_of_lt_succ fun k ↦ by omega, rfl, fun k ↦ ?_, fun k i ↦ ?_⟩
  · simp only [exampleSignal]; push_cast; linarith
  · have hm0 := exampleSignal_mode_even k
    have hm1 := exampleSignal_mode_odd k
    let U := unionDigraph exampleNetwork exampleSignal (2 * k) (2 * (k + 1))
    have hadj0 : ∀ u v : Fin 9, (exampleModeGraph 0).Adj u v → U.Adj u v := fun u v h ↦
      (unionDigraph_adj _ _ _ _ u v).mpr ⟨2 * k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by
        simpa [exampleNetwork, hm0] using h⟩
    have hadj1 : ∀ u v : Fin 9, (exampleModeGraph 1).Adj u v → U.Adj u v := fun u v h ↦
      (unionDigraph_adj _ _ _ _ u v).mpr ⟨2 * k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
        simpa [exampleNetwork, hm1] using h⟩
    have h01 : U.Adj 0 1 := hadj1 0 1 (by simp [exampleModeGraph])
    have h12 : U.Adj 1 2 := hadj0 1 2 (by simp [exampleModeGraph])
    have h17 : U.Adj 1 7 := hadj0 1 7 (by simp [exampleModeGraph])
    have h75 : U.Adj 7 5 := hadj0 7 5 (by simp [exampleModeGraph])
    have h56 : U.Adj 5 6 := hadj0 5 6 (by simp [exampleModeGraph])
    have h78 : U.Adj 7 8 := hadj1 7 8 (by simp [exampleModeGraph])
    have h03 : U.Adj 0 3 := hadj0 0 3 (by simp [exampleModeGraph])
    have h34 : U.Adj 3 4 := hadj1 3 4 (by simp [exampleModeGraph])
    have r1 : Relation.ReflTransGen U.Adj 0 1 := Relation.ReflTransGen.single h01
    have r2 : Relation.ReflTransGen U.Adj 0 2 := r1.tail h12
    have r3 : Relation.ReflTransGen U.Adj 0 3 := Relation.ReflTransGen.single h03
    have r4 : Relation.ReflTransGen U.Adj 0 4 := r3.tail h34
    have r7 : Relation.ReflTransGen U.Adj 0 7 := r1.tail h17
    have r5 : Relation.ReflTransGen U.Adj 0 5 := r7.tail h75
    have r6 : Relation.ReflTransGen U.Adj 0 6 := r5.tail h56
    have r8 : Relation.ReflTransGen U.Adj 0 8 := r7.tail h78
    fin_cases i
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
    · exact r8

end SwitchingExample

/-! ### 3. Exact Kernel Projections, Contraction Constant `δ_max`, and Margin Verification -/

section ContractionVerification

private def s1Pred (i : Fin 8) : Bool := i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6

private def s2Pred (i : Fin 8) : Bool := i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7

/-- Explicit orthogonal projection `P_1 ∈ ℝ^{8×8}` onto `ker(H_1)` for mode `0`. -/
noncomputable def exampleP1 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j : Fin 8 ↦
    if (i = 3 ∧ j = 3) ∨ (i = 7 ∧ j = 7) then 1
    else if s1Pred i ∧ s1Pred j then 1 / 5 else 0

/-- Explicit orthogonal projection `P_2 ∈ ℝ^{8×8}` onto `ker(H_2)` for mode `1`. -/
noncomputable def exampleP2 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j : Fin 8 ↦
    if (i = 1 ∧ j = 1) ∨ (i = 5 ∧ j = 5) then 1
    else if s2Pred i ∧ s2Pred j then 1 / 5 else 0

private lemma isSymm_exampleP1 : exampleP1.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, exampleP1, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [s1Pred]

private lemma isSymm_exampleP2 : exampleP2.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, exampleP2, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [s2Pred]

private lemma exampleP1_mulVec_apply (x : Fin 8 → ℝ) :
    (exampleP1 *ᵥ x) 0 = (x 0 + x 1 + x 4 + x 5 + x 6) / 5 ∧
    (exampleP1 *ᵥ x) 1 = (x 0 + x 1 + x 4 + x 5 + x 6) / 5 ∧
    (exampleP1 *ᵥ x) 2 = 0 ∧
    (exampleP1 *ᵥ x) 3 = x 3 ∧
    (exampleP1 *ᵥ x) 4 = (x 0 + x 1 + x 4 + x 5 + x 6) / 5 ∧
    (exampleP1 *ᵥ x) 5 = (x 0 + x 1 + x 4 + x 5 + x 6) / 5 ∧
    (exampleP1 *ᵥ x) 6 = (x 0 + x 1 + x 4 + x 5 + x 6) / 5 ∧
    (exampleP1 *ᵥ x) 7 = x 7 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, exampleP1, Matrix.of_apply, s1Pred]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

private lemma exampleP2_mulVec_apply (x : Fin 8 → ℝ) :
    (exampleP2 *ᵥ x) 0 = 0 ∧
    (exampleP2 *ᵥ x) 1 = x 1 ∧
    (exampleP2 *ᵥ x) 2 = (x 2 + x 3 + x 4 + x 6 + x 7) / 5 ∧
    (exampleP2 *ᵥ x) 3 = (x 2 + x 3 + x 4 + x 6 + x 7) / 5 ∧
    (exampleP2 *ᵥ x) 4 = (x 2 + x 3 + x 4 + x 6 + x 7) / 5 ∧
    (exampleP2 *ᵥ x) 5 = x 5 ∧
    (exampleP2 *ᵥ x) 6 = (x 2 + x 3 + x 4 + x 6 + x 7) / 5 ∧
    (exampleP2 *ᵥ x) 7 = (x 2 + x 3 + x 4 + x 6 + x 7) / 5 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, exampleP2, Matrix.of_apply, s2Pred]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

private lemma exampleP1_mul_self : exampleP1 * exampleP1 = exampleP1 := by
  have hsingle (M : Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 8) :
      (M *ᵥ Pi.single j (1 : ℝ)) i = M i j := by
    rw [Matrix.mulVec_single_one]; rfl
  ext i j
  rw [← hsingle (exampleP1 * exampleP1) i j, ← hsingle exampleP1 i j, ← Matrix.mulVec_mulVec]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := exampleP1_mulVec_apply (exampleP1 *ᵥ Pi.single j 1)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := exampleP1_mulVec_apply (Pi.single j 1)
  have hc0 : (exampleP1 *ᵥ exampleP1 *ᵥ Pi.single j 1) 0 = (exampleP1 *ᵥ Pi.single j 1) 0 := by
    linarith
  have hc1 : (exampleP1 *ᵥ exampleP1 *ᵥ Pi.single j 1) 1 = (exampleP1 *ᵥ Pi.single j 1) 1 := by
    linarith
  have hc2 : (exampleP1 *ᵥ exampleP1 *ᵥ Pi.single j 1) 2 = (exampleP1 *ᵥ Pi.single j 1) 2 := by
    linarith
  have hc3 : (exampleP1 *ᵥ exampleP1 *ᵥ Pi.single j 1) 3 = (exampleP1 *ᵥ Pi.single j 1) 3 := by
    linarith
  have hc4 : (exampleP1 *ᵥ exampleP1 *ᵥ Pi.single j 1) 4 = (exampleP1 *ᵥ Pi.single j 1) 4 := by
    linarith
  have hc5 : (exampleP1 *ᵥ exampleP1 *ᵥ Pi.single j 1) 5 = (exampleP1 *ᵥ Pi.single j 1) 5 := by
    linarith
  have hc6 : (exampleP1 *ᵥ exampleP1 *ᵥ Pi.single j 1) 6 = (exampleP1 *ᵥ Pi.single j 1) 6 := by
    linarith
  have hc7 : (exampleP1 *ᵥ exampleP1 *ᵥ Pi.single j 1) 7 = (exampleP1 *ᵥ Pi.single j 1) 7 := by
    linarith
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hc4
  · exact hc5
  · exact hc6
  · exact hc7

private lemma exampleP2_mul_self : exampleP2 * exampleP2 = exampleP2 := by
  have hsingle (M : Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 8) :
      (M *ᵥ Pi.single j (1 : ℝ)) i = M i j := by
    rw [Matrix.mulVec_single_one]; rfl
  ext i j
  rw [← hsingle (exampleP2 * exampleP2) i j, ← hsingle exampleP2 i j, ← Matrix.mulVec_mulVec]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := exampleP2_mulVec_apply (exampleP2 *ᵥ Pi.single j 1)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := exampleP2_mulVec_apply (Pi.single j 1)
  have hc0 : (exampleP2 *ᵥ exampleP2 *ᵥ Pi.single j 1) 0 = (exampleP2 *ᵥ Pi.single j 1) 0 := by
    linarith
  have hc1 : (exampleP2 *ᵥ exampleP2 *ᵥ Pi.single j 1) 1 = (exampleP2 *ᵥ Pi.single j 1) 1 := by
    linarith
  have hc2 : (exampleP2 *ᵥ exampleP2 *ᵥ Pi.single j 1) 2 = (exampleP2 *ᵥ Pi.single j 1) 2 := by
    linarith
  have hc3 : (exampleP2 *ᵥ exampleP2 *ᵥ Pi.single j 1) 3 = (exampleP2 *ᵥ Pi.single j 1) 3 := by
    linarith
  have hc4 : (exampleP2 *ᵥ exampleP2 *ᵥ Pi.single j 1) 4 = (exampleP2 *ᵥ Pi.single j 1) 4 := by
    linarith
  have hc5 : (exampleP2 *ᵥ exampleP2 *ᵥ Pi.single j 1) 5 = (exampleP2 *ᵥ Pi.single j 1) 5 := by
    linarith
  have hc6 : (exampleP2 *ᵥ exampleP2 *ᵥ Pi.single j 1) 6 = (exampleP2 *ᵥ Pi.single j 1) 6 := by
    linarith
  have hc7 : (exampleP2 *ᵥ exampleP2 *ᵥ Pi.single j 1) 7 = (exampleP2 *ᵥ Pi.single j 1) 7 := by
    linarith
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hc4
  · exact hc5
  · exact hc6
  · exact hc7

private lemma exampleH0_mulVec_apply (x : Fin 8 → ℝ) :
    (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 0 = (x 0 - x 1) + (x 0 - x 6) ∧
    (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 1 = x 1 - x 0 ∧
    (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 2 = x 2 ∧
    (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 3 = 0 ∧
    (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 4 = (x 4 - x 5) + (x 4 - x 6) ∧
    (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 5 = x 5 - x 4 ∧
    (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 6 = (x 6 - x 0) + (x 6 - x 4) ∧
    (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 7 = 0 := by
  classical
  have heq : ∀ i : Fin 8, (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) i =
      (∑ j : Fin 8, adjEntry (exampleModeGraph 0) i.succ j.succ * (x i - x j)) +
        adjEntry (exampleModeGraph 0) i.succ 0 * x i :=
    leaderFollowerMatrix_mulVec_apply (exampleModeGraph 0) x
  have hadj : ∀ u v : Fin 9, adjEntry (exampleModeGraph 0) u v =
      if u ≠ v ∧ (exampleModeGraph 0).Adj v u then 1 else 0 := fun u v ↦ by
    by_cases h : u ≠ v ∧ (exampleModeGraph 0).Adj v u <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [heq]
    simp_rw [hadj]
    simp only [Fin.sum_univ_eight, exampleModeGraph]
    norm_num

private lemma exampleH1_mulVec_apply (x : Fin 8 → ℝ) :
    (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 0 = x 0 ∧
    (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 1 = 0 ∧
    (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 2 = (x 2 - x 3) + (x 2 - x 4) ∧
    (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 3 = x 3 - x 2 ∧
    (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 4 = (x 4 - x 2) + (x 4 - x 6) ∧
    (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 5 = 0 ∧
    (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 6 = (x 6 - x 4) + (x 6 - x 7) ∧
    (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 7 = x 7 - x 6 := by
  classical
  have heq : ∀ i : Fin 8, (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) i =
      (∑ j : Fin 8, adjEntry (exampleModeGraph 1) i.succ j.succ * (x i - x j)) +
        adjEntry (exampleModeGraph 1) i.succ 0 * x i :=
    leaderFollowerMatrix_mulVec_apply (exampleModeGraph 1) x
  have hadj : ∀ u v : Fin 9, adjEntry (exampleModeGraph 1) u v =
      if u ≠ v ∧ (exampleModeGraph 1).Adj v u then 1 else 0 := fun u v ↦ by
    by_cases h : u ≠ v ∧ (exampleModeGraph 1).Adj v u <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [heq]
    simp_rw [hadj]
    simp only [Fin.sum_univ_eight, exampleModeGraph]
    norm_num

/-- Exact kernel projection
`orthProjKer (leaderFollowerMatrix (exampleModeGraph 0)) _ = exampleP1`. -/
theorem orthProjKer_exampleModeGraph_zero
    (hH : (leaderFollowerMatrix (exampleModeGraph 0)).IsSymm) :
    orthProjKer (leaderFollowerMatrix (exampleModeGraph 0)) hH = exampleP1 := by
  refine orthProjKer_eq_of_isSymm_idemp_ker _ hH isSymm_exampleP1 exampleP1_mul_self fun x ↦ ?_
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := exampleP1_mulVec_apply x
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := exampleH0_mulVec_apply x
  constructor
  · intro hx
    have hx0 := congrFun hx 0; have hx1 := congrFun hx 1; have hx2 := congrFun hx 2
    have hx4 := congrFun hx 4; have hx5 := congrFun hx 5; have hx6 := congrFun hx 6
    ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7] <;> linarith
  · intro hx
    have hx0 : (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 0 = 0 := congrFun hx 0
    have hx1 : (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 1 = 0 := congrFun hx 1
    have hx2 : (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 2 = 0 := congrFun hx 2
    have hx4 : (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 4 = 0 := congrFun hx 4
    have hx5 : (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 5 = 0 := congrFun hx 5
    have hx6 : (leaderFollowerMatrix (exampleModeGraph 0) *ᵥ x) 6 = 0 := congrFun hx 6
    ext i; fin_cases i <;> simp [p0, p1, p2, p3, p4, p5, p6, p7] <;> linarith

/-- Exact kernel projection
`orthProjKer (leaderFollowerMatrix (exampleModeGraph 1)) _ = exampleP2`. -/
theorem orthProjKer_exampleModeGraph_one
    (hH : (leaderFollowerMatrix (exampleModeGraph 1)).IsSymm) :
    orthProjKer (leaderFollowerMatrix (exampleModeGraph 1)) hH = exampleP2 := by
  refine orthProjKer_eq_of_isSymm_idemp_ker _ hH isSymm_exampleP2 exampleP2_mul_self fun x ↦ ?_
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := exampleP2_mulVec_apply x
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := exampleH1_mulVec_apply x
  constructor
  · intro hx
    have hx0 := congrFun hx 0; have hx2 := congrFun hx 2; have hx3 := congrFun hx 3
    have hx4 := congrFun hx 4; have hx6 := congrFun hx 6; have hx7 := congrFun hx 7
    ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7] <;> linarith
  · intro hx
    have hx0 : (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 0 = 0 := congrFun hx 0
    have hx2 : (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 2 = 0 := congrFun hx 2
    have hx3 : (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 3 = 0 := congrFun hx 3
    have hx4 : (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 4 = 0 := congrFun hx 4
    have hx6 : (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 6 = 0 := congrFun hx 6
    have hx7 : (leaderFollowerMatrix (exampleModeGraph 1) *ᵥ x) 7 = 0 := congrFun hx 7
    ext i; fin_cases i <;> simp [p0, p1, p2, p3, p4, p5, p6, p7] <;> linarith

/-- Every epoch projection product of `(exampleNetwork, exampleSignal)` equals
`exampleP2 * exampleP1`. -/
theorem kernelProjProd_example_eq (k : ℕ) :
    kernelProjProd exampleNetwork exampleSignal exampleSignal_isPiecewiseConstant
      exampleNetwork_isUndirected (fun k ↦ 2 * k) k = exampleP2 * exampleP1 := by
  have hseq0 : kernelProjSeq exampleNetwork exampleSignal exampleSignal_isPiecewiseConstant
      exampleNetwork_isUndirected (2 * k) = exampleP1 := by
    rw [kernelProjSeq_def]
    have hG0 : exampleNetwork.graph (exampleSignal.mode (exampleSignal.instants (2 * k))) =
        exampleModeGraph 0 := by rw [exampleSignal_mode_even k]; rfl
    have hH0 : (leaderFollowerMatrix (exampleModeGraph 0)).IsSymm :=
      hG0 ▸ isSymm_leaderFollowerMatrix _ _ exampleSignal_isPiecewiseConstant
        exampleNetwork_isUndirected (2 * k)
    have hcongr : orthProjKer (leaderFollowerMatrix (exampleNetwork.graph
        (exampleSignal.mode (exampleSignal.instants (2 * k)))))
        (isSymm_leaderFollowerMatrix _ _ exampleSignal_isPiecewiseConstant
          exampleNetwork_isUndirected (2 * k)) =
        orthProjKer (leaderFollowerMatrix (exampleModeGraph 0)) hH0 := by
      congr 1; exact congrArg leaderFollowerMatrix hG0
    exact hcongr.trans (orthProjKer_exampleModeGraph_zero hH0)
  have hseq1 : kernelProjSeq exampleNetwork exampleSignal exampleSignal_isPiecewiseConstant
      exampleNetwork_isUndirected (2 * k + 1) = exampleP2 := by
    rw [kernelProjSeq_def]
    have hG1 : exampleNetwork.graph (exampleSignal.mode (exampleSignal.instants (2 * k + 1))) =
        exampleModeGraph 1 := by rw [exampleSignal_mode_odd k]; rfl
    have hH1 : (leaderFollowerMatrix (exampleModeGraph 1)).IsSymm :=
      hG1 ▸ isSymm_leaderFollowerMatrix _ _ exampleSignal_isPiecewiseConstant
        exampleNetwork_isUndirected (2 * k + 1)
    have hcongr : orthProjKer (leaderFollowerMatrix (exampleNetwork.graph
        (exampleSignal.mode (exampleSignal.instants (2 * k + 1)))))
        (isSymm_leaderFollowerMatrix _ _ exampleSignal_isPiecewiseConstant
          exampleNetwork_isUndirected (2 * k + 1)) =
        orthProjKer (leaderFollowerMatrix (exampleModeGraph 1)) hH1 := by
      congr 1; exact congrArg leaderFollowerMatrix hG1
    exact hcongr.trans (orthProjKer_exampleModeGraph_one hH1)
  rw [kernelProjProd_def, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
    leftProd_succ_right _ (by omega), leftProd_succ_right _ le_rfl,
    leftProd_of_le _ le_rfl, Matrix.mul_one, hseq1, hseq0]

/-- Exact contraction constant `δ_max = (√11 + 1) / 5 ≈ 0.8633` for Section VI. -/
noncomputable def exampleDelta : ℝ := (Real.sqrt 11 + 1) / 5

/-- Definitional unfolding of `exampleDelta`. -/
theorem exampleDelta_def : exampleDelta = (Real.sqrt 11 + 1) / 5 := by rfl

private lemma exampleP2_mul_exampleP1_norm_sq (y : Fin 8 → ℝ) :
    let c : ℝ := (y 0 + y 1 + y 4 + y 5 + y 6) / 5
    let s : ℝ := y 3 + y 7
    (((exampleP2 * exampleP1) *ᵥ y) ⬝ᵥ ((exampleP2 * exampleP1) *ᵥ y)) =
      2 * c ^ 2 + (s + 2 * c) ^ 2 / 5 := by
  intro c s
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := exampleP1_mulVec_apply y
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := exampleP2_mulVec_apply (exampleP1 *ᵥ y)
  simp only [dotProduct, Fin.sum_univ_eight]
  rw [q0, q1, q2, q3, q4, q5, q6, q7, p1, p2, p3, p4, p5, p6, p7]
  dsimp only [c, s]
  ring

private lemma exampleDelta_quad_identity (s c : ℝ) :
    (Real.sqrt 11 + 1) *
      (25 * (exampleDelta ^ 2 * (s ^ 2 / 2 + 5 * c ^ 2) - (2 * c ^ 2 + (s + 2 * c) ^ 2 / 5))) =
      ((Real.sqrt 11 + 1) * s - 10 * c) ^ 2 := by
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  dsimp only [exampleDelta]
  linear_combination ((Real.sqrt 11 + 1) * s ^ 2 / 2 + (5 * Real.sqrt 11 + 15) * c ^ 2) * h11

private lemma exampleDelta_quad_nonneg (s c : ℝ) :
    2 * c ^ 2 + (s + 2 * c) ^ 2 / 5 ≤ exampleDelta ^ 2 * (s ^ 2 / 2 + 5 * c ^ 2) := by
  have hpos : 0 < Real.sqrt 11 + 1 := by positivity
  have hid := exampleDelta_quad_identity s c
  have hnonneg : 0 ≤ 25 * (exampleDelta ^ 2 * (s ^ 2 / 2 + 5 * c ^ 2) -
      (2 * c ^ 2 + (s + 2 * c) ^ 2 / 5)) :=
    nonneg_of_mul_nonneg_right (hid.symm ▸ sq_nonneg _) hpos
  linarith

private lemma example_quad_le_norm_sq (y : Fin 8 → ℝ) :
    let c : ℝ := (y 0 + y 1 + y 4 + y 5 + y 6) / 5
    let s : ℝ := y 3 + y 7
    s ^ 2 / 2 + 5 * c ^ 2 ≤ ‖WithLp.toLp 2 y‖ ^ 2 := by
  intro c s
  have hnorm : ‖WithLp.toLp 2 y‖ ^ 2 =
      y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    simp [Real.norm_eq_abs]
  have hid : (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2) -
      (s ^ 2 / 2 + 5 * c ^ 2) =
      y 2 ^ 2 + (y 3 - y 7) ^ 2 / 2 +
        ((y 0 - c) ^ 2 + (y 1 - c) ^ 2 + (y 4 - c) ^ 2 + (y 5 - c) ^ 2 + (y 6 - c) ^ 2) := by
    dsimp only [c, s]; ring
  have hdiff : 0 ≤ (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 +
      y 7 ^ 2) - (s ^ 2 / 2 + 5 * c ^ 2) := by
    rw [hid]; positivity
  linarith [hnorm]

/-- Exact Euclidean operator norm `‖exampleP2 * exampleP1‖ = (Real.sqrt 11 + 1) / 5`. -/
theorem l2_opNorm_exampleP2_mul_exampleP1 :
    ‖exampleP2 * exampleP1‖ = exampleDelta := by
  have hDelta_nn : 0 ≤ exampleDelta := by dsimp only [exampleDelta]; positivity
  apply le_antisymm
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ hDelta_nn fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    set y : Fin 8 → ℝ := WithLp.ofLp x
    have hlhs : ‖Matrix.toEuclideanCLM (n := Fin 8) (𝕜 := ℝ) (exampleP2 * exampleP1) x‖ ^ 2 =
        (((exampleP2 * exampleP1) *ᵥ y) ⬝ᵥ ((exampleP2 * exampleP1) *ᵥ y)) := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖((exampleP2 * exampleP1) *ᵥ y) i‖ ^ 2 =
        ((exampleP2 * exampleP1) *ᵥ y) i * ((exampleP2 * exampleP1) *ᵥ y) i
      rw [Real.norm_eq_abs, sq_abs, sq]
    have hx_eq : ‖x‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := rfl
    rw [hlhs, hx_eq, exampleP2_mul_exampleP1_norm_sq y]
    exact (exampleDelta_quad_nonneg (y 3 + y 7) ((y 0 + y 1 + y 4 + y 5 + y 6) / 5)).trans
      (mul_le_mul_of_nonneg_left (example_quad_le_norm_sq y) (sq_nonneg _))
  · let c0 : ℝ := (Real.sqrt 11 + 1) / 2
    let y : Fin 8 → ℝ := fun i ↦ if i = 3 ∨ i = 7 then 5 / 2 else if i = 2 then 0 else c0
    let x : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 y
    have hy_c : (y 0 + y 1 + y 4 + y 5 + y 6) / 5 = c0 := by simp [y]; ring
    have hy_s : y 3 + y 7 = 5 := by simp [y]
    have hx_sq : ‖x‖ ^ 2 = 5 ^ 2 / 2 + 5 * c0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
      simp [x, y, Real.norm_eq_abs]; ring
    have hx_pos : 0 < ‖x‖ := by
      have hx_sq_pos : 0 < ‖x‖ ^ 2 := by rw [hx_sq]; positivity
      exact lt_of_le_of_ne (norm_nonneg x) fun h ↦ by
        rw [← h, zero_pow (by decide)] at hx_sq_pos; exact lt_irrefl 0 hx_sq_pos
    have hnorm_op : ‖Matrix.toEuclideanCLM (n := Fin 8) (𝕜 := ℝ) (exampleP2 * exampleP1) x‖ ^ 2 =
        (exampleDelta * ‖x‖) ^ 2 := by
      have hlhs : ‖Matrix.toEuclideanCLM (n := Fin 8) (𝕜 := ℝ) (exampleP2 * exampleP1) x‖ ^ 2 =
          (((exampleP2 * exampleP1) *ᵥ y) ⬝ᵥ ((exampleP2 * exampleP1) *ᵥ y)) := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖((exampleP2 * exampleP1) *ᵥ y) i‖ ^ 2 =
          ((exampleP2 * exampleP1) *ᵥ y) i * ((exampleP2 * exampleP1) *ᵥ y) i
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hlhs, exampleP2_mul_exampleP1_norm_sq y, hy_c, hy_s, mul_pow, hx_sq]
      have hid := exampleDelta_quad_identity 5 c0
      have hzero : ((Real.sqrt 11 + 1) * 5 - 10 * c0) ^ 2 = 0 := by dsimp only [c0]; ring
      rw [hzero] at hid
      have hfac := (mul_eq_zero.mp hid).resolve_left (by positivity : Real.sqrt 11 + 1 ≠ 0)
      linarith
    have hnorm_eq : ‖Matrix.toEuclideanCLM (n := Fin 8) (𝕜 := ℝ) (exampleP2 * exampleP1) x‖ =
        exampleDelta * ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_op
    have hbound := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin 8) (𝕜 := ℝ) (exampleP2 * exampleP1)) x
    rw [Matrix.l2_opNorm_toEuclideanCLM, hnorm_eq] at hbound
    exact le_of_mul_le_mul_right hbound hx_pos

private lemma exampleDelta_tight_bounds :
    exampleDelta ∈ Set.Ioo (8632 / 10000 : ℝ) (8634 / 10000) := by
  have hlo : (3316 / 1000 : ℝ) < Real.sqrt 11 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 11 < (3317 / 1000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp only [exampleDelta]
  constructor <;> linarith

/-- Exact least upper bound `δmax = exampleDelta` for the Section VI switching network and
enclosure `exampleDelta ∈ (0.863, 0.864)` (`≈ 0.863` reported in Section VI). -/
theorem example_deltaMax_mem :
    IsLUB (Set.range fun k : ℕ ↦ ‖kernelProjProd exampleNetwork exampleSignal
      exampleSignal_isPiecewiseConstant exampleNetwork_isUndirected (fun k ↦ 2 * k) k‖)
      exampleDelta ∧
    exampleDelta ∈ Set.Ioo (863 / 1000 : ℝ) (864 / 1000) := by
  have hrange : (Set.range fun k : ℕ ↦ ‖kernelProjProd exampleNetwork exampleSignal
      exampleSignal_isPiecewiseConstant exampleNetwork_isUndirected (fun k ↦ 2 * k) k‖) =
      {exampleDelta} := by
    ext y
    simp [kernelProjProd_example_eq, l2_opNorm_exampleP2_mul_exampleP1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrange]; exact isLUB_singleton
  · linarith [exampleDelta_tight_bounds.1]
  · linarith [exampleDelta_tight_bounds.2]

/-- Verification of `\eqref{eq-restriction-A}` for Section VI (`T_c = 1 / 10`):
`exampleA.spectralAbscissa < -Real.log exampleDelta / (1 / 10)` and
`-Real.log exampleDelta / (1 / 10) ∈ (1.46, 1.48)` (`≈ 1.47` reported in Section VI). -/
theorem example_instability_margin_bounds :
    exampleA.spectralAbscissa < -Real.log exampleDelta / (1 / 10) ∧
    -Real.log exampleDelta / (1 / 10) ∈ Set.Ioo (146 / 100 : ℝ) (148 / 100) := by
  have hDelta_pos : 0 < exampleDelta := by linarith [exampleDelta_tight_bounds.1]
  have hexp_lo : Real.exp (-148 / 1000 : ℝ) < exampleDelta := by
    have hstep : (8037 / 8000 : ℝ) ≤ Real.exp (148 / 32000 : ℝ) := by
      linarith [Real.add_one_le_exp (148 / 32000 : ℝ)]
    have hpow : (8037 / 8000 : ℝ) ^ 32 ≤ Real.exp (148 / 1000 : ℝ) := by
      calc (8037 / 8000 : ℝ) ^ 32
          ≤ (Real.exp (148 / 32000 : ℝ)) ^ 32 :=
            pow_le_pow_left₀ (by norm_num) hstep 32
        _ = Real.exp (↑32 * (148 / 32000 : ℝ)) := (Real.exp_nat_mul _ 32).symm
        _ = Real.exp (148 / 1000 : ℝ) := by ring_nf
    have hnum : (10000 / 8632 : ℝ) < (8037 / 8000 : ℝ) ^ 32 := by norm_num
    have hmul : Real.exp (-148 / 1000 : ℝ) < 8632 / 10000 := by
      have hinv : Real.exp (148 / 1000 : ℝ) * Real.exp (-148 / 1000 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h1 : (10000 / 8632 : ℝ) * Real.exp (-148 / 1000 : ℝ) < 1 := by
        calc (10000 / 8632 : ℝ) * Real.exp (-148 / 1000 : ℝ)
            < Real.exp (148 / 1000 : ℝ) * Real.exp (-148 / 1000 : ℝ) :=
              mul_lt_mul_of_pos_right (hnum.trans_le hpow) (Real.exp_pos _)
          _ = 1 := hinv
      linarith
    exact hmul.trans exampleDelta_tight_bounds.1
  have hexp_hi : exampleDelta < Real.exp (-146 / 1000 : ℝ) := by
    have hstep : (15927 / 16000 : ℝ) ≤ Real.exp (-146 / 32000 : ℝ) := by
      linarith [Real.add_one_le_exp (-146 / 32000 : ℝ)]
    have hpow : (15927 / 16000 : ℝ) ^ 32 ≤ Real.exp (-146 / 1000 : ℝ) := by
      calc (15927 / 16000 : ℝ) ^ 32
          ≤ (Real.exp (-146 / 32000 : ℝ)) ^ 32 :=
            pow_le_pow_left₀ (by norm_num) hstep 32
        _ = Real.exp (↑32 * (-146 / 32000 : ℝ)) := (Real.exp_nat_mul _ 32).symm
        _ = Real.exp (-146 / 1000 : ℝ) := by ring_nf
    have hnum : (8634 / 10000 : ℝ) < (15927 / 16000 : ℝ) ^ 32 := by norm_num
    exact exampleDelta_tight_bounds.2.trans (hnum.trans_le hpow)
  have hlog_lo : (-148 / 1000 : ℝ) < Real.log exampleDelta :=
    (Real.log_exp (-148 / 1000 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_lo)
  have hlog_hi : Real.log exampleDelta < (-146 / 1000 : ℝ) :=
    (Real.log_lt_log hDelta_pos hexp_hi).trans_eq (Real.log_exp _)
  have hmem : -Real.log exampleDelta / (1 / 10) ∈ Set.Ioo (146 / 100 : ℝ) (148 / 100) := by
    constructor <;> linarith
  refine ⟨?_, hmem⟩
  exact exampleA_spectrum_and_spectralAbscissa.2.2.2.trans (by linarith [hmem.1])

end ContractionVerification

/-! ### 4. Solvability of Problem 1 and Problem 2 for the Section VI Example -/

section SolvabilityVerification

/-- Section VI consensus conclusion: Problem 1 (`IsSolvableConsensusProblem`) is solvable for
`(exampleA, exampleB)` over `(exampleNetwork, exampleSignal)`. -/
theorem example_consensus_solvable :
    IsSolvableConsensusProblem exampleNetwork exampleSignal exampleA exampleB :=
  theorem_1_leader_following_consensus_sharp (by decide) (by decide)
    exampleNetwork exampleSignal exampleSignal_isPiecewiseConstant
    exampleNetwork_isUndirected exampleNetwork_isJointlyConnected
    exampleA exampleB example_isControllable
    example_deltaMax_mem.1 (Or.inr example_instability_margin_bounds.1)

/-- Section VI observer conclusion: Problem 2 (`IsSolvableObserverProblem`) is solvable for
`(exampleA, exampleC)` over `(exampleNetwork, exampleSignal)`. -/
theorem example_observer_solvable :
    IsSolvableObserverProblem exampleNetwork exampleSignal exampleA exampleC :=
  theorem_2_distributed_observer_sharp (by decide) (by decide)
    exampleNetwork exampleSignal exampleSignal_isPiecewiseConstant
    exampleNetwork_isUndirected exampleNetwork_isJointlyConnected
    example_isObservable example_deltaMax_mem.1 (Or.inr example_instability_margin_bounds.1)

end SolvabilityVerification

end Papers.arxiv_2602_07975
