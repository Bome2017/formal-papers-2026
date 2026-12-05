module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.AccessibleInformation
public import Papers.arxiv_2606_14698.CutoffDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shared Quantum Pyramid Definitions, Reductions, and Lagrange Multiplier Lemmas

Shared geometric, entropic, and quantum-measurement definitions for equiangular equiprobable
quantum pyramids from `arXiv:2606.14698v1` (*Resolving the Edge of a Quantum Pyramid* by Alvan
Arulandu), together with Lemma 2.1, Lemma 2.2, and Lemma 3.3, formalized under
standard Lean axioms.

## Source correspondence
- `main.tex`: lines 49–288 (pyramid states, Table 1, POVMs).
- `obtuse.tex`: Lemmas 2.1–2.2 (`lines 6–31`).
- `flat.tex`: Lemma 3.3 (`lines 48–60`).

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Matrix Real Set
open scoped ComplexOrder InnerProductSpace Topology

/-! ### Part 1: Coordinate Sums, Entropies, Canonical Sets, and Model Vectors -/

/-- Complex coordinate sum $S(z) = \sum_{j=1}^m z_j$ on `EuclideanSpace ℂ (Fin m)`. -/
def complexCoordSum {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) : ℂ := ∑ j : Fin m, z.ofLp j
theorem complexCoordSum_def {m : ℕ} :
    complexCoordSum (m := m) = fun z ↦ ∑ j : Fin m, z.ofLp j := by rfl
@[simp] theorem complexCoordSum_eq {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    complexCoordSum z = ∑ j : Fin m, z.ofLp j := by rfl

/-- Real coordinate sum $S(x) = \sum_{j=1}^m x_j$ on `EuclideanSpace ℝ (Fin m)`. -/
def realCoordSum {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ j : Fin m, x.ofLp j
theorem realCoordSum_def {m : ℕ} : realCoordSum (m := m) = fun x ↦ ∑ j : Fin m, x.ofLp j := by rfl
@[simp] theorem realCoordSum_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    realCoordSum x = ∑ j : Fin m, x.ofLp j := by rfl
theorem realCoordSum_zero {m : ℕ} :
    realCoordSum (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp
theorem realCoordSum_neg {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    realCoordSum (-x) = -realCoordSum x := by simp [Finset.sum_neg_distrib]
theorem realCoordSum_add {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    realCoordSum (x + y) = realCoordSum x + realCoordSum y := by simp [Finset.sum_add_distrib]
theorem realCoordSum_smul {m : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    realCoordSum (c • x) = c * realCoordSum x := by simp [Finset.mul_sum]

/-- Natural-logarithm Shannon entropy $-\sum_j t_j \ln t_j$ of `t : Fin m → ℝ`. -/
def probEntropy {m : ℕ} (t : Fin m → ℝ) : ℝ := ∑ j : Fin m, Real.negMulLog (t j)
theorem probEntropy_def {m : ℕ} :
    probEntropy (m := m) = fun t ↦ ∑ j : Fin m, Real.negMulLog (t j) := by rfl
@[simp] theorem probEntropy_eq {m : ℕ} (t : Fin m → ℝ) :
    probEntropy t = ∑ j : Fin m, Real.negMulLog (t j) := by rfl

/-- Base-2 Shannon entropy $-\sum_j t_j \log_2 t_j$ of `t : Fin m → ℝ`. -/
def probEntropyLog2 {m : ℕ} (t : Fin m → ℝ) : ℝ := probEntropy t / Real.log 2
theorem probEntropyLog2_def {m : ℕ} :
    probEntropyLog2 (m := m) = fun t ↦ probEntropy t / Real.log 2 := by rfl
theorem probEntropyLog2_eq_div {m : ℕ} (t : Fin m → ℝ) :
    probEntropyLog2 t = probEntropy t / Real.log 2 := by rfl
@[simp] theorem probEntropyLog2_eq_sum {m : ℕ} (t : Fin m → ℝ) :
    probEntropyLog2 t = -∑ j : Fin m, t j * Real.logb 2 (t j) := by
  simp only [probEntropyLog2_def, probEntropy_eq, Real.negMulLog, Real.logb, neg_mul,
    Finset.sum_neg_distrib, neg_div, Finset.sum_div]
  exact congr_arg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Base-2 squared-coordinate entropy $-\sum_j |z_j|^2 \log_2 |z_j|^2$ on `ℂ^m`. -/
def complexCoordEntropyLog2 {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) : ℝ :=
  -∑ j : Fin m, ‖z.ofLp j‖ ^ 2 * Real.logb 2 (‖z.ofLp j‖ ^ 2)
theorem complexCoordEntropyLog2_def {m : ℕ} : complexCoordEntropyLog2 (m := m) =
    fun z ↦ -∑ j : Fin m, ‖z.ofLp j‖ ^ 2 * Real.logb 2 (‖z.ofLp j‖ ^ 2) := by rfl
@[simp] theorem complexCoordEntropyLog2_eq {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    complexCoordEntropyLog2 z =
      -∑ j : Fin m, ‖z.ofLp j‖ ^ 2 * Real.logb 2 (‖z.ofLp j‖ ^ 2) := by rfl
theorem complexCoordEntropyLog2_eq_probEntropyLog2 {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    complexCoordEntropyLog2 z = probEntropyLog2 (fun j ↦ ‖z.ofLp j‖ ^ 2) := by simp

/-- Natural-log squared-coordinate entropy $-\sum_j x_j^2 \ln x_j^2$ on `ℝ^m`. -/
def realCoordEntropy {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -∑ j : Fin m, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2)
theorem realCoordEntropy_def {m : ℕ} : realCoordEntropy (m := m) =
    fun x ↦ -∑ j : Fin m, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2) := by rfl
@[simp] theorem realCoordEntropy_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    realCoordEntropy x = -∑ j : Fin m, (x.ofLp j) ^ 2 * Real.log ((x.ofLp j) ^ 2) := by rfl
theorem realCoordEntropy_neg {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    realCoordEntropy (-x) = realCoordEntropy x := by simp
theorem realCoordEntropy_eq_probEntropy {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    realCoordEntropy x = probEntropy (fun j ↦ (x.ofLp j) ^ 2) := by
  simp [Real.negMulLog, Finset.sum_neg_distrib]

/-- Zero-sum unit sphere $\mathcal{F}_d = \{x \in \mathbb{R}^d : \|x\|_2 = 1, \sum_j x_j = 0\}$. -/
def flatSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ = 1 ∧ realCoordSum x = 0}
theorem flatSphere_def (d : ℕ) : flatSphere d = {x | ‖x‖ = 1 ∧ realCoordSum x = 0} := by rfl
@[simp] theorem mem_flatSphere_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ flatSphere d ↔ ‖x‖ = 1 ∧ realCoordSum x = 0 := by rfl

/-- Coordinate $2\alpha$-power sum $\|x\|_{2\alpha}^{2\alpha} = \sum_{j=1}^d |x_j|^{2\alpha}$. -/
def lpPow (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ j : Fin d, |x.ofLp j| ^ (2 * α)
theorem lpPow_def (α : ℝ) {d : ℕ} :
    lpPow α (d := d) = fun x ↦ ∑ j : Fin d, |x.ofLp j| ^ (2 * α) := by rfl
@[simp] theorem lpPow_eq (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpPow α x = ∑ j : Fin d, |x.ofLp j| ^ (2 * α) := by rfl
theorem lpPow_neg (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpPow α (-x) = lpPow α x := by simp
theorem lpPow_eq_piLp_norm_rpow {α : ℝ} (hα : 0 < α) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpPow α x = ‖WithLp.toLp (ENNReal.ofReal (2 * α)) x.ofLp‖ ^ (2 * α) := by
  have hp : (ENNReal.ofReal (2 * α)).toReal = 2 * α := ENNReal.toReal_ofReal (by linarith)
  rw [PiLp.norm_eq_sum (by rw [hp]; linarith), hp, ← Real.rpow_mul
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel (by linarith), Real.rpow_one]
  simp [Real.norm_eq_abs]

/-- Optimal zero-sum $\ell^{2\alpha}$ constant $M(d, \alpha)$ in Theorem 1.5 (`main.tex:224`). -/
def flatOptConst (d : ℕ) (α : ℝ) : ℝ :=
  if α ≤ 1 / 2 then 2 ^ (1 - α)
  else if (d : ℝ) ≤ cutoffDim α then 2 ^ (1 - α) else flatAsymBranch d α
theorem flatOptConst_def : flatOptConst = fun (d : ℕ) (α : ℝ) ↦ if α ≤ 1 / 2 then 2 ^ (1 - α)
    else if (d : ℝ) ≤ cutoffDim α then 2 ^ (1 - α) else flatAsymBranch d α := by rfl
theorem flatOptConst_eq (d : ℕ) (α : ℝ) : flatOptConst d α = if α ≤ 1 / 2 then 2 ^ (1 - α)
    else if (d : ℝ) ≤ cutoffDim α then 2 ^ (1 - α) else flatAsymBranch d α := by rfl
@[simp] theorem flatOptConst_two (α : ℝ) : flatOptConst 2 α = 2 ^ (1 - α) := by
  rw [flatOptConst_eq]; split_ifs <;> simp
theorem flatOptConst_of_le_half {d : ℕ} {α : ℝ} (hα : α ≤ 1 / 2) :
    flatOptConst d α = 2 ^ (1 - α) := by rw [flatOptConst_eq]; simp only [hα, ↓reduceIte]
theorem flatOptConst_of_le_cutoffDim {d : ℕ} {α : ℝ} (hd : (d : ℝ) ≤ cutoffDim α) :
    flatOptConst d α = 2 ^ (1 - α) := by rw [flatOptConst_eq]; split_ifs <;> rfl
theorem flatOptConst_of_ge_cutoffDim {d : ℕ} {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1)
    (hd : cutoffDim α ≤ (d : ℝ)) : flatOptConst d α = flatAsymBranch d α := by
  rw [flatOptConst_eq]; split_ifs with _ hle
  · linarith
  · rw [le_antisymm hle hd, flatAsymBranch_cutoffDim (by linarith) hα1]
  · rfl
theorem flatOptConst_eq_min {d : ℕ} {α : ℝ} (hd : 2 ≤ d) (hα0 : 0 < α) (hα1 : α < 1) :
    flatOptConst d α = min (2 ^ (1 - α)) (flatAsymBranch d α) := by
  rw [flatOptConst_eq]; split_ifs with hle hdc
  · exact (min_eq_left (two_rpow_le_flatAsymBranch_of_le_half hα0 hle (by exact_mod_cast hd))).symm
  · rw [min_two_rpow_eq_ite (not_le.1 hle) hα1 (by exact_mod_cast hd)]; simp [hdc]
  · rw [min_two_rpow_eq_ite (not_le.1 hle) hα1 (by exact_mod_cast hd)]; simp [hdc]
theorem flatOptConst_eq_max {d : ℕ} {α : ℝ} (hd : 2 ≤ d) (hα1 : 1 < α) :
    flatOptConst d α = max (2 ^ (1 - α)) (flatAsymBranch d α) := by
  have hnot : ¬(α ≤ 1 / 2) := by linarith
  rw [flatOptConst_eq, max_two_rpow_eq_ite hα1 (by exact_mod_cast hd)]
  simp only [hnot, ↓reduceIte]

/-- Equivalence of real vectors up to coordinate permutation and global sign `±1`. -/
def IsUpToPermNeg {m : ℕ} (x v : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ j, x.ofLp j = s * v.ofLp (σ j)
theorem isUpToPermNeg_def {m : ℕ} (x v : EuclideanSpace ℝ (Fin m)) : IsUpToPermNeg x v ↔
    ∃ (σ : Equiv.Perm (Fin m)) (s : ℝ),
      (s = 1 ∨ s = -1) ∧ ∀ j, x.ofLp j = s * v.ofLp (σ j) := by rfl
@[simp] theorem isUpToPermNeg_iff {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)} : IsUpToPermNeg x v ↔
    ∃ (σ : Equiv.Perm (Fin m)) (s : ℝ),
      (s = 1 ∨ s = -1) ∧ ∀ j, x.ofLp j = s * v.ofLp (σ j) := by rfl
theorem IsUpToPermNeg.refl {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : IsUpToPermNeg x x := by
  exact ⟨Equiv.refl _, 1, Or.inl rfl, fun _ ↦ (one_mul _).symm⟩
theorem IsUpToPermNeg.symm {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)} (h : IsUpToPermNeg x v) :
    IsUpToPermNeg v x := by
  obtain ⟨σ, s, hs, hxv⟩ := h
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨σ.symm, s, hs, fun j ↦ ?_⟩
  have hj := hxv (σ.symm j); rw [Equiv.apply_symm_apply] at hj
  linear_combination -s * hj - v.ofLp j * hs2
theorem IsUpToPermNeg.trans {m : ℕ} {x y z : EuclideanSpace ℝ (Fin m)}
    (hxy : IsUpToPermNeg x y) (hyz : IsUpToPermNeg y z) : IsUpToPermNeg x z := by
  obtain ⟨σ₁, s₁, hs₁, h1⟩ := hxy; obtain ⟨σ₂, s₂, hs₂, h2⟩ := hyz
  refine ⟨σ₁.trans σ₂, s₁ * s₂, by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp,
    fun j ↦ by simp only [Equiv.trans_apply, h1, h2]; ring⟩

private lemma sum_abs_of_isUpToPermNeg {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)}
    (h : IsUpToPermNeg x v) (F : ℝ → ℝ) : (∑ j, F |x.ofLp j|) = ∑ j, F |v.ofLp j| := by
  obtain ⟨σ, s, hs, hxv⟩ := h
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Equiv.sum_comp σ fun j ↦ F |v.ofLp j|)
  rw [hxv j, abs_mul, habs, one_mul]

theorem IsUpToPermNeg.norm_eq {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)} (h : IsUpToPermNeg x v) :
    ‖x‖ = ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs]
  exact congr_arg Real.sqrt (sum_abs_of_isUpToPermNeg h (· ^ 2))
theorem IsUpToPermNeg.sq_realCoordSum_eq {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)}
    (h : IsUpToPermNeg x v) : (realCoordSum x) ^ 2 = (realCoordSum v) ^ 2 := by
  obtain ⟨σ, s, hs, hxv⟩ := h
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsum : realCoordSum x = s * realCoordSum v := by
    simp only [realCoordSum_eq, hxv, ← Finset.mul_sum]; rw [Equiv.sum_comp σ (fun j ↦ v.ofLp j)]
  rw [hsum]; linear_combination (realCoordSum v) ^ 2 * hs2
theorem IsUpToPermNeg.realCoordEntropy_eq {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)}
    (h : IsUpToPermNeg x v) : realCoordEntropy x = realCoordEntropy v := by
  have hs := congr_arg Neg.neg (sum_abs_of_isUpToPermNeg h fun u ↦ u ^ 2 * Real.log (u ^ 2))
  simpa only [Papers.arxiv_2606_14698.realCoordEntropy_eq, sq_abs] using hs
theorem IsUpToPermNeg.lpPow_eq (α : ℝ) {d : ℕ} {x v : EuclideanSpace ℝ (Fin d)}
    (h : IsUpToPermNeg x v) : lpPow α x = lpPow α v :=
  sum_abs_of_isUpToPermNeg h (· ^ (2 * α))

/-- Equivalence of `z : ℂ^m` to `v : ℝ^m` up to permutation and unit global phase `ω ∈ ℂ`. -/
def IsUpToPermPhase {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)) (ω : ℂ), ‖ω‖ = 1 ∧ ∀ j, z.ofLp j = ω * (v.ofLp (σ j) : ℂ)
theorem isUpToPermPhase_def {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    IsUpToPermPhase z v ↔ ∃ (σ : Equiv.Perm (Fin m)) (ω : ℂ),
      ‖ω‖ = 1 ∧ ∀ j, z.ofLp j = ω * (v.ofLp (σ j) : ℂ) := by rfl
@[simp] theorem isUpToPermPhase_iff {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} : IsUpToPermPhase z v ↔ ∃ (σ : Equiv.Perm (Fin m)) (ω : ℂ),
      ‖ω‖ = 1 ∧ ∀ j, z.ofLp j = ω * (v.ofLp (σ j) : ℂ) := by rfl
theorem IsUpToPermPhase.of_isUpToPermNeg {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    {x v : EuclideanSpace ℝ (Fin m)} (hz : IsUpToPermPhase z x) (hx : IsUpToPermNeg x v) :
    IsUpToPermPhase z v := by
  obtain ⟨σ₁, ω, hω, hz1⟩ := hz; obtain ⟨σ₂, s, hs, hx2⟩ := hx
  refine ⟨σ₁.trans σ₂, ω * (s : ℂ), by rcases hs with rfl | rfl <;> simp [hω], fun j ↦ ?_⟩
  simp only [Equiv.trans_apply, hz1, hx2]; push_cast; ring

private lemma sum_norm_of_isUpToPermPhase {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} (h : IsUpToPermPhase z v) (F : ℝ → ℝ) :
    (∑ j, F ‖z.ofLp j‖) = ∑ j, F ‖v.ofLp j‖ := by
  obtain ⟨σ, ω, hω, hzv⟩ := h
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Equiv.sum_comp σ fun j ↦ F ‖v.ofLp j‖)
  rw [hzv j, norm_mul, hω, one_mul, Complex.norm_real]

theorem IsUpToPermPhase.norm_eq {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} (h : IsUpToPermPhase z v) : ‖z‖ = ‖v‖ := by
  simp only [EuclideanSpace.norm_eq]
  exact congr_arg Real.sqrt (sum_norm_of_isUpToPermPhase h (· ^ 2))
theorem IsUpToPermPhase.norm_complexCoordSum_sq_eq {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} (h : IsUpToPermPhase z v) :
    ‖complexCoordSum z‖ ^ 2 = (realCoordSum v) ^ 2 := by
  obtain ⟨σ, ω, hω, hzv⟩ := h
  have hsum : complexCoordSum z = ω * (realCoordSum v : ℂ) := by
    simp only [complexCoordSum_eq, realCoordSum_eq, hzv, ← Finset.mul_sum, Complex.ofReal_sum]
    rw [Equiv.sum_comp σ (fun j ↦ (v.ofLp j : ℂ))]
  rw [hsum, norm_mul, hω, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem IsUpToPermPhase.complexCoordEntropyLog2_eq {m : ℕ} {z : EuclideanSpace ℂ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} (h : IsUpToPermPhase z v) :
    complexCoordEntropyLog2 z = realCoordEntropy v / Real.log 2 := by
  have hs := congr_arg Neg.neg (sum_norm_of_isUpToPermPhase h fun u ↦ u ^ 2 * Real.logb 2 (u ^ 2))
  simpa only [Papers.arxiv_2606_14698.complexCoordEntropyLog2_eq, realCoordEntropy_eq,
    Real.logb, neg_div, Finset.sum_div, mul_div_assoc, Real.norm_eq_abs, sq_abs] using hs

/-- Off-axis squared-coordinate parameter $q = (1 - p) / (m - 1)$ (`main.tex:102`). -/
def qParam (m : ℕ) (p : ℝ) : ℝ := (1 - p) / ((m : ℝ) - 1)
theorem qParam_def : qParam = fun (m : ℕ) (p : ℝ) ↦ (1 - p) / ((m : ℝ) - 1) := by rfl
@[simp] theorem qParam_eq (m : ℕ) (p : ℝ) : qParam m p = (1 - p) / ((m : ℝ) - 1) := by rfl

/-- Canonical pair-difference saturation vector $(2^{-1/2}, -2^{-1/2}, 0, \dots, 0)$. -/
def pairDiffVec (d : ℕ) (_hd : 2 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    if j.1 = 0 then (Real.sqrt 2)⁻¹ else if j.1 = 1 then -(Real.sqrt 2)⁻¹ else 0
theorem pairDiffVec_def (d : ℕ) (hd : 2 ≤ d) : pairDiffVec d hd = WithLp.toLp 2 fun j : Fin d ↦
    if j.1 = 0 then (Real.sqrt 2)⁻¹ else if j.1 = 1 then -(Real.sqrt 2)⁻¹ else 0 := by rfl
@[simp] theorem pairDiffVec_apply (d : ℕ) (hd : 2 ≤ d) (j : Fin d) : (pairDiffVec d hd).ofLp j =
    if j.1 = 0 then (Real.sqrt 2)⁻¹ else if j.1 = 1 then -(Real.sqrt 2)⁻¹ else 0 := by rfl

private lemma sum_pairDiff_support {d : ℕ} (hd : 2 ≤ d) (F : ℝ → ℝ) (h0 : F 0 = 0) :
    (∑ j : Fin d, F ((pairDiffVec d hd).ofLp j)) = F (Real.sqrt 2)⁻¹ + F (-(Real.sqrt 2)⁻¹) := by
  let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i1⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, F ((pairDiffVec d hd).ofLp x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hx1 : x.1 ≠ 1 := fun h ↦ (Finset.mem_erase.1 hx).1 (Fin.ext h)
      have hx0 : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1 (Fin.ext h)
      simp [hx0, hx1, h0]
  rw [hrest, add_zero]; simp [i0, i1]

theorem realCoordSum_pairDiffVec (d : ℕ) (hd : 2 ≤ d) : realCoordSum (pairDiffVec d hd) = 0 := by
  rw [realCoordSum_eq, sum_pairDiff_support hd (fun t ↦ t) rfl]; simp
theorem norm_pairDiffVec (d : ℕ) (hd : 2 ≤ d) : ‖pairDiffVec d hd‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sum_pairDiff_support hd (fun t ↦ ‖t‖ ^ 2) (by simp)]
  simp only [Real.norm_eq_abs, sq_abs, neg_sq, inv_pow]; norm_num
theorem pairDiffVec_mem_flatSphere (d : ℕ) (hd : 2 ≤ d) : pairDiffVec d hd ∈ flatSphere d := by
  exact ⟨norm_pairDiffVec d hd, realCoordSum_pairDiffVec d hd⟩
theorem lpPow_pairDiffVec {α : ℝ} (hα : α ≠ 0) (d : ℕ) (hd : 2 ≤ d) :
    lpPow α (pairDiffVec d hd) = 2 ^ (1 - α) := by
  rw [lpPow_eq, sum_pairDiff_support hd (fun t ↦ |t| ^ (2 * α))
    (by simp [Real.zero_rpow (mul_ne_zero two_ne_zero hα)]), abs_neg,
    abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)), Real.sqrt_eq_rpow,
    ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two,
    show -(1 / 2 : ℝ) * (2 * α) = -α by ring, ← two_mul]
  nth_rw 1 [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]
theorem realCoordEntropy_pairDiffVec (d : ℕ) (hd : 2 ≤ d) :
    realCoordEntropy (pairDiffVec d hd) = Real.log 2 := by
  rw [realCoordEntropy_eq, sum_pairDiff_support hd (fun t ↦ t ^ 2 * Real.log (t ^ 2)) (by simp),
    neg_sq, show ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ by simp [inv_pow], Real.log_inv]; ring

/-- Canonical obtuse saturation vector $(-\sqrt{q}, \dots, -\sqrt{q}, \sqrt{p})$. -/
def obtuseModelVec (m : ℕ) (_hm : 2 ≤ m) (p : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ if j.1 = m - 1 then Real.sqrt p else -Real.sqrt (qParam m p)
theorem obtuseModelVec_def (m : ℕ) (hm : 2 ≤ m) (p : ℝ) : obtuseModelVec m hm p =
    WithLp.toLp 2 fun j : Fin m ↦ if j.1 = m - 1 then Real.sqrt p else -Real.sqrt (qParam m p) := by
  rfl
@[simp] theorem obtuseModelVec_apply (m : ℕ) (hm : 2 ≤ m) (p : ℝ) (j : Fin m) :
    (obtuseModelVec m hm p).ofLp j =
      if j.1 = m - 1 then Real.sqrt p else -Real.sqrt (qParam m p) := by rfl

private lemma sum_single_const {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n) (a b : ℝ) (f : Fin n → ℝ)
    (hi₀ : f i₀ = a) (hrest : ∀ i, i ≠ i₀ → f i = b) :
    (∑ i : Fin n, f i) = a + ((n : ℝ) - 1) * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀,
    Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.mem_erase.1 hi).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn, Nat.cast_one]

private lemma flat_ab_identities {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) - 1) * (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹ = Real.sqrt (((d : ℝ) - 1) / d) ∧
      Real.sqrt (((d : ℝ) - 1) / d) ^ 2 +
        ((d : ℝ) - 1) * (-(Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹) ^ 2 = 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [inv_eq_one_div, Real.sqrt_div hd1.le, Real.sqrt_mul hd0.le]
    field_simp [(Real.sqrt_pos.2 hd0).ne', (Real.sqrt_pos.2 hd1).ne']
    exact (Real.sq_sqrt hd1.le).symm
  · rw [neg_sq, inv_pow, Real.sq_sqrt (div_nonneg hd1.le hd0.le),
      Real.sq_sqrt (mul_nonneg hd0.le hd1.le)]; field_simp [hd0.ne', hd1.ne']; ring

theorem norm_obtuseModelVec (m : ℕ) (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖obtuseModelVec m hm p‖ = 1 := by
  have hm1 : 0 < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  rw [EuclideanSpace.norm_eq, sum_single_const (by omega) ⟨m - 1, by omega⟩ (Real.sqrt p ^ 2)
    ((-Real.sqrt (qParam m p)) ^ 2) (fun j ↦ ‖(obtuseModelVec m hm p).ofLp j‖ ^ 2)
    (by simp only [obtuseModelVec_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs])
    (fun j hj ↦ by simp only [obtuseModelVec_apply, show j.1 ≠ m - 1 from fun h ↦ hj (Fin.ext h),
      ↓reduceIte, Real.norm_eq_abs, sq_abs]),
    neg_sq, qParam_eq, Real.sq_sqrt hp0, Real.sq_sqrt (div_nonneg (by linarith) hm1.le),
    mul_div_cancel₀ _ hm1.ne', add_sub_cancel, Real.sqrt_one]
theorem realCoordSum_obtuseModelVec (m : ℕ) (hm : 2 ≤ m) (p : ℝ) :
    realCoordSum (obtuseModelVec m hm p) =
      Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p) := by
  rw [realCoordSum_eq, sum_single_const (by omega) ⟨m - 1, by omega⟩ (Real.sqrt p)
    (-Real.sqrt (qParam m p)) (fun j ↦ (obtuseModelVec m hm p).ofLp j) (by simp)
    (fun j hj ↦ by simp [show j.1 ≠ m - 1 from fun h ↦ hj (Fin.ext h)])]; ring

/-- Canonical flat asymmetric saturation vector
$(((d - 1)/d)^{1/2}, -(d(d - 1))^{-1/2}, \dots, -(d(d - 1))^{-1/2}) \in \mathbb{R}^d$. -/
def flatAsymVec (d : ℕ) (_hd : 2 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    if j.1 = 0 then Real.sqrt (((d : ℝ) - 1) / d) else -(Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹
theorem flatAsymVec_def (d : ℕ) (hd : 2 ≤ d) : flatAsymVec d hd = WithLp.toLp 2 fun j : Fin d ↦
    if j.1 = 0 then Real.sqrt (((d : ℝ) - 1) / d)
    else -(Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹ := by rfl
@[simp] theorem flatAsymVec_apply (d : ℕ) (hd : 2 ≤ d) (j : Fin d) : (flatAsymVec d hd).ofLp j =
    if j.1 = 0 then Real.sqrt (((d : ℝ) - 1) / d)
    else -(Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹ := by rfl
theorem flatAsymVec_mem_flatSphere (d : ℕ) (hd : 2 ≤ d) : flatAsymVec d hd ∈ flatSphere d := by
  obtain ⟨hsum, hsq⟩ := flat_ab_identities hd
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, sum_single_const (by omega) ⟨0, by omega⟩
      (Real.sqrt (((d : ℝ) - 1) / d) ^ 2) ((-(Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹) ^ 2)
      (fun j ↦ ‖(flatAsymVec d hd).ofLp j‖ ^ 2)
      (by simp only [flatAsymVec_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs])
      (fun j hj ↦ by simp only [flatAsymVec_apply, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h),
        ↓reduceIte, Real.norm_eq_abs, sq_abs]), hsq, Real.sqrt_one]
  · rw [realCoordSum_eq, sum_single_const (by omega) ⟨0, by omega⟩ (Real.sqrt (((d : ℝ) - 1) / d))
      (-(Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹) (fun j ↦ (flatAsymVec d hd).ofLp j)
      (by simp only [flatAsymVec_apply, ↓reduceIte])
      (fun j hj ↦ by simp only [flatAsymVec_apply, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h),
        ↓reduceIte])]; linarith
theorem lpPow_flatAsymVec {α : ℝ} (d : ℕ) (hd : 2 ≤ d) :
    lpPow α (flatAsymVec d hd) = flatAsymBranch d α := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [lpPow_eq, sum_single_const (by omega) ⟨0, by omega⟩
    (|Real.sqrt (((d : ℝ) - 1) / d)| ^ (2 * α))
    (|-(Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹| ^ (2 * α))
    (fun j ↦ |(flatAsymVec d hd).ofLp j| ^ (2 * α)) (by simp only [flatAsymVec_apply, ↓reduceIte])
    (fun j hj ↦ by simp only [flatAsymVec_apply, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h),
      ↓reduceIte]), flatAsymBranch_eq]
  have h1 : |Real.sqrt (((d : ℝ) - 1) / d)| ^ (2 * α) = (((d : ℝ) - 1) / d) ^ α := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (div_nonneg hd1.le hd0.le)]; congr 1; ring
  have h2 : |-(Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹| ^ (2 * α) =
      ((d : ℝ) * ((d : ℝ) - 1)) ^ (-α) := by
    rw [abs_neg, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), Real.sqrt_eq_rpow,
      ← Real.rpow_neg (mul_nonneg hd0.le hd1.le),
      ← Real.rpow_mul (mul_nonneg hd0.le hd1.le)]; congr 1; ring
  have h3 : ((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (-α) = ((d : ℝ) - 1) ^ (1 - α) := by
    have := Real.rpow_add hd1 1 (-α); rw [Real.rpow_one, ← sub_eq_add_neg] at this; exact this.symm
  rw [h1, h2, Real.div_rpow hd1.le hd0.le, Real.mul_rpow hd0.le hd1.le, div_eq_mul_inv,
    ← Real.rpow_neg hd0.le]
  linear_combination (d : ℝ) ^ (-α) * h3

/-! ### Part 2: Quantum Pyramid States, Table 1 Regimes, Parameters, and POVMs -/

/-- Standard computational basis vector $\ket{e_j}$ in `EuclideanSpace ℂ (Fin m)`. -/
def stdBasisVec (m : ℕ) (j : Fin m) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ if i = j then 1 else 0
theorem stdBasisVec_def (m : ℕ) (j : Fin m) :
    stdBasisVec m j = WithLp.toLp 2 fun i : Fin m ↦ if i = j then 1 else 0 := by rfl
@[simp] theorem stdBasisVec_apply (m : ℕ) (j i : Fin m) :
    (stdBasisVec m j).ofLp i = if i = j then 1 else 0 := by rfl

/-- Symmetric pyramid axis vector $\ket{e_0} = m^{-1/2} \sum_{j=1}^m \ket{e_j}$. -/
def pyramidAxisVec (m : ℕ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun _ : Fin m ↦ (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ)
theorem pyramidAxisVec_def (m : ℕ) :
    pyramidAxisVec m = WithLp.toLp 2 fun _ : Fin m ↦ (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) := by rfl
@[simp] theorem pyramidAxisVec_apply (m : ℕ) (i : Fin m) :
    (pyramidAxisVec m).ofLp i = (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) := by rfl
theorem norm_pyramidAxisVec {m : ℕ} (hm : 1 ≤ m) : ‖pyramidAxisVec m‖ = 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [EuclideanSpace.norm_eq]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hm0.le,
    mul_inv_cancel₀ hm0.ne']

/-- Pyramid pure state $\ket{\psi_j}$ in the $(r_0, r_1)$ parameterization (`main.tex:50`). -/
def pyramidStateR (m : ℕ) (r₀ r₁ : ℝ) (j : Fin m) : EuclideanSpace ℂ (Fin m) :=
  (Real.sqrt ((m : ℝ) * r₁) : ℂ) • stdBasisVec m j +
    ((Real.sqrt r₀ - Real.sqrt r₁ : ℝ) : ℂ) • pyramidAxisVec m
theorem pyramidStateR_def (m : ℕ) (r₀ r₁ : ℝ) (j : Fin m) :
    pyramidStateR m r₀ r₁ j = (Real.sqrt ((m : ℝ) * r₁) : ℂ) • stdBasisVec m j +
      ((Real.sqrt r₀ - Real.sqrt r₁ : ℝ) : ℂ) • pyramidAxisVec m := by rfl
@[simp] theorem pyramidStateR_apply (m : ℕ) (r₀ r₁ : ℝ) (j i : Fin m) :
    (pyramidStateR m r₀ r₁ j).ofLp i =
      (Real.sqrt ((m : ℝ) * r₁) : ℂ) * (if i = j then 1 else 0) +
        ((Real.sqrt r₀ - Real.sqrt r₁ : ℝ) : ℂ) * (((Real.sqrt m : ℝ)⁻¹ : ℝ) : ℂ) := by
  simp [pyramidStateR_def]

/-- Pyramid pure state $\ket{\psi_j} = a\ket{e_j} + b\sum_{i \neq j} \ket{e_i}$ (`main.tex:54`). -/
def pyramidStateAB (m : ℕ) (a b : ℝ) (j : Fin m) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ if i = j then (a : ℂ) else (b : ℂ)
theorem pyramidStateAB_def (m : ℕ) (a b : ℝ) (j : Fin m) :
    pyramidStateAB m a b j = WithLp.toLp 2 fun i : Fin m ↦ if i = j then (a : ℂ) else (b : ℂ) := by
  rfl
@[simp] theorem pyramidStateAB_apply (m : ℕ) (a b : ℝ) (j i : Fin m) :
    (pyramidStateAB m a b j).ofLp i = if i = j then (a : ℂ) else (b : ℂ) := by rfl
theorem pyramidStateR_eq_pyramidStateAB {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hba : b ≤ a)
    (hab0 : 0 ≤ a + ((m : ℝ) - 1) * b) (j : Fin m) :
    pyramidStateR m ((a + ((m : ℝ) - 1) * b) ^ 2 / m) ((a - b) ^ 2 / m) j =
      pyramidStateAB m a b j := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmr1 : Real.sqrt ((m : ℝ) * ((a - b) ^ 2 / m)) = a - b := by
    rw [mul_div_cancel₀ _ hm0.ne', Real.sqrt_sq (sub_nonneg.2 hba)]
  have hdiff : (Real.sqrt ((a + ((m : ℝ) - 1) * b) ^ 2 / m) -
      Real.sqrt ((a - b) ^ 2 / m)) * (Real.sqrt m)⁻¹ = b := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hab0,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sub_nonneg.2 hba)]
    field_simp [(Real.sqrt_pos.2 hm0).ne']; linear_combination -b * Real.sq_sqrt hm0.le
  ext i; simp only [pyramidStateR_apply, pyramidStateAB_apply, hmr1, ← Complex.ofReal_mul, hdiff]
  by_cases hij : i = j <;> simp [hij]
theorem pyramid_r01_sum_eq {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    (a + ((m : ℝ) - 1) * b) ^ 2 / m + ((m : ℝ) - 1) * ((a - b) ^ 2 / m) =
      a ^ 2 + ((m : ℝ) - 1) * b ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp [hm0]; ring
theorem norm_pyramidStateAB {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) (j : Fin m) :
    ‖pyramidStateAB m a b j‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sum_single_const hm j (a ^ 2) (b ^ 2)
    (fun i ↦ ‖(pyramidStateAB m a b j).ofLp i‖ ^ 2)
    (by simp [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    (fun i hi ↦ by simp [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs]), hab, Real.sqrt_one]

/-- Edge cosine $\xi = \braket{\psi_j}{\psi_k} = 2ab + (m - 2)b^2$ (`main.tex:57`, Table 1). -/
def pyramidEdgeCosine (m : ℕ) (a b : ℝ) : ℝ := 2 * a * b + ((m : ℝ) - 2) * b ^ 2
theorem pyramidEdgeCosine_def :
    pyramidEdgeCosine = fun (m : ℕ) (a b : ℝ) ↦ 2 * a * b + ((m : ℝ) - 2) * b ^ 2 := by rfl
@[simp] theorem pyramidEdgeCosine_eq (m : ℕ) (a b : ℝ) :
    pyramidEdgeCosine m a b = 2 * a * b + ((m : ℝ) - 2) * b ^ 2 := by rfl
theorem inner_pyramidStateAB_of_ne {m : ℕ} (a b : ℝ) {j k : Fin m} (hjk : j ≠ k) :
    ⟪pyramidStateAB m a b j, pyramidStateAB m a b k⟫_ℂ = (pyramidEdgeCosine m a b : ℂ) := by
  have hm2 : 2 ≤ m := by
    by_contra hlt; exact hjk ((Fin.subsingleton_iff_le_one.2 (by omega)).elim j k)
  rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩),
    Finset.sum_congr rfl fun i hi ↦ show
      ⟪(pyramidStateAB m a b j).ofLp i, (pyramidStateAB m a b k).ofLp i⟫_ℂ = ((b ^ 2 : ℝ) : ℂ) by
        simp only [pyramidStateAB_apply, (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1,
          (Finset.mem_erase.1 hi).1, ↓reduceIte, RCLike.inner_apply, Complex.conj_ofReal]
        push_cast; ring,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, nsmul_eq_mul]
  have hsub : ((m - 1 - 1 : ℕ) : ℂ) = (m : ℂ) - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub hm2]; norm_num
  simp only [pyramidStateAB_apply, ↓reduceIte, hjk, hjk.symm, RCLike.inner_apply,
    Complex.conj_ofReal, pyramidEdgeCosine_eq]; push_cast; rw [hsub]; ring

/-- Degenerate `ort` pyramid regime ($a = b = m^{-1/2}$, $\xi = 1$) in Table 1 (`main.tex:65`). -/
def IsOrtPyramid (m : ℕ) (a b : ℝ) : Prop := 1 ≤ m ∧ a = (Real.sqrt m)⁻¹ ∧ b = (Real.sqrt m)⁻¹
theorem isOrtPyramid_def (m : ℕ) (a b : ℝ) :
    IsOrtPyramid m a b ↔ 1 ≤ m ∧ a = (Real.sqrt m)⁻¹ ∧ b = (Real.sqrt m)⁻¹ := by rfl
@[simp] theorem isOrtPyramid_iff {m : ℕ} {a b : ℝ} :
    IsOrtPyramid m a b ↔ 1 ≤ m ∧ a = (Real.sqrt m)⁻¹ ∧ b = (Real.sqrt m)⁻¹ := by rfl

/-- Orthogonal pyramid regime ($a = 1$, $b = 0$, $\xi = 0$) in Table 1 (`main.tex:71`). -/
def IsOrthogonalPyramid (m : ℕ) (a b : ℝ) : Prop := 1 ≤ m ∧ a = 1 ∧ b = 0
theorem isOrthogonalPyramid_def (m : ℕ) (a b : ℝ) :
    IsOrthogonalPyramid m a b ↔ 1 ≤ m ∧ a = 1 ∧ b = 0 := by rfl
@[simp] theorem isOrthogonalPyramid_iff {m : ℕ} {a b : ℝ} :
    IsOrthogonalPyramid m a b ↔ 1 ≤ m ∧ a = 1 ∧ b = 0 := by rfl

/-- Acute pyramid regime ($0 < b < m^{-1/2} < a < 1$) in Table 1 (`main.tex:78`). -/
def IsAcutePyramid (m : ℕ) (a b : ℝ) : Prop :=
  2 ≤ m ∧ a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 ∧
    (Real.sqrt m)⁻¹ < a ∧ a < 1 ∧ 0 < b ∧ b < (Real.sqrt m)⁻¹
theorem isAcutePyramid_def (m : ℕ) (a b : ℝ) : IsAcutePyramid m a b ↔ 2 ≤ m ∧
    a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 ∧ (Real.sqrt m)⁻¹ < a ∧ a < 1 ∧ 0 < b ∧
      b < (Real.sqrt m)⁻¹ := by rfl
@[simp] theorem isAcutePyramid_iff {m : ℕ} {a b : ℝ} : IsAcutePyramid m a b ↔ 2 ≤ m ∧
    a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 ∧ (Real.sqrt m)⁻¹ < a ∧ a < 1 ∧ 0 < b ∧
      b < (Real.sqrt m)⁻¹ := by rfl

/-- Obtuse pyramid regime ($-(m(m-1))^{-1/2} < b < 0$, $\sqrt{(m-1)/m} < a < 1$) in Table 1. -/
def IsObtusePyramid (m : ℕ) (a b : ℝ) : Prop :=
  2 ≤ m ∧ a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 ∧ Real.sqrt (((m : ℝ) - 1) / m) < a ∧ a < 1 ∧
    -(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹ < b ∧ b < 0
theorem isObtusePyramid_def (m : ℕ) (a b : ℝ) : IsObtusePyramid m a b ↔ 2 ≤ m ∧
    a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 ∧ Real.sqrt (((m : ℝ) - 1) / m) < a ∧ a < 1 ∧
      -(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹ < b ∧ b < 0 := by rfl
@[simp] theorem isObtusePyramid_iff {m : ℕ} {a b : ℝ} : IsObtusePyramid m a b ↔ 2 ≤ m ∧
    a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 ∧ Real.sqrt (((m : ℝ) - 1) / m) < a ∧ a < 1 ∧
      -(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹ < b ∧ b < 0 := by rfl

/-- Flat pyramid regime ($a = \sqrt{(m-1)/m}$, $b = -(m(m-1))^{-1/2}$) in Table 1. -/
def IsFlatPyramid (m : ℕ) (a b : ℝ) : Prop :=
  2 ≤ m ∧ a = Real.sqrt (((m : ℝ) - 1) / m) ∧ b = -(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹
theorem isFlatPyramid_def (m : ℕ) (a b : ℝ) : IsFlatPyramid m a b ↔ 2 ≤ m ∧
    a = Real.sqrt (((m : ℝ) - 1) / m) ∧ b = -(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹ := by rfl
@[simp] theorem isFlatPyramid_iff {m : ℕ} {a b : ℝ} : IsFlatPyramid m a b ↔ 2 ≤ m ∧
    a = Real.sqrt (((m : ℝ) - 1) / m) ∧ b = -(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹ := by rfl

private lemma one_add_mul_edgeCosine {m : ℕ} {a b : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) :
    1 + ((m : ℝ) - 1) * pyramidEdgeCosine m a b = (a + ((m : ℝ) - 1) * b) ^ 2 := by
  rw [pyramidEdgeCosine_eq]; linear_combination -hab

theorem IsOrtPyramid.edgeCosine_eq {m : ℕ} {a b : ℝ} (h : IsOrtPyramid m a b) :
    pyramidEdgeCosine m a b = 1 := by
  obtain ⟨hm, rfl, rfl⟩ := h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : ((Real.sqrt m)⁻¹) ^ 2 = (m : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hm0.le]
  rw [pyramidEdgeCosine_eq, show 2 * (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ = 2 * ((Real.sqrt m)⁻¹) ^ 2
    by ring, hsq]; field_simp [hm0.ne']; ring
theorem IsOrthogonalPyramid.edgeCosine_eq {m : ℕ} {a b : ℝ} (h : IsOrthogonalPyramid m a b) :
    pyramidEdgeCosine m a b = 0 := by obtain ⟨_, rfl, rfl⟩ := h; simp
theorem IsAcutePyramid.edgeCosine_mem_Ioo {m : ℕ} {a b : ℝ} (h : IsAcutePyramid m a b) :
    pyramidEdgeCosine m a b ∈ Ioo 0 1 := by
  obtain ⟨hm, hab, ha_gt, _, hb0, hb_lt⟩ := h
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha0 : 0 < a := (inv_pos.2 (Real.sqrt_pos.2 (by linarith))).trans ha_gt
  have h1 : 1 - pyramidEdgeCosine m a b = (a - b) ^ 2 := by
    rw [pyramidEdgeCosine_eq]; linear_combination -hab
  exact ⟨by rw [pyramidEdgeCosine_eq]; nlinarith,
    by linarith [sq_pos_of_pos (sub_pos.2 (hb_lt.trans ha_gt))]⟩
theorem IsObtusePyramid.edgeCosine_mem_Ioo {m : ℕ} {a b : ℝ} (h : IsObtusePyramid m a b) :
    pyramidEdgeCosine m a b ∈ Ioo (-(((m : ℝ) - 1)⁻¹)) 0 := by
  obtain ⟨hm, hab, ha_gt, _, hb_gt, hb0⟩ := h
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  obtain ⟨hsm1, _⟩ := flat_ab_identities hm
  refine ⟨?_, ?_⟩
  · have hid : ((m : ℝ) - 1) * (pyramidEdgeCosine m a b + ((m : ℝ) - 1)⁻¹) =
        (a + ((m : ℝ) - 1) * b) ^ 2 := by
      rw [mul_add, mul_inv_cancel₀ hm1.ne']; linarith [one_add_mul_edgeCosine hab]
    exact neg_lt_iff_pos_add.2 ((mul_pos_iff_of_pos_left hm1).1
      (hid ▸ sq_pos_of_pos (by linarith [mul_lt_mul_of_pos_left hb_gt hm1])))
  · have hstep : 0 < 2 * Real.sqrt (((m : ℝ) - 1) / m) -
        ((m : ℝ) - 2) * (Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹ :=
      (mul_pos_iff_of_pos_left hm1).1 (by
        rw [show ((m : ℝ) - 1) * (2 * Real.sqrt (((m : ℝ) - 1) / m) -
            ((m : ℝ) - 2) * (Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹) =
            (m : ℝ) * Real.sqrt (((m : ℝ) - 1) / m) by linear_combination -((m : ℝ) - 2) * hsm1]
        exact mul_pos hm0 (Real.sqrt_pos.2 (div_pos hm1 hm0)))
    have := mul_le_mul_of_nonneg_left hb_gt.le (by linarith : 0 ≤ (m : ℝ) - 2)
    rw [pyramidEdgeCosine_eq, show 2 * a * b + ((m : ℝ) - 2) * b ^ 2 =
      b * (2 * a + ((m : ℝ) - 2) * b) by ring]
    exact mul_neg_of_neg_of_pos hb0 (by linarith)
theorem IsFlatPyramid.norm_sq_eq_one {m : ℕ} {a b : ℝ} (h : IsFlatPyramid m a b) :
    a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 := by
  obtain ⟨hm, rfl, rfl⟩ := h; exact (flat_ab_identities hm).2
theorem IsFlatPyramid.edgeCosine_eq {m : ℕ} {a b : ℝ} (h : IsFlatPyramid m a b) :
    pyramidEdgeCosine m a b = -(((m : ℝ) - 1)⁻¹) := by
  have hid := one_add_mul_edgeCosine h.norm_sq_eq_one
  obtain ⟨hm, rfl, rfl⟩ := h
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  obtain ⟨hsm1, _⟩ := flat_ab_identities hm
  rw [show Real.sqrt (((m : ℝ) - 1) / m) +
    ((m : ℝ) - 1) * (-(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹) = 0 by linarith,
    zero_pow two_ne_zero] at hid
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 (show ((m : ℝ) - 1) *
    (pyramidEdgeCosine m (Real.sqrt (((m : ℝ) - 1) / m))
      (-(Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)))⁻¹) + ((m : ℝ) - 1)⁻¹) = 0 by
    rw [mul_add, mul_inv_cancel₀ hm1.ne']; linarith)).resolve_left hm1.ne')

/-- Equiprobable prior $\pi_j = 1/m$ on `Fin m` (`main.tex:57`). -/
def pyramidPrior (m : ℕ) : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
theorem pyramidPrior_def (m : ℕ) : pyramidPrior m = fun _ ↦ (m : ℝ)⁻¹ := by rfl
@[simp] theorem pyramidPrior_apply (m : ℕ) (j : Fin m) : pyramidPrior m j = (m : ℝ)⁻¹ := by rfl

/-- Quantum pyramid density-matrix ensemble $\{\ketbra{\psi_j}\}_{j \in [m]}$ (`main.tex:57`). -/
def pyramidEnsemble (m : ℕ) (a b : ℝ) : Fin m → Matrix (Fin m) (Fin m) ℂ :=
  fun j ↦ Matrix.ketBra (pyramidStateAB m a b j)
theorem pyramidEnsemble_def (m : ℕ) (a b : ℝ) :
    pyramidEnsemble m a b = fun j ↦ Matrix.ketBra (pyramidStateAB m a b j) := by rfl
@[simp] theorem pyramidEnsemble_apply (m : ℕ) (a b : ℝ) (j : Fin m) :
    pyramidEnsemble m a b j = Matrix.ketBra (pyramidStateAB m a b j) := by rfl
theorem isQuantumEnsemble_pyramidEnsemble {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1) :
    Matrix.IsQuantumEnsemble (pyramidPrior m) (pyramidEnsemble m a b) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  simpa [pyramidPrior_def, pyramidEnsemble_def] using
    Matrix.isQuantumEnsemble_uniform_pure fun j ↦ norm_pyramidStateAB hm hab j

/-- Acute entropy-inequality coefficient $\mu_0(p)$ (`main.tex:113`). -/
def acuteMu0 (m : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (p * qParam m p) * (Real.logb 2 p - Real.logb 2 (qParam m p)) /
    ((Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
      (Real.sqrt p - Real.sqrt (qParam m p)))
theorem acuteMu0_def : acuteMu0 = fun (m : ℕ) (p : ℝ) ↦
    Real.sqrt (p * qParam m p) * (Real.logb 2 p - Real.logb 2 (qParam m p)) /
      ((Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
        (Real.sqrt p - Real.sqrt (qParam m p))) := by rfl
@[simp] theorem acuteMu0_eq (m : ℕ) (p : ℝ) : acuteMu0 m p =
    Real.sqrt (p * qParam m p) * (Real.logb 2 p - Real.logb 2 (qParam m p)) /
      ((Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
        (Real.sqrt p - Real.sqrt (qParam m p))) := by rfl

/-- Acute entropy-inequality coefficient $\mu_1(p)$ (`main.tex:114`). -/
def acuteMu1 (m : ℕ) (p : ℝ) : ℝ :=
  (Real.sqrt p * Real.logb 2 p - Real.sqrt (qParam m p) * Real.logb 2 (qParam m p)) /
    (Real.sqrt p - Real.sqrt (qParam m p))
theorem acuteMu1_def : acuteMu1 = fun (m : ℕ) (p : ℝ) ↦
    (Real.sqrt p * Real.logb 2 p - Real.sqrt (qParam m p) * Real.logb 2 (qParam m p)) /
      (Real.sqrt p - Real.sqrt (qParam m p)) := by rfl
@[simp] theorem acuteMu1_eq (m : ℕ) (p : ℝ) : acuteMu1 m p =
    (Real.sqrt p * Real.logb 2 p - Real.sqrt (qParam m p) * Real.logb 2 (qParam m p)) /
      (Real.sqrt p - Real.sqrt (qParam m p)) := by rfl

/-- Square-root measurement mutual information $I_{\mathrm{SRM}}$ (`main.tex:148`). -/
def srmInfo (m : ℕ) (p : ℝ) : ℝ :=
  Real.logb 2 m + p * Real.logb 2 p + ((m : ℝ) - 1) * qParam m p * Real.logb 2 (qParam m p)
theorem srmInfo_def : srmInfo = fun (m : ℕ) (p : ℝ) ↦ Real.logb 2 m + p * Real.logb 2 p +
    ((m : ℝ) - 1) * qParam m p * Real.logb 2 (qParam m p) := by rfl
@[simp] theorem srmInfo_eq (m : ℕ) (p : ℝ) : srmInfo m p = Real.logb 2 m + p * Real.logb 2 p +
    ((m : ℝ) - 1) * qParam m p * Real.logb 2 (qParam m p) := by rfl

/-- Optimal measurement parameter $t^*_A(m, p)$ in the acute regime (`main.tex:134-137`). -/
def acuteOptParam (m : ℕ) (p : ℝ) : ℝ :=
  if ((m : ℝ) - 1) / m ≤ p then 1
  else (2 * ((m : ℝ) - 1) / ((m : ℝ) - 2)) * ((Real.sqrt p - Real.sqrt (qParam m p)) /
    (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)))
theorem acuteOptParam_def : acuteOptParam = fun (m : ℕ) (p : ℝ) ↦
    if ((m : ℝ) - 1) / m ≤ p then 1
    else (2 * ((m : ℝ) - 1) / ((m : ℝ) - 2)) * ((Real.sqrt p - Real.sqrt (qParam m p)) /
      (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p))) := by rfl
theorem acuteOptParam_eq (m : ℕ) (p : ℝ) : acuteOptParam m p =
    if ((m : ℝ) - 1) / m ≤ p then 1
    else (2 * ((m : ℝ) - 1) / ((m : ℝ) - 2)) * ((Real.sqrt p - Real.sqrt (qParam m p)) /
      (Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p))) := by rfl

/-- Obtuse entropy-inequality coefficient $\tilde{\mu}_0(p)$ (`main.tex:169`). -/
def obtuseMu0 (m : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (p * qParam m p) * (Real.logb 2 p - Real.logb 2 (qParam m p)) /
    ((-Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
      (Real.sqrt p + Real.sqrt (qParam m p)))
theorem obtuseMu0_def : obtuseMu0 = fun (m : ℕ) (p : ℝ) ↦
    Real.sqrt (p * qParam m p) * (Real.logb 2 p - Real.logb 2 (qParam m p)) /
      ((-Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
        (Real.sqrt p + Real.sqrt (qParam m p))) := by rfl
@[simp] theorem obtuseMu0_eq (m : ℕ) (p : ℝ) : obtuseMu0 m p =
    Real.sqrt (p * qParam m p) * (Real.logb 2 p - Real.logb 2 (qParam m p)) /
      ((-Real.sqrt p + ((m : ℝ) - 1) * Real.sqrt (qParam m p)) *
        (Real.sqrt p + Real.sqrt (qParam m p))) := by rfl

/-- Obtuse entropy-inequality coefficient $\tilde{\mu}_1(p)$ (`main.tex:170`). -/
def obtuseMu1 (m : ℕ) (p : ℝ) : ℝ :=
  (Real.sqrt p * Real.logb 2 p + Real.sqrt (qParam m p) * Real.logb 2 (qParam m p)) /
    (Real.sqrt p + Real.sqrt (qParam m p))
theorem obtuseMu1_def : obtuseMu1 = fun (m : ℕ) (p : ℝ) ↦
    (Real.sqrt p * Real.logb 2 p + Real.sqrt (qParam m p) * Real.logb 2 (qParam m p)) /
      (Real.sqrt p + Real.sqrt (qParam m p)) := by rfl
@[simp] theorem obtuseMu1_eq (m : ℕ) (p : ℝ) : obtuseMu1 m p =
    (Real.sqrt p * Real.logb 2 p + Real.sqrt (qParam m p) * Real.logb 2 (qParam m p)) /
      (Real.sqrt p + Real.sqrt (qParam m p)) := by rfl

/-- Natural-log obtuse coefficient $\tilde{\nu}_0(p) = -\tilde{\mu}_0(p) \ln 2$. -/
def obtuseNu0 (m : ℕ) (p : ℝ) : ℝ := -obtuseMu0 m p * Real.log 2
theorem obtuseNu0_def : obtuseNu0 = fun m p ↦ -obtuseMu0 m p * Real.log 2 := by rfl
@[simp] theorem obtuseNu0_eq (m : ℕ) (p : ℝ) : obtuseNu0 m p = -obtuseMu0 m p * Real.log 2 := by rfl

/-- Natural-log obtuse coefficient $\tilde{\nu}_1(p) = -\tilde{\mu}_1(p) \ln 2$. -/
def obtuseNu1 (m : ℕ) (p : ℝ) : ℝ := -obtuseMu1 m p * Real.log 2
theorem obtuseNu1_def : obtuseNu1 = fun m p ↦ -obtuseMu1 m p * Real.log 2 := by rfl
@[simp] theorem obtuseNu1_eq (m : ℕ) (p : ℝ) : obtuseNu1 m p = -obtuseMu1 m p * Real.log 2 := by rfl

/-- Natural-log obtuse objective $f_{\nu_0}(x) = -\sum_j x_j^2 \ln x_j^2 + \nu_0 S(x)^2$. -/
def obtuseObj (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  realCoordEntropy x + ν₀ * (realCoordSum x) ^ 2
theorem obtuseObj_def (ν₀ : ℝ) {m : ℕ} :
    obtuseObj ν₀ (m := m) = fun x ↦ realCoordEntropy x + ν₀ * (realCoordSum x) ^ 2 := by rfl
@[simp] theorem obtuseObj_eq (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    obtuseObj ν₀ x = realCoordEntropy x + ν₀ * (realCoordSum x) ^ 2 := by rfl
theorem obtuseObj_neg (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    obtuseObj ν₀ (-x) = obtuseObj ν₀ x := by simp
theorem IsUpToPermNeg.obtuseObj_eq (ν₀ : ℝ) {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)}
    (h : IsUpToPermNeg x v) : obtuseObj ν₀ x = obtuseObj ν₀ v := by
  rw [Papers.arxiv_2606_14698.obtuseObj_eq, Papers.arxiv_2606_14698.obtuseObj_eq,
    h.realCoordEntropy_eq, h.sq_realCoordSum_eq]

/-- Measurement vectors $\ket{\tilde{e}_0}, \ket{\tilde{e}_k}$ (`main.tex:129-130`). -/
def acutePOVMVec (m : ℕ) (t : ℝ) : Option (Fin m) → EuclideanSpace ℂ (Fin m)
  | none => (Real.sqrt (1 - t ^ 2) : ℂ) • pyramidAxisVec m
  | some k => stdBasisVec m k + (((t - 1) / Real.sqrt m : ℝ) : ℂ) • pyramidAxisVec m
theorem acutePOVMVec_def (m : ℕ) (t : ℝ) : acutePOVMVec m t = fun
    | none => (Real.sqrt (1 - t ^ 2) : ℂ) • pyramidAxisVec m
    | some k => stdBasisVec m k + (((t - 1) / Real.sqrt m : ℝ) : ℂ) • pyramidAxisVec m := by rfl
@[simp] theorem acutePOVMVec_none (m : ℕ) (t : ℝ) :
    acutePOVMVec m t none = (Real.sqrt (1 - t ^ 2) : ℂ) • pyramidAxisVec m := by rfl
@[simp] theorem acutePOVMVec_some (m : ℕ) (t : ℝ) (k : Fin m) : acutePOVMVec m t (some k) =
    stdBasisVec m k + (((t - 1) / Real.sqrt m : ℝ) : ℂ) • pyramidAxisVec m := by rfl

/-- Rank-one acute POVM family $\mathcal{M}_A(t)$ (`main.tex:127-131`). -/
def acutePOVM (m : ℕ) (t : ℝ) : Option (Fin m) → Matrix (Fin m) (Fin m) ℂ :=
  fun o ↦ Matrix.ketBra (acutePOVMVec m t o)
theorem acutePOVM_def (m : ℕ) (t : ℝ) :
    acutePOVM m t = fun o ↦ Matrix.ketBra (acutePOVMVec m t o) := by rfl
@[simp] theorem acutePOVM_apply (m : ℕ) (t : ℝ) (o : Option (Fin m)) :
    acutePOVM m t o = Matrix.ketBra (acutePOVMVec m t o) := by rfl

/-- Pair-difference state $\ket{ij} = 2^{-1/2}(\ket{e_i} - \ket{e_j})$ (`main.tex:193`). -/
def pairDiffState (m : ℕ) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) : EuclideanSpace ℂ (Fin m) :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (stdBasisVec m p.1.1 - stdBasisVec m p.1.2)
theorem pairDiffState_def (m : ℕ) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) : pairDiffState m p =
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (stdBasisVec m p.1.1 - stdBasisVec m p.1.2) := by rfl
@[simp] theorem pairDiffState_apply (m : ℕ) (p : {ij : Fin m × Fin m // ij.1 < ij.2})
    (k : Fin m) : (pairDiffState m p).ofLp k = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
      ((if k = p.1.1 then 1 else 0) - (if k = p.1.2 then 1 else 0)) := by simp [pairDiffState_def]

/-- Obtuse observable family $\mathcal{M}_O(t)$ (`main.tex:190-193`) for $t \ge 1$. -/
def obtusePOVM (m : ℕ) (t : ℝ) :
    (Fin m ⊕ {ij : Fin m × Fin m // ij.1 < ij.2}) → Matrix (Fin m) (Fin m) ℂ
  | Sum.inl k => (t ^ 2)⁻¹ • Matrix.ketBra (acutePOVMVec m t (some k))
  | Sum.inr p => ((2 / (m : ℝ)) * (1 - (t ^ 2)⁻¹)) • Matrix.ketBra (pairDiffState m p)
theorem obtusePOVM_def (m : ℕ) (t : ℝ) : obtusePOVM m t = fun
    | Sum.inl k => (t ^ 2)⁻¹ • Matrix.ketBra (acutePOVMVec m t (some k))
    | Sum.inr p => ((2 / (m : ℝ)) * (1 - (t ^ 2)⁻¹)) • Matrix.ketBra (pairDiffState m p) := by rfl
@[simp] theorem obtusePOVM_inl (m : ℕ) (t : ℝ) (k : Fin m) :
    obtusePOVM m t (Sum.inl k) = (t ^ 2)⁻¹ • Matrix.ketBra (acutePOVMVec m t (some k)) := by rfl
@[simp] theorem obtusePOVM_inr (m : ℕ) (t : ℝ) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    obtusePOVM m t (Sum.inr p) =
      ((2 / (m : ℝ)) * (1 - (t ^ 2)⁻¹)) • Matrix.ketBra (pairDiffState m p) := by rfl

/-- Limiting flat pair-difference POVM $\{\ketbra{e_0}\} \cup \{\frac{2}{m}\ketbra{ij}\}$
(`main.tex:287`). -/
def flatPairDiffPOVM (m : ℕ) :
    (Unit ⊕ {ij : Fin m × Fin m // ij.1 < ij.2}) → Matrix (Fin m) (Fin m) ℂ
  | Sum.inl () => Matrix.ketBra (pyramidAxisVec m)
  | Sum.inr p => (2 / (m : ℝ)) • Matrix.ketBra (pairDiffState m p)
theorem flatPairDiffPOVM_def (m : ℕ) : flatPairDiffPOVM m = fun
    | Sum.inl () => Matrix.ketBra (pyramidAxisVec m)
    | Sum.inr p => (2 / (m : ℝ)) • Matrix.ketBra (pairDiffState m p) := by rfl
@[simp] theorem flatPairDiffPOVM_inl (m : ℕ) (u : Unit) :
    flatPairDiffPOVM m (Sum.inl u) = Matrix.ketBra (pyramidAxisVec m) := by rfl
@[simp] theorem flatPairDiffPOVM_inr (m : ℕ) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    flatPairDiffPOVM m (Sum.inr p) = (2 / (m : ℝ)) • Matrix.ketBra (pairDiffState m p) := by rfl

/-! ### Part 3: Complex-to-Real Reduction and Constrained Lagrange Multiplier Lemmas -/

/-- Real part vector $\mathrm{Re}(z) \in \mathbb{R}^m$ of `z : EuclideanSpace ℂ (Fin m)`. -/
def complexReVec {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ (z.ofLp j).re
theorem complexReVec_def {m : ℕ} :
    complexReVec (m := m) = fun z ↦ WithLp.toLp 2 fun j ↦ (z.ofLp j).re := by rfl
@[simp] theorem complexReVec_apply {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) (j : Fin m) :
    (complexReVec z).ofLp j = (z.ofLp j).re := by rfl

/-- Imaginary part vector $\mathrm{Im}(z) \in \mathbb{R}^m$ of `z : ℂ^m`. -/
def complexImVec {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ (z.ofLp j).im
theorem complexImVec_def {m : ℕ} :
    complexImVec (m := m) = fun z ↦ WithLp.toLp 2 fun j ↦ (z.ofLp j).im := by rfl
@[simp] theorem complexImVec_apply {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) (j : Fin m) :
    (complexImVec z).ofLp j = (z.ofLp j).im := by rfl
theorem norm_sq_complexReVec_add_complexImVec {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    ‖complexReVec z‖ ^ 2 + ‖complexImVec z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Finset.sum_add_distrib, complexReVec_apply, complexImVec_apply, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma strictConvexOn_mul_logb_two :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u * Real.logb 2 u) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmul := mul_lt_mul_of_pos_left (Real.strictConcaveOn_negMulLog.2 hx hy hxy ha hb hab)
    (inv_pos.2 (Real.log_pos one_lt_two))
  simp only [Real.negMulLog, Real.logb, smul_eq_mul, div_eq_mul_inv] at hmul ⊢
  linarith [show (a * x + b * y) * (Real.log (a * x + b * y) * (Real.log 2)⁻¹) =
    -(Real.log 2)⁻¹ * (-(a * x + b * y) * Real.log (a * x + b * y)) by ring,
    show a * (x * (Real.log x * (Real.log 2)⁻¹)) + b * (y * (Real.log y * (Real.log 2)⁻¹)) =
    -(Real.log 2)⁻¹ * (a * (-x * Real.log x) + b * (-y * Real.log y)) by ring]

private lemma re_quad_eq_re_add_im {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (z : EuclideanSpace ℂ (Fin m)) :
    Complex.re (∑ j : Fin m, ∑ k : Fin m, (Λ j k : ℂ) * star (z.ofLp j) * z.ofLp k) =
      (∑ j : Fin m, ∑ k : Fin m, Λ j k * (complexReVec z).ofLp j * (complexReVec z).ofLp k) +
        (∑ j : Fin m, ∑ k : Fin m, Λ j k * (complexImVec z).ofLp j * (complexImVec z).ofLp k) := by
  simp only [Complex.re_sum, ← Finset.sum_add_distrib, complexReVec_apply, complexImVec_apply,
    RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quad_smul_inv_norm {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ ≠ 0) :
    (∑ j, ∑ k, Λ j k * w.ofLp j * w.ofLp k) =
      ‖w‖ ^ 2 * ∑ j, ∑ k, Λ j k * (‖w‖⁻¹ • w).ofLp j * (‖w‖⁻¹ • w).ofLp k := by
  simp only [Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by field_simp [hw]

private lemma entropy_convex_coord_le {m : ℕ} {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ = 1)
    (hx : ‖complexReVec z‖ ≠ 0) (hy : ‖complexImVec z‖ ≠ 0) (j : Fin m) :
    let u := ‖complexReVec z‖⁻¹ • complexReVec z; let v := ‖complexImVec z‖⁻¹ • complexImVec z
    ‖z.ofLp j‖ ^ 2 = ‖complexReVec z‖ ^ 2 * (u.ofLp j) ^ 2 +
        ‖complexImVec z‖ ^ 2 * (v.ofLp j) ^ 2 ∧
      ‖z.ofLp j‖ ^ 2 * Real.logb 2 (‖z.ofLp j‖ ^ 2) ≤
        ‖complexReVec z‖ ^ 2 * ((u.ofLp j) ^ 2 * Real.logb 2 ((u.ofLp j) ^ 2)) +
          ‖complexImVec z‖ ^ 2 * ((v.ofLp j) ^ 2 * Real.logb 2 ((v.ofLp j) ^ 2)) := by
  have hxy : ‖complexReVec z‖ ^ 2 + ‖complexImVec z‖ ^ 2 = 1 := by
    simpa [hz] using norm_sq_complexReVec_add_complexImVec z
  have hcomb : ‖z.ofLp j‖ ^ 2 = ‖complexReVec z‖ ^ 2 * ((‖complexReVec z‖⁻¹ • complexReVec z).ofLp
      j) ^ 2 + ‖complexImVec z‖ ^ 2 * ((‖complexImVec z‖⁻¹ • complexImVec z).ofLp j) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, complexReVec_apply, complexImVec_apply, mul_pow]
    field_simp [hx, hy]
  exact ⟨hcomb, hcomb ▸ strictConvexOn_mul_logb_two.convexOn.2
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hxy⟩

/-- Lemma 2.1 (`\label{lemma:C-to-R}`, `obtuse.tex:6-12`): real-to-complex concavity reduction for
entropy plus real-matrix Hermitian forms on the unit sphere. -/
theorem complex_to_real_entropy_quad {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (hR : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ = 1 →
      (∑ j : Fin m, (x.ofLp j) ^ 2 * Real.logb 2 ((x.ofLp j) ^ 2)) +
        (∑ j : Fin m, ∑ k : Fin m, Λ j k * x.ofLp j * x.ofLp k) ≤ 0)
    (z : EuclideanSpace ℂ (Fin m)) (hz : ‖z‖ = 1) :
    (∑ j : Fin m, ‖z.ofLp j‖ ^ 2 * Real.logb 2 (‖z.ofLp j‖ ^ 2)) +
      Complex.re (∑ j : Fin m, ∑ k : Fin m, (Λ j k : ℂ) * star (z.ofLp j) * z.ofLp k) ≤ 0 := by
  have hxy : ‖complexReVec z‖ ^ 2 + ‖complexImVec z‖ ^ 2 = 1 := by
    simpa [hz] using norm_sq_complexReVec_add_complexImVec z
  have hzj : ∀ j : Fin m, ‖z.ofLp j‖ ^ 2 =
      ((complexReVec z).ofLp j) ^ 2 + ((complexImVec z).ofLp j) ^ 2 := fun j ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [re_quad_eq_re_add_im]
  rcases eq_or_ne (complexReVec z) 0 with hx0 | hx0
  · simp only [hzj, hx0, PiLp.zero_apply, zero_pow two_ne_zero, zero_add, mul_zero,
      Finset.sum_const_zero]
    have hy1 : ‖complexImVec z‖ = 1 := by
      have hy2 : ‖complexImVec z‖ ^ 2 = 1 := by simpa [hx0] using hxy
      nlinarith [norm_nonneg (complexImVec z)]
    exact hR (complexImVec z) hy1
  · rcases eq_or_ne (complexImVec z) 0 with hy0 | hy0
    · simp only [hzj, hy0, PiLp.zero_apply, zero_pow two_ne_zero, add_zero, mul_zero,
        Finset.sum_const_zero]
      have hx1 : ‖complexReVec z‖ = 1 := by
        have hx2 : ‖complexReVec z‖ ^ 2 = 1 := by simpa [hy0] using hxy
        nlinarith [norm_nonneg (complexReVec z)]
      exact hR (complexReVec z) hx1
    · have hnx : ‖complexReVec z‖ ≠ 0 := norm_ne_zero_iff.2 hx0
      have hny : ‖complexImVec z‖ ≠ 0 := norm_ne_zero_iff.2 hy0
      have hu1 : ‖‖complexReVec z‖⁻¹ • complexReVec z‖ = 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnx]
      have hv1 : ‖‖complexImVec z‖⁻¹ • complexImVec z‖ = 1 := by
        simp [norm_smul, inv_mul_cancel₀ hny]
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        (entropy_convex_coord_le hz hnx hny j).2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      rw [quad_smul_inv_norm Λ hnx, quad_smul_inv_norm Λ hny]
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖complexReVec z‖) (hR _ hu1),
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖complexImVec z‖) (hR _ hv1)]

/-- Equality characterization in Lemma 2.1 when $\mathrm{Re}(z) \ne 0$ and
$\mathrm{Im}(z) \ne 0$. -/
theorem complex_to_real_entropy_quad_eq_of_re_im_ne_zero {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (hR : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ = 1 →
      (∑ j : Fin m, (x.ofLp j) ^ 2 * Real.logb 2 ((x.ofLp j) ^ 2)) +
        (∑ j : Fin m, ∑ k : Fin m, Λ j k * x.ofLp j * x.ofLp k) ≤ 0)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ = 1)
    (hx : complexReVec z ≠ 0) (hy : complexImVec z ≠ 0)
    (heq : (∑ j : Fin m, ‖z.ofLp j‖ ^ 2 * Real.logb 2 (‖z.ofLp j‖ ^ 2)) +
      Complex.re (∑ j : Fin m, ∑ k : Fin m, (Λ j k : ℂ) * star (z.ofLp j) * z.ofLp k) = 0) :
    let u := ‖complexReVec z‖⁻¹ • complexReVec z; let v := ‖complexImVec z‖⁻¹ • complexImVec z
    ((∑ j, (u.ofLp j) ^ 2 * Real.logb 2 ((u.ofLp j) ^ 2)) +
      (∑ j, ∑ k, Λ j k * u.ofLp j * u.ofLp k) = 0) ∧
    ((∑ j, (v.ofLp j) ^ 2 * Real.logb 2 ((v.ofLp j) ^ 2)) +
      (∑ j, ∑ k, Λ j k * v.ofLp j * v.ofLp k) = 0) ∧
    (∀ j : Fin m, (u.ofLp j) ^ 2 = (v.ofLp j) ^ 2) := by
  let x := complexReVec z; let y := complexImVec z
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx; have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxp; have hypos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hyp
  have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by simpa [x, y, hz] using
    norm_sq_complexReVec_add_complexImVec z
  let u := ‖x‖⁻¹ • x; let v := ‖y‖⁻¹ • y
  have huR := hR u (by simp [u, norm_smul, inv_mul_cancel₀ hxp.ne'])
  have hvR := hR v (by simp [v, norm_smul, inv_mul_cancel₀ hyp.ne'])
  have hcoord := fun j ↦ entropy_convex_coord_le hz hxp.ne' hyp.ne' j
  rw [re_quad_eq_re_add_im] at heq
  change _ + ((∑ j, ∑ k, Λ j k * x.ofLp j * x.ofLp k) +
    (∑ j, ∑ k, Λ j k * y.ofLp j * y.ofLp k)) = 0 at heq
  rw [quad_smul_inv_norm Λ hxp.ne', quad_smul_inv_norm Λ hyp.ne'] at heq
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hcoord j).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hu_eq : (∑ j, (u.ofLp j) ^ 2 * Real.logb 2 ((u.ofLp j) ^ 2)) +
      (∑ j, ∑ k, Λ j k * u.ofLp j * u.ofLp k) = 0 := by
    by_contra hne
    linarith [mul_neg_of_pos_of_neg hxpos (lt_of_le_of_ne huR hne),
      mul_nonpos_of_nonneg_of_nonpos hypos.le hvR]
  have hv_eq : (∑ j, (v.ofLp j) ^ 2 * Real.logb 2 ((v.ofLp j) ^ 2)) +
      (∑ j, ∑ k, Λ j k * v.ofLp j * v.ofLp k) = 0 := by
    by_contra hne
    linarith [mul_neg_of_pos_of_neg hypos (lt_of_le_of_ne hvR hne),
      mul_nonpos_of_nonneg_of_nonpos hxpos.le huR]
  refine ⟨hu_eq, hv_eq, fun j ↦ ?_⟩
  by_contra hj_ne
  have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ (hcoord i).2) ⟨j, Finset.mem_univ j, by
    rw [(hcoord j).1]
    exact strictConvexOn_mul_logb_two.2 (sq_nonneg _) (sq_nonneg _) hj_ne hxpos hypos hxy⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  have hxu := congr_arg (‖x‖ ^ 2 * ·) hu_eq; have hyv := congr_arg (‖y‖ ^ 2 * ·) hv_eq
  simp only [mul_add, mul_zero] at hxu hyv; linarith

/-- Obtuse Lagrangian $\mathcal{L}_{\nu_0}(x; \lambda)$ (`obtuse.tex:22`). -/
def obtuseLagrange (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (l : ℝ) : ℝ :=
  obtuseObj ν₀ x - l * ((∑ j : Fin m, (x.ofLp j) ^ 2) - 1)
theorem obtuseLagrange_def (ν₀ : ℝ) {m : ℕ} : obtuseLagrange ν₀ (m := m) =
    fun x l ↦ obtuseObj ν₀ x - l * ((∑ j : Fin m, (x.ofLp j) ^ 2) - 1) := by rfl
@[simp] theorem obtuseLagrange_eq (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (l : ℝ) :
    obtuseLagrange ν₀ x l = obtuseObj ν₀ x - l * ((∑ j : Fin m, (x.ofLp j) ^ 2) - 1) := by rfl

/-- Obtuse Lagrangian coordinate gradient $\partial_j \mathcal{L}_{\nu_0}(x; \lambda)$
(`obtuse.tex:23`). -/
def obtuseLagrangeGrad (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (l : ℝ) (j : Fin m) : ℝ :=
  -2 * x.ofLp j * (Real.log ((x.ofLp j) ^ 2) + 1 + l) + 2 * ν₀ * realCoordSum x
theorem obtuseLagrangeGrad_def (ν₀ : ℝ) {m : ℕ} : obtuseLagrangeGrad ν₀ (m := m) = fun x l j ↦
    -2 * x.ofLp j * (Real.log ((x.ofLp j) ^ 2) + 1 + l) + 2 * ν₀ * realCoordSum x := by rfl
@[simp] theorem obtuseLagrangeGrad_apply (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (l : ℝ) (j : Fin m) : obtuseLagrangeGrad ν₀ x l j =
      -2 * x.ofLp j * (Real.log ((x.ofLp j) ^ 2) + 1 + l) + 2 * ν₀ * realCoordSum x := by rfl

/-- Obtuse Lagrangian Hessian entry $\partial_i \partial_j \mathcal{L}_{\nu_0}(x; \lambda)$
(`obtuse.tex:24`). -/
def obtuseLagrangeHess (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (l : ℝ)
    (i j : Fin m) : ℝ :=
  -2 * (Real.log ((x.ofLp j) ^ 2) + 3 + l) * (if i = j then 1 else 0) + 2 * ν₀
theorem obtuseLagrangeHess_def (ν₀ : ℝ) {m : ℕ} : obtuseLagrangeHess ν₀ (m := m) = fun x l i j ↦
    -2 * (Real.log ((x.ofLp j) ^ 2) + 3 + l) * (if i = j then 1 else 0) + 2 * ν₀ := by rfl
@[simp] theorem obtuseLagrangeHess_apply (ν₀ : ℝ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (l : ℝ) (i j : Fin m) : obtuseLagrangeHess ν₀ x l i j =
      -2 * (Real.log ((x.ofLp j) ^ 2) + 3 + l) * (if i = j then 1 else 0) + 2 * ν₀ := by rfl

private lemma sum_sq_of_norm_eq_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    ∑ i : Fin n, (x.ofLp i) ^ 2 = 1 := by
  rw [← one_pow 2, ← hx, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma hasDerivAt_sq_mul_log_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2)) (2 * u * (Real.log (u ^ 2) + 1)) u := by
  by_cases hu : u = 0
  · subst hu; simp only [mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ 2 * ‖|t| * Real.log |t|‖) :=
      continuous_const.mul (continuous_norm.comp (Real.continuous_mul_log.comp continuous_abs))
    have ht0 : Tendsto (fun t : ℝ ↦ 2 * ‖|t| * Real.log |t|‖) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ht0.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t ht ↦ ?_))
    have ht' : t ≠ 0 := mem_compl_singleton_iff.1 ht
    dsimp only; rw [slope_def_field, sub_zero, zero_pow two_ne_zero, zero_mul, sub_zero,
      show t ^ 2 * Real.log (t ^ 2) / t = 2 * (t * Real.log |t|) by
        rw [← sq_abs t, Real.log_pow, sq_abs]; push_cast; field_simp [ht']]
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (zero_lt_two' ℝ)]
  · have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      convert (hasDerivAt_id' u).fun_pow 2 using 1; ring
    convert hsq.fun_mul (hsq.log (pow_ne_zero 2 hu)) using 1; field_simp [hu]

private lemma hasDerivAt_sq_mul_log_sq_deriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 2 * t * (Real.log (t ^ 2) + 1)) (2 * (Real.log (u ^ 2) + 3)) u := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    convert (hasDerivAt_id' u).fun_pow 2 using 1; ring
  convert (hasDerivAt_const_mul (2 : ℝ)).fun_mul ((hsq.log (pow_ne_zero 2 hu)).add_const 1)
    using 1; field_simp [hu]; ring

private lemma isLocalMin_comp_curve {E : Type*} [TopologicalSpace E] {f : E → ℝ} {s : Set E}
    {x : E} (hmin : IsLocalMinOn f s x) {γ : ℝ → E} (hγ0 : γ 0 = x) (hγc : Continuous γ)
    (hγs : ∀ t, γ t ∈ s) : IsLocalMin (f ∘ γ) 0 :=
  ((hγ0 ▸ hmin).comp_continuousOn (fun t _ ↦ hγs t) hγc.continuousOn trivial).isLocalMin univ_mem

private lemma isLocalExtr_comp_curve {E : Type*} [TopologicalSpace E] {f : E → ℝ} {s : Set E}
    {x : E} (hextr : IsLocalExtrOn f s x) {γ : ℝ → E} (hγ0 : γ 0 = x) (hγc : Continuous γ)
    (hγs : ∀ t, γ t ∈ s) : IsLocalExtr (f ∘ γ) 0 :=
  (IsLocalExtrOn.comp_continuousOn γ (hγ0 ▸ hextr) (fun t _ ↦ hγs t) hγc.continuousOn
    trivial).isLocalExtr univ_mem

private lemma second_deriv_nonneg_of_isLocalMin {φ φ' : ℝ → ℝ} {c : ℝ}
    (hmin : IsLocalMin φ 0) (hd1 : ∀ᶠ t in 𝓝 0, HasDerivAt φ (φ' t) t) (h0 : φ' 0 = 0)
    (hd2 : HasDerivAt φ' c 0) : 0 ≤ c := by
  by_contra hc; push Not at hc
  have hsl : ∀ᶠ t in nhdsWithin 0 {(0 : ℝ)}ᶜ, slope φ' 0 t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hd2).eventually (gt_mem_nhds hc)
  obtain ⟨a, b, hab0, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hmin.and (hd1.and (eventually_nhdsWithin_iff.1 hsl)))
  let δ : ℝ := b / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hab0.2]
  have hsub : Icc 0 δ ⊆ Ioo a b := fun t ht ↦
    ⟨by linarith [hab0.1, ht.1], by dsimp [δ] at ht; linarith [ht.2, hab0.2]⟩
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope φ φ' hδ
    (fun t ht ↦ (hab (hsub ht)).2.1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hab (hsub ⟨ht.1.le, ht.2.le⟩)).2.1)
  have hξ_sl := (hab (hsub ⟨hξ.1.le, hξ.2.le⟩)).2.2 hξ.1.ne'
  rw [slope_def_field, h0, sub_zero, sub_zero, div_neg_iff] at hξ_sl
  have hξ_neg : φ' ξ < 0 := by rcases hξ_sl with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith [hξ.1]
  linarith [div_nonneg (sub_nonneg.2 (hab (hsub ⟨hδ.le, le_rfl⟩)).1) (by linarith : 0 ≤ δ - 0)]

private def circleCurve {n : ℕ} (x u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := Real.cos t • x + Real.sin t • u

private lemma norm_circleCurve {n : ℕ} {x u : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hu : ‖u‖ = 1) (hxu : ⟪x, u⟫_ℝ = 0) (t : ℝ) : ‖circleCurve x u t‖ = 1 := by
  have hsq : ‖circleCurve x u t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, circleCurve, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm x u, hxu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hu]
    linear_combination Real.cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (circleCurve x u t)]

private lemma continuous_circleCurve {n : ℕ} (x u : EuclideanSpace ℝ (Fin n)) :
    Continuous (circleCurve x u) :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma realCoordSum_circleCurve {n : ℕ} (x u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    realCoordSum (circleCurve x u t) = Real.cos t * realCoordSum x + Real.sin t * realCoordSum u :=
  by rw [circleCurve, realCoordSum_add, realCoordSum_smul, realCoordSum_smul]

private lemma hasDerivAt_circleCurve_coord {n : ℕ} (x u : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (t : ℝ) : HasDerivAt (fun s ↦ (circleCurve x u s).ofLp j)
      (-Real.sin t * x.ofLp j + Real.cos t * u.ofLp j) t := by
  simpa only [circleCurve, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neg_mul] using
    ((Real.hasDerivAt_cos t).mul_const (x.ofLp j)).fun_add
      ((Real.hasDerivAt_sin t).mul_const (u.ofLp j))

private lemma hasDerivAt_obtuseObj_circleCurve (ν₀ : ℝ) {m : ℕ}
    (x u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s ↦ obtuseObj ν₀ (circleCurve x u s))
      (-(∑ j : Fin m, 2 * (circleCurve x u t).ofLp j *
          (Real.log (((circleCurve x u t).ofLp j) ^ 2) + 1) *
          (-Real.sin t * x.ofLp j + Real.cos t * u.ofLp j)) +
        2 * ν₀ * realCoordSum (circleCurve x u t) *
          (-Real.sin t * realCoordSum x + Real.cos t * realCoordSum u)) t := by
  have hent := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_sq_mul_log_sq ((circleCurve x u t).ofLp j)).comp_of_eq t
      (hasDerivAt_circleCurve_coord x u j t) rfl).fun_neg
  have hsum : HasDerivAt (fun s ↦ realCoordSum (circleCurve x u s))
      (-Real.sin t * realCoordSum x + Real.cos t * realCoordSum u) t := by
    simp_rw [realCoordSum_circleCurve]
    simpa only [neg_mul] using ((Real.hasDerivAt_cos t).mul_const (realCoordSum x)).fun_add
      ((Real.hasDerivAt_sin t).mul_const (realCoordSum u))
  have hsq : HasDerivAt (fun s ↦ ν₀ * (realCoordSum (circleCurve x u s)) ^ 2)
      (2 * ν₀ * realCoordSum (circleCurve x u t) *
        (-Real.sin t * realCoordSum x + Real.cos t * realCoordSum u)) t := by
    convert (hsum.fun_pow 2).const_mul ν₀ using 1; ring
  exact hent.fun_add hsq

/-- First-order Lagrange multiplier condition for sphere local extremizers of `obtuseObj ν₀`. -/
theorem obtuse_localExtr_firstOrder (ν₀ : ℝ) {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ = 1) (hextr : IsLocalExtrOn (obtuseObj ν₀) {w | ‖w‖ = 1} x) :
    ∃ l : ℝ, ∀ j : Fin m, obtuseLagrangeGrad ν₀ x l j = 0 := by
  let G : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦
    -2 * x.ofLp j * (Real.log ((x.ofLp j) ^ 2) + 1) + 2 * ν₀ * realCoordSum x
  have horth : ∀ y : EuclideanSpace ℝ (Fin m), ⟪x, y⟫_ℝ = 0 → ⟪G, y⟫_ℝ = 0 := fun y hxy ↦ by
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
      let u : EuclideanSpace ℝ (Fin m) := ‖y‖⁻¹ • y
      have hex := isLocalExtr_comp_curve hextr (by simp [circleCurve]) (continuous_circleCurve x u)
        fun t ↦ norm_circleCurve hx (by simp [u, norm_smul, inv_mul_cancel₀ hyp.ne'])
          (by simp [u, real_inner_smul_right, hxy]) t
      have hd0 := hex.hasDerivAt_eq_zero (hasDerivAt_obtuseObj_circleCurve ν₀ x u 0)
      have hGu : ⟪G, u⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, ← hd0]
        simp only [circleCurve, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
          neg_zero, zero_mul, one_mul, realCoordSum_eq, Finset.mul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib, G, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hyu : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hyp.ne']
      rw [hyu, real_inner_smul_right, hGu, mul_zero]
  let c : ℝ := ⟪x, G⟫_ℝ
  let y : EuclideanSpace ℝ (Fin m) := G - c • x
  have hxy : ⟪x, y⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow]; ring
  have hyy : ⟪y, y⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, horth y hxy, hxy, mul_zero, sub_zero]
  refine ⟨(2 : ℝ)⁻¹ * c, fun j ↦ ?_⟩
  have hj : y.ofLp j = 0 := congr_fun (congr_arg WithLp.ofLp (inner_self_eq_zero.1 hyy)) j
  simp only [y, G, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj
  rw [obtuseLagrangeGrad_apply]; linarith

/-- Lemma 2.2 (`\label{lemma:obtuse-lagrange}`, `obtuse.tex:18-31`): first- and second-order
Lagrange multiplier conditions for sphere local minimizers with nonzero coordinates. -/
theorem obtuse_localMin_lagrange (ν₀ : ℝ) {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ = 1) (hx_ne : ∀ j : Fin m, x.ofLp j ≠ 0)
    (hmin : IsLocalMinOn (obtuseObj ν₀) {w | ‖w‖ = 1} x) :
    ∃ l : ℝ, (∀ j : Fin m, obtuseLagrangeGrad ν₀ x l j = 0) ∧
      ∀ y : EuclideanSpace ℝ (Fin m), ⟪x, y⟫_ℝ = 0 →
        0 ≤ ∑ i : Fin m, ∑ j : Fin m, obtuseLagrangeHess ν₀ x l i j * y.ofLp i * y.ofLp j := by
  obtain ⟨l, hl⟩ := obtuse_localExtr_firstOrder ν₀ hx (Or.inl hmin)
  refine ⟨l, hl, fun y hxy ↦ ?_⟩
  by_cases hy0 : y = 0
  · simp [hy0]
  have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
  let u : EuclideanSpace ℝ (Fin m) := ‖y‖⁻¹ • y
  have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hyp.ne']
  have hxu : ⟪x, u⟫_ℝ = 0 := by simp [u, real_inner_smul_right, hxy]
  have hmin_φ : IsLocalMin (fun t ↦ obtuseObj ν₀ (circleCurve x u t)) 0 :=
    isLocalMin_comp_curve hmin (by simp [circleCurve]) (continuous_circleCurve x u)
      fun t ↦ norm_circleCurve hx hu1 hxu t
  have hd_each : ∀ j : Fin m, HasDerivAt
      (fun t ↦ 2 * (circleCurve x u t).ofLp j *
        (Real.log (((circleCurve x u t).ofLp j) ^ 2) + 1) *
        (-Real.sin t * x.ofLp j + Real.cos t * u.ofLp j))
      (2 * (Real.log ((x.ofLp j) ^ 2) + 3) * (u.ofLp j) ^ 2 -
        2 * (x.ofLp j) ^ 2 * (Real.log ((x.ofLp j) ^ 2) + 1)) 0 := fun j ↦ by
    have hc0 : (circleCurve x u 0).ofLp j = x.ofLp j := by simp [circleCurve]
    have hγ1 : HasDerivAt (fun t ↦ (circleCurve x u t).ofLp j) (u.ofLp j) 0 := by
      simpa using hasDerivAt_circleCurve_coord x u j 0
    have hγ2 : HasDerivAt (fun t ↦ -Real.sin t * x.ofLp j + Real.cos t * u.ofLp j)
        (-x.ofLp j) 0 := by
      simpa [neg_mul] using (((Real.hasDerivAt_sin 0).fun_neg).mul_const (x.ofLp j)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (u.ofLp j))
    have h1 : HasDerivAt (fun t ↦ 2 * (circleCurve x u t).ofLp j *
        (Real.log (((circleCurve x u t).ofLp j) ^ 2) + 1))
        (2 * (Real.log ((x.ofLp j) ^ 2) + 3) * u.ofLp j) 0 := by
      simpa [Function.comp_def] using
        (hasDerivAt_sq_mul_log_sq_deriv (hx_ne j)).comp_of_eq (0 : ℝ) hγ1 hc0.symm
    convert h1.fun_mul hγ2 using 1
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, zero_add, hc0]; ring
  have hd_sum : HasDerivAt
      (fun t ↦ 2 * ν₀ * realCoordSum (circleCurve x u t) *
        (-Real.sin t * realCoordSum x + Real.cos t * realCoordSum u))
      (2 * ν₀ * ((realCoordSum u) ^ 2 - (realCoordSum x) ^ 2)) 0 := by
    have hs1 : HasDerivAt (fun t ↦ 2 * ν₀ * realCoordSum (circleCurve x u t))
        (2 * ν₀ * realCoordSum u) 0 := by
      simp_rw [realCoordSum_circleCurve]
      simpa [neg_mul] using (((Real.hasDerivAt_cos 0).mul_const (realCoordSum x)).fun_add
        ((Real.hasDerivAt_sin 0).mul_const (realCoordSum u))).const_mul (2 * ν₀)
    have hs2 : HasDerivAt (fun t ↦ -Real.sin t * realCoordSum x + Real.cos t * realCoordSum u)
        (-realCoordSum x) 0 := by
      simpa [neg_mul] using (((Real.hasDerivAt_sin 0).fun_neg).mul_const (realCoordSum x)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (realCoordSum u))
    convert hs1.fun_mul hs2 using 1
    simp only [realCoordSum_circleCurve, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero,
      neg_zero, zero_add]; ring
  have hnonneg := second_deriv_nonneg_of_isLocalMin hmin_φ
    (Eventually.of_forall fun t ↦ hasDerivAt_obtuseObj_circleCurve ν₀ x u t)
    (hmin_φ.hasDerivAt_eq_zero (hasDerivAt_obtuseObj_circleCurve ν₀ x u 0))
    (((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hd_each j).fun_neg).fun_add hd_sum)
  have hl_sum : (∑ j : Fin m, 2 * (x.ofLp j) ^ 2 * (Real.log ((x.ofLp j) ^ 2) + 1)) -
      2 * ν₀ * (realCoordSum x) ^ 2 = -2 * l := by
    have htot : ∑ j : Fin m, x.ofLp j * obtuseLagrangeGrad ν₀ x l j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hl j, mul_zero]
    simp only [obtuseLagrangeGrad_apply, realCoordSum_eq] at htot
    rw [Finset.sum_congr rfl fun j _ ↦ show x.ofLp j *
        (-2 * x.ofLp j * (Real.log ((x.ofLp j) ^ 2) + 1 + l) + 2 * ν₀ * ∑ i, x.ofLp i) =
        -(2 * (x.ofLp j) ^ 2 * (Real.log ((x.ofLp j) ^ 2) + 1)) - 2 * l * (x.ofLp j) ^ 2 +
          2 * ν₀ * (∑ i, x.ofLp i) * x.ofLp j by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_sq_of_norm_eq_one hx] at htot
    simp only [realCoordSum_eq]; linarith
  have hhess_u : (∑ i : Fin m, ∑ j : Fin m, obtuseLagrangeHess ν₀ x l i j * u.ofLp i * u.ofLp j) =
      -(∑ j : Fin m, (2 * (Real.log ((x.ofLp j) ^ 2) + 3) * (u.ofLp j) ^ 2 -
          2 * (x.ofLp j) ^ 2 * (Real.log ((x.ofLp j) ^ 2) + 1))) +
        2 * ν₀ * ((realCoordSum u) ^ 2 - (realCoordSum x) ^ 2) := by
    simp only [obtuseLagrangeHess_apply, add_mul, Finset.sum_add_distrib]
    have h1 : ∀ i : Fin m, (∑ j : Fin m,
        -2 * (Real.log ((x.ofLp j) ^ 2) + 3 + l) * (if i = j then 1 else 0) *
          u.ofLp i * u.ofLp j) =
        -(2 * (Real.log ((x.ofLp i) ^ 2) + 3) * (u.ofLp i) ^ 2) - 2 * l * (u.ofLp i) ^ 2 :=
      fun i ↦ by
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hoff : (∑ i : Fin m, ∑ j : Fin m, 2 * ν₀ * u.ofLp i * u.ofLp j) =
        2 * ν₀ * (realCoordSum u) ^ 2 := by
      simp only [realCoordSum_eq, sq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hoff, Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, sum_sq_of_norm_eq_one hu1, Finset.sum_sub_distrib]; linarith [hl_sum]
  rw [quad_smul_inv_norm (fun i j ↦ obtuseLagrangeHess ν₀ x l i j) hyp.ne']
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- Flat-regime Lagrangian $\mathcal{L}(x; \lambda_1, \lambda_2)$ (`flat.tex:52`). -/
def flatLagrange (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (l₁ l₂ : ℝ) : ℝ :=
  lpPow α x - l₁ * realCoordSum x - l₂ * (‖x‖ ^ 2 - 1)
theorem flatLagrange_def (α : ℝ) {d : ℕ} : flatLagrange α (d := d) = fun x l₁ l₂ ↦
    lpPow α x - l₁ * realCoordSum x - l₂ * (‖x‖ ^ 2 - 1) := by rfl
@[simp] theorem flatLagrange_eq (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (l₁ l₂ : ℝ) :
    flatLagrange α x l₁ l₂ = lpPow α x - l₁ * realCoordSum x - l₂ * (‖x‖ ^ 2 - 1) := by rfl

/-- Flat-regime Lagrangian coordinate gradient $\partial_j \mathcal{L}(x; \lambda_1, \lambda_2)$
(`flat.tex:53`). -/
def flatLagrangeGrad (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (l₁ l₂ : ℝ)
    (j : Fin d) : ℝ :=
  2 * α * x.ofLp j * |x.ofLp j| ^ (2 * (α - 1)) - 2 * l₂ * x.ofLp j - l₁
theorem flatLagrangeGrad_def (α : ℝ) {d : ℕ} : flatLagrangeGrad α (d := d) = fun x l₁ l₂ j ↦
    2 * α * x.ofLp j * |x.ofLp j| ^ (2 * (α - 1)) - 2 * l₂ * x.ofLp j - l₁ := by rfl
@[simp] theorem flatLagrangeGrad_apply (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (l₁ l₂ : ℝ) (j : Fin d) : flatLagrangeGrad α x l₁ l₂ j =
      2 * α * x.ofLp j * |x.ofLp j| ^ (2 * (α - 1)) - 2 * l₂ * x.ofLp j - l₁ := by rfl

private lemma hasDerivAt_abs_two_mul_rpow {α : ℝ} (hα : 1 / 2 < α) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (2 * α)) (2 * α * u * |u| ^ (2 * (α - 1))) u := by
  by_cases hu : u = 0
  · subst hu; simp only [mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (2 * α - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (2 * α - 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : 2 * α - 1 ≠ 0)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ht0.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t ht ↦ ?_))
    have ht' : t ≠ 0 := mem_compl_singleton_iff.1 ht
    dsimp only; rw [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (by linarith : 2 * α ≠ 0),
      sub_zero, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
      ← Real.rpow_sub_one (abs_pos.2 ht').ne' (2 * α)]
  · have hfun : (fun t : ℝ ↦ |t| ^ (2 * α)) = fun t : ℝ ↦ (t ^ 2) ^ α := by
      ext t; rw [← sq_abs, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
      push_cast; rfl
    rw [hfun]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      convert (hasDerivAt_id' u).fun_pow 2 using 1; ring
    convert hsq.rpow_const (p := α) (Or.inl (pow_ne_zero 2 hu)) using 1
    rw [← sq_abs u, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u)]; push_cast; ring

/-- Lemma 3.3 (`\label{lemma:flat-lagrange}`, `flat.tex:48-60`): Lagrange multiplier condition for
local extremizers of `lpPow α` on `flatSphere d` when $1 / 2 < \alpha$. -/
theorem flat_localExtr_lagrange {α : ℝ} (hα : 1 / 2 < α) {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ flatSphere d) (hextr : IsLocalExtrOn (lpPow α) (flatSphere d) x) :
    ∃ l₁ l₂ : ℝ, ∀ j : Fin d, flatLagrangeGrad α x l₁ l₂ j = 0 := by
  obtain ⟨hx_norm, hx_sum⟩ := hx
  have hd_pos : 0 < d := by
    by_contra hd0; have : d = 0 := by omega
    subst this; simp [EuclideanSpace.norm_eq] at hx_norm
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let G : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
    2 * α * x.ofLp j * |x.ofLp j| ^ (2 * (α - 1))
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1
  have horth : ∀ y : EuclideanSpace ℝ (Fin d), ⟪x, y⟫_ℝ = 0 → realCoordSum y = 0 → ⟪G, y⟫_ℝ = 0 :=
    fun y hxy hys ↦ by
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
        let u : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
        have hmem : ∀ t, circleCurve x u t ∈ flatSphere d := fun t ↦
          ⟨norm_circleCurve hx_norm (by simp [u, norm_smul, inv_mul_cancel₀ hyp.ne'])
            (by simp [u, real_inner_smul_right, hxy]) t,
            by rw [realCoordSum_circleCurve, hx_sum, realCoordSum_smul, hys]; ring⟩
        have hex := isLocalExtr_comp_curve hextr (by simp [circleCurve])
          (continuous_circleCurve x u) hmem
        have hd : HasDerivAt (fun t ↦ lpPow α (circleCurve x u t)) ⟪G, u⟫_ℝ 0 := by
          have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
            (hasDerivAt_abs_two_mul_rpow hα (x.ofLp j)).comp_of_eq (0 : ℝ)
              (by simpa using hasDerivAt_circleCurve_coord x u j 0) (by simp [circleCurve])
          convert hsum using 1
          · ext t; simp
          · simp [PiLp.inner_apply, G, mul_comm]
        have hyu : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hyp.ne']
        rw [hyu, real_inner_smul_right, hex.hasDerivAt_eq_zero hd, mul_zero]
  have hex : ⟪e, x⟫_ℝ = 0 := by simp [e, PiLp.inner_apply, ← realCoordSum_eq, hx_sum]
  have hee : ⟪e, e⟫_ℝ = d := by rw [PiLp.inner_apply]; simp [e]
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx_norm, one_pow]
  let c₁ : ℝ := (d : ℝ)⁻¹ * ⟪e, G⟫_ℝ
  let c₂ : ℝ := ⟪x, G⟫_ℝ
  let y : EuclideanSpace ℝ (Fin d) := G - c₂ • x - c₁ • e
  have hxy : ⟪x, y⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hxx,
      real_inner_comm e x, hex]; ring
  have hey : ⟪e, y⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hex, hee]
    dsimp [c₁]; field_simp [hd_ne]; ring
  have hys : realCoordSum y = 0 := by
    simpa [e, PiLp.inner_apply, ← realCoordSum_eq] using hey
  have hyy : ⟪y, y⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      horth y hxy hys, hxy, hey]; ring
  refine ⟨c₁, (2 : ℝ)⁻¹ * c₂, fun j ↦ ?_⟩
  have hj : y.ofLp j = 0 := congr_fun (congr_arg WithLp.ofLp (inner_self_eq_zero.1 hyy)) j
  simp only [y, G, e, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj
  rw [flatLagrangeGrad_apply]; linarith

end Papers.arxiv_2606_14698

end

end
