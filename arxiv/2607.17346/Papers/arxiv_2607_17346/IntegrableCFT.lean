module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritam Basu, "The Information Content of
   Krylov Observables: A Machine Learning Approach", arXiv:2607.17346 (v2),
   https://arxiv.org/abs/2607.17346, DOI: https://doi.org/10.1103/hqts-lp2n. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17346.KrylovWigner
public import Papers.arxiv_2607_17346.PopulationScore
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import PaperLib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Real.Basic

/-!
# Integrable CFT Sector: Discrete-Series $\mathrm{SL}(2,\mathbb{R})$ Chain and Exact Slaving
Formalization of Section 4 (`sec:cfttheory`, `sec:cftdeg`) and Section 6.2 (`prop:slave`,
`cor:symm`, `rem:floor`) of `arXiv:2607.17346v2`. All results use standard Lean axioms.
-/

public section
namespace Papers.arxiv_2607_17346
open Complex Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology
/-! ### 1. Discrete-series $D_h^+$ $\mathfrak{sl}(2,\mathbb{R})$ representation and erratum -/
section DiscreteSeries
attribute [local instance 100] LieRing.ofAssociativeRing
private noncomputable def cftChainOp (f : ℕ → ℕ →₀ ℂ) : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n ↦ LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) (f n)
private lemma cftChainOp_single (f : ℕ → ℕ →₀ ℂ) (n : ℕ) :
    cftChainOp f (Finsupp.single n (1 : ℂ)) = f n := by
  rw [cftChainOp, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
/-- Cartan generator `L₀` of the discrete-series module `D_h⁺` on `ℕ →₀ ℂ`. -/
noncomputable def cftL0 (h : ℝ) : Module.End ℂ (ℕ →₀ ℂ) :=
  cftChainOp fun n ↦ ((h + (n : ℝ) : ℝ) : ℂ) • Finsupp.single n (1 : ℂ)
/-- Definitional expansion of `cftL0`. -/
theorem cftL0_def (h : ℝ) : cftL0 h = Finsupp.lsum ℂ fun n : ℕ ↦
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ)
      (((h + (n : ℝ) : ℝ) : ℂ) • Finsupp.single n (1 : ℂ)) := by rfl
/-- Action of `cftL0` on `|n⟩`. -/
@[simp, grind =] theorem cftL0_single (h : ℝ) (n : ℕ) : cftL0 h (Finsupp.single n (1 : ℂ)) =
    ((h + (n : ℝ) : ℝ) : ℂ) • Finsupp.single n (1 : ℂ) := cftChainOp_single _ n
/-- Repaired raising generator `L₊` of `D_h⁺` with coefficient `√((n + 1)(n + 2h))`. -/
noncomputable def cftRaising (h : ℝ) : Module.End ℂ (ℕ →₀ ℂ) := cftChainOp fun n ↦
  (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * h)) : ℂ) • Finsupp.single (n + 1) (1 : ℂ)
/-- Definitional expansion of `cftRaising`. -/
theorem cftRaising_def (h : ℝ) : cftRaising h = Finsupp.lsum ℂ fun n : ℕ ↦
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) ((Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * h)) : ℂ) •
      Finsupp.single (n + 1) (1 : ℂ)) := by rfl
/-- Action of `cftRaising` on `|n⟩`. -/
@[simp, grind =] theorem cftRaising_single (h : ℝ) (n : ℕ) : cftRaising h (Finsupp.single n 1) =
    (Real.sqrt ((n + 1) * (n + 2 * h)) : ℂ) • Finsupp.single (n + 1) 1 := cftChainOp_single _ n
/-- Repaired lowering generator `L₋` of `D_h⁺` with coefficient `√(n(n + 2h - 1))`. -/
noncomputable def cftLowering (h : ℝ) : Module.End ℂ (ℕ →₀ ℂ) := cftChainOp fun n ↦
  if n = 0 then 0 else (Real.sqrt (n * (n + 2 * h - 1)) : ℂ) • Finsupp.single (n - 1) 1
/-- Definitional expansion of `cftLowering`. -/
theorem cftLowering_def (h : ℝ) : cftLowering h = Finsupp.lsum ℂ fun n : ℕ ↦
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) (if n = 0 then 0 else
      (Real.sqrt ((n : ℝ) * ((n : ℝ) + 2 * h - 1)) : ℂ) • Finsupp.single (n - 1) 1) := by rfl
/-- Action of `cftLowering` on `|n⟩`. -/
@[simp, grind =] theorem cftLowering_single (h : ℝ) (n : ℕ) : cftLowering h (Finsupp.single n 1) =
    if n = 0 then 0 else (Real.sqrt (n * (n + 2 * h - 1)) : ℂ) • Finsupp.single (n - 1) 1 :=
  cftChainOp_single _ n
/-- Highest-weight annihilation `L₋ |0⟩ = 0`. -/
theorem cftLowering_single_zero (h : ℝ) : cftLowering h (Finsupp.single 0 1) = 0 := by simp
/-- Action of `cftLowering` on `|n + 1⟩`. -/
theorem cftLowering_single_succ (h : ℝ) (n : ℕ) :
    cftLowering h (Finsupp.single (n + 1) 1) =
      (Real.sqrt ((n + 1) * (n + 2 * h)) : ℂ) • Finsupp.single n 1 := by
  rw [cftLowering_single, ite_eq_right_iff.mpr (Nat.succ_ne_zero n).elim, Nat.succ_sub_one]
  push_cast; ring_nf
/-- Literal paper operator `L₊` from `prd.tex` (`sec:cfttheory`, before fixing `∓`/`±`). -/
noncomputable def cftLiteralPlus (h : ℝ) : Module.End ℂ (ℕ →₀ ℂ) := cftChainOp fun n ↦
  (Real.sqrt ((n : ℝ) * ((n : ℝ) + 2 * h - 1)) : ℂ) • Finsupp.single (n + 1) (1 : ℂ)
/-- Definitional expansion of `cftLiteralPlus`. -/
theorem cftLiteralPlus_def (h : ℝ) : cftLiteralPlus h = Finsupp.lsum ℂ fun n : ℕ ↦
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) ((Real.sqrt ((n : ℝ) * ((n : ℝ) + 2 * h - 1)) : ℂ) •
      Finsupp.single (n + 1) (1 : ℂ)) := by rfl
/-- Action of `cftLiteralPlus` on `|n⟩`. -/
@[simp, grind =] theorem cftLiteralPlus_single (h : ℝ) (n : ℕ) :
    cftLiteralPlus h (Finsupp.single n 1) =
      (Real.sqrt (n * (n + 2 * h - 1)) : ℂ) • Finsupp.single (n + 1) 1 := cftChainOp_single _ n
/-- The literal paper `L₊` annihilates the lowest-weight vector `|0⟩`. -/
theorem cftLiteralPlus_single_zero (h : ℝ) : cftLiteralPlus h (Finsupp.single 0 1) = 0 := by simp
/-- Literal paper operator `L₋` from `prd.tex` (`sec:cfttheory`, before fixing `∓`/`±`). -/
noncomputable def cftLiteralMinus (h : ℝ) : Module.End ℂ (ℕ →₀ ℂ) := cftChainOp fun n ↦
  if n = 0 then 0 else (Real.sqrt ((n + 1) * (n + 2 * h)) : ℂ) • Finsupp.single (n - 1) 1
/-- Definitional expansion of `cftLiteralMinus`. -/
theorem cftLiteralMinus_def (h : ℝ) : cftLiteralMinus h = Finsupp.lsum ℂ fun n : ℕ ↦
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) (if n = 0 then 0 else
      (Real.sqrt ((n + 1) * (n + 2 * h)) : ℂ) • Finsupp.single (n - 1) 1) := by rfl
/-- Action of `cftLiteralMinus` on `|n⟩`. -/
@[simp, grind =] theorem cftLiteralMinus_single (h : ℝ) (n : ℕ) :
    cftLiteralMinus h (Finsupp.single n 1) = if n = 0 then 0 else
      (Real.sqrt ((n + 1) * (n + 2 * h)) : ℂ) • Finsupp.single (n - 1) 1 := cftChainOp_single _ n
/-- The literal paper `L₋` annihilates `|0⟩`. -/
theorem cftLiteralMinus_single_zero (h : ℝ) :
    cftLiteralMinus h (Finsupp.single 0 1) = 0 := by simp
/-- Erratum verification: for `0 < h`, literal `L±` fail the `sl(2, ℂ)` triple with `2 • L₀`. -/
theorem not_isSl2Triple_cftLiteral {h : ℝ} (hh : 0 < h) :
    ¬ IsSl2Triple ((2 : ℂ) • cftL0 h) (cftLiteralPlus h) (-cftLiteralMinus h) := fun ht ↦ by
  have h0 := congrArg (fun T : Module.End ℂ (ℕ →₀ ℂ) ↦ T (Finsupp.single 0 (1 : ℂ)) 0) ht.lie_e_f
  change ((cftLiteralPlus h * (-cftLiteralMinus h) - (-cftLiteralMinus h) * cftLiteralPlus h)
      (Finsupp.single 0 (1 : ℂ))) 0 = (((2 : ℂ) • cftL0 h) (Finsupp.single 0 (1 : ℂ))) 0 at h0
  simp [hh.ne'] at h0
private lemma cft_end_eq_of_single {A B : Module.End ℂ (ℕ →₀ ℂ)}
    (h : ∀ n : ℕ, A (Finsupp.single n (1 : ℂ)) = B (Finsupp.single n (1 : ℂ))) : A = B :=
  Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring (by simpa using h n)
private lemma ofReal_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by exact_mod_cast Real.mul_self_sqrt hx
/-- For `0 < h`, `(2 • L₀, L₊, -L₋)` is a genuine `sl(2, ℂ)` triple on `ℕ →₀ ℂ`. -/
theorem isSl2Triple_cft {h : ℝ} (hh : 0 < h) :
    IsSl2Triple ((2 : ℂ) • cftL0 h) (cftRaising h) (-cftLowering h) where
  h_ne_zero h0 := by
    have hs := congrArg (fun T : Module.End ℂ (ℕ →₀ ℂ) ↦ T (Finsupp.single 0 1) 0) h0
    simp [hh.ne'] at hs
  lie_e_f := cft_end_eq_of_single fun n ↦ by
    change (cftRaising h * (-cftLowering h) - (-cftLowering h) * cftRaising h)
        (Finsupp.single n 1) = ((2 : ℂ) • cftL0 h) (Finsupp.single n 1)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
      LinearMap.smul_apply, cftL0_single]; cases n with
    | zero =>
      simp only [cftLowering_single_zero, map_zero, neg_zero, cftRaising_single, map_smul,
        cftLowering_single_succ, Nat.cast_zero, zero_add, sub_neg_eq_add, smul_smul, add_zero]
      rw [ofReal_sqrt_mul_self (by positivity)]; congr 1; push_cast; ring
    | succ m =>
      simp only [cftLowering_single_succ, map_smul, cftRaising_single, neg_sub_neg, smul_smul,
        ← sub_smul]; congr 1; push_cast
      rw [ofReal_sqrt_mul_self (by positivity), ofReal_sqrt_mul_self (by positivity)]
      push_cast; ring
  lie_h_e_nsmul := cft_end_eq_of_single fun n ↦ by
    change ((2 : ℂ) • cftL0 h * cftRaising h - cftRaising h * ((2 : ℂ) • cftL0 h))
        (Finsupp.single n 1) = (2 • cftRaising h) (Finsupp.single n 1)
    rw [show (2 • cftRaising h) (Finsupp.single n 1) =
        (2 : ℂ) • cftRaising h (Finsupp.single n 1) by simp [two_smul]]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, cftRaising_single,
      cftL0_single, map_smul, smul_smul, ← sub_smul]; congr 1; push_cast; ring
  lie_h_f_nsmul := cft_end_eq_of_single fun n ↦ by
    change ((2 : ℂ) • cftL0 h * (-cftLowering h) - (-cftLowering h) * ((2 : ℂ) • cftL0 h))
        (Finsupp.single n 1) = (-(2 • (-cftLowering h))) (Finsupp.single n 1)
    conv_rhs => rw [LinearMap.neg_apply, two_smul, LinearMap.add_apply, LinearMap.neg_apply,
      neg_add, neg_neg]
    cases n with
    | zero =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
        LinearMap.smul_apply, cftLowering_single_zero, neg_zero, map_zero, cftL0_single,
        map_smul, smul_zero, add_zero, sub_self]
    | succ m =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
        LinearMap.smul_apply, cftLowering_single_succ, cftL0_single, map_smul, smul_smul,
        ← neg_smul, ← sub_smul, ← add_smul]; congr 1; push_cast; ring
/-- Quench Hamiltonian `H = α(L₊ + L₋)` on `D_h⁺`. -/
noncomputable def cftQuenchHam (h α : ℝ) : Module.End ℂ (ℕ →₀ ℂ) :=
  (α : ℂ) • (cftRaising h + cftLowering h)
/-- Definitional expansion of `cftQuenchHam`. -/
theorem cftQuenchHam_def (h α : ℝ) :
    cftQuenchHam h α = (α : ℂ) • (cftRaising h + cftLowering h) := by rfl
/-- Lanczos off-diagonal hopping sequence `b_n = α √(n(n + 2h - 1))` (`eq:bn`). -/
noncomputable def cftLanczosB (h α : ℝ) (n : ℕ) : ℝ :=
  α * Real.sqrt ((n : ℝ) * ((n : ℝ) + 2 * h - 1))
/-- Definitional expansion of `cftLanczosB`. -/
theorem cftLanczosB_def (h α : ℝ) (n : ℕ) :
    cftLanczosB h α n = α * Real.sqrt ((n : ℝ) * ((n : ℝ) + 2 * h - 1)) := by rfl
/-- At `n = 0`, `cftLanczosB h α 0 = 0`. -/
@[simp] theorem cftLanczosB_zero (h α : ℝ) : cftLanczosB h α 0 = 0 := by simp [cftLanczosB_def]
/-- For `0 < h` and `0 < α`, every off-diagonal Lanczos coefficient `b_{n+1}` is positive. -/
theorem cftLanczosB_pos {h α : ℝ} (hh : 0 < h) (hα : 0 < α) (n : ℕ) :
    0 < cftLanczosB h α (n + 1) := by
  rw [cftLanczosB_def]; exact mul_pos hα (Real.sqrt_pos.mpr (by push_cast; nlinarith))
/-- Action of `cftQuenchHam h α` on `|n⟩` in terms of `cftLanczosB`. -/
theorem cftQuenchHam_single (h α : ℝ) (n : ℕ) : cftQuenchHam h α (Finsupp.single n (1 : ℂ)) =
    (cftLanczosB h α (n + 1) : ℂ) • Finsupp.single (n + 1) (1 : ℂ) +
      (if n = 0 then 0 else (cftLanczosB h α n : ℂ) • Finsupp.single (n - 1) (1 : ℂ)) := by
  rw [cftQuenchHam_def, LinearMap.smul_apply, LinearMap.add_apply, smul_add, cftRaising_single,
    cftLowering_single, cftLanczosB_def, cftLanczosB_def]
  congr 1; · rw [smul_smul]; push_cast; ring_nf
  · split_ifs <;> [simp; (rw [smul_smul]; push_cast; rfl)]
/-- Truncated coordinate agreement between `cftQuenchHam` and `tridiagChainHamiltonian`. -/
theorem cftQuenchHam_re_eq_tridiagChainHamiltonian (D : ℕ) (h α : ℝ) (n i : Fin D) :
    (cftQuenchHam h α (Finsupp.single (n : ℕ) (1 : ℂ)) (i : ℕ)).re =
      (tridiagChainHamiltonian D (fun _ ↦ 0) (cftLanczosB h α) *ᵥ Pi.single n (1 : ℝ)) i := by
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    tridiagChainHamiltonian_apply, cftQuenchHam_single, Finsupp.add_apply, add_re,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
  by_cases hn0 : (n : ℕ) = 0
  · rw [ite_eq_left_iff.mpr fun h0 ↦ (h0 hn0).elim, Finsupp.zero_apply, zero_re, add_zero]
    split_ifs <;> simp only [ofReal_re, zero_re] <;> first | omega | congr 1
  · rw [ite_eq_right_iff.mpr fun h0 ↦ (hn0 h0).elim, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    split_ifs <;> simp only [ofReal_re, zero_re, add_zero, zero_add] <;> first | omega | congr 1
/-- Order-`k` Krylov subspace of the truncated `D_h⁺` chain Hamiltonian (`0 < h`, `0 < α`). -/
theorem krylovSubspace_cftTridiag_eq_span (D : ℕ) [NeZero D] {h α : ℝ} (hh : 0 < h)
    (hα : 0 < α) (k : ℕ) : Module.End.krylovSubspace (Matrix.mulVecLin
        (tridiagChainHamiltonian D (fun _ ↦ 0) (cftLanczosB h α)) : Module.End ℝ (Fin D → ℝ))
      (Pi.single (0 : Fin D) (1 : ℝ)) k = Submodule.span ℝ
        ((fun r : Fin D ↦ (Pi.single r (1 : ℝ) : Fin D → ℝ)) '' {r : Fin D | (r : ℕ) < k}) :=
  krylovSubspace_tridiagChainHamiltonian_eq_span D (fun _ ↦ 0) (cftLanczosB h α)
    fun i _ ↦ (cftLanczosB_pos hh hα i).ne'
/-- At order `k = D`, the Krylov subspace of the truncated `D_h⁺` chain is the full space `⊤`. -/
theorem krylovSubspace_cftTridiag_eq_top (D : ℕ) [NeZero D] {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    Module.End.krylovSubspace (Matrix.mulVecLin
        (tridiagChainHamiltonian D (fun _ ↦ 0) (cftLanczosB h α)) : Module.End ℝ (Fin D → ℝ))
      (Pi.single (0 : Fin D) (1 : ℝ)) D = ⊤ := by
  rw [krylovSubspace_cftTridiag_eq_span D hh hα D, eq_top_iff]; intro v _
  rw [show v = ∑ r : Fin D, v r • (Pi.single r (1 : ℝ) : Fin D → ℝ) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, r.isLt, rfl⟩)
end DiscreteSeries
/-! ### 2. Perelomov wavefunction, Schrödinger ODE, and Negative Binomial slaving -/
section WavefunctionAndSlaving
/-- Time-dependent Perelomov coherent-state Krylov wavefunction `ψ_n(t)` (`eq:psin`). -/
noncomputable def cftWavefunction (h α t : ℝ) (n : ℕ) : ℂ :=
  (Real.sqrt (Ring.multichoose (2 * h) n) : ℂ) *
    (-Complex.I * (Real.tanh (α * t) : ℂ)) ^ n * ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ)
/-- Definitional expansion of `cftWavefunction`. -/
theorem cftWavefunction_def (h α t : ℝ) (n : ℕ) : cftWavefunction h α t n =
    (Real.sqrt (Ring.multichoose (2 * h) n) : ℂ) * (-Complex.I * (Real.tanh (α * t) : ℂ)) ^ n *
      ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ) := by rfl
/-- Initial condition `ψ_n(0) = δ_{n, 0}`. -/
@[simp] theorem cftWavefunction_zero (h α : ℝ) (n : ℕ) :
    cftWavefunction h α 0 n = if n = 0 then 1 else 0 := by
  rw [cftWavefunction_def]; cases n <;> simp [zero_pow]
private lemma multichoose_succ_eq {r : ℝ} (n : ℕ) :
    ((n : ℝ) + 1) * Ring.multichoose r (n + 1) = (r + (n : ℝ)) * Ring.multichoose r n := by
  have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (n + 1)
  rw [nsmul_eq_mul, ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
    Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n, nsmul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hfac
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by linarith)
private lemma multichoose_pos_of_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < Ring.multichoose r n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have := multichoose_succ_eq (r := r) m
    nlinarith [show 0 < (r + (m : ℝ)) * Ring.multichoose r m by positivity]
private lemma ofReal_sqrt_mul_eq {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a * b = c ^ 2 * d) :
    (Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) = (c : ℂ) * (Real.sqrt d : ℂ) := by
  exact_mod_cast (by rw [← Real.sqrt_mul ha, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc])
private lemma one_sub_tanh_sq_rpow (h x : ℝ) :
    (1 - Real.tanh x ^ 2) ^ h = Real.cosh x ^ (-(2 * h)) := by
  have hc := (Real.cosh_pos x).le
  rw [Real.one_sub_tanh_sq, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hc, ← Real.rpow_mul hc]
  ring_nf
private lemma cosh_rpow_mul_self (h α t : ℝ) :
    Real.cosh (α * t) ^ (-(2 * h)) * Real.cosh (α * t) ^ (-(2 * h)) =
      Real.cosh (α * t) ^ (-(4 * h)) := by rw [← Real.rpow_add (Real.cosh_pos _)]; ring_nf
private lemma continuous_cosh_rpow (α r : ℝ) : Continuous fun t : ℝ ↦ Real.cosh (α * t) ^ r :=
  Continuous.rpow (by fun_prop) continuous_const fun _ ↦ Or.inl (Real.cosh_pos _).ne'
/-- The Perelomov wavefunction solves the Lanczos-chain Schrödinger ODE `i ∂_t ψ = H ψ`. -/
theorem hasDerivAt_cftWavefunction {h : ℝ} (hh : 0 < h) (α t : ℝ) (n : ℕ) :
    HasDerivAt (fun s ↦ cftWavefunction h α s n) (-Complex.I *
      ((if n = 0 then 0 else (cftLanczosB h α n : ℂ) * cftWavefunction h α t (n - 1)) +
        (cftLanczosB h α (n + 1) : ℂ) * cftWavefunction h α t (n + 1))) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hz : HasDerivAt (fun s : ℝ ↦ -Complex.I * (Real.tanh (α * s) : ℂ))
      (-Complex.I * (((1 - Real.tanh (α * t) ^ 2) * α : ℝ) : ℂ)) t := by
    have h1 := (Real.hasDerivAt_tanh (α * t)).comp t hu
    rw [← Real.one_sub_tanh_sq (α * t)] at h1; exact h1.ofReal_comp.const_mul (-Complex.I)
  have hrpow_c : HasDerivAt (fun s : ℝ ↦ ((Real.cosh (α * s) ^ (-(2 * h)) : ℝ) : ℂ))
      ((-(2 * h) * α * Real.tanh (α * t) * Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ) t := by
    have hc := Real.cosh_pos (α * t)
    refine ((((Real.hasDerivAt_cosh (α * t)).comp t hu).rpow_const (Or.inl hc.ne')).congr_deriv
      ?_).ofReal_comp; dsimp only [Function.comp_apply]
    rw [Real.rpow_sub hc, Real.rpow_one, Real.tanh_eq_sinh_div_cosh]; field_simp [hc.ne']
  have hb_succ : ∀ k : ℕ, (Real.sqrt (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 2 * h - 1)) : ℂ) *
      (Real.sqrt (Ring.multichoose (2 * h) (k + 1)) : ℂ) =
      (((k : ℝ) + 2 * h : ℝ) : ℂ) * (Real.sqrt (Ring.multichoose (2 * h) k) : ℂ) := fun k ↦
    ofReal_sqrt_mul_eq (by push_cast; nlinarith) (by positivity) (by
      have := multichoose_succ_eq (r := 2 * h) k; push_cast
      linear_combination ((k : ℝ) + 2 * h) * this)
  cases n with
  | zero =>
    rw [show (fun s ↦ cftWavefunction h α s 0) =
        fun s ↦ ((Real.cosh (α * s) ^ (-(2 * h)) : ℝ) : ℂ) by ext s; simp [cftWavefunction_def]]
    refine hrpow_c.congr_deriv ?_; have h0c := hb_succ 0
    simp only [Nat.cast_zero, zero_add, Ring.multichoose_zero_right, Real.sqrt_one,
      Complex.ofReal_one, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat] at h0c
    simp only [↓reduceIte, zero_add, cftLanczosB_def, cftWavefunction_def, pow_one,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination -((α : ℂ) * (Real.tanh (α * t) : ℂ) *
      ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ) * (2 * (h : ℂ))) * Complex.I_sq +
      Complex.I * (α : ℂ) * (-Complex.I * (Real.tanh (α * t) : ℂ)) *
        ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ) * h0c
  | succ m =>
    rw [show (fun s ↦ cftWavefunction h α s (m + 1)) = fun s ↦
        (Real.sqrt (Ring.multichoose (2 * h) (m + 1)) : ℂ) * (-Complex.I *
          (Real.tanh (α * s) : ℂ)) ^ (m + 1) * ((Real.cosh (α * s) ^ (-(2 * h)) : ℝ) : ℂ) by
      ext s; rw [cftWavefunction_def]]
    refine (((hz.pow (m + 1)).const_mul
      (Real.sqrt (Ring.multichoose (2 * h) (m + 1)) : ℂ)).mul hrpow_c).congr_deriv ?_
    have h1' : (Real.sqrt (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 2 * h - 1)) : ℂ) *
        (Real.sqrt (Ring.multichoose (2 * h) m) : ℂ) =
        (((m : ℝ) + 1 : ℝ) : ℂ) * (Real.sqrt (Ring.multichoose (2 * h) (m + 1)) : ℂ) :=
      ofReal_sqrt_mul_eq (by push_cast; nlinarith) (by positivity) (by
        have := multichoose_succ_eq (r := 2 * h) m; push_cast
        linear_combination -((m : ℝ) + 1) * this)
    have h2' := hb_succ (m + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, cftLanczosB_def,
      cftWavefunction_def, Pi.pow_apply, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_neg]
    set x := (Real.tanh (α * t) : ℂ); set c := ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ)
    rw [show (-Complex.I * x) ^ (m + 1 + 1) = (-Complex.I * x) ^ m * (-x ^ 2) by
      rw [pow_add, pow_two]; linear_combination (-Complex.I * x) ^ m * x ^ 2 * Complex.I_sq,
      pow_succ (-Complex.I * x) m]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat] at h1' h2'; push_cast at h1' h2' ⊢
    linear_combination Complex.I * (α : ℂ) * (-Complex.I * x) ^ m * c * h1' +
      Complex.I * (α : ℂ) * (-Complex.I * x) ^ m * (-x ^ 2) * c * h2'
/-- Exact negative-binomial occupation probability `|ψ_n(t)|^2` (`eq:nb`). -/
theorem normSq_cftWavefunction {h : ℝ} (hh : 0 < h) (α t : ℝ) (n : ℕ) :
    ‖cftWavefunction h α t n‖ ^ 2 =
      TauCeti.Probability.negativeBinomialWeightReal (2 * h) (1 - Real.tanh (α * t) ^ 2) n := by
  rw [cftWavefunction_def, TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by linarith),
    Real.rpow_eq_pow, one_sub_tanh_sq_rpow (2 * h)]
  simp only [norm_mul, norm_pow, norm_neg, norm_I, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, one_pow, one_mul, sq_abs]
  rw [← pow_mul, mul_comm n 2, pow_mul, sq_abs, show Real.cosh (α * t) ^ (-(2 * (2 * h))) =
      (Real.cosh (α * t) ^ (-(2 * h))) ^ 2 by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.cosh_pos _).le]; ring_nf,
    Real.sq_sqrt (multichoose_pos_of_pos (by linarith) n).le,
    show 1 - (1 - Real.tanh (α * t) ^ 2) = Real.tanh (α * t) ^ 2 by ring]; ring
private lemma one_sub_tanh_sq_pos (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  rw [Real.one_sub_tanh_sq]; exact one_div_pos.mpr (sq_pos_of_pos (Real.cosh_pos x))
/-- Normalization `∑' n, ‖ψ_n(t)‖^2 = 1` from the negative-binomial probability measure. -/
theorem tsum_normSq_cftWavefunction {h : ℝ} (hh : 0 < h) (α t : ℝ) :
    ∑' n : ℕ, ‖cftWavefunction h α t n‖ ^ 2 = 1 := by
  simp_rw [normSq_cftWavefunction hh]; set p := 1 - Real.tanh (α * t) ^ 2
  have hp : 0 < p := one_sub_tanh_sq_pos _
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith [sq_nonneg (Real.tanh (α * t))]
  let μ := TauCeti.Probability.negativeBinomialMeasure (2 * h) p
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by linarith) hp hp1
  have h := integral_countable (integrable_const (1 : ℝ) (μ := μ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact (tsum_congr fun n ↦ (TauCeti.Probability.negativeBinomialMeasure_real_singleton
    (by linarith) hp hp1 n).symm).trans h.symm
/-- Exact spread complexity `C(t) = 2 h sinh^2(α t)` (`eq:nb`). -/
theorem infSpreadComplexity_cftWavefunction {h : ℝ} (hh : 0 < h) (α t : ℝ) :
    infSpreadComplexity (cftWavefunction h α t) = 2 * h * Real.sinh (α * t) ^ 2 := by
  rw [infSpreadComplexity_def]; simp_rw [normSq_cftWavefunction hh]
  set p := 1 - Real.tanh (α * t) ^ 2; have hp : 0 < p := one_sub_tanh_sq_pos _
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith [sq_nonneg (Real.tanh (α * t))]
  let μ := TauCeti.Probability.negativeBinomialMeasure (2 * h) p
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by linarith) hp hp1
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) μ :=
    (integrable_map_measure aestronglyMeasurable_id measurable_from_top.aemeasurable).mp
      ((TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1).integrable le_rfl)
  have hmean : ∑' n : ℕ, (n : ℝ) * TauCeti.Probability.negativeBinomialWeightReal (2 * h) p n =
      (2 * h) * (1 - p) / p := by
    rw [← TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure (by linarith) hp hp1,
      integral_map (f := fun x : ℝ ↦ x) measurable_from_top.aemeasurable aestronglyMeasurable_id,
      integral_countable hint]
    exact tsum_congr fun n ↦ by
      rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton (by linarith) hp hp1,
        smul_eq_mul, mul_comm]
  rw [hmean, show 1 - p = Real.tanh (α * t) ^ 2 by dsimp only [p]; ring,
    show p = 1 / Real.cosh (α * t) ^ 2 from Real.one_sub_tanh_sq _, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos _).ne']
/-- Slaved spread complexity `C = 2 h τ / (1 - τ)` with `τ = tanh^2(α t)` (`eq:slaved`). -/
theorem infSpreadComplexity_cftWavefunction_tau {h : ℝ} (hh : 0 < h) (α t : ℝ) :
    let τ := Real.tanh (α * t) ^ 2
    infSpreadComplexity (cftWavefunction h α t) = 2 * h * τ / (1 - τ) := by
  intro τ; rw [infSpreadComplexity_cftWavefunction hh]; dsimp only [τ]
  rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp [(Real.cosh_pos _).ne']
/-- Survival amplitude norm `|S(t)| = cosh(α t)^(-2h)` (`eq:nb`). -/
theorem norm_infSurvivalAmplitude_cftWavefunction (h α t : ℝ) :
    ‖infSurvivalAmplitude (cftWavefunction h α t)‖ = Real.cosh (α * t) ^ (-(2 * h)) := by
  rw [infSurvivalAmplitude_def, cftWavefunction_def]
  simp [Real.norm_of_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _)]
/-- Slaved survival amplitude norm `|S(t)| = (1 - τ)^h` with `τ = tanh^2(α t)` (`eq:slaved`). -/
theorem norm_infSurvivalAmplitude_cftWavefunction_tau (h α t : ℝ) :
    ‖infSurvivalAmplitude (cftWavefunction h α t)‖ = (1 - Real.tanh (α * t) ^ 2) ^ h := by
  rw [norm_infSurvivalAmplitude_cftWavefunction, one_sub_tanh_sq_rpow]
/-- Negative-binomial parameter `τ`-indexed wavefunction `ψ_n(τ)`. -/
noncomputable def cftWavefunctionTau (h τ : ℝ) (n : ℕ) : ℂ :=
  (Real.sqrt (Ring.multichoose (2 * h) n) : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) ^ n *
    (((1 - τ) ^ h : ℝ) : ℂ)
/-- Definitional expansion of `cftWavefunctionTau`. -/
theorem cftWavefunctionTau_def (h τ : ℝ) (n : ℕ) : cftWavefunctionTau h τ n =
    (Real.sqrt (Ring.multichoose (2 * h) n) : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) ^ n *
      (((1 - τ) ^ h : ℝ) : ℂ) := by rfl
/-- For `0 ≤ α * t`, `cftWavefunction h α t` factors cleanly through `τ = tanh^2(α t)`. -/
theorem cftWavefunction_eq_cftWavefunctionTau {h α t : ℝ} (hat : 0 ≤ α * t) (n : ℕ) :
    cftWavefunction h α t n = cftWavefunctionTau h (Real.tanh (α * t) ^ 2) n := by
  rw [cftWavefunction_def, cftWavefunctionTau_def, Real.sqrt_sq (Real.tanh_nonneg hat),
    one_sub_tanh_sq_rpow]
/-- Truncation of a semi-infinite Krylov wavefunction onto `ZMod D` sites `0, ..., D - 1`. -/
def cftTruncatedState (D : ℕ) (ψ : ℕ → ℂ) (x : ZMod D) : ℂ := ψ x.val
/-- Definitional expansion of `cftTruncatedState`. -/
theorem cftTruncatedState_def (D : ℕ) (ψ : ℕ → ℂ) (x : ZMod D) :
    cftTruncatedState D ψ x = ψ x.val := by rfl
/-- Entrywise evaluation of `cftTruncatedState`. -/
@[simp, grind =] theorem cftTruncatedState_apply (D : ℕ) (ψ : ℕ → ℂ) (x : ZMod D) :
    cftTruncatedState D ψ x = ψ x.val := by rfl
/-- Slaved Wigner negativity profile `𝔑_h(τ)` on the `D`-site truncated chain (`eq:slaved`). -/
noncomputable def cftNegativity (D : ℕ) [NeZero D] (h τ : ℝ) : ℝ :=
  wignerNegativity D (cftTruncatedState D (cftWavefunctionTau h τ))
/-- Definitional expansion of `cftNegativity`. -/
theorem cftNegativity_def (D : ℕ) [NeZero D] (h τ : ℝ) : cftNegativity D h τ =
    wignerNegativity D (cftTruncatedState D (cftWavefunctionTau h τ)) := by rfl
/-- Time-dependent CFT Wigner negativity curve `N_D(t)`. -/
noncomputable def cftNegativityCurve (D : ℕ) [NeZero D] (h α t : ℝ) : ℝ :=
  wignerNegativity D (cftTruncatedState D (cftWavefunction h α t))
/-- Definitional expansion of `cftNegativityCurve`. -/
theorem cftNegativityCurve_def (D : ℕ) [NeZero D] (h α t : ℝ) : cftNegativityCurve D h α t =
    wignerNegativity D (cftTruncatedState D (cftWavefunction h α t)) := by rfl
/-- Time-dependent CFT normalized Wigner negativity curve `χ_D(t) = N_D(t) / |S(t)|`. -/
noncomputable def cftChiCurve (D : ℕ) [NeZero D] (h α t : ℝ) : ℝ :=
  normalizedNegativity (cftNegativityCurve D h α t) (infSurvivalAmplitude (cftWavefunction h α t))
/-- Definitional expansion of `cftChiCurve`. -/
theorem cftChiCurve_def (D : ℕ) [NeZero D] (h α t : ℝ) : cftChiCurve D h α t =
    normalizedNegativity (cftNegativityCurve D h α t)
      (infSurvivalAmplitude (cftWavefunction h α t)) := by rfl
private lemma cftTruncatedState_zero (D : ℕ) (h α : ℝ) :
    cftTruncatedState D (cftWavefunction h α 0) = Pi.single (0 : ZMod D) (1 : ℂ) := by
  ext x; rw [cftTruncatedState_apply, cftWavefunction_zero, Pi.single_apply]
  by_cases hx : x = 0 <;> simp [hx]
/-- At `t = 0`, `cftNegativityCurve D h α 0 = 1` for odd `D`. -/
@[simp] theorem cftNegativityCurve_zero (D : ℕ) [NeZero D] (hD : Odd D) (h α : ℝ) :
    cftNegativityCurve D h α 0 = 1 := by
  rw [cftNegativityCurve_def, cftTruncatedState_zero, wignerNegativity_basisVec D hD 0]
/-- At `t = 0`, `cftChiCurve D h α 0 = 1` for odd `D`. -/
@[simp] theorem cftChiCurve_zero (D : ℕ) [NeZero D] (hD : Odd D) (h α : ℝ) :
    cftChiCurve D h α 0 = 1 := by
  rw [cftChiCurve_def, normalizedNegativity_def, cftNegativityCurve_zero D hD,
    norm_infSurvivalAmplitude_cftWavefunction]; simp
/-- Exact slaving of Wigner negativity `N_D(t) = 𝔑_h(tanh^2(α t))` (`prop:slave`, `eq:slaved`). -/
theorem cftNegativityCurve_eq_slaved (D : ℕ) [NeZero D] {h α t : ℝ} (hat : 0 ≤ α * t) :
    cftNegativityCurve D h α t = cftNegativity D h (Real.tanh (α * t) ^ 2) := by
  rw [cftNegativityCurve_def, cftNegativity_def]; exact congrArg (wignerNegativity D)
    (funext fun x ↦ cftWavefunction_eq_cftWavefunctionTau hat x.val)
/-- Exact slaving of normalized negativity `χ_D(t) = 𝔑_h(τ)(1 - τ)^{-h}` (`eq:slaved`). -/
theorem cftChiCurve_eq_slaved (D : ℕ) [NeZero D] {h α t : ℝ} (hat : 0 ≤ α * t) :
    let τ := Real.tanh (α * t) ^ 2
    cftChiCurve D h α t = cftNegativity D h τ * (1 - τ) ^ (-h) := by
  intro τ; rw [cftChiCurve_def, normalizedNegativity_def, cftNegativityCurve_eq_slaved D hat,
    norm_infSurvivalAmplitude_cftWavefunction_tau, div_eq_mul_inv,
    ← Real.rpow_neg (one_sub_tanh_sq_pos _).le]
end WavefunctionAndSlaving
/-! ### 3. Small-time `h α^2` degeneracy (`sec:cftdeg`) -/
section SmallTimeDegeneracy
private lemma tendsto_sinh_mul_div_zero (α : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sinh (α * t) / t) (𝓝[≠] 0) (𝓝 α) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh (α * s)) α 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sinh (α * 0)).comp 0 ((hasDerivAt_id 0).const_mul α)
  exact hd.tendsto_slope_zero.congr fun t ↦ by simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
/-- Small-time spread-complexity degeneracy: `C(t) / t^2 → 2 h α^2` (`sec:cftdeg`). -/
theorem tendsto_infSpreadComplexity_cft_div_sq {h : ℝ} (hh : 0 < h) (α : ℝ) :
    Tendsto (fun t : ℝ ↦ infSpreadComplexity (cftWavefunction h α t) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * h * α ^ 2)) := by
  rw [show (fun t ↦ infSpreadComplexity (cftWavefunction h α t) / t ^ 2) =
      fun t ↦ 2 * h * (Real.sinh (α * t) / t) ^ 2 by
    ext t; rw [infSpreadComplexity_cftWavefunction hh]; ring]
  simpa using ((tendsto_sinh_mul_div_zero α).pow 2).const_mul (2 * h)
/-- Small-time log-survival degeneracy: `-log |S(t)| / t^2 → h α^2` (`sec:cftdeg`). -/
theorem tendsto_neg_log_abs_cftSurvival_div_sq (h α : ℝ) :
    Tendsto (fun t : ℝ ↦ -Real.log ‖infSurvivalAmplitude (cftWavefunction h α t)‖ / t ^ 2)
      (𝓝[≠] 0) (𝓝 (h * α ^ 2)) := by
  by_cases hα : α = 0
  · subst hα; simp [norm_infSurvivalAmplitude_cftWavefunction]
  · have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, Real.sinh (α * t) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.sinh_ne_zero.mpr (mul_ne_zero hα ht)
    have hlog1p : Tendsto (fun y : ℝ ↦ Real.log (1 + y) / y) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) 1 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num) using 1 <;> simp
      exact hd.tendsto_slope_zero.congr fun y ↦ by simp [div_eq_mul_inv, mul_comm]
    have hsinh_nhds : Tendsto (fun t : ℝ ↦ Real.sinh (α * t) ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : Continuous fun t : ℝ ↦ Real.sinh (α * t) ^ 2 := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
        hev.mono fun _ ht ↦ pow_ne_zero 2 ht⟩
    refine (((hlog1p.comp hsinh_nhds).mul ((tendsto_sinh_mul_div_zero α).pow 2)).const_mul h
      |>.congr' ?_).trans (by simp); filter_upwards [hev] with t ht
    rw [norm_infSurvivalAmplitude_cftWavefunction, Real.log_rpow (Real.cosh_pos _),
      show -(-(2 * h) * Real.log (Real.cosh (α * t))) / t ^ 2 =
        h * (2 * Real.log (Real.cosh (α * t))) / t ^ 2 by ring,
      show 2 * Real.log (Real.cosh (α * t)) = Real.log (1 + Real.sinh (α * t) ^ 2) by
        rw [show 1 + Real.sinh (α * t) ^ 2 = Real.cosh (α * t) ^ 2 by
          linarith [Real.cosh_sq_sub_sinh_sq (α * t)], Real.log_pow]; ring]
    dsimp only [Function.comp_apply]; field_simp [ht]
end SmallTimeDegeneracy
/-! ### 4. Constructive measurable parameter recovery, `cor:symm`, and `rem:floor` -/
section ParameterRecoveryAndSymmetry
/-- Spread complexity trajectory `t ↦ C(t)` on `(ℝ → ℝ)`. -/
noncomputable def cftSpreadCurve (h α : ℝ) : ℝ → ℝ := fun t ↦
  infSpreadComplexity (cftWavefunction h α t)
/-- Definitional expansion of `cftSpreadCurve`. -/
theorem cftSpreadCurve_def (h α : ℝ) :
    cftSpreadCurve h α = fun t ↦ infSpreadComplexity (cftWavefunction h α t) := by rfl
/-- Pointwise evaluation of `cftSpreadCurve`. -/
@[simp, grind =] theorem cftSpreadCurve_apply (h α t : ℝ) :
    cftSpreadCurve h α t = infSpreadComplexity (cftWavefunction h α t) := by rfl
/-- Survival amplitude norm trajectory `t ↦ |S(t)|` on `(ℝ → ℝ)`. -/
noncomputable def cftSurvivalCurve (h α : ℝ) : ℝ → ℝ := fun t ↦
  ‖infSurvivalAmplitude (cftWavefunction h α t)‖
/-- Definitional expansion of `cftSurvivalCurve`. -/
theorem cftSurvivalCurve_def (h α : ℝ) :
    cftSurvivalCurve h α = fun t ↦ ‖infSurvivalAmplitude (cftWavefunction h α t)‖ := by rfl
/-- Pointwise evaluation of `cftSurvivalCurve`. -/
@[simp, grind =] theorem cftSurvivalCurve_apply (h α t : ℝ) :
    cftSurvivalCurve h α t = ‖infSurvivalAmplitude (cftWavefunction h α t)‖ := by rfl
private lemma measurable_cftWavefunction_uncurry (t : ℝ) (n : ℕ) :
    Measurable fun θ : ℝ × ℝ ↦ cftWavefunction θ.1 θ.2 t n := by
  have hm_mc : ∀ k : ℕ, Measurable fun r : ℝ ↦ Ring.multichoose r k := fun k ↦ by
    induction k with
    | zero => simp [measurable_const]
    | succ m ih =>
      rw [show (fun r : ℝ ↦ Ring.multichoose r (m + 1)) =
          fun r : ℝ ↦ ((r + (m : ℝ)) * Ring.multichoose r m) / ((m : ℝ) + 1) by
        ext r; exact eq_div_of_mul_eq (by positivity)
          (by rw [mul_comm]; exact multichoose_succ_eq m)]
      exact ((measurable_id.add measurable_const).mul ih).div_const _
  have hm1 : Measurable fun θ : ℝ × ℝ ↦ (Real.sqrt (Ring.multichoose (2 * θ.1) n) : ℂ) :=
    Complex.measurable_ofReal.comp (((hm_mc n).comp (measurable_const.mul measurable_fst)).sqrt)
  have hm2 : Measurable fun θ : ℝ × ℝ ↦ (-Complex.I * (Real.tanh (θ.2 * t) : ℂ)) ^ n :=
    (show Continuous fun α : ℝ ↦ (-Complex.I * (Real.tanh (α * t) : ℂ)) ^ n by
      fun_prop).measurable.comp measurable_snd
  have hm3 : Measurable fun θ : ℝ × ℝ ↦ ((Real.cosh (θ.2 * t) ^ (-(2 * θ.1)) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Continuous.rpow (by fun_prop) (by fun_prop)
      fun _ ↦ Or.inl (Real.cosh_pos _).ne').measurable
  simpa only [cftWavefunction_def, Pi.mul_def] using (hm1.mul hm2).mul hm3
/-- Joint measurability of `(h, α) ↦ cftSpreadCurve h α` into `ℝ → ℝ`. -/
theorem measurable_cftSpreadCurve : Measurable fun θ : ℝ × ℝ ↦ cftSpreadCurve θ.1 θ.2 := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  rw [show (fun θ : ℝ × ℝ ↦ cftSpreadCurve θ.1 θ.2 t) = fun θ : ℝ × ℝ ↦
      (∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * ‖cftWavefunction θ.1 θ.2 t n‖ ^ 2)).toReal by
    ext θ; rw [cftSpreadCurve_apply, infSpreadComplexity_def]
    have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ‖cftWavefunction θ.1 θ.2 t n‖ ^ 2 :=
      fun n ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    by_cases hs : Summable fun n : ℕ ↦ (n : ℝ) * ‖cftWavefunction θ.1 θ.2 t n‖ ^ 2
    · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
    · rw [tsum_eq_zero_of_not_summable hs, show
          (∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * ‖cftWavefunction θ.1 θ.2 t n‖ ^ 2)) = ⊤ by
        by_contra hne; apply hs
        let g : ℕ → NNReal := fun n ↦ ⟨(n : ℝ) * ‖cftWavefunction θ.1 θ.2 t n‖ ^ 2, hnn n⟩
        have hcoe : (∑' n : ℕ, (g n : ENNReal)) ≠ ⊤ := (tsum_congr fun n ↦ by
          rw [ENNReal.ofReal]; congr 1; exact (Real.toNNReal_of_nonneg (hnn n)).symm).trans_ne hne
        exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe),
        ENNReal.toReal_top]]
  exact ENNReal.measurable_toReal.comp (Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((measurable_cftWavefunction_uncurry t n).norm.pow_const 2)))
/-- Joint measurability of `(h, α) ↦ cftSurvivalCurve h α` into `ℝ → ℝ`. -/
theorem measurable_cftSurvivalCurve : Measurable fun θ : ℝ × ℝ ↦ cftSurvivalCurve θ.1 θ.2 :=
  measurable_pi_iff.mpr fun t ↦ by
    simpa only [cftSurvivalCurve_apply, infSurvivalAmplitude_def] using
      (measurable_cftWavefunction_uncurry t 0).norm
/-- Joint measurability of `(h, α) ↦ cftNegativityCurve D h α` into `ℝ → ℝ`. -/
theorem measurable_cftNegativityCurve (D : ℕ) [NeZero D] :
    Measurable fun θ : ℝ × ℝ ↦ cftNegativityCurve D θ.1 θ.2 := by
  have hc : Continuous (wignerNegativity D) := by
    have : ∀ x p : ZMod D, Continuous fun ψ : ZMod D → ℂ ↦ discreteWigner D ψ x p :=
      fun x p ↦ by simp_rw [discreteWigner_def]; fun_prop
    rw [show wignerNegativity D = fun ψ ↦
        (D : ℝ)⁻¹ * ∑ x : ZMod D, ∑ p : ZMod D, |discreteWigner D ψ x p| by
      ext ψ; rw [wignerNegativity_def]]; fun_prop
  exact measurable_pi_iff.mpr fun t ↦
    hc.measurable.comp (measurable_pi_iff.mpr fun x ↦ measurable_cftWavefunction_uncurry t x.val)
/-- Joint measurability of `(h, α) ↦ cftChiCurve D h α` into `ℝ → ℝ`. -/
theorem measurable_cftChiCurve (D : ℕ) [NeZero D] :
    Measurable fun θ : ℝ × ℝ ↦ cftChiCurve D θ.1 θ.2 := measurable_pi_iff.mpr fun t ↦ by
  rw [show (fun θ : ℝ × ℝ ↦ cftChiCurve D θ.1 θ.2 t) =
      fun θ : ℝ × ℝ ↦ cftNegativityCurve D θ.1 θ.2 t / cftSurvivalCurve θ.1 θ.2 t by
    ext θ; rw [cftChiCurve_def, normalizedNegativity_def, cftSurvivalCurve_apply]]
  exact ((measurable_cftNegativityCurve D).eval (a := t)).div
    (measurable_cftSurvivalCurve.eval (a := t))
/-- Measurable parameter recovery `(h, α)` from a spread complexity curve `C : ℝ → ℝ`. -/
noncomputable def cftRecoverFromC (C : ℝ → ℝ) : ℝ × ℝ :=
  let α := 2 * Real.arcosh (Real.sqrt (C 1 / (4 * C (2⁻¹)))); (C 1 / (2 * Real.sinh α ^ 2), α)
/-- Definitional expansion of `cftRecoverFromC`. -/
theorem cftRecoverFromC_def (C : ℝ → ℝ) : cftRecoverFromC C =
    let α := 2 * Real.arcosh (Real.sqrt (C 1 / (4 * C (2⁻¹))));
      (C 1 / (2 * Real.sinh α ^ 2), α) := by rfl
/-- Borel measurability of `cftRecoverFromC`. -/
theorem measurable_cftRecoverFromC : Measurable cftRecoverFromC := by
  have harcosh : Measurable Real.arcosh := by
    rw [show Real.arcosh = fun x : ℝ ↦ Real.log (x + Real.sqrt (x ^ 2 - 1)) by
      ext x; rw [Real.arcosh_def]]
    exact Real.measurable_log.comp
      (measurable_id.add (((measurable_id.pow_const 2).sub_const 1).sqrt))
  have h1 : Measurable fun C : ℝ → ℝ ↦ C 1 := measurable_pi_apply 1
  have hα : Measurable fun C : ℝ → ℝ ↦ 2 * Real.arcosh (Real.sqrt (C 1 / (4 * C (2⁻¹)))) :=
    measurable_const.mul (harcosh.comp ((h1.div ((measurable_pi_apply (2⁻¹)).const_mul 4)).sqrt))
  exact (h1.div (measurable_const.mul
    ((Real.continuous_sinh.measurable.comp hα).pow_const 2))).prodMk hα
/-- Exact recovery of `(h, α) ∈ (0, ∞) × (0, ∞)` from `cftSpreadCurve h α`. -/
theorem cftRecoverFromC_cftSpreadCurve {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    cftRecoverFromC (cftSpreadCurve h α) = (h, α) := by
  rw [cftRecoverFromC_def]
  have hc1 : cftSpreadCurve h α 1 = 2 * h * Real.sinh α ^ 2 := by
    simp [infSpreadComplexity_cftWavefunction hh]
  have hrat : cftSpreadCurve h α 1 / (4 * cftSpreadCurve h α (2⁻¹)) = Real.cosh (α / 2) ^ 2 := by
    rw [hc1, cftSpreadCurve_apply, infSpreadComplexity_cftWavefunction hh, ← div_eq_mul_inv,
      show Real.sinh α = 2 * Real.sinh (α / 2) * Real.cosh (α / 2) by
        conv_lhs => rw [show α = 2 * (α / 2) by ring]; exact Real.sinh_two_mul (α / 2)]
    field_simp [hh.ne', (Real.sinh_pos_iff.mpr (show 0 < α / 2 by linarith)).ne']; ring
  have hα_rec : 2 * Real.arcosh (Real.sqrt (cftSpreadCurve h α 1 /
      (4 * cftSpreadCurve h α (2⁻¹)))) = α := by
    rw [hrat, Real.sqrt_sq (Real.cosh_pos _).le, Real.arcosh_cosh_of_nonneg (by linarith)]; ring
  ext <;> dsimp only
  · rw [hα_rec, hc1]; field_simp [(Real.sinh_pos_iff.mpr hα).ne']
  · exact hα_rec
private noncomputable def cftSurvivalRatioFn (u : ℝ) : ℝ :=
  Real.log (Real.cosh (2 * u)) / Real.log (Real.cosh u)
private lemma log_cosh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.log (Real.cosh u) :=
  Real.log_pos (by simpa [Real.cosh_zero] using
    Real.strictMonoOn_cosh_Ici (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu)
private lemma strictAntiOn_cftSurvivalRatioFn : StrictAntiOn cftSurvivalRatioFn (Ioi 0) := by
  have hent : ∀ {t : ℝ}, 0 < t → t < 1 →
      0 < (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) := fun {t} ht0 ht1 ↦ by
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope
      (fun s ↦ (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s))
      (fun s ↦ Real.log (1 + s) - Real.log (1 - s)) ht0
      (fun s hs ↦ ContinuousAt.continuousWithinAt <|
        (((continuousAt_const.add continuousAt_id).mul
          ((continuousAt_const.add continuousAt_id).log (show 1 + s ≠ 0 by linarith [hs.1]))).add
        ((continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.sub continuousAt_id).log (show 1 - s ≠ 0 by linarith [hs.2])))))
      fun s hs ↦ by
        have hu : HasDerivAt (fun x ↦ 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
        have hv : HasDerivAt (fun x ↦ 1 - x) (-1) s :=
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
        exact ((hu.mul (hu.log (by linarith [hs.1]))).add
          (hv.mul (hv.log (by linarith [hs.2])))).congr_deriv (by
            field_simp [(by linarith [hs.1] : 1 + s ≠ 0), (by linarith [hs.2] : 1 - s ≠ 0)]; ring)
    simp only [add_zero, sub_zero, Real.log_one, mul_zero] at hs
    have hpos : 0 < Real.log (1 + c) - Real.log (1 - c) :=
      sub_pos.mpr (Real.log_lt_log (by linarith [hc.1, hc.2]) (by linarith [hc.1]))
    nlinarith [((eq_div_iff ht0.ne').mp hs).symm]
  rw [show cftSurvivalRatioFn =
      (fun x ↦ Real.log (Real.cosh (2 * x))) / fun x ↦ Real.log (Real.cosh x) by rfl]
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun u hu ↦ ContinuousAt.continuousWithinAt <|
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt.log
      (Real.cosh_pos _).ne').div (Real.continuous_cosh.continuousAt.log (Real.cosh_pos _).ne')
      (log_cosh_pos_of_pos hu).ne') fun u hu ↦ ?_
  rw [interior_Ioi] at hu; have hlc := log_cosh_pos_of_pos hu
  have hd1 : HasDerivAt (fun x ↦ Real.log (Real.cosh (2 * x))) (2 * Real.tanh (2 * u)) u := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_log_cosh (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)
  rw [(hd1.div (Real.hasDerivAt_log_cosh u) hlc.ne').deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hlc); set t := Real.tanh u ^ 2
  have htu : 0 < Real.tanh u := by rw [← Real.tanh_zero]; exact Real.tanh_strictMono hu
  have htanh2 : Real.tanh (2 * u) = 2 * Real.tanh u / (1 + t) := by
    rw [show 2 * u = u + u by ring, Real.tanh_add]; dsimp only [t]; ring
  have hlog2 : Real.log (Real.cosh (2 * u)) = 2 * Real.log (Real.cosh u) + Real.log (1 + t) := by
    rw [show Real.cosh (2 * u) = Real.cosh u ^ 2 * (1 + t) by
      rw [Real.cosh_two_mul]; dsimp only [t]
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]; field_simp [(Real.cosh_pos u).ne'],
      Real.log_mul (sq_pos_of_pos (Real.cosh_pos u)).ne' (by positivity), Real.log_pow]; ring
  have hlogu : Real.log (Real.cosh u) = -(2⁻¹ * Real.log (1 - t)) := by
    rw [show 1 - t = (Real.cosh u ^ 2)⁻¹ by dsimp only [t]; rw [Real.one_sub_tanh_sq, one_div],
      Real.log_inv, Real.log_pow]; ring
  rw [htanh2, hlog2, hlogu, show 2 * (2 * Real.tanh u / (1 + t)) * -(2⁻¹ * Real.log (1 - t)) -
      (2 * -(2⁻¹ * Real.log (1 - t)) + Real.log (1 + t)) * Real.tanh u =
      -(Real.tanh u / (1 + t)) * ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) by
    field_simp [(by positivity : (1 + t) ≠ 0)]; ring]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos htu (by positivity)))
    (hent (sq_pos_of_pos htu)
      (by dsimp only [t]; nlinarith [Real.abs_tanh_lt_one u, abs_of_pos htu]))
private lemma cftSurvivalRatioFn_gt_two {u : ℝ} (hu : 0 < u) : 2 < cftSurvivalRatioFn u := by
  rw [cftSurvivalRatioFn, lt_div_iff₀ (log_cosh_pos_of_pos hu)]
  calc 2 * Real.log (Real.cosh u) = Real.log (Real.cosh u ^ 2) := by rw [Real.log_pow]; ring
    _ < Real.log (Real.cosh (2 * u)) := Real.log_lt_log (sq_pos_of_pos (Real.cosh_pos u))
        (by rw [Real.cosh_two_mul]; linarith [sq_pos_of_pos (Real.sinh_pos_iff.mpr hu)])
private lemma bddAbove_survivalRatio_sublevel {r : ℝ} (hr : 2 < r) :
    BddAbove {u : ℝ | 0 < u ∧ r ≤ cftSurvivalRatioFn u} := by
  have htop : Tendsto cftSurvivalRatioFn atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (h := fun u : ℝ ↦ 2 * u / (u - Real.log 2)) ?_ ?_ ?_
    · have hdiv : Tendsto (fun u : ℝ ↦ 2 / (1 - Real.log 2 * u⁻¹)) atTop (𝓝 (2 / (1 - 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub (by
          simpa using tendsto_const_nhds.mul
            (tendsto_inv_atTop_zero : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0)))) (by norm_num)
      rw [sub_zero, div_one] at hdiv; refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu; field_simp [(by linarith : u ≠ 0)]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact (cftSurvivalRatioFn_gt_two hu).le
    · filter_upwards [eventually_gt_atTop (Real.log 2 + 1)] with u hu
      have hu0 : 0 < u := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      exact div_le_div₀ (by positivity) ((Real.log_le_log (Real.cosh_pos _) (by
          rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -(2 * u) ≤ 2 * u by linarith)])
          ).trans_eq (Real.log_exp _)) (by linarith)
        (by simpa [abs_of_pos hu0] using Real.abs_sub_log_two_le_log_cosh u)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htop.eventually (gt_mem_nhds hr))
  refine ⟨max M 0, fun u hu ↦ ?_⟩
  by_contra hgt; linarith [hM u (le_trans (le_max_left M 0) (le_of_not_ge hgt)), hu.2]
private noncomputable def cftInvSurvivalRatio (r : ℝ) : ℝ :=
  if 2 < r then sSup {u : ℝ | 0 < u ∧ r ≤ cftSurvivalRatioFn u} else 0
private lemma cftInvSurvivalRatio_apply {u : ℝ} (hu : 0 < u) :
    cftInvSurvivalRatio (cftSurvivalRatioFn u) = u := by
  have hr : 2 < cftSurvivalRatioFn u := cftSurvivalRatioFn_gt_two hu
  rw [cftInvSurvivalRatio, ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
  refine le_antisymm (csSup_le ⟨u, hu, le_rfl⟩ fun v hv ↦ ?_)
    (le_csSup (bddAbove_survivalRatio_sublevel hr) ⟨hu, le_rfl⟩)
  by_contra hlt; linarith [strictAntiOn_cftSurvivalRatioFn hu hv.1 (lt_of_not_ge hlt), hv.2]
private lemma measurable_cftInvSurvivalRatio : Measurable cftInvSurvivalRatio := by
  have hanti : AntitoneOn (fun r ↦ sSup {u : ℝ | 0 < u ∧ r ≤ cftSurvivalRatioFn u}) (Ioi 2) := by
    intro r₁ hr₁ r₂ _ hr12; dsimp only
    by_cases hne : {u : ℝ | 0 < u ∧ r₂ ≤ cftSurvivalRatioFn u}.Nonempty
    · exact csSup_le_csSup (bddAbove_survivalRatio_sublevel hr₁) hne
        fun u hu ↦ ⟨hu.1, le_trans hr12 hu.2⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact Real.sSup_nonneg fun _ hu ↦ hu.1.le
  refine measurable_of_Iio fun c ↦ ?_; rw [show cftInvSurvivalRatio ⁻¹' Iio c =
      ({r : ℝ | r ≤ 2} ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' Iio c) ∪
      (Ioi 2 ∩ (fun r : ℝ ↦ sSup {u : ℝ | 0 < u ∧ r ≤ cftSurvivalRatioFn u}) ⁻¹' Iio c) by
    ext r; simp only [mem_preimage, mem_Iio, cftInvSurvivalRatio, mem_union, mem_inter_iff,
      mem_ofPred_eq, mem_Ioi]
    by_cases hr : 2 < r <;> [simp [hr, not_le.mpr hr]; simp [hr, le_of_not_gt hr]]]
  exact (measurableSet_Iic.inter (measurable_const isOpen_Iio.measurableSet)).union <|
    Set.OrdConnected.measurableSet ⟨fun x hx _ _ z hz ↦
      ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt (hanti hx.1 (lt_of_lt_of_le hx.1 hz.1) hz.1)
        hx.2⟩⟩
/-- Measurable parameter recovery `(h, α)` from a survival-amplitude norm curve `|S| : ℝ → ℝ`. -/
noncomputable def cftRecoverFromAbsS (S : ℝ → ℝ) : ℝ × ℝ :=
  let α := 2 * cftInvSurvivalRatio ((-Real.log (S 1)) / (-Real.log (S (2⁻¹))))
  ((-Real.log (S 1)) / (2 * Real.log (Real.cosh α)), α)
/-- Borel measurability of `cftRecoverFromAbsS`. -/
theorem measurable_cftRecoverFromAbsS : Measurable cftRecoverFromAbsS := by
  have h1 : Measurable fun S : ℝ → ℝ ↦ -Real.log (S 1) :=
    (Real.measurable_log.comp (measurable_pi_apply 1)).neg
  have hα : Measurable fun S : ℝ → ℝ ↦
      2 * cftInvSurvivalRatio ((-Real.log (S 1)) / (-Real.log (S (2⁻¹)))) :=
    measurable_const.mul (measurable_cftInvSurvivalRatio.comp
      (h1.div (Real.measurable_log.comp (measurable_pi_apply (2⁻¹))).neg))
  exact (h1.div (measurable_const.mul
    (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp hα)))).prodMk hα
/-- Exact recovery of `(h, α) ∈ (0, ∞) × (0, ∞)` from `cftSurvivalCurve h α`. -/
theorem cftRecoverFromAbsS_cftSurvivalCurve {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    cftRecoverFromAbsS (cftSurvivalCurve h α) = (h, α) := by
  rw [cftRecoverFromAbsS]
  have hs1 : -Real.log (cftSurvivalCurve h α 1) = 2 * h * Real.log (Real.cosh α) := by
    rw [cftSurvivalCurve_apply, norm_infSurvivalAmplitude_cftWavefunction, mul_one,
      Real.log_rpow (Real.cosh_pos α)]; ring
  have hsh : -Real.log (cftSurvivalCurve h α (2⁻¹)) = 2 * h * Real.log (Real.cosh (α / 2)) := by
    rw [cftSurvivalCurve_apply, norm_infSurvivalAmplitude_cftWavefunction,
      show α * 2⁻¹ = α / 2 by ring, Real.log_rpow (Real.cosh_pos _)]; ring
  have hu : cftInvSurvivalRatio ((-Real.log (cftSurvivalCurve h α 1)) /
      (-Real.log (cftSurvivalCurve h α (2⁻¹)))) = α / 2 := by
    rw [hs1, hsh, mul_div_mul_left _ _ (by positivity),
      show Real.log (Real.cosh α) / Real.log (Real.cosh (α / 2)) = cftSurvivalRatioFn (α / 2) by
        rw [cftSurvivalRatioFn, show 2 * (α / 2) = α by ring],
      cftInvSurvivalRatio_apply (by positivity)]
  ext <;> dsimp only
  · rw [hu, show 2 * (α / 2) = α by ring, hs1]; field_simp [(log_cosh_pos_of_pos hα).ne']
  · rw [hu]; ring
private noncomputable def cftSin (D : ℕ) (p : ZMod D) : ℝ := Real.sin (2 * Real.pi * p.val / D)
private noncomputable def cftCos (D : ℕ) (p : ZMod D) : ℝ := Real.cos (4 * Real.pi * p.val / D)
private lemma rootOfUnity_natCast_eq_exp {D : ℕ} [NeZero D] (k : ℕ) :
    WeylHeisenberg.rootOfUnity (k : ZMod D) =
      Complex.exp (((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [WeylHeisenberg.rootOfUnity_def, ZMod.val_natCast]
  have hk : ((k % D : ℕ) : ℝ) = (k : ℝ) - ((k / D : ℕ) : ℝ) * (D : ℝ) := by
    have hcast : (k : ℝ) = ((D * (k / D) + k % D : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k D).symm
    push_cast at hcast; linarith
  have hexp1 : Complex.exp (-(((k / D : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
    rw [Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k % D : ℕ) : ℂ) / (D : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I) +
        (-(((k / D : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) by
    have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    rw [show ((k % D : ℕ) : ℂ) = (((k % D : ℕ) : ℝ) : ℂ) by push_cast; rfl, hk]
    push_cast; field_simp [hD0]; ring, Complex.exp_add, hexp1, mul_one]
private lemma re_rootOfUnity_two_mul {D : ℕ} [NeZero D] (p : ZMod D) :
    (WeylHeisenberg.rootOfUnity ((2 : ZMod D) * p)).re = cftCos D p := by
  rw [cftCos, show (2 : ZMod D) * p = ((2 * p.val : ℕ) : ZMod D) by simp,
    rootOfUnity_natCast_eq_exp, Complex.exp_ofReal_mul_I_re]; congr 1; push_cast; ring
private lemma im_rootOfUnity {D : ℕ} [NeZero D] (p : ZMod D) :
    (WeylHeisenberg.rootOfUnity p).im = cftSin D p := by
  conv_lhs => rw [← ZMod.natCast_zmod_val p]
  rw [cftSin, rootOfUnity_natCast_eq_exp, Complex.exp_ofReal_mul_I_im]
private noncomputable def cftLinearCoeff (D : ℕ) [NeZero D] : ℝ :=
  (D : ℝ)⁻¹ * ∑ p : ZMod D, |cftSin D p|
private lemma cftSin_ne_zero {D : ℕ} [NeZero D] (hD : Odd D) {p : ZMod D} (hp : p ≠ 0) :
    cftSin D p ≠ 0 := by
  intro hsin; obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hrel : 2 * (p.val : ℝ) = (n : ℝ) * (D : ℝ) := mul_left_cancel₀ Real.pi_pos.ne' (by
    have : (n : ℝ) * Real.pi * (D : ℝ) = 2 * Real.pi * (p.val : ℝ) := by
      rw [hn]; field_simp [hDpos.ne']
    linarith)
  have hp0 : 0 < p.val :=
    Nat.pos_of_ne_zero fun hv ↦ hp (ZMod.val_injective D (by simpa using hv))
  have hn0 : 0 < n := Int.cast_pos.mp
    (show (0 : ℝ) < (n : ℝ) by nlinarith [show (0 : ℝ) < 2 * (p.val : ℝ) by positivity])
  have hn2 : n < 2 := by
    have : 2 * (p.val : ℝ) < 2 * (D : ℝ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_left p.val_lt (by omega)
    exact_mod_cast (show (n : ℝ) < 2 by nlinarith)
  obtain rfl : n = 1 := by omega
  rw [Int.cast_one, one_mul] at hrel; have : 2 * p.val = D := by exact_mod_cast hrel
  obtain ⟨k, hk⟩ := hD; omega
private lemma cftLinearCoeff_pos {D : ℕ} [NeZero D] (hD : Odd D) (hD3 : 3 ≤ D) :
    0 < cftLinearCoeff D := by
  have hp1_ne : (1 : ZMod D) ≠ 0 := fun h10 ↦ by
    have hv := congrArg ZMod.val h10; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) <|
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _)
      ⟨1, Finset.mem_univ _, abs_pos.mpr (cftSin_ne_zero hD hp1_ne)⟩
private noncomputable def cftQuadProfile (D : ℕ) [NeZero D] (y : ℝ) : ℝ :=
  (D : ℝ)⁻¹ * ∑ p : ZMod D, |1 - y * cftCos D p|
private lemma zmod_val_two {D : ℕ} (hD3 : 3 ≤ D) : (2 : ZMod D).val = 2 := by
  rw [show (2 : ZMod D) = ((2 : ℕ) : ZMod D) by norm_num, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega)]
private lemma sum_cftCos_eq_zero {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) :
    ∑ p : ZMod D, cftCos D p = 0 := by
  have h2ne : (2 : ZMod D) ≠ 0 := fun h20 ↦ by
    have hv := congrArg ZMod.val h20; rw [zmod_val_two hD3, ZMod.val_zero] at hv; omega
  have hsum := congrArg Complex.re (sum_rootOfUnity_mul (D := D) 2)
  rw [ite_eq_right_iff.mpr fun h ↦ (h2ne h).elim, Complex.zero_re, Complex.re_sum] at hsum
  exact (Finset.sum_congr rfl fun p _ ↦ (re_rootOfUnity_two_mul p).symm).trans hsum
private lemma cftQuadProfile_one {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) : cftQuadProfile D 1 = 1 := by
  rw [cftQuadProfile]
  have hnn : ∀ p : ZMod D, |1 - 1 * cftCos D p| = 1 - cftCos D p := fun p ↦ by
    rw [one_mul, abs_of_nonneg]; dsimp only [cftCos]
    linarith [Real.cos_le_one (4 * Real.pi * (p.val : ℝ) / (D : ℝ))]
  simp_rw [hnn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card D,
    nsmul_eq_mul, mul_one, sum_cftCos_eq_zero hD3, sub_zero]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
private lemma one_lt_cftQuadProfile {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) {y : ℝ} (hy : 1 < y) :
    1 < cftQuadProfile D y := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∑ p : ZMod D, (1 - y * cftCos D p) = D := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cftCos_eq_zero hD3, mul_zero,
      sub_zero, Finset.sum_const, Finset.card_univ, ZMod.card D, nsmul_eq_mul, mul_one]
  have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (ZMod D)))
    (fun p _ ↦ le_abs_self (1 - y * cftCos D p))
    ⟨0, Finset.mem_univ _, by
      simp only [cftCos, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
      rw [abs_of_neg (by linarith)]; linarith⟩
  rw [cftQuadProfile]
  calc (1 : ℝ) = (D : ℝ)⁻¹ * (D : ℝ) := (inv_mul_cancel₀ hDpos.ne').symm
    _ < _ := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hDpos)
private lemma strictMonoOn_cftQuadProfile {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) :
    StrictMonoOn (cftQuadProfile D) (Ioi 1) := by
  intro y₁ hy₁ y₂ hy₂ hy12
  have hy1_gt : 1 < y₁ := hy₁; have hy2_gt : 1 < y₂ := hy₂
  set t : ℝ := (y₁ - 1) / (y₂ - 1)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have h1mt : 0 < 1 - t := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hconv : cftQuadProfile D y₁ ≤ (1 - t) * cftQuadProfile D 1 + t * cftQuadProfile D y₂ := by
    rw [cftQuadProfile, cftQuadProfile, cftQuadProfile,
      show (1 - t) * ((D : ℝ)⁻¹ * ∑ p : ZMod D, |1 - 1 * cftCos D p|) +
          t * ((D : ℝ)⁻¹ * ∑ p : ZMod D, |1 - y₂ * cftCos D p|) =
          (D : ℝ)⁻¹ * ∑ p : ZMod D, ((1 - t) * |1 - 1 * cftCos D p| +
            t * |1 - y₂ * cftCos D p|) by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg D))
    rw [show 1 - y₁ * cftCos D p = (1 - t) * (1 - 1 * cftCos D p) + t * (1 - y₂ * cftCos D p) by
      dsimp only [t]; field_simp [(by linarith : y₂ - 1 ≠ 0)]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos h1mt, abs_of_pos ht0])
  rw [cftQuadProfile_one hD3, mul_one] at hconv; nlinarith [one_lt_cftQuadProfile hD3 hy2_gt]
private noncomputable def cftInvQuadProfile (D : ℕ) [NeZero D] (z : ℝ) : ℝ :=
  if z ≤ 1 then 1 else sSup {y : ℝ | 1 ≤ y ∧ cftQuadProfile D y ≤ z}
private lemma bddAbove_quadProfile_sublevel {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) (z : ℝ) :
    BddAbove {y : ℝ | 1 ≤ y ∧ cftQuadProfile D y ≤ z} := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨max ((D : ℝ) * z + 1) 1, fun y hy ↦ ?_⟩
  have hle := Finset.single_le_sum (f := fun p : ZMod D ↦ |1 - y * cftCos D p|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (0 : ZMod D))
  simp only [cftCos, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    at hle
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1])] at hle
  have h1 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hle (by positivity)).trans hy.2) hDpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul] at h1
  exact le_trans (by linarith) (le_max_left _ _)
private lemma cftInvQuadProfile_apply {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) {y : ℝ} (hy : 1 < y) :
    cftInvQuadProfile D (cftQuadProfile D y) = y := by
  have hz : ¬ cftQuadProfile D y ≤ 1 := not_le.mpr (one_lt_cftQuadProfile hD3 hy)
  rw [cftInvQuadProfile, ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
  refine le_antisymm (csSup_le ⟨y, hy.le, le_rfl⟩ fun w hw ↦ ?_)
    (le_csSup (bddAbove_quadProfile_sublevel hD3 _) ⟨hy.le, le_rfl⟩)
  rcases eq_or_lt_of_le hw.1 with rfl | hw1
  · exact hy.le
  · by_contra hlt; linarith [strictMonoOn_cftQuadProfile hD3 hy hw1 (lt_of_not_ge hlt), hw.2]
private lemma measurable_cftInvQuadProfile {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) :
    Measurable (cftInvQuadProfile D) := Monotone.measurable fun z₁ z₂ hz12 ↦ by
  rw [cftInvQuadProfile, cftInvQuadProfile]
  have hmem1 : ∀ z : ℝ, ¬ z ≤ 1 → (1 : ℝ) ∈ {y : ℝ | 1 ≤ y ∧ cftQuadProfile D y ≤ z} :=
    fun z hz ↦ ⟨le_rfl, (cftQuadProfile_one hD3).trans_le (le_of_not_ge hz)⟩
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_csSup (bddAbove_quadProfile_sublevel hD3 z₂) (hmem1 z₂ h2)
  · linarith
  · exact csSup_le_csSup (bddAbove_quadProfile_sublevel hD3 z₂) ⟨1, hmem1 z₁ h1⟩
      fun y hy ↦ ⟨hy.1, hy.2.trans hz12⟩
private noncomputable def cftExtractA1 (f : ℝ → ℝ) : ℝ :=
  EReal.toReal (Filter.limsup
    (fun k : ℕ ↦ (((f (((k : ℝ) + 1)⁻¹) - 1) * ((k : ℝ) + 1) : ℝ) : EReal)) Filter.atTop)
private lemma measurable_cftExtractA1 : Measurable cftExtractA1 :=
  measurable_ereal_toReal.comp <| Measurable.limsup fun k ↦
    (((measurable_pi_apply (((k : ℝ) + 1)⁻¹)).sub measurable_const).mul
      measurable_const).coe_real_ereal
private noncomputable def cftExtractA2 (f : ℝ → ℝ) : ℝ :=
  let a1 := cftExtractA1 f
  EReal.toReal (Filter.limsup (fun k : ℕ ↦
    (((f (((k : ℝ) + 1)⁻¹) - 1 - a1 * ((k : ℝ) + 1)⁻¹) * ((k : ℝ) + 1) ^ 2 : ℝ) : EReal))
    Filter.atTop)
private lemma measurable_cftExtractA2 : Measurable cftExtractA2 :=
  measurable_ereal_toReal.comp <| Measurable.limsup fun k ↦
    ((((measurable_pi_apply (((k : ℝ) + 1)⁻¹)).sub measurable_const).sub
      (measurable_cftExtractA1.mul measurable_const)).mul measurable_const).coe_real_ereal
private lemma tendsto_sum_finset {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter ℝ} (s : Finset ι) {f : ι → ℝ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma tendsto_step_down_jet {f : ℝ → ℝ} {c a L : ℝ}
    (h : Tendsto (fun t : ℝ ↦ (f t - c - a * t) / t ^ 2) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ (f t - c) / t) (𝓝[>] 0) (𝓝 a) := by
  refine ((by simpa using (h.mul (continuous_id.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)).add (tendsto_const_nhds (x := a)) :
    Tendsto (fun t : ℝ ↦ (f t - c - a * t) / t ^ 2 * t + a) (𝓝[>] 0) (𝓝 a))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp [ht.ne']; ring
private lemma tendsto_abs_div_sq {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun t : ℝ ↦ f t / t ^ 2) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ |f t| / t ^ 2) (𝓝[>] 0) (𝓝 |L|) := by
  refine h.abs.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [abs_div, abs_of_pos (sq_pos_of_pos ht)]
private lemma tendsto_tanh_mul_div_zero (α : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.tanh (α * t) / t) (𝓝[>] 0) (𝓝 α) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.tanh (α * s)) α 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_tanh (α * 0)).comp 0 ((hasDerivAt_id 0).const_mul α)
  exact (hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr
    fun t ↦ by simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
private lemma tendsto_cosh_rpow_sub_one_div_sq (α r : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.cosh (α * t) ^ r - 1) / t ^ 2) (𝓝[>] 0) (𝓝 ((r / 2) * α ^ 2)) := by
  by_cases hα : α = 0
  · subst hα; simp
  · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sinh (α * t) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.sinh_ne_zero.mpr (mul_ne_zero hα ht.ne')
    have hrpow : Tendsto (fun u : ℝ ↦ ((1 + u) ^ (r / 2) - 1) / u) (𝓝[≠] 0) (𝓝 (r / 2)) := by
      have hd : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (r / 2)) (r / 2) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (Or.inl (by norm_num))).congr_deriv
          (by simp)
      exact hd.tendsto_slope_zero.congr fun u ↦ by simp [div_eq_mul_inv, mul_comm]
    have hsinh_nhds : Tendsto (fun t : ℝ ↦ Real.sinh (α * t) ^ 2) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using ((show Continuous fun t : ℝ ↦ Real.sinh (α * t) ^ 2 by fun_prop).tendsto
          0).mono_left nhdsWithin_le_nhds, hev.mono fun _ ht ↦ pow_ne_zero 2 ht⟩
    refine ((hrpow.comp hsinh_nhds).mul (((tendsto_sinh_mul_div_zero α).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).pow 2)).congr' ?_
    filter_upwards [hev] with t ht; dsimp only [Function.comp_apply]
    rw [show (1 + Real.sinh (α * t) ^ 2) ^ (r / 2) = Real.cosh (α * t) ^ r by
      rw [show 1 + Real.sinh (α * t) ^ 2 = Real.cosh (α * t) ^ 2 by
        linarith [Real.cosh_sq_sub_sinh_sq (α * t)],
        ← Real.rpow_natCast, ← Real.rpow_mul (Real.cosh_pos _).le]; ring_nf]; field_simp [ht]
private lemma tendsto_cosh_rpow_mul_tanh_sub_div_sq {h α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ (Real.cosh (α * t) ^ (-(4 * h)) * Real.tanh (α * t) - α * t) / t ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have habs_tanh : ∀ {u : ℝ}, 0 < u → |Real.tanh u - u| ≤ Real.tanh u ^ 2 * u := fun {u} hu ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Real.tanh s - s)
      (fun s ↦ -Real.tanh s ^ 2) hu (by fun_prop) fun s _ ↦
        ((Real.hasDerivAt_tanh s).sub (hasDerivAt_id s)).congr_deriv
          (by rw [← Real.one_sub_tanh_sq s]; ring)
    simp only [Real.tanh_zero, sub_self, sub_zero] at hslope
    have htc : 0 < Real.tanh c := by rw [← Real.tanh_zero]; exact Real.tanh_strictMono hc.1
    have hlt : Real.tanh c < Real.tanh u := Real.tanh_strictMono hc.2
    rw [show Real.tanh u - u = -(Real.tanh c ^ 2 * u) by
        have := ((eq_div_iff hu.ne').mp hslope).symm; linarith,
      abs_neg, abs_of_pos (mul_pos (sq_pos_of_pos htc) hu)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
      rw [abs_of_pos htc, abs_of_pos (htc.trans hlt)]; exact hlt.le)) hu.le
  have ht1 : Tendsto (fun t : ℝ ↦ (Real.tanh (α * t) - α * t) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hbd : Tendsto (fun t : ℝ ↦ (Real.tanh (α * t) / t) ^ 2 * (α * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_tanh_mul_div_zero α).pow 2).mul
        (((show Continuous fun t : ℝ ↦ α * t by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht)]
    exact (div_le_div_of_nonneg_right (habs_tanh (mul_pos hα ht)) (sq_nonneg t)).trans_eq
      (by field_simp [ht.ne'])
  have ht2 : Tendsto (fun t : ℝ ↦
      ((Real.cosh (α * t) ^ (-(4 * h)) - 1) / t ^ 2) * Real.tanh (α * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_cosh_rpow_sub_one_div_sq α (-(4 * h))).mul
      (((show Continuous fun t : ℝ ↦ Real.tanh (α * t) by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds)
  simpa using (ht2.add ht1).congr fun t ↦ by ring
private noncomputable def cftWignerTerm (D : ℕ) (h α t : ℝ) (x p a b : ZMod D) : ℝ :=
  (star (cftTruncatedState D (cftWavefunction h α t) a) *
    woottersPhasePointOp D x p a b * cftTruncatedState D (cftWavefunction h α t) b).re
private lemma cftWignerTerm_symm {D : ℕ} [NeZero D] (h α t : ℝ) (x p a b : ZMod D) :
    cftWignerTerm D h α t x p b a = cftWignerTerm D h α t x p a b := by
  dsimp only [cftWignerTerm]
  have hA : star (woottersPhasePointOp D x p b a) = woottersPhasePointOp D x p a b := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (woottersPhasePointOp_conjTranspose D x p) a) b
  rw [← Complex.conj_re, ← RCLike.star_def, star_mul, star_mul, star_star, hA]; ring_nf
private lemma discreteWigner_eq_sum_cftWignerTerm {D : ℕ} [NeZero D] (h α t : ℝ) (x p : ZMod D) :
    discreteWigner D (cftTruncatedState D (cftWavefunction h α t)) x p =
      ∑ ab : ZMod D × ZMod D, cftWignerTerm D h α t x p ab.1 ab.2 := by
  rw [discreteWigner_def, ← Fintype.sum_prod_type', Complex.re_sum]; rfl
private lemma tendsto_cftWignerTerm_div_sq {D : ℕ} {h α : ℝ} (x p a b : ZMod D)
    (hge3 : a + b = 2 * x - 1 → 3 ≤ a.val + b.val) :
    Tendsto (fun t : ℝ ↦ cftWignerTerm D h α t x p a b / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  dsimp only [cftWignerTerm]
  by_cases hab : a + b = 2 * x - 1
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, a.val + b.val = k + 3 :=
      ⟨a.val + b.val - 3, by have := hge3 hab; omega⟩
    have hc2 : Continuous fun t : ℝ ↦ |Real.tanh (α * t)| * |Real.tanh (α * t)| ^ k := by fun_prop
    have hnorm : Tendsto (fun t : ℝ ↦
        Real.sqrt (Ring.multichoose (2 * h) a.val) * Real.sqrt (Ring.multichoose (2 * h) b.val) *
          Real.cosh (α * t) ^ (-(4 * h)) * (|Real.tanh (α * t) / t| ^ 2 *
            (|Real.tanh (α * t)| * |Real.tanh (α * t)| ^ k))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((((continuous_cosh_rpow α (-(4 * h))).tendsto 0).mono_left
        nhdsWithin_le_nhds).const_mul _).mul ((((tendsto_tanh_mul_div_zero α).abs).pow 2).mul
          ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds)))
    have hp_lim : Tendsto (fun t : ℝ ↦ (star (cftWavefunction h α t a.val) *
        cftWavefunction h α t b.val) / ((t : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| hnorm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [cftWavefunction_def, cftWavefunction_def, norm_div]
      simp only [norm_mul, norm_star, norm_pow, norm_neg, norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _), abs_of_pos ht, abs_div]
      rw [← cosh_rpow_mul_self h α t, show (|Real.tanh (α * t)| / t) ^ 2 * (|Real.tanh (α * t)| *
          |Real.tanh (α * t)| ^ k) = (|Real.tanh (α * t)| ^ a.val *
            |Real.tanh (α * t)| ^ b.val) / t ^ 2 by
        rw [← pow_add, hk, show |Real.tanh (α * t)| ^ (k + 3) =
          |Real.tanh (α * t)| ^ 2 * |Real.tanh (α * t)| * |Real.tanh (α * t)| ^ k by ring]
        field_simp [ht.ne']]; ring
    have hm := hp_lim.mul_const (WeylHeisenberg.rootOfUnity (p * (a - b)))
    rw [zero_mul] at hm; refine ((Complex.continuous_re.tendsto 0).comp hm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; dsimp only [Function.comp_apply]
    rw [woottersPhasePointOp_apply, ite_eq_left_iff.mpr fun h ↦ (h hab).elim,
      cftTruncatedState_apply, cftTruncatedState_apply, ← Complex.ofReal_pow,
      ← Complex.div_ofReal_re]; congr 1; ring
  · simp [woottersPhasePointOp_apply, hab]
private lemma tendsto_discreteWigner_sub_sum_div_sq {D : ℕ} [NeZero D] {h α : ℝ} (x p : ZMod D)
    (S : Finset (ZMod D × ZMod D))
    (hge3 : ∀ ab ∉ S, ab.1 + ab.2 = 2 * x - 1 → 3 ≤ ab.1.val + ab.2.val) :
    Tendsto (fun t : ℝ ↦ (discreteWigner D (cftTruncatedState D (cftWavefunction h α t)) x p -
        ∑ ab ∈ S, cftWignerTerm D h α t x p ab.1 ab.2) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ ↦ ∑ ab ∈ (Finset.univ : Finset (ZMod D × ZMod D)) \ S,
      cftWignerTerm D h α t x p ab.1 ab.2 / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_sum_finset ((Finset.univ : Finset (ZMod D × ZMod D)) \ S)
      (f := fun ab t ↦ cftWignerTerm D h α t x p ab.1 ab.2 / t ^ 2) (g := fun _ ↦ (0 : ℝ))
      fun ab hab ↦ tendsto_cftWignerTerm_div_sq x p ab.1 ab.2
        (hge3 ab (Finset.mem_sdiff.mp hab).2)
  exact hs.congr fun t ↦ by
    rw [discreteWigner_eq_sum_cftWignerTerm, ← Finset.sum_sdiff (Finset.subset_univ S),
      add_sub_cancel_right, Finset.sum_div]
private lemma zmod_inv_two_eq_iff {D : ℕ} (hD : Odd D) (x c : ZMod D) :
    2 * x = c ↔ x = ((isUnit_two_zmod_of_odd hD).unit⁻¹ : (ZMod D)ˣ) * c := by
  let u := (isUnit_two_zmod_of_odd hD).unit; have hu : (u : ZMod D) = 2 := by simp [u]
  exact ⟨fun h ↦ calc x = (u⁻¹ * u : (ZMod D)ˣ) * x := by simp
      _ = _ := by rw [Units.val_mul, mul_assoc, hu, h],
    fun h ↦ calc 2 * x = (u * u⁻¹ : (ZMod D)ˣ) * c := by rw [← hu, h, Units.val_mul, mul_assoc]
      _ = c := by simp⟩
private lemma cftWignerTerm_of_add_eq {D : ℕ} {h α t : ℝ} {x p a b : ZMod D}
    (hab : a + b = 2 * x - 1) : cftWignerTerm D h α t x p a b =
      (Real.sqrt (Ring.multichoose (2 * h) a.val) * Real.sqrt (Ring.multichoose (2 * h) b.val) *
        Real.cosh (α * t) ^ (-(4 * h)) * Real.tanh (α * t) ^ (a.val + b.val)) *
      (Complex.I ^ a.val * (-Complex.I) ^ b.val *
        WeylHeisenberg.rootOfUnity (p * (a - b))).re := by
  rw [cftWignerTerm, woottersPhasePointOp_apply, ite_eq_left_iff.mpr fun h0 ↦ (h0 hab).elim,
    cftTruncatedState_apply, cftTruncatedState_apply, cftWavefunction_def, cftWavefunction_def]
  set r : ℂ := ((Real.sqrt (Ring.multichoose (2 * h) a.val) *
    Real.sqrt (Ring.multichoose (2 * h) b.val) * Real.cosh (α * t) ^ (-(4 * h)) *
    Real.tanh (α * t) ^ (a.val + b.val) : ℝ) : ℂ)
  have hmul : star ((Real.sqrt (Ring.multichoose (2 * h) a.val) : ℂ) *
        (-Complex.I * (Real.tanh (α * t) : ℂ)) ^ a.val *
        ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ)) * WeylHeisenberg.rootOfUnity (p * (a - b)) *
      ((Real.sqrt (Ring.multichoose (2 * h) b.val) : ℂ) *
        (-Complex.I * (Real.tanh (α * t) : ℂ)) ^ b.val *
        ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ)) =
      r * (Complex.I ^ a.val * (-Complex.I) ^ b.val *
        WeylHeisenberg.rootOfUnity (p * (a - b))) := by
    simp only [star_mul, star_pow, RCLike.star_def, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal, mul_pow]
    rw [show r = (Real.sqrt (Ring.multichoose (2 * h) a.val) : ℂ) *
        (Real.sqrt (Ring.multichoose (2 * h) b.val) : ℂ) *
        ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ) * ((Real.cosh (α * t) ^ (-(2 * h)) : ℝ) : ℂ) *
        ((Real.tanh (α * t) : ℂ) ^ a.val * (Real.tanh (α * t) : ℂ) ^ b.val) by
      simp only [r, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← cosh_rpow_mul_self h α t,
        pow_add]; push_cast; ring]
    ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
private lemma tendsto_cftNegativityCurve_jet {D : ℕ} [NeZero D] (hD : Odd D) (hD5 : 5 ≤ D)
    {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    let A₁ := 2 * cftLinearCoeff D * Real.sqrt (2 * h) * α
    let A₂ := 2 * h * α ^ 2 * (cftQuadProfile D (Real.sqrt (2 + h⁻¹)) - 1)
    Tendsto (fun t : ℝ ↦ (cftNegativityCurve D h α t - 1) / t) (𝓝[>] 0) (𝓝 A₁) ∧
      Tendsto (fun t : ℝ ↦ (cftNegativityCurve D h α t - 1 - A₁ * t) / t ^ 2)
        (𝓝[>] 0) (𝓝 A₂) := by
  intro A₁ A₂
  let W t x p := discreteWigner D (cftTruncatedState D (cftWavefunction h α t)) x p
  let x₀ : ZMod D := ((isUnit_two_zmod_of_odd hD).unit⁻¹ : (ZMod D)ˣ) * 1
  let x₂ : ZMod D := ((isUnit_two_zmod_of_odd hD).unit⁻¹ : (ZMod D)ˣ) * 3
  have h1val : (1 : ZMod D).val = 1 := ZMod.val_one'' (by omega)
  have h2val : (2 : ZMod D).val = 2 := zmod_val_two (by omega)
  have h2x0 : 2 * x₀ - 1 = 0 := by linear_combination (zmod_inv_two_eq_iff hD x₀ 1).mpr rfl
  have h2x1 : 2 * (1 : ZMod D) - 1 = 1 := by ring
  have h2x2 : 2 * x₂ - 1 = 2 := by linear_combination (zmod_inv_two_eq_iff hD x₂ 3).mpr rfl
  have hneZ : ∀ a b : ℕ, a < D → b < D → a ≠ b → (a : ZMod D) ≠ b := fun a b ha hb hab e ↦
    hab (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      congrArg ZMod.val e)
  have h01 : (0 : ZMod D) ≠ 1 := by simpa using hneZ 0 1 (by omega) (by omega) (by omega)
  have h02 : (0 : ZMod D) ≠ 2 := by simpa using hneZ 0 2 (by omega) (by omega) (by omega)
  have h12 : (1 : ZMod D) ≠ 2 := by simpa using hneZ 1 2 (by omega) (by omega) (by omega)
  have hmc1 : Ring.multichoose (2 * h) 1 = 2 * h := by simp
  have hmc2 : Real.sqrt (Ring.multichoose (2 * h) 2) = h * Real.sqrt (2 + h⁻¹) := by
    have hrec := multichoose_succ_eq (r := 2 * h) 1; rw [hmc1] at hrec
    rw [show Ring.multichoose (2 * h) 2 = h ^ 2 * (2 + h⁻¹) by
      rw [show Ring.multichoose (2 * h) 2 = h * (2 * h + 1) by push_cast at hrec; linarith]
      field_simp [hh.ne'], Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
  have hterm_re : ∀ (p : ZMod D) (t : ℝ),
      cftWignerTerm D h α t x₀ p 0 0 = Real.cosh (α * t) ^ (-(4 * h)) ∧
      cftWignerTerm D h α t 1 p 1 0 =
        -Real.sqrt (2 * h) * Real.cosh (α * t) ^ (-(4 * h)) * Real.tanh (α * t) * cftSin D p ∧
      cftWignerTerm D h α t x₂ p 1 1 =
        2 * h * Real.cosh (α * t) ^ (-(4 * h)) * Real.tanh (α * t) ^ 2 ∧
      cftWignerTerm D h α t x₂ p 2 0 = -(h * Real.sqrt (2 + h⁻¹) * cftCos D p) *
        Real.cosh (α * t) ^ (-(4 * h)) * Real.tanh (α * t) ^ 2 := fun p t ↦
    ⟨by rw [cftWignerTerm_of_add_eq (by rw [h2x0, add_zero])]
        simp [WeylHeisenberg.rootOfUnity_zero],
      by rw [cftWignerTerm_of_add_eq (by rw [h2x1, add_zero]), h1val, ZMod.val_zero, hmc1]
         simp [im_rootOfUnity],
      by rw [cftWignerTerm_of_add_eq (by rw [h2x2]; ring), h1val, hmc1]
         simp only [pow_one, sub_self, mul_zero, WeylHeisenberg.rootOfUnity_zero, mul_one,
           mul_neg, Complex.I_mul_I, neg_neg, Complex.one_re]
         linear_combination (Real.cosh (α * t) ^ (-(4 * h)) * Real.tanh (α * t) ^ 2) *
           (Real.mul_self_sqrt (by positivity : 0 ≤ 2 * h)),
      by rw [cftWignerTerm_of_add_eq (by rw [h2x2, add_zero]), h2val, ZMod.val_zero, hmc2]
         simp [mul_comm p 2, re_rootOfUnity_two_mul]; ring⟩
  have hdisj : ∀ (k : ℕ) (S : Finset (ZMod D × ZMod D)), k < D →
      (∀ a b : ℕ, a + b = k → ((a : ZMod D), (b : ZMod D)) ∈ S) →
      ∀ ab ∉ S, ab.1 + ab.2 = (k : ZMod D) → 3 ≤ ab.1.val + ab.2.val :=
    fun k S hk hS ab hab hs ↦ by
      by_contra hlt
      have hv : (ab.1 + ab.2).val = ab.1.val + ab.2.val := by
        rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
      rw [hs, ZMod.val_natCast, Nat.mod_eq_of_lt hk] at hv
      exact hab (by simpa [ZMod.natCast_zmod_val] using hS ab.1.val ab.2.val hv.symm)
  have hx0_lim : ∀ p : ZMod D,
      Tendsto (fun t : ℝ ↦ (|W t x₀ p| - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (-(2 * h * α ^ 2))) := fun p ↦ by
    have hrem := (tendsto_discreteWigner_sub_sum_div_sq (h := h) (α := α) x₀ p {(0, 0)}
      fun ab hab hs ↦ hdisj 0 {(0, 0)} (by omega) (fun a b _ ↦ by
        simp [show a = 0 by omega, show b = 0 by omega]) ab hab (by simpa [h2x0] using hs)).congr
      fun t ↦ by rw [Finset.sum_singleton, (hterm_re p t).1]
    have hw_lim : Tendsto (fun t : ℝ ↦ W t x₀ p) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun t : ℝ ↦ W t x₀ p := by
        dsimp only [W]; simp_rw [discreteWigner_def, cftTruncatedState_apply, cftWavefunction_def]
        have := continuous_cosh_rpow α (-(2 * h)); fun_prop
      simpa [show W 0 x₀ p = 1 by
        dsimp only [W]; rw [cftTruncatedState_zero, discreteWigner_basisVec, mul_zero, eq_comm,
          h2x0, ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim]] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsum := hrem.add (tendsto_cosh_rpow_sub_one_div_sq α (-(4 * h)))
    rw [zero_add, show -(4 * h) / 2 * α ^ 2 = -(2 * h * α ^ 2) by ring] at hsum
    refine hsum.congr' ?_; filter_upwards [hw_lim.eventually (lt_mem_nhds zero_lt_one)] with t ht
    dsimp only [W] at ht ⊢; rw [abs_of_pos ht]; ring
  have hx1_lim : ∀ p : ZMod D, Tendsto (fun t : ℝ ↦
      (|W t 1 p| - 2 * Real.sqrt (2 * h) * α * |cftSin D p| * t) / t ^ 2) (𝓝[>] 0) (𝓝 0) :=
    fun p ↦ by
    have hrem := (tendsto_discreteWigner_sub_sum_div_sq (h := h) (α := α) 1 p {(0, 1), (1, 0)}
      fun ab hab hs ↦ hdisj 1 {(0, 1), (1, 0)} (by omega) (fun a b _ ↦ by
        rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp) ab hab (by simpa [Nat.cast_one] using hs.trans h2x1)).congr fun t ↦ by
        rw [Finset.sum_pair (fun e ↦ h01 (congrArg Prod.fst e)),
          cftWignerTerm_symm h α t 1 p 1 0, (hterm_re p t).2.1]
    have hw_lin : Tendsto (fun t : ℝ ↦
        (W t 1 p - (-2 * Real.sqrt (2 * h) * α * cftSin D p * t)) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hsum := hrem.add ((tendsto_cosh_rpow_mul_tanh_sub_div_sq (h := h) hα).const_mul
        (-2 * Real.sqrt (2 * h) * cftSin D p))
      rw [mul_zero, zero_add] at hsum; exact hsum.congr fun t ↦ by dsimp only [W]; ring
    by_cases hp : p = 0
    · subst hp; have hs0 : cftSin D 0 = 0 := by simp [cftSin]
      simpa [hs0] using tendsto_abs_div_sq
        (by simpa [hs0] using hw_lin : Tendsto (fun t : ℝ ↦ W t 1 0 / t ^ 2) (𝓝[>] 0) (𝓝 0))
    · have hw_div : Tendsto (fun t : ℝ ↦ W t 1 p / t) (𝓝[>] 0)
          (𝓝 (-2 * Real.sqrt (2 * h) * α * cftSin D p)) := by
        simpa [sub_zero] using tendsto_step_down_jet (c := 0) (by simpa [sub_zero] using hw_lin)
      have hpos_c : 0 < 2 * Real.sqrt (2 * h) * α := by positivity
      rcases lt_trichotomy (cftSin D p) 0 with hs_neg | hs_eq | hs_pos
      · refine hw_lin.congr' ?_; filter_upwards [self_mem_nhdsWithin, hw_div.eventually
          (lt_mem_nhds (by nlinarith : 0 < -2 * Real.sqrt (2 * h) * α * cftSin D p))] with
          t (ht : 0 < t) hd
        rw [abs_of_pos ((div_pos_iff_of_pos_right ht).mp hd), abs_of_neg hs_neg]; ring
      · exact (cftSin_ne_zero hD hp hs_eq).elim
      · have hneg := hw_lin.neg; rw [neg_zero] at hneg; refine hneg.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hw_div.eventually
          (gt_mem_nhds (by nlinarith : -2 * Real.sqrt (2 * h) * α * cftSin D p < 0))] with
          t (ht : 0 < t) hd
        rw [abs_of_neg (by nlinarith [div_mul_cancel₀ (W t 1 p) ht.ne'] : W t 1 p < 0),
          abs_of_pos hs_pos]; ring
  have hx2_lim : ∀ p : ZMod D, Tendsto (fun t : ℝ ↦ |W t x₂ p| / t ^ 2) (𝓝[>] 0)
      (𝓝 (2 * h * α ^ 2 * |1 - Real.sqrt (2 + h⁻¹) * cftCos D p|)) := fun p ↦ by
    have hrem := (tendsto_discreteWigner_sub_sum_div_sq (h := h) (α := α) x₂ p
      {(0, 2), (1, 1), (2, 0)} fun ab hab hs ↦ hdisj 2 {(0, 2), (1, 1), (2, 0)} (by omega)
        (fun a b _ ↦ by rcases (by omega : (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0))
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
        ab hab (by simpa [h2x2] using hs)).congr fun t ↦ by
          rw [Finset.sum_insert (by simp [h01, h02]),
            Finset.sum_pair (fun e ↦ h12 (congrArg Prod.fst e)),
            cftWignerTerm_symm h α t x₂ p 2 0, (hterm_re p t).2.2.1, (hterm_re p t).2.2.2]
    have h1 : Tendsto (fun t : ℝ ↦ Real.cosh (α * t) ^ (-(4 * h))) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((continuous_cosh_rpow α (-(4 * h))).tendsto 0).mono_left nhdsWithin_le_nhds
    have hlead : Tendsto (fun t : ℝ ↦ (2 * h * (1 - Real.sqrt (2 + h⁻¹) * cftCos D p)) *
        (Real.cosh (α * t) ^ (-(4 * h)) * (Real.tanh (α * t) / t) ^ 2))
        (𝓝[>] 0) (𝓝 (2 * h * α ^ 2 * (1 - Real.sqrt (2 + h⁻¹) * cftCos D p))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (h1.mul ((tendsto_tanh_mul_div_zero α).pow 2)).const_mul
          (2 * h * (1 - Real.sqrt (2 + h⁻¹) * cftCos D p))
    have hw_div : Tendsto (fun t : ℝ ↦ W t x₂ p / t ^ 2) (𝓝[>] 0)
        (𝓝 (2 * h * α ^ 2 * (1 - Real.sqrt (2 + h⁻¹) * cftCos D p))) := by
      have hadd := hlead.add hrem; rw [add_zero] at hadd; refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); dsimp only [W]
      field_simp [ht.ne']; ring
    have habs := tendsto_abs_div_sq hw_div
    rwa [abs_mul, abs_of_nonneg (by positivity)] at habs
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have h2 : Tendsto (fun t : ℝ ↦ (cftNegativityCurve D h α t - 1 - A₁ * t) / t ^ 2)
      (𝓝[>] 0) (𝓝 A₂) := by
    let Sx : Finset (ZMod D) := {x₀, 1, x₂}
    have hs0 : Tendsto (fun t : ℝ ↦ ∑ p : ZMod D, (|W t x₀ p| - 1) / t ^ 2)
        (𝓝[>] 0) (𝓝 (-((D : ℝ) * (2 * h * α ^ 2)))) := by
      simpa [ZMod.card D, nsmul_eq_mul, neg_mul] using
        tendsto_sum_finset (Finset.univ : Finset (ZMod D)) fun p _ ↦ hx0_lim p
    have hs1 : Tendsto (fun t : ℝ ↦ ∑ p : ZMod D,
        (|W t 1 p| - 2 * Real.sqrt (2 * h) * α * |cftSin D p| * t) / t ^ 2) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_sum_finset (Finset.univ : Finset (ZMod D)) fun p _ ↦ hx1_lim p).trans_eq
        (congrArg 𝓝 Finset.sum_const_zero)
    have hs2 : Tendsto (fun t : ℝ ↦ ∑ p : ZMod D, |W t x₂ p| / t ^ 2) (𝓝[>] 0)
        (𝓝 ((D : ℝ) * (2 * h * α ^ 2 * cftQuadProfile D (Real.sqrt (2 + h⁻¹))))) :=
      (tendsto_sum_finset (Finset.univ : Finset (ZMod D)) fun p _ ↦ hx2_lim p).trans_eq
        (by rw [← Finset.mul_sum, cftQuadProfile]; field_simp [hDne])
    have hs_other : Tendsto (fun t : ℝ ↦ ∑ x ∈ (Finset.univ : Finset (ZMod D)) \ Sx,
        ∑ p : ZMod D, |W t x p| / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_sum_finset ((Finset.univ : Finset (ZMod D)) \ Sx) (g := fun _ ↦ (0 : ℝ))
        fun x hx ↦ (tendsto_sum_finset (Finset.univ : Finset (ZMod D)) (g := fun _ ↦ (0 : ℝ))
        fun p _ ↦ ?_).trans_eq (congrArg 𝓝 Finset.sum_const_zero)).trans_eq
        (congrArg 𝓝 Finset.sum_const_zero)
      have hn : x ∉ Sx := (Finset.mem_sdiff.mp hx).2
      simpa using tendsto_abs_div_sq (by
        simpa [W] using tendsto_discreteWigner_sub_sum_div_sq (h := h) (α := α) x p ∅
          fun ab _ hab ↦ by
            by_contra hlt
            have h2x : 2 * x = ((ab.1.val + ab.2.val + 1 : ℕ) : ZMod D) := by
              have hv : ((ab.1.val + ab.2.val : ℕ) : ZMod D) = ab.1 + ab.2 := by
                rw [← show (ab.1 + ab.2).val = ab.1.val + ab.2.val by
                  rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)], ZMod.natCast_zmod_val]
              rw [Nat.cast_add, Nat.cast_one, hv, hab]; ring
            rcases (by omega : ab.1.val + ab.2.val = 0 ∨ ab.1.val + ab.2.val = 1 ∨
                ab.1.val + ab.2.val = 2) with h0 | h1 | h2
            · rw [h0] at h2x
              exact hn (by simp [Sx, x₀, (zmod_inv_two_eq_iff hD x 1).mp (by simpa using h2x)])
            · rw [h1] at h2x
              exact hn (by simp [Sx, ((zmod_inv_two_eq_iff hD x 2).mp (by simpa using h2x)).trans
                ((zmod_inv_two_eq_iff hD 1 2).mp (by ring)).symm])
            · rw [h2] at h2x
              exact hn (by simp [Sx, x₂, (zmod_inv_two_eq_iff hD x 3).mp (by simpa using h2x)]) :
        Tendsto (fun t : ℝ ↦ W t x p / t ^ 2) (𝓝[>] 0) (𝓝 0))
    have hcomb := (((hs0.add hs1).add hs2).add hs_other).const_mul ((D : ℝ)⁻¹)
    rw [show (D : ℝ)⁻¹ * (-((D : ℝ) * (2 * h * α ^ 2)) + 0 +
        (D : ℝ) * (2 * h * α ^ 2 * cftQuadProfile D (Real.sqrt (2 + h⁻¹))) + 0) = A₂ by
      dsimp only [A₂]; field_simp [hDne]; ring] at hcomb
    refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [cftNegativityCurve_def, wignerNegativity_def]
    change _ = ((D : ℝ)⁻¹ * ∑ x : ZMod D, ∑ p : ZMod D, |W t x p| - 1 - A₁ * t) / t ^ 2
    rw [(Finset.sum_sdiff (s₁ := Sx) (s₂ := Finset.univ) (Finset.subset_univ Sx)
      (f := fun x : ZMod D ↦ ∑ p : ZMod D, |W t x p|)).symm,
      show ∑ x ∈ Sx, ∑ p : ZMod D, |W t x p| =
        (∑ p : ZMod D, |W t x₀ p|) + (∑ p : ZMod D, |W t 1 p|) + (∑ p : ZMod D, |W t x₂ p|) by
      dsimp only [Sx]
      rw [Finset.sum_insert (by simp [
          show x₀ ≠ 1 from fun e ↦ h01 (by linear_combination -h2x0 + 2 * e),
          show x₀ ≠ x₂ from fun e ↦ h02 (by linear_combination h2x2 - h2x0 + 2 * e)]),
        Finset.sum_pair (fun e ↦ h01 (by linear_combination h2x2 + 2 * e)), add_assoc]]
    simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card D, nsmul_eq_mul, mul_one]
    rw [show ∑ p : ZMod D, 2 * Real.sqrt (2 * h) * α * |cftSin D p| * t = (D : ℝ) * A₁ * t by
      rw [show (∑ p : ZMod D, 2 * Real.sqrt (2 * h) * α * |cftSin D p| * t) =
          (2 * Real.sqrt (2 * h) * α * t) * ∑ p : ZMod D, |cftSin D p| by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      dsimp only [A₁]; rw [cftLinearCoeff]; field_simp [hDne]]; field_simp [hDne, ht.ne']; ring
  exact ⟨tendsto_step_down_jet h2, h2⟩
private noncomputable def cftRecoverFromJet (D : ℕ) [NeZero D] (c₀ : ℝ) (f : ℝ → ℝ) : ℝ × ℝ :=
  let a1 := cftExtractA1 f; let a2 := cftExtractA2 f; let k1 := cftLinearCoeff D
  let h := (cftInvQuadProfile D (c₀ + 4 * k1 ^ 2 * a2 / a1 ^ 2) ^ 2 - 2)⁻¹
  (h, a1 / (2 * k1 * Real.sqrt (2 * h)))
private lemma measurable_cftRecoverFromJet {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) (c₀ : ℝ) :
    Measurable (cftRecoverFromJet D c₀) := by
  have hy : Measurable fun f : ℝ → ℝ ↦ cftInvQuadProfile D
      (c₀ + 4 * cftLinearCoeff D ^ 2 * cftExtractA2 f / cftExtractA1 f ^ 2) :=
    (measurable_cftInvQuadProfile hD3).comp (measurable_const.add
      ((measurable_const.mul measurable_cftExtractA2).div (measurable_cftExtractA1.pow_const 2)))
  have hh : Measurable fun f : ℝ → ℝ ↦ (cftInvQuadProfile D
      (c₀ + 4 * cftLinearCoeff D ^ 2 * cftExtractA2 f / cftExtractA1 f ^ 2) ^ 2 - 2)⁻¹ :=
    ((hy.pow_const 2).sub measurable_const).inv
  exact hh.prodMk
    (measurable_cftExtractA1.div (measurable_const.mul ((measurable_const.mul hh).sqrt)))
private lemma limsup_toReal_of_tendsto {u : ℕ → ℝ} {L : ℝ} (h : Tendsto u atTop (𝓝 L)) :
    EReal.toReal (Filter.limsup (fun k ↦ (u k : EReal)) atTop) = L := by
  have he : Tendsto (fun k ↦ (u k : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp h
  rw [he.limsup_eq, EReal.toReal_coe]
private lemma cftRecoverFromJet_of_jet {D : ℕ} [NeZero D] (hD : Odd D) (hD3 : 3 ≤ D)
    {c₀ h α : ℝ} (hh : 0 < h) (hα : 0 < α) {f : ℝ → ℝ}
    (hj1 : Tendsto (fun t : ℝ ↦ (f t - 1) / t) (𝓝[>] 0)
      (𝓝 (2 * cftLinearCoeff D * Real.sqrt (2 * h) * α)))
    (hj2 : Tendsto (fun t : ℝ ↦ (f t - 1 -
        2 * cftLinearCoeff D * Real.sqrt (2 * h) * α * t) / t ^ 2) (𝓝[>] 0)
      (𝓝 (2 * h * α ^ 2 * (cftQuadProfile D (Real.sqrt (2 + h⁻¹)) - c₀)))) :
    cftRecoverFromJet D c₀ f = (h, α) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Filter.Eventually.of_forall fun k ↦ inv_pos.mpr (Nat.cast_add_one_pos k)⟩
  have ha1 : cftExtractA1 f = 2 * cftLinearCoeff D * Real.sqrt (2 * h) * α :=
    limsup_toReal_of_tendsto <| (hj1.comp hinv).congr fun _ ↦ by simp [div_inv_eq_mul]
  have ha2 : cftExtractA2 f = 2 * h * α ^ 2 * (cftQuadProfile D (Real.sqrt (2 + h⁻¹)) - c₀) := by
    rw [cftExtractA2, ha1]; exact limsup_toReal_of_tendsto <|
      (hj2.comp hinv).congr fun _ ↦ by simp [inv_pow, div_inv_eq_mul]
  have hk1 : 0 < cftLinearCoeff D := cftLinearCoeff_pos hD hD3; set y₀ := Real.sqrt (2 + h⁻¹)
  have hy0_gt : 1 < y₀ := by
    simpa [Real.sqrt_one, y₀] using Real.sqrt_lt_sqrt zero_le_one (by linarith [inv_pos.mpr hh])
  have hy_rec : cftInvQuadProfile D
      (c₀ + 4 * cftLinearCoeff D ^ 2 * cftExtractA2 f / cftExtractA1 f ^ 2) = y₀ := by
    rw [ha1, ha2, show (2 * cftLinearCoeff D * Real.sqrt (2 * h) * α) ^ 2 =
        4 * cftLinearCoeff D ^ 2 * (Real.sqrt (2 * h) ^ 2 * α ^ 2) by ring,
      Real.sq_sqrt (by positivity), show c₀ + 4 * cftLinearCoeff D ^ 2 * (2 * h * α ^ 2 *
        (cftQuadProfile D y₀ - c₀)) / (4 * cftLinearCoeff D ^ 2 * (2 * h * α ^ 2)) =
        cftQuadProfile D y₀ by
      field_simp [(by positivity : 4 * cftLinearCoeff D ^ 2 * (2 * h * α ^ 2) ≠ 0)]; ring,
      cftInvQuadProfile_apply hD3 hy0_gt]
  have hh_rec : (y₀ ^ 2 - 2)⁻¹ = h := by
    dsimp only [y₀]; rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, inv_inv]
  dsimp only [cftRecoverFromJet]; ext <;> dsimp only
  · rw [hy_rec, hh_rec]
  · rw [hy_rec, hh_rec, ha1]
    field_simp [(by positivity : 2 * cftLinearCoeff D * Real.sqrt (2 * h) ≠ 0)]
/-- Measurable parameter recovery `(h, α)` from a truncated Wigner negativity curve `N`. -/
noncomputable def cftRecoverFromN (D : ℕ) [NeZero D] (N : ℝ → ℝ) : ℝ × ℝ :=
  cftRecoverFromJet D 1 N
/-- Borel measurability of `cftRecoverFromN D` for `D ≥ 3`. -/
theorem measurable_cftRecoverFromN {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) :
    Measurable (cftRecoverFromN D) := measurable_cftRecoverFromJet hD3 1
/-- Exact recovery of `(h, α) ∈ (0, ∞)²` from `cftNegativityCurve D h α` for odd `D ≥ 5`. -/
theorem cftRecoverFromN_cftNegativityCurve {D : ℕ} [NeZero D] (hD : Odd D) (hD5 : 5 ≤ D)
    {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    cftRecoverFromN D (cftNegativityCurve D h α) = (h, α) :=
  let ⟨hj1, hj2⟩ := tendsto_cftNegativityCurve_jet (D := D) hD hD5 hh hα
  cftRecoverFromJet_of_jet hD (by omega) hh hα hj1 hj2
/-- Measurable parameter recovery `(h, α)` from a normalized negativity curve `χ : ℝ → ℝ`. -/
noncomputable def cftRecoverFromChi (D : ℕ) [NeZero D] (χ : ℝ → ℝ) : ℝ × ℝ :=
  cftRecoverFromJet D (2⁻¹) χ
/-- Borel measurability of `cftRecoverFromChi D` for `D ≥ 3`. -/
theorem measurable_cftRecoverFromChi {D : ℕ} [NeZero D] (hD3 : 3 ≤ D) :
    Measurable (cftRecoverFromChi D) := measurable_cftRecoverFromJet hD3 (2⁻¹)
/-- Exact recovery of `(h, α) ∈ (0, ∞) × (0, ∞)` from `cftChiCurve D h α` for odd `D ≥ 5`. -/
theorem cftRecoverFromChi_cftChiCurve {D : ℕ} [NeZero D] (hD : Odd D) (hD5 : 5 ≤ D)
    {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    cftRecoverFromChi D (cftChiCurve D h α) = (h, α) := by
  obtain ⟨hN1, hN2⟩ := tendsto_cftNegativityCurve_jet (D := D) hD hD5 hh hα
  have hN_lim : Tendsto (cftNegativityCurve D h α) (𝓝[>] 0) (𝓝 1) := by
    refine ((by simpa using (hN1.mul (continuous_id.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).add (tendsto_const_nhds (x := (1 : ℝ))) :
      Tendsto (fun t : ℝ ↦ (cftNegativityCurve D h α t - 1) / t * t + 1)
        (𝓝[>] 0) (𝓝 1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp [ht.ne']; ring
  have hcosh := tendsto_cosh_rpow_sub_one_div_sq α (2 * h)
  rw [show (2 * h) / 2 * α ^ 2 = h * α ^ 2 by ring] at hcosh
  have h2 : Tendsto (fun t : ℝ ↦ (cftChiCurve D h α t - 1 -
      2 * cftLinearCoeff D * Real.sqrt (2 * h) * α * t) / t ^ 2) (𝓝[>] 0)
      (𝓝 (2 * h * α ^ 2 * (cftQuadProfile D (Real.sqrt (2 + h⁻¹)) - 2⁻¹))) := by
    have hcomb := (hN_lim.mul hcosh).add hN2
    rw [show 1 * (h * α ^ 2) + 2 * h * α ^ 2 * (cftQuadProfile D (Real.sqrt (2 + h⁻¹)) - 1) =
        2 * h * α ^ 2 * (cftQuadProfile D (Real.sqrt (2 + h⁻¹)) - 2⁻¹) by ring] at hcomb
    exact hcomb.congr fun t ↦ by
      rw [cftChiCurve_def, normalizedNegativity_def, norm_infSurvivalAmplitude_cftWavefunction,
        Real.rpow_neg (Real.cosh_pos _).le, div_inv_eq_mul]; ring
  exact cftRecoverFromJet_of_jet hD (by omega) hh hα (tendsto_step_down_jet h2) h2
/-- Universal integrable-sector population score `R²_⋆ = 1` (`cor:symm`) across all four curves
`{C, |S|, N_D, χ_D}` for any square-integrable nondegenerate measurable target `φ ∘ Θ`. -/
theorem populationR2_cft_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ℕ} [NeZero D] (hD : Odd D) (hD5 : 5 ≤ D)
    {Θ : Ω → ℝ × ℝ} (hΘ : Measurable Θ) (hpos : ∀ᵐ ω ∂P, 0 < (Θ ω).1 ∧ 0 < (Θ ω).2)
    {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) (hY : MemLp (fun ω ↦ φ (Θ ω)) 2 P)
    (hVar : 0 < Var[fun ω ↦ φ (Θ ω); P]) :
    populationR2 (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2) (fun ω ↦ φ (Θ ω)) P = 1 ∧
      populationR2 (fun ω ↦ cftSurvivalCurve (Θ ω).1 (Θ ω).2) (fun ω ↦ φ (Θ ω)) P = 1 ∧
      populationR2 (fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2) (fun ω ↦ φ (Θ ω)) P = 1 ∧
      populationR2 (fun ω ↦ cftChiCurve D (Θ ω).1 (Θ ω).2) (fun ω ↦ φ (Θ ω)) P = 1 := by
  have hmk : ∀ (F : ℝ × ℝ → ℝ → ℝ) (R : (ℝ → ℝ) → ℝ × ℝ), Measurable F → Measurable R →
      (∀ {h α}, 0 < h → 0 < α → R (F (h, α)) = (h, α)) →
      populationR2 (fun ω ↦ F (Θ ω)) (fun ω ↦ φ (Θ ω)) P = 1 := fun F R hF hR hinv ↦
    (populationR2_eq_one_iff_exists_measurable (hF.comp hΘ) hY hVar).mpr
      ⟨φ ∘ R, hφ.comp hR, hpos.mono fun ω ⟨hh, hα⟩ ↦ by simp [hinv hh hα]⟩
  exact ⟨hmk (fun θ ↦ cftSpreadCurve θ.1 θ.2) cftRecoverFromC measurable_cftSpreadCurve
      measurable_cftRecoverFromC cftRecoverFromC_cftSpreadCurve,
    hmk (fun θ ↦ cftSurvivalCurve θ.1 θ.2) cftRecoverFromAbsS measurable_cftSurvivalCurve
      measurable_cftRecoverFromAbsS cftRecoverFromAbsS_cftSurvivalCurve,
    hmk (fun θ ↦ cftNegativityCurve D θ.1 θ.2) (cftRecoverFromN D)
      (measurable_cftNegativityCurve D) (measurable_cftRecoverFromN (by omega))
      (cftRecoverFromN_cftNegativityCurve hD hD5),
    hmk (fun θ ↦ cftChiCurve D θ.1 θ.2) (cftRecoverFromChi D) (measurable_cftChiCurve D)
      (measurable_cftRecoverFromChi (by omega)) (cftRecoverFromChi_cftChiCurve hD hD5)⟩
/-- Exact population symmetry `eq:symm` (`cor:symm`):
`R²_⋆(C → N(t₁)) = R²_⋆(N → C(t₂)) = R²_⋆(C → χ(t₃)) = R²_⋆(χ → C(t₄)) = 1`. -/
theorem populationR2_cft_symmetry {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ℕ} [NeZero D] (hD : Odd D) (hD5 : 5 ≤ D)
    {Θ : Ω → ℝ × ℝ} (hΘ : Measurable Θ) (hpos : ∀ᵐ ω ∂P, 0 < (Θ ω).1 ∧ 0 < (Θ ω).2)
    {t₁ t₂ t₃ t₄ : ℝ}
    (hN_lp : MemLp (fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2 t₁) 2 P)
    (hN_var : 0 < Var[fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2 t₁; P])
    (hC2_lp : MemLp (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₂) 2 P)
    (hC2_var : 0 < Var[fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₂; P])
    (hChi_lp : MemLp (fun ω ↦ cftChiCurve D (Θ ω).1 (Θ ω).2 t₃) 2 P)
    (hChi_var : 0 < Var[fun ω ↦ cftChiCurve D (Θ ω).1 (Θ ω).2 t₃; P])
    (hC4_lp : MemLp (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₄) 2 P)
    (hC4_var : 0 < Var[fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₄; P]) :
    populationR2 (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2)
        (fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2 t₁) P = 1 ∧
      populationR2 (fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2)
        (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₂) P = 1 ∧
      populationR2 (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2)
        (fun ω ↦ cftChiCurve D (Θ ω).1 (Θ ω).2 t₃) P = 1 ∧
      populationR2 (fun ω ↦ cftChiCurve D (Θ ω).1 (Θ ω).2)
        (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₄) P = 1 :=
  ⟨(populationR2_cft_eq_one hD hD5 hΘ hpos (φ := fun θ ↦ cftNegativityCurve D θ.1 θ.2 t₁)
      ((measurable_pi_apply t₁).comp (measurable_cftNegativityCurve D)) hN_lp hN_var).1,
    (populationR2_cft_eq_one hD hD5 hΘ hpos (φ := fun θ ↦ cftSpreadCurve θ.1 θ.2 t₂)
      ((measurable_pi_apply t₂).comp measurable_cftSpreadCurve) hC2_lp hC2_var).2.2.1,
    (populationR2_cft_eq_one hD hD5 hΘ hpos (φ := fun θ ↦ cftChiCurve D θ.1 θ.2 t₃)
      ((measurable_pi_apply t₃).comp (measurable_cftChiCurve D)) hChi_lp hChi_var).1,
    (populationR2_cft_eq_one hD hD5 hΘ hpos (φ := fun θ ↦ cftSpreadCurve θ.1 θ.2 t₄)
      ((measurable_pi_apply t₄).comp measurable_cftSpreadCurve) hC4_lp hC4_var).2.2.2⟩
/-- Learnability floor identity (`rem:floor`, `eq:floor`): any measured directional test-score
gap `r2TestNC - r2TestCN` in the integrable CFT sector equals `trainedGapDecomp`. -/
theorem trained_gap_cft_eq_delta {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ℕ} [NeZero D] (hD : Odd D) (hD5 : 5 ≤ D)
    {Θ : Ω → ℝ × ℝ} (hΘ : Measurable Θ) (hpos : ∀ᵐ ω ∂P, 0 < (Θ ω).1 ∧ 0 < (Θ ω).2) {t₁ t₂ : ℝ}
    (hN_lp : MemLp (fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2 t₁) 2 P)
    (hN_var : 0 < Var[fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2 t₁; P])
    (hC_lp : MemLp (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₂) 2 P)
    (hC_var : 0 < Var[fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₂; P]) (r2TestNC r2TestCN : ℝ) :
    r2TestNC - r2TestCN = trainedGapDecomp r2TestNC r2TestCN
        (populationR2 (fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2)
          (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2 t₂) P)
        (populationR2 (fun ω ↦ cftSpreadCurve (Θ ω).1 (Θ ω).2)
          (fun ω ↦ cftNegativityCurve D (Θ ω).1 (Θ ω).2 t₁) P) := by
  rw [trained_gap_eq_pop_gap_add_delta r2TestNC r2TestCN _ _,
    (populationR2_cft_eq_one hD hD5 hΘ hpos (φ := fun θ ↦ cftSpreadCurve θ.1 θ.2 t₂)
      ((measurable_pi_apply t₂).comp measurable_cftSpreadCurve) hC_lp hC_var).2.2.1,
    (populationR2_cft_eq_one hD hD5 hΘ hpos (φ := fun θ ↦ cftNegativityCurve D θ.1 θ.2 t₁)
      ((measurable_pi_apply t₁).comp (measurable_cftNegativityCurve D)) hN_lp hN_var).1,
    sub_self, zero_add]
end ParameterRecoveryAndSymmetry
end Papers.arxiv_2607_17346
