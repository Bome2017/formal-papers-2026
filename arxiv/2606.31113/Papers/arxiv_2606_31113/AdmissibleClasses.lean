module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Masahiro Yamamoto,
   "Uniqueness for an inverse problem of determining order and temporal factor of the source for
   time-fractional evolution equations", arXiv:2606.31113v1, https://arxiv.org/abs/2606.31113v1,
   DOI: https://doi.org/10.1088/1361-6420/aec043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.Taylor

/-!
# Admissible Source Classes, Fractional-Integral Asymptotics, and Exponent Separation

Defines the admissible temporal source function classes $\mathcal{P}$, $\mathcal{P}_1$,
$\widetilde{\mathcal{P}}$, $\widetilde{\mathcal{P}}_1$,
$\widetilde{\mathcal{P}}_1^{\mathrm{min}}$, $\mathcal{P}_0$, and piecewise constant functions on
$[0, T]$, establishes inclusion theorems and counterexamples, proves the uniform
$O(s^{m + \varepsilon})$ remainder bound and Riemann–Liouville fractional-integral asymptotics near
$t = 0^+$, and proves the one-term and two-term power-asymptotic identification lemmas.

## Main declarations

- `Papers.«arxiv-2606.31113».IsInClassP`, `Papers.«arxiv-2606.31113».isInClassP_def`,
  `Papers.«arxiv-2606.31113».isInClassP_iff`, `Papers.«arxiv-2606.31113».IsInClassP1`,
  `Papers.«arxiv-2606.31113».isInClassP1_def`, `Papers.«arxiv-2606.31113».isInClassP1_iff`,
  `Papers.«arxiv-2606.31113».IsInClassPTilde`, `Papers.«arxiv-2606.31113».isInClassPTilde_def`,
  `Papers.«arxiv-2606.31113».isInClassPTilde_iff`, `Papers.«arxiv-2606.31113».IsInClassPTilde1`,
  `Papers.«arxiv-2606.31113».isInClassPTilde1_def`,
  `Papers.«arxiv-2606.31113».isInClassPTilde1_iff`,
  `Papers.«arxiv-2606.31113».IsInClassPTilde1Minimal`,
  `Papers.«arxiv-2606.31113».isInClassPTilde1Minimal_def`,
  `Papers.«arxiv-2606.31113».isInClassPTilde1Minimal_iff`,
  `Papers.«arxiv-2606.31113».IsInClassP0`, `Papers.«arxiv-2606.31113».isInClassP0_def`,
  `Papers.«arxiv-2606.31113».isInClassP0_iff`,
  `Papers.«arxiv-2606.31113».IsPiecewiseConstantOn`,
  `Papers.«arxiv-2606.31113».isPiecewiseConstantOn_def`,
  `Papers.«arxiv-2606.31113».isPiecewiseConstantOn_iff`,
  `Papers.«arxiv-2606.31113».IsPiecewiseConstantIcoOn`,
  `Papers.«arxiv-2606.31113».isPiecewiseConstantIcoOn_def`,
  `Papers.«arxiv-2606.31113».isPiecewiseConstantIcoOn_iff`.
- `Papers.«arxiv-2606.31113».IsInClassPTilde.isInClassP`,
  `Papers.«arxiv-2606.31113».IsInClassPTilde1Minimal.isInClassPTilde1`,
  `Papers.«arxiv-2606.31113».IsInClassPTilde1Minimal.isInClassP1`,
  `Papers.«arxiv-2606.31113».IsInClassP1.isInClassP`,
  `Papers.«arxiv-2606.31113».IsInClassPTilde1Minimal.isInClassPTilde`,
  `Papers.«arxiv-2606.31113».IsPiecewiseConstantIcoOn.isPiecewiseConstantOn`,
  `Papers.«arxiv-2606.31113».IsPiecewiseConstantIcoOn.exists_mem_Ico`.
- `Papers.«arxiv-2606.31113».isInClassPTilde1_one_add_id_not_isInClassPTilde`,
  `Papers.«arxiv-2606.31113».isInClassPTilde1_one_add_rpow_not_isInClassPTilde`,
  `Papers.«arxiv-2606.31113».isInClassPTilde_one_add_sq`,
  `Papers.«arxiv-2606.31113».isInClassP0_one_add_sq`,
  `Papers.«arxiv-2606.31113».isInClassPTilde_coe`,
  `Papers.«arxiv-2606.31113».not_isInClassP0_coe`,
  `Papers.«arxiv-2606.31113».isInClassP0_const_one`,
  `Papers.«arxiv-2606.31113».exists_isInClassP0_not_isInClassP`,
  `Papers.«arxiv-2606.31113».exists_isPiecewiseConstantOn_ae_zero_ne_zero`.
- `Papers.«arxiv-2606.31113».norm_sub_le_mul_rpow_of_isInClassP`,
  `Papers.«arxiv-2606.31113».norm_sub_le_mul_rpow_on_Icc_one_of_isInClassP`,
  `Papers.«arxiv-2606.31113».isBigO_sub_of_isInClassP`,
  `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_sub_isBigO_of_isInClassP`,
  `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_sub_isLittleO_of_isInClassP`,
  `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_sub_isBigO_of_isInClassPTilde`,
  `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_sub_isLittleO_of_isInClassPTilde`,
  `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_isLittleO_of_isInClassP0`.
- `Papers.«arxiv-2606.31113».eq_of_rpow_smul_add_isLittleO_eq`,
  `Papers.«arxiv-2606.31113».eq_of_two_rpow_smul_add_isLittleO_eq`.

## Source correspondence

* `main.tex` (`arXiv:2606.31113`):
  - Lines 225–247: `Papers.«arxiv-2606.31113».IsInClassP`,
    `Papers.«arxiv-2606.31113».IsInClassP1`,
    `Papers.«arxiv-2606.31113».IsInClassP1.isInClassP`.
  - Lines 269–285: `Papers.«arxiv-2606.31113».IsInClassPTilde`,
    `Papers.«arxiv-2606.31113».IsInClassPTilde1`,
    `Papers.«arxiv-2606.31113».IsInClassPTilde1Minimal`,
    `Papers.«arxiv-2606.31113».IsInClassPTilde1Minimal.isInClassPTilde`,
    `Papers.«arxiv-2606.31113».IsInClassPTilde.isInClassP`.
  - Line 412: `Papers.«arxiv-2606.31113».IsInClassP0`.
  - Line 455: `Papers.«arxiv-2606.31113».IsPiecewiseConstantOn`,
    `Papers.«arxiv-2606.31113».IsPiecewiseConstantIcoOn`.
  - `\label{pp0}` (lines 711–721): `Papers.«arxiv-2606.31113».norm_sub_le_mul_rpow_of_isInClassP`,
    `Papers.«arxiv-2606.31113».norm_sub_le_mul_rpow_on_Icc_one_of_isInClassP`,
    `Papers.«arxiv-2606.31113».isBigO_sub_of_isInClassP`.
  - Lines 761–776 and 868–896:
    `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_sub_isBigO_of_isInClassP`,
    `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_sub_isLittleO_of_isInClassP`,
    `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_sub_isBigO_of_isInClassPTilde`,
    `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_sub_isLittleO_of_isInClassPTilde`, and
    `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_isLittleO_of_isInClassP0`
    (for `\label{cor1}`).
  - `\label{gamma1,2}` (lines 794–801) and `\label{gamma1,2,3,4}` (lines 899–909), generalized to
    arbitrary real exponents $\gamma_1, \gamma_2 \in \mathbb{R}$:
    `Papers.«arxiv-2606.31113».eq_of_rpow_smul_add_isLittleO_eq`,
    `Papers.«arxiv-2606.31113».eq_of_two_rpow_smul_add_isLittleO_eq`.

## Formalization notes

- In `main.tex` (lines 280–285), the example class
  $\widetilde{\mathcal{P}}_1$ is asserted to satisfy $a \ge m + 2$ (hence
  $\widetilde{\mathcal{P}}_1 \subseteq \widetilde{\mathcal{P}}$) without requiring $\ell_0$ to be
  minimal ($\frac{\mathrm{d}^k p}{\mathrm{d}t^k}(0) = 0$ for all $k < \ell_0$) or $\ell_0 + 2 \le
  \ell$. Both conditions are needed: $p(t) = 1 + t$ satisfies literal `IsInClassPTilde1` at
  $\ell = 3, \ell_0 = 1$ yet fails `IsInClassPTilde`
  (`isInClassPTilde1_one_add_id_not_isInClassPTilde`), and $p(t) = 1 + t^{3/2}$ satisfies literal
  `IsInClassPTilde1` at $\ell = 1, \ell_0 = 0$ yet fails `IsInClassPTilde`
  (`isInClassPTilde1_one_add_rpow_not_isInClassPTilde`). Adding both conditions gives
  `IsInClassPTilde1Minimal`, which satisfies `IsInClassPTilde`
  (`IsInClassPTilde1Minimal.isInClassPTilde`).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2606_31113

/-! ### 1. Admissible Function Classes -/

section AdmissibleRCLikeDefs

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Admissible class $\mathcal{P}$ on $[0, T]$: continuous functions $p$ admitting $C > 0$,
$m \in \mathbb{N}$, $a > 0$, $\varepsilon > 0$ with $\varepsilon \le a - m$, and $p_0 \ne 0$
such that $\|p(t) - p_0 t^m\| \le C t^a$ on $[0, T]$. -/
def IsInClassP (T : ℝ) (p : ℝ → 𝕜) : Prop :=
  ContinuousOn p (Icc 0 T) ∧
    ∃ (C : ℝ) (m : ℕ) (a ε : ℝ) (p₀ : 𝕜),
      0 < C ∧ 0 < a ∧ 0 < ε ∧ ε ≤ a - (m : ℝ) ∧ p₀ ≠ 0 ∧
        ∀ t ∈ Icc 0 T, ‖p t - p₀ * (t : 𝕜) ^ m‖ ≤ C * t ^ a

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsInClassP`. -/
lemma isInClassP_def (T : ℝ) (p : ℝ → 𝕜) :
    IsInClassP T p ↔
      ContinuousOn p (Icc 0 T) ∧
        ∃ (C : ℝ) (m : ℕ) (a ε : ℝ) (p₀ : 𝕜),
          0 < C ∧ 0 < a ∧ 0 < ε ∧ ε ≤ a - (m : ℝ) ∧ p₀ ≠ 0 ∧
            ∀ t ∈ Icc 0 T, ‖p t - p₀ * (t : 𝕜) ^ m‖ ≤ C * t ^ a := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsInClassP`. -/
@[simp, grind =] theorem isInClassP_iff {T : ℝ} {p : ℝ → 𝕜} :
    IsInClassP T p ↔
      ContinuousOn p (Icc 0 T) ∧
        ∃ (C : ℝ) (m : ℕ) (a ε : ℝ) (p₀ : 𝕜),
          0 < C ∧ 0 < a ∧ 0 < ε ∧ ε ≤ a - (m : ℝ) ∧ p₀ ≠ 0 ∧
            ∀ t ∈ Icc 0 T, ‖p t - p₀ * (t : 𝕜) ^ m‖ ≤ C * t ^ a := Iff.rfl

/-- Narrower admissible class $\widetilde{\mathcal{P}}$ on $[0, T]$: continuous functions $p$
admitting $C > 0$, $m \in \mathbb{N}$, $a > 0$ with $m + 2 \le a$, and $p_0 \ne 0$ such that
$\|p(t) - p_0 t^m\| \le C t^a$ on $[0, T]$. -/
def IsInClassPTilde (T : ℝ) (p : ℝ → 𝕜) : Prop :=
  ContinuousOn p (Icc 0 T) ∧
    ∃ (C : ℝ) (m : ℕ) (a : ℝ) (p₀ : 𝕜),
      0 < C ∧ 0 < a ∧ (m : ℝ) + 2 ≤ a ∧ p₀ ≠ 0 ∧
        ∀ t ∈ Icc 0 T, ‖p t - p₀ * (t : 𝕜) ^ m‖ ≤ C * t ^ a

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsInClassPTilde`. -/
lemma isInClassPTilde_def (T : ℝ) (p : ℝ → 𝕜) :
    IsInClassPTilde T p ↔
      ContinuousOn p (Icc 0 T) ∧
        ∃ (C : ℝ) (m : ℕ) (a : ℝ) (p₀ : 𝕜),
          0 < C ∧ 0 < a ∧ (m : ℝ) + 2 ≤ a ∧ p₀ ≠ 0 ∧
            ∀ t ∈ Icc 0 T, ‖p t - p₀ * (t : 𝕜) ^ m‖ ≤ C * t ^ a := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsInClassPTilde`. -/
@[simp, grind =] theorem isInClassPTilde_iff {T : ℝ} {p : ℝ → 𝕜} :
    IsInClassPTilde T p ↔
      ContinuousOn p (Icc 0 T) ∧
        ∃ (C : ℝ) (m : ℕ) (a : ℝ) (p₀ : 𝕜),
          0 < C ∧ 0 < a ∧ (m : ℝ) + 2 ≤ a ∧ p₀ ≠ 0 ∧
            ∀ t ∈ Icc 0 T, ‖p t - p₀ * (t : 𝕜) ^ m‖ ≤ C * t ^ a := Iff.rfl

end AdmissibleRCLikeDefs

section AdmissibleSmoothDefs

variable {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]

/-- Smooth subclass $\mathcal{P}_1$ on $[0, T]$: $C^\ell$ functions on $[0, T]$ ($\ell > 0$)
with a nonzero iterated derivative inside $[0, T]$ at $0$ of some order $\ell_0 < \ell$. -/
def IsInClassP1 (T : ℝ) (p : ℝ → 𝕜) : Prop :=
  ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
    ∃ ℓ₀ < ℓ, iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsInClassP1`. -/
lemma isInClassP1_def (T : ℝ) (p : ℝ → 𝕜) :
    IsInClassP1 T p ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
        ∃ ℓ₀ < ℓ, iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0 := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsInClassP1`. -/
@[simp, grind =] theorem isInClassP1_iff {T : ℝ} {p : ℝ → 𝕜} :
    IsInClassP1 T p ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
        ∃ ℓ₀ < ℓ, iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0 := Iff.rfl

/-- Literal smooth subclass $\widetilde{\mathcal{P}}_1$ on $[0, T]$: $C^\ell$ functions on $[0, T]$
($\ell > 0$) having some $\ell_0 < \ell$ with nonzero $\ell_0$-th derivative and vanishing
$(\ell_0 + 1)$-th derivative at $0$. -/
def IsInClassPTilde1 (T : ℝ) (p : ℝ → 𝕜) : Prop :=
  ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
    ∃ ℓ₀ < ℓ,
      iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0 ∧
      iteratedDerivWithin (ℓ₀ + 1) p (Icc 0 T) 0 = 0

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsInClassPTilde1`. -/
lemma isInClassPTilde1_def (T : ℝ) (p : ℝ → 𝕜) :
    IsInClassPTilde1 T p ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
        ∃ ℓ₀ < ℓ,
          iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0 ∧
          iteratedDerivWithin (ℓ₀ + 1) p (Icc 0 T) 0 = 0 := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsInClassPTilde1`. -/
@[simp, grind =] theorem isInClassPTilde1_iff {T : ℝ} {p : ℝ → 𝕜} :
    IsInClassPTilde1 T p ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
        ∃ ℓ₀ < ℓ,
          iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0 ∧
          iteratedDerivWithin (ℓ₀ + 1) p (Icc 0 T) 0 = 0 := Iff.rfl

/-- Repaired smooth subclass $\widetilde{\mathcal{P}}_1^{\mathrm{min}}$ on $[0, T]$:
$C^\ell$ functions on $[0, T]$ ($\ell > 0$) whose minimal nonvanishing derivative order $\ell_0$
at $0$ satisfies $\ell_0 + 2 \le \ell$ and whose $(\ell_0 + 1)$-th derivative at $0$ vanishes. -/
def IsInClassPTilde1Minimal (T : ℝ) (p : ℝ → 𝕜) : Prop :=
  ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
    ∃ ℓ₀ : ℕ, ℓ₀ + 2 ≤ ℓ ∧
      (∀ k < ℓ₀, iteratedDerivWithin k p (Icc 0 T) 0 = 0) ∧
      iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0 ∧
      iteratedDerivWithin (ℓ₀ + 1) p (Icc 0 T) 0 = 0

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsInClassPTilde1Minimal`. -/
lemma isInClassPTilde1Minimal_def (T : ℝ) (p : ℝ → 𝕜) :
    IsInClassPTilde1Minimal T p ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
        ∃ ℓ₀ : ℕ, ℓ₀ + 2 ≤ ℓ ∧
          (∀ k < ℓ₀, iteratedDerivWithin k p (Icc 0 T) 0 = 0) ∧
          iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0 ∧
          iteratedDerivWithin (ℓ₀ + 1) p (Icc 0 T) 0 = 0 := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsInClassPTilde1Minimal`. -/
@[simp, grind =] theorem isInClassPTilde1Minimal_iff {T : ℝ} {p : ℝ → 𝕜} :
    IsInClassPTilde1Minimal T p ↔
      ∃ ℓ : ℕ, 0 < ℓ ∧ ContDiffOn ℝ ℓ p (Icc 0 T) ∧
        ∃ ℓ₀ : ℕ, ℓ₀ + 2 ≤ ℓ ∧
          (∀ k < ℓ₀, iteratedDerivWithin k p (Icc 0 T) 0 = 0) ∧
          iteratedDerivWithin ℓ₀ p (Icc 0 T) 0 ≠ 0 ∧
          iteratedDerivWithin (ℓ₀ + 1) p (Icc 0 T) 0 = 0 := Iff.rfl

end AdmissibleSmoothDefs

section AdmissibleBasicDefs

/-- Class $\mathcal{P}_0$ on $[0, T]$: functions continuous on $[0, T]$ with $p(0) \ne 0$. -/
def IsInClassP0 {𝕜 : Type*} [TopologicalSpace 𝕜] [Zero 𝕜] (T : ℝ) (p : ℝ → 𝕜) : Prop :=
  ContinuousOn p (Icc 0 T) ∧ p 0 ≠ 0

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsInClassP0`. -/
lemma isInClassP0_def {𝕜 : Type*} [TopologicalSpace 𝕜] [Zero 𝕜] (T : ℝ) (p : ℝ → 𝕜) :
    IsInClassP0 T p ↔ ContinuousOn p (Icc 0 T) ∧ p 0 ≠ 0 := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsInClassP0`. -/
@[simp, grind =] theorem isInClassP0_iff {𝕜 : Type*} [TopologicalSpace 𝕜] [Zero 𝕜]
    {T : ℝ} {p : ℝ → 𝕜} :
    IsInClassP0 T p ↔ ContinuousOn p (Icc 0 T) ∧ p 0 ≠ 0 := Iff.rfl

/-- Piecewise constant functions on $(0, T)$ with respect to a strictly increasing partition
$0 = t_0 < t_1 < \cdots < t_N = T$ ($N > 0$), constant on each open subinterval $(t_k, t_{k+1})$. -/
def IsPiecewiseConstantOn {𝕜 : Type*} (T : ℝ) (p : ℝ → 𝕜) : Prop :=
  ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
    0 < N ∧ t 0 = 0 ∧ t ⟨N, Nat.lt_succ_self N⟩ = T ∧ StrictMono t ∧
      ∀ k : Fin N, ∃ c : 𝕜, ∀ x ∈ Ioo (t k.castSucc) (t k.succ), p x = c

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsPiecewiseConstantOn`. -/
lemma isPiecewiseConstantOn_def {𝕜 : Type*} (T : ℝ) (p : ℝ → 𝕜) :
    IsPiecewiseConstantOn T p ↔
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
        0 < N ∧ t 0 = 0 ∧ t ⟨N, Nat.lt_succ_self N⟩ = T ∧ StrictMono t ∧
          ∀ k : Fin N, ∃ c : 𝕜, ∀ x ∈ Ioo (t k.castSucc) (t k.succ), p x = c := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsPiecewiseConstantOn`. -/
@[simp, grind =] theorem isPiecewiseConstantOn_iff {𝕜 : Type*} {T : ℝ} {p : ℝ → 𝕜} :
    IsPiecewiseConstantOn T p ↔
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
        0 < N ∧ t 0 = 0 ∧ t ⟨N, Nat.lt_succ_self N⟩ = T ∧ StrictMono t ∧
          ∀ k : Fin N, ∃ c : 𝕜, ∀ x ∈ Ioo (t k.castSucc) (t k.succ), p x = c := Iff.rfl

/-- Piecewise constant functions on $[0, T)$ with respect to a strictly increasing partition
$0 = t_0 < t_1 < \cdots < t_N = T$ ($N > 0$), constant on each half-open subinterval
$[t_k, t_{k+1})$. -/
def IsPiecewiseConstantIcoOn {𝕜 : Type*} (T : ℝ) (p : ℝ → 𝕜) : Prop :=
  ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
    0 < N ∧ t 0 = 0 ∧ t ⟨N, Nat.lt_succ_self N⟩ = T ∧ StrictMono t ∧
      ∀ k : Fin N, ∃ c : 𝕜, ∀ x ∈ Ico (t k.castSucc) (t k.succ), p x = c

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsPiecewiseConstantIcoOn`. -/
lemma isPiecewiseConstantIcoOn_def {𝕜 : Type*} (T : ℝ) (p : ℝ → 𝕜) :
    IsPiecewiseConstantIcoOn T p ↔
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
        0 < N ∧ t 0 = 0 ∧ t ⟨N, Nat.lt_succ_self N⟩ = T ∧ StrictMono t ∧
          ∀ k : Fin N, ∃ c : 𝕜, ∀ x ∈ Ico (t k.castSucc) (t k.succ), p x = c := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsPiecewiseConstantIcoOn`. -/
@[simp, grind =] theorem isPiecewiseConstantIcoOn_iff {𝕜 : Type*} {T : ℝ} {p : ℝ → 𝕜} :
    IsPiecewiseConstantIcoOn T p ↔
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
        0 < N ∧ t 0 = 0 ∧ t ⟨N, Nat.lt_succ_self N⟩ = T ∧ StrictMono t ∧
          ∀ k : Fin N, ∃ c : 𝕜, ∀ x ∈ Ico (t k.castSucc) (t k.succ), p x = c := Iff.rfl

end AdmissibleBasicDefs

/-! ### 2. Inclusions, Counterexamples, and Separation Witnesses -/

section Inclusions

/-- Every function in $\widetilde{\mathcal{P}}$ belongs to $\mathcal{P}$ (with $\varepsilon = 2$).
-/
theorem IsInClassPTilde.isInClassP {𝕜 : Type*} [RCLike 𝕜] {T : ℝ} {p : ℝ → 𝕜}
    (hp : IsInClassPTilde T p) : IsInClassP T p := by
  rw [isInClassPTilde_iff] at hp
  rcases hp with ⟨hp_cont, C, m, a, p₀, hC, ha, hma, hp₀, hbd⟩
  rw [isInClassP_iff]
  exact ⟨hp_cont, C, m, a, 2, p₀, hC, ha, zero_lt_two, by linarith, hp₀, hbd⟩

/-- Every function in $\widetilde{\mathcal{P}}_1^{\mathrm{min}}$ belongs to
$\widetilde{\mathcal{P}}_1$. -/
theorem IsInClassPTilde1Minimal.isInClassPTilde1 {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] {T : ℝ} {p : ℝ → 𝕜} (hp : IsInClassPTilde1Minimal T p) :
    IsInClassPTilde1 T p := by
  rw [isInClassPTilde1Minimal_iff] at hp
  rcases hp with ⟨ℓ, hℓ, hdiff, ℓ₀, hℓ₀, _, hne, hzero⟩
  rw [isInClassPTilde1_iff]
  exact ⟨ℓ, hℓ, hdiff, ℓ₀, by omega, hne, hzero⟩

/-- Every function in $\widetilde{\mathcal{P}}_1^{\mathrm{min}}$ belongs to $\mathcal{P}_1$. -/
theorem IsInClassPTilde1Minimal.isInClassP1 {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] {T : ℝ} {p : ℝ → 𝕜} (hp : IsInClassPTilde1Minimal T p) :
    IsInClassP1 T p := by
  rw [isInClassPTilde1Minimal_iff] at hp
  rcases hp with ⟨ℓ, hℓ, hdiff, ℓ₀, hℓ₀, _, hne, _⟩
  rw [isInClassP1_iff]
  exact ⟨ℓ, hℓ, hdiff, ℓ₀, by omega, hne⟩

/-- Every half-open piecewise constant function on $[0, T)$ is piecewise constant on open
subintervals $(t_k, t_{k+1})$. -/
theorem IsPiecewiseConstantIcoOn.isPiecewiseConstantOn {𝕜 : Type*} {T : ℝ} {p : ℝ → 𝕜}
    (hp : IsPiecewiseConstantIcoOn T p) : IsPiecewiseConstantOn T p := by
  rw [isPiecewiseConstantIcoOn_iff] at hp
  rcases hp with ⟨N, t, hN, ht0, htN, hmono, hconst⟩
  rw [isPiecewiseConstantOn_iff]
  refine ⟨N, t, hN, ht0, htN, hmono, fun k ↦ ?_⟩
  obtain ⟨c, hc⟩ := hconst k
  exact ⟨c, fun x hx ↦ hc x (Ioo_subset_Ico_self hx)⟩

/-- Every point $x \in [0, T)$ lies in one of the half-open subintervals $[t_k, t_{k+1})$ of any
sequence $t : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$ with $t_0 = 0$ and $t_N = T$. -/
theorem IsPiecewiseConstantIcoOn.exists_mem_Ico {T : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (ht0 : t 0 = 0) (htN : t ⟨N, Nat.lt_succ_self N⟩ = T)
    {x : ℝ} (hx : x ∈ Ico 0 T) :
    ∃ k : Fin N, x ∈ Ico (t k.castSucc) (t k.succ) := by
  classical
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun j ↦ t j ≤ x
  have h0_mem : (0 : Fin (N + 1)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ht0]
    exact hx.1
  let j₀ : Fin (N + 1) := S.max' ⟨0, h0_mem⟩
  have hj₀_mem : j₀ ∈ S := S.max'_mem ⟨0, h0_mem⟩
  have hj₀_le : t j₀ ≤ x := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_lt : j₀.val < N := by
    by_contra hge
    have hj₀_eq : j₀ = ⟨N, Nat.lt_succ_self N⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j₀.isLt) (not_lt.mp hge))
    rw [hj₀_eq, htN] at hj₀_le
    exact hx.2.not_ge hj₀_le
  refine ⟨⟨j₀.val, hj₀_lt⟩, hj₀_le, ?_⟩
  by_contra hnot
  have hle : t ⟨j₀.val + 1, by omega⟩ ≤ x := not_lt.mp hnot
  have hmem : (⟨j₀.val + 1, by omega⟩ : Fin (N + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  have hle_max := S.le_max' ⟨j₀.val + 1, by omega⟩ hmem
  exact Nat.not_succ_le_self j₀.val (Fin.le_iff_val_le_val.mp hle_max)

private lemma taylor_monomial_bound {𝕜 : Type*} [RCLike 𝕜] {T : ℝ} {ℓ m n : ℕ} {p : ℝ → 𝕜}
    (_hT : 0 < T) (hp_diff : ContDiffOn ℝ ℓ p (Icc 0 T)) (hm : m ≤ n) (hn : n + 1 ≤ ℓ)
    (hzero : ∀ k < n + 1, k ≠ m → iteratedDerivWithin k p (Icc 0 T) 0 = 0)
    (hne : iteratedDerivWithin m p (Icc 0 T) 0 ≠ 0) :
    ∃ (C : ℝ) (p₀ : 𝕜), 0 < C ∧ p₀ ≠ 0 ∧
      ∀ t ∈ Icc 0 T, ‖p t - p₀ * (t : 𝕜) ^ m‖ ≤ C * t ^ ((n : ℝ) + 1) := by
  have hdiff_n : ContDiffOn ℝ (n + 1 : ℕ) p (Icc 0 T) :=
    hp_diff.of_le (by exact_mod_cast hn)
  have hC₀_ex : ∃ C₀, ∀ x ∈ Icc 0 T,
      ‖p x - taylorWithinEval p n (Icc 0 T) 0 x‖ ≤ C₀ * (x - 0) ^ (n + 1) := by
    exact exists_taylor_mean_remainder_bound
      (by simpa only [Nat.cast_add, Nat.cast_one] using hdiff_n)
  obtain ⟨C₀, hC₀⟩ := hC₀_ex
  let p₀ : 𝕜 := RCLike.ofReal ((m ! : ℝ)⁻¹) * iteratedDerivWithin m p (Icc 0 T) 0
  have hm_fac_ne : (m ! : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hp₀ : p₀ ≠ 0 := mul_ne_zero (RCLike.ofReal_ne_zero.mpr hm_fac_ne) hne
  refine ⟨max C₀ 1, p₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hp₀, fun t ht ↦ ?_⟩
  have htaylor : taylorWithinEval p n (Icc 0 T) 0 t = p₀ * (t : 𝕜) ^ m := by
    rw [taylor_within_apply]
    have hsingle : (∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDerivWithin k p (Icc 0 T) 0) =
        ((m ! : ℝ)⁻¹ * (t - 0) ^ m) • iteratedDerivWithin m p (Icc 0 T) 0 := by
      refine Finset.sum_eq_single m (fun k hk hkm ↦ ?_) (fun hm_not ↦ ?_)
      · rw [Finset.mem_range] at hk
        rw [hzero k hk hkm, smul_zero]
      · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm_not
    rw [hsingle, sub_zero, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul, RCLike.ofReal_pow]
    dsimp only [p₀]
    ring
  have hrem := hC₀ t ht
  rw [htaylor, sub_zero] at hrem
  have hrpow : t ^ (n + 1) = t ^ ((n : ℝ) + 1) := by
    rw [← Real.rpow_natCast t (n + 1), Nat.cast_add, Nat.cast_one]
  rw [hrpow] at hrem
  exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1 _))

/-- For $T > 0$, every function in $\mathcal{P}_1$ belongs to $\mathcal{P}$ with
$a = m + 1$ and $\varepsilon = 1$. -/
theorem IsInClassP1.isInClassP {𝕜 : Type*} [RCLike 𝕜] {T : ℝ} (hT : 0 < T) {p : ℝ → 𝕜}
    (hp : IsInClassP1 T p) : IsInClassP T p := by
  classical
  rw [isInClassP1_iff] at hp
  rcases hp with ⟨ℓ, _, hdiff, ℓ₀, hℓ₀, hne₀⟩
  let P : ℕ → Prop := fun k ↦ k ≤ ℓ₀ ∧ iteratedDerivWithin k p (Icc 0 T) 0 ≠ 0
  have hex : ∃ k, P k := ⟨ℓ₀, le_rfl, hne₀⟩
  let m : ℕ := Nat.find hex
  have hm_spec : m ≤ ℓ₀ ∧ iteratedDerivWithin m p (Icc 0 T) 0 ≠ 0 := Nat.find_spec hex
  have hm_min : ∀ k < m + 1, k ≠ m → iteratedDerivWithin k p (Icc 0 T) 0 = 0 := by
    intro k hk hkm
    have hlt : k < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
    by_contra hkne
    exact Nat.find_min hex hlt ⟨hlt.le.trans hm_spec.1, hkne⟩
  obtain ⟨C, p₀, hC, hp₀, hbd⟩ := taylor_monomial_bound hT hdiff le_rfl
    (Nat.succ_le_of_lt (hm_spec.1.trans_lt hℓ₀)) hm_min hm_spec.2
  rw [isInClassP_iff]
  refine ⟨hdiff.continuousOn, C, m, (m : ℝ) + 1, 1, p₀, hC, by positivity, zero_lt_one, ?_,
    hp₀, hbd⟩
  linarith

/-- For $T > 0$, every function in $\widetilde{\mathcal{P}}_1^{\mathrm{min}}$ belongs to
$\widetilde{\mathcal{P}}$. -/
theorem IsInClassPTilde1Minimal.isInClassPTilde {𝕜 : Type*} [RCLike 𝕜] {T : ℝ}
    (hT : 0 < T) {p : ℝ → 𝕜} (hp : IsInClassPTilde1Minimal T p) :
    IsInClassPTilde T p := by
  rw [isInClassPTilde1Minimal_iff] at hp
  rcases hp with ⟨ℓ, _, hdiff, ℓ₀, hℓ₀, hzero_lt, hne, hzero_succ⟩
  have hzero : ∀ k < (ℓ₀ + 1) + 1, k ≠ ℓ₀ → iteratedDerivWithin k p (Icc 0 T) 0 = 0 := by
    intro k hk hk_ne
    have hle : k ≤ ℓ₀ + 1 := Nat.lt_succ_iff.mp hk
    rcases lt_trichotomy k ℓ₀ with hlt | rfl | hgt
    · exact hzero_lt k hlt
    · exact absurd rfl hk_ne
    · have hk_eq : k = ℓ₀ + 1 := by omega
      rw [hk_eq]; exact hzero_succ
  obtain ⟨C, p₀, hC, hp₀, hbd⟩ := taylor_monomial_bound hT hdiff (Nat.le_succ ℓ₀) hℓ₀ hzero hne
  rw [isInClassPTilde_iff]
  refine ⟨hdiff.continuousOn, C, ℓ₀, ((ℓ₀ + 1 : ℕ) : ℝ) + 1, p₀, hC, by positivity, ?_,
    hp₀, hbd⟩
  push_cast; linarith

end Inclusions

section CounterexamplesAndWitnesses

private lemma not_isInClassPTilde_of_sub_one_ge {𝕜 : Type*} [RCLike 𝕜] (p : ℝ → 𝕜)
    (hp0 : p 0 = 1) (hbad : ∀ C > 0, ∃ t ∈ Icc (0 : ℝ) 1, C * t ^ (2 : ℝ) < ‖p t - 1‖) :
    ¬ IsInClassPTilde (1 : ℝ) p := by
  rw [isInClassPTilde_iff]
  rintro ⟨_, C, m, a, p₀, hC, ha, hma, _, hbd⟩
  have hm0 : m = 0 := by
    by_contra hm
    have h0 := hbd 0 ⟨le_rfl, zero_le_one⟩
    rw [hp0, RCLike.ofReal_zero, zero_pow hm, mul_zero, sub_zero, norm_one,
      Real.zero_rpow ha.ne', mul_zero] at h0
    linarith
  subst hm0
  have hp₀1 : p₀ = 1 := by
    have h0 := hbd 0 ⟨le_rfl, zero_le_one⟩
    rw [hp0, RCLike.ofReal_zero, pow_zero, mul_one, Real.zero_rpow ha.ne', mul_zero] at h0
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm
  subst hp₀1
  obtain ⟨t, ht, ht_lt⟩ := hbad C hC
  have h1 := hbd t ht
  simp only [pow_zero, mul_one] at h1
  have hpow : t ^ a ≤ t ^ (2 : ℝ) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [Real.zero_rpow ha.ne', Real.zero_rpow two_ne_zero]
    · exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 (by linarith)
  linarith [mul_le_mul_of_nonneg_left hpow hC.le]

/-- Counterexample showing literal `IsInClassPTilde1` fails to imply `IsInClassPTilde`:
$p(t) = 1 + t$ on $[0, 1]$ satisfies `IsInClassPTilde1` with $\ell = 3$, $\ell_0 = 1$, yet fails
`IsInClassPTilde`. -/
theorem isInClassPTilde1_one_add_id_not_isInClassPTilde {𝕜 : Type*} [RCLike 𝕜] :
    IsInClassPTilde1 (1 : ℝ) (fun t : ℝ ↦ (1 : 𝕜) + (t : 𝕜)) ∧
      ¬ IsInClassPTilde (1 : ℝ) (fun t : ℝ ↦ (1 : 𝕜) + (t : 𝕜)) := by
  let p : ℝ → 𝕜 := fun t ↦ (1 : 𝕜) + (t : 𝕜)
  have hp_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) p :=
    contDiff_const.add (RCLike.ofRealCLM (K := 𝕜)).contDiff
  have hd_eq : deriv p = fun _ : ℝ ↦ (1 : 𝕜) := by
    ext t
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := by
      simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
    exact ((hasDerivAt_const t (1 : 𝕜)).add hlin).congr_deriv (zero_add 1) |>.deriv
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine ⟨?_, ?_⟩
  · rw [isInClassPTilde1_iff]
    refine ⟨3, by omega, hp_smooth.contDiffOn.of_le le_top, 1, by omega, ?_, ?_⟩
    · rw [iteratedDerivWithin_eq_iteratedDeriv hu (hp_smooth.contDiffAt.of_le le_top)
        (left_mem_Icc.mpr zero_le_one), iteratedDeriv_one, hd_eq]
      exact one_ne_zero
    · rw [iteratedDerivWithin_eq_iteratedDeriv hu (hp_smooth.contDiffAt.of_le le_top)
        (left_mem_Icc.mpr zero_le_one), iteratedDeriv_succ, iteratedDeriv_one, hd_eq,
        deriv_const]
  · refine not_isInClassPTilde_of_sub_one_ge p (by simp [p]) fun C hC ↦ ?_
    let t : ℝ := min (1 : ℝ) (1 / (2 * C))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_leC : t ≤ 1 / (2 * C) := min_le_right _ _
    refine ⟨t, ⟨ht_pos.le, ht_le1⟩, ?_⟩
    have hnorm : ‖p t - 1‖ = t := by
      simp only [p, add_sub_cancel_left, RCLike.norm_ofReal, abs_of_nonneg ht_pos.le]
    rw [hnorm, Real.rpow_two]
    have hCt : C * t ≤ 1 / 2 := calc
      C * t ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left ht_leC hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
    nlinarith

/-- Second counterexample showing literal `IsInClassPTilde1` fails to imply `IsInClassPTilde` when
$\ell_0 + 2 > \ell$: $p(t) = 1 + t^{3/2}$ on $[0, 1]$ satisfies `IsInClassPTilde1` with
$\ell = 1$, $\ell_0 = 0$ (even minimal), yet fails `IsInClassPTilde`. -/
theorem isInClassPTilde1_one_add_rpow_not_isInClassPTilde {𝕜 : Type*} [RCLike 𝕜] :
    IsInClassPTilde1 (1 : ℝ) (fun t : ℝ ↦ (1 : 𝕜) + ((t ^ (3 / 2 : ℝ) : ℝ) : 𝕜)) ∧
      ¬ IsInClassPTilde (1 : ℝ) (fun t : ℝ ↦ (1 : 𝕜) + ((t ^ (3 / 2 : ℝ) : ℝ) : 𝕜)) := by
  let p : ℝ → 𝕜 := fun t ↦ (1 : 𝕜) + ((t ^ (3 / 2 : ℝ) : ℝ) : 𝕜)
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt p (((3 / 2 : ℝ) * t ^ (3 / 2 - 1 : ℝ) : ℝ) : 𝕜) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * t ^ (3 / 2 - 1 : ℝ)) t :=
      Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
    have h2 : HasDerivAt (fun s : ℝ ↦ ((s ^ (3 / 2 : ℝ) : ℝ) : 𝕜))
        (((3 / 2 : ℝ) * t ^ (3 / 2 - 1 : ℝ) : ℝ) • (1 : 𝕜)) t := by
      simpa only [Function.comp_def, RCLike.ofRealCLM_apply, RCLike.ofReal_one] using
        ((RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t ^ (3 / 2 : ℝ))).scomp t h1
    rw [RCLike.real_smul_eq_coe_mul, mul_one] at h2
    exact ((hasDerivAt_const t (1 : 𝕜)).add h2).congr_deriv (zero_add _)
  have hp_diff : ContDiffOn ℝ 1 p (Icc 0 1) := by
    rw [contDiffOn_one_iff_derivWithin hu]
    refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
    have heq : EqOn (derivWithin p (Icc 0 1))
        (fun t : ℝ ↦ (((3 / 2 : ℝ) * t ^ (3 / 2 - 1 : ℝ) : ℝ) : 𝕜)) (Icc 0 1) := fun t ht ↦
      (hd t ht).hasDerivWithinAt.derivWithin (hu t ht)
    refine ContinuousOn.congr ?_ heq
    exact RCLike.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)))
  refine ⟨?_, ?_⟩
  · rw [isInClassPTilde1_iff]
    refine ⟨1, zero_lt_one, hp_diff, 0, zero_lt_one, ?_, ?_⟩
    · rw [iteratedDerivWithin_zero]
      simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · rw [iteratedDerivWithin_one, (hd 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt.derivWithin
        (hu 0 ⟨le_rfl, zero_le_one⟩), Real.zero_rpow (by norm_num : (3 / 2 - 1 : ℝ) ≠ 0),
        mul_zero, RCLike.ofReal_zero]
  · refine not_isInClassPTilde_of_sub_one_ge p
      (by simp [p, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]) fun C hC ↦ ?_
    let t : ℝ := min (1 : ℝ) (1 / (4 * C ^ 2))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_leC : t ≤ 1 / (4 * C ^ 2) := min_le_right _ _
    refine ⟨t, ⟨ht_pos.le, ht_le1⟩, ?_⟩
    have hnorm : ‖p t - 1‖ = t ^ (3 / 2 : ℝ) := by
      simp only [p, add_sub_cancel_left, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    rw [hnorm]
    have hsq : Real.sqrt t ≤ 1 / (2 * C) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc t ≤ 1 / (4 * C ^ 2) := ht_leC
        _ = (1 / (2 * C)) ^ 2 := by ring
    have hhalf : t ^ (1 / 2 : ℝ) ≤ 1 / (2 * C) := by rwa [← Real.sqrt_eq_rpow]
    have hC_half : C * t ^ (1 / 2 : ℝ) ≤ 1 / 2 := calc
      C * t ^ (1 / 2 : ℝ) ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hhalf hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
    have hsplit : t ^ (3 / 2 : ℝ) = t ^ (1 / 2 : ℝ) * t := by
      have h1 : t ^ (3 / 2 : ℝ) = t ^ (1 / 2 : ℝ) * t ^ (1 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      rwa [Real.rpow_one] at h1
    have hsplit2 : t ^ (2 : ℝ) = t * t := by rw [Real.rpow_two, sq]
    have hpow_pos : 0 < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
    have hprod : C * t ^ (2 : ℝ) = (C * t ^ (1 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := by
      have h2 : t ^ (2 : ℝ) = t ^ (1 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      rw [h2]; ring
    rw [hprod]
    nlinarith

/-- Positive witness: $t \mapsto 1 + t^2$ belongs to $\widetilde{\mathcal{P}}$ for every $T \in
\mathbb{R}$. -/
theorem isInClassPTilde_one_add_sq {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) :
    IsInClassPTilde T (fun t : ℝ ↦ (1 : 𝕜) + (t : 𝕜) ^ 2) := by
  rw [isInClassPTilde_iff]
  refine ⟨continuousOn_const.add (RCLike.continuous_ofReal.continuousOn.pow 2),
    1, 0, 2, 1, zero_lt_one, zero_lt_two, by norm_num, one_ne_zero, fun t ht ↦ ?_⟩
  simp only [pow_zero, mul_one, add_sub_cancel_left, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg ht.1, Real.rpow_two, one_mul, le_refl]

/-- Positive witness: $t \mapsto 1 + t^2$ belongs to $\mathcal{P}_0$ for every $T \in \mathbb{R}$.
-/
theorem isInClassP0_one_add_sq {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) :
    IsInClassP0 T (fun t : ℝ ↦ (1 : 𝕜) + (t : 𝕜) ^ 2) := by
  rw [isInClassP0_iff]
  refine ⟨continuousOn_const.add (RCLike.continuous_ofReal.continuousOn.pow 2), ?_⟩
  simp [one_ne_zero]

/-- Separation witness: $t \mapsto t$ belongs to $\widetilde{\mathcal{P}} \setminus \mathcal{P}_0$
for every $T \in \mathbb{R}$. -/
theorem isInClassPTilde_coe {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) :
    IsInClassPTilde T (fun t : ℝ ↦ (t : 𝕜)) := by
  rw [isInClassPTilde_iff]
  refine ⟨RCLike.continuous_ofReal.continuousOn, 1, 1, 3, 1, zero_lt_one, by norm_num,
    by norm_num, one_ne_zero, fun t ht ↦ ?_⟩
  simp only [pow_one, one_mul, sub_self, norm_zero]
  exact Real.rpow_nonneg ht.1 _

/-- Separation witness: $t \mapsto t$ does not belong to $\mathcal{P}_0$ for any $T \in
\mathbb{R}$. -/
theorem not_isInClassP0_coe {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) :
    ¬ IsInClassP0 T (fun t : ℝ ↦ (t : 𝕜)) := by
  rw [isInClassP0_iff]
  rintro ⟨_, h0⟩
  exact h0 RCLike.ofReal_zero

/-- Positive witness: the constant function $t \mapsto 1$ belongs to $\mathcal{P}_0$ for every
$T \in \mathbb{R}$. -/
theorem isInClassP0_const_one {𝕜 : Type*} [TopologicalSpace 𝕜] [Ring 𝕜] [Nontrivial 𝕜] (T : ℝ) :
    IsInClassP0 T (fun _ : ℝ ↦ (1 : 𝕜)) := by
  rw [isInClassP0_iff]
  exact ⟨continuousOn_const, one_ne_zero⟩

/-- Separation witness ($\mathcal{P}_0 \not\subseteq \mathcal{P}$): the continuous function
$p(t) = 1 + (1 - \ln t)^{-1}$ (with $p(0) = 1$) belongs to $\mathcal{P}_0$ on $[0, 1]$ yet fails
$\mathcal{P}$. -/
theorem exists_isInClassP0_not_isInClassP {𝕜 : Type*} [RCLike 𝕜] :
    ∃ p : ℝ → 𝕜, IsInClassP0 (1 : ℝ) p ∧ ¬ IsInClassP (1 : ℝ) p := by
  let f : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 else 1 + (1 - Real.log t)⁻¹
  let p : ℝ → 𝕜 := fun t ↦ (f t : 𝕜)
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [ContinuousWithinAt]; simp only [f, le_rfl, ↓reduceIte]
      have hlog : Tendsto (fun s : ℝ ↦ 1 - Real.log s) (𝓝[>] 0) atTop := by
        rw [tendsto_atTop]
        intro b
        filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (1 - b))]
          with s hs
        linarith
      have h1 : Tendsto (fun s : ℝ ↦ 1 + (1 - Real.log s)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        have hinv : Tendsto (fun s : ℝ ↦ (1 - Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
          hlog.inv_tendsto_atTop
        simpa only [add_zero] using tendsto_const_nhds.add hinv
      have hsplit : Icc (0 : ℝ) 1 = insert 0 (Ioc 0 1) := by
        ext x; simp only [mem_Icc, mem_insert_iff, mem_Ioc]; constructor <;> intro h
        · rcases eq_or_lt_of_le h.1 with rfl | hx <;> [left; right] <;> simp_all
        · rcases h with rfl | hx <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨hx.1.le, hx.2⟩]
      rw [hsplit, nhdsWithin_insert, tendsto_sup]
      refine ⟨?_, ?_⟩
      · simpa only [f, le_rfl, ↓reduceIte] using tendsto_pure_nhds f 0
      · refine (h1.mono_left (nhdsWithin_mono 0 Ioc_subset_Ioi_self)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ∈ Ioc (0 : ℝ) 1)
        simp [hs.1.not_ge]
    · have hlt : 1 - Real.log t ≠ 0 := by linarith [Real.log_nonpos ht0.le ht.2]
      have hcont : ContinuousAt (fun s : ℝ ↦ 1 + (1 - Real.log s)⁻¹) t :=
        continuousAt_const.add ((continuousAt_const.sub (Real.continuousAt_log ht0.ne')).inv₀ hlt)
      refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [f, ht0.not_ge])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht0)] with s (hs : 0 < s)
      simp [f, hs.not_ge]
  refine ⟨p, ?_, ?_⟩
  · rw [isInClassP0_iff]
    refine ⟨RCLike.continuous_ofReal.comp_continuousOn hf_cont, ?_⟩
    simp [p, f]
  · rw [isInClassP_iff]
    rintro ⟨_, C, m, a, ε, p₀, hC, ha, hε, hεa, _, hbd⟩
    have hm0 : m = 0 := by
      by_contra hm
      have h0 := hbd 0 ⟨le_rfl, zero_le_one⟩
      simp only [p, f, le_rfl, ↓reduceIte, RCLike.ofReal_one, RCLike.ofReal_zero, zero_pow hm,
        mul_zero, sub_zero, norm_one, Real.zero_rpow ha.ne'] at h0
      linarith
    subst hm0
    have hp₀1 : p₀ = 1 := by
      have h0 := hbd 0 ⟨le_rfl, zero_le_one⟩
      simp only [p, f, le_rfl, ↓reduceIte, RCLike.ofReal_one, RCLike.ofReal_zero, pow_zero,
        mul_one, Real.zero_rpow ha.ne', mul_zero] at h0
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm
    subst hp₀1
    have ha_ge : ε ≤ a := by linarith
    have hlim : Tendsto (fun t : ℝ ↦ (1 - Real.log t) * t ^ ε) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ ε - Real.log t * t ^ ε) (𝓝[>] 0) (𝓝 0) := by
        have hpow : Tendsto (fun t : ℝ ↦ t ^ ε) (𝓝[>] 0) (𝓝 0) := by
          have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ ε) (Ioi 0) 0 :=
            (Real.continuous_rpow_const hε.le).continuousWithinAt
          simpa [Real.zero_rpow hε.ne'] using hcont.tendsto
        simpa only [sub_zero] using hpow.sub (tendsto_log_mul_rpow_nhdsGT_zero hε)
      refine h1.congr' (Eventually.of_forall fun t ↦ by ring)
    have hge : ∀ᶠ t in 𝓝[>] 0, 1 / C ≤ (1 - Real.log t) * t ^ ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have h1 := hbd t (Ioo_subset_Icc_self ht)
      have hlog_pos : 0 < 1 - Real.log t := by linarith [Real.log_nonpos ht.1.le ht.2.le]
      have hnorm : ‖p t - 1 * (t : 𝕜) ^ 0‖ = (1 - Real.log t)⁻¹ := by
        simp only [p, f, ht.1.not_ge, ↓reduceIte, pow_zero, mul_one, RCLike.ofReal_add,
          RCLike.ofReal_one, add_sub_cancel_left, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hlog_pos)]
      have hpow_le : t ^ a ≤ t ^ ε :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le ha_ge
      have hinv : (1 - Real.log t)⁻¹ ≤ C * t ^ ε :=
        hnorm ▸ h1.trans (mul_le_mul_of_nonneg_left hpow_le hC.le)
      have hmul : 1 ≤ (1 - Real.log t) * (C * t ^ ε) := by
        have h := mul_le_mul_of_nonneg_left hinv hlog_pos.le
        rwa [mul_inv_cancel₀ hlog_pos.ne'] at h
      rw [div_le_iff₀ hC]
      linarith [show (1 - Real.log t) * (C * t ^ ε) = (1 - Real.log t) * t ^ ε * C by ring]
    have hcontra : 1 / C ≤ 0 := ge_of_tendsto hlim hge
    linarith [div_pos one_pos hC]

/-- Separation witness showing literal `IsPiecewiseConstantOn` allows nonzero spikes at interior
breakpoints while vanishing everywhere else on $(0, 2)$. -/
theorem exists_isPiecewiseConstantOn_ae_zero_ne_zero {𝕜 : Type*} [Ring 𝕜] [Nontrivial 𝕜] :
    ∃ p : ℝ → 𝕜, IsPiecewiseConstantOn (2 : ℝ) p ∧
      (∀ x ∈ Ioo (0 : ℝ) 2, x ≠ 1 → p x = 0) ∧ p 1 ≠ 0 := by
  let p : ℝ → 𝕜 := fun x ↦ if x = 1 then 1 else 0
  refine ⟨p, ?_, fun x _ hx ↦ by simp [p, hx], by simp [p]⟩
  rw [isPiecewiseConstantOn_iff]
  let t : Fin 3 → ℝ := ![0, 1, 2]
  have hmono : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  refine ⟨2, t, zero_lt_two, rfl, rfl, hmono, fun k ↦ ⟨0, fun x hx ↦ ?_⟩⟩
  fin_cases k
  · have hne : x ≠ 1 := (hx.2 : x < 1).ne
    simp [p, hne]
  · have hne : x ≠ 1 := (hx.1 : 1 < x).ne'
    simp [p, hne]

end CounterexamplesAndWitnesses

/-! ### 3. Uniform Asymptotic Remainder and Fractional-Integral Asymptotics -/

section UniformBoundAndRLAsymptotics

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Uniform $O(s^{m + \varepsilon})$ remainder bound on $[0, T]$ for $p \in \mathcal{P}$ when
$T > 0$, with $C' = C T^{a - m - \varepsilon} > 0$. -/
theorem norm_sub_le_mul_rpow_of_isInClassP {T : ℝ} (hT : 0 < T) {p : ℝ → 𝕜}
    (hp : IsInClassP T p) :
    ∃ (C' : ℝ) (m : ℕ) (ε : ℝ) (p₀ : 𝕜),
      0 < C' ∧ 0 < ε ∧ p₀ ≠ 0 ∧
        ∀ s ∈ Icc 0 T, ‖p s - p₀ * (s : 𝕜) ^ m‖ ≤ C' * s ^ ((m : ℝ) + ε) := by
  rw [isInClassP_iff] at hp
  rcases hp with ⟨_, C, m, a, ε, p₀, hC, ha, hε, hεa, hp₀, hbd⟩
  refine ⟨C * T ^ (a - (m : ℝ) - ε), m, ε, p₀, mul_pos hC (Real.rpow_pos_of_pos hT _),
    hε, hp₀, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · have hmε_pos : 0 < (m : ℝ) + ε := by positivity
    simpa [Real.zero_rpow ha.ne', Real.zero_rpow hmε_pos.ne'] using hbd 0 hs
  · have hexp_nn : 0 ≤ a - (m : ℝ) - ε := by linarith
    have hsplit : s ^ a = s ^ ((m : ℝ) + ε) * s ^ (a - (m : ℝ) - ε) := by
      rw [← Real.rpow_add hs_pos]; congr 1; ring
    have hpow_le : s ^ (a - (m : ℝ) - ε) ≤ T ^ (a - (m : ℝ) - ε) :=
      Real.rpow_le_rpow hs.1 hs.2 hexp_nn
    calc ‖p s - p₀ * (s : 𝕜) ^ m‖ ≤ C * s ^ a := hbd s hs
      _ = C * (s ^ ((m : ℝ) + ε) * s ^ (a - (m : ℝ) - ε)) := by rw [hsplit]
      _ ≤ C * (s ^ ((m : ℝ) + ε) * T ^ (a - (m : ℝ) - ε)) := by gcongr
      _ = C * T ^ (a - (m : ℝ) - ε) * s ^ ((m : ℝ) + ε) := by ring

/-- Uniform $O(s^{m + \varepsilon})$ remainder bound on $[0, 1]$ for $p \in \mathcal{P}$ whenever
$T \ge 1$. -/
theorem norm_sub_le_mul_rpow_on_Icc_one_of_isInClassP {T : ℝ} (hT : 1 ≤ T) {p : ℝ → 𝕜}
    (hp : IsInClassP T p) :
    ∃ (C' : ℝ) (m : ℕ) (ε : ℝ) (p₀ : 𝕜),
      0 < C' ∧ 0 < ε ∧ p₀ ≠ 0 ∧
        ∀ s ∈ Icc 0 1, ‖p s - p₀ * (s : 𝕜) ^ m‖ ≤ C' * s ^ ((m : ℝ) + ε) := by
  obtain ⟨C', m, ε, p₀, hC', hε, hp₀, hbd⟩ :=
    norm_sub_le_mul_rpow_of_isInClassP (zero_lt_one.trans_le hT) hp
  exact ⟨C', m, ε, p₀, hC', hε, hp₀, fun s hs ↦ hbd s ⟨hs.1, hs.2.trans hT⟩⟩

/-- Asymptotic representation $p(s) = p_0 s^m + O(s^{m + \varepsilon})$ in $\mathcal{N}_{[0, T]}(0)$
for $p \in \mathcal{P}$ when $T > 0$. -/
theorem isBigO_sub_of_isInClassP {T : ℝ} (hT : 0 < T) {p : ℝ → 𝕜} (hp : IsInClassP T p) :
    ∃ (m : ℕ) (ε : ℝ) (p₀ : 𝕜),
      0 < ε ∧ p₀ ≠ 0 ∧
        (fun s ↦ p s - p₀ * (s : 𝕜) ^ m) =O[𝓝[Icc 0 T] 0] fun s ↦ s ^ ((m : ℝ) + ε) := by
  obtain ⟨C', m, ε, p₀, _, hε, hp₀, hbd⟩ := norm_sub_le_mul_rpow_of_isInClassP hT hp
  refine ⟨m, ε, p₀, hε, hp₀, IsBigO.of_bound C' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
  exact hbd s hs

private lemma rpow_isLittleO_rpow_nhdsGT_zero {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ t ^ b) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ a := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact fun h ↦ absurd h (Real.rpow_pos_of_pos ht _).ne'
  · have hlim : Tendsto (fun t : ℝ ↦ t ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ (b - a)) (Ioi 0) 0 :=
        (Real.continuous_rpow_const (sub_pos.mpr hab).le).continuousWithinAt
      simpa [Real.zero_rpow (sub_pos.mpr hab).ne'] using hcont.tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_sub ht]

private lemma riemannLiouvilleIntegral_sub_isBigO_of_bound {T α C b : ℝ} {m : ℕ} {p : ℝ → 𝕜}
    {p₀ : 𝕜} (hα : 0 < α) (hb : 0 ≤ b) (hp_cont : ContinuousOn p (Icc 0 T))
    (hbd : ∀ s ∈ Icc 0 T, ‖p s - p₀ * (s : 𝕜) ^ m‖ ≤ C * s ^ b) :
    (fun t ↦ riemannLiouvilleIntegral α 0 p t -
      (Real.Gamma (m + 1) / Real.Gamma (α + m + 1) * t ^ (α + m) : ℝ) • p₀)
      =O[𝓝[Ioo 0 T] 0] fun t ↦ t ^ (α + b) := by
  let q : ℝ → 𝕜 := fun s ↦ p₀ * (s : 𝕜) ^ m
  have hq_cont : ContinuousOn q (Icc 0 T) :=
    continuousOn_const.mul (RCLike.continuous_ofReal.continuousOn.pow m)
  refine IsBigO.of_bound (|C * Real.Gamma (b + 1) / Real.Gamma (α + b + 1)|) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioo 0 T)
  have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
  have hp_int : RiemannLiouvilleIntegrable α 0 p t :=
    ContinuousOn.riemannLiouvilleIntegrable hα (hp_cont.mono hsub_icc)
  have hq_int : RiemannLiouvilleIntegrable α 0 q t :=
    ContinuousOn.riemannLiouvilleIntegrable hα (hq_cont.mono hsub_icc)
  have hq_eq : riemannLiouvilleIntegral α 0 q t =
      (Real.Gamma (m + 1) / Real.Gamma (α + m + 1) * t ^ (α + m) : ℝ) • p₀ := by
    have h1 : riemannLiouvilleIntegral α 0 q t =
        riemannLiouvilleIntegral α 0 (fun s ↦ ((s - 0) ^ (m : ℝ)) • p₀) t := by
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      simp only [q, sub_zero, Real.rpow_natCast, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_pow,
        mul_comm]
    have h2 : riemannLiouvilleIntegral α 0 (fun s ↦ ((s - 0) ^ (m : ℝ)) • p₀) t =
        (riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ (s - 0) ^ (m : ℝ)) t) • p₀ := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_smul, smul_eq_mul]
    have hm1 : (-1 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)
    rw [h1, h2, riemannLiouvilleIntegral_sub_rpow hα hm1 ht.1, sub_zero]
  rw [← hq_eq, ← riemannLiouvilleIntegral_sub hp_int hq_int, riemannLiouvilleIntegral_def]
  have hpow_int : RiemannLiouvilleIntegrable α 0 (fun s : ℝ ↦ (s - 0) ^ b) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hb)
  have hdom : IntegrableOn
      (fun s : ℝ ↦ C * (((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ b)) (Ioo 0 t) :=
    hpow_int.const_mul C
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hnorm_le : ‖∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • (p s - q s)‖ ≤
      ∫ s in Ioo 0 t, C * (((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ b) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hkern_pos : 0 < (t - s) ^ (α - 1) / Real.Gamma α :=
      div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hG
    rw [norm_smul, Real.norm_of_nonneg hkern_pos.le]
    have hs_bd := hbd s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
    calc (t - s) ^ (α - 1) / Real.Gamma α * ‖p s - q s‖
        ≤ (t - s) ^ (α - 1) / Real.Gamma α * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left hs_bd hkern_pos.le
      _ = C * (((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ b) := by rw [sub_zero]; ring
  have hint_eq : ∫ s in Ioo 0 t, C * (((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ b) =
      (C * Real.Gamma (b + 1) / Real.Gamma (α + b + 1)) * t ^ (α + b) := by
    rw [integral_const_mul]
    have hrl : (∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ b) =
        riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ (s - 0) ^ b) t := by
      rw [riemannLiouvilleIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (smul_eq_mul _ _).symm
    rw [hrl, riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < b) ht.1, sub_zero]
    ring
  rw [hint_eq] at hnorm_le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht.1.le _))

/-- Fractional-integral asymptotic expansion on $\mathcal{P}$: for $T > 0$, $\alpha > 0$, and
$p \in \mathcal{P}$, $I_{0^+}^\alpha p(t) = \frac{\Gamma(m + 1)}{\Gamma(\alpha + m + 1)}
t^{\alpha + m} p_0 + O(t^{\alpha + m + \varepsilon})$ in $\mathcal{N}_{(0, T)}(0)$. -/
theorem riemannLiouvilleIntegral_sub_isBigO_of_isInClassP {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    {p : ℝ → 𝕜} (hp : IsInClassP T p) :
    ∃ m : ℕ, ∃ p₀ : 𝕜, p₀ ≠ 0 ∧ ∃ ε > 0,
      (fun t ↦ riemannLiouvilleIntegral α 0 p t -
        (Real.Gamma (m + 1) / Real.Gamma (α + m + 1) * t ^ (α + m) : ℝ) • p₀)
        =O[𝓝[Ioo 0 T] 0] fun t ↦ t ^ (α + m + ε) := by
  have hp_cont : ContinuousOn p (Icc 0 T) := (isInClassP_iff.mp hp).1
  obtain ⟨C', m, ε, p₀, _, hε, hp₀, hbd⟩ := norm_sub_le_mul_rpow_of_isInClassP hT hp
  refine ⟨m, p₀, hp₀, ε, hε, ?_⟩
  simpa only [add_assoc] using
    riemannLiouvilleIntegral_sub_isBigO_of_bound hα (by positivity : 0 ≤ (m : ℝ) + ε) hp_cont hbd

/-- Little-$o$ fractional-integral asymptotic expansion on $\mathcal{P}$: for $T > 0$, $\alpha > 0$,
and $p \in \mathcal{P}$, $I_{0^+}^\alpha p(t) = \frac{\Gamma(m + 1)}{\Gamma(\alpha + m + 1)}
t^{\alpha + m} p_0 + o(t^{\alpha + m})$ as $t \to 0^+$. -/
theorem riemannLiouvilleIntegral_sub_isLittleO_of_isInClassP {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    {p : ℝ → 𝕜} (hp : IsInClassP T p) :
    ∃ m : ℕ, ∃ p₀ : 𝕜, p₀ ≠ 0 ∧
      (fun t ↦ riemannLiouvilleIntegral α 0 p t -
        (Real.Gamma (m + 1) / Real.Gamma (α + m + 1) * t ^ (α + m) : ℝ) • p₀)
        =o[𝓝[>] 0] fun t ↦ t ^ (α + m) := by
  obtain ⟨m, p₀, hp₀, ε, hε, hO⟩ := riemannLiouvilleIntegral_sub_isBigO_of_isInClassP hT hα hp
  rw [nhdsWithin_Ioo_eq_nhdsGT hT] at hO
  exact ⟨m, p₀, hp₀, hO.trans_isLittleO (rpow_isLittleO_rpow_nhdsGT_zero (by linarith))⟩

/-- Two-order fractional-integral asymptotic expansion on $\widetilde{\mathcal{P}}$: for
$T > 0$, $\alpha > 0$, and $p \in \widetilde{\mathcal{P}}$, there exist $m \in \mathbb{N}$,
$a \ge m + 2$, and $p_0 \ne 0$ giving both the $O(t^{\alpha + a})$ remainder for
$I_{0^+}^\alpha p$ and the $O(t^{2\alpha + a})$ remainder for $I_{0^+}^{2\alpha} p$. -/
theorem riemannLiouvilleIntegral_sub_isBigO_of_isInClassPTilde {T α : ℝ} (hT : 0 < T)
    (hα : 0 < α) {p : ℝ → 𝕜} (hp : IsInClassPTilde T p) :
    ∃ m : ℕ, ∃ a : ℝ, (m : ℝ) + 2 ≤ a ∧ ∃ p₀ : 𝕜, p₀ ≠ 0 ∧
      (fun t ↦ riemannLiouvilleIntegral α 0 p t -
        (Real.Gamma (m + 1) / Real.Gamma (α + m + 1) * t ^ (α + m) : ℝ) • p₀)
        =O[𝓝[>] 0] (fun t ↦ t ^ (α + a)) ∧
      (fun t ↦ riemannLiouvilleIntegral (2 * α) 0 p t -
        (Real.Gamma (m + 1) / Real.Gamma (2 * α + m + 1) * t ^ (2 * α + m) : ℝ) • p₀)
        =O[𝓝[>] 0] fun t ↦ t ^ (2 * α + a) := by
  rw [isInClassPTilde_iff] at hp
  rcases hp with ⟨hp_cont, C, m, a, p₀, _, ha, hma, hp₀, hbd⟩
  have h1 := riemannLiouvilleIntegral_sub_isBigO_of_bound hα ha.le hp_cont hbd
  have h2 := riemannLiouvilleIntegral_sub_isBigO_of_bound (by positivity : 0 < 2 * α)
    ha.le hp_cont hbd
  rw [nhdsWithin_Ioo_eq_nhdsGT hT] at h1 h2
  exact ⟨m, a, hma, p₀, hp₀, h1, h2⟩

/-- Little-$o$ fractional-integral expansion on $\widetilde{\mathcal{P}}$ for $0 < \alpha < 2$:
both $I_{0^+}^\alpha p(t)$ and $I_{0^+}^{2\alpha} p(t)$ have remainder $o(t^{2\alpha + m})$ as
$t \to 0^+$. -/
theorem riemannLiouvilleIntegral_sub_isLittleO_of_isInClassPTilde {T α : ℝ} (hT : 0 < T)
    (hα : 0 < α) (hα2 : α < 2) {p : ℝ → 𝕜} (hp : IsInClassPTilde T p) :
    ∃ m : ℕ, ∃ p₀ : 𝕜, p₀ ≠ 0 ∧
      (fun t ↦ riemannLiouvilleIntegral α 0 p t -
        (Real.Gamma (m + 1) / Real.Gamma (α + m + 1) * t ^ (α + m) : ℝ) • p₀)
        =o[𝓝[>] 0] (fun t ↦ t ^ (2 * α + m)) ∧
      (fun t ↦ riemannLiouvilleIntegral (2 * α) 0 p t -
        (Real.Gamma (m + 1) / Real.Gamma (2 * α + m + 1) * t ^ (2 * α + m) : ℝ) • p₀)
        =o[𝓝[>] 0] fun t ↦ t ^ (2 * α + m) := by
  obtain ⟨m, a, hma, p₀, hp₀, hO1, hO2⟩ :=
    riemannLiouvilleIntegral_sub_isBigO_of_isInClassPTilde hT hα hp
  refine ⟨m, p₀, hp₀,
    hO1.trans_isLittleO (rpow_isLittleO_rpow_nhdsGT_zero (by linarith)),
    hO2.trans_isLittleO (rpow_isLittleO_rpow_nhdsGT_zero (by linarith))⟩

end UniformBoundAndRLAsymptotics

section ClassP0Asymptotic

/-- Fractional-integral asymptotic expansion on $\mathcal{P}_0$: for $T > 0$, $\alpha > 0$, and
$p \in \mathcal{P}_0$, $I_{0^+}^\alpha p(t) = \frac{t^\alpha}{\Gamma(\alpha + 1)} p(0) +
o(t^\alpha)$ as $t \to 0^+$. -/
theorem riemannLiouvilleIntegral_isLittleO_of_isInClassP0 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T α : ℝ} (hT : 0 < T) (hα : 0 < α) {p : ℝ → E}
    (hp : IsInClassP0 T p) :
    (fun t ↦ riemannLiouvilleIntegral α 0 p t - ((t ^ α / Real.Gamma (α + 1) : ℝ) • p 0))
      =o[𝓝[>] 0] fun t ↦ t ^ α := by
  have hp_cont : ContinuousOn p (Icc 0 T) := (isInClassP0_iff.mp hp).1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let δ : ℝ := c * Real.Gamma (α + 1)
  have hδ : 0 < δ := mul_pos hc hG1
  have htend : Tendsto p (𝓝[Icc 0 T] 0) (𝓝 (p 0)) :=
    hp_cont.continuousWithinAt (left_mem_Icc.mpr hT.le)
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨η, hη, hdist⟩ := htend δ hδ
  filter_upwards [Ioo_mem_nhdsGT (lt_min hT hη)] with t ht
  have htT : t < T := ht.2.trans_le (min_le_left _ _)
  have htη : t < η := ht.2.trans_le (min_le_right _ _)
  have hp_int : RiemannLiouvilleIntegrable α 0 p t :=
    ContinuousOn.riemannLiouvilleIntegrable hα (hp_cont.mono (Icc_subset_Icc_right htT.le))
  have hc_int : RiemannLiouvilleIntegrable α 0 (fun _ : ℝ ↦ p 0) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const
  have hconst : ((t ^ α / Real.Gamma (α + 1) : ℝ) • p 0) =
      riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ p 0) t := by
    rw [riemannLiouvilleIntegral_const hα ht.1.le (p 0), sub_zero]
  rw [hconst, ← riemannLiouvilleIntegral_sub hp_int hc_int]
  have hM : ∀ s ∈ Ioo 0 t, ‖p s - p 0‖ ≤ δ := fun s hs ↦ by
    have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT.le⟩
    have hds : dist s 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans htη
    rw [← dist_eq_norm]
    exact (hdist hs_icc hds).le
  have hbd := norm_riemannLiouvilleIntegral_le hα ht.1.le hM
  rw [sub_zero] at hbd
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  calc ‖riemannLiouvilleIntegral α 0 (p - fun _ ↦ p 0) t‖
      ≤ δ * t ^ α / Real.Gamma (α + 1) := hbd
    _ = c * t ^ α := by dsimp only [δ]; field_simp [hG1.ne']

end ClassP0Asymptotic

/-! ### 4. One-Term and Two-Term Power-Asymptotic Identification Lemmas -/

section PowerAsymptoticSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_rpow_neg_smul_nhdsGT_zero {γ : ℝ} {g : ℝ → E}
    (hg : g =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ) :
    Tendsto (fun t : ℝ ↦ (t ^ (-γ) : ℝ) • g t) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (hg.norm_left.tendsto_div_nhds_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_neg ht.le,
    inv_mul_eq_div]

private lemma tendsto_rpow_neg_smul_add {γ : ℝ} {d : E} {f : ℝ → E}
    (hf : f =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ) :
    Tendsto (fun t : ℝ ↦ (t ^ (-γ) : ℝ) • ((t ^ γ : ℝ) • d + f t)) (𝓝[>] 0) (𝓝 d) := by
  have hlim : Tendsto (fun t : ℝ ↦ d + (t ^ (-γ) : ℝ) • f t) (𝓝[>] 0) (𝓝 d) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_rpow_neg_smul_nhdsGT_zero hf)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_add, smul_smul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_smul]

private lemma eq_of_rpow_smul_add_isLittleO_lt_absurd {γ₁ γ₂ : ℝ} {d₁ d₂ : E} {f₁ f₂ : ℝ → E}
    (hlt : γ₂ < γ₁) (hd₂ : d₂ ≠ 0)
    (heq : (fun t ↦ (t ^ γ₁ : ℝ) • d₁ + f₁ t) =ᶠ[𝓝[>] 0] fun t ↦ (t ^ γ₂ : ℝ) • d₂ + f₂ t)
    (hf₁ : f₁ =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ₁) (hf₂ : f₂ =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ₂) :
    False := by
  have h1 : Tendsto (fun t : ℝ ↦ (t ^ (-γ₂) : ℝ) • ((t ^ γ₁ : ℝ) • d₁ + f₁ t))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ (t ^ (γ₁ - γ₂) : ℝ) • d₁) (𝓝[>] 0) (𝓝 ((0 : ℝ) • d₁)) := by
      have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ (γ₁ - γ₂)) (Ioi 0) 0 :=
        (Real.continuous_rpow_const (sub_pos.mpr hlt).le).continuousWithinAt
      refine Tendsto.smul ?_ tendsto_const_nhds
      simpa [Real.zero_rpow (sub_pos.mpr hlt).ne'] using hcont.tendsto
    rw [zero_smul] at hpow
    have hf1_sub : Tendsto (fun t : ℝ ↦ (t ^ (-γ₂) : ℝ) • f₁ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_neg_smul_nhdsGT_zero (hf₁.trans (rpow_isLittleO_rpow_nhdsGT_zero hlt))
    have hlim : Tendsto (fun t : ℝ ↦ (t ^ (γ₁ - γ₂) : ℝ) • d₁ + (t ^ (-γ₂) : ℝ) • f₁ t)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [add_zero] using hpow.add hf1_sub
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_add, smul_smul, ← Real.rpow_add ht, neg_add_eq_sub]
  have h2 : Tendsto (fun t : ℝ ↦ (t ^ (-γ₂) : ℝ) • ((t ^ γ₁ : ℝ) • d₁ + f₁ t))
      (𝓝[>] 0) (𝓝 d₂) := by
    refine (tendsto_rpow_neg_smul_add hf₂).congr' ?_
    filter_upwards [heq] with t hteq
    rw [hteq]
  exact hd₂ (tendsto_nhds_unique h1 h2).symm

/-- One-term power-asymptotic identification lemma: if
$t^{\gamma_1} d_1 + f_1(t) = t^{\gamma_2} d_2 + f_2(t)$ eventually as $t \to 0^+$ with
$d_1, d_2 \ne 0$, $f_1 = o(t^{\gamma_1})$, and $f_2 = o(t^{\gamma_2})$, then
$\gamma_1 = \gamma_2$ and $d_1 = d_2$. -/
theorem eq_of_rpow_smul_add_isLittleO_eq {γ₁ γ₂ : ℝ} {d₁ d₂ : E} {f₁ f₂ : ℝ → E}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (heq : (fun t ↦ (t ^ γ₁ : ℝ) • d₁ + f₁ t) =ᶠ[𝓝[>] 0] fun t ↦ (t ^ γ₂ : ℝ) • d₂ + f₂ t)
    (hf₁ : f₁ =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ₁) (hf₂ : f₂ =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ₂) :
    γ₁ = γ₂ ∧ d₁ = d₂ := by
  have hγ : γ₁ = γ₂ := by
    rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
    · exact absurd hlt (fun h ↦ eq_of_rpow_smul_add_isLittleO_lt_absurd h hd₁ heq.symm hf₂ hf₁)
    · rfl
    · exact absurd hgt (fun h ↦ eq_of_rpow_smul_add_isLittleO_lt_absurd h hd₂ heq hf₁ hf₂)
  subst hγ
  refine ⟨rfl, ?_⟩
  have h1 : Tendsto (fun t : ℝ ↦ (t ^ (-γ₁) : ℝ) • ((t ^ γ₁ : ℝ) • d₁ + f₁ t))
      (𝓝[>] 0) (𝓝 d₁) := tendsto_rpow_neg_smul_add hf₁
  have h2 : Tendsto (fun t : ℝ ↦ (t ^ (-γ₁) : ℝ) • ((t ^ γ₁ : ℝ) • d₁ + f₁ t))
      (𝓝[>] 0) (𝓝 d₂) := by
    refine (tendsto_rpow_neg_smul_add hf₂).congr' ?_
    filter_upwards [heq] with t hteq
    rw [hteq]
  exact tendsto_nhds_unique h1 h2

/-- Two-term power-asymptotic identification lemma: if
$t^{\gamma_1} a_1 + t^{\beta_1} b_1 + f_1(t) = t^{\gamma_2} a_2 + t^{\beta_2} b_2 + f_2(t)$
eventually as $t \to 0^+$ with $\gamma_1 < \beta_1$, $\gamma_2 < \beta_2$,
$a_1, a_2, b_1, b_2 \ne 0$, $f_1 = o(t^{\beta_1})$, and $f_2 = o(t^{\beta_2})$, then
$\gamma_1 = \gamma_2$, $\beta_1 = \beta_2$, $a_1 = a_2$, and $b_1 = b_2$. -/
theorem eq_of_two_rpow_smul_add_isLittleO_eq {γ₁ γ₂ β₁ β₂ : ℝ} {a₁ a₂ b₁ b₂ : E}
    {f₁ f₂ : ℝ → E} (hβ₁ : γ₁ < β₁) (hβ₂ : γ₂ < β₂)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : (fun t ↦ (t ^ γ₁ : ℝ) • a₁ + (t ^ β₁ : ℝ) • b₁ + f₁ t) =ᶠ[𝓝[>] 0]
      fun t ↦ (t ^ γ₂ : ℝ) • a₂ + (t ^ β₂ : ℝ) • b₂ + f₂ t)
    (hf₁ : f₁ =o[𝓝[>] 0] fun t : ℝ ↦ t ^ β₁) (hf₂ : f₂ =o[𝓝[>] 0] fun t : ℝ ↦ t ^ β₂) :
    γ₁ = γ₂ ∧ β₁ = β₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have heq_assoc : (fun t ↦ (t ^ γ₁ : ℝ) • a₁ + ((t ^ β₁ : ℝ) • b₁ + f₁ t)) =ᶠ[𝓝[>] 0]
      fun t ↦ (t ^ γ₂ : ℝ) • a₂ + ((t ^ β₂ : ℝ) • b₂ + f₂ t) :=
    heq.mono fun t ht ↦ by simp only [add_assoc] at ht ⊢; exact ht
  have hrem1 : (fun t ↦ (t ^ β₁ : ℝ) • b₁ + f₁ t) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ₁ := by
    have hO : (fun t : ℝ ↦ (t ^ β₁ : ℝ) • b₁) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ β₁ :=
      IsBigO.of_bound ‖b₁‖ (Eventually.of_forall fun t ↦ by rw [norm_smul, mul_comm])
    exact (hO.trans_isLittleO (rpow_isLittleO_rpow_nhdsGT_zero hβ₁)).add
      (hf₁.trans (rpow_isLittleO_rpow_nhdsGT_zero hβ₁))
  have hrem2 : (fun t ↦ (t ^ β₂ : ℝ) • b₂ + f₂ t) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ γ₂ := by
    have hO : (fun t : ℝ ↦ (t ^ β₂ : ℝ) • b₂) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ β₂ :=
      IsBigO.of_bound ‖b₂‖ (Eventually.of_forall fun t ↦ by rw [norm_smul, mul_comm])
    exact (hO.trans_isLittleO (rpow_isLittleO_rpow_nhdsGT_zero hβ₂)).add
      (hf₂.trans (rpow_isLittleO_rpow_nhdsGT_zero hβ₂))
  obtain ⟨rfl, rfl⟩ := eq_of_rpow_smul_add_isLittleO_eq ha₁ ha₂ heq_assoc hrem1 hrem2
  have heq_sub : (fun t ↦ (t ^ β₁ : ℝ) • b₁ + f₁ t) =ᶠ[𝓝[>] 0]
      fun t ↦ (t ^ β₂ : ℝ) • b₂ + f₂ t :=
    heq_assoc.mono fun t ht ↦ add_left_cancel ht
  obtain ⟨rfl, rfl⟩ := eq_of_rpow_smul_add_isLittleO_eq hb₁ hb₂ heq_sub hf₁ hf₂
  exact ⟨rfl, rfl, rfl, rfl⟩

end PowerAsymptoticSeparation

end Papers.arxiv_2606_31113
