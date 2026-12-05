module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.HolderNorm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Preliminaries for One-Dimensional $p$-th Order Hölder Smooth Optimization

Core definitions and foundational APIs for the oracle complexity of finding $\varepsilon$-stationary
points of $p$-th order Hölder smooth functions on $\mathbb{R}$, formalized from Section 2
(Preliminaries) of Huanjian Zhou and Taiji Suzuki, *On the Complexity of Finding Stationary Points
of $p$-th Order Hölder Smooth Functions in One Dimension* (`arXiv:2610.16295v1`,
`arxiv.tex`).

## Main declarations

- **Hölder smoothness class & stationarity**:
  - `nu`: effective smoothness order `r + β r`.
  - `one_lt_nu`: strict bound `1 < nu β r` for `1 ≤ r` and `0 < β r`.
  - `MemHolderSmoothClass`: function class of `C^p` functions on `ℝ` with
    `β r`-Hölder continuous `r`-th derivatives bounded by `L r` for `r ∈ ℐ` and initial value gap
    `f 0 - inf f ≤ Δ`, equipped with `HolderWith` / `eHolderNorm` bridges, monotonicity, reflection
    invariance (`MemHolderSmoothClass.reflection`), and a non-convex intended-domain witness
    (`exists_memHolderSmoothClass_nonconvex`).
  - `IsEpsStationary`: strict `ε`-stationarity `|deriv f x| < ε` and
    reflection equivalence `isEpsStationary_neg_iff`.
- **Canonical oracle models**:
  - `oracle0`, `oracle1`,
    `oracle01`, `oracle1ToP`,
    `oracle0ToP`, together with coordinate projections and reflection lemmas.
- **Deterministic & randomized adaptive query complexity**:
  - `QueryAlgorithm`, `execAux`,
    `queriesAux`, `QueryAlgorithm.comapOracle`.
  - `DetSucceedsIn`, `detQueryComplexity`.
  - `RandQueryAlgorithm`, `RandSucceedsIn`,
    `randQueryComplexity`, oracle-factoring monotonicity, deterministic-to-
    randomized reduction (`randQueryComplexity_le_detQueryComplexity`), and `sInf` upper/lower APIs.

## Source correspondence

- `arxiv.tex`, Section 2 (`Preliminaries`, lines 510–585):
  - Function classes and stationarity (lines 512–545): `nu`, `one_lt_nu`,
    `MemHolderSmoothClass`, `IsEpsStationary`.
  - Oracle models (lines 548–562): `oracle0`, `oracle1`, `oracle01`, `oracle1ToP`, `oracle0ToP`.
  - Algorithms and query complexity (lines 566–584): `QueryAlgorithm`, `execAux`, `queriesAux`,
    `DetSucceedsIn`, `detQueryComplexity`, `RandQueryAlgorithm`, `RandSucceedsIn`,
    `randQueryComplexity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_16295

/-! ### Smoothness Orders and Function Classes -/

section SmoothnessClass

/-- Effective smoothness order $\nu_r := r + \beta_r$ at derivative order `r`. -/
def nu (β : ℕ → ℝ) (r : ℕ) : ℝ := (r : ℝ) + β r

/-- Definitional unfolding of `nu`. -/
theorem nu_def (β : ℕ → ℝ) (r : ℕ) : nu β r = (r : ℝ) + β r := rfl

@[simp, grind =]
theorem nu_apply (β : ℕ → ℝ) (r : ℕ) : nu β r = (r : ℝ) + β r := rfl

/-- When `1 ≤ r` and `0 < β r`, the effective smoothness order `nu β r` strictly exceeds `1`. -/
theorem one_lt_nu {β : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r) (hβ : 0 < β r) : 1 < nu β r := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [nu_def]
  linarith

/-- The one-dimensional $p$-th order Hölder smooth function class
$\mathcal{F}_{\mathcal{I},\boldsymbol{\beta}}(\mathbf{L},\Delta)$: functions `f : ℝ → ℝ` that
are `C^p`, satisfy `[f^{(r)}]_{\beta_r} \le L_r` for every `r ∈ ℐ`, are bounded below, and have
initial value gap `f 0 - \inf_{\mathbb{R}} f \le \Delta`. -/
def MemHolderSmoothClass (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (Δ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ p f ∧
    (∀ r ∈ ℐ, ∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ L r * |x - y| ^ β r) ∧
    BddBelow (Set.range f) ∧
    f 0 - sInf (Set.range f) ≤ Δ

/-- Definitional unfolding of `MemHolderSmoothClass`. -/
theorem memHolderSmoothClass_def (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (Δ : ℝ) (f : ℝ → ℝ) :
    MemHolderSmoothClass p ℐ β L Δ f =
      (ContDiff ℝ p f ∧
        (∀ r ∈ ℐ, ∀ x y : ℝ,
          |iteratedDeriv r f x - iteratedDeriv r f y| ≤ L r * |x - y| ^ β r) ∧
        BddBelow (Set.range f) ∧
        f 0 - sInf (Set.range f) ≤ Δ) := rfl

@[simp, grind =]
theorem memHolderSmoothClass_iff {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ : ℝ} {f : ℝ → ℝ} :
    MemHolderSmoothClass p ℐ β L Δ f ↔
      ContDiff ℝ p f ∧
        (∀ r ∈ ℐ, ∀ x y : ℝ,
          |iteratedDeriv r f x - iteratedDeriv r f y| ≤ L r * |x - y| ^ β r) ∧
        BddBelow (Set.range f) ∧
        f 0 - sInf (Set.range f) ≤ Δ :=
  Iff.rfl

namespace MemHolderSmoothClass

variable {p p' : ℕ} {ℐ ℐ' : Finset ℕ} {β L L' : ℕ → ℝ} {Δ Δ' : ℝ} {f : ℝ → ℝ}

/-- Every function in `MemHolderSmoothClass p ℐ β L Δ` is `C^p`. -/
theorem contDiff (hf : MemHolderSmoothClass p ℐ β L Δ f) : ContDiff ℝ p f :=
  hf.1

/-- Explicit Hölder increment bound on `iteratedDeriv r f` for any `r ∈ ℐ`. -/
theorem holder_bound (hf : MemHolderSmoothClass p ℐ β L Δ f) {r : ℕ} (hr : r ∈ ℐ) (x y : ℝ) :
    |iteratedDeriv r f x - iteratedDeriv r f y| ≤ L r * |x - y| ^ β r :=
  hf.2.1 r hr x y

/-- Every function in `MemHolderSmoothClass p ℐ β L Δ` is bounded below on `ℝ`. -/
theorem bddBelow (hf : MemHolderSmoothClass p ℐ β L Δ f) : BddBelow (Set.range f) :=
  hf.2.2.1

/-- The initial value gap `f 0 - sInf (Set.range f)` is at most `Δ`. -/
theorem gap_le (hf : MemHolderSmoothClass p ℐ β L Δ f) : f 0 - sInf (Set.range f) ≤ Δ :=
  hf.2.2.2

/-- The global infimum `sInf (Set.range f)` is at most `f x` for every `x : ℝ`. -/
theorem sInf_le (hf : MemHolderSmoothClass p ℐ β L Δ f) (x : ℝ) : sInf (Set.range f) ≤ f x :=
  csInf_le hf.bddBelow (Set.mem_range_self x)

/-- Pointwise value-gap bound `f 0 - f x ≤ Δ` for every `x : ℝ`. -/
theorem sub_le (hf : MemHolderSmoothClass p ℐ β L Δ f) (x : ℝ) : f 0 - f x ≤ Δ :=
  (sub_le_sub_left (hf.sInf_le x) (f 0)).trans hf.gap_le

/-- Nonnegativity `0 ≤ Δ` deduced from `f 0 - f 0 ≤ Δ`. -/
theorem zero_le_Δ (hf : MemHolderSmoothClass p ℐ β L Δ f) : 0 ≤ Δ := by
  simpa using hf.sub_le 0

/-- Nonnegativity `0 ≤ L r` for every `r ∈ ℐ`, deduced at unit distance `|0 - 1| = 1`. -/
theorem zero_le_L (hf : MemHolderSmoothClass p ℐ β L Δ f) {r : ℕ} (hr : r ∈ ℐ) : 0 ≤ L r := by
  have h := hf.holder_bound hr 0 1
  have h1 : |(0 : ℝ) - 1| ^ β r = 1 := by norm_num
  rw [h1, mul_one] at h
  exact (abs_nonneg _).trans h

/-- Bridge to Mathlib's `HolderWith` for `iteratedDeriv r f` when `r ∈ ℐ` and `0 ≤ β r`. -/
theorem holderWith (hf : MemHolderSmoothClass p ℐ β L Δ f) {r : ℕ} (hr : r ∈ ℐ)
    (hβ : 0 ≤ β r) :
    HolderWith (NNReal.mk (L r) (hf.zero_le_L hr)) (NNReal.mk (β r) hβ)
      (iteratedDeriv r f) := by
  intro x y
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, NNReal.coe_mk,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ,
    ← ENNReal.ofReal_eq_coe_nnreal (hf.zero_le_L hr),
    ← ENNReal.ofReal_mul (hf.zero_le_L hr)]
  exact ENNReal.ofReal_le_ofReal (hf.holder_bound hr x y)

/-- Bridge to Mathlib's `eHolderNorm` for `iteratedDeriv r f` when `r ∈ ℐ` and `0 ≤ β r`. -/
theorem eHolderNorm_le (hf : MemHolderSmoothClass p ℐ β L Δ f) {r : ℕ} (hr : r ∈ ℐ)
    (hβ : 0 ≤ β r) :
    eHolderNorm (NNReal.mk (β r) hβ) (iteratedDeriv r f) ≤ ENNReal.ofReal (L r) := by
  rw [ENNReal.ofReal_eq_coe_nnreal (hf.zero_le_L hr)]
  exact (hf.holderWith hr hβ).eHolderNorm_le

/-- Monotonicity of `MemHolderSmoothClass` in the Hölder constants `L r ≤ L' r` for `r ∈ ℐ`. -/
theorem mono_L (hf : MemHolderSmoothClass p ℐ β L Δ f) (hL : ∀ r ∈ ℐ, L r ≤ L' r) :
    MemHolderSmoothClass p ℐ β L' Δ f := by
  refine ⟨hf.contDiff, fun r hr x y ↦ ?_, hf.bddBelow, hf.gap_le⟩
  exact (hf.holder_bound hr x y).trans
    (mul_le_mul_of_nonneg_right (hL r hr) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Antitonicity of `MemHolderSmoothClass` in the active derivative-order set `ℐ' ⊆ ℐ`. -/
theorem mono_ℐ (hf : MemHolderSmoothClass p ℐ β L Δ f) (hℐ : ℐ' ⊆ ℐ) :
    MemHolderSmoothClass p ℐ' β L Δ f :=
  ⟨hf.contDiff, fun _ hr ↦ hf.holder_bound (hℐ hr), hf.bddBelow, hf.gap_le⟩

/-- Monotonicity of `MemHolderSmoothClass` in the initial value gap bound `Δ ≤ Δ'`. -/
theorem mono_Δ (hf : MemHolderSmoothClass p ℐ β L Δ f) (hΔ : Δ ≤ Δ') :
    MemHolderSmoothClass p ℐ β L Δ' f :=
  ⟨hf.contDiff, hf.2.1, hf.bddBelow, hf.gap_le.trans hΔ⟩

/-- Antitonicity of `MemHolderSmoothClass` in the smoothness order `p' ≤ p`. -/
theorem mono_p (hf : MemHolderSmoothClass p ℐ β L Δ f) (hp : p' ≤ p) :
    MemHolderSmoothClass p' ℐ β L Δ f :=
  ⟨hf.contDiff.of_le (Nat.cast_le.mpr hp), hf.2.1, hf.bddBelow, hf.gap_le⟩

/-- Reflection `x ↦ f (-x)` preserves `MemHolderSmoothClass p ℐ β L Δ`. -/
theorem reflection (hf : MemHolderSmoothClass p ℐ β L Δ f) :
    MemHolderSmoothClass p ℐ β L Δ (fun x ↦ f (-x)) := by
  have hrange : Set.range (fun x : ℝ ↦ f (-x)) = Set.range f :=
    (Equiv.neg ℝ).surjective.range_comp f
  refine ⟨hf.contDiff.comp contDiff_neg, fun r hr x y ↦ ?_, ?_, ?_⟩
  · rw [iteratedDeriv_comp_neg, iteratedDeriv_comp_neg, smul_eq_mul, smul_eq_mul,
      ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hxy : |(-x) - (-y)| = |x - y| := by
      rw [show (-x) - (-y) = -(x - y) by ring, abs_neg]
    simpa only [hxy] using hf.holder_bound hr (-x) (-y)
  · rw [hrange]
    exact hf.bddBelow
  · simp only [neg_zero, hrange]
    exact hf.gap_le

end MemHolderSmoothClass

/-- Construct `MemHolderSmoothClass p ℐ β L Δ f` from a pointwise value-gap bound
`∀ x, f 0 - f x ≤ Δ` together with `ContDiff` and Hölder derivative bounds. -/
theorem memHolderSmoothClass_of_forall_sub_le {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ : ℝ}
    {f : ℝ → ℝ} (hcd : ContDiff ℝ p f)
    (hhold : ∀ r ∈ ℐ, ∀ x y : ℝ,
      |iteratedDeriv r f x - iteratedDeriv r f y| ≤ L r * |x - y| ^ β r)
    (hsub : ∀ x : ℝ, f 0 - f x ≤ Δ) :
    MemHolderSmoothClass p ℐ β L Δ f := by
  have hlow : ∀ y ∈ Set.range f, f 0 - Δ ≤ y := by
    rintro y ⟨x, rfl⟩
    linarith [hsub x]
  refine ⟨hcd, hhold, ⟨f 0 - Δ, hlow⟩, ?_⟩
  have hinf : f 0 - Δ ≤ sInf (Set.range f) := le_csInf (Set.range_nonempty f) hlow
  linarith

/-- Reflection invariance as an equivalence: `x ↦ f (-x)` belongs to
`MemHolderSmoothClass p ℐ β L Δ` if and only if `f` does. -/
theorem memHolderSmoothClass_neg_iff {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ : ℝ}
    {f : ℝ → ℝ} :
    MemHolderSmoothClass p ℐ β L Δ (fun x ↦ f (-x)) ↔
      MemHolderSmoothClass p ℐ β L Δ f := by
  refine ⟨fun h ↦ ?_, MemHolderSmoothClass.reflection⟩
  simpa only [neg_neg] using h.reflection

/-- Strict $\varepsilon$-stationarity: `x` is $\varepsilon$-stationary for `f` if
`|deriv f x| < ε`. -/
noncomputable def IsEpsStationary (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  |deriv f x| < ε

/-- Definitional unfolding of `IsEpsStationary`. -/
theorem isEpsStationary_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    IsEpsStationary ε f x = (|deriv f x| < ε) := rfl

@[simp, grind =]
theorem isEpsStationary_iff {ε : ℝ} {f : ℝ → ℝ} {x : ℝ} :
    IsEpsStationary ε f x ↔ |deriv f x| < ε := Iff.rfl

/-- Reflection preserves strict $\varepsilon$-stationarity: `x` is $\varepsilon$-stationary for
`t ↦ f (-t)` if and only if `-x` is $\varepsilon$-stationary for `f`. -/
theorem isEpsStationary_neg_iff {ε : ℝ} {f : ℝ → ℝ} {x : ℝ} :
    IsEpsStationary ε (fun t ↦ f (-t)) x ↔ IsEpsStationary ε f (-x) := by
  simp [IsEpsStationary, deriv_comp_neg]

/-- Monotonicity of `IsEpsStationary` in the tolerance `ε ≤ ε'`. -/
theorem IsEpsStationary.mono {ε ε' : ℝ} {f : ℝ → ℝ} {x : ℝ} (h : IsEpsStationary ε f x)
    (hε : ε ≤ ε') : IsEpsStationary ε' f x :=
  lt_of_lt_of_le h hε

end SmoothnessClass

/-! ### Canonical Local Oracle Models -/

section Oracles

/-- Zeroth-order value oracle $\mathcal{O}_f^0(x) := f(x)$. -/
def oracle0 (f : ℝ → ℝ) (x : ℝ) : ℝ := f x

/-- Definitional unfolding of `oracle0`. -/
theorem oracle0_def (f : ℝ → ℝ) (x : ℝ) : oracle0 f x = f x := rfl

@[simp, grind =]
theorem oracle0_apply (f : ℝ → ℝ) (x : ℝ) : oracle0 f x = f x := rfl

/-- Derivative-only (first-order) oracle $\mathcal{O}_f^1(x) := f'(x)$. -/
noncomputable def oracle1 (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x

/-- Definitional unfolding of `oracle1`. -/
theorem oracle1_def (f : ℝ → ℝ) (x : ℝ) : oracle1 f x = deriv f x := rfl

@[simp, grind =]
theorem oracle1_apply (f : ℝ → ℝ) (x : ℝ) : oracle1 f x = deriv f x := rfl

/-- Value-gradient oracle $\mathcal{O}_f^{0:1}(x) := (f(x), f'(x))$. -/
noncomputable def oracle01 (f : ℝ → ℝ) (x : ℝ) : ℝ × ℝ := (f x, deriv f x)

/-- Definitional unfolding of `oracle01`. -/
theorem oracle01_def (f : ℝ → ℝ) (x : ℝ) : oracle01 f x = (f x, deriv f x) := rfl

@[simp, grind =]
theorem oracle01_apply (f : ℝ → ℝ) (x : ℝ) : oracle01 f x = (f x, deriv f x) := rfl

/-- Higher-order derivative-only oracle
$\mathcal{O}_f^{1:p}(x) := (f'(x), \ldots, f^{(p)}(x))$. -/
noncomputable def oracle1ToP (p : ℕ) (f : ℝ → ℝ) (x : ℝ) : Fin p → ℝ :=
  fun i ↦ iteratedDeriv (i.1 + 1) f x

/-- Definitional unfolding of `oracle1ToP`. -/
theorem oracle1ToP_def (p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    oracle1ToP p f x = fun i ↦ iteratedDeriv (i.1 + 1) f x := rfl

@[simp, grind =]
theorem oracle1ToP_apply (p : ℕ) (f : ℝ → ℝ) (x : ℝ) (i : Fin p) :
    oracle1ToP p f x i = iteratedDeriv (i.1 + 1) f x := rfl

/-- Full-information oracle
$\mathcal{O}_f^{0:p}(x) := (f(x), f'(x), \ldots, f^{(p)}(x))$. -/
noncomputable def oracle0ToP (p : ℕ) (f : ℝ → ℝ) (x : ℝ) : Fin (p + 1) → ℝ :=
  fun i ↦ iteratedDeriv i.1 f x

/-- Definitional unfolding of `oracle0ToP`. -/
theorem oracle0ToP_def (p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    oracle0ToP p f x = fun i ↦ iteratedDeriv i.1 f x := rfl

@[simp, grind =]
theorem oracle0ToP_apply (p : ℕ) (f : ℝ → ℝ) (x : ℝ) (i : Fin (p + 1)) :
    oracle0ToP p f x i = iteratedDeriv i.1 f x := rfl

/-- `oracle0` factors through `oracle01` via the first coordinate projection. -/
theorem oracle0_eq_fst_comp_oracle01 (f : ℝ → ℝ) : oracle0 f = Prod.fst ∘ oracle01 f :=
  rfl

/-- `oracle1` factors through `oracle01` via the second coordinate projection. -/
theorem oracle1_eq_snd_comp_oracle01 (f : ℝ → ℝ) : oracle1 f = Prod.snd ∘ oracle01 f :=
  rfl

/-- `oracle0` factors through `oracle0ToP p` via evaluation at index `0`. -/
theorem oracle0_eq_comp_oracle0ToP (p : ℕ) (f : ℝ → ℝ) :
    oracle0 f = (fun v ↦ v 0) ∘ oracle0ToP p f := by
  ext x
  simp

/-- For `1 ≤ p`, `oracle1` factors through `oracle1ToP p` via evaluation at index `0`. -/
theorem oracle1_eq_comp_oracle1ToP {p : ℕ} (hp : 1 ≤ p) (f : ℝ → ℝ) :
    oracle1 f = (fun v ↦ v ⟨0, hp⟩) ∘ oracle1ToP p f := by
  ext x
  simp

/-- For `1 ≤ p`, `oracle1` factors through `oracle0ToP p` via evaluation at index `1`. -/
theorem oracle1_eq_comp_oracle0ToP {p : ℕ} (hp : 1 ≤ p) (f : ℝ → ℝ) :
    oracle1 f = (fun v ↦ v ⟨1, Nat.lt_succ_of_le hp⟩) ∘ oracle0ToP p f := by
  ext x
  simp

/-- `oracle1ToP p` factors through `oracle0ToP p` via `Fin.succ`. -/
theorem oracle1ToP_eq_comp_oracle0ToP (p : ℕ) (f : ℝ → ℝ) :
    oracle1ToP p f = (fun v i ↦ v i.succ) ∘ oracle0ToP p f := by
  ext x i
  simp

/-- For `1 ≤ p`, `oracle01` factors through `oracle0ToP p` via indices `0` and `1`. -/
theorem oracle01_eq_comp_oracle0ToP {p : ℕ} (hp : 1 ≤ p) (f : ℝ → ℝ) :
    oracle01 f = (fun v ↦ (v 0, v ⟨1, Nat.lt_succ_of_le hp⟩)) ∘ oracle0ToP p f := by
  ext x <;> simp

/-- `oracle0` evaluated on the reflection `t ↦ f (-t)`. -/
theorem oracle0_neg (f : ℝ → ℝ) (x : ℝ) : oracle0 (fun t ↦ f (-t)) x = oracle0 f (-x) :=
  rfl

/-- `oracle1` evaluated on the reflection `t ↦ f (-t)`. -/
theorem oracle1_neg (f : ℝ → ℝ) (x : ℝ) : oracle1 (fun t ↦ f (-t)) x = -oracle1 f (-x) := by
  simp [deriv_comp_neg]

/-- `oracle01` evaluated on the reflection `t ↦ f (-t)`. -/
theorem oracle01_neg (f : ℝ → ℝ) (x : ℝ) :
    oracle01 (fun t ↦ f (-t)) x = Prod.map id Neg.neg (oracle01 f (-x)) := by
  simp [deriv_comp_neg]

/-- `oracle1ToP p` evaluated on the reflection `t ↦ f (-t)`. -/
theorem oracle1ToP_neg (p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    oracle1ToP p (fun t ↦ f (-t)) x =
      fun i ↦ (-1 : ℝ) ^ (i.1 + 1) * oracle1ToP p f (-x) i := by
  ext i
  simp [iteratedDeriv_comp_neg]

/-- `oracle0ToP p` evaluated on the reflection `t ↦ f (-t)`. -/
theorem oracle0ToP_neg (p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    oracle0ToP p (fun t ↦ f (-t)) x =
      fun i ↦ (-1 : ℝ) ^ i.1 * oracle0ToP p f (-x) i := by
  ext i
  simp [iteratedDeriv_comp_neg]

end Oracles

/-! ### Deterministic and Randomized Adaptive Query Algorithms -/

section Algorithms

/-- Deterministic adaptive query algorithm with oracle response type `Y`: given the
chronological list of prior responses `hist : List Y`, `step hist` returns either `Sum.inl q`
to issue the next oracle query at `q : ℝ`, or `Sum.inr x` to terminate and output `x : ℝ`. -/
@[ext]
structure QueryAlgorithm (Y : Type*) where
  /-- Transition function mapping prior oracle responses to a query `Sum.inl q` or output
  `Sum.inr x`. -/
  step : List Y → ℝ ⊕ ℝ

/-- Execute a deterministic query algorithm `A` against oracle `o : ℝ → Y` from history `hist`
with budget at most `n` additional queries; returns `some x` if and only if `A` halts within at
most `n` further queries and outputs `x`. -/
def execAux {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) : ℕ → List Y → Option ℝ
  | 0, hist =>
    match A.step hist with
    | Sum.inl _ => none
    | Sum.inr x => some x
  | n + 1, hist =>
    match A.step hist with
    | Sum.inl q => execAux A o n (hist ++ [o q])
    | Sum.inr x => some x

/-- Definitional unfolding of `execAux`. -/
theorem execAux_def {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ) (hist : List Y) :
    execAux A o n hist =
      match n with
      | 0 =>
        match A.step hist with
        | Sum.inl _ => none
        | Sum.inr x => some x
      | k + 1 =>
        match A.step hist with
        | Sum.inl q => execAux A o k (hist ++ [o q])
        | Sum.inr x => some x := by
  cases n <;> rfl

@[simp, grind =]
theorem execAux_zero {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (hist : List Y) :
    execAux A o 0 hist =
      match A.step hist with
      | Sum.inl _ => none
      | Sum.inr x => some x := rfl

@[simp, grind =]
theorem execAux_succ {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ) (hist : List Y) :
    execAux A o (n + 1) hist =
      match A.step hist with
      | Sum.inl q => execAux A o n (hist ++ [o q])
      | Sum.inr x => some x := rfl

/-- When `A.step hist` returns `Sum.inr x`, `execAux` outputs `some x` for every budget `n`. -/
theorem execAux_of_step_inr {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ)
    {hist : List Y} {x : ℝ} (h : A.step hist = Sum.inr x) :
    execAux A o n hist = some x := by
  cases n <;> simp [h]

/-- When `A.step hist` requests a query `q`, `execAux` at `n + 1` steps with `hist ++ [o q]`. -/
theorem execAux_succ_of_step_inl {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ)
    {hist : List Y} {q : ℝ} (h : A.step hist = Sum.inl q) :
    execAux A o (n + 1) hist = execAux A o n (hist ++ [o q]) := by
  simp [h]

/-- When `A.step hist` requests a query `q`, `execAux` at budget `0` returns `none`. -/
theorem execAux_zero_of_step_inl {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y)
    {hist : List Y} {q : ℝ} (h : A.step hist = Sum.inl q) :
    execAux A o 0 hist = none := by
  simp [h]

/-- Chronological list of the at most `n` query points issued by `A` against `o` starting from
history `hist`. -/
def queriesAux {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) : ℕ → List Y → List ℝ
  | 0, _ => []
  | n + 1, hist =>
    match A.step hist with
    | Sum.inl q => q :: queriesAux A o n (hist ++ [o q])
    | Sum.inr _ => []

/-- Definitional unfolding of `queriesAux`. -/
theorem queriesAux_def {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ) (hist : List Y) :
    queriesAux A o n hist =
      match n with
      | 0 => []
      | k + 1 =>
        match A.step hist with
        | Sum.inl q => q :: queriesAux A o k (hist ++ [o q])
        | Sum.inr _ => [] := by
  cases n <;> rfl

@[simp, grind =]
theorem queriesAux_zero {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (hist : List Y) :
    queriesAux A o 0 hist = [] := rfl

@[simp, grind =]
theorem queriesAux_succ {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ)
    (hist : List Y) :
    queriesAux A o (n + 1) hist =
      match A.step hist with
      | Sum.inl q => q :: queriesAux A o n (hist ++ [o q])
      | Sum.inr _ => [] := rfl

/-- When `A.step hist` halts with `Sum.inr x`, `queriesAux` issues no further queries. -/
theorem queriesAux_of_step_inr {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ)
    {hist : List Y} {x : ℝ} (h : A.step hist = Sum.inr x) :
    queriesAux A o n hist = [] := by
  cases n <;> simp [h]

/-- When `A.step hist` requests a query `q`, `queriesAux` at `n + 1` prepends `q`. -/
theorem queriesAux_succ_of_step_inl {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ)
    {hist : List Y} {q : ℝ} (h : A.step hist = Sum.inl q) :
    queriesAux A o (n + 1) hist = q :: queriesAux A o n (hist ++ [o q]) := by
  simp [h]

/-- Monotonicity of `execAux` with respect to the query budget: if `A` outputs `x` within `m`
queries, it outputs the same `x` for every budget `n ≥ m`. -/
theorem execAux_mono {Y : Type*} (A : QueryAlgorithm Y) {o : ℝ → Y} {m n : ℕ} {hist : List Y}
    {x : ℝ} (hmn : m ≤ n) (hx : execAux A o m hist = some x) :
    execAux A o n hist = some x := by
  induction m generalizing n hist with
  | zero =>
    cases hstep : A.step hist with
    | inl q => simp [hstep] at hx
    | inr y =>
      have hy : y = x := by simpa [hstep] using hx
      subst hy
      exact execAux_of_step_inr A o n hstep
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsucc : m + 1 + k = (m + k) + 1 := by omega
    rw [hsucc]
    cases hstep : A.step hist with
    | inl q =>
      rw [execAux_succ, hstep] at hx ⊢
      exact ih (Nat.le_add_right m k) hx
    | inr y =>
      rw [execAux_succ, hstep] at hx ⊢
      exact hx

/-- The number of queries recorded by `queriesAux A o n hist` is at most `n`. -/
theorem queriesAux_length_le {Y : Type*} (A : QueryAlgorithm Y) (o : ℝ → Y) (n : ℕ)
    (hist : List Y) :
    (queriesAux A o n hist).length ≤ n := by
  induction n generalizing hist with
  | zero => simp
  | succ n ih =>
    cases hstep : A.step hist with
    | inl q =>
      simp only [queriesAux_succ, hstep, List.length_cons]
      exact Nat.succ_le_succ (ih (hist ++ [o q]))
    | inr x =>
      simp [hstep]

/-- If two oracles agree on the query points issued by `A` against `o₁` within `n` steps from
`hist`, then `queriesAux` produces the exact same query sequence on both oracles. -/
theorem queriesAux_eq_of_eqOn {Y : Type*} (A : QueryAlgorithm Y) {o₁ o₂ : ℝ → Y} {n : ℕ}
    {hist : List Y} (h : Set.EqOn o₁ o₂ {q | q ∈ queriesAux A o₁ n hist}) :
    queriesAux A o₁ n hist = queriesAux A o₂ n hist := by
  induction n generalizing hist with
  | zero => simp
  | succ n ih =>
    cases hstep : A.step hist with
    | inr x => simp [hstep]
    | inl q =>
      have hqmem : q ∈ queriesAux A o₁ (n + 1) hist := by simp [hstep]
      have hq : o₁ q = o₂ q := h hqmem
      have hsub : Set.EqOn o₁ o₂ {r | r ∈ queriesAux A o₁ n (hist ++ [o₁ q])} := by
        intro r hr
        exact h (by simpa [hstep] using Or.inr hr)
      simp only [queriesAux_succ, hstep]
      rw [← hq, ih hsub]

/-- If two oracles agree on the query points issued by `A` against `o₁` within `n` steps from
`hist`, then `execAux` returns the exact same result on both oracles. -/
theorem execAux_eq_of_eqOn {Y : Type*} (A : QueryAlgorithm Y) {o₁ o₂ : ℝ → Y} {n : ℕ}
    {hist : List Y} (h : Set.EqOn o₁ o₂ {q | q ∈ queriesAux A o₁ n hist}) :
    execAux A o₁ n hist = execAux A o₂ n hist := by
  induction n generalizing hist with
  | zero => simp
  | succ n ih =>
    cases hstep : A.step hist with
    | inr x => simp [hstep]
    | inl q =>
      have hqmem : q ∈ queriesAux A o₁ (n + 1) hist := by simp [hstep]
      have hq : o₁ q = o₂ q := h hqmem
      have hsub : Set.EqOn o₁ o₂ {r | r ∈ queriesAux A o₁ n (hist ++ [o₁ q])} := by
        intro r hr
        exact h (by simpa [hstep] using Or.inr hr)
      simp only [execAux_succ, hstep]
      rw [← hq, ih hsub]

/-- Pull back a `QueryAlgorithm Y₁` along an oracle-response map `φ : Y₂ → Y₁` so it runs on
`Y₂`-valued oracles by applying `φ` to each recorded response. -/
def QueryAlgorithm.comapOracle {Y₁ Y₂ : Type*} (φ : Y₂ → Y₁) (A : QueryAlgorithm Y₁) :
    QueryAlgorithm Y₂ where
  step hist := A.step (hist.map φ)

/-- Definitional unfolding of `QueryAlgorithm.comapOracle`. -/
theorem QueryAlgorithm.comapOracle_def {Y₁ Y₂ : Type*} (φ : Y₂ → Y₁) (A : QueryAlgorithm Y₁) :
    A.comapOracle φ = ⟨fun hist ↦ A.step (hist.map φ)⟩ := rfl

@[simp, grind =]
theorem QueryAlgorithm.comapOracle_step {Y₁ Y₂ : Type*} (φ : Y₂ → Y₁) (A : QueryAlgorithm Y₁)
    (hist : List Y₂) :
    (A.comapOracle φ).step hist = A.step (hist.map φ) := rfl

/-- Executing `A.comapOracle φ` against `o` coincides with executing `A` against `φ ∘ o` on
the mapped history `hist.map φ`. -/
theorem execAux_comapOracle {Y₁ Y₂ : Type*} (φ : Y₂ → Y₁) (A : QueryAlgorithm Y₁)
    (o : ℝ → Y₂) (n : ℕ) (hist : List Y₂) :
    execAux (A.comapOracle φ) o n hist = execAux A (φ ∘ o) n (hist.map φ) := by
  induction n generalizing hist with
  | zero => simp
  | succ n ih =>
    cases hstep : A.step (hist.map φ) with
    | inl q =>
      simp only [execAux_succ, QueryAlgorithm.comapOracle_step, hstep]
      simpa [List.map_append] using ih (hist ++ [o q])
    | inr x =>
      simp [hstep]

/-- The query points issued by `A.comapOracle φ` against `o` coincide with those issued by `A`
against `φ ∘ o` on the mapped history `hist.map φ`. -/
theorem queriesAux_comapOracle {Y₁ Y₂ : Type*} (φ : Y₂ → Y₁) (A : QueryAlgorithm Y₁)
    (o : ℝ → Y₂) (n : ℕ) (hist : List Y₂) :
    queriesAux (A.comapOracle φ) o n hist = queriesAux A (φ ∘ o) n (hist.map φ) := by
  induction n generalizing hist with
  | zero => simp
  | succ n ih =>
    cases hstep : A.step (hist.map φ) with
    | inl q =>
      simp only [queriesAux_succ, QueryAlgorithm.comapOracle_step, hstep]
      simpa [List.map_append] using ih (hist ++ [o q])
    | inr x =>
      simp [hstep]

/-- Deterministic success predicate: `A` terminates in at most `N` oracle queries to `𝒪 f` and
outputs an `ε`-stationary point for every `f ∈ MemHolderSmoothClass p ℐ β L Δ`. -/
def DetSucceedsIn {Y : Type*} (A : QueryAlgorithm Y) (𝒪 : (ℝ → ℝ) → (ℝ → Y))
    (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (Δ ε : ℝ) (N : ℕ) : Prop :=
  ∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
    ∃ x : ℝ, execAux A (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x

/-- Definitional unfolding of `DetSucceedsIn`. -/
theorem detSucceedsIn_def {Y : Type*} (A : QueryAlgorithm Y) (𝒪 : (ℝ → ℝ) → (ℝ → Y))
    (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (Δ ε : ℝ) (N : ℕ) :
    DetSucceedsIn A 𝒪 p ℐ β L Δ ε N =
      (∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
        ∃ x : ℝ, execAux A (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x) := rfl

@[simp, grind =]
theorem detSucceedsIn_iff {Y : Type*} {A : QueryAlgorithm Y} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ ε : ℝ} {N : ℕ} :
    DetSucceedsIn A 𝒪 p ℐ β L Δ ε N ↔
      ∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
        ∃ x : ℝ, execAux A (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x :=
  Iff.rfl

/-- Monotonicity of `DetSucceedsIn` in the query budget `M ≤ N`. -/
theorem DetSucceedsIn.mono {Y : Type*} {A : QueryAlgorithm Y} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ ε : ℝ} {M N : ℕ}
    (hA : DetSucceedsIn A 𝒪 p ℐ β L Δ ε M) (hMN : M ≤ N) :
    DetSucceedsIn A 𝒪 p ℐ β L Δ ε N := by
  intro f hf
  obtain ⟨x, hx, hstat⟩ := hA f hf
  exact ⟨x, execAux_mono A hMN hx, hstat⟩

/-- Transfer of `DetSucceedsIn` along an oracle factorization `𝒪₁ f = φ ∘ 𝒪₂ f`. -/
theorem DetSucceedsIn.comapOracle {Y₁ Y₂ : Type*} {A : QueryAlgorithm Y₁}
    {𝒪₁ : (ℝ → ℝ) → (ℝ → Y₁)} {𝒪₂ : (ℝ → ℝ) → (ℝ → Y₂)}
    {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ ε : ℝ} {N : ℕ}
    (φ : Y₂ → Y₁) (hφ : ∀ f, MemHolderSmoothClass p ℐ β L Δ f → 𝒪₁ f = φ ∘ 𝒪₂ f)
    (hA : DetSucceedsIn A 𝒪₁ p ℐ β L Δ ε N) :
    DetSucceedsIn (A.comapOracle φ) 𝒪₂ p ℐ β L Δ ε N := by
  intro f hf
  obtain ⟨x, hx, hstat⟩ := hA f hf
  refine ⟨x, ?_, hstat⟩
  rw [execAux_comapOracle, List.map_nil, ← hφ f hf]
  exact hx

/-- Deterministic oracle query complexity
`detQueryComplexity p ℐ β L Δ ε 𝒪 : ℕ∞`, the least budget `N : ℕ` for which some
deterministic algorithm `A` satisfies `DetSucceedsIn`, or `⊤` if no finite budget suffices. -/
noncomputable def detQueryComplexity {Y : Type*} (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ)
    (Δ ε : ℝ) (𝒪 : (ℝ → ℝ) → (ℝ → Y)) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ (N : ℕ) (A : QueryAlgorithm Y), (N : ℕ∞) = k ∧
    DetSucceedsIn A 𝒪 p ℐ β L Δ ε N }

/-- Definitional unfolding of `detQueryComplexity`. -/
theorem detQueryComplexity_def {Y : Type*} (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ)
    (Δ ε : ℝ) (𝒪 : (ℝ → ℝ) → (ℝ → Y)) :
    detQueryComplexity p ℐ β L Δ ε 𝒪 =
      sInf { k : ℕ∞ | ∃ (N : ℕ) (A : QueryAlgorithm Y), (N : ℕ∞) = k ∧
        DetSucceedsIn A 𝒪 p ℐ β L Δ ε N } := rfl

/-- Randomized adaptive query algorithm with oracle response type `Y`, consisting of an
internal random seed probability space `(Seed, prob)` independent of the objective function and a
seed-indexed family of deterministic query algorithms `run`. -/
structure RandQueryAlgorithm (Y : Type*) where
  /-- Sample space of internal random seeds. -/
  Seed : Type
  /-- Measurable structure on `Seed`. -/
  [measSpace : MeasurableSpace Seed]
  /-- Probability distribution on `Seed`. -/
  prob : MeasureTheory.Measure Seed
  /-- Proof that `prob` is a probability measure. -/
  [isProb : MeasureTheory.IsProbabilityMeasure prob]
  /-- Deterministic query algorithm executed for each realization of the random seed. -/
  run : Seed → QueryAlgorithm Y

attribute [instance] RandQueryAlgorithm.measSpace RandQueryAlgorithm.isProb

/-- Pull back a `RandQueryAlgorithm Y₁` along an oracle-response map `φ : Y₂ → Y₁`. -/
def RandQueryAlgorithm.comapOracle {Y₁ Y₂ : Type*} (φ : Y₂ → Y₁)
    (A : RandQueryAlgorithm Y₁) : RandQueryAlgorithm Y₂ where
  Seed := A.Seed
  measSpace := A.measSpace
  prob := A.prob
  isProb := A.isProb
  run ω := (A.run ω).comapOracle φ

@[simp, grind =]
theorem RandQueryAlgorithm.comapOracle_run {Y₁ Y₂ : Type*} (φ : Y₂ → Y₁)
    (A : RandQueryAlgorithm Y₁) (ω : A.Seed) :
    (A.comapOracle φ).run ω = (A.run ω).comapOracle φ := rfl

/-- View a deterministic `QueryAlgorithm Y` as a randomized algorithm with a `Unit` seed space
carrying a Dirac probability measure. -/
noncomputable def QueryAlgorithm.toRand {Y : Type*} (A : QueryAlgorithm Y) :
    RandQueryAlgorithm Y where
  Seed := Unit
  measSpace := inferInstance
  prob := MeasureTheory.Measure.dirac ()
  isProb := inferInstance
  run _ := A

@[simp, grind =]
theorem QueryAlgorithm.toRand_run {Y : Type*} (A : QueryAlgorithm Y) (ω : Unit) :
    A.toRand.run ω = A := rfl

/-- Randomized success predicate: for every `f ∈ MemHolderSmoothClass p ℐ β L Δ`, `A.run ω`
terminates within `N` queries for every seed `ω : A.Seed`, and the event that the output is
`ε`-stationary is measurable with probability at least `1 / 2`. -/
def RandSucceedsIn {Y : Type*} (A : RandQueryAlgorithm Y) (𝒪 : (ℝ → ℝ) → (ℝ → Y))
    (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (Δ ε : ℝ) (N : ℕ) : Prop :=
  (∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
      ∀ ω : A.Seed, (execAux (A.run ω) (𝒪 f) N []).isSome) ∧
    (∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
      MeasurableSet
        {ω : A.Seed | ∃ x, execAux (A.run ω) (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x} ∧
      (1 / 2 : ℝ) ≤
        A.prob.real
          {ω : A.Seed | ∃ x, execAux (A.run ω) (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x})

/-- Definitional unfolding of `RandSucceedsIn`. -/
theorem randSucceedsIn_def {Y : Type*} (A : RandQueryAlgorithm Y) (𝒪 : (ℝ → ℝ) → (ℝ → Y))
    (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (Δ ε : ℝ) (N : ℕ) :
    RandSucceedsIn A 𝒪 p ℐ β L Δ ε N =
      ((∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
          ∀ ω : A.Seed, (execAux (A.run ω) (𝒪 f) N []).isSome) ∧
        (∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
          MeasurableSet
            {ω : A.Seed |
              ∃ x, execAux (A.run ω) (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x} ∧
          (1 / 2 : ℝ) ≤
            A.prob.real
              {ω : A.Seed |
                ∃ x, execAux (A.run ω) (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x})) := rfl

@[simp, grind =]
theorem randSucceedsIn_iff {Y : Type*} {A : RandQueryAlgorithm Y} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ ε : ℝ} {N : ℕ} :
    RandSucceedsIn A 𝒪 p ℐ β L Δ ε N ↔
      (∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
          ∀ ω : A.Seed, (execAux (A.run ω) (𝒪 f) N []).isSome) ∧
        (∀ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f →
          MeasurableSet
            {ω : A.Seed |
              ∃ x, execAux (A.run ω) (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x} ∧
          (1 / 2 : ℝ) ≤
            A.prob.real
              {ω : A.Seed |
                ∃ x, execAux (A.run ω) (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x}) :=
  Iff.rfl

/-- Monotonicity of `RandSucceedsIn` in the query budget `M ≤ N`. -/
theorem RandSucceedsIn.mono {Y : Type*} {A : RandQueryAlgorithm Y} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ ε : ℝ} {M N : ℕ}
    (hA : RandSucceedsIn A 𝒪 p ℐ β L Δ ε M) (hMN : M ≤ N) :
    RandSucceedsIn A 𝒪 p ℐ β L Δ ε N := by
  refine ⟨fun f hf ω ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hA.1 f hf ω)
    rw [execAux_mono (A.run ω) hMN hx]
    rfl
  · have heq :
        {ω : A.Seed | ∃ x, execAux (A.run ω) (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x} =
          {ω : A.Seed | ∃ x, execAux (A.run ω) (𝒪 f) M [] = some x ∧ IsEpsStationary ε f x} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hA.1 f hf ω)
      rw [hy, execAux_mono (A.run ω) hMN hy]
    rw [heq]
    exact hA.2 f hf

/-- Transfer of `RandSucceedsIn` along an oracle factorization `𝒪₁ f = φ ∘ 𝒪₂ f`. -/
theorem RandSucceedsIn.comapOracle {Y₁ Y₂ : Type*} {A : RandQueryAlgorithm Y₁}
    {𝒪₁ : (ℝ → ℝ) → (ℝ → Y₁)} {𝒪₂ : (ℝ → ℝ) → (ℝ → Y₂)}
    {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ ε : ℝ} {N : ℕ}
    (φ : Y₂ → Y₁) (hφ : ∀ f, MemHolderSmoothClass p ℐ β L Δ f → 𝒪₁ f = φ ∘ 𝒪₂ f)
    (hA : RandSucceedsIn A 𝒪₁ p ℐ β L Δ ε N) :
    RandSucceedsIn (A.comapOracle φ) 𝒪₂ p ℐ β L Δ ε N := by
  refine ⟨fun f hf ω ↦ ?_, fun f hf ↦ ?_⟩
  · dsimp only [RandQueryAlgorithm.comapOracle]
    rw [execAux_comapOracle, List.map_nil, ← hφ f hf]
    exact hA.1 f hf ω
  · dsimp only [RandQueryAlgorithm.comapOracle]
    have heq :
        {ω : A.Seed |
          ∃ x, execAux ((A.run ω).comapOracle φ) (𝒪₂ f) N [] = some x ∧
            IsEpsStationary ε f x} =
          {ω : A.Seed |
            ∃ x, execAux (A.run ω) (𝒪₁ f) N [] = some x ∧ IsEpsStationary ε f x} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [execAux_comapOracle, List.map_nil, ← hφ f hf]
    rw [heq]
    exact hA.2 f hf

/-- A deterministic algorithm succeeding in `N` queries yields a randomized algorithm `A.toRand`
succeeding in `N` queries. -/
theorem DetSucceedsIn.toRand {Y : Type*} {A : QueryAlgorithm Y} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ ε : ℝ} {N : ℕ}
    (hA : DetSucceedsIn A 𝒪 p ℐ β L Δ ε N) :
    RandSucceedsIn A.toRand 𝒪 p ℐ β L Δ ε N := by
  dsimp only [RandSucceedsIn, QueryAlgorithm.toRand]
  refine ⟨fun f hf _ ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨x, hx, _⟩ := hA f hf
    rw [hx]
    rfl
  · have huniv :
        {ω : Unit | ∃ x, execAux A (𝒪 f) N [] = some x ∧ IsEpsStationary ε f x} =
          Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hA f hf
    rw [huniv]
    refine ⟨MeasurableSet.univ, ?_⟩
    rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    norm_num

/-- Randomized oracle query complexity
`randQueryComplexity p ℐ β L Δ ε 𝒪 : ℕ∞`, the least budget `N : ℕ` for which some
randomized algorithm `A` satisfies `RandSucceedsIn`, or `⊤` if no finite budget suffices. -/
noncomputable def randQueryComplexity {Y : Type*} (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ)
    (Δ ε : ℝ) (𝒪 : (ℝ → ℝ) → (ℝ → Y)) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ (N : ℕ) (A : RandQueryAlgorithm Y), (N : ℕ∞) = k ∧
    RandSucceedsIn A 𝒪 p ℐ β L Δ ε N }

/-- Definitional unfolding of `randQueryComplexity`. -/
theorem randQueryComplexity_def {Y : Type*} (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ)
    (Δ ε : ℝ) (𝒪 : (ℝ → ℝ) → (ℝ → Y)) :
    randQueryComplexity p ℐ β L Δ ε 𝒪 =
      sInf { k : ℕ∞ | ∃ (N : ℕ) (A : RandQueryAlgorithm Y), (N : ℕ∞) = k ∧
        RandSucceedsIn A 𝒪 p ℐ β L Δ ε N } := rfl

/-- If `𝒪₁` factors through `𝒪₂` via `φ`, then the deterministic query complexity under `𝒪₂` is
at most that under `𝒪₁`. -/
theorem detQueryComplexity_le_of_factor {Y₁ Y₂ : Type*} {p : ℕ} {ℐ : Finset ℕ}
    {β L : ℕ → ℝ} {Δ ε : ℝ} {𝒪₁ : (ℝ → ℝ) → (ℝ → Y₁)} {𝒪₂ : (ℝ → ℝ) → (ℝ → Y₂)}
    (φ : Y₂ → Y₁) (hφ : ∀ f, MemHolderSmoothClass p ℐ β L Δ f → 𝒪₁ f = φ ∘ 𝒪₂ f) :
    detQueryComplexity p ℐ β L Δ ε 𝒪₂ ≤ detQueryComplexity p ℐ β L Δ ε 𝒪₁ := by
  rw [detQueryComplexity_def, detQueryComplexity_def]
  refine le_sInf ?_
  rintro k ⟨N, A, rfl, hA⟩
  exact sInf_le ⟨N, A.comapOracle φ, rfl, hA.comapOracle φ hφ⟩

/-- If `𝒪₁` factors through `𝒪₂` via `φ`, then the randomized query complexity under `𝒪₂` is at
most that under `𝒪₁`. -/
theorem randQueryComplexity_le_of_factor {Y₁ Y₂ : Type*} {p : ℕ} {ℐ : Finset ℕ}
    {β L : ℕ → ℝ} {Δ ε : ℝ} {𝒪₁ : (ℝ → ℝ) → (ℝ → Y₁)} {𝒪₂ : (ℝ → ℝ) → (ℝ → Y₂)}
    (φ : Y₂ → Y₁) (hφ : ∀ f, MemHolderSmoothClass p ℐ β L Δ f → 𝒪₁ f = φ ∘ 𝒪₂ f) :
    randQueryComplexity p ℐ β L Δ ε 𝒪₂ ≤ randQueryComplexity p ℐ β L Δ ε 𝒪₁ := by
  rw [randQueryComplexity_def, randQueryComplexity_def]
  refine le_sInf ?_
  rintro k ⟨N, A, rfl, hA⟩
  exact sInf_le ⟨N, A.comapOracle φ, rfl, hA.comapOracle φ hφ⟩

/-- Randomized query complexity is at most deterministic query complexity. -/
theorem randQueryComplexity_le_detQueryComplexity {Y : Type*} (p : ℕ) (ℐ : Finset ℕ)
    (β L : ℕ → ℝ) (Δ ε : ℝ) (𝒪 : (ℝ → ℝ) → (ℝ → Y)) :
    randQueryComplexity p ℐ β L Δ ε 𝒪 ≤ detQueryComplexity p ℐ β L Δ ε 𝒪 := by
  rw [randQueryComplexity_def, detQueryComplexity_def]
  refine le_sInf ?_
  rintro k ⟨N, A, rfl, hA⟩
  exact sInf_le ⟨N, A.toRand, rfl, hA.toRand⟩

/-- Lower bound principle for `detQueryComplexity`: if every successful deterministic algorithm
uses at least `c` queries, then `c ≤ detQueryComplexity p ℐ β L Δ ε 𝒪`. -/
theorem le_detQueryComplexity_of_forall {Y : Type*} {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ}
    {Δ ε : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)} {c : ℕ∞}
    (h : ∀ (N : ℕ) (A : QueryAlgorithm Y), DetSucceedsIn A 𝒪 p ℐ β L Δ ε N → c ≤ (N : ℕ∞)) :
    c ≤ detQueryComplexity p ℐ β L Δ ε 𝒪 := by
  rw [detQueryComplexity_def]
  refine le_sInf ?_
  rintro k ⟨N, A, rfl, hA⟩
  exact h N A hA

/-- Lower bound principle for `randQueryComplexity`: if every successful randomized algorithm uses
at least `c` queries, then `c ≤ randQueryComplexity p ℐ β L Δ ε 𝒪`. -/
theorem le_randQueryComplexity_of_forall {Y : Type*} {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ}
    {Δ ε : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)} {c : ℕ∞}
    (h : ∀ (N : ℕ) (A : RandQueryAlgorithm Y),
      RandSucceedsIn A 𝒪 p ℐ β L Δ ε N → c ≤ (N : ℕ∞)) :
    c ≤ randQueryComplexity p ℐ β L Δ ε 𝒪 := by
  rw [randQueryComplexity_def]
  refine le_sInf ?_
  rintro k ⟨N, A, rfl, hA⟩
  exact h N A hA

/-- Upper bound principle for `detQueryComplexity`: existence of a deterministic algorithm
succeeding in `N` queries implies `detQueryComplexity p ℐ β L Δ ε 𝒪 ≤ N`. -/
theorem detQueryComplexity_le_nat_of_exists {Y : Type*} {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ}
    {Δ ε : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)} {N : ℕ}
    (h : ∃ A : QueryAlgorithm Y, DetSucceedsIn A 𝒪 p ℐ β L Δ ε N) :
    detQueryComplexity p ℐ β L Δ ε 𝒪 ≤ (N : ℕ∞) := by
  obtain ⟨A, hA⟩ := h
  rw [detQueryComplexity_def]
  exact sInf_le ⟨N, A, rfl, hA⟩

/-- Upper bound principle for `randQueryComplexity`: existence of a randomized algorithm
succeeding in `N` queries implies `randQueryComplexity p ℐ β L Δ ε 𝒪 ≤ N`. -/
theorem randQueryComplexity_le_nat_of_exists {Y : Type*} {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ}
    {Δ ε : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)} {N : ℕ}
    (h : ∃ A : RandQueryAlgorithm Y, RandSucceedsIn A 𝒪 p ℐ β L Δ ε N) :
    randQueryComplexity p ℐ β L Δ ε 𝒪 ≤ (N : ℕ∞) := by
  obtain ⟨A, hA⟩ := h
  rw [randQueryComplexity_def]
  exact sInf_le ⟨N, A, rfl, hA⟩

end Algorithms

/-! ### Non-Degenerate Intended-Domain Witness -/

section Witness

private lemma abs_iteratedDeriv_cos_sub_le (r : ℕ) {βr : ℝ} (hβ0 : 0 ≤ βr) (hβ1 : βr ≤ 1)
    (x y : ℝ) :
    |iteratedDeriv r Real.cos x - iteratedDeriv r Real.cos y| ≤ 2 * |x - y| ^ βr := by
  by_cases hxy : |x - y| ≤ 1
  · have hlip : LipschitzWith 1 (iteratedDeriv r Real.cos) := by
      apply lipschitzWith_of_nnNorm_deriv_le (Real.differentiable_iteratedDeriv_cos r)
      intro t
      rw [← iteratedDeriv_succ, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      exact Real.abs_iteratedDeriv_cos_le_one (r + 1) t
    have hdist : |iteratedDeriv r Real.cos x - iteratedDeriv r Real.cos y| ≤ |x - y| := by
      simpa [Real.dist_eq] using hlip.dist_le_mul x y
    have hrpow : |x - y| ≤ |x - y| ^ βr := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hxy hβ0 hβ1
    have hnonneg : 0 ≤ |x - y| ^ βr := Real.rpow_nonneg (abs_nonneg _) _
    linarith
  · have hge : 1 ≤ |x - y| := le_of_not_ge hxy
    have h1 : 1 ≤ |x - y| ^ βr := Real.one_le_rpow hge hβ0
    have hx := Real.abs_iteratedDeriv_cos_le_one r x
    have hy := Real.abs_iteratedDeriv_cos_le_one r y
    have htri : |iteratedDeriv r Real.cos x - iteratedDeriv r Real.cos y| ≤ 2 := by
      calc
        |iteratedDeriv r Real.cos x - iteratedDeriv r Real.cos y|
            ≤ |iteratedDeriv r Real.cos x| + |iteratedDeriv r Real.cos y| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hx hy
        _ = 2 := by norm_num
    linarith

/-- Non-degenerate intended-domain inhabitation witness: for every `p : ℕ`, `ℐ : Finset ℕ`,
exponents `β` with `β r ∈ [0, 1]` on `ℐ`, positive constants `L r > 0` on `ℐ`, and `Δ > 0`,
there exists a smooth non-convex function `f ∈ MemHolderSmoothClass p ℐ β L Δ`. -/
theorem exists_memHolderSmoothClass_nonconvex (p : ℕ) (ℐ : Finset ℕ) (β L : ℕ → ℝ) (Δ : ℝ)
    (hβ : ∀ r ∈ ℐ, 0 ≤ β r ∧ β r ≤ 1) (hL : ∀ r ∈ ℐ, 0 < L r) (hΔ : 0 < Δ) :
    ∃ f : ℝ → ℝ, MemHolderSmoothClass p ℐ β L Δ f ∧ ¬ ConvexOn ℝ Set.univ f := by
  classical
  let B : ℝ := if hℐ : ℐ.Nonempty then min Δ (ℐ.inf' hℐ L) else Δ
  have hBpos : 0 < B := by
    dsimp only [B]
    split_ifs with hℐ
    · exact lt_min hΔ ((Finset.lt_inf'_iff hℐ).mpr hL)
    · exact hΔ
  have hBΔ : B ≤ Δ := by
    dsimp only [B]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hBL : ∀ r ∈ ℐ, B ≤ L r := by
    intro r hr
    have hℐ : ℐ.Nonempty := ⟨r, hr⟩
    dsimp only [B]
    split_ifs
    exact (min_le_right _ _).trans (Finset.inf'_le L hr)
  let c : ℝ := B / 2
  have hcpos : 0 < c := half_pos hBpos
  let f : ℝ → ℝ := fun x ↦ c * Real.cos x
  refine ⟨f, memHolderSmoothClass_of_forall_sub_le ?_ ?_ ?_, ?_⟩
  · exact (Real.contDiff_cos.of_le le_top).const_smul c
  · intro r hr x y
    simp only [f, iteratedDeriv_const_mul_field, ← mul_sub, abs_mul, abs_of_pos hcpos]
    have hcos := abs_iteratedDeriv_cos_sub_le r (hβ r hr).1 (hβ r hr).2 x y
    have h2c : c * 2 ≤ L r := by
      have := hBL r hr
      dsimp only [c]
      linarith
    calc
      c * |iteratedDeriv r Real.cos x - iteratedDeriv r Real.cos y|
          ≤ c * (2 * |x - y| ^ β r) := mul_le_mul_of_nonneg_left hcos hcpos.le
      _ = (c * 2) * |x - y| ^ β r := by ring
      _ ≤ L r * |x - y| ^ β r :=
          mul_le_mul_of_nonneg_right h2c (Real.rpow_nonneg (abs_nonneg _) _)
  · intro x
    have hcos : -1 ≤ Real.cos x := Real.neg_one_le_cos x
    have hle : f 0 - f x ≤ 2 * c := by
      dsimp only [f]
      rw [Real.cos_zero, mul_one]
      nlinarith
    have h2cΔ : 2 * c ≤ Δ := by
      dsimp only [c]
      linarith
    exact hle.trans h2cΔ
  · intro hconv
    have hmid := hconv.2 (Set.mem_univ (-Real.pi)) (Set.mem_univ Real.pi)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, f, Real.cos_neg, Real.cos_pi] at hmid
    have hzero : (1 / 2 : ℝ) * -Real.pi + 1 / 2 * Real.pi = 0 := by ring
    rw [hzero, Real.cos_zero] at hmid
    linarith

end Witness

end Papers.arxiv_2610_16295
