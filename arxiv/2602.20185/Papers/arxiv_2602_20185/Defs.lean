module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Grieshop, "On the Failure of
   Step-Response Tests to Certify Admissibility of Spectral Averaging Operators",
   arXiv:2602.20185 (v1), https://arxiv.org/abs/2602.20185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Setting, Operators, Diagnostics, and Spectral Multipliers (`arXiv:2602.20185v1`)

This module defines the periodic convolution operators, unit-mass and unit-interval admissibility
predicates, constructive binary witnesses, negative/positive kernel mass functionals, step-response
overshoot diagnostics, discrete Fourier multiplier operators, the three canonical spectral cutoff
families (sharp Dirichlet truncation, Fejér/Cesàro averaging, and signed spectral control), and the
Nyquist mode orthogonal projection on `EuclideanSpace ℝ (ZMod N)`.

## Main declarations

* `Papers.arxiv_2602_20185.convOp`: periodic convolution linear operator
  `(Matrix.circulant h).mulVecLin` on `ZMod N → ℝ`.
* `Papers.arxiv_2602_20185.PreservesConstants`,
  `Papers.arxiv_2602_20185.PreservesUnitInterval`,
  `Papers.arxiv_2602_20185.IsAdmissible`: constant preservation (`T 1 = 1`), `[0, 1]^N`
  interval preservation, and unit-interval admissibility.
* `Papers.arxiv_2602_20185.IsBinarySignal`, `Papers.arxiv_2602_20185.negMass`,
  `Papers.arxiv_2602_20185.posMass`, `Papers.arxiv_2602_20185.worstLB`,
  `Papers.arxiv_2602_20185.kernelMin`, `Papers.arxiv_2602_20185.negWitness`,
  `Papers.arxiv_2602_20185.posWitness`: binary cube predicate, signed kernel mass functionals,
  and constructive row-aligned binary witnesses.
* `Papers.arxiv_2602_20185.signalMin`, `Papers.arxiv_2602_20185.signalMax`,
  `Papers.arxiv_2602_20185.excursion`, `Papers.arxiv_2602_20185.halfStepUpper`,
  `Papers.arxiv_2602_20185.halfStepLower`, `Papers.arxiv_2602_20185.stepOut`,
  `Papers.arxiv_2602_20185.stepOutLower`: non-junk grid extrema, `[0, 1]` excursion, canonical
  half-step signals, and step-response overshoot diagnostics.
* `Papers.arxiv_2602_20185.spectralKernel`, `Papers.arxiv_2602_20185.spectralOp`,
  `Papers.arxiv_2602_20185.sharpMultiplier`, `Papers.arxiv_2602_20185.fejerMultiplier`,
  `Papers.arxiv_2602_20185.signedMultiplier`, `Papers.arxiv_2602_20185.sharpKernel`,
  `Papers.arxiv_2602_20185.fejerKernel`, `Papers.arxiv_2602_20185.signedKernel`,
  `Papers.arxiv_2602_20185.sharpOp`, `Papers.arxiv_2602_20185.fejerOp`,
  `Papers.arxiv_2602_20185.signedOp`: Fourier multiplier kernels and operators.
* `Papers.arxiv_2602_20185.nyquistFreq`, `Papers.arxiv_2602_20185.nyquistMode`,
  `Papers.arxiv_2602_20185.nyquistSubspace`, `Papers.arxiv_2602_20185.nyquistProj`:
  Nyquist frequency, alternating mode `(-1)^n`, and orthogonal projection onto its span.

## Source correspondence

* `Paper_1_StepResponse.tex`, `\label{sec:setting}` (L193–230):
  - `\label{eq:conv}` (L200–204): `convOp`, `convOp_apply`, `convOp_apply_sub`.
  - `\label{def:unit-mass}` (L208–216): `PreservesConstants`, `preservesConstants_convOp_iff`.
  - `\label{def:admissibility}` (L218–230): `PreservesUnitInterval`, `IsAdmissible`,
    `preservesInterval_iff_preservesUnitInterval`.
* `Paper_1_StepResponse.tex`, `\label{sec:characterization}` (L267–318) & `\label{sec:ops-diag}`
  (L980–1022): `IsBinarySignal`, `negMass`, `posMass`, `worstLB`, `kernelMin`, `negWitness`,
  `posWitness`, `signalMin`, `signalMax`, `excursion`, `halfStepUpper`, `halfStepLower`,
  `stepOut`, `stepOutLower`.
* `Paper_1_StepResponse.tex`, `\label{sec:spectral}` (L352–376), `\label{sec:ops-diag}`
  (L933–972), and `\label{app:subspace}` (L1648–1663): `spectralKernel`, `spectralOp`,
  `sharpMultiplier`, `fejerMultiplier`, `signedMultiplier`, `nyquistFreq`, `nyquistMode`,
  `nyquistSubspace`, `nyquistProj`.

## Formalization notes

None in this module (see `## Formalization Notes` in `Papers/arxiv_2602_20185/README.md` for the
two-witness quantifier note on Corollary 3.2 and Corollary 4.2).
-/

public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2602_20185

/-! ### Periodic Convolution, Constant Preservation, and Unit-Interval Admissibility -/

section Admissibility

/-- The periodic (circular) convolution linear operator $T_h : \mathbb{R}^{\mathbb{Z}_N} \to
\mathbb{R}^{\mathbb{Z}_N}$ associated with a kernel $h : \mathbb{Z}_N \to \mathbb{R}$, realized
canonically as multiplication by the circulant matrix `Matrix.circulant h`. -/
noncomputable def convOp {N : ℕ} [NeZero N] (h : ZMod N → ℝ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) :=
  (Matrix.circulant h).mulVecLin

theorem convOp_def {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    convOp h = (Matrix.circulant h).mulVecLin := by rfl

theorem convOp_eq_circulant_mulVec {N : ℕ} [NeZero N] (h x : ZMod N → ℝ) :
    convOp h x = Matrix.circulant h *ᵥ x := by rfl

/-- Evaluation of `convOp h` in kernel-shift form $\sum_j h(n - j)\, x(j)$. -/
theorem convOp_apply_sub {N : ℕ} [NeZero N] (h x : ZMod N → ℝ) (n : ZMod N) :
    convOp h x n = ∑ j : ZMod N, h (n - j) * x j := by
  simp [convOp, Matrix.mulVec, dotProduct]

/-- Evaluation of `convOp h` in lag form $\sum_m h(m)\, x(n - m)$. -/
@[simp]
theorem convOp_apply {N : ℕ} [NeZero N] (h x : ZMod N → ℝ) (n : ZMod N) :
    convOp h x n = ∑ m : ZMod N, h m * x (n - m) := by
  rw [convOp_apply_sub]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.subLeft n) fun m ↦ h m * x (n - m))
  simp

@[simp]
theorem convOp_zero {N : ℕ} [NeZero N] : convOp (0 : ZMod N → ℝ) = 0 := by
  ext x n
  simp

theorem convOp_add {N : ℕ} [NeZero N] (h₁ h₂ : ZMod N → ℝ) :
    convOp (h₁ + h₂) = convOp h₁ + convOp h₂ := by
  ext x n
  simp [add_mul, Finset.sum_add_distrib]

theorem convOp_sub {N : ℕ} [NeZero N] (h₁ h₂ : ZMod N → ℝ) :
    convOp (h₁ - h₂) = convOp h₁ - convOp h₂ := by
  ext x n
  simp [sub_mul, Finset.sum_sub_distrib]

theorem convOp_smul {N : ℕ} [NeZero N] (c : ℝ) (h : ZMod N → ℝ) :
    convOp (c • h) = c • convOp h := by
  ext x n
  simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem convOp_single_zero_one {N : ℕ} [NeZero N] :
    convOp (Pi.single 0 (1 : ℝ) : ZMod N → ℝ) = LinearMap.id := by
  rw [convOp_def, Matrix.circulant_single_one, Matrix.mulVecLin_one]

/-- A linear operator on $\mathbb{R}^\iota$ preserves constants if it fixes the all-ones vector
$T \mathbf{1} = \mathbf{1}$. -/
def PreservesConstants {ι : Type*} (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  T 1 = 1

@[simp]
theorem preservesConstants_iff {ι : Type*} {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} :
    PreservesConstants T ↔ T 1 = 1 := by rfl

/-- Evaluating `convOp h 1 = 1` on a nonempty cyclic grid `ZMod N` is equivalent to the unit-mass
condition $\sum_m h(m) = 1$. -/
@[simp]
theorem convOp_one_eq_one_iff {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    convOp h 1 = 1 ↔ ∑ m : ZMod N, h m = 1 := by
  rw [funext_iff]
  constructor
  · intro h1
    simpa using h1 0
  · intro hsum n
    simpa using hsum

/-- Constant preservation for periodic convolution `convOp h` on a nonempty cyclic grid `ZMod N`
is equivalent to the unit-mass (row-sum) condition $\sum_m h(m) = 1$. -/
theorem preservesConstants_convOp_iff {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    PreservesConstants (convOp h) ↔ ∑ m : ZMod N, h m = 1 := by
  simp

/-- A linear operator on $\mathbb{R}^\iota$ preserves the unit interval if it maps $[0, 1]^\iota$
into $[0, 1]^\iota$. -/
def PreservesUnitInterval {ι : Type*} (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ ⦃x : ι → ℝ⦄, x ∈ Set.Icc (0 : ι → ℝ) 1 → T x ∈ Set.Icc (0 : ι → ℝ) 1

theorem preservesUnitInterval_def {ι : Type*} (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    PreservesUnitInterval T ↔
      ∀ ⦃x : ι → ℝ⦄, x ∈ Set.Icc (0 : ι → ℝ) 1 → T x ∈ Set.Icc (0 : ι → ℝ) 1 := by rfl

/-- Coordinatewise reformulation of `PreservesUnitInterval`. -/
theorem preservesUnitInterval_iff_forall {ι : Type*} {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} :
    PreservesUnitInterval T ↔
      ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ i, T x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [PreservesUnitInterval, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  constructor
  · intro h x hx i
    exact ⟨(h ⟨fun j ↦ (hx j).1, fun j ↦ (hx j).2⟩).1 i,
      (h ⟨fun j ↦ (hx j).1, fun j ↦ (hx j).2⟩).2 i⟩
  · intro h x hx
    exact ⟨fun i ↦ (h x (fun j ↦ ⟨hx.1 j, hx.2 j⟩) i).1,
      fun i ↦ (h x (fun j ↦ ⟨hx.1 j, hx.2 j⟩) i).2⟩

/-- A linear operator $T : \mathbb{R}^\iota \to \mathbb{R}^\iota$ is admissible on $[0, 1]^\iota$
if $T \mathbf{1} = \mathbf{1}$ and $T$ maps $[0, 1]^\iota$ into $[0, 1]^\iota$. -/
def IsAdmissible {ι : Type*} (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  PreservesConstants T ∧ PreservesUnitInterval T

@[simp]
theorem isAdmissible_iff {ι : Type*} {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} :
    IsAdmissible T ↔ PreservesConstants T ∧ PreservesUnitInterval T := by rfl

theorem IsAdmissible.preservesConstants {ι : Type*} {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hT : IsAdmissible T) : PreservesConstants T := hT.1

theorem IsAdmissible.preservesUnitInterval {ι : Type*} {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hT : IsAdmissible T) : PreservesUnitInterval T := hT.2

theorem isAdmissible_id (ι : Type*) : IsAdmissible (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :=
  ⟨rfl, fun _ hx ↦ hx⟩

theorem IsAdmissible.comp {ι : Type*} {T S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hT : IsAdmissible T) (hS : IsAdmissible S) : IsAdmissible (T.comp S) := by
  refine ⟨?_, fun x hx ↦ hT.2 (hS.2 hx)⟩
  rw [preservesConstants_iff, LinearMap.comp_apply, hS.1, hT.1]

/-- Affine-rescaling invariance: for any non-degenerate bounded interval $[a, b]$ ($a < b$), a
constant-preserving linear operator preserves $[a, b]^\iota$ if and only if it preserves
$[0, 1]^\iota$. -/
theorem preservesInterval_iff_preservesUnitInterval {ι : Type*}
    {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hconst : PreservesConstants T) {a b : ℝ} (hab : a < b) :
    (∀ x : ι → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ i, T x i ∈ Set.Icc a b) ↔
      PreservesUnitInterval T := by
  rw [preservesUnitInterval_iff_forall]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := ne_of_gt hba
  have hT1 : T 1 = 1 := hconst
  constructor
  · intro hab_pres u hu i
    let x : ι → ℝ := a • (1 : ι → ℝ) + (b - a) • u
    have hx : ∀ j, x j ∈ Set.Icc a b := by
      intro j
      obtain ⟨huj0, huj1⟩ := hu j
      simp only [x, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Set.mem_Icc]
      constructor
      · linarith [mul_nonneg hba.le huj0]
      · nlinarith
    have hTx := hab_pres x hx i
    have hTxi : T x i = a + (b - a) * T u i := by
      simp [x, map_add, map_smul, hT1]
    rw [hTxi, Set.mem_Icc] at hTx
    refine ⟨?_, ?_⟩
    · nlinarith [hTx.1]
    · nlinarith [hTx.2]
  · intro h01 x hx i
    let u : ι → ℝ := (b - a)⁻¹ • (x - a • (1 : ι → ℝ))
    have hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      obtain ⟨hxj0, hxj1⟩ := hx j
      simp only [u, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one, Set.mem_Icc]
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hba.le) (sub_nonneg.mpr hxj0)
      · rw [inv_mul_le_iff₀ hba]
        linarith
    have hTu := h01 u hu i
    have hTxi : T x i = a + (b - a) * T u i := by
      have hxu : x = a • (1 : ι → ℝ) + (b - a) • u := by
        ext j
        simp [u, mul_inv_cancel_left₀ hba_ne]
      conv_lhs => rw [hxu]
      simp [map_add, map_smul, hT1]
    rw [hTxi, Set.mem_Icc]
    obtain ⟨hTu0, hTu1⟩ := hTu
    constructor <;> nlinarith

end Admissibility

/-! ### Binary Signals, Signed Kernel Masses, Extrema, and Step Diagnostics -/

section Diagnostics

/-- Predicate for $\{0, 1\}$-valued binary signals on $\iota$. -/
def IsBinarySignal {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

@[simp]
theorem isBinarySignal_iff {ι : Type*} {x : ι → ℝ} :
    IsBinarySignal x ↔ ∀ i, x i = 0 ∨ x i = 1 := by rfl

theorem IsBinarySignal.mem_Icc {ι : Type*} {x : ι → ℝ} (hx : IsBinarySignal x) :
    x ∈ Set.Icc (0 : ι → ℝ) 1 := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rcases hx i with h | h <;> simp [h]

/-- Sum of strictly negative kernel entries $S_-(h) = \sum_{m : h(m) < 0} h(m) \le 0$. -/
noncomputable def negMass {N : ℕ} [NeZero N] (h : ZMod N → ℝ) : ℝ :=
  ∑ m : ZMod N with h m < 0, h m

theorem negMass_def {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    negMass h = ∑ m : ZMod N with h m < 0, h m := by rfl

/-- Sum of strictly positive kernel entries $S_+(h) = \sum_{m : h(m) > 0} h(m) \ge 0$. -/
noncomputable def posMass {N : ℕ} [NeZero N] (h : ZMod N → ℝ) : ℝ :=
  ∑ m : ZMod N with 0 < h m, h m

theorem posMass_def {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    posMass h = ∑ m : ZMod N with 0 < h m, h m := by rfl

/-- Certified worst-case violation lower bound $\mathrm{LB}(h) = |S_-(h)|$. -/
noncomputable def worstLB {N : ℕ} [NeZero N] (h : ZMod N → ℝ) : ℝ :=
  |negMass h|

theorem worstLB_def {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    worstLB h = |negMass h| := by rfl

/-- Minimum entry $\min_{n \in \mathbb{Z}_N} y(n)$ of a real signal on a nonempty cyclic grid. -/
noncomputable def signalMin {N : ℕ} [NeZero N] (y : ZMod N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty y

theorem signalMin_def {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    signalMin y = Finset.univ.inf' Finset.univ_nonempty y := by rfl

/-- Maximum entry $\max_{n \in \mathbb{Z}_N} y(n)$ of a real signal on a nonempty cyclic grid. -/
noncomputable def signalMax {N : ℕ} [NeZero N] (y : ZMod N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty y

theorem signalMax_def {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    signalMax y = Finset.univ.sup' Finset.univ_nonempty y := by rfl

/-- Minimum kernel coefficient $k_{\min}(h) = \min_{n \in \mathbb{Z}_N} h(n)$. -/
noncomputable def kernelMin {N : ℕ} [NeZero N] (h : ZMod N → ℝ) : ℝ :=
  signalMin h

theorem kernelMin_def {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    kernelMin h = signalMin h := by rfl

theorem signalMin_le {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    signalMin y ≤ y n :=
  Finset.inf'_le y (Finset.mem_univ n)

theorem le_signalMax {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    y n ≤ signalMax y :=
  Finset.le_sup' y (Finset.mem_univ n)

@[simp]
theorem le_signalMin_iff {N : ℕ} [NeZero N] {c : ℝ} {y : ZMod N → ℝ} :
    c ≤ signalMin y ↔ ∀ n : ZMod N, c ≤ y n := by
  simp [signalMin]

@[simp]
theorem signalMin_le_iff {N : ℕ} [NeZero N] {y : ZMod N → ℝ} {c : ℝ} :
    signalMin y ≤ c ↔ ∃ n : ZMod N, y n ≤ c := by
  simp [signalMin]

@[simp]
theorem signalMin_lt_iff {N : ℕ} [NeZero N] {y : ZMod N → ℝ} {c : ℝ} :
    signalMin y < c ↔ ∃ n : ZMod N, y n < c := by
  simp [signalMin]

@[simp]
theorem signalMax_le_iff {N : ℕ} [NeZero N] {y : ZMod N → ℝ} {c : ℝ} :
    signalMax y ≤ c ↔ ∀ n : ZMod N, y n ≤ c := by
  simp [signalMax]

@[simp]
theorem le_signalMax_iff {N : ℕ} [NeZero N] {c : ℝ} {y : ZMod N → ℝ} :
    c ≤ signalMax y ↔ ∃ n : ZMod N, c ≤ y n := by
  simp [signalMax]

@[simp]
theorem lt_signalMax_iff {N : ℕ} [NeZero N] {c : ℝ} {y : ZMod N → ℝ} :
    c < signalMax y ↔ ∃ n : ZMod N, c < y n := by
  simp [signalMax]

theorem exists_eq_signalMin {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    ∃ n : ZMod N, y n = signalMin y := by
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
  exact ⟨n, hn.symm⟩

theorem exists_eq_signalMax {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    ∃ n : ZMod N, y n = signalMax y := by
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  exact ⟨n, hn.symm⟩

theorem mem_Icc_iff_signalMin_signalMax {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    y ∈ Set.Icc (0 : ZMod N → ℝ) 1 ↔ 0 ≤ signalMin y ∧ signalMax y ≤ 1 := by
  simp [Set.mem_Icc, Pi.le_def]

@[simp]
theorem signalMin_one_sub {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    signalMin (1 - y) = 1 - signalMax y := by
  apply le_antisymm
  · obtain ⟨n, hn⟩ := exists_eq_signalMax y
    calc
      signalMin (1 - y) ≤ (1 - y) n := signalMin_le (1 - y) n
      _ = 1 - signalMax y := by simp [hn]
  · rw [le_signalMin_iff]
    intro n
    have h := le_signalMax y n
    simp only [Pi.sub_apply, Pi.one_apply]
    linarith

@[simp]
theorem signalMax_one_sub {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    signalMax (1 - y) = 1 - signalMin y := by
  apply le_antisymm
  · rw [signalMax_le_iff]
    intro n
    have h := signalMin_le y n
    simp only [Pi.sub_apply, Pi.one_apply]
    linarith
  · obtain ⟨n, hn⟩ := exists_eq_signalMin y
    calc
      1 - signalMin y = (1 - y) n := by simp [hn]
      _ ≤ signalMax (1 - y) := le_signalMax (1 - y) n

/-- Binary negative-support witness aligned with row `r` of `convOp h`:
$x_{\mathrm{neg}}^{(r)}(j) = \mathbf{1}_{\{h(r - j) < 0\}}$. -/
noncomputable def negWitness {N : ℕ} (h : ZMod N → ℝ) (r : ZMod N) : ZMod N → ℝ :=
  fun j ↦ if h (r - j) < 0 then 1 else 0

@[simp]
theorem negWitness_apply {N : ℕ} (h : ZMod N → ℝ) (r j : ZMod N) :
    negWitness h r j = if h (r - j) < 0 then 1 else 0 := by rfl

theorem isBinarySignal_negWitness {N : ℕ} (h : ZMod N → ℝ) (r : ZMod N) :
    IsBinarySignal (negWitness h r) := by
  intro j
  by_cases hj : h (r - j) < 0 <;> simp [hj]

/-- Binary positive-support witness aligned with row `r` of `convOp h`:
$x_{\mathrm{pos}}^{(r)}(j) = \mathbf{1}_{\{h(r - j) > 0\}}$. -/
noncomputable def posWitness {N : ℕ} (h : ZMod N → ℝ) (r : ZMod N) : ZMod N → ℝ :=
  fun j ↦ if 0 < h (r - j) then 1 else 0

@[simp]
theorem posWitness_apply {N : ℕ} (h : ZMod N → ℝ) (r j : ZMod N) :
    posWitness h r j = if 0 < h (r - j) then 1 else 0 := by rfl

theorem isBinarySignal_posWitness {N : ℕ} (h : ZMod N → ℝ) (r : ZMod N) :
    IsBinarySignal (posWitness h r) := by
  intro j
  by_cases hj : 0 < h (r - j) <;> simp [hj]

/-- Maximum excursion of a grid signal $y : \mathbb{Z}_N \to \mathbb{R}$ outside $[0, 1]$:
$\max\{0, -\min_n y(n), \max_n y(n) - 1\}$. -/
noncomputable def excursion {N : ℕ} [NeZero N] (y : ZMod N → ℝ) : ℝ :=
  max (max 0 (-signalMin y)) (signalMax y - 1)

theorem excursion_def {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    excursion y = max (max 0 (-signalMin y)) (signalMax y - 1) := by rfl

theorem excursion_nonneg {N : ℕ} [NeZero N] (y : ZMod N → ℝ) : 0 ≤ excursion y :=
  le_trans (le_max_left 0 (-signalMin y)) (le_max_left _ _)

/-- Equivalence between the global-extrema excursion formula
$\max\{0, -\min_n y(n), \max_n y(n) - 1\}$ and the coordinatewise positive-part formula
$\max\{\max_n (y(n) - 1)_+, \max_n (-y(n))_+\}$. -/
theorem excursion_eq_max_posPart {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    excursion y =
      max (signalMax fun n ↦ max (y n - 1) 0) (signalMax fun n ↦ max (-y n) 0) := by
  apply le_antisymm
  · obtain ⟨n₁, hn₁⟩ := exists_eq_signalMin y
    obtain ⟨n₂, hn₂⟩ := exists_eq_signalMax y
    rw [excursion_def, max_le_iff, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact le_trans (le_max_right (y n₁ - 1) 0)
        (le_trans (le_signalMax (fun n ↦ max (y n - 1) 0) n₁) (le_max_left _ _))
    · rw [← hn₁]
      exact le_trans (le_max_left (-y n₁) 0)
        (le_trans (le_signalMax (fun n ↦ max (-y n) 0) n₁) (le_max_right _ _))
    · rw [← hn₂]
      exact le_trans (le_max_left (y n₂ - 1) 0)
        (le_trans (le_signalMax (fun n ↦ max (y n - 1) 0) n₂) (le_max_left _ _))
  · rw [max_le_iff, signalMax_le_iff, signalMax_le_iff]
    refine ⟨fun n ↦ max_le ?_ (excursion_nonneg y), fun n ↦ max_le ?_ (excursion_nonneg y)⟩
    · exact le_trans (sub_le_sub_right (le_signalMax y n) 1) (le_max_right _ _)
    · exact le_trans (neg_le_neg (signalMin_le y n))
        (le_trans (le_max_right 0 (-signalMin y)) (le_max_left _ _))

@[simp]
theorem excursion_eq_zero_iff {N : ℕ} [NeZero N] {y : ZMod N → ℝ} :
    excursion y = 0 ↔ y ∈ Set.Icc (0 : ZMod N → ℝ) 1 := by
  rw [mem_Icc_iff_signalMin_signalMax]
  constructor
  · intro h
    have hle : excursion y ≤ 0 := h.le
    rw [excursion_def, max_le_iff, max_le_iff] at hle
    exact ⟨by linarith [hle.1.2], by linarith [hle.2]⟩
  · rintro ⟨hmin, hmax⟩
    apply le_antisymm _ (excursion_nonneg y)
    rw [excursion_def, max_le_iff, max_le_iff]
    exact ⟨⟨le_rfl, by linarith⟩, by linarith⟩

@[simp]
theorem excursion_one_sub {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    excursion (1 - y) = excursion y := by
  rw [excursion_def, excursion_def, signalMin_one_sub, signalMax_one_sub]
  have h1 : -(1 - signalMax y) = signalMax y - 1 := by ring
  have h2 : 1 - signalMin y - 1 = -signalMin y := by ring
  rw [h1, h2, max_right_comm]

/-- Canonical upper-half periodic step signal $x_{\mathrm{step}}(n) = \mathbf{1}_{n \ge N / 2}$. -/
def halfStepUpper (N : ℕ) : ZMod N → ℝ :=
  fun n ↦ if N / 2 ≤ n.val then 1 else 0

@[simp]
theorem halfStepUpper_apply (N : ℕ) (n : ZMod N) :
    halfStepUpper N n = if N / 2 ≤ n.val then 1 else 0 := by rfl

/-- Canonical lower-half periodic step signal $s(n) = \mathbf{1}_{n < N / 2}$. -/
def halfStepLower (N : ℕ) : ZMod N → ℝ :=
  fun n ↦ if n.val < N / 2 then 1 else 0

@[simp]
theorem halfStepLower_apply (N : ℕ) (n : ZMod N) :
    halfStepLower N n = if n.val < N / 2 then 1 else 0 := by rfl

theorem isBinarySignal_halfStepUpper (N : ℕ) : IsBinarySignal (halfStepUpper N) := by
  intro n
  by_cases h : N / 2 ≤ n.val <;> simp [h]

theorem isBinarySignal_halfStepLower (N : ℕ) : IsBinarySignal (halfStepLower N) := by
  intro n
  by_cases h : n.val < N / 2 <;> simp [h]

theorem halfStepLower_eq_one_sub_halfStepUpper (N : ℕ) :
    halfStepLower N = 1 - halfStepUpper N := by
  ext n
  by_cases h : n.val < N / 2
  · have hnot : ¬ N / 2 ≤ n.val := not_le.mpr h
    simp [h, hnot]
  · have hle : N / 2 ≤ n.val := le_of_not_gt h
    simp [h, hle]

/-- Step-response overshoot diagnostic $\mathrm{step\_out}(T)$ evaluated on `halfStepUpper N`. -/
noncomputable def stepOut {N : ℕ} [NeZero N] (T : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) : ℝ :=
  excursion (T (halfStepUpper N))

theorem stepOut_def {N : ℕ} [NeZero N] (T : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    stepOut T = excursion (T (halfStepUpper N)) := by rfl

/-- Step-response overshoot diagnostic evaluated on the complementary midpoint step
`halfStepLower N`. -/
noncomputable def stepOutLower {N : ℕ} [NeZero N] (T : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) : ℝ :=
  excursion (T (halfStepLower N))

theorem stepOutLower_def {N : ℕ} [NeZero N] (T : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    stepOutLower T = excursion (T (halfStepLower N)) := by rfl

/-- For any constant-preserving linear operator, both midpoint step conventions yield identical
step-overshoot diagnostics. -/
theorem stepOutLower_eq_stepOut {N : ℕ} [NeZero N] {T : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    (hT : PreservesConstants T) :
    stepOutLower T = stepOut T := by
  rw [stepOutLower_def, stepOut_def, halfStepLower_eq_one_sub_halfStepUpper, map_sub, hT,
    excursion_one_sub]

end Diagnostics

/-! ### Spectral Multipliers, Canonical Cutoff Families, and Nyquist Projection -/

section SpectralDefs

/-- Real convolution kernel synthesized from a frequency-domain multiplier $H : \mathbb{Z}_N \to
\mathbb{R}$ by taking the real part of the inverse DFT $\mathcal{F}^{-1}(H)$ (which coincides
with $\mathcal{F}^{-1}(H)$ itself whenever $H$ is even). -/
noncomputable def spectralKernel {N : ℕ} [NeZero N] (H : ZMod N → ℝ) : ZMod N → ℝ :=
  fun n ↦ (𝓕⁻ (fun k : ZMod N ↦ (H k : ℂ)) n).re

theorem spectralKernel_def {N : ℕ} [NeZero N] (H : ZMod N → ℝ) :
    spectralKernel H = fun n ↦ (𝓕⁻ (fun k : ZMod N ↦ (H k : ℂ)) n).re := by rfl

@[simp]
theorem spectralKernel_apply {N : ℕ} [NeZero N] (H : ZMod N → ℝ) (n : ZMod N) :
    spectralKernel H n = (𝓕⁻ (fun k : ZMod N ↦ (H k : ℂ)) n).re := by rfl

/-- Periodic spectral multiplier operator $T_H : \mathbb{R}^{\mathbb{Z}_N} \to
\mathbb{R}^{\mathbb{Z}_N}$ induced by `spectralKernel H`. -/
noncomputable def spectralOp {N : ℕ} [NeZero N] (H : ZMod N → ℝ) :
    (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) :=
  convOp (spectralKernel H)

theorem spectralOp_def {N : ℕ} [NeZero N] (H : ZMod N → ℝ) :
    spectralOp H = convOp (spectralKernel H) := by rfl

/-- Sharp spectral low-pass multiplier (Dirichlet truncation) at cutoff $K$:
$H_{\mathrm{sharp}}(k) = 1$ for $|k| \le K$ and $0$ otherwise, where $|k|$ is the symmetric
modular frequency magnitude `k.valMinAbs.natAbs`. -/
def sharpMultiplier (N K : ℕ) (k : ZMod N) : ℝ :=
  if k.valMinAbs.natAbs ≤ K then 1 else 0

@[simp]
theorem sharpMultiplier_apply (N K : ℕ) (k : ZMod N) :
    sharpMultiplier N K k = if k.valMinAbs.natAbs ≤ K then 1 else 0 := by rfl

/-- Fejér (Cesàro) spectral averaging multiplier at cutoff $K$:
$H_{\mathrm{fejer}}(k) = \max\{0, 1 - |k| / (K + 1)\}$. -/
noncomputable def fejerMultiplier (N K : ℕ) (k : ZMod N) : ℝ :=
  max 0 (1 - (k.valMinAbs.natAbs : ℝ) / ((K : ℝ) + 1))

@[simp]
theorem fejerMultiplier_apply (N K : ℕ) (k : ZMod N) :
    fejerMultiplier N K k = max 0 (1 - (k.valMinAbs.natAbs : ℝ) / ((K : ℝ) + 1)) := by rfl

/-- Signed spectral control multiplier at cutoff $K$:
$H_{\mathrm{signed}}(k) = +1$ for $|k| \le K$ and $-1$ for $|k| > K$. -/
def signedMultiplier (N K : ℕ) (k : ZMod N) : ℝ :=
  if k.valMinAbs.natAbs ≤ K then 1 else -1

@[simp]
theorem signedMultiplier_apply (N K : ℕ) (k : ZMod N) :
    signedMultiplier N K k = if k.valMinAbs.natAbs ≤ K then 1 else -1 := by rfl

/-- Impulse-response kernel of sharp spectral truncation at cutoff $K$. -/
noncomputable def sharpKernel (N : ℕ) [NeZero N] (K : ℕ) : ZMod N → ℝ :=
  spectralKernel (sharpMultiplier N K)

theorem sharpKernel_def (N : ℕ) [NeZero N] (K : ℕ) :
    sharpKernel N K = spectralKernel (sharpMultiplier N K) := by rfl

/-- Impulse-response kernel of Fejér (Cesàro) spectral averaging at cutoff $K$. -/
noncomputable def fejerKernel (N : ℕ) [NeZero N] (K : ℕ) : ZMod N → ℝ :=
  spectralKernel (fejerMultiplier N K)

theorem fejerKernel_def (N : ℕ) [NeZero N] (K : ℕ) :
    fejerKernel N K = spectralKernel (fejerMultiplier N K) := by rfl

/-- Impulse-response kernel of the signed spectral control at cutoff $K$. -/
noncomputable def signedKernel (N : ℕ) [NeZero N] (K : ℕ) : ZMod N → ℝ :=
  spectralKernel (signedMultiplier N K)

theorem signedKernel_def (N : ℕ) [NeZero N] (K : ℕ) :
    signedKernel N K = spectralKernel (signedMultiplier N K) := by rfl

/-- Linear operator of sharp spectral truncation at cutoff $K$. -/
noncomputable def sharpOp (N : ℕ) [NeZero N] (K : ℕ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) :=
  convOp (sharpKernel N K)

theorem sharpOp_def (N : ℕ) [NeZero N] (K : ℕ) :
    sharpOp N K = convOp (sharpKernel N K) := by rfl

/-- Linear operator of Fejér (Cesàro) spectral averaging at cutoff $K$. -/
noncomputable def fejerOp (N : ℕ) [NeZero N] (K : ℕ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) :=
  convOp (fejerKernel N K)

theorem fejerOp_def (N : ℕ) [NeZero N] (K : ℕ) :
    fejerOp N K = convOp (fejerKernel N K) := by rfl

/-- Linear operator of the signed spectral control at cutoff $K$. -/
noncomputable def signedOp (N : ℕ) [NeZero N] (K : ℕ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) :=
  convOp (signedKernel N K)

theorem signedOp_def (N : ℕ) [NeZero N] (K : ℕ) :
    signedOp N K = convOp (signedKernel N K) := by rfl

/-- The Nyquist frequency index $k_{\mathrm{N}} = N / 2$ in $\mathbb{Z}_N$. -/
def nyquistFreq (N : ℕ) : ZMod N :=
  (N / 2 : ℕ)

@[simp]
theorem nyquistFreq_def (N : ℕ) : nyquistFreq N = ((N / 2 : ℕ) : ZMod N) := by rfl

/-- The alternating real-space Nyquist mode $v(n) = (-1)^n$ in `EuclideanSpace ℝ (ZMod N)`. -/
noncomputable def nyquistMode (N : ℕ) : EuclideanSpace ℝ (ZMod N) :=
  WithLp.toLp 2 fun n : ZMod N ↦ (-1 : ℝ) ^ n.val

theorem nyquistMode_def (N : ℕ) :
    nyquistMode N = WithLp.toLp 2 fun n : ZMod N ↦ (-1 : ℝ) ^ n.val := by rfl

@[simp]
theorem nyquistMode_apply (N : ℕ) (n : ZMod N) :
    nyquistMode N n = (-1 : ℝ) ^ n.val := by rfl

/-- The one-dimensional subspace of `EuclideanSpace ℝ (ZMod N)` spanned by `nyquistMode N`. -/
noncomputable def nyquistSubspace (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (ZMod N)) :=
  ℝ ∙ nyquistMode N

theorem nyquistSubspace_def (N : ℕ) :
    nyquistSubspace N = (ℝ ∙ nyquistMode N) := by rfl

/-- Orthogonal projection $\Pi_{\mathrm{Nyq}}$ onto `nyquistSubspace N` with respect to the
standard Euclidean inner product on $\mathbb{R}^{\mathbb{Z}_N}$. -/
noncomputable def nyquistProj (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  (nyquistSubspace N).starProjection

theorem nyquistProj_def (N : ℕ) [NeZero N] :
    nyquistProj N = (nyquistSubspace N).starProjection := by rfl

end SpectralDefs

end Papers.arxiv_2602_20185
