module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2601_22140.Defs

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Formal $\hbar$-Expansion Differential Operators

Formal power series fields `FormalField d := PowerSeries (SmoothField d)`, formal derivative
series `derivSeries`, and the infinite-order time-derivative operators $\mathsf{C} = \cos(\dots)$,
$\mathsf{S} = \sin(\dots)$, $\mathsf{S}/\mathsf{C} = \tan(\dots)$, and $\mathfrak{D}$
(`arXiv:2601.22140v1`, Secs. 1.1, 2.2, 3.1).

## Main declarations

* `FormalField`, `hbar`, `liftField`, `derivSeries`, `dtFormal`, `diFormal`,
  `IsTimeVanishingFormal`, `IsAsymptoticallyStaticFormal`, `IsDtTotalDeriv`:
  formal $\hbar$-series of smooth spacetime fields, derivatives, temporal decay predicates, and
  total time derivatives of time-vanishing fields (with non-triviality witnesses
  `not_isDtTotalDeriv_one` and `not_isDtTotalDeriv_liftField_gaussian`).
* `evalDtSeries`: action of any formal series $p(X) \in \mathbb{C}\llbracket X \rrbracket$ via
  $X \mapsto \hbar \partial_t$, together with algebra laws and exponential multiplicativity
  `evalDtSeries_exp_mul`.
* `cosSeries`, `sinSeries`, `sinDivXSeries`, `tanSeries`, `cotMulXSeries`: universal formal
  series for $\cos X$, $\sin X$, $\frac{\sin X}{X}$, $\tan X$, and $X \cot X$ with
  `cosSeries_sq_add_sinSeries_sq`, `cosSeries_mul_tanSeries`, `cotMulXSeries_mul_sinSeries`,
  and Riemann zeta coefficients `coeff_cotMulXSeries_two_mul`.
* `sfC`, `sfS`, `sfT`, `sfSinDiv`, `D_op`: differential operators
  $\mathsf{C} = \cos(\frac{\hbar\beta}{2}\partial_t)$,
  $\mathsf{S} = \sin(\frac{\hbar\beta}{2}\partial_t)$, $\mathsf{T} = \mathsf{S}/\mathsf{C}$,
  $\frac{1}{\hbar}\mathsf{S}$, and $\mathfrak{D}$, with product rules (`sfC_mul`, `sfS_mul`),
  boundary properties (`sfS_isDtTotalDeriv`, `sfC_sub_isDtTotalDeriv`), and explicit low-order
  expansions matching `eq (213–217)` and `eq (648–671)`.

## Source correspondence

* `main.tex`:
  - `Overview of results` (lines 211–218): `D_op`, `coeff_cotMulXSeries_two_mul`,
    `D_op_coeff_two`, `D_op_coeff_four`.
  - `\label{sec:quantum-action-free}` (lines 648–671, 695): `sfC`, `sfS`, `D_op`, `sfC_mul`,
    `sfS_mul`, `sfS_isDtTotalDeriv`, `sfC_sub_isDtTotalDeriv`.
-/

namespace Papers.arxiv_2601_22140

open Complex PowerSeries
open scoped Nat

@[expose] public section

/-- Formal $\hbar$-power-series spacetime fields $\mathbb{C}\llbracket \hbar \rrbracket \otimes
C^\infty(\mathbb{R} \times \mathbb{R}^d, \mathbb{C})$. -/
abbrev FormalField (d : ℕ) := PowerSeries (SmoothField d)

/-- Formal expansion parameter $\hbar = X$ inside `FormalField d`. -/
noncomputable def hbar (d : ℕ) : FormalField d :=
  PowerSeries.X

/-- Embed a classical `SmoothField d` as a constant ($\hbar^0$) formal field. -/
noncomputable def liftField {d : ℕ} (f : SmoothField d) : FormalField d :=
  PowerSeries.C f

/-- Coefficientwise lifting of a `ℂ`-linear operator on `A` to `PowerSeries A`. -/
noncomputable def derivSeries {A : Type*} [CommRing A] [Algebra ℂ A] (D : A →ₗ[ℂ] A) :
    PowerSeries A →ₗ[ℂ] PowerSeries A where
  toFun f := PowerSeries.mk fun n ↦ D (PowerSeries.coeff n f)
  map_add' f g := by refine PowerSeries.ext fun n ↦ ?_; simp
  map_smul' c f := by refine PowerSeries.ext fun n ↦ ?_; simp

/-- Time derivative $\partial_t$ acting coefficientwise on `FormalField d`. -/
noncomputable def dtFormal {d : ℕ} : FormalField d →ₗ[ℂ] FormalField d :=
  derivSeries dt

/-- Spatial derivative $\partial_i$ acting coefficientwise on `FormalField d`. -/
noncomputable def diFormal {d : ℕ} (i : Fin d) : FormalField d →ₗ[ℂ] FormalField d :=
  derivSeries (di i)

/-- Every coefficient of a formal field decays to `0` as `|t| → ∞` along with all
spacetime directional derivatives. -/
def IsTimeVanishingFormal {d : ℕ} (f : FormalField d) : Prop :=
  ∀ n : ℕ, (PowerSeries.coeff n f).IsTimeVanishing

/-- Every coefficient of a formal field decomposes into a time-independent smooth field plus
a time-vanishing field. -/
def IsAsymptoticallyStaticFormal {d : ℕ} (f : FormalField d) : Prop :=
  ∀ n : ℕ, (PowerSeries.coeff n f).IsAsymptoticallyStatic

/-- Predicate asserting that `f` is a formal total time derivative $\partial_t h$ of a
time-vanishing formal field `h`. -/
def IsDtTotalDeriv {d : ℕ} (f : FormalField d) : Prop :=
  ∃ h : FormalField d, f = dtFormal h ∧ IsTimeVanishingFormal h

/-- Action of a formal scalar series $p(X) \in \mathbb{C}\llbracket X \rrbracket$ on
`FormalField d` by substituting $X \mapsto \hbar \partial_t$. -/
noncomputable def evalDtSeries {d : ℕ} (p : PowerSeries ℂ) :
    FormalField d →ₗ[ℂ] FormalField d where
  toFun f := PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1),
      (PowerSeries.coeff k p) • ((dt ^ k) (PowerSeries.coeff (n - k) f))
  map_add' f g := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [PowerSeries.coeff_mk, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [PowerSeries.coeff_mk, RingHom.id_apply, PowerSeries.coeff_smul, map_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (smul_comm c (PowerSeries.coeff k p) ((dt ^ k) (PowerSeries.coeff (n - k) f))).symm

/-- Formal cosine series $\cos(X) = \cosh(i X) \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def cosSeries : PowerSeries ℂ :=
  PowerSeries.rescale Complex.I (PowerSeries.cosh ℂ)

/-- Formal sine series $\sin(X) = -i \sinh(i X) \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def sinSeries : PowerSeries ℂ :=
  (-Complex.I) • PowerSeries.rescale Complex.I (PowerSeries.sinh ℂ)

/-- Formal shifted sine series $\frac{\sin X}{X} \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def sinDivXSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) sinSeries

/-- Formal tangent series $\tan(X) = i \mathcal{B}_{\mathrm{resc}}(i X) \in
\mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def tanSeries : PowerSeries ℂ :=
  Complex.I • PowerSeries.rescale Complex.I (PowerSeries.rescaledBernoulli ℂ)

/-- Formal series
$X \cot(X) = i X + \mathrm{rescale}(2 i)(\mathrm{bernoulliPowerSeries}\;\mathbb{C}) \in
\mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def cotMulXSeries : PowerSeries ℂ :=
  Complex.I • PowerSeries.X + PowerSeries.rescale (2 * Complex.I) (bernoulliPowerSeries ℂ)

/-- Differential operator $\mathsf{C} = \cos\!\left(\frac{\hbar\beta\partial_t}{2}\right)$. -/
noncomputable def sfC {d : ℕ} (β : ℂ) : FormalField d →ₗ[ℂ] FormalField d :=
  evalDtSeries (PowerSeries.rescale (β / 2) cosSeries)

/-- Differential operator $\mathsf{S} = \sin\!\left(\frac{\hbar\beta\partial_t}{2}\right)$. -/
noncomputable def sfS {d : ℕ} (β : ℂ) : FormalField d →ₗ[ℂ] FormalField d :=
  evalDtSeries (PowerSeries.rescale (β / 2) sinSeries)

/-- Differential operator $\frac{1}{\hbar}\mathsf{S} =
\frac{\beta\partial_t}{2}\frac{\sin(\hbar\beta\partial_t/2)}{\hbar\beta\partial_t/2}$
defined without negative powers of $\hbar$, so `hbar d * sfSinDiv β f = sfS β f`. -/
noncomputable def sfSinDiv {d : ℕ} (β : ℂ) : FormalField d →ₗ[ℂ] FormalField d :=
  ((β / 2) • evalDtSeries (PowerSeries.rescale (β / 2) sinDivXSeries)).comp dtFormal

/-- Differential operator
$\mathsf{S}/\mathsf{C} = \tan\!\left(\frac{\hbar\beta\partial_t}{2}\right)$. -/
noncomputable def sfT {d : ℕ} (β : ℂ) : FormalField d →ₗ[ℂ] FormalField d :=
  evalDtSeries (PowerSeries.rescale (β / 2) tanSeries)

/-- Quantum fluctuation operator
$\mathfrak{D} = \frac{\hbar\beta\partial_t}{2}\cot\!\left(\frac{\hbar\beta\partial_t}{2}\right)$. -/
noncomputable def D_op {d : ℕ} (β : ℂ) : FormalField d →ₗ[ℂ] FormalField d :=
  evalDtSeries (PowerSeries.rescale (β / 2) cotMulXSeries)

end

public section

@[simp]
theorem coeff_hbar_zero {d : ℕ} : PowerSeries.coeff 0 (hbar d) = 0 := by
  simp [hbar]

@[simp]
theorem coeff_hbar_one {d : ℕ} : PowerSeries.coeff 1 (hbar d) = 1 := by
  simp [hbar]

/-- Definitional unfolding of `hbar`. -/
theorem hbar_def (d : ℕ) : hbar d = PowerSeries.X := rfl

/-- Definitional unfolding of `liftField`. -/
theorem liftField_def {d : ℕ} (f : SmoothField d) : liftField f = PowerSeries.C f := rfl

@[simp]
theorem coeff_liftField_zero {d : ℕ} (f : SmoothField d) :
    PowerSeries.coeff 0 (liftField f) = f := by
  simp [liftField]

@[simp]
theorem coeff_liftField_succ {d : ℕ} (f : SmoothField d) (n : ℕ) :
    PowerSeries.coeff (n + 1) (liftField f) = 0 := by
  simp [liftField]

@[simp]
theorem coeff_derivSeries {A : Type*} [CommRing A] [Algebra ℂ A] (D : A →ₗ[ℂ] A)
    (n : ℕ) (f : PowerSeries A) :
    PowerSeries.coeff n (derivSeries D f) = D (PowerSeries.coeff n f) := by
  simp [derivSeries]

theorem derivSeries_mul_of_derivation {A : Type*} [CommRing A] [Algebra ℂ A] (D : A →ₗ[ℂ] A)
    (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) (f g : PowerSeries A) :
    derivSeries D (f * g) = derivSeries D f * g + f * derivSeries D g := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_derivSeries, PowerSeries.coeff_mul, map_add, map_sum, hD]
  rw [Finset.sum_add_distrib]

/-- Definitional unfolding of `dtFormal`. -/
theorem dtFormal_def {d : ℕ} :
    (dtFormal : FormalField d →ₗ[ℂ] FormalField d) = derivSeries dt := rfl

@[simp]
theorem coeff_dtFormal {d : ℕ} (n : ℕ) (f : FormalField d) :
    PowerSeries.coeff n (dtFormal f) = dt (PowerSeries.coeff n f) := by
  simp [dtFormal]

@[simp]
theorem dtFormal_liftField {d : ℕ} (f : SmoothField d) :
    dtFormal (liftField f) = liftField (dt f) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m => simp

/-- Definitional unfolding of `diFormal`. -/
theorem diFormal_def {d : ℕ} (i : Fin d) :
    (diFormal i : FormalField d →ₗ[ℂ] FormalField d) = derivSeries (di i) := rfl

@[simp]
theorem coeff_diFormal {d : ℕ} (i : Fin d) (n : ℕ) (f : FormalField d) :
    PowerSeries.coeff n (diFormal i f) = di i (PowerSeries.coeff n f) := by
  simp [diFormal]

@[simp]
theorem diFormal_liftField {d : ℕ} (i : Fin d) (f : SmoothField d) :
    diFormal i (liftField f) = liftField (di i f) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m => simp

/-- Equivalence characterizing `IsDtTotalDeriv`. -/
theorem isDtTotalDeriv_iff {d : ℕ} (f : FormalField d) :
    IsDtTotalDeriv f ↔ ∃ h : FormalField d, f = dtFormal h ∧ IsTimeVanishingFormal h := Iff.rfl

theorem dtFormal_mul {d : ℕ} (f g : FormalField d) :
    dtFormal (f * g) = dtFormal f * g + f * dtFormal g :=
  derivSeries_mul_of_derivation dt dt_mul f g

theorem diFormal_mul {d : ℕ} (i : Fin d) (f g : FormalField d) :
    diFormal i (f * g) = diFormal i f * g + f * diFormal i g :=
  derivSeries_mul_of_derivation (di i) (di_mul i) f g

theorem dtFormal_diFormal {d : ℕ} (i : Fin d) (f : FormalField d) :
    dtFormal (diFormal i f) = diFormal i (dtFormal f) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp [dtFormal, diFormal, dt_di]

@[simp]
theorem dtFormal_one {d : ℕ} : dtFormal (1 : FormalField d) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [coeff_dtFormal, map_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_one, dt_one]
  | succ m =>
    rw [coeff_dtFormal, map_zero, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), map_zero]

@[simp]
theorem dtFormal_hbar {d : ℕ} : dtFormal (hbar d) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [dtFormal, coeff_derivSeries, hbar]
  by_cases hn : n = 1
  · subst hn; simp [dt_one]
  · simp [PowerSeries.coeff_X, hn]

theorem dtFormal_hbar_mul {d : ℕ} (f : FormalField d) :
    dtFormal (hbar d * f) = hbar d * dtFormal f := by
  rw [dtFormal_mul, dtFormal_hbar, zero_mul, zero_add]

theorem isTimeVanishing_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SmoothField d)
    (hf : ∀ i ∈ s, (f i).IsTimeVanishing) : (∑ i ∈ s, f i).IsTimeVanishing := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact isTimeVanishing_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isTimeVanishing_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isAsymptoticallyStatic_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SmoothField d)
    (hf : ∀ i ∈ s, (f i).IsAsymptoticallyStatic) : (∑ i ∈ s, f i).IsAsymptoticallyStatic := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact isAsymptoticallyStatic_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isAsymptoticallyStatic_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isAsymptoticallyStatic_dt_pow {d : ℕ} (k : ℕ) {u : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) : ((dt ^ k) u).IsAsymptoticallyStatic := by
  induction k with
  | zero => rw [pow_zero, one_apply_eq_self]; exact hu
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact isAsymptoticallyStatic_dt ih

theorem isAsymptoticallyStatic_dt_pow_isTimeVanishing {d : ℕ} {k : ℕ} (hk : 0 < k)
    {u : SmoothField d} (hu : u.IsAsymptoticallyStatic) : ((dt ^ k) u).IsTimeVanishing := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m =>
    rw [pow_succ', mul_apply_eq_comp]
    exact isAsymptoticallyStatic_dt_isTimeVanishing (isAsymptoticallyStatic_dt_pow m hu)

theorem isTimeVanishingFormal_mk {d : ℕ} {f : ℕ → SmoothField d}
    (hf : ∀ n : ℕ, (f n).IsTimeVanishing) : IsTimeVanishingFormal (PowerSeries.mk f) :=
  fun n ↦ by rw [PowerSeries.coeff_mk]; exact hf n

theorem isTimeVanishingFormal_zero {d : ℕ} : IsTimeVanishingFormal (0 : FormalField d) :=
  fun _ ↦ by rw [map_zero]; exact isTimeVanishing_zero

theorem isTimeVanishingFormal_add {d : ℕ} {f g : FormalField d}
    (hf : IsTimeVanishingFormal f) (hg : IsTimeVanishingFormal g) :
    IsTimeVanishingFormal (f + g) := fun n ↦ by
  rw [map_add]; exact isTimeVanishing_add (hf n) (hg n)

theorem isTimeVanishingFormal_neg {d : ℕ} {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (-f) := fun n ↦ by
  rw [map_neg]; exact isTimeVanishing_neg (hf n)

theorem isTimeVanishingFormal_sub {d : ℕ} {f g : FormalField d}
    (hf : IsTimeVanishingFormal f) (hg : IsTimeVanishingFormal g) :
    IsTimeVanishingFormal (f - g) := fun n ↦ by
  rw [map_sub]; exact isTimeVanishing_sub (hf n) (hg n)

theorem isTimeVanishingFormal_smul {d : ℕ} (c : ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (c • f) := fun n ↦ by
  rw [PowerSeries.coeff_smul]; exact isTimeVanishing_smul c (hf n)

theorem isTimeVanishingFormal_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FormalField d)
    (hf : ∀ i ∈ s, IsTimeVanishingFormal (f i)) : IsTimeVanishingFormal (∑ i ∈ s, f i) :=
  fun n ↦ by
    rw [map_sum]
    exact isTimeVanishing_sum s (fun i ↦ PowerSeries.coeff n (f i)) fun i hi ↦ hf i hi n

theorem isTimeVanishingFormal_mul {d : ℕ} {f g : FormalField d}
    (hf : IsTimeVanishingFormal f) (hg : IsTimeVanishingFormal g) :
    IsTimeVanishingFormal (f * g) := fun n ↦ by
  rw [PowerSeries.coeff_mul]
  exact isTimeVanishing_sum _ _ fun kl _ ↦ isTimeVanishing_mul (hf kl.1) (hg kl.2)

theorem isTimeVanishingFormal_pow_succ {d : ℕ} (n : ℕ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (f ^ (n + 1)) := by
  induction n with
  | zero => rw [zero_add, pow_one]; exact hf
  | succ n ih => rw [pow_succ]; exact isTimeVanishingFormal_mul ih hf

theorem isTimeVanishingFormal_hbar_mul {d : ℕ} {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (hbar d * f) := fun n ↦ by
  cases n with
  | zero => rw [hbar_def, PowerSeries.coeff_zero_X_mul]; exact isTimeVanishing_zero
  | succ m => rw [hbar_def, PowerSeries.coeff_succ_X_mul]; exact hf m

theorem isTimeVanishingFormal_dtFormal {d : ℕ} {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (dtFormal f) := fun n ↦ by
  rw [coeff_dtFormal]; exact isTimeVanishing_dt (hf n)

theorem isTimeVanishingFormal_diFormal {d : ℕ} (i : Fin d) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (diFormal i f) := fun n ↦ by
  rw [coeff_diFormal]; exact isTimeVanishing_di i (hf n)

theorem isTimeVanishingFormal_liftField {d : ℕ} {f : SmoothField d}
    (hf : f.IsTimeVanishing) : IsTimeVanishingFormal (liftField f) := fun n ↦ by
  cases n with
  | zero => rw [coeff_liftField_zero]; exact hf
  | succ m => rw [coeff_liftField_succ]; exact isTimeVanishing_zero

theorem isAsymptoticallyStaticFormal_mk {d : ℕ} {f : ℕ → SmoothField d}
    (hf : ∀ n : ℕ, (f n).IsAsymptoticallyStatic) :
    IsAsymptoticallyStaticFormal (PowerSeries.mk f) := fun n ↦ by
  rw [PowerSeries.coeff_mk]; exact hf n

theorem isAsymptoticallyStaticFormal_of_isTimeVanishing {d : ℕ} {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsAsymptoticallyStaticFormal f := fun n ↦
  isAsymptoticallyStatic_of_isTimeVanishing (hf n)

theorem isAsymptoticallyStaticFormal_of_dtFormal_eq_zero {d : ℕ} {c : FormalField d}
    (hc : dtFormal c = 0) : IsAsymptoticallyStaticFormal c := fun n ↦
  isAsymptoticallyStatic_of_dt_eq_zero <| by
    have hn := congrArg (PowerSeries.coeff n) hc
    rw [coeff_dtFormal, map_zero] at hn
    exact hn

theorem isAsymptoticallyStaticFormal_zero {d : ℕ} :
    IsAsymptoticallyStaticFormal (0 : FormalField d) :=
  isAsymptoticallyStaticFormal_of_dtFormal_eq_zero (map_zero dtFormal)

theorem isAsymptoticallyStaticFormal_one {d : ℕ} :
    IsAsymptoticallyStaticFormal (1 : FormalField d) :=
  isAsymptoticallyStaticFormal_of_dtFormal_eq_zero dtFormal_one

theorem isAsymptoticallyStaticFormal_hbar {d : ℕ} :
    IsAsymptoticallyStaticFormal (hbar d) :=
  isAsymptoticallyStaticFormal_of_dtFormal_eq_zero dtFormal_hbar

theorem isAsymptoticallyStaticFormal_add {d : ℕ} {f g : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsAsymptoticallyStaticFormal (f + g) := fun n ↦ by
  rw [map_add]; exact isAsymptoticallyStatic_add (hf n) (hg n)

theorem isAsymptoticallyStaticFormal_neg {d : ℕ} {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (-f) := fun n ↦ by
  rw [map_neg]; exact isAsymptoticallyStatic_neg (hf n)

theorem isAsymptoticallyStaticFormal_sub {d : ℕ} {f g : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsAsymptoticallyStaticFormal (f - g) := fun n ↦ by
  rw [map_sub]; exact isAsymptoticallyStatic_sub (hf n) (hg n)

theorem isAsymptoticallyStaticFormal_smul {d : ℕ} (c : ℂ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (c • f) := fun n ↦ by
  rw [PowerSeries.coeff_smul]; exact isAsymptoticallyStatic_smul c (hf n)

theorem isAsymptoticallyStaticFormal_algebraMap {d : ℕ} (a : ℂ) :
    IsAsymptoticallyStaticFormal (algebraMap ℂ (FormalField d) a) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact isAsymptoticallyStaticFormal_smul a isAsymptoticallyStaticFormal_one

theorem isAsymptoticallyStaticFormal_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → FormalField d) (hf : ∀ i ∈ s, IsAsymptoticallyStaticFormal (f i)) :
    IsAsymptoticallyStaticFormal (∑ i ∈ s, f i) := fun n ↦ by
  rw [map_sum]
  exact isAsymptoticallyStatic_sum s (fun i ↦ PowerSeries.coeff n (f i)) fun i hi ↦ hf i hi n

theorem isAsymptoticallyStaticFormal_mul {d : ℕ} {f g : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsAsymptoticallyStaticFormal (f * g) := fun n ↦ by
  rw [PowerSeries.coeff_mul]
  exact isAsymptoticallyStatic_sum _ _ fun kl _ ↦ isAsymptoticallyStatic_mul (hf kl.1) (hg kl.2)

theorem isAsymptoticallyStaticFormal_pow {d : ℕ} (n : ℕ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isAsymptoticallyStaticFormal_one
  | succ n ih => rw [pow_succ]; exact isAsymptoticallyStaticFormal_mul ih hf

theorem isAsymptoticallyStaticFormal_hbar_mul {d : ℕ} {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (hbar d * f) :=
  isAsymptoticallyStaticFormal_mul isAsymptoticallyStaticFormal_hbar hf

theorem isAsymptoticallyStaticFormal_diFormal {d : ℕ} (i : Fin d) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (diFormal i f) :=
  fun n ↦ by rw [coeff_diFormal]; exact isAsymptoticallyStatic_di i (hf n)

theorem isAsymptoticallyStaticFormal_liftField {d : ℕ} {f : SmoothField d}
    (hf : f.IsAsymptoticallyStatic) : IsAsymptoticallyStaticFormal (liftField f) := fun n ↦ by
  cases n with
  | zero => rw [coeff_liftField_zero]; exact hf
  | succ m => rw [coeff_liftField_succ]; exact isAsymptoticallyStatic_zero

theorem isAsymptoticallyStaticFormal_dtFormal_isTimeVanishing {d : ℕ} {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsTimeVanishingFormal (dtFormal f) := fun n ↦ by
  rw [coeff_dtFormal]; exact isAsymptoticallyStatic_dt_isTimeVanishing (hf n)

theorem isTimeVanishingFormal_dtFormal_of_isAsymptoticallyStatic {d : ℕ} {h : FormalField d}
    (hh : IsAsymptoticallyStaticFormal h) : IsTimeVanishingFormal (dtFormal h) :=
  isAsymptoticallyStaticFormal_dtFormal_isTimeVanishing hh

theorem isAsymptoticallyStaticFormal_dtFormal {d : ℕ} {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (dtFormal f) :=
  isAsymptoticallyStaticFormal_of_isTimeVanishing
    (isAsymptoticallyStaticFormal_dtFormal_isTimeVanishing hf)

theorem isAsymptoticallyStaticFormal_mul_isTimeVanishing {d : ℕ} {f g : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsTimeVanishingFormal g) :
    IsTimeVanishingFormal (f * g) := fun n ↦ by
  rw [PowerSeries.coeff_mul]
  exact isTimeVanishing_sum _ _ fun kl _ ↦
    isAsymptoticallyStatic_mul_isTimeVanishing (hf kl.1) (hg kl.2)

theorem isAsymptoticallyStaticFormal_isTimeVanishing_mul {d : ℕ} {f g : FormalField d}
    (hf : IsTimeVanishingFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsTimeVanishingFormal (f * g) := by
  rw [mul_comm]; exact isAsymptoticallyStaticFormal_mul_isTimeVanishing hg hf

theorem isDtTotalDeriv_zero {d : ℕ} : IsDtTotalDeriv (0 : FormalField d) :=
  ⟨0, (map_zero dtFormal).symm, isTimeVanishingFormal_zero⟩

theorem isDtTotalDeriv_add {d : ℕ} {f g : FormalField d}
    (hf : IsDtTotalDeriv f) (hg : IsDtTotalDeriv g) : IsDtTotalDeriv (f + g) := by
  rcases hf with ⟨u, rfl, hu⟩
  rcases hg with ⟨v, rfl, hv⟩
  exact ⟨u + v, (map_add dtFormal u v).symm, isTimeVanishingFormal_add hu hv⟩

theorem isDtTotalDeriv_smul {d : ℕ} (c : ℂ) {f : FormalField d} (hf : IsDtTotalDeriv f) :
    IsDtTotalDeriv (c • f) := by
  rcases hf with ⟨u, rfl, hu⟩
  exact ⟨c • u, (map_smul dtFormal c u).symm, isTimeVanishingFormal_smul c hu⟩

theorem isDtTotalDeriv_neg {d : ℕ} {f : FormalField d} (hf : IsDtTotalDeriv f) :
    IsDtTotalDeriv (-f) := by
  rcases hf with ⟨u, rfl, hu⟩
  exact ⟨-u, (map_neg dtFormal u).symm, isTimeVanishingFormal_neg hu⟩

theorem isDtTotalDeriv_sub {d : ℕ} {f g : FormalField d}
    (hf : IsDtTotalDeriv f) (hg : IsDtTotalDeriv g) : IsDtTotalDeriv (f - g) := by
  rcases hf with ⟨u, rfl, hu⟩
  rcases hg with ⟨v, rfl, hv⟩
  exact ⟨u - v, (map_sub dtFormal u v).symm, isTimeVanishingFormal_sub hu hv⟩

theorem isDtTotalDeriv_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FormalField d)
    (hf : ∀ i ∈ s, IsDtTotalDeriv (f i)) : IsDtTotalDeriv (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact isDtTotalDeriv_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isDtTotalDeriv_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isDtTotalDeriv_dtFormal_of_isTimeVanishing {d : ℕ} {h : FormalField d}
    (hh : IsTimeVanishingFormal h) : IsDtTotalDeriv (dtFormal h) :=
  ⟨h, rfl, hh⟩

theorem isDtTotalDeriv_dtFormal_of_isAsymptoticallyStatic {d : ℕ} {h : FormalField d}
    (hh : IsAsymptoticallyStaticFormal h) : IsDtTotalDeriv (dtFormal h) := by
  let c : FormalField d := PowerSeries.mk fun n ↦ Classical.choose (hh n)
  have hdt_c : dtFormal c = 0 := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_dtFormal, PowerSeries.coeff_mk, map_zero]
    exact (Classical.choose_spec (hh n)).1
  have hvan : IsTimeVanishingFormal (h - c) := fun n ↦ by
    rw [map_sub, PowerSeries.coeff_mk]
    exact (Classical.choose_spec (hh n)).2
  exact ⟨h - c, by rw [map_sub, hdt_c, sub_zero], hvan⟩

theorem isTimeVanishingFormal_of_isDtTotalDeriv {d : ℕ} {f : FormalField d}
    (hf : IsDtTotalDeriv f) : IsTimeVanishingFormal f := by
  rcases hf with ⟨h, rfl, hh⟩
  exact isTimeVanishingFormal_dtFormal hh

theorem isAsymptoticallyStaticFormal_of_isDtTotalDeriv {d : ℕ} {f : FormalField d}
    (hf : IsDtTotalDeriv f) : IsAsymptoticallyStaticFormal f :=
  isAsymptoticallyStaticFormal_of_isTimeVanishing (isTimeVanishingFormal_of_isDtTotalDeriv hf)

theorem not_isDtTotalDeriv_one {d : ℕ} : ¬ IsDtTotalDeriv (1 : FormalField d) := by
  rintro ⟨h, heq, hh⟩
  have h0 := congrArg (PowerSeries.coeff 0) heq
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dtFormal] at h0
  exact dt_ne_one_of_isTimeVanishing (hh 0) h0.symm

theorem not_isDtTotalDeriv_liftField_gaussian {d : ℕ} :
    ¬ IsDtTotalDeriv (liftField (gaussianTime d)) := by
  rintro ⟨h, heq, hh⟩
  have h0 := congrArg (PowerSeries.coeff 0) heq
  rw [coeff_liftField_zero, coeff_dtFormal] at h0
  exact dt_ne_gaussianTime_of_isTimeVanishing (hh 0) h0.symm

@[simp]
theorem coeff_evalDtSeries {d : ℕ} (p : PowerSeries ℂ) (f : FormalField d) (n : ℕ) :
    PowerSeries.coeff n (evalDtSeries p f) =
      ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff k p) • ((dt ^ k) (PowerSeries.coeff (n - k) f)) := by
  simp [evalDtSeries]

theorem evalDtSeries_one {d : ℕ} (f : FormalField d) :
    evalDtSeries (1 : PowerSeries ℂ) f = f := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_evalDtSeries, Finset.sum_eq_single 0]
  · simp [one_apply_eq_self]
  · intro k _ hk
    simp [PowerSeries.coeff_one, hk]
  · intro h0
    simp at h0

theorem evalDtSeries_C {d : ℕ} (c : ℂ) (f : FormalField d) :
    evalDtSeries (PowerSeries.C c) f = c • f := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_evalDtSeries, PowerSeries.coeff_smul, Finset.sum_eq_single 0]
  · simp [one_apply_eq_self]
  · intro k _ hk
    simp [PowerSeries.coeff_C, hk]
  · intro h0
    simp at h0

theorem evalDtSeries_add {d : ℕ} (p q : PowerSeries ℂ) (f : FormalField d) :
    evalDtSeries (p + q) f = evalDtSeries p f + evalDtSeries q f := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_evalDtSeries, map_add, add_smul, Finset.sum_add_distrib]

theorem evalDtSeries_smul {d : ℕ} (c : ℂ) (p : PowerSeries ℂ) (f : FormalField d) :
    evalDtSeries (c • p) f = c • evalDtSeries p f := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_evalDtSeries, PowerSeries.coeff_smul, smul_eq_mul, smul_smul, Finset.smul_sum]

theorem evalDtSeries_neg {d : ℕ} (p : PowerSeries ℂ) (f : FormalField d) :
    evalDtSeries (-p) f = -evalDtSeries p f := by
  rw [show -p = (-1 : ℂ) • p from (neg_one_smul ℂ p).symm, evalDtSeries_smul, neg_one_smul]

theorem evalDtSeries_sub {d : ℕ} (p q : PowerSeries ℂ) (f : FormalField d) :
    evalDtSeries (p - q) f = evalDtSeries p f - evalDtSeries q f := by
  rw [sub_eq_add_neg, evalDtSeries_add, evalDtSeries_neg, sub_eq_add_neg]

theorem evalDtSeries_X {d : ℕ} (f : FormalField d) :
    evalDtSeries PowerSeries.X f = hbar d * dtFormal f := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_evalDtSeries]
  cases n with
  | zero => simp [hbar, dtFormal]
  | succ m =>
    rw [hbar, PowerSeries.coeff_succ_X_mul, dtFormal, coeff_derivSeries, Finset.sum_eq_single 1]
    · simp [pow_one]
    · intro k _ hk
      simp [PowerSeries.coeff_X, hk]
    · intro h1
      exact absurd (Finset.mem_range.mpr (by omega)) h1

private theorem dt_pow_add_apply {d : ℕ} (a b : ℕ) (x : SmoothField d) :
    (dt ^ (a + b)) x = (dt ^ a) ((dt ^ b) x) := by
  rw [pow_add, mul_apply_eq_comp]

theorem evalDtSeries_mul {d : ℕ} (p q : PowerSeries ℂ) (f : FormalField d) :
    evalDtSeries (p * q) f = evalDtSeries p (evalDtSeries q f) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_evalDtSeries]
  have hsum1 :
      ∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k (p * q)) • ((dt ^ k) (PowerSeries.coeff (n - k) f)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ a ∈ Finset.range (k + 1),
            (PowerSeries.coeff a p * PowerSeries.coeff (k - a) q) •
              ((dt ^ (a + (k - a))) (PowerSeries.coeff (n - (a + (k - a))) f)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Nat.add_sub_of_le hak]
  have hsum2 :
      ∑ a ∈ Finset.range (n + 1),
          (PowerSeries.coeff a p) •
            ((dt ^ a) (∑ b ∈ Finset.range (n - a + 1),
              (PowerSeries.coeff b q) • ((dt ^ b) (PowerSeries.coeff (n - a - b) f)))) =
        ∑ a ∈ Finset.range (n + 1),
          ∑ b ∈ Finset.range (n - a + 1),
            (PowerSeries.coeff a p * PowerSeries.coeff b q) •
              ((dt ^ (a + b)) (PowerSeries.coeff (n - (a + b)) f)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_smul, dt_pow_add_apply, Nat.sub_sub]
  rw [hsum1, hsum2]
  let g : ℕ × ℕ → SmoothField d := fun ab ↦
    (PowerSeries.coeff ab.1 p * PowerSeries.coeff ab.2 q) •
      ((dt ^ (ab.1 + ab.2)) (PowerSeries.coeff (n - (ab.1 + ab.2)) f))
  have hsigma1 :
      (∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), g (a, k - a)) =
        ∑ p ∈ Finset.sigma (Finset.range (n + 1)) (fun k ↦ Finset.range (k + 1)),
          g (p.2, p.1 - p.2) := by
    rw [Finset.sum_sigma']
  have hsigma2 :
      (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1), g (a, b)) =
        ∑ p ∈ Finset.sigma (Finset.range (n + 1)) (fun a ↦ Finset.range (n - a + 1)),
          g (p.1, p.2) := by
    rw [Finset.sum_sigma']
  change (∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), g (a, k - a)) =
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1), g (a, b)
  rw [hsigma1, hsigma2]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨k, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨a, b⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · intro ⟨k, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine Sigma.ext ?_ (heq_of_eq rfl)
    dsimp only
    omega
  · intro ⟨a, b⟩ _
    refine Sigma.ext rfl (heq_of_eq ?_)
    dsimp only
    omega
  · intro ⟨k, a⟩ _
    rfl

private theorem dt_pow_succ_apply {d : ℕ} (k : ℕ) (x : SmoothField d) :
    (dt ^ (k + 1)) x = dt ((dt ^ k) x) := by
  rw [pow_succ']
  rfl

private theorem dt_pow_dt_comm {d : ℕ} (k : ℕ) (x : SmoothField d) :
    (dt ^ k) (dt x) = dt ((dt ^ k) x) := by
  induction k with
  | zero => simp [one_apply_eq_self]
  | succ k ih => rw [dt_pow_succ_apply, ih, dt_pow_succ_apply]

theorem evalDtSeries_comm_dtFormal {d : ℕ} (p : PowerSeries ℂ) (f : FormalField d) :
    evalDtSeries p (dtFormal f) = dtFormal (evalDtSeries p f) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_evalDtSeries, coeff_derivSeries, dtFormal, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact dt_pow_dt_comm k (PowerSeries.coeff (n - k) f)

theorem evalDtSeries_hbar_mul_comm {d : ℕ} (p : PowerSeries ℂ) (f : FormalField d) :
    evalDtSeries p (hbar d * f) = hbar d * evalDtSeries p f := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [hbar]
  | succ m =>
    rw [hbar, PowerSeries.coeff_succ_X_mul, coeff_evalDtSeries, coeff_evalDtSeries,
      Finset.sum_range_succ, Nat.sub_self]
    have hm :
        PowerSeries.coeff (m + 1) p •
          ((dt ^ (m + 1)) (PowerSeries.coeff 0 (PowerSeries.X * f))) = 0 := by
      simp
    rw [hm, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < m + 1 := Finset.mem_range.mp hk
    rw [show m + 1 - k = (m - k) + 1 by omega, PowerSeries.coeff_succ_X_mul]

theorem isTimeVanishingFormal_evalDtSeries {d : ℕ} (p : PowerSeries ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (evalDtSeries p f) := fun n ↦ by
  rw [coeff_evalDtSeries]
  exact isTimeVanishing_sum _ _ fun k _ ↦
    isTimeVanishing_smul _ (isTimeVanishing_dt_pow k (hf (n - k)))

theorem isAsymptoticallyStaticFormal_evalDtSeries {d : ℕ} (p : PowerSeries ℂ)
    {f : FormalField d} (hf : IsAsymptoticallyStaticFormal f) :
    IsAsymptoticallyStaticFormal (evalDtSeries p f) := fun n ↦ by
  rw [coeff_evalDtSeries]
  exact isAsymptoticallyStatic_sum _ _ fun k _ ↦
    isAsymptoticallyStatic_smul _ (isAsymptoticallyStatic_dt_pow k (hf (n - k)))

theorem isTimeVanishingFormal_evalDtSeries_X {d : ℕ} {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) :
    IsTimeVanishingFormal (evalDtSeries PowerSeries.X f) := by
  rw [evalDtSeries_X]
  exact isTimeVanishingFormal_hbar_mul (isTimeVanishingFormal_dtFormal_of_isAsymptoticallyStatic hf)

theorem isAsymptoticallyStaticFormal_evalDtSeries_X {d : ℕ} {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) :
    IsAsymptoticallyStaticFormal (evalDtSeries PowerSeries.X f) :=
  isAsymptoticallyStaticFormal_of_isTimeVanishing (isTimeVanishingFormal_evalDtSeries_X hf)

theorem evalDtSeries_X_mul_isDtTotalDeriv {d : ℕ} (p : PowerSeries ℂ) (f : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) :
    IsDtTotalDeriv (evalDtSeries (PowerSeries.X * p) f) := by
  rw [evalDtSeries_mul, evalDtSeries_X, ← dtFormal_hbar_mul]
  exact isDtTotalDeriv_dtFormal_of_isAsymptoticallyStatic
    (isAsymptoticallyStaticFormal_hbar_mul (isAsymptoticallyStaticFormal_evalDtSeries p hf))

/-- If `constantCoeff p = 0` and `f` is asymptotically static, then `evalDtSeries p f` is a total
time derivative of a time-vanishing formal field. -/
theorem evalDtSeries_isDtTotalDeriv_of_constantCoeff_zero {d : ℕ} {p : PowerSeries ℂ}
    (hp : PowerSeries.constantCoeff p = 0) (f : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) :
    IsDtTotalDeriv (evalDtSeries p f) := by
  let q : PowerSeries ℂ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) p
  have hq : p = PowerSeries.X * q := by
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => simp [hp]
    | succ m => simp [q]
  rw [hq]
  exact evalDtSeries_X_mul_isDtTotalDeriv q f hf

/-- Key exponential homomorphism property:
$\exp(a\hbar\partial_t)(fg) = (\exp(a\hbar\partial_t)f)(\exp(a\hbar\partial_t)g)$. -/
theorem evalDtSeries_exp_mul {d : ℕ} (a : ℂ) (f g : FormalField d) :
    evalDtSeries (PowerSeries.rescale a (PowerSeries.exp ℂ)) (f * g) =
      evalDtSeries (PowerSeries.rescale a (PowerSeries.exp ℂ)) f *
        evalDtSeries (PowerSeries.rescale a (PowerSeries.exp ℂ)) g := by
  refine PowerSeries.ext fun n ↦ ?_
  let E := PowerSeries.rescale a (PowerSeries.exp ℂ)
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k E = a ^ k / (k ! : ℂ) := fun k ↦ by
    simp [E, PowerSeries.coeff_exp, div_eq_mul_inv, mul_comm]
  rw [coeff_evalDtSeries]
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k E) • ((dt ^ k) (PowerSeries.coeff (n - k) (f * g))) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (n - k + 1),
            ∑ j ∈ Finset.range (k + 1),
              (a ^ k / (k ! : ℂ) * (Nat.choose k j : ℂ)) •
                (((dt ^ j) (PowerSeries.coeff i f)) *
                  ((dt ^ (k - j)) (PowerSeries.coeff (n - k - i) g))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dt_pow_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, hcoeff k]
  have hR :
      PowerSeries.coeff n (evalDtSeries E f * evalDtSeries E g) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (m + 1),
            ∑ p ∈ Finset.range (n - m + 1),
              (a ^ j / (j ! : ℂ) * (a ^ p / (p ! : ℂ))) •
                (((dt ^ j) (PowerSeries.coeff (m - j) f)) *
                  ((dt ^ p) (PowerSeries.coeff (n - m - p) g))) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_evalDtSeries, coeff_evalDtSeries, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hcoeff j, hcoeff p]
  rw [hL, hR]
  let term : ℕ × ℕ × ℕ × ℕ → SmoothField d := fun ⟨i, r, j, p⟩ ↦
    (a ^ j / (j ! : ℂ) * (a ^ p / (p ! : ℂ))) •
      (((dt ^ j) (PowerSeries.coeff i f)) * ((dt ^ p) (PowerSeries.coeff r g)))
  have hcoeff_eq : ∀ j p : ℕ,
      a ^ (j + p) / ((j + p)! : ℂ) * ((Nat.choose (j + p) j : ℂ)) =
        a ^ j / (j ! : ℂ) * (a ^ p / (p ! : ℂ)) := fun j p ↦ by
    have hch0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j p)
    rw [Nat.add_sub_cancel_left] at hch0
    have hch : (Nat.choose (j + p) j : ℂ) * (j ! : ℂ) * (p ! : ℂ) = ((j + p)! : ℂ) := by
      exact_mod_cast hch0
    have hj : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hp : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hjp : ((j + p)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + p))
    rw [pow_add]
    field_simp
    linear_combination (a ^ j * a ^ p) * hch
  let S₁ := Finset.sigma (Finset.range (n + 1)) (fun k ↦
    Finset.sigma (Finset.range (n - k + 1)) fun _ ↦ Finset.range (k + 1))
  let S₂ := Finset.sigma (Finset.range (n + 1)) (fun m ↦
    Finset.sigma (Finset.range (m + 1)) fun _ ↦ Finset.range (n - m + 1))
  have hL' :
      (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1),
          ∑ j ∈ Finset.range (k + 1),
            (a ^ k / (k ! : ℂ) * (Nat.choose k j : ℂ)) •
              (((dt ^ j) (PowerSeries.coeff i f)) *
                ((dt ^ (k - j)) (PowerSeries.coeff (n - k - i) g)))) =
        ∑ x ∈ S₁, term (x.2.1, n - x.1 - x.2.1, x.2.2, x.1 - x.2.2) := by
    calc (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1),
            ∑ j ∈ Finset.range (k + 1),
              (a ^ k / (k ! : ℂ) * (Nat.choose k j : ℂ)) •
                (((dt ^ j) (PowerSeries.coeff i f)) *
                  ((dt ^ (k - j)) (PowerSeries.coeff (n - k - i) g))))
        = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1),
            ∑ j ∈ Finset.range (k + 1), term (i, n - k - i, j, k - j) := by
          refine Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          dsimp only [term]
          rw [← hcoeff_eq j (k - j), Nat.add_sub_of_le hjk]
      _ = ∑ k ∈ Finset.range (n + 1),
            ∑ ij ∈ Finset.sigma (Finset.range (n - k + 1)) (fun _ ↦ Finset.range (k + 1)),
              term (ij.1, n - k - ij.1, ij.2, k - ij.2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_sigma']
      _ = ∑ x ∈ S₁, term (x.2.1, n - x.1 - x.2.1, x.2.2, x.1 - x.2.2) := by
          rw [Finset.sum_sigma']
  have hR'' :
      (∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          ∑ p ∈ Finset.range (n - m + 1),
            (a ^ j / (j ! : ℂ) * (a ^ p / (p ! : ℂ))) •
              (((dt ^ j) (PowerSeries.coeff (m - j) f)) *
                ((dt ^ p) (PowerSeries.coeff (n - m - p) g)))) =
        ∑ y ∈ S₂, term (y.1 - y.2.1, n - y.1 - y.2.2, y.2.1, y.2.2) := by
    calc (∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
            ∑ p ∈ Finset.range (n - m + 1),
              (a ^ j / (j ! : ℂ) * (a ^ p / (p ! : ℂ))) •
                (((dt ^ j) (PowerSeries.coeff (m - j) f)) *
                  ((dt ^ p) (PowerSeries.coeff (n - m - p) g))))
        = ∑ m ∈ Finset.range (n + 1),
            ∑ jp ∈ Finset.sigma (Finset.range (m + 1)) (fun _ ↦ Finset.range (n - m + 1)),
              term (m - jp.1, n - m - jp.2, jp.1, jp.2) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_sigma']
      _ = ∑ y ∈ S₂, term (y.1 - y.2.1, n - y.1 - y.2.2, y.2.1, y.2.2) := by
          rw [Finset.sum_sigma']
  rw [hL', hR'']
  refine Finset.sum_bij' (fun x _ ↦ ⟨x.2.1 + x.2.2, ⟨x.2.2, x.1 - x.2.2⟩⟩)
    (fun y _ ↦ ⟨y.2.1 + y.2.2, ⟨y.1 - y.2.1, y.2.1⟩⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨k, ⟨i, j⟩⟩ hx
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · intro ⟨m, ⟨j, p⟩⟩ hy
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range] at hy ⊢
    omega
  · intro ⟨k, ⟨i, j⟩⟩ hx
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hx
    refine Sigma.ext (by dsimp only; omega) (heq_of_eq (Sigma.ext (by dsimp only; omega)
      (heq_of_eq rfl)))
  · intro ⟨m, ⟨j, p⟩⟩ hy
    simp only [S₂, Finset.mem_sigma, Finset.mem_range] at hy
    refine Sigma.ext (by dsimp only; omega) (heq_of_eq (Sigma.ext rfl (heq_of_eq (by
      dsimp only; omega))))
  · intro ⟨k, ⟨i, j⟩⟩ hx
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hx
    dsimp only
    have h1 : n - (i + j) - (k - j) = n - k - i := by omega
    have h2 : i + j - j = i := by omega
    rw [h1, h2]

/-! ### Universal series identities (`cosSeries`, `sinSeries`, `tanSeries`, `cotMulXSeries`) -/

private theorem cosSeries_eq_exp :
    cosSeries =
      ((1 / 2 : ℂ)) • (PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [cosSeries, PowerSeries.cosh_def, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_smul]
  simp only [map_add, PowerSeries.coeff_exp, PowerSeries.evalNegHom,
    PowerSeries.coeff_rescale, smul_eq_mul]
  have h1 : (algebraMap ℚ ℂ) (1 / 2 : ℚ) = (1 / 2 : ℂ) := by
    norm_num
  rw [h1]
  have hpow : Complex.I ^ n * (-1 : ℂ) ^ n = (-Complex.I) ^ n := by
    rw [← mul_pow]
    ring_nf
  linear_combination ((1 / 2 : ℂ) * (algebraMap ℚ ℂ) (1 / (n ! : ℚ))) * hpow

private theorem sinSeries_eq_exp :
    sinSeries =
      (-Complex.I / 2) • (PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sinSeries, PowerSeries.sinh_def, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_smul]
  simp only [map_sub, PowerSeries.coeff_exp, PowerSeries.evalNegHom,
    PowerSeries.coeff_rescale, smul_eq_mul]
  have h1 : (algebraMap ℚ ℂ) (1 / 2 : ℚ) = (1 / 2 : ℂ) := by
    norm_num
  rw [h1]
  have hpow : Complex.I ^ n * (-1 : ℂ) ^ n = (-Complex.I) ^ n := by
    rw [← mul_pow]
    ring_nf
  linear_combination ((-Complex.I / 2 : ℂ) * (algebraMap ℚ ℂ) (1 / (n ! : ℚ))) * hpow

theorem cosSeries_sq_add_sinSeries_sq : cosSeries ^ 2 + sinSeries ^ 2 = 1 := by
  rw [cosSeries_eq_exp, sinSeries_eq_exp]
  set E₁ := PowerSeries.rescale Complex.I (PowerSeries.exp ℂ)
  set E₂ := PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)
  have hunit : E₁ * E₂ = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero]
    simp [PowerSeries.constantCoeff_exp]
  have hpow : ((1 / 2 : ℂ) • (E₁ + E₂)) ^ 2 + ((-Complex.I / 2) • (E₁ - E₂)) ^ 2 =
      ((1 / 4 : ℂ) • (E₁ ^ 2 + 2 • (E₁ * E₂) + E₂ ^ 2)) -
        ((1 / 4 : ℂ) • (E₁ ^ 2 - 2 • (E₁ * E₂) + E₂ ^ 2)) := by
    rw [smul_pow, smul_pow]
    have hi : (-Complex.I / 2) ^ 2 = -(1 / 4 : ℂ) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hi, neg_smul, ← sub_eq_add_neg, show (1 / 2 : ℂ) ^ 2 = 1 / 4 by norm_num]
    congr 1 <;> ring_nf
  rw [hpow, hunit]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [← smul_sub]
  have hsub : (E₁ ^ 2 + 2 * 1 + E₂ ^ 2) - (E₁ ^ 2 - 2 * 1 + E₂ ^ 2) =
      (4 : ℂ) • (1 : PowerSeries ℂ) := by
    rw [Algebra.smul_def, map_ofNat]
    ring
  rw [hsub, smul_smul]
  norm_num

theorem cosSeries_mul_tanSeries : cosSeries * tanSeries = sinSeries := by
  rw [cosSeries, tanSeries, sinSeries, mul_smul_comm]
  have h := congrArg (PowerSeries.rescale Complex.I) (PowerSeries.cosh_mul_rescaledBernoulli ℂ)
  rw [map_mul, map_neg] at h
  rw [h, smul_neg, ← neg_smul]

theorem X_mul_sinDivXSeries : PowerSeries.X * sinDivXSeries = sinSeries := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sinSeries, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      pow_zero, one_mul, show (0 : ℕ) = 2 * 0 from rfl, PowerSeries.coeff_sinh_two_mul,
      smul_zero]
  | succ m => simp [sinDivXSeries]

theorem coeff_sinDivXSeries_odd (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) sinDivXSeries = 0 := by
  rw [sinDivXSeries, PowerSeries.coeff_mk, sinSeries, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
    PowerSeries.coeff_sinh_two_mul]
  simp

theorem cotMulXSeries_mul_sinSeries : cotMulXSeries * sinSeries = PowerSeries.X * cosSeries := by
  set E₁ := PowerSeries.rescale Complex.I (PowerSeries.exp ℂ)
  set E₂ := PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)
  set E2 := PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ)
  have hunit : E₁ * E₂ = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero]
    simp [PowerSeries.constantCoeff_exp]
  have hE2 : E2 = E₁ ^ 2 := by
    rw [sq, PowerSeries.exp_mul_exp_eq_exp_add, ← two_mul]
  have hb : PowerSeries.rescale (2 * Complex.I) (bernoulliPowerSeries ℂ) * (E2 - 1) =
      (2 * Complex.I) • PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (2 * Complex.I))
      (bernoulliPowerSeries_mul_exp_sub_one ℂ)
    simpa [E2, map_mul, map_sub, map_one, PowerSeries.rescale_X, smul_eq_mul,
      Algebra.smul_def] using h
  have hcot : cotMulXSeries * (E2 - 1) = Complex.I • PowerSeries.X * (E2 + 1) := by
    rw [cotMulXSeries, add_mul, hb]
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  have hmul : (cotMulXSeries * sinSeries) * (2 * Complex.I) • E₁ =
      (PowerSeries.X * cosSeries) * (2 * Complex.I) • E₁ := by
    rw [cosSeries_eq_exp, sinSeries_eq_exp]
    have hs1 : ((-Complex.I / 2) • (E₁ - E₂)) * (2 * Complex.I) • E₁ = E₁ ^ 2 - 1 := by
      rw [smul_mul_smul_comm]
      have hc : (-Complex.I / 2) * (2 * Complex.I) = 1 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hc, one_smul, sub_mul, ← sq, mul_comm E₂ E₁, hunit]
    have hc1 : ((1 / 2 : ℂ) • (E₁ + E₂)) * (2 * Complex.I) • E₁ = Complex.I • (E₁ ^ 2 + 1) := by
      rw [smul_mul_smul_comm]
      have hc : (1 / 2 : ℂ) * (2 * Complex.I) = Complex.I := by ring
      rw [hc, add_mul, ← sq, mul_comm E₂ E₁, hunit]
    rw [mul_assoc, hs1, mul_assoc, hc1, ← hE2, hcot]
    simp only [Algebra.smul_def]
    ring
  have hU : IsUnit ((2 * Complex.I) • E₁) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_smul, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, smul_eq_mul,
      mul_one]
    exact (mul_ne_zero two_ne_zero Complex.I_ne_zero).isUnit
  exact hU.mul_right_cancel hmul

@[simp]
theorem constantCoeff_cosSeries : PowerSeries.constantCoeff cosSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, cosSeries, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_cosh]

@[simp]
theorem constantCoeff_sinSeries : PowerSeries.constantCoeff sinSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, sinSeries, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_sinh, smul_zero]

@[simp]
theorem constantCoeff_cotMulXSeries : PowerSeries.constantCoeff cotMulXSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, cotMulXSeries, map_add, PowerSeries.coeff_smul,
    PowerSeries.coeff_X, ite_eq_right (by norm_num), smul_zero, zero_add,
    PowerSeries.coeff_rescale, pow_zero, one_mul]
  simp [bernoulliPowerSeries, bernoulli_zero]

@[simp]
theorem coeff_cotMulXSeries_zero : PowerSeries.coeff 0 cotMulXSeries = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_cotMulXSeries]

@[simp]
theorem coeff_cotMulXSeries_one : PowerSeries.coeff 1 cotMulXSeries = 0 := by
  rw [cotMulXSeries, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X, ite_eq_left rfl,
    smul_eq_mul, mul_one, PowerSeries.coeff_rescale]
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one, bernoulli_one]
  norm_num
  ring

theorem coeff_cotMulXSeries_odd (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) cotMulXSeries = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [cotMulXSeries, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X,
      ite_eq_right (by omega : 2 * (m + 1) + 1 ≠ 1), smul_zero, zero_add,
      PowerSeries.coeff_rescale]
    simp only [bernoulliPowerSeries, PowerSeries.coeff_mk]
    rw [bernoulli_eq_zero_of_odd (odd_two_mul_add_one (m + 1)) (by omega)]
    simp

theorem coeff_cotMulXSeries_two_mul {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.coeff (2 * k) cotMulXSeries =
      -2 * riemannZeta (2 * k) / (Real.pi : ℂ) ^ (2 * k) := by
  rw [cotMulXSeries, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X,
    ite_eq_right (by omega : 2 * k ≠ 1), smul_zero, zero_add, PowerSeries.coeff_rescale]
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, eq_ratCast]
  push_cast
  rw [riemannZeta_two_mul_nat hk]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : (((2 * k)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have hpowI : (2 * Complex.I) ^ (2 * k) = (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) := by
    rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
    ring
  have h2pow : (2 : ℂ) ^ (2 * k) = 2 * (2 : ℂ) ^ (2 * k - 1) := by
    have hle : 1 ≤ 2 * k := by omega
    rw [← pow_succ', Nat.sub_add_cancel hle]
  rw [hpowI, h2pow]
  field_simp
  ring

@[simp]
theorem coeff_cotMulXSeries_two : PowerSeries.coeff 2 cotMulXSeries = -(1 / 3 : ℂ) := by
  rw [cotMulXSeries, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X,
    ite_eq_right (by norm_num : (2 : ℕ) ≠ 1), smul_zero, zero_add, PowerSeries.coeff_rescale]
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, bernoulli_two]
  norm_num [Nat.factorial]
  ring_nf
  rw [Complex.I_sq]
  ring

@[simp]
theorem coeff_cotMulXSeries_four : PowerSeries.coeff 4 cotMulXSeries = -(1 / 45 : ℂ) := by
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  rw [cotMulXSeries, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X,
    ite_eq_right (by norm_num : (4 : ℕ) ≠ 1), smul_zero, zero_add, PowerSeries.coeff_rescale]
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, hb4]
  norm_num [Nat.factorial]
  rw [show (2 * Complex.I) ^ 4 = 16 by
    calc (2 * Complex.I) ^ 4 = (2 : ℂ) ^ 4 * (Complex.I ^ 2) ^ 2 := by ring
      _ = 16 * (-1) ^ 2 := by rw [Complex.I_sq]; norm_num
      _ = 16 := by norm_num]
  norm_num

/-! ### $\mathsf{C}, \mathsf{S}, \mathsf{T}, \mathfrak{D}$ operator identities -/

private lemma rescale_smul_ps (r c : ℂ) (p : PowerSeries ℂ) :
    PowerSeries.rescale r (c • p) = c • PowerSeries.rescale r p := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul]
  ring

theorem sfC_mul {d : ℕ} (β : ℂ) (f g : FormalField d) :
    sfC β (f * g) = sfC β f * sfC β g - sfS β f * sfS β g := by
  have hc : PowerSeries.rescale (β / 2) cosSeries =
      (1 / 2 : ℂ) • (PowerSeries.rescale (Complex.I * (β / 2)) (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-Complex.I * (β / 2)) (PowerSeries.exp ℂ)) := by
    rw [cosSeries_eq_exp, rescale_smul_ps, map_add, PowerSeries.rescale_rescale,
      PowerSeries.rescale_rescale]
  have hs : PowerSeries.rescale (β / 2) sinSeries =
      (-Complex.I / 2) • (PowerSeries.rescale (Complex.I * (β / 2)) (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-Complex.I * (β / 2)) (PowerSeries.exp ℂ)) := by
    rw [sinSeries_eq_exp, rescale_smul_ps, map_sub, PowerSeries.rescale_rescale,
      PowerSeries.rescale_rescale]
  simp only [sfC, sfS, hc, hs, evalDtSeries_smul, evalDtSeries_add, evalDtSeries_sub,
    evalDtSeries_exp_mul]
  set Cf := evalDtSeries (PowerSeries.rescale (Complex.I * (β / 2)) (PowerSeries.exp ℂ)) f
  set Cg := evalDtSeries (PowerSeries.rescale (Complex.I * (β / 2)) (PowerSeries.exp ℂ)) g
  set Df := evalDtSeries (PowerSeries.rescale (-Complex.I * (β / 2)) (PowerSeries.exp ℂ)) f
  set Dg := evalDtSeries (PowerSeries.rescale (-Complex.I * (β / 2)) (PowerSeries.exp ℂ)) g
  simp only [smul_mul_smul_comm]
  have h1 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
  have h2 : (-Complex.I / 2) * (-Complex.I / 2) = -(1 / 4 : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h1, h2]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, neg_smul]
  rw [show (1 / 2 : ℂ) = (1 / 4 : ℂ) + (1 / 4 : ℂ) by norm_num]
  simp only [add_smul]
  abel

theorem sfS_mul {d : ℕ} (β : ℂ) (f g : FormalField d) :
    sfS β (f * g) = sfC β f * sfS β g + sfS β f * sfC β g := by
  have hc : PowerSeries.rescale (β / 2) cosSeries =
      (1 / 2 : ℂ) • (PowerSeries.rescale (Complex.I * (β / 2)) (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-Complex.I * (β / 2)) (PowerSeries.exp ℂ)) := by
    rw [cosSeries_eq_exp, rescale_smul_ps, map_add, PowerSeries.rescale_rescale,
      PowerSeries.rescale_rescale]
  have hs : PowerSeries.rescale (β / 2) sinSeries =
      (-Complex.I / 2) • (PowerSeries.rescale (Complex.I * (β / 2)) (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-Complex.I * (β / 2)) (PowerSeries.exp ℂ)) := by
    rw [sinSeries_eq_exp, rescale_smul_ps, map_sub, PowerSeries.rescale_rescale,
      PowerSeries.rescale_rescale]
  simp only [sfC, sfS, hc, hs, evalDtSeries_smul, evalDtSeries_sub, evalDtSeries_add,
    evalDtSeries_exp_mul]
  set Cf := evalDtSeries (PowerSeries.rescale (Complex.I * (β / 2)) (PowerSeries.exp ℂ)) f
  set Cg := evalDtSeries (PowerSeries.rescale (Complex.I * (β / 2)) (PowerSeries.exp ℂ)) g
  set Df := evalDtSeries (PowerSeries.rescale (-Complex.I * (β / 2)) (PowerSeries.exp ℂ)) f
  set Dg := evalDtSeries (PowerSeries.rescale (-Complex.I * (β / 2)) (PowerSeries.exp ℂ)) g
  simp only [smul_mul_smul_comm]
  have h1 : (1 / 2 : ℂ) * (-Complex.I / 2) = -(Complex.I / 4) := by ring
  have h2 : (-Complex.I / 2) * (1 / 2 : ℂ) = -(Complex.I / 4) := by ring
  rw [h1, h2]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, neg_smul]
  rw [show (-Complex.I / 2 : ℂ) = -(Complex.I / 4) + -(Complex.I / 4) by ring]
  simp only [add_smul, neg_smul]
  abel

theorem sfC_sq_add_sfS_sq {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfC β (sfC β f) + sfS β (sfS β f) = f := by
  rw [sfC, sfS, ← evalDtSeries_mul, ← evalDtSeries_mul, ← evalDtSeries_add,
    ← sq, ← sq, ← map_pow, ← map_pow, ← map_add, cosSeries_sq_add_sinSeries_sq, map_one,
    evalDtSeries_one]

theorem sfC_comp_sfT {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfC β (sfT β f) = sfS β f := by
  rw [sfC, sfT, sfS, ← evalDtSeries_mul, ← map_mul, cosSeries_mul_tanSeries]

theorem sfT_comp_sfC {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfT β (sfC β f) = sfS β f := by
  rw [sfC, sfT, sfS, ← evalDtSeries_mul, ← map_mul, mul_comm, cosSeries_mul_tanSeries]

theorem hbar_mul_sfSinDiv {d : ℕ} (β : ℂ) (f : FormalField d) :
    hbar d * sfSinDiv β f = sfS β f := by
  rw [sfSinDiv, LinearMap.comp_apply, LinearMap.smul_apply, mul_smul_comm,
    ← evalDtSeries_hbar_mul_comm]
  have h1 : hbar d * dtFormal f = evalDtSeries PowerSeries.X f := (evalDtSeries_X f).symm
  rw [h1, ← evalDtSeries_mul, ← evalDtSeries_smul, ← smul_mul_assoc,
    show (β / 2) • PowerSeries.rescale (β / 2) sinDivXSeries * PowerSeries.X =
      PowerSeries.rescale (β / 2) (PowerSeries.X * sinDivXSeries) by
      rw [map_mul, PowerSeries.rescale_X, PowerSeries.smul_eq_C_mul]
      ring,
    X_mul_sinDivXSeries, sfS]

theorem sfSinDiv_hbar_mul {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfSinDiv β (hbar d * f) = sfS β f := by
  rw [sfSinDiv, LinearMap.comp_apply, LinearMap.smul_apply, dtFormal_hbar_mul,
    evalDtSeries_hbar_mul_comm, ← mul_smul_comm]
  exact hbar_mul_sfSinDiv β f

theorem sfS_comp_sfSinDiv {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfS β (sfSinDiv β f) = sfSinDiv β (sfS β f) := by
  rw [sfS, sfSinDiv, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, ← evalDtSeries_mul, ← evalDtSeries_comm_dtFormal,
    ← evalDtSeries_mul, mul_comm (PowerSeries.rescale (β / 2) sinSeries)]

theorem sfC_comp_sfSinDiv {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfC β (sfSinDiv β f) = sfSinDiv β (sfC β f) := by
  rw [sfC, sfSinDiv, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, ← evalDtSeries_mul, ← evalDtSeries_comm_dtFormal,
    ← evalDtSeries_mul, mul_comm (PowerSeries.rescale (β / 2) cosSeries)]

theorem sfS_comp_D_op {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfS β (D_op β f) = (β / 2) • (hbar d * dtFormal (sfC β f)) := by
  rw [sfS, D_op, sfC, ← evalDtSeries_mul, mul_comm, ← map_mul, cotMulXSeries_mul_sinSeries,
    map_mul, PowerSeries.rescale_X,
    show PowerSeries.C (β / 2) * PowerSeries.X * PowerSeries.rescale (β / 2) cosSeries =
      (β / 2) • (PowerSeries.X * PowerSeries.rescale (β / 2) cosSeries) by
      rw [PowerSeries.smul_eq_C_mul]
      ring,
    evalDtSeries_smul, evalDtSeries_mul, evalDtSeries_X]

theorem D_op_comp_sfS {d : ℕ} (β : ℂ) (f : FormalField d) :
    D_op β (sfS β f) = (β / 2) • (hbar d * dtFormal (sfC β f)) := by
  rw [D_op, sfS, ← evalDtSeries_mul, mul_comm, evalDtSeries_mul]
  exact sfS_comp_D_op β f

theorem isTimeVanishingFormal_sfC {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (sfC β f) :=
  isTimeVanishingFormal_evalDtSeries _ hf

theorem isTimeVanishingFormal_sfS {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (sfS β f) :=
  isTimeVanishingFormal_evalDtSeries _ hf

theorem isTimeVanishingFormal_sfSinDiv {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (sfSinDiv β f) :=
  isTimeVanishingFormal_smul _ (isTimeVanishingFormal_evalDtSeries _
    (isTimeVanishingFormal_dtFormal hf))

theorem isTimeVanishingFormal_sfT {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (sfT β f) :=
  isTimeVanishingFormal_evalDtSeries _ hf

theorem isTimeVanishingFormal_D_op {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsTimeVanishingFormal f) : IsTimeVanishingFormal (D_op β f) :=
  isTimeVanishingFormal_evalDtSeries _ hf

theorem isAsymptoticallyStaticFormal_sfC {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (sfC β f) :=
  isAsymptoticallyStaticFormal_evalDtSeries _ hf

theorem isAsymptoticallyStaticFormal_sfS {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (sfS β f) :=
  isAsymptoticallyStaticFormal_evalDtSeries _ hf

theorem isAsymptoticallyStaticFormal_sfSinDiv {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (sfSinDiv β f) :=
  isAsymptoticallyStaticFormal_smul _ (isAsymptoticallyStaticFormal_evalDtSeries _
    (isAsymptoticallyStaticFormal_dtFormal hf))

theorem isAsymptoticallyStaticFormal_sfT {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (sfT β f) :=
  isAsymptoticallyStaticFormal_evalDtSeries _ hf

theorem isAsymptoticallyStaticFormal_D_op {d : ℕ} (β : ℂ) {f : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) : IsAsymptoticallyStaticFormal (D_op β f) :=
  isAsymptoticallyStaticFormal_evalDtSeries _ hf

theorem isTimeVanishingFormal_sfSinDiv_of_isAsymptoticallyStatic {d : ℕ} (β : ℂ)
    {f : FormalField d} (hf : IsAsymptoticallyStaticFormal f) :
    IsTimeVanishingFormal (sfSinDiv β f) :=
  isTimeVanishingFormal_smul _ (isTimeVanishingFormal_evalDtSeries _
    (isTimeVanishingFormal_dtFormal_of_isAsymptoticallyStatic hf))

theorem sfSinDiv_isDtTotalDeriv {d : ℕ} (β : ℂ) (f : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) : IsDtTotalDeriv (sfSinDiv β f) := by
  rw [sfSinDiv, LinearMap.comp_apply, LinearMap.smul_apply, evalDtSeries_comm_dtFormal,
    ← dtFormal.map_smul]
  exact isDtTotalDeriv_dtFormal_of_isAsymptoticallyStatic
    (isAsymptoticallyStaticFormal_smul _ (isAsymptoticallyStaticFormal_evalDtSeries _ hf))

theorem sfS_isDtTotalDeriv {d : ℕ} (β : ℂ) (f : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) : IsDtTotalDeriv (sfS β f) := by
  refine evalDtSeries_isDtTotalDeriv_of_constantCoeff_zero ?_ f hf
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_sinSeries]

theorem sfT_isDtTotalDeriv {d : ℕ} (β : ℂ) (f : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) : IsDtTotalDeriv (sfT β f) := by
  refine evalDtSeries_isDtTotalDeriv_of_constantCoeff_zero ?_ f hf
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    tanSeries, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_rescaledBernoulli_two_mul ℂ 0, smul_zero]

theorem sfC_sub_isDtTotalDeriv {d : ℕ} (β : ℂ) (f : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) : IsDtTotalDeriv (sfC β f - f) := by
  have h : sfC β f - f = evalDtSeries (PowerSeries.rescale (β / 2) cosSeries - 1) f := by
    rw [sfC, evalDtSeries_sub, evalDtSeries_one]
  rw [h]
  refine evalDtSeries_isDtTotalDeriv_of_constantCoeff_zero ?_ f hf
  rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_cosSeries, sub_self]

theorem D_op_coeff_zero {d : ℕ} (β : ℂ) (f : FormalField d) :
    PowerSeries.coeff 0 (D_op β f) = PowerSeries.coeff 0 f := by
  simp [D_op, one_apply_eq_self]

theorem D_op_coeff_one {d : ℕ} (β : ℂ) (f : FormalField d) :
    PowerSeries.coeff 1 (D_op β f) = PowerSeries.coeff 1 f := by
  rw [D_op, coeff_evalDtSeries, Finset.sum_range_succ, Finset.sum_range_one]
  simp [one_apply_eq_self]

theorem D_op_coeff_two {d : ℕ} (β : ℂ) (f : FormalField d) :
    PowerSeries.coeff 2 (D_op β f) =
      PowerSeries.coeff 2 f - (β ^ 2 / 12) • ((dt ^ 2) (PowerSeries.coeff 0 f)) := by
  rw [D_op, coeff_evalDtSeries, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_apply_eq_self, PowerSeries.coeff_rescale,
    coeff_cotMulXSeries_zero, mul_one, one_smul, coeff_cotMulXSeries_one, mul_zero, zero_smul,
    add_zero, coeff_cotMulXSeries_two]
  have hc : (β / 2) ^ 2 * -(1 / 3 : ℂ) = -(β ^ 2 / 12) := by ring
  rw [hc, neg_smul, sub_eq_add_neg, add_comm]

theorem D_op_coeff_four {d : ℕ} (β : ℂ) (f : FormalField d)
    (hf : ∀ n, 1 ≤ n → PowerSeries.coeff n f = 0) :
    PowerSeries.coeff 4 (D_op β f) =
      -((β ^ 4 / 720) • ((dt ^ 4) (PowerSeries.coeff 0 f))) := by
  rw [D_op, coeff_evalDtSeries, Finset.sum_eq_single 4]
  · simp only [Nat.sub_self, PowerSeries.coeff_rescale, coeff_cotMulXSeries_four]
    rw [show (β / 2) ^ 4 * -(1 / 45 : ℂ) = -(β ^ 4 / 720) by ring, neg_smul]
  · intro k hk hk4
    have hkle : k ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hf _ (by omega : 1 ≤ 4 - k), map_zero, smul_zero]
  · intro h4
    simp at h4

/-- Definitional unfolding of `evalDtSeries`. -/
theorem evalDtSeries_def {d : ℕ} (p : PowerSeries ℂ) (f : FormalField d) :
    evalDtSeries p f = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff k p) • ((dt ^ k) (PowerSeries.coeff (n - k) f)) := rfl

/-- Definitional unfolding of `cosSeries`. -/
theorem cosSeries_def :
    cosSeries = PowerSeries.rescale Complex.I (PowerSeries.cosh ℂ) := rfl

/-- Definitional unfolding of `sinSeries`. -/
theorem sinSeries_def :
    sinSeries = (-Complex.I) • PowerSeries.rescale Complex.I (PowerSeries.sinh ℂ) := rfl

/-- Definitional unfolding of `sinDivXSeries`. -/
theorem sinDivXSeries_def :
    sinDivXSeries = PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) sinSeries := rfl

/-- Definitional unfolding of `tanSeries`. -/
theorem tanSeries_def :
    tanSeries = Complex.I • PowerSeries.rescale Complex.I (PowerSeries.rescaledBernoulli ℂ) := rfl

/-- Definitional unfolding of `cotMulXSeries`. -/
theorem cotMulXSeries_def :
    cotMulXSeries =
      Complex.I • PowerSeries.X + PowerSeries.rescale (2 * Complex.I) (bernoulliPowerSeries ℂ) :=
  rfl

/-- Definitional unfolding of `sfC`. -/
theorem sfC_def {d : ℕ} (β : ℂ) :
    (sfC β : FormalField d →ₗ[ℂ] FormalField d) =
      evalDtSeries (PowerSeries.rescale (β / 2) cosSeries) := rfl

/-- Definitional unfolding of `sfS`. -/
theorem sfS_def {d : ℕ} (β : ℂ) :
    (sfS β : FormalField d →ₗ[ℂ] FormalField d) =
      evalDtSeries (PowerSeries.rescale (β / 2) sinSeries) := rfl

/-- Definitional unfolding of `sfSinDiv`. -/
theorem sfSinDiv_def {d : ℕ} (β : ℂ) :
    (sfSinDiv β : FormalField d →ₗ[ℂ] FormalField d) =
      ((β / 2) • evalDtSeries (PowerSeries.rescale (β / 2) sinDivXSeries)).comp dtFormal := rfl

/-- Definitional unfolding of `sfT`. -/
theorem sfT_def {d : ℕ} (β : ℂ) :
    (sfT β : FormalField d →ₗ[ℂ] FormalField d) =
      evalDtSeries (PowerSeries.rescale (β / 2) tanSeries) := rfl

/-- Definitional unfolding of `D_op`. -/
theorem D_op_def {d : ℕ} (β : ℂ) :
    (D_op β : FormalField d →ₗ[ℂ] FormalField d) =
      evalDtSeries (PowerSeries.rescale (β / 2) cotMulXSeries) := rfl

theorem sfC_comp_sfS {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfC β (sfS β f) = sfS β (sfC β f) := by
  rw [sfC, sfS, ← evalDtSeries_mul, mul_comm (PowerSeries.rescale (β / 2) cosSeries),
    evalDtSeries_mul]

theorem sfC_hbar_mul {d : ℕ} (β : ℂ) (f : FormalField d) :
    sfC β (hbar d * f) = hbar d * sfC β f :=
  evalDtSeries_hbar_mul_comm _ f

@[simp]
theorem coeff_cosSeries_odd (k : ℕ) : PowerSeries.coeff (2 * k + 1) cosSeries = 0 := by
  rw [cosSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_cosh_two_mul_add_one, mul_zero]

@[simp]
theorem coeff_sinSeries_even (k : ℕ) : PowerSeries.coeff (2 * k) sinSeries = 0 := by
  rw [sinSeries, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_sinh_two_mul,
    mul_zero, smul_zero]

@[simp]
theorem coeff_tanSeries_even (k : ℕ) : PowerSeries.coeff (2 * k) tanSeries = 0 := by
  rw [tanSeries, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescaledBernoulli_two_mul ℂ, mul_zero, smul_zero]

@[simp]
theorem coeff_cosSeries_one : PowerSeries.coeff 1 cosSeries = 0 :=
  coeff_cosSeries_odd 0

@[simp]
theorem coeff_cosSeries_two : PowerSeries.coeff 2 cosSeries = -(1 / 2 : ℂ) := by
  rw [cosSeries, PowerSeries.coeff_rescale, show (2 : ℕ) = 2 * 1 by rfl,
    PowerSeries.coeff_cosh_two_mul, Complex.I_sq]
  norm_num

@[simp]
theorem coeff_sinSeries_one : PowerSeries.coeff 1 sinSeries = 1 := by
  rw [sinSeries, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    show (1 : ℕ) = 2 * 0 + 1 by rfl, PowerSeries.coeff_sinh_two_mul_add_one]
  norm_num

@[simp]
theorem coeff_sinSeries_two : PowerSeries.coeff 2 sinSeries = 0 :=
  coeff_sinSeries_even 1

@[simp]
theorem coeff_sinSeries_three : PowerSeries.coeff 3 sinSeries = -(1 / 6 : ℂ) := by
  rw [sinSeries, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    show (3 : ℕ) = 2 * 1 + 1 by rfl, PowerSeries.coeff_sinh_two_mul_add_one]
  norm_num [Nat.factorial]
  rw [← mul_assoc, Complex.I_mul_I]
  norm_num

@[simp]
theorem coeff_sinDivXSeries_zero : PowerSeries.coeff 0 sinDivXSeries = 1 := by
  rw [sinDivXSeries, PowerSeries.coeff_mk, coeff_sinSeries_one]

@[simp]
theorem coeff_sinDivXSeries_two : PowerSeries.coeff 2 sinDivXSeries = -(1 / 6 : ℂ) := by
  rw [sinDivXSeries, PowerSeries.coeff_mk, coeff_sinSeries_three]

end

end Papers.arxiv_2601_22140
