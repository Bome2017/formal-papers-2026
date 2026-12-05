module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CosineSeries
public import PaperLib.Analysis.Fourier.IntervalCosine
public import PaperLib.Analysis.PDE.DirichletHeat.DiscreteApprox
public import PaperLib.Analysis.UnboundedOperator.Fredholm
public import PaperLib.Analysis.UnboundedOperator.Sectorial
public import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Definitions and Carriers for Even-Order Differential Operators with Homogeneous Delay

This module formalizes the foundational objects from Section 2 and Section 5 of
Dmitry M. Polyakov, *"Spectral asymptotics for two-term even-order differential operators with
homogeneous delay"* (`arXiv:2606.21263v1`):

* The Hilbert space `L2UnitInterval` ($L^2(0, 1; \mathbb{C})$).
* The boundary condition types (`BoundaryType.dirichlet` and `BoundaryType.neumann`), the
  unperturbed eigenvalues $\mu_n = (\pi n)^{2k}$, the orthonormal eigenfunctions $e_n$ and
  complex `HilbertBasis` on $L^2(0, 1)$, and the rank-one spectral Riesz projections $\mathcal{P}_n$
  (Equations `(5.1)` and `(5.2)`).
* The 1D weak-derivative Sobolev chains $W_2^m(0, 1)$ with Dirichlet-type
  ($y^{(2j)}(0) = y^{(2j)}(1) = 0$) and Neumann-type ($y^{(2j+1)}(0) = y^{(2j+1)}(1) = 0$)
  boundary conditions, the form domain $\mathfrak{D}(\mathfrak{h}^\alpha)$, and the unperturbed
  self-adjoint even-order differential operator $\mathcal{A} y = (-1)^k y^{(2k)}$.
* The homogeneous delay contraction operator $(\mathcal{L}(\alpha) y)(x) = y(\alpha x)$ for
  $\alpha \in (0, 1)$, the $L^\infty(0, 1)$ potential bound
  $\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$ (Eq. `(2.2)`), the perturbation operator
  $\mathcal{B}(\alpha) = -V \mathcal{L}(\alpha)$ (Eq. `(2.1)`), the nonlocal operator
  $\mathcal{H}(\alpha) = \mathcal{A} - \mathcal{B}(\alpha)$, and the sesquilinear form
  $\mathfrak{h}^\alpha$ (Eq. `(2.3)`).
* The Fourier-mode perturbation coefficients $b_{pj}^D$ (Eq. `(2.5)`) and $b_{pj}^N$
  (Eq. `(2.7)`), together with the concrete Section 2 example
  ($k = 2$, $V(x) = e^{ix}\sqrt{\alpha}/20$, $c_0 = 1/20 < 1/8$).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex intervalIntegral
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology

/-! ### Section 1: Canonical $L^2(0, 1)$ Hilbert Space and Boundary Types -/

/-- The open unit interval $(0, 1) \subset \mathbb{R}$. -/
def unitIntervalSet : Set ℝ := Set.Ioo (0 : ℝ) 1

theorem unitIntervalSet_def : unitIntervalSet = Set.Ioo (0 : ℝ) 1 := by rfl

/-- Lebesgue measure restricted to the open unit interval $(0, 1)$. -/
def unitIntervalMeasure : Measure ℝ := MeasureTheory.volume.restrict unitIntervalSet

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1) := by rfl

instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact ⟨by simp [Real.volume_Ioo]⟩

/-- The complex Hilbert space $L^2(0, 1) = L^2((0, 1), \mathbb{C})$. -/
abbrev L2UnitInterval : Type := MeasureTheory.Lp ℂ 2 unitIntervalMeasure

/-- Boundary condition type for the even-order operator $\mathcal{A} y = (-1)^k y^{(2k)}$
on $(0, 1)$: Dirichlet type ($y^{(2j)}(0) = y^{(2j)}(1) = 0$, $0 \le j \le k - 1$) or
Neumann type ($y^{(2j+1)}(0) = y^{(2j+1)}(1) = 0$, $0 \le j \le k - 1$). -/
inductive BoundaryType : Type
  | dirichlet : BoundaryType
  | neumann : BoundaryType
  deriving DecidableEq, Repr

instance instInhabitedBoundaryType : Inhabited BoundaryType := ⟨.dirichlet⟩

/-- Mode index map from $\mathbb{N}$ to the paper's index set $\mathbb{J}$:
for Dirichlet boundary conditions $\mathbb{J}_D = \{1, 2, \dots\}$ (`m ↦ m + 1`),
and for Neumann boundary conditions $\mathbb{J}_N = \{0, 1, 2, \dots\}$ (`m ↦ m`). -/
def modeNatIndex (bc : BoundaryType) (m : ℕ) : ℕ :=
  match bc with
  | .dirichlet => m + 1
  | .neumann => m

theorem modeNatIndex_def (bc : BoundaryType) (m : ℕ) :
    modeNatIndex bc m = match bc with | .dirichlet => m + 1 | .neumann => m := by rfl

@[simp] theorem modeNatIndex_dirichlet (m : ℕ) : modeNatIndex .dirichlet m = m + 1 := by rfl

@[simp] theorem modeNatIndex_neumann (m : ℕ) : modeNatIndex .neumann m = m := by rfl

theorem modeNatIndex_injective (bc : BoundaryType) : Function.Injective (modeNatIndex bc) := by
  intro m₁ m₂ h
  cases bc <;> simp [modeNatIndex] at h <;> omega

theorem modeNatIndex_strictMono (bc : BoundaryType) : StrictMono (modeNatIndex bc) := by
  intro m₁ m₂ h
  cases bc <;> simp [modeNatIndex] <;> omega

/-! ### Section 2: Unperturbed Eigenvalues, Eigenfunctions, and Complex Hilbert Bases -/

/-- The unperturbed eigenvalue $\mu_n = (\pi n)^{2k}$ (Equations `(5.1)` and `(5.2)`). -/
def unperturbedEigenvalue (k n : ℕ) : ℝ := (Real.pi * (n : ℝ)) ^ (2 * k)

theorem unperturbedEigenvalue_def (k n : ℕ) :
    unperturbedEigenvalue k n = (Real.pi * (n : ℝ)) ^ (2 * k) := by rfl

@[simp] theorem unperturbedEigenvalue_apply (k n : ℕ) :
    unperturbedEigenvalue k n = (Real.pi * (n : ℝ)) ^ (2 * k) := by rfl

theorem unperturbedEigenvalue_eq_pi_pow_mul_nat_pow (k n : ℕ) :
    unperturbedEigenvalue k n = Real.pi ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
  rw [unperturbedEigenvalue_def, mul_pow]

theorem unperturbedEigenvalue_nonneg (k n : ℕ) : 0 ≤ unperturbedEigenvalue k n := by
  rw [unperturbedEigenvalue_def]
  positivity

theorem unperturbedEigenvalue_pos {k n : ℕ} (hn : 1 ≤ n) : 0 < unperturbedEigenvalue k n := by
  rw [unperturbedEigenvalue_def]
  have hpi : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos (Nat.cast_pos.mpr hn)
  exact pow_pos hpi (2 * k)

theorem unperturbedEigenvalue_strictMono {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (unperturbedEigenvalue k) := by
  intro m n hmn
  rw [unperturbedEigenvalue_eq_pi_pow_mul_nat_pow, unperturbedEigenvalue_eq_pi_pow_mul_nat_pow]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos Real.pi_pos (2 * k))
  exact pow_lt_pow_left₀ (Nat.cast_lt.mpr hmn) (Nat.cast_nonneg m) (by omega)

/-- The $m$-th mode eigenvalue $\mu_{\mathrm{idx}(m)}$ for boundary condition `bc`
and order $2k$. -/
def modeEigenvalue (bc : BoundaryType) (k m : ℕ) : ℝ :=
  unperturbedEigenvalue k (modeNatIndex bc m)

theorem modeEigenvalue_def (bc : BoundaryType) (k m : ℕ) :
    modeEigenvalue bc k m = unperturbedEigenvalue k (modeNatIndex bc m) := by rfl

@[simp] theorem modeEigenvalue_dirichlet (k m : ℕ) :
    modeEigenvalue .dirichlet k m = unperturbedEigenvalue k (m + 1) := by rfl

@[simp] theorem modeEigenvalue_neumann (k m : ℕ) :
    modeEigenvalue .neumann k m = unperturbedEigenvalue k m := by rfl

theorem modeEigenvalue_nonneg (bc : BoundaryType) (k m : ℕ) : 0 ≤ modeEigenvalue bc k m :=
  unperturbedEigenvalue_nonneg k (modeNatIndex bc m)

theorem modeEigenvalue_strictMono (bc : BoundaryType) {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (modeEigenvalue bc k) :=
  (unperturbedEigenvalue_strictMono hk).comp (modeNatIndex_strictMono bc)

/-- Pointwise Dirichlet eigenfunction $e_n^D(x) = \sqrt{2}\sin(\pi n x)$ (Equation `(5.1)`). -/
def dirichletEigenfun (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)

theorem dirichletEigenfun_def (n : ℕ) (x : ℝ) :
    dirichletEigenfun n x = ((Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by rfl

@[simp] theorem dirichletEigenfun_apply (n : ℕ) (x : ℝ) :
    dirichletEigenfun n x = ((Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by rfl

/-- Pointwise $L^2(0, 1)$-normalized Neumann eigenfunction:
$e_0^N(x) = 1$ for $n = 0$ and $e_n^N(x) = \sqrt{2}\cos(\pi n x)$ for $n \ge 1$. -/
def neumannEigenfun (n : ℕ) (x : ℝ) : ℂ :=
  ((FourierSeries.intervalCosineMode 0 1 n x : ℝ) : ℂ)

theorem neumannEigenfun_def (n : ℕ) (x : ℝ) :
    neumannEigenfun n x = ((FourierSeries.intervalCosineMode 0 1 n x : ℝ) : ℂ) := by rfl

@[simp] theorem neumannEigenfun_zero (x : ℝ) : neumannEigenfun 0 x = 1 := by
  simp [neumannEigenfun_def, FourierSeries.intervalCosineMode_zero]

theorem neumannEigenfun_ne_zero {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    neumannEigenfun n x = ((Real.sqrt 2 * Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
  rw [neumannEigenfun_def, FourierSeries.intervalCosineMode_ne_zero hn,
    FourierSeries.intervalCosineWaveNumber_def]
  have h1 : (2 : ℝ) / (1 - 0) = 2 := by norm_num
  have h2 : (n : ℝ) * Real.pi / (1 - 0) * (x - 0) = Real.pi * (n : ℝ) * x := by ring
  rw [h1, h2]

/-- The unnormalized formula $\sqrt{2}\cos(\pi n x)$ printed in Equation `(5.2)`,
which at $n = 0$ equals the constant $\sqrt{2}$ of $L^2(0, 1)$-norm $\sqrt{2} \ne 1$. -/
def paperNeumannEigenfun (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt 2 * Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)

theorem paperNeumannEigenfun_def (n : ℕ) (x : ℝ) :
    paperNeumannEigenfun n x =
      ((Real.sqrt 2 * Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by rfl

@[simp] theorem paperNeumannEigenfun_zero (x : ℝ) :
    paperNeumannEigenfun 0 x = ((Real.sqrt 2 : ℝ) : ℂ) := by
  simp [paperNeumannEigenfun_def]

theorem paperNeumannEigenfun_eq_neumannEigenfun_of_ne_zero {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    paperNeumannEigenfun n x = neumannEigenfun n x := by
  rw [neumannEigenfun_ne_zero hn, paperNeumannEigenfun_def]

/-- Unified pointwise orthonormal eigenfunction for boundary condition `bc` and
mode index $m \in \mathbb{N}$. -/
def modeEigenfun (bc : BoundaryType) (m : ℕ) (x : ℝ) : ℂ :=
  match bc with
  | .dirichlet => dirichletEigenfun (m + 1) x
  | .neumann => neumannEigenfun m x

theorem modeEigenfun_def (bc : BoundaryType) (m : ℕ) (x : ℝ) :
    modeEigenfun bc m x =
      match bc with
      | .dirichlet => dirichletEigenfun (m + 1) x
      | .neumann => neumannEigenfun m x := by rfl

@[simp] theorem modeEigenfun_dirichlet (m : ℕ) (x : ℝ) :
    modeEigenfun .dirichlet m x = dirichletEigenfun (m + 1) x := by rfl

@[simp] theorem modeEigenfun_neumann (m : ℕ) (x : ℝ) :
    modeEigenfun .neumann m x = neumannEigenfun m x := by rfl

theorem continuous_dirichletEigenfun (n : ℕ) : Continuous (dirichletEigenfun n) := by
  unfold dirichletEigenfun
  fun_prop

theorem continuous_neumannEigenfun (n : ℕ) : Continuous (neumannEigenfun n) :=
  Complex.continuous_ofReal.comp (FourierSeries.continuous_intervalCosineMode 0 1 n)

theorem continuous_modeEigenfun (bc : BoundaryType) (m : ℕ) :
    Continuous (modeEigenfun bc m) := by
  cases bc
  · exact continuous_dirichletEigenfun (m + 1)
  · exact continuous_neumannEigenfun m

theorem memLp_dirichletEigenfun (n : ℕ) :
    MemLp (dirichletEigenfun n) 2 unitIntervalMeasure := by
  refine MemLp.of_bound (continuous_dirichletEigenfun n).aestronglyMeasurable (Real.sqrt 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [dirichletEigenfun_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

theorem memLp_neumannEigenfun (n : ℕ) :
    MemLp (neumannEigenfun n) 2 unitIntervalMeasure := by
  refine MemLp.of_bound (continuous_neumannEigenfun n).aestronglyMeasurable (Real.sqrt 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [neumannEigenfun_def, Complex.norm_real, Real.norm_eq_abs]
  have hle := FourierSeries.abs_intervalCosineMode_le (a := 0) (b := 1) (by norm_num) n x
  simpa using hle

theorem memLp_modeEigenfun (bc : BoundaryType) (m : ℕ) :
    MemLp (modeEigenfun bc m) 2 unitIntervalMeasure := by
  cases bc
  · exact memLp_dirichletEigenfun (m + 1)
  · exact memLp_neumannEigenfun m

/-- The $m$-th orthonormal mode in $L^2(0, 1)$. -/
def modeEigenLp (bc : BoundaryType) (m : ℕ) : L2UnitInterval :=
  (memLp_modeEigenfun bc m).toLp (modeEigenfun bc m)

theorem modeEigenLp_def (bc : BoundaryType) (m : ℕ) :
    modeEigenLp bc m = (memLp_modeEigenfun bc m).toLp (modeEigenfun bc m) := by rfl

theorem coeFn_modeEigenLp (bc : BoundaryType) (m : ℕ) :
    ⇑(modeEigenLp bc m) =ᵐ[unitIntervalMeasure] modeEigenfun bc m :=
  (memLp_modeEigenfun bc m).coeFn_toLp

private lemma inner_modeEigenLp_eq_intervalIntegral (bc : BoundaryType) (m : ℕ)
    (f : L2UnitInterval) :
    ⟪modeEigenLp bc m, f⟫_ℂ = ∫ x in (0 : ℝ)..1, modeEigenfun bc m x * f x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modeEigenLp bc m] with x hx
  rw [RCLike.inner_apply, hx]
  have hreal : (starRingEnd ℂ) (modeEigenfun bc m x) = modeEigenfun bc m x := by
    cases bc
    · exact Complex.conj_ofReal _
    · exact Complex.conj_ofReal _
  rw [hreal, mul_comm]

private lemma orthonormal_modeEigenLp (bc : BoundaryType) :
    Orthonormal ℂ (modeEigenLp bc) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_modeEigenLp_eq_intervalIntegral]
  have hcongr : ∫ x in (0 : ℝ)..1, modeEigenfun bc m x * (modeEigenLp bc n : ℝ → ℂ) x =
      ∫ x in (0 : ℝ)..1, modeEigenfun bc m x * modeEigenfun bc n x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modeEigenLp bc n] with x hx
    rw [hx]
  rw [hcongr]
  cases bc with
  | dirichlet =>
    have horth := TauCeti.PDE.unitIntervalSineHilbertBasis.orthonormal
    rw [orthonormal_iff_ite] at horth
    have hmn := horth m n
    rw [← TauCeti.PDE.unitIntervalSineHilbertBasis.repr_apply_apply,
      TauCeti.PDE.unitIntervalSineHilbertBasis_repr_eq_intervalIntegral] at hmn
    have hcongr2 : Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
        TauCeti.PDE.dirichletSineMode m x *
          (TauCeti.PDE.unitIntervalSineHilbertBasis n : ℝ → ℝ) x =
        ∫ x in (0 : ℝ)..1,
          (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode m x) *
            (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode n x) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.PDE.coeFn_unitIntervalSineHilbertBasis n] with x hx
      rw [hx]; ring
    rw [hcongr2] at hmn
    have hreal : (fun x : ℝ ↦ modeEigenfun .dirichlet m x * modeEigenfun .dirichlet n x) =
        fun x : ℝ ↦ (((Real.sqrt 2 * TauCeti.PDE.dirichletSineMode m x) *
          (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode n x) : ℝ) : ℂ) := by
      ext x
      simp only [modeEigenfun_dirichlet, dirichletEigenfun_apply,
        TauCeti.PDE.dirichletSineMode_apply, Nat.cast_add, Nat.cast_one]
      push_cast
      have harg1 : (Real.pi : ℂ) * ((m : ℂ) + 1) * x = ((m : ℂ) + 1) * Real.pi * x := by ring
      have harg2 : (Real.pi : ℂ) * ((n : ℂ) + 1) * x = ((n : ℂ) + 1) * Real.pi * x := by ring
      rw [harg1, harg2]
    rw [hreal, intervalIntegral.integral_ofReal, hmn]
    by_cases h : m = n <;> simp [h]
  | neumann =>
    have hreal : (fun x : ℝ ↦ modeEigenfun .neumann m x * modeEigenfun .neumann n x) =
        fun x : ℝ ↦ ((FourierSeries.intervalCosineMode 0 1 m x *
          FourierSeries.intervalCosineMode 0 1 n x : ℝ) : ℂ) := by
      ext x; simp [modeEigenfun_neumann, neumannEigenfun_def]
    rw [hreal, intervalIntegral.integral_ofReal]
    have horth := FourierSeries.orthonormal_intervalCosineModeLp (a := 0) (b := 1) zero_lt_one
    rw [orthonormal_iff_ite] at horth
    have hmn := horth n m
    rw [FourierSeries.inner_intervalCosineModeLp_eq_integral zero_le_one] at hmn
    have hcongr2 : ∫ x in (0 : ℝ)..1,
        (FourierSeries.intervalCosineModeLp 0 1 m : ℝ → ℝ) x *
          FourierSeries.intervalCosineMode 0 1 n x =
        ∫ x in (0 : ℝ)..1,
          FourierSeries.intervalCosineMode 0 1 m x *
            FourierSeries.intervalCosineMode 0 1 n x := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [FourierSeries.coeFn_intervalCosineModeLp 0 1 m] with x hx
      rw [hx]
    rw [← hcongr2, hmn]
    by_cases h : n = m
    · subst h; simp
    · have h' : m ≠ n := Ne.symm h
      simp [h, h']

private lemma orthogonal_span_modeEigenLp_eq_bot (bc : BoundaryType) :
    (Submodule.span ℂ (Set.range (modeEigenLp bc)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ m : ℕ, ∫ x in (0 : ℝ)..1, modeEigenfun bc m x * f x = 0 := fun m ↦ by
    rw [← inner_modeEigenLp_eq_intervalIntegral]
    exact (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨m, rfl⟩)
  have hint : ∀ m : ℕ, Integrable (fun x ↦ modeEigenfun bc m x * f x) unitIntervalMeasure :=
    fun m ↦ (memLp_modeEigenfun bc m).integrable_mul (Lp.memLp f)
  have hre_int : ∀ m : ℕ, ∫ x in (0 : ℝ)..1, (modeEigenfun bc m x * f x).re = 0 := fun m ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have h1 := integral_re (hint m)
    change (∫ x in Ioo (0 : ℝ) 1, (modeEigenfun bc m x * f x).re) =
      (∫ x in Ioo (0 : ℝ) 1, modeEigenfun bc m x * f x).re at h1
    rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      horth m, Complex.zero_re]
  have him_int : ∀ m : ℕ, ∫ x in (0 : ℝ)..1, (modeEigenfun bc m x * f x).im = 0 := fun m ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have h1 := integral_im (hint m)
    change (∫ x in Ioo (0 : ℝ) 1, (modeEigenfun bc m x * f x).im) =
      (∫ x in Ioo (0 : ℝ) 1, modeEigenfun bc m x * f x).im at h1
    rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      horth m, Complex.zero_im]
  have hre_mem_ioo : MemLp (fun x ↦ (f x).re) 2 unitIntervalMeasure :=
    Complex.reCLM.comp_memLp' (Lp.memLp f)
  have him_mem_ioo : MemLp (fun x ↦ (f x).im) 2 unitIntervalMeasure :=
    Complex.imCLM.comp_memLp' (Lp.memLp f)
  cases bc with
  | dirichlet =>
    have hre0 : (fun x ↦ (f x).re) =ᵐ[unitIntervalMeasure] 0 := by
      refine TauCeti.PDE.ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero hre_mem_ioo
        fun m ↦ ?_
      have hm := hre_int m
      have heq : ∫ x in (0 : ℝ)..1, (modeEigenfun .dirichlet m x * f x).re =
          Real.sqrt 2 * ∫ u in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode m u * (f u).re := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [modeEigenfun_dirichlet, dirichletEigenfun_apply,
          TauCeti.PDE.dirichletSineMode_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
        have harg : Real.pi * ((m : ℝ) + 1) * x = ((m : ℝ) + 1) * Real.pi * x := by ring
        rw [harg]; ring
      rw [heq] at hm
      exact (mul_eq_zero.mp hm).resolve_left (Real.sqrt_pos.mpr zero_lt_two).ne'
    have him0 : (fun x ↦ (f x).im) =ᵐ[unitIntervalMeasure] 0 := by
      refine TauCeti.PDE.ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero him_mem_ioo
        fun m ↦ ?_
      have hm := him_int m
      have heq : ∫ x in (0 : ℝ)..1, (modeEigenfun .dirichlet m x * f x).im =
          Real.sqrt 2 * ∫ u in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode m u * (f u).im := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [modeEigenfun_dirichlet, dirichletEigenfun_apply,
          TauCeti.PDE.dirichletSineMode_apply, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
        have harg : Real.pi * ((m : ℝ) + 1) * x = ((m : ℝ) + 1) * Real.pi * x := by ring
        rw [harg]; ring
      rw [heq] at hm
      exact (mul_eq_zero.mp hm).resolve_left (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hf0 : (f : ℝ → ℂ) =ᵐ[unitIntervalMeasure] 0 := by
      filter_upwards [hre0, him0] with x hrx hix
      exact Complex.ext hrx hix
    exact Lp.ext (hf0.trans (Lp.coeFn_zero ℂ 2 unitIntervalMeasure).symm)
  | neumann =>
    have hre_mem : MemLp (fun x ↦ (f x).re) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hre_mem_ioo
    have him_mem : MemLp (fun x ↦ (f x).im) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact him_mem_ioo
    have hre0 : (fun x ↦ (f x).re) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
      refine TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hre_mem fun k ↦ ?_
      have hk := hre_int k
      by_cases hk0 : k = 0
      · subst hk0
        have heq : ∫ x in (0 : ℝ)..1, (f x).re *
            Real.cos (((0 : ℕ) : ℝ) * Real.pi * (x - 0) / (1 - 0)) =
            ∫ x in (0 : ℝ)..1, (modeEigenfun .neumann 0 x * f x).re := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp
        rw [heq, hk]
      · have heq : ∫ x in (0 : ℝ)..1, (modeEigenfun .neumann k x * f x).re =
            Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
              (f x).re * Real.cos ((k : ℝ) * Real.pi * (x - 0) / (1 - 0)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [modeEigenfun_neumann, neumannEigenfun_ne_zero hk0]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have harg : Real.pi * (k : ℝ) * x = (k : ℝ) * Real.pi * (x - 0) / (1 - 0) := by ring
          rw [harg]; ring
        rw [heq] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_pos.mpr zero_lt_two).ne'
    have him0 : (fun x ↦ (f x).im) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
      refine TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero him_mem fun k ↦ ?_
      have hk := him_int k
      by_cases hk0 : k = 0
      · subst hk0
        have heq : ∫ x in (0 : ℝ)..1, (f x).im *
            Real.cos (((0 : ℕ) : ℝ) * Real.pi * (x - 0) / (1 - 0)) =
            ∫ x in (0 : ℝ)..1, (modeEigenfun .neumann 0 x * f x).im := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp
        rw [heq, hk]
      · have heq : ∫ x in (0 : ℝ)..1, (modeEigenfun .neumann k x * f x).im =
            Real.sqrt 2 * ∫ x in (0 : ℝ)..1,
              (f x).im * Real.cos ((k : ℝ) * Real.pi * (x - 0) / (1 - 0)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [modeEigenfun_neumann, neumannEigenfun_ne_zero hk0]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          have harg : Real.pi * (k : ℝ) * x = (k : ℝ) * Real.pi * (x - 0) / (1 - 0) := by ring
          rw [harg]; ring
        rw [heq] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hre0' : (fun x ↦ (f x).re) =ᵐ[unitIntervalMeasure] 0 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hre0; exact hre0
    have him0' : (fun x ↦ (f x).im) =ᵐ[unitIntervalMeasure] 0 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at him0; exact him0
    have hf0 : (f : ℝ → ℂ) =ᵐ[unitIntervalMeasure] 0 := by
      filter_upwards [hre0', him0'] with x hrx hix
      exact Complex.ext hrx hix
    exact Lp.ext (hf0.trans (Lp.coeFn_zero ℂ 2 unitIntervalMeasure).symm)

/-- The canonical complex orthonormal Hilbert basis $\{e_m\}_{m \in \mathbb{N}}$ of $L^2(0, 1)$
for boundary condition `bc` (Equations `(5.1)` and `(5.2)`). -/
def eigenHilbertBasis (bc : BoundaryType) : HilbertBasis ℕ ℂ L2UnitInterval :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_modeEigenLp bc)
    (orthogonal_span_modeEigenLp_eq_bot bc)

@[simp] theorem eigenHilbertBasis_apply (bc : BoundaryType) (m : ℕ) :
    eigenHilbertBasis bc m = modeEigenLp bc m :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_modeEigenLp bc)
    (orthogonal_span_modeEigenLp_eq_bot bc)) m

theorem eigenHilbertBasis_repr_apply (bc : BoundaryType) (f : L2UnitInterval) (m : ℕ) :
    (eigenHilbertBasis bc).repr f m = ⟪modeEigenLp bc m, f⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply, eigenHilbertBasis_apply]

theorem inner_modeEigenLp_self (bc : BoundaryType) (m : ℕ) :
    ⟪modeEigenLp bc m, modeEigenLp bc m⟫_ℂ = 1 := by
  have h := (orthonormal_modeEigenLp bc).1 m
  rw [inner_self_eq_norm_sq_to_K, h]
  norm_num

theorem inner_modeEigenLp_of_ne (bc : BoundaryType) {m n : ℕ} (hmn : m ≠ n) :
    ⟪modeEigenLp bc m, modeEigenLp bc n⟫_ℂ = 0 :=
  (orthonormal_modeEigenLp bc).2 hmn

theorem norm_modeEigenLp (bc : BoundaryType) (m : ℕ) :
    ‖modeEigenLp bc m‖ = 1 :=
  (orthonormal_modeEigenLp bc).1 m

/-- The rank-one spectral Riesz projection $\mathcal{P}_m x = (x, e_m)_{L^2(0, 1)} e_m$
onto the $m$-th eigenmode (Equations `(5.1)` and `(5.2)`). -/
def rieszProj (bc : BoundaryType) (m : ℕ) : L2UnitInterval →L[ℂ] L2UnitInterval :=
  (innerSL ℂ (modeEigenLp bc m)).smulRight (modeEigenLp bc m)

theorem rieszProj_def (bc : BoundaryType) (m : ℕ) :
    rieszProj bc m = (innerSL ℂ (modeEigenLp bc m)).smulRight (modeEigenLp bc m) := by rfl

@[simp] theorem rieszProj_apply (bc : BoundaryType) (m : ℕ) (x : L2UnitInterval) :
    rieszProj bc m x = ⟪modeEigenLp bc m, x⟫_ℂ • modeEigenLp bc m := by rfl

theorem rieszProj_modeEigenLp_self (bc : BoundaryType) (m : ℕ) :
    rieszProj bc m (modeEigenLp bc m) = modeEigenLp bc m := by
  rw [rieszProj_apply, inner_modeEigenLp_self, one_smul]

theorem rieszProj_modeEigenLp_of_ne (bc : BoundaryType) {m n : ℕ} (hmn : m ≠ n) :
    rieszProj bc m (modeEigenLp bc n) = 0 := by
  rw [rieszProj_apply, inner_modeEigenLp_of_ne bc hmn, zero_smul]

@[simp] theorem rieszProj_comp_self (bc : BoundaryType) (m : ℕ) :
    (rieszProj bc m).comp (rieszProj bc m) = rieszProj bc m := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, rieszProj_apply bc m x, map_smul,
    rieszProj_modeEigenLp_self, ← rieszProj_apply]

theorem rieszProj_comp_of_ne (bc : BoundaryType) {m n : ℕ} (hmn : m ≠ n) :
    (rieszProj bc m).comp (rieszProj bc n) = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, rieszProj_apply bc n x, map_smul,
    rieszProj_modeEigenLp_of_ne bc hmn, smul_zero, zero_apply]

/-- The finite-rank spectral projection $\mathcal{P}_{(l)} = \sum_{m < l} \mathcal{P}_m$ onto the
first $l$ eigenmodes (Appendix, Section 7). -/
def truncatedRieszProj (bc : BoundaryType) (l : ℕ) : L2UnitInterval →L[ℂ] L2UnitInterval :=
  ∑ m ∈ Finset.range l, rieszProj bc m

theorem truncatedRieszProj_def (bc : BoundaryType) (l : ℕ) :
    truncatedRieszProj bc l = ∑ m ∈ Finset.range l, rieszProj bc m := by rfl

@[simp] theorem truncatedRieszProj_apply (bc : BoundaryType) (l : ℕ) (x : L2UnitInterval) :
    truncatedRieszProj bc l x = ∑ m ∈ Finset.range l, rieszProj bc m x := by
  rw [truncatedRieszProj_def, sum_apply]

end Papers.arxiv_2606_21263
