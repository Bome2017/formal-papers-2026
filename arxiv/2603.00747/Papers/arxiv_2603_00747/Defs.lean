module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "On uniqueness sets and
   coefficients of multiple Walsh series converging over cubes", arXiv:2603.00747,
   https://arxiv.org/abs/2603.00747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CantorDyadicGroup.FejerKernel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Dyadic Group Vectors, Multiple Walsh Series, Quasimeasures, and Dyadic Planes

Core definitions and elementary algebraic/measure-theoretic identities for Anna Kazakova's
`arXiv:2603.00747`, built over the canonical `CantorDyadicGroup`, `CantorDyadicGroup.walsh`,
`CantorDyadicGroup.rademacher`, and `CantorDyadicGroup.dirichletKernel` carriers from
`PaperLib.Analysis.CantorDyadicGroup`.

## Main declarations

* `Papers.arxiv_2603_00747.DyadicVec`: the `d`-dimensional dyadic group
  `Fin d → CantorDyadicGroup`, with product Haar probability measure `dyadicVecHaar`, dyadic
  cubes `dyadicCube`, dyadic parallelepipeds `dyadicBox`, and coordinate generators `dyadicGenVec`.
* `Papers.arxiv_2603_00747.walshVec`, `dirichletKernel`, `dirichletKernelVec`,
  `WalshSeries`, `partialSum`, `cubicPartialSum`, `ConvergesOverCubesAt`,
  `IsCubeUniquenessSet`: multidimensional Paley–Walsh functions, Dirichlet kernels, Walsh series,
  rectangular and cubic partial sums, and $U$-sets for convergence over cubes.
* `Papers.arxiv_2603_00747.Quasimeasure`, `generatedQuasimeasure`, `quasimeasureSupp`,
  `quasimeasureStepIntegral`: finitely additive set functions on dyadic cubes, series-generated
  quasimeasures, support, and step-function integrals.
* `Papers.arxiv_2603_00747.contraction`, `dyadicPlaneD`, `dyadicPlaneQ`, `dyadicPlaneP`:
  the multi-valued contraction operator `C_q` and the classes of dyadic planes `D_m`, `Q_{m,q}`,
  `P_m` and their cosets.

## Source correspondence

* `Kazakova.tex`, Section 2 (`S:Prelim-1`) and Section 3.1
  (`planes`), equations `(2.1)`–`(2.13)` and `(3.1)`–`(3.4)`.

## Formalization notes

* Equation `(2.13)` (`r_2`) and `(3.1)` (`R_m`) write `C_q(g) = C_p(x)` for `q ≤ p` when the
  mathematical relation used is `C_q(g) ⊆ C_p(x)` (equivalently `(C_q(g) ∩ C_p(x)).Nonempty`,
  i.e. `g ∈ C_{p-q}(x)`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

/-- The `d`-dimensional Cantor dyadic group `G^d := Fin d → CantorDyadicGroup`. -/
abbrev DyadicVec (d : ℕ) : Type := Fin d → CantorDyadicGroup

/-- The normalized product Haar probability measure `μ_d` on `DyadicVec d`. -/
noncomputable def dyadicVecHaar (d : ℕ) : Measure (DyadicVec d) :=
  Measure.pi (fun _ : Fin d ↦ CantorDyadicGroup.haar)

theorem dyadicVecHaar_def (d : ℕ) :
    dyadicVecHaar d = Measure.pi (fun _ : Fin d ↦ CantorDyadicGroup.haar) := by
  unfold dyadicVecHaar; rfl

instance instIsProbabilityMeasureDyadicVecHaar (d : ℕ) :
    IsProbabilityMeasure (dyadicVecHaar d) := by
  rw [dyadicVecHaar_def]
  infer_instance

/-- Addition of `DyadicVec d` equals self-cancellation: `g + g = 0`. -/
@[simp]
theorem dyadicVec_add_self {d : ℕ} (g : DyadicVec d) : g + g = 0 :=
  funext fun l ↦ CantorDyadicGroup.add_self (g l)

/-- Negation on `DyadicVec d` equals the identity: `-g = g`. -/
@[simp]
theorem dyadicVec_neg_eq_self {d : ℕ} (g : DyadicVec d) : -g = g :=
  funext fun l ↦ CantorDyadicGroup.neg_eq_self (g l)

/-- Subtraction on `DyadicVec d` equals addition: `g - h = g + h`. -/
@[simp]
theorem dyadicVec_sub_eq_add {d : ℕ} (g h : DyadicVec d) : g - h = g + h :=
  funext fun l ↦ CantorDyadicGroup.sub_eq_add (g l) (h l)

/-- The `k`-th unit coordinate vector `e_k` in `CantorDyadicGroup`. -/
def dyadicGen (k : ℕ) : CantorDyadicGroup :=
  CantorDyadicGroup.ofSeq fun i ↦ if i = k then 1 else 0

theorem dyadicGen_def (k : ℕ) :
    dyadicGen k = CantorDyadicGroup.ofSeq fun i ↦ if i = k then 1 else 0 := by
  unfold dyadicGen; rfl

@[simp, grind =]
theorem dyadicGen_apply (k i : ℕ) :
    dyadicGen k i = if i = k then 1 else 0 := by
  rw [dyadicGen_def, CantorDyadicGroup.ofSeq_apply]

/-- The `d`-dimensional shifted generator `e_k^σ = (σ_1 e_k, …, σ_d e_k)` in `DyadicVec d`. -/
def dyadicGenVec {d : ℕ} (k : ℕ) (σ : Fin d → ZMod 2) : DyadicVec d :=
  fun l ↦ if σ l = 0 then 0 else dyadicGen k

theorem dyadicGenVec_def {d : ℕ} (k : ℕ) (σ : Fin d → ZMod 2) :
    dyadicGenVec k σ = fun l ↦ if σ l = 0 then 0 else dyadicGen k := by
  unfold dyadicGenVec; rfl

@[simp, grind =]
theorem dyadicGenVec_apply {d : ℕ} (k : ℕ) (σ : Fin d → ZMod 2) (l : Fin d) :
    dyadicGenVec k σ l = if σ l = 0 then 0 else dyadicGen k := by
  rw [dyadicGenVec_def]

/-- Bit-flip vectors `Σ^d := Fin d → ZMod 2`. -/
def sigmaVecs (d : ℕ) : Finset (Fin d → ZMod 2) := Finset.univ

theorem sigmaVecs_def (d : ℕ) : sigmaVecs d = Finset.univ := by
  unfold sigmaVecs; rfl

@[simp]
theorem mem_sigmaVecs {d : ℕ} (σ : Fin d → ZMod 2) : σ ∈ sigmaVecs d := by
  rw [sigmaVecs_def]; exact Finset.mem_univ σ

/-- Even-parity bit-flip vectors `Σ^d_2 := {σ : Fin d → ZMod 2 | ∑ l, σ l = 0}`. -/
def parityZeroVecs (d : ℕ) : Finset (Fin d → ZMod 2) :=
  Finset.univ.filter fun σ ↦ (∑ l : Fin d, σ l) = 0

theorem parityZeroVecs_def (d : ℕ) :
    parityZeroVecs d = Finset.univ.filter fun σ ↦ (∑ l : Fin d, σ l) = 0 := by
  unfold parityZeroVecs; rfl

@[simp]
theorem mem_parityZeroVecs {d : ℕ} {σ : Fin d → ZMod 2} :
    σ ∈ parityZeroVecs d ↔ (∑ l : Fin d, σ l) = 0 := by
  simp [parityZeroVecs_def]

/-- A `d`-dimensional dyadic parallelepiped `∏ l, Δ^{(k l)}_{m l}` with per-coordinate ranks
`k : Fin d → ℕ` and indices `m l < 2 ^ (k l)`. -/
def dyadicBox {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l))) : Set (DyadicVec d) :=
  Set.univ.pi fun l ↦ CantorDyadicGroup.dyadicEnumCoset (k l) (m l)

theorem dyadicBox_def {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    dyadicBox k m = Set.univ.pi fun l ↦ CantorDyadicGroup.dyadicEnumCoset (k l) (m l) := by
  unfold dyadicBox; rfl

@[simp]
theorem mem_dyadicBox {d : ℕ} {k : Fin d → ℕ} {m : ∀ l : Fin d, Fin (2 ^ (k l))}
    {g : DyadicVec d} :
    g ∈ dyadicBox k m ↔ ∀ l : Fin d, g l ∈ CantorDyadicGroup.dyadicEnumCoset (k l) (m l) := by
  simp [dyadicBox_def]

/-- A `d`-dimensional dyadic cube `Δ^{(k)}_m` of uniform rank `k`. -/
def dyadicCube {d : ℕ} (k : ℕ) (m : Fin d → Fin (2 ^ k)) : Set (DyadicVec d) :=
  dyadicBox (fun _ ↦ k) m

theorem dyadicCube_def {d : ℕ} (k : ℕ) (m : Fin d → Fin (2 ^ k)) :
    dyadicCube k m = dyadicBox (fun _ ↦ k) m := by
  unfold dyadicCube; rfl

@[simp]
theorem mem_dyadicCube {d : ℕ} {k : ℕ} {m : Fin d → Fin (2 ^ k)} {g : DyadicVec d} :
    g ∈ dyadicCube k m ↔ ∀ l : Fin d, g l ∈ CantorDyadicGroup.dyadicEnumCoset k (m l) := by
  simp [dyadicCube_def]

/-- The smallest rank-`k` dyadic cube `Δ^{(k)}(g)` containing `g : DyadicVec d`. -/
def dyadicCubeAround {d : ℕ} (k : ℕ) (g : DyadicVec d) : Set (DyadicVec d) :=
  Set.univ.pi fun l ↦ CantorDyadicGroup.dyadicCoset k (g l)

theorem dyadicCubeAround_def {d : ℕ} (k : ℕ) (g : DyadicVec d) :
    dyadicCubeAround k g = Set.univ.pi fun l ↦ CantorDyadicGroup.dyadicCoset k (g l) := by
  unfold dyadicCubeAround; rfl

@[simp]
theorem mem_dyadicCubeAround {d : ℕ} {k : ℕ} {g x : DyadicVec d} :
    x ∈ dyadicCubeAround k g ↔ ∀ l : Fin d, x l ∈ CantorDyadicGroup.dyadicCoset k (g l) := by
  simp [dyadicCubeAround_def]

/-- The `d`-dimensional parallelepiped around `g` with coordinatewise ranks `r l`. -/
def dyadicBoxAround {d : ℕ} (r : Fin d → ℕ) (g : DyadicVec d) : Set (DyadicVec d) :=
  Set.univ.pi fun l ↦ CantorDyadicGroup.dyadicCoset (r l) (g l)

theorem dyadicBoxAround_def {d : ℕ} (r : Fin d → ℕ) (g : DyadicVec d) :
    dyadicBoxAround r g = Set.univ.pi fun l ↦ CantorDyadicGroup.dyadicCoset (r l) (g l) := by
  unfold dyadicBoxAround; rfl

@[simp]
theorem mem_dyadicBoxAround {d : ℕ} {r : Fin d → ℕ} {g x : DyadicVec d} :
    x ∈ dyadicBoxAround r g ↔ ∀ l : Fin d, x l ∈ CantorDyadicGroup.dyadicCoset (r l) (g l) := by
  simp [dyadicBoxAround_def]

theorem dyadicCubeAround_eq_dyadicBoxAround {d : ℕ} (k : ℕ) (g : DyadicVec d) :
    dyadicCubeAround k g = dyadicBoxAround (fun _ ↦ k) g := by
  rw [dyadicCubeAround_def, dyadicBoxAround_def]

theorem dyadicBox_isOpen {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    IsOpen (dyadicBox k m) := by
  rw [dyadicBox_def]
  refine isOpen_set_pi Set.finite_univ fun l _ ↦ ?_
  rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
  exact CantorDyadicGroup.isOpen_dyadicCoset _ _

theorem dyadicBox_isClosed {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    IsClosed (dyadicBox k m) := by
  rw [dyadicBox_def]
  refine isClosed_set_pi fun l _ ↦ ?_
  rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
  exact CantorDyadicGroup.isClosed_dyadicCoset _ _

theorem dyadicBox_measurableSet {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    MeasurableSet (dyadicBox k m) :=
  (dyadicBox_isOpen k m).measurableSet

theorem dyadicCube_isOpen {d : ℕ} (k : ℕ) (m : Fin d → Fin (2 ^ k)) :
    IsOpen (dyadicCube k m) :=
  dyadicBox_isOpen (fun _ ↦ k) m

theorem dyadicCube_isClosed {d : ℕ} (k : ℕ) (m : Fin d → Fin (2 ^ k)) :
    IsClosed (dyadicCube k m) :=
  dyadicBox_isClosed (fun _ ↦ k) m

theorem dyadicCube_measurableSet {d : ℕ} (k : ℕ) (m : Fin d → Fin (2 ^ k)) :
    MeasurableSet (dyadicCube k m) :=
  dyadicBox_measurableSet (fun _ ↦ k) m

theorem dyadicBoxAround_isOpen {d : ℕ} (r : Fin d → ℕ) (g : DyadicVec d) :
    IsOpen (dyadicBoxAround r g) := by
  rw [dyadicBoxAround_def]
  exact isOpen_set_pi Set.finite_univ fun l _ ↦ CantorDyadicGroup.isOpen_dyadicCoset _ _

theorem dyadicBoxAround_isClosed {d : ℕ} (r : Fin d → ℕ) (g : DyadicVec d) :
    IsClosed (dyadicBoxAround r g) := by
  rw [dyadicBoxAround_def]
  exact isClosed_set_pi fun l _ ↦ CantorDyadicGroup.isClosed_dyadicCoset _ _

theorem dyadicBoxAround_measurableSet {d : ℕ} (r : Fin d → ℕ) (g : DyadicVec d) :
    MeasurableSet (dyadicBoxAround r g) :=
  (dyadicBoxAround_isOpen r g).measurableSet

theorem dyadicVecHaar_dyadicBox {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    dyadicVecHaar d (dyadicBox k m) = ∏ l : Fin d, (2 : ℝ≥0∞)⁻¹ ^ (k l) := by
  rw [dyadicVecHaar_def, dyadicBox_def, Measure.pi_pi]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset, CantorDyadicGroup.haar_dyadicCoset]

theorem dyadicVecHaar_dyadicCube {d : ℕ} (k : ℕ) (m : Fin d → Fin (2 ^ k)) :
    dyadicVecHaar d (dyadicCube k m) = (2 : ℝ≥0∞)⁻¹ ^ (k * d) := by
  rw [dyadicCube_def, dyadicVecHaar_dyadicBox, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]

theorem dyadicVecHaar_real_dyadicCube {d : ℕ} (k : ℕ) (m : Fin d → Fin (2 ^ k)) :
    (dyadicVecHaar d).real (dyadicCube k m) = (2 : ℝ)⁻¹ ^ (k * d) := by
  rw [Measure.real, dyadicVecHaar_dyadicCube]
  simp [ENNReal.toReal_pow]

/-- Real-valued `d`-dimensional Walsh–Paley character. -/
def walshVecReal {d : ℕ} (n : Fin d → ℕ) (g : DyadicVec d) : ℝ :=
  ∏ l : Fin d, CantorDyadicGroup.walsh (n l) (g l)

theorem walshVecReal_def {d : ℕ} (n : Fin d → ℕ) (g : DyadicVec d) :
    walshVecReal n g = ∏ l : Fin d, CantorDyadicGroup.walsh (n l) (g l) := by
  unfold walshVecReal; rfl

/-- A `d`-dimensional Walsh–Paley character `W_n(g) = ∏ l, w_{n l}(g l)` evaluated in `ℂ`. -/
def walshVec {d : ℕ} (n : Fin d → ℕ) (g : DyadicVec d) : ℂ :=
  ∏ l : Fin d, (CantorDyadicGroup.walsh (n l) (g l) : ℂ)

theorem walshVec_def {d : ℕ} (n : Fin d → ℕ) (g : DyadicVec d) :
    walshVec n g = ∏ l : Fin d, (CantorDyadicGroup.walsh (n l) (g l) : ℂ) := by
  unfold walshVec; rfl

theorem walshVec_eq_coe_real {d : ℕ} (n : Fin d → ℕ) (g : DyadicVec d) :
    walshVec n g = (walshVecReal n g : ℂ) := by
  simp [walshVec_def, walshVecReal_def]

@[simp, grind =]
theorem walshVec_zero_idx {d : ℕ} (g : DyadicVec d) : walshVec (fun _ ↦ 0) g = 1 := by
  simp [walshVec_def]

@[simp, grind =]
theorem walshVec_apply_zero {d : ℕ} (n : Fin d → ℕ) : walshVec n 0 = 1 := by
  simp [walshVec_def]

theorem walshVec_add {d : ℕ} (n : Fin d → ℕ) (g h : DyadicVec d) :
    walshVec n (g + h) = walshVec n g * walshVec n h := by
  simp only [walshVec_def, Pi.add_apply, CantorDyadicGroup.walsh_add, Complex.ofReal_mul,
    Finset.prod_mul_distrib]

theorem walshVec_mul_self {d : ℕ} (n : Fin d → ℕ) (g : DyadicVec d) :
    walshVec n g * walshVec n g = 1 := by
  rw [← walshVec_add, dyadicVec_add_self, walshVec_apply_zero]

theorem walshVec_eq_one_or_neg_one {d : ℕ} (n : Fin d → ℕ) (g : DyadicVec d) :
    walshVec n g = 1 ∨ walshVec n g = -1 := by
  have hsq : walshVec n g * walshVec n g = 1 := walshVec_mul_self n g
  have hfac : (walshVec n g - 1) * (walshVec n g + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

theorem walshVecReal_add {d : ℕ} (n : Fin d → ℕ) (g h : DyadicVec d) :
    walshVecReal n (g + h) = walshVecReal n g * walshVecReal n h := by
  simp only [walshVecReal_def, Pi.add_apply, CantorDyadicGroup.walsh_add, Finset.prod_mul_distrib]

theorem norm_walshVec {d : ℕ} (n : Fin d → ℕ) (g : DyadicVec d) :
    ‖walshVec n g‖ = 1 := by
  rw [walshVec_def, norm_prod]
  simp [CantorDyadicGroup.abs_walsh]

theorem walshVec_const_on_coset {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hn : ∀ l, n l < 2 ^ k)
    {g x : DyadicVec d} (hg : g ∈ dyadicCubeAround k x) :
    walshVec n g = walshVec n x := by
  simp only [walshVec_def]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hconst : CantorDyadicGroup.IsCosetConst k (CantorDyadicGroup.walsh (n l)) :=
    CantorDyadicGroup.isCosetConst_walsh (hn l)
  have hgl : g l ∈ CantorDyadicGroup.dyadicCoset k (x l) :=
    (mem_dyadicCubeAround.mp hg) l
  exact congrArg Complex.ofReal (hconst hgl)

theorem walshVec_measurable {d : ℕ} (n : Fin d → ℕ) : Measurable (walshVec n) := by
  have heq : walshVec n = fun g ↦ ∏ l : Fin d, (CantorDyadicGroup.walsh (n l) (g l) : ℂ) :=
    funext fun g ↦ walshVec_def n g
  rw [heq]
  exact Finset.measurable_prod _ fun l _ ↦
    Complex.measurable_ofReal.comp
      ((CantorDyadicGroup.measurable_walsh (n l)).comp (measurable_pi_apply l))

theorem walshVec_integrable {d : ℕ} (n : Fin d → ℕ) :
    Integrable (walshVec n) (dyadicVecHaar d) := by
  refine Integrable.of_bound (walshVec_measurable n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [norm_walshVec]

/-- One-dimensional Walsh–Dirichlet kernel `D_N(g)` over `ℂ`, wrapping
`CantorDyadicGroup.dirichletKernel` from `PaperLib.Analysis.CantorDyadicGroup.FejerKernel`. -/
def dirichletKernel (N : ℕ) (g : CantorDyadicGroup) : ℂ :=
  (CantorDyadicGroup.dirichletKernel N g : ℂ)

theorem dirichletKernel_def (N : ℕ) (g : CantorDyadicGroup) :
    dirichletKernel N g = (CantorDyadicGroup.dirichletKernel N g : ℂ) := by
  unfold dirichletKernel; rfl

theorem dirichletKernel_eq_sum (N : ℕ) (g : CantorDyadicGroup) :
    dirichletKernel N g = ∑ n ∈ Finset.range N, (CantorDyadicGroup.walsh n g : ℂ) := by
  simp [dirichletKernel_def, CantorDyadicGroup.dirichletKernel_def]

@[simp]
theorem dirichletKernel_zero (g : CantorDyadicGroup) : dirichletKernel 0 g = 0 := by
  simp [dirichletKernel_def]

@[simp]
theorem dirichletKernel_one (g : CantorDyadicGroup) : dirichletKernel 1 g = 1 := by
  simp [dirichletKernel_def]

/-- `(2.6)` (`Eq:WFS-3`): `D_{2^k}(g) = 2^k` if `g ∈ dyadicSubgroup k` else `0`. -/
theorem dirichletKernel_two_pow (k : ℕ) (g : CantorDyadicGroup) :
    dirichletKernel (2 ^ k) g =
      if g ∈ CantorDyadicGroup.dyadicSubgroup k then ((2 : ℂ) ^ k) else 0 := by
  rw [dirichletKernel_def, CantorDyadicGroup.dirichletKernel_two_pow]
  split_ifs <;> simp

/-- `(2.4)` (`Eq:WFS`): for `n ≤ 2 ^ m` and `x ∈ dyadicSubgroup m`, `D_n(x) = n`. -/
theorem dirichletKernel_eq_self_of_mem_dyadicSubgroup {n m : ℕ} (hn : n ≤ 2 ^ m)
    {x : CantorDyadicGroup} (hx : x ∈ CantorDyadicGroup.dyadicSubgroup m) :
    dirichletKernel n x = (n : ℂ) := by
  rw [dirichletKernel_eq_sum]
  have hterm : ∀ j ∈ Finset.range n, (CantorDyadicGroup.walsh j x : ℂ) = 1 := fun j hj ↦ by
    have hjm : j < 2 ^ m := (Finset.mem_range.mp hj).trans_le hn
    have h1 := CantorDyadicGroup.walsh_eq_one_of_mem_dyadicFirstCoset hjm
      (by simpa [CantorDyadicGroup.dyadicFirstCoset_def] using hx)
    simp [h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- `(2.5)` (`Eq:WFS-2`): `D_{2^k + m}(g) = D_{2^k}(g) + R_k(g) * D_m(g)` for `m ≤ 2^k`. -/
theorem dirichletKernel_two_pow_add {k m : ℕ} (hm : m ≤ 2 ^ k) (g : CantorDyadicGroup) :
    dirichletKernel (2 ^ k + m) g =
      dirichletKernel (2 ^ k) g + (CantorDyadicGroup.rademacher k g : ℂ) * dirichletKernel m g := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · simp only [dirichletKernel_def]
    rw [CantorDyadicGroup.dirichletKernel_two_pow_add hlt g]
    push_cast; rfl
  · rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
    simp only [dirichletKernel_two_pow]
    by_cases hgk : g ∈ CantorDyadicGroup.dyadicSubgroup k
    · by_cases hgk1 : g ∈ CantorDyadicGroup.dyadicSubgroup (k + 1)
      · have hbit : g k = 0 :=
          CantorDyadicGroup.mem_dyadicSubgroup_iff.mp hgk1 k (Nat.lt_succ_self k)
        have hrad : CantorDyadicGroup.rademacher k g = 1 := by
          rw [CantorDyadicGroup.rademacher_eq_neg_one_pow, hbit]; norm_num
        simp only [hgk, hgk1, ↓reduceIte, hrad, Complex.ofReal_one, one_mul]
        ring
      · have hne : g k ≠ 0 := fun hz ↦ hgk1 (CantorDyadicGroup.mem_dyadicSubgroup_iff.mpr
          fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (CantorDyadicGroup.mem_dyadicSubgroup_iff.mp hgk i) (fun h ↦ h ▸ hz))
        have h1 : g k = 1 := (zmod2_cases (g k)).resolve_left hne
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        have hrad : CantorDyadicGroup.rademacher k g = -1 := by
          rw [CantorDyadicGroup.rademacher_eq_neg_one_pow, h1, hv1]; norm_num
        simp [hgk, hgk1, hrad]
    · have hgk1 : g ∉ CantorDyadicGroup.dyadicSubgroup (k + 1) := fun h ↦
        hgk (CantorDyadicGroup.dyadicSubgroup_antitone (Nat.le_succ k) h)
      simp [hgk, hgk1]

/-- `(2.8)` (`Eq:Pl12-lemm5`): if every binary bit index of `N` is at least `q` (i.e. `2^q ∣ N`)
and `g ∉ dyadicSubgroup q`, then `D_N(g) = 0`. -/
theorem dirichletKernel_eq_zero_of_notMem_dyadicSubgroup {N q : ℕ} (hN : 2 ^ q ∣ N)
    {g : CantorDyadicGroup} (hg : g ∉ CantorDyadicGroup.dyadicSubgroup q) :
    dirichletKernel N g = 0 := by
  induction N using Nat.strong_induction_on generalizing q with
  | ind N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · let k := Nat.log 2 N
      have hk_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hN0
      have hk_lt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) N
      have hqk : q ≤ k := by
        by_contra hlt
        have h1 : k + 1 ≤ q := by omega
        have h2 : 2 ^ (k + 1) ∣ N := dvd_trans (Nat.pow_dvd_pow 2 h1) hN
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) h2
        omega
      let m := N - 2 ^ k
      have hm_lt : m < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hdiv_k : 2 ^ q ∣ 2 ^ k := Nat.pow_dvd_pow 2 hqk
      have hm_div : 2 ^ q ∣ m := Nat.dvd_sub hN hdiv_k
      have hN_eq : N = 2 ^ k + m := (Nat.add_sub_of_le hk_le).symm
      rw [hN_eq, dirichletKernel_two_pow_add hm_lt.le]
      have hgk : g ∉ CantorDyadicGroup.dyadicSubgroup k := fun h ↦
        hg (CantorDyadicGroup.dyadicSubgroup_antitone hqk h)
      simp only [dirichletKernel_two_pow, hgk, ↓reduceIte, zero_add]
      rw [ih m (by omega) hm_div hg, mul_zero]

/-- `d`-dimensional Walsh–Dirichlet kernel `D_N(g) = ∏ l, D_{N l}(g l)`. -/
def dirichletKernelVec {d : ℕ} (N : Fin d → ℕ) (g : DyadicVec d) : ℂ :=
  ∏ l : Fin d, dirichletKernel (N l) (g l)

theorem dirichletKernelVec_def {d : ℕ} (N : Fin d → ℕ) (g : DyadicVec d) :
    dirichletKernelVec N g = ∏ l : Fin d, dirichletKernel (N l) (g l) := by
  unfold dirichletKernelVec; rfl

theorem dirichletKernelVec_eq_sum {d : ℕ} (N : Fin d → ℕ) (g : DyadicVec d) :
    dirichletKernelVec N g =
      ∑ n ∈ Fintype.piFinset (fun l ↦ Finset.range (N l)), walshVec n g := by
  simp only [dirichletKernelVec_def, dirichletKernel_eq_sum, walshVec_def]
  rw [Finset.prod_univ_sum]

/-- A `d`-dimensional Walsh series is a coefficient map `c : (Fin d → ℕ) → ℂ`. -/
abbrev WalshSeries (d : ℕ) : Type := (Fin d → ℕ) → ℂ

/-- Rectangular partial sum `S_N(g) = ∑_{n < N} c_n W_n(g)`. -/
def partialSum {d : ℕ} (c : WalshSeries d) (N : Fin d → ℕ) (g : DyadicVec d) : ℂ :=
  ∑ n ∈ Fintype.piFinset (fun l ↦ Finset.range (N l)), c n * walshVec n g

theorem partialSum_def {d : ℕ} (c : WalshSeries d) (N : Fin d → ℕ) (g : DyadicVec d) :
    partialSum c N g =
      ∑ n ∈ Fintype.piFinset (fun l ↦ Finset.range (N l)), c n * walshVec n g := by
  unfold partialSum; rfl

/-- Cubic partial sum `S_{N · 1}(g)`. -/
def cubicPartialSum {d : ℕ} (c : WalshSeries d) (N : ℕ) (g : DyadicVec d) : ℂ :=
  partialSum c (fun _ ↦ N) g

theorem cubicPartialSum_def {d : ℕ} (c : WalshSeries d) (N : ℕ) (g : DyadicVec d) :
    cubicPartialSum c N g = partialSum c (fun _ ↦ N) g := by
  unfold cubicPartialSum; rfl

/-- Convergence of `c` over cubes to `s` at `g`. -/
def ConvergesOverCubesTo {d : ℕ} (c : WalshSeries d) (g : DyadicVec d) (s : ℂ) : Prop :=
  Tendsto (fun N ↦ cubicPartialSum c N g) atTop (𝓝 s)

theorem convergesOverCubesTo_def {d : ℕ} (c : WalshSeries d) (g : DyadicVec d) (s : ℂ) :
    ConvergesOverCubesTo c g s = Tendsto (fun N ↦ cubicPartialSum c N g) atTop (𝓝 s) := by
  unfold ConvergesOverCubesTo; rfl

theorem convergesOverCubesTo_iff {d : ℕ} {c : WalshSeries d} {g : DyadicVec d} {s : ℂ} :
    ConvergesOverCubesTo c g s ↔ Tendsto (fun N ↦ cubicPartialSum c N g) atTop (𝓝 s) := by
  rw [convergesOverCubesTo_def]

/-- Convergence of `c` over cubes to some finite complex sum at `g`. -/
def ConvergesOverCubesAt {d : ℕ} (c : WalshSeries d) (g : DyadicVec d) : Prop :=
  ∃ s : ℂ, ConvergesOverCubesTo c g s

theorem convergesOverCubesAt_def {d : ℕ} (c : WalshSeries d) (g : DyadicVec d) :
    ConvergesOverCubesAt c g = ∃ s : ℂ, ConvergesOverCubesTo c g s := by
  unfold ConvergesOverCubesAt; rfl

theorem convergesOverCubesAt_iff {d : ℕ} {c : WalshSeries d} {g : DyadicVec d} :
    ConvergesOverCubesAt c g ↔ ∃ s : ℂ, ConvergesOverCubesTo c g s := by
  rw [convergesOverCubesAt_def]

/-- A set `E ⊆ G^d` is a uniqueness set ($U$-set) for convergence over cubes if any Walsh series
converging over cubes to `0` on `Eᶜ` vanishes identically. -/
def IsCubeUniquenessSet {d : ℕ} (E : Set (DyadicVec d)) : Prop :=
  ∀ c : WalshSeries d, (∀ g ∉ E, ConvergesOverCubesTo c g 0) → ∀ n, c n = 0

theorem isCubeUniquenessSet_def {d : ℕ} (E : Set (DyadicVec d)) :
    IsCubeUniquenessSet E =
      ∀ c : WalshSeries d, (∀ g ∉ E, ConvergesOverCubesTo c g 0) → ∀ n, c n = 0 := by
  unfold IsCubeUniquenessSet; rfl

theorem isCubeUniquenessSet_iff {d : ℕ} {E : Set (DyadicVec d)} :
    IsCubeUniquenessSet E ↔
      ∀ c : WalshSeries d, (∀ g ∉ E, ConvergesOverCubesTo c g 0) → ∀ n, c n = 0 := by
  rw [isCubeUniquenessSet_def]

/-- Helper index map subdividing box `(k, m)` along coordinate `l₀` into half `b : Fin 2`. -/
def subdivIdx {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l)))
    (l₀ : Fin d) (b : Fin 2) (l : Fin d) :
    Fin (2 ^ (Function.update k l₀ (k l₀ + 1) l)) :=
  if h : l = l₀ then
    ⟨2 * (m l).val + b.val, by
      rw [h, Function.update_self, pow_succ']
      have hm := (m l).isLt
      have hb := b.isLt
      rw [h] at hm
      omega⟩
  else
    ⟨(m l).val, by rw [Function.update_of_ne h]; exact (m l).isLt⟩

theorem subdivIdx_self {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l)))
    (l₀ : Fin d) (b : Fin 2) :
    (subdivIdx k m l₀ b l₀).val = 2 * (m l₀).val + b.val := by
  simp [subdivIdx]

theorem subdivIdx_of_ne {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l)))
    {l₀ l : Fin d} (b : Fin 2) (h : l ≠ l₀) :
    (subdivIdx k m l₀ b l).val = (m l).val := by
  simp [subdivIdx, h]

/-- A `d`-dimensional quasimeasure `τ`: a finitely additive complex set function on dyadic
boxes `(k, m) ↦ τ(Δ^{(k)}_m)`. -/
@[ext]
structure Quasimeasure (d : ℕ) where
  /-- Value of the quasimeasure on the dyadic parallelepiped indexed by ranks `k` and
  indices `m`. -/
  toBox : ∀ (k : Fin d → ℕ), (∀ l : Fin d, Fin (2 ^ (k l))) → ℂ
  /-- Finite additivity under halving a dyadic parallelepiped along coordinate `l₀`. -/
  subdiv : ∀ (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l))) (l₀ : Fin d),
    toBox k m =
      toBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ 0) +
      toBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ 1)

/-- Evaluation of a quasimeasure on a uniform rank-`k` dyadic cube `Δ^{(k)}_m`. -/
def Quasimeasure.onCube {d : ℕ} (τ : Quasimeasure d) (k : ℕ) (m : Fin d → Fin (2 ^ k)) : ℂ :=
  τ.toBox (fun _ ↦ k) m

theorem Quasimeasure.onCube_def {d : ℕ} (τ : Quasimeasure d) (k : ℕ)
    (m : Fin d → Fin (2 ^ k)) :
    τ.onCube k m = τ.toBox (fun _ ↦ k) m := by
  unfold Quasimeasure.onCube; rfl

/-- Integral `∫_{G^d} f dτ` of a function `f : DyadicVec d → ℂ` that is constant on every
rank-`k` dyadic cube, defined via the finite sum over rank-`k` cubes. -/
noncomputable def quasimeasureStepIntegral {d : ℕ} (τ : Quasimeasure d) (k : ℕ)
    (f : DyadicVec d → ℂ) : ℂ :=
  ∑ m : Fin d → Fin (2 ^ k),
    f (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)) * τ.onCube k m

theorem quasimeasureStepIntegral_def {d : ℕ} (τ : Quasimeasure d) (k : ℕ)
    (f : DyadicVec d → ℂ) :
    quasimeasureStepIntegral τ k f =
      ∑ m : Fin d → Fin (2 ^ k),
        f (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)) * τ.onCube k m := by
  unfold quasimeasureStepIntegral; rfl

private theorem fin2_cases : ∀ b : Fin 2, b = 0 ∨ b = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => by omega

private theorem dyadicEnumRep_subdiv_apply {k : ℕ} {m : Fin (2 ^ k)} {b : Fin 2}
    (hm : 2 * m.val + b.val < 2 ^ (k + 1)) {i : ℕ} :
    CantorDyadicGroup.dyadicEnumRep (k + 1) ⟨2 * m.val + b.val, hm⟩ i =
      if i = k then (if b.val = 1 then 1 else 0)
      else CantorDyadicGroup.dyadicEnumRep k m i := by
  rw [CantorDyadicGroup.dyadicEnumRep_def, CantorDyadicGroup.dyadicEnumRep_def,
    CantorDyadicGroup.ofSeq_apply, CantorDyadicGroup.ofSeq_apply]
  rcases lt_trichotomy i k with hik | rfl | hik
  · have hik1 : i < k + 1 := Nat.lt_succ_of_lt hik
    have hne : i ≠ k := hik.ne
    have hshift : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
    have hdiv : (2 * m.val + b.val) / 2 = m.val := by have := b.isLt; omega
    simp only [hne, ↓reduceIte, hik, hik1, hshift, Nat.testBit_succ, hdiv]
  · simp only [Nat.lt_succ_self, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
    have hmod : (2 * m.val + b.val) % 2 = b.val := by have := b.isLt; omega
    rw [hmod]
    rcases fin2_cases b with rfl | rfl <;> simp
  · have h1 : ¬ (i < k + 1) := by omega
    have h2 : ¬ (i < k) := by omega
    simp [hik.ne', h1, h2]

private theorem walsh_dyadicEnumRep_subdiv_lt {k n : ℕ} (hn : n < 2 ^ k)
    {m : Fin (2 ^ k)} {b : Fin 2} (hm : 2 * m.val + b.val < 2 ^ (k + 1)) :
    CantorDyadicGroup.walsh n
        (CantorDyadicGroup.dyadicEnumRep (k + 1) ⟨2 * m.val + b.val, hm⟩) =
      CantorDyadicGroup.walsh n (CantorDyadicGroup.dyadicEnumRep k m) := by
  rw [CantorDyadicGroup.walsh_eq_prod_of_lt_two_pow hn,
    CantorDyadicGroup.walsh_eq_prod_of_lt_two_pow hn]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  simp only [dyadicEnumRep_subdiv_apply hm, hik.ne, ↓reduceIte]

private theorem walsh_dyadicEnumRep_subdiv_sum {k n : ℕ} (hn_lo : 2 ^ k ≤ n)
    (hn_hi : n < 2 ^ (k + 1)) {m : Fin (2 ^ k)}
    (hm0 : 2 * m.val + (0 : Fin 2).val < 2 ^ (k + 1))
    (hm1 : 2 * m.val + (1 : Fin 2).val < 2 ^ (k + 1)) :
    CantorDyadicGroup.walsh n
        (CantorDyadicGroup.dyadicEnumRep (k + 1) ⟨2 * m.val + (0 : Fin 2).val, hm0⟩) +
      CantorDyadicGroup.walsh n
        (CantorDyadicGroup.dyadicEnumRep (k + 1) ⟨2 * m.val + (1 : Fin 2).val, hm1⟩) = 0 := by
  have hsub : n - 2 ^ k < 2 ^ k := by
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  rw [CantorDyadicGroup.walsh_eq_prod_of_lt_two_pow hn_hi,
    CantorDyadicGroup.walsh_eq_prod_of_lt_two_pow hn_hi,
    Finset.prod_range_succ, Finset.prod_range_succ]
  have hprefix :
      ∏ i ∈ Finset.range k, (-1 : ℝ) ^ (((n / 2 ^ i) % 2) *
        (CantorDyadicGroup.dyadicEnumRep (k + 1)
          ⟨2 * m.val + (0 : Fin 2).val, hm0⟩ i).val) =
      ∏ i ∈ Finset.range k, (-1 : ℝ) ^ (((n / 2 ^ i) % 2) *
        (CantorDyadicGroup.dyadicEnumRep (k + 1)
          ⟨2 * m.val + (1 : Fin 2).val, hm1⟩ i).val) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik := (Finset.mem_range.mp hi).ne
    simp only [dyadicEnumRep_subdiv_apply hm0, dyadicEnumRep_subdiv_apply hm1, hik, ↓reduceIte]
  have hbit : (n / 2 ^ k) % 2 = 1 := by
    have hdiv : n / 2 ^ k = 1 := by
      have : n = (n - 2 ^ k) + 1 * 2 ^ k := by omega
      rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hsub, zero_add]
    rw [hdiv]
  have hx0' := dyadicEnumRep_subdiv_apply hm0 (i := k)
  have hx1' := dyadicEnumRep_subdiv_apply hm1 (i := k)
  have hx0 : (CantorDyadicGroup.dyadicEnumRep (k + 1)
      ⟨2 * m.val + (0 : Fin 2).val, hm0⟩ k).val = 0 := by
    rw [hx0']; simp
  have hx1 : (CantorDyadicGroup.dyadicEnumRep (k + 1)
      ⟨2 * m.val + (1 : Fin 2).val, hm1⟩ k).val = 1 := by
    rw [hx1']; simp; rfl
  rw [← hprefix, hbit, hx0, hx1]
  norm_num

private theorem dyadicEnumRep_subdivIdx_eq {d : ℕ} (k : Fin d → ℕ)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) (l₀ : Fin d) (b : Fin 2)
    (hpow : 2 * (m l₀).val + b.val < 2 ^ (k l₀ + 1)) (l : Fin d) :
    CantorDyadicGroup.dyadicEnumRep (Function.update k l₀ (k l₀ + 1) l)
        (subdivIdx k m l₀ b l) =
      if l = l₀ then CantorDyadicGroup.dyadicEnumRep (k l₀ + 1) ⟨2 * (m l₀).val + b.val, hpow⟩
      else CantorDyadicGroup.dyadicEnumRep (k l) (m l) := by
  ext i
  rw [CantorDyadicGroup.dyadicEnumRep_def, CantorDyadicGroup.ofSeq_apply]
  by_cases h : l = l₀
  · subst h
    simp only [↓reduceIte, CantorDyadicGroup.dyadicEnumRep_def, CantorDyadicGroup.ofSeq_apply,
      subdivIdx_self, Function.update_self]
  · simp only [h, ↓reduceIte, CantorDyadicGroup.dyadicEnumRep_def, CantorDyadicGroup.ofSeq_apply,
      subdivIdx_of_ne k m b h, Function.update_of_ne h]

/-- The quasimeasure `τ` canonically generated by a Walsh series `c` via `(2.10)` (`Eq:Canon-Iso`),
satisfying `τ(Δ^{(k)}_m) = ∏ l, 2^{-k l} ∑_{n < 2^k} c_n W_n(Δ^{(k)}_m)`. -/
noncomputable def generatedQuasimeasure {d : ℕ} (c : WalshSeries d) : Quasimeasure d where
  toBox k m :=
    (∏ l : Fin d, (2 : ℂ)⁻¹ ^ k l) *
      ∑ n ∈ Fintype.piFinset (fun l ↦ Finset.range (2 ^ k l)),
        c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep (k l) (m l))
  subdiv k m l₀ := by
    have hpow : ∀ b : Fin 2, 2 * (m l₀).val + b.val < 2 ^ (k l₀ + 1) := fun b ↦ by
      have hm := (m l₀).isLt; have hb := b.isLt; rw [pow_succ']; omega
    have hrep : ∀ (b : Fin 2) (l : Fin d),
        CantorDyadicGroup.dyadicEnumRep (Function.update k l₀ (k l₀ + 1) l)
          (subdivIdx k m l₀ b l) =
        if l = l₀ then
          CantorDyadicGroup.dyadicEnumRep (k l₀ + 1) ⟨2 * (m l₀).val + b.val, hpow b⟩
        else CantorDyadicGroup.dyadicEnumRep (k l) (m l) :=
      fun b l ↦ dyadicEnumRep_subdivIdx_eq k m l₀ b (hpow b) l
    have hprod_factor :
        (∏ l : Fin d, (2 : ℂ)⁻¹ ^ Function.update k l₀ (k l₀ + 1) l) =
        (2 : ℂ)⁻¹ * (∏ l : Fin d, (2 : ℂ)⁻¹ ^ k l) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀), Function.update_self, pow_succ']
      have hrest :
          ∏ l ∈ Finset.univ.erase l₀, (2 : ℂ)⁻¹ ^ Function.update k l₀ (k l₀ + 1) l =
          ∏ l ∈ Finset.univ.erase l₀, (2 : ℂ)⁻¹ ^ k l :=
        Finset.prod_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hrest]; ring
    simp_rw [hprod_factor]
    rw [← mul_add, mul_comm (2 : ℂ)⁻¹, mul_assoc]
    congr 1
    let S0 := Fintype.piFinset (fun l ↦ Finset.range (2 ^ k l))
    let S1 := Fintype.piFinset (fun l ↦ Finset.range (2 ^ Function.update k l₀ (k l₀ + 1) l))
    have hS0_sub : S0 ⊆ S1 := by
      intro n hn
      rw [Fintype.mem_piFinset] at hn ⊢
      intro l
      by_cases h : l = l₀
      · subst h
        rw [Function.update_self, Finset.mem_range]
        exact (Finset.mem_range.mp (hn l)).trans
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      · rw [Function.update_of_ne h]; exact hn l
    rw [← Finset.sum_sdiff hS0_sub, ← Finset.sum_sdiff hS0_sub]
    have hlow : ∀ b : Fin 2,
        ∑ n ∈ S0, c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ b l)) =
        ∑ n ∈ S0, c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep (k l) (m l)) := by
      intro b
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      congr 1
      simp only [walshVec_def]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [hrep b l]
      by_cases h : l = l₀
      · subst h
        simp only [↓reduceIte]
        exact congrArg Complex.ofReal
          (walsh_dyadicEnumRep_subdiv_lt (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn l))
            (hpow b))
      · simp [h]
    have hhigh :
        ∑ n ∈ S1 \ S0, (c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ 0 l)) +
          c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ 1 l))) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hn
      rcases hn with ⟨hn1, hn0⟩
      push Not at hn0
      obtain ⟨l', hl'⟩ := hn0
      have hl'eq : l' = l₀ := by
        by_contra hne
        have hmem := hn1 l'
        rw [Function.update_of_ne hne] at hmem
        exact hl' hmem
      subst hl'eq
      have hn_lo : 2 ^ k l' ≤ n l' := by simpa [Finset.mem_range] using hl'
      have hn_hi : n l' < 2 ^ (k l' + 1) := by
        have := hn1 l'; rw [Function.update_self, Finset.mem_range] at this; exact this
      have hprod_other : ∀ b : Fin 2,
          (∏ l ∈ Finset.univ.erase l', (CantorDyadicGroup.walsh (n l)
            (CantorDyadicGroup.dyadicEnumRep (Function.update k l' (k l' + 1) l)
              (subdivIdx k m l' b l)) : ℂ)) =
          ∏ l ∈ Finset.univ.erase l', (CantorDyadicGroup.walsh (n l)
            (CantorDyadicGroup.dyadicEnumRep (k l) (m l)) : ℂ) := fun b ↦
        Finset.prod_congr rfl fun l hl ↦ by
          have hne := Finset.ne_of_mem_erase hl
          simp only [hrep b l, hne, ↓reduceIte]
      simp only [walshVec_def]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l'),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l'), hprod_other 0, hprod_other 1,
        hrep 0 l', hrep 1 l']
      simp only [↓reduceIte]
      have hsum0 := walsh_dyadicEnumRep_subdiv_sum hn_lo hn_hi (hpow 0) (hpow 1)
      have hsumC :
          (CantorDyadicGroup.walsh (n l') (CantorDyadicGroup.dyadicEnumRep (k l' + 1)
            ⟨2 * (m l').val + (0 : Fin 2).val, hpow 0⟩) : ℂ) +
          (CantorDyadicGroup.walsh (n l') (CantorDyadicGroup.dyadicEnumRep (k l' + 1)
            ⟨2 * (m l').val + (1 : Fin 2).val, hpow 1⟩) : ℂ) = 0 := by
        exact_mod_cast hsum0
      linear_combination (c n * ∏ l ∈ Finset.univ.erase l', (CantorDyadicGroup.walsh (n l)
        (CantorDyadicGroup.dyadicEnumRep (k l) (m l)) : ℂ)) * hsumC
    have hadd_split :
        (∑ n ∈ S1 \ S0, c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ 0 l)) +
          ∑ n ∈ S0, c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ 0 l))) +
        (∑ n ∈ S1 \ S0, c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ 1 l)) +
          ∑ n ∈ S0, c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ 1 l))) =
        2 * ∑ n ∈ S0, c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep (k l) (m l)) := by
      rw [hlow 0, hlow 1]
      have hsum_sdiff := Finset.sum_add_distrib (s := S1 \ S0)
        (f := fun n ↦ c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ 0 l)))
        (g := fun n ↦ c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep
          (Function.update k l₀ (k l₀ + 1) l) (subdivIdx k m l₀ 1 l)))
      linear_combination hhigh - hsum_sdiff
    rw [hadd_split, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

theorem generatedQuasimeasure_toBox {d : ℕ} (c : WalshSeries d) (k : Fin d → ℕ)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    (generatedQuasimeasure c).toBox k m =
      (∏ l : Fin d, (2 : ℂ)⁻¹ ^ k l) *
        ∑ n ∈ Fintype.piFinset (fun l ↦ Finset.range (2 ^ k l)),
          c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep (k l) (m l)) := by
  unfold generatedQuasimeasure; rfl

theorem generatedQuasimeasure_onCube {d : ℕ} (c : WalshSeries d) (k : ℕ)
    (m : Fin d → Fin (2 ^ k)) :
    (generatedQuasimeasure c).onCube k m =
      (2 : ℂ)⁻¹ ^ (k * d) *
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
          c n * walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)) := by
  rw [Quasimeasure.onCube_def, generatedQuasimeasure_toBox, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]

/-- The support `supp τ` of a quasimeasure `τ`: complement of the union of all dyadic cubes
`Δ^{(k)}_m` on which `τ` vanishes on every subcube `Δ^{(r)}_{m'} ⊆ Δ^{(k)}_m`. -/
def quasimeasureSupp {d : ℕ} (τ : Quasimeasure d) : Set (DyadicVec d) :=
  (⋃ (k : ℕ) (m : Fin d → Fin (2 ^ k))
    (_ : ∀ (r : ℕ) (m' : Fin d → Fin (2 ^ r)),
      dyadicCube r m' ⊆ dyadicCube k m → τ.onCube r m' = 0), dyadicCube k m)ᶜ

theorem quasimeasureSupp_def {d : ℕ} (τ : Quasimeasure d) :
    quasimeasureSupp τ =
      (⋃ (k : ℕ) (m : Fin d → Fin (2 ^ k))
        (_ : ∀ (r : ℕ) (m' : Fin d → Fin (2 ^ r)),
          dyadicCube r m' ⊆ dyadicCube k m → τ.onCube r m' = 0), dyadicCube k m)ᶜ := by
  unfold quasimeasureSupp; rfl

theorem quasimeasureSupp_isClosed {d : ℕ} (τ : Quasimeasure d) :
    IsClosed (quasimeasureSupp τ) := by
  rw [quasimeasureSupp_def, isClosed_compl_iff]
  exact isOpen_iUnion fun k ↦ isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ dyadicCube_isOpen k m

/-- Multi-valued contraction operator `C_q(g)` from Section 2.2.7:
elements `g̃` whose coordinates shifted by `q` agree with `g`. -/
def contraction (q : ℕ) (g : CantorDyadicGroup) : Set CantorDyadicGroup :=
  {g' : CantorDyadicGroup | ∀ k : ℕ, g' (k + q) = g k}

theorem contraction_def (q : ℕ) (g : CantorDyadicGroup) :
    contraction q g = {g' : CantorDyadicGroup | ∀ k : ℕ, g' (k + q) = g k} := by
  unfold contraction; rfl

@[simp]
theorem mem_contraction {q : ℕ} {g g' : CantorDyadicGroup} :
    g' ∈ contraction q g ↔ ∀ k : ℕ, g' (k + q) = g k := by
  rw [contraction_def]; rfl

/-- Repair of `(2.13)` (`r_2`): for `q ≤ p`, `C_q(g) ⊆ C_p(x)` holds iff `g ∈ C_{p - q}(x)`. -/
theorem contraction_subset_contraction_iff {q p : ℕ} (hqp : q ≤ p) (g x : CantorDyadicGroup) :
    contraction q g ⊆ contraction p x ↔ g ∈ contraction (p - q) x := by
  constructor
  · intro h k
    let g' : CantorDyadicGroup := CantorDyadicGroup.ofSeq fun i ↦
      if i < q then 0 else g (i - q)
    have hg' : g' ∈ contraction q g := fun j ↦ by
      simp [g', show ¬ (j + q < q) by omega]
    have hx' : g' ∈ contraction p x := h hg'
    have hxp := hx' k
    simp only [g', CantorDyadicGroup.ofSeq_apply, show ¬ (k + p < q) by omega, ↓reduceIte] at hxp
    rwa [show k + p - q = k + (p - q) by omega] at hxp
  · intro h g' hg' k
    have hk1 := hg' (k + (p - q))
    rw [show k + (p - q) + q = k + p by omega] at hk1
    exact hk1.trans (h k)

/-- Equivalent intersection form of `(2.13)` (`r_2`): for `q ≤ p`,
`(C_q(g) ∩ C_p(x)).Nonempty` holds iff `g ∈ C_{p - q}(x)`. -/
theorem contraction_inter_nonempty_iff {q p : ℕ} (hqp : q ≤ p) (g x : CantorDyadicGroup) :
    (contraction q g ∩ contraction p x).Nonempty ↔ g ∈ contraction (p - q) x := by
  constructor
  · rintro ⟨g', hg', hx'⟩ k
    have := (hg' (k + (p - q))).symm
    rw [show k + (p - q) + q = k + p by omega] at this
    exact this.trans (hx' k)
  · intro h
    let g' : CantorDyadicGroup := CantorDyadicGroup.ofSeq fun i ↦
      if i < q then 0 else g (i - q)
    refine ⟨g', fun k ↦ ?_, (contraction_subset_contraction_iff hqp g x).mpr h fun k ↦ ?_⟩
    · simp [g', show ¬ (k + q < q) by omega]
    · simp [g', show ¬ (k + q < q) by omega]

/-- Generalized Dirichlet set `WD^d(N) = ⋂ i, {g ∈ G^d | W_{N i}(g) = 1}` from `(1.1)`. -/
def dirichletSet {d : ℕ} (N : ℕ → Fin d → ℕ) : Set (DyadicVec d) :=
  {g : DyadicVec d | ∀ i : ℕ, walshVec (N i) g = 1}

theorem dirichletSet_def {d : ℕ} (N : ℕ → Fin d → ℕ) :
    dirichletSet N = {g : DyadicVec d | ∀ i : ℕ, walshVec (N i) g = 1} := by
  unfold dirichletSet; rfl

@[simp]
theorem mem_dirichletSet {d : ℕ} {N : ℕ → Fin d → ℕ} {g : DyadicVec d} :
    g ∈ dirichletSet N ↔ ∀ i : ℕ, walshVec (N i) g = 1 := by
  rw [dirichletSet_def]; rfl

theorem continuous_walshVec {d : ℕ} (n : Fin d → ℕ) : Continuous (walshVec n) := by
  have heq : walshVec n = fun g ↦ ∏ l : Fin d, (CantorDyadicGroup.walsh (n l) (g l) : ℂ) :=
    funext fun g ↦ walshVec_def n g
  rw [heq]
  have hcoord : ∀ l : Fin d,
      Continuous (fun g : DyadicVec d ↦ (CantorDyadicGroup.walsh (n l) (g l) : ℂ)) := fun l ↦
    Complex.continuous_ofReal.comp
      ((CantorDyadicGroup.continuous_walsh _).comp (continuous_apply l))
  have hfin : ∀ (s : Finset (Fin d)),
      Continuous (fun g : DyadicVec d ↦
        ∏ l ∈ s, (CantorDyadicGroup.walsh (n l) (g l) : ℂ)) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert a s has ih =>
      simp only [Finset.prod_insert has]
      exact (hcoord a).mul ih
  exact hfin Finset.univ

theorem dirichletSet_isClosed {d : ℕ} (N : ℕ → Fin d → ℕ) :
    IsClosed (dirichletSet N) := by
  have heq : dirichletSet N = ⋂ i : ℕ, (walshVec (N i)) ⁻¹' {1} := by
    ext g; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuous_walshVec (N i))

/-- Dyadic diagonal-type plane `Q_{m, q}` from `(3.1)` (`R_m`), where `q : Fin (d - m) → ℕ` and
the coordinates are split by an arbitrary partition `e : Fin d ≃ Fin (d - m) ⊕ Fin m`.
Formalized via common preimage `(⋂ a, C_{q a}(g^{j_a})).Nonempty`, matching `(2.13)` and `(3.1)`
for distinct shifts. -/
def dyadicPlaneQ {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (q : Fin (d - m) → ℕ) :
    Set (DyadicVec d) :=
  {g : DyadicVec d | (⋂ a : Fin (d - m), contraction (q a) (g (e.symm (.inl a)))).Nonempty}

theorem dyadicPlaneQ_def {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) (q : Fin (d - m) → ℕ) :
    dyadicPlaneQ e q =
      {g : DyadicVec d |
        (⋂ a : Fin (d - m), contraction (q a) (g (e.symm (.inl a)))).Nonempty} := by
  unfold dyadicPlaneQ; rfl

theorem mem_dyadicPlaneQ_iff {d m : ℕ} (hdm : 0 < d - m) (e : Fin d ≃ Fin (d - m) ⊕ Fin m)
    (q : Fin (d - m) → ℕ) (g : DyadicVec d) :
    g ∈ dyadicPlaneQ e q ↔ ∀ a b : Fin (d - m), q a ≤ q b →
      g (e.symm (.inl a)) ∈ contraction (q b - q a) (g (e.symm (.inl b))) := by
  rw [dyadicPlaneQ_def]
  constructor
  · rintro ⟨h, hh⟩ a b hab k
    simp only [Set.mem_iInter, mem_contraction] at hh
    have hha := hh a (k + (q b - q a))
    rw [show k + (q b - q a) + q a = k + q b by omega] at hha
    exact hha.symm.trans (hh b k)
  · intro h
    have hne : (Finset.univ : Finset (Fin (d - m))).Nonempty := ⟨⟨0, hdm⟩, Finset.mem_univ _⟩
    obtain ⟨a₀, _, ha₀⟩ := Finset.univ.exists_min_image q hne
    let hvec : CantorDyadicGroup := CantorDyadicGroup.ofSeq fun i ↦
      if i < q a₀ then 0 else g (e.symm (.inl a₀)) (i - q a₀)
    refine ⟨hvec, Set.mem_iInter.mpr fun b k ↦ ?_⟩
    have hle : q a₀ ≤ q b := ha₀ b (Finset.mem_univ b)
    have h1 : hvec (k + q b) = g (e.symm (.inl a₀)) (k + (q b - q a₀)) := by
      simp only [hvec, CantorDyadicGroup.ofSeq_apply, show ¬ (k + q b < q a₀) by omega, ↓reduceIte]
      congr 1; omega
    exact h1.trans (h a₀ b hle k)

/-- Dyadic diagonal plane `D_m` from `(3.2)` (`D_m`). -/
def dyadicPlaneD {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) : Set (DyadicVec d) :=
  {g : DyadicVec d | ∀ a b : Fin (d - m), g (e.symm (.inl a)) = g (e.symm (.inl b))}

theorem dyadicPlaneD_def {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    dyadicPlaneD e =
      {g : DyadicVec d | ∀ a b : Fin (d - m), g (e.symm (.inl a)) = g (e.symm (.inl b))} := by
  unfold dyadicPlaneD; rfl

@[simp]
theorem mem_dyadicPlaneD {d m : ℕ} {e : Fin d ≃ Fin (d - m) ⊕ Fin m} {g : DyadicVec d} :
    g ∈ dyadicPlaneD e ↔ ∀ a b : Fin (d - m), g (e.symm (.inl a)) = g (e.symm (.inl b)) := by
  rw [dyadicPlaneD_def]; rfl

/-- Dyadic coordinate-parallel plane `P_m` from `(3.3)` (`P_m`). -/
def dyadicPlaneP {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) : Set (DyadicVec d) :=
  {g : DyadicVec d | ∀ a : Fin (d - m), g (e.symm (.inl a)) = 0}

theorem dyadicPlaneP_def {d m : ℕ} (e : Fin d ≃ Fin (d - m) ⊕ Fin m) :
    dyadicPlaneP e = {g : DyadicVec d | ∀ a : Fin (d - m), g (e.symm (.inl a)) = 0} := by
  unfold dyadicPlaneP; rfl

@[simp]
theorem mem_dyadicPlaneP {d m : ℕ} {e : Fin d ≃ Fin (d - m) ⊕ Fin m} {g : DyadicVec d} :
    g ∈ dyadicPlaneP e ↔ ∀ a : Fin (d - m), g (e.symm (.inl a)) = 0 := by
  rw [dyadicPlaneP_def]; rfl

/-- Coset `E ⊕ x` of a set `E ⊆ G^d` by `x : DyadicVec d`, matching `(3.4)` (`all`). -/
def dyadicSetCoset {d : ℕ} (E : Set (DyadicVec d)) (x : DyadicVec d) : Set (DyadicVec d) :=
  (fun g ↦ g + x) '' E

theorem dyadicSetCoset_def {d : ℕ} (E : Set (DyadicVec d)) (x : DyadicVec d) :
    dyadicSetCoset E x = (fun g ↦ g + x) '' E := by
  unfold dyadicSetCoset; rfl

@[simp]
theorem mem_dyadicSetCoset {d : ℕ} {E : Set (DyadicVec d)} {x g : DyadicVec d} :
    g ∈ dyadicSetCoset E x ↔ g + x ∈ E := by
  rw [dyadicSetCoset_def]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [add_assoc] using hh
  · intro hg
    exact ⟨g + x, hg, by simp [add_assoc]⟩

end Papers.arxiv_2603_00747
