module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Isotropic Hölder Smoothness Classes on Open Domains

Defines the isotropic Hölder norms and balls `ℋ^s(L; U)` on open neighborhoods
`U ⊆ EuclideanSpace ℝ (Fin d)` of the unit cube `[0, 1]^d`, following Section 2 of
Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`). Provides basic API lemmas for
evaluating multi-index partial derivatives, bounding derivatives and Hölder increments inside
`ℋ^s(L; U)`, and exhibiting membership of constants and smooth compactly supported linear
cutoff extensions.

## Main declarations

* `Papers.«arxiv-2609.08783».ellSmooth`, `alphaSmooth`: integer degree `⌈s⌉ - 1` and fractional
  Hölder exponent `s - ℓ_s ∈ (0, 1]`.
* `Papers.«arxiv-2609.08783».unitCube`, `openUnitCube`: `[0, 1]^d` and `(0, 1)^d` in
  `EuclideanSpace ℝ (Fin d)`, together with compactness, convexity, and `volume = 1`.
* `Papers.«arxiv-2609.08783».partialDeriv`: multi-index partial derivative `∂^ν g(x)`.
* `Papers.«arxiv-2609.08783».holderSeminorm`, `holderNorm`, `HolderBall`: the isotropic Hölder
  norm `‖g‖_{C^s(U)}` and ball `ℋ^s(L; U)`.
* `Papers.«arxiv-2609.08783».const_mem_holderBall`: constants `c` with `|c| ≤ L` lie in
  `ℋ^s(L; U)`.
* `Papers.«arxiv-2609.08783».exists_smooth_cutoff_linear_mem_holderBall`: smooth cutoff
  extension `x ↦ a₀ * x 0 * χ(x)` lying in `ℋ^s(L; U)`.

## Source correspondence

* `m.tex`, Section 2 (`sec:model`, lines 187--204, 216): Hölder classes `ℋ^s(L; U)` and
  nonemptiness `L ≥ 1`.
* `m.tex`, Appendix B.2 (line 2799): compactly supported cutoff extension `a₀ x₁ χ(x)`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Smoothness exponents -/

/-- Integer polynomial degree `ℓ_s = ⌈s⌉ - 1` associated to smoothness `s > 0`. -/
noncomputable def ellSmooth (s : ℝ) : ℕ :=
  Nat.ceil s - 1

/-- Fractional Hölder exponent `α_s = s - ℓ_s ∈ (0, 1]` associated to smoothness `s > 0`. -/
noncomputable def alphaSmooth (s : ℝ) : ℝ :=
  s - (ellSmooth s : ℝ)

lemma ellSmooth_def (s : ℝ) : ellSmooth s = Nat.ceil s - 1 := by rfl

lemma alphaSmooth_def (s : ℝ) : alphaSmooth s = s - (ellSmooth s : ℝ) := by rfl

/-- For `s > 0`, `ellSmooth s + 1 = Nat.ceil s`. -/
lemma ellSmooth_add_one_eq_ceil {s : ℝ} (hs : 0 < s) : ellSmooth s + 1 = Nat.ceil s := by
  have hpos : 0 < Nat.ceil s := Nat.ceil_pos.mpr hs
  rw [ellSmooth_def]
  omega

/-- For `s > 0`, `(ellSmooth s : ℝ) < s`. -/
lemma ellSmooth_lt {s : ℝ} (hs : 0 < s) : (ellSmooth s : ℝ) < s := by
  by_contra hle
  push Not at hle
  have hceil : Nat.ceil s ≤ ellSmooth s := Nat.ceil_le.mpr hle
  have hpos : 0 < Nat.ceil s := Nat.ceil_pos.mpr hs
  rw [ellSmooth_def] at hceil
  omega

/-- For `s > 0`, `0 < alphaSmooth s`. -/
lemma alphaSmooth_pos {s : ℝ} (hs : 0 < s) : 0 < alphaSmooth s := by
  rw [alphaSmooth_def]
  exact sub_pos.mpr (ellSmooth_lt hs)

/-- For `s > 0`, `alphaSmooth s ≤ 1`. -/
lemma alphaSmooth_le_one {s : ℝ} (hs : 0 < s) : alphaSmooth s ≤ 1 := by
  rw [alphaSmooth_def]
  have hle : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
  have hcast : ((ellSmooth s : ℝ) + 1) = (Nat.ceil s : ℝ) := by
    exact_mod_cast ellSmooth_add_one_eq_ceil hs
  linarith

/-- For `s > 1`, `1 ≤ ellSmooth s`. -/
lemma one_le_ellSmooth {s : ℝ} (hs : 1 < s) : 1 ≤ ellSmooth s := by
  have hceil : 1 < Nat.ceil s := Nat.lt_ceil.mpr (by exact_mod_cast hs)
  rw [ellSmooth_def]
  omega

/-- For an integer smoothness `k`, `ellSmooth k = k - 1`. -/
@[simp]
lemma ellSmooth_natCast (k : ℕ) : ellSmooth (k : ℝ) = k - 1 := by
  rw [ellSmooth_def, Nat.ceil_natCast]

/-- For an integer smoothness `k ≥ 1`, `alphaSmooth k = 1` (the `C^{k-1,1}` convention). -/
@[simp]
lemma alphaSmooth_natCast {k : ℕ} (hk : 1 ≤ k) : alphaSmooth (k : ℝ) = 1 := by
  rw [alphaSmooth_def, ellSmooth_natCast]
  have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  linarith

/-! ### 2. Unit cube in Euclidean space -/

/-- The closed unit cube `[0, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1}

/-- The open unit cube `(0, 1)^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Ioo (0 : ℝ) 1}

lemma unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1} := by rfl

lemma openUnitCube_def (d : ℕ) :
    openUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Ioo (0 : ℝ) 1} := by
  rfl

@[simp]
lemma mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1 := by rfl

@[simp]
lemma mem_openUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openUnitCube d ↔ ∀ j : Fin d, x j ∈ Set.Ioo (0 : ℝ) 1 := by rfl

lemma openUnitCube_subset_unitCube (d : ℕ) : openUnitCube d ⊆ unitCube d :=
  fun _ hx j => Set.Ioo_subset_Icc_self (hx j)

lemma isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  have h : unitCube d = ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x j) ⁻¹' Icc 0 1 := by
    ext x; simp [unitCube_def]
  rw [h]
  exact isClosed_iInter fun j => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)

lemma isBounded_unitCube (d : ℕ) : Bornology.IsBounded (unitCube d) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨Real.sqrt d, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi := mem_unitCube_iff.mp hx i
      rw [Real.norm_of_nonneg hxi.1]
      nlinarith [hxi.1, hxi.2]
    _ = d := by simp

lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_unitCube d) (isBounded_unitCube d)

lemma convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab j
  have hxj := hx j
  have hyj := hy j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [hxj.1, hyj.1], by nlinarith [hxj.2, hyj.2]⟩

lemma nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩

lemma isOpen_openUnitCube (d : ℕ) : IsOpen (openUnitCube d) := by
  have h :
      openUnitCube d = ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x j) ⁻¹' Ioo 0 1 := by
    ext x; simp [openUnitCube_def]
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ j)

lemma nonempty_openUnitCube (d : ℕ) : (openUnitCube d).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)), fun _ => ⟨by norm_num, by norm_num⟩⟩

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

lemma measurableSet_openUnitCube (d : ℕ) : MeasurableSet (openUnitCube d) :=
  (isOpen_openUnitCube d).measurableSet

lemma norm_sub_le_sqrt_of_mem_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) : ‖x - y‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi := hx i
      have hyi := hy i
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have habs : |x i - y i| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith [hxi.2, hyi.1], by linarith [hxi.1, hyi.2]⟩
      nlinarith [abs_le.mp habs]
    _ = d := by simp

/-- Lebesgue volume of `unitCube d` in `EuclideanSpace ℝ (Fin d)` equals `1`. -/
theorem volume_unitCube (d : ℕ) : (volume (unitCube d) : ℝ≥0∞) = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun _ => Icc (0 : ℝ) 1) =
      unitCube d := by
    ext x
    simp [unitCube_def, Pi.le_def, forall_and]
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp

/-! ### 3. Multi-index partial derivatives and Hölder balls -/

/-- Canonical tuple of standard basis vectors in `EuclideanSpace ℝ (Fin d)` corresponding to a
multi-index `ν : Fin d → ℕ`. -/
noncomputable def basisTuple {d : ℕ} (ν : Fin d → ℕ) :
    Fin (∑ j : Fin d, ν j) → EuclideanSpace ℝ (Fin d) :=
  fun k => EuclideanSpace.single (finSigmaFinEquiv.symm k).1 (1 : ℝ)

lemma basisTuple_def {d : ℕ} (ν : Fin d → ℕ) :
    basisTuple ν =
      fun k => EuclideanSpace.single (finSigmaFinEquiv.symm k).1 (1 : ℝ) := by rfl

lemma norm_basisTuple_apply {d : ℕ} (ν : Fin d → ℕ) (k : Fin (∑ j : Fin d, ν j)) :
    ‖basisTuple ν k‖ = 1 := by
  rw [basisTuple_def]
  simp [PiLp.norm_single]

/-- Multi-index partial derivative `∂^ν g(x)` for `g : EuclideanSpace ℝ (Fin d) → ℝ`. -/
noncomputable def partialDeriv {d : ℕ} (ν : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ (∑ j : Fin d, ν j) g x (basisTuple ν)

lemma partialDeriv_def {d : ℕ} (ν : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv ν g x = iteratedFDeriv ℝ (∑ j : Fin d, ν j) g x (basisTuple ν) := by rfl

private lemma iteratedFDeriv_zero_order_apply {d n : ℕ} (hn : n = 0)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n g x v = g x := by
  subst hn
  simp [iteratedFDeriv_zero_apply]

@[simp]
lemma partialDeriv_zero {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : partialDeriv 0 g x = g x := by
  rw [partialDeriv_def]
  exact iteratedFDeriv_zero_order_apply (by simp) g x (basisTuple 0)

lemma partialDeriv_const {d : ℕ} {ν : Fin d → ℕ} (hν : ν ≠ 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : partialDeriv ν (fun _ => c) x = 0 := by
  rw [partialDeriv_def]
  have hpos : 0 < ∑ j : Fin d, ν j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hν
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩
  have hne : (∑ j : Fin d, ν j) ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  rw [iteratedFDeriv_const_of_ne hne]
  simp

lemma partialDeriv_add {d : ℕ} (ν : Fin d → ℕ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (∑ j, ν j : ℕ) f x)
    (hg : ContDiffAt ℝ (∑ j, ν j : ℕ) g x) :
    partialDeriv ν (fun y => f y + g y) x = partialDeriv ν f x + partialDeriv ν g x := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
  have hadd := iteratedFDeriv_add_apply hf hg
  change (iteratedFDeriv ℝ (∑ j, ν j) (f + g) x) (basisTuple ν) =
    (iteratedFDeriv ℝ (∑ j, ν j) f x) (basisTuple ν) +
      (iteratedFDeriv ℝ (∑ j, ν j) g x) (basisTuple ν)
  simpa using congrFun (congrArg DFunLike.coe hadd) (basisTuple ν)

lemma partialDeriv_smul {d : ℕ} (ν : Fin d → ℕ) (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (∑ j, ν j : ℕ) f x) :
    partialDeriv ν (fun y => c * f y) x = c * partialDeriv ν f x := by
  rw [partialDeriv_def, partialDeriv_def]
  have hsmul := iteratedFDeriv_const_smul_apply' (a := c) hf
  simpa [smul_eq_mul] using congrFun (congrArg DFunLike.coe hsmul) (basisTuple ν)

/-- Finset of all multi-indices `ν : Fin d → ℕ` of order `∑ j, ν j ≤ k`. -/
noncomputable def multiIndexFinsetLe (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter fun ν => ∑ j, ν j ≤ k

/-- Finset of all multi-indices `ν : Fin d → ℕ` of exact order `∑ j, ν j = k`. -/
noncomputable def multiIndexFinsetEq (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter fun ν => ∑ j, ν j = k

@[simp]
lemma mem_multiIndexFinsetLe_iff {d k : ℕ} {ν : Fin d → ℕ} :
    ν ∈ multiIndexFinsetLe d k ↔ ∑ j, ν j ≤ k := by
  simp only [multiIndexFinsetLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  exact Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)) h)

@[simp]
lemma mem_multiIndexFinsetEq_iff {d k : ℕ} {ν : Fin d → ℕ} :
    ν ∈ multiIndexFinsetEq d k ↔ ∑ j, ν j = k := by
  simp only [multiIndexFinsetEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  exact Nat.lt_succ_of_le (h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

lemma zero_mem_multiIndexFinsetLe (d k : ℕ) : (0 : Fin d → ℕ) ∈ multiIndexFinsetLe d k :=
  mem_multiIndexFinsetLe_iff.mpr (by simp)

/-- `L^∞(U)` supremum norm of a scalar function `h : EuclideanSpace ℝ (Fin d) → ℝ` on `U`. -/
noncomputable def supNormOn {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun x => |h x|) '' U)

lemma supNormOn_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    supNormOn h U = sSup ((fun x => |h x|) '' U) := by rfl

lemma supNormOn_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ supNormOn h U := by
  rw [supNormOn_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ abs_nonneg _

/-- Set of Hölder difference quotients `|∂^ν g(x) - ∂^ν g(y)| / ‖x - y‖^{α_s}` on `U`. -/
def holderQuotientSet {d : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℕ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
    r = |partialDeriv ν g x - partialDeriv ν g y| / ‖x - y‖ ^ alphaSmooth s}

lemma holderQuotientSet_nonneg {d : ℕ} {s : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {ν : Fin d → ℕ} {r : ℝ}
    (hr : r ∈ holderQuotientSet s g U ν) : 0 ≤ r := by
  obtain ⟨x, _, y, _, _, rfl⟩ := hr
  positivity

/-- Hölder difference quotient supremum `[D^{ℓ_s} g]_{α_s; U}` across `|ν| = ℓ_s`. -/
noncomputable def holderSeminorm {d : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (multiIndexFinsetEq d (ellSmooth s)).fold max 0 fun ν =>
    sSup (holderQuotientSet s g U ν)

lemma holderSeminorm_def {d : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) :
    holderSeminorm s g U = (multiIndexFinsetEq d (ellSmooth s)).fold max 0 fun ν =>
      sSup (holderQuotientSet s g U ν) := by rfl

lemma holderSeminorm_nonneg {d : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ holderSeminorm s g U := by
  rw [holderSeminorm_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Isotropic `C^s(U)` Hölder norm `∑_{|ν| ≤ ℓ_s} ‖∂^ν g‖_{L^∞(U)} + [D^{ℓ_s} g]_{α_s; U}`. -/
noncomputable def holderNorm {d : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∑ ν ∈ multiIndexFinsetLe d (ellSmooth s), supNormOn (partialDeriv ν g) U) +
    holderSeminorm s g U

lemma holderNorm_def {d : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) :
    holderNorm s g U =
      (∑ ν ∈ multiIndexFinsetLe d (ellSmooth s), supNormOn (partialDeriv ν g) U) +
        holderSeminorm s g U := by rfl

lemma holderNorm_nonneg {d : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ holderNorm s g U := by
  rw [holderNorm_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => supNormOn_nonneg _ _)
    (holderSeminorm_nonneg s g U)

/-- Membership in the isotropic Hölder ball `ℋ^s(L; U)`: `g` is `C^{ℓ_s}` on `U` with bounded
partial derivatives up to order `ℓ_s`, `α_s`-Hölder `ℓ_s`-th derivatives, and `‖g‖_{C^s(U)} ≤ L`.
The `BddAbove` fields guard against totalized `sSup` defaults on `ℝ`. -/
structure MemHolderBall {d : ℕ} (s L : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ (ellSmooth s : ℕ∞ω) g U
  bdd_deriv : ∀ ν ∈ multiIndexFinsetLe d (ellSmooth s),
    BddAbove ((fun x => |partialDeriv ν g x|) '' U)
  bdd_holder : ∀ ν ∈ multiIndexFinsetEq d (ellSmooth s),
    BddAbove (holderQuotientSet s g U ν)
  norm_le : holderNorm s g U ≤ L

/-- The Hölder ball `ℋ^s(L; U)` as a set of functions `EuclideanSpace ℝ (Fin d) → ℝ`. -/
def HolderBall {d : ℕ} (s L : ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {g | MemHolderBall s L U g}

lemma mem_holderBall_iff {d : ℕ} {s L : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    g ∈ HolderBall s L U ↔ MemHolderBall s L U g := by rfl

theorem abs_partialDeriv_le_of_memHolderBall {d : ℕ} {s L : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ HolderBall s L U) {ν : Fin d → ℕ}
    (hν : ν ∈ multiIndexFinsetLe d (ellSmooth s))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    |partialDeriv ν g x| ≤ L := by
  have hmem : MemHolderBall s L U g := mem_holderBall_iff.mp hg
  have h1 : |partialDeriv ν g x| ≤ supNormOn (partialDeriv ν g) U :=
    le_csSup (hmem.bdd_deriv ν hν) ⟨x, hx, rfl⟩
  have h2 : supNormOn (partialDeriv ν g) U ≤
      ∑ μ ∈ multiIndexFinsetLe d (ellSmooth s), supNormOn (partialDeriv μ g) U :=
    Finset.single_le_sum (fun μ _ => supNormOn_nonneg (partialDeriv μ g) U) hν
  have h3 : ∑ μ ∈ multiIndexFinsetLe d (ellSmooth s), supNormOn (partialDeriv μ g) U ≤
      holderNorm s g U := by
    rw [holderNorm_def]
    exact le_add_of_nonneg_right (holderSeminorm_nonneg s g U)
  exact h1.trans (h2.trans (h3.trans hmem.norm_le))

theorem abs_le_of_memHolderBall {d : ℕ} {s L : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ HolderBall s L U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    |g x| ≤ L := by
  simpa using abs_partialDeriv_le_of_memHolderBall hg (zero_mem_multiIndexFinsetLe d _) hx

theorem abs_sub_partialDeriv_le_of_memHolderBall {d : ℕ} {s L : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ HolderBall s L U) {ν : Fin d → ℕ}
    (hν : ν ∈ multiIndexFinsetEq d (ellSmooth s))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U) :
    |partialDeriv ν g x - partialDeriv ν g y| ≤
      holderSeminorm s g U * ‖x - y‖ ^ alphaSmooth s := by
  have hmemB : MemHolderBall s L U g := mem_holderBall_iff.mp hg
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, abs_zero]
    exact mul_nonneg (holderSeminorm_nonneg s g U) (Real.rpow_nonneg (norm_nonneg _) _)
  have hmem : |partialDeriv ν g x - partialDeriv ν g y| / ‖x - y‖ ^ alphaSmooth s ∈
      holderQuotientSet s g U ν := ⟨x, hx, y, hy, hxy, rfl⟩
  have hq : |partialDeriv ν g x - partialDeriv ν g y| / ‖x - y‖ ^ alphaSmooth s ≤
      sSup (holderQuotientSet s g U ν) := le_csSup (hmemB.bdd_holder ν hν) hmem
  have hs : sSup (holderQuotientSet s g U ν) ≤ holderSeminorm s g U := by
    rw [holderSeminorm_def, Finset.le_fold_max]
    exact Or.inr ⟨ν, hν, le_rfl⟩
  have hnorm_pos : 0 < ‖x - y‖ ^ alphaSmooth s :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  exact (div_le_iff₀ hnorm_pos).mp (hq.trans hs)

theorem holderSeminorm_le_of_memHolderBall {d : ℕ} {s L : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ HolderBall s L U) : holderSeminorm s g U ≤ L := by
  have hmemB : MemHolderBall s L U g := mem_holderBall_iff.mp hg
  have hle : holderSeminorm s g U ≤ holderNorm s g U := by
    rw [holderNorm_def]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => supNormOn_nonneg _ _)
  exact hle.trans hmemB.norm_le

/-! ### 4. Constants and smooth cutoff extensions in `ℋ^s(L; U)` -/

theorem holderNorm_const {d : ℕ} (s c : ℝ) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : U.Nonempty) : holderNorm s (fun _ => c) U = |c| := by
  have hzero_sup : supNormOn (partialDeriv (0 : Fin d → ℕ) (fun _ => c)) U = |c| := by
    rw [supNormOn_def]
    have himg : (fun x => |partialDeriv (0 : Fin d → ℕ) (fun _ => c) x|) '' U = {|c|} := by
      ext r
      simp [partialDeriv_zero, hU]
    rw [himg, csSup_singleton]
  have hother_sup : ∀ ν ∈ multiIndexFinsetLe d (ellSmooth s), ν ≠ 0 →
      supNormOn (partialDeriv ν (fun _ => c)) U = 0 := by
    intro ν _ hν
    rw [supNormOn_def]
    have himg : (fun x => |partialDeriv ν (fun _ => c) x|) '' U ⊆ {0} := by
      rintro r ⟨x, _, rfl⟩
      simp [partialDeriv_const hν c x]
    have hle : sSup ((fun x => |partialDeriv ν (fun _ => c) x|) '' U) ≤ 0 := by
      rcases ((fun x => |partialDeriv ν (fun _ => c) x|) '' U).eq_empty_or_nonempty with he | hne
      · simp [he]
      · exact csSup_le hne fun r hr => by simp [Set.mem_singleton_iff.mp (himg hr)]
    exact le_antisymm hle (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ => hr ▸ abs_nonneg _)
  have hsem : holderSeminorm s (fun _ => c) U = 0 := by
    rw [holderSeminorm_def]
    refine le_antisymm ?_ (by rw [Finset.le_fold_max]; exact Or.inl le_rfl)
    rw [Finset.fold_max_le]
    refine ⟨le_rfl, fun ν _ => ?_⟩
    rcases (holderQuotientSet s (fun _ => c) U ν).eq_empty_or_nonempty with he | hne
    · simp [he]
    · refine csSup_le hne ?_
      rintro r ⟨x, _, y, _, _, rfl⟩
      by_cases hν : ν = 0
      · subst hν; simp
      · simp [partialDeriv_const hν c x, partialDeriv_const hν c y]
  rw [holderNorm_def, hsem, add_zero, Finset.sum_eq_single (0 : Fin d → ℕ)]
  · exact hzero_sup
  · intro ν hνmem hν0
    exact hother_sup ν hνmem hν0
  · intro h0
    exact absurd (zero_mem_multiIndexFinsetLe d (ellSmooth s)) h0

theorem const_mem_holderBall {d : ℕ} {s L : ℝ} (c : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : U.Nonempty) (hc : |c| ≤ L) :
    (fun _ => c) ∈ HolderBall s L U := by
  rw [mem_holderBall_iff]
  refine ⟨contDiffOn_const, ?_, ?_, ?_⟩
  · intro ν _
    refine ⟨|c|, ?_⟩
    rintro r ⟨x, _, rfl⟩
    by_cases hν : ν = 0
    · subst hν; simp
    · simp [partialDeriv_const hν c x]
  · intro ν _
    refine ⟨0, ?_⟩
    rintro r ⟨x, _, y, _, _, rfl⟩
    by_cases hν : ν = 0
    · subst hν; simp
    · simp [partialDeriv_const hν c x, partialDeriv_const hν c y]
  · rw [holderNorm_const s c hU]
    exact hc

/-- Scaling a `HolderBall` function by `a` scales its `C^s(U)` norm by `|a|`. -/
theorem smul_mem_holderBall {d : ℕ} {s L₀ L : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : g ∈ HolderBall s L₀ U)
    (a : ℝ) (haL : |a| * L₀ ≤ L) :
    (fun x => a * g x) ∈ HolderBall s L U := by
  have hgB : MemHolderBall s L₀ U g := mem_holderBall_iff.mp hg
  have hsmul_cd : ContDiffOn ℝ (ellSmooth s : ℕ∞ω) (fun x => a * g x) U :=
    contDiffOn_const.mul hgB.contDiffOn
  have hpart : ∀ ν ∈ multiIndexFinsetLe d (ellSmooth s), ∀ x ∈ U,
      partialDeriv ν (fun y => a * g y) x = a * partialDeriv ν g x := by
    intro ν hν x hx
    have hcdx : ContDiffAt ℝ (∑ j, ν j : ℕ) g x :=
      (hgB.contDiffOn.contDiffAt (hU.mem_nhds hx)).of_le
        (by exact_mod_cast mem_multiIndexFinsetLe_iff.mp hν)
    exact partialDeriv_smul ν a hcdx
  have hpart_eq : ∀ ν ∈ multiIndexFinsetEq d (ellSmooth s), ∀ x ∈ U,
      partialDeriv ν (fun y => a * g y) x = a * partialDeriv ν g x :=
    fun ν hν => hpart ν (mem_multiIndexFinsetLe_iff.mpr (mem_multiIndexFinsetEq_iff.mp hν).le)
  have hbdd_deriv : ∀ ν ∈ multiIndexFinsetLe d (ellSmooth s),
      BddAbove ((fun x => |partialDeriv ν (fun y => a * g y) x|) '' U) := by
    intro ν hν
    obtain ⟨M, hM⟩ := hgB.bdd_deriv ν hν
    refine ⟨|a| * M, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    dsimp only
    rw [hpart ν hν x hx, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) (abs_nonneg a)
  have hbdd_holder : ∀ ν ∈ multiIndexFinsetEq d (ellSmooth s),
      BddAbove (holderQuotientSet s (fun y => a * g y) U ν) := by
    intro ν hν
    obtain ⟨M, hM⟩ := hgB.bdd_holder ν hν
    refine ⟨|a| * M, ?_⟩
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    rw [hpart_eq ν hν x hx, hpart_eq ν hν y hy, ← mul_sub, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, y, hy, hxy, rfl⟩) (abs_nonneg a)
  have hsup_le : ∀ ν ∈ multiIndexFinsetLe d (ellSmooth s),
      supNormOn (partialDeriv ν (fun y => a * g y)) U ≤ |a| * supNormOn (partialDeriv ν g) U := by
    intro ν hν
    rw [supNormOn_def, supNormOn_def]
    rcases ((fun x => |partialDeriv ν (fun y => a * g y) x|) '' U).eq_empty_or_nonempty
        with he | hne
    · rw [he, Real.sSup_empty]
      exact mul_nonneg (abs_nonneg a) (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ abs_nonneg _)
    · refine csSup_le hne ?_
      rintro r ⟨x, hx, rfl⟩
      dsimp only
      rw [hpart ν hν x hx, abs_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup (hgB.bdd_deriv ν hν) ⟨x, hx, rfl⟩) (abs_nonneg a)
  have hsem_le : holderSeminorm s (fun y => a * g y) U ≤ |a| * holderSeminorm s g U := by
    rw [holderSeminorm_def, Finset.fold_max_le]
    refine ⟨mul_nonneg (abs_nonneg a) (holderSeminorm_nonneg s g U), fun ν hν => ?_⟩
    rcases (holderQuotientSet s (fun y => a * g y) U ν).eq_empty_or_nonempty with he | hne
    · rw [he, Real.sSup_empty]
      exact mul_nonneg (abs_nonneg a) (holderSeminorm_nonneg s g U)
    · refine csSup_le hne ?_
      rintro r ⟨x, hx, y, hy, hxy, rfl⟩
      rw [hpart_eq ν hν x hx, hpart_eq ν hν y hy, ← mul_sub, abs_mul, mul_div_assoc]
      have hq : |partialDeriv ν g x - partialDeriv ν g y| / ‖x - y‖ ^ alphaSmooth s ≤
          sSup (holderQuotientSet s g U ν) :=
        le_csSup (hgB.bdd_holder ν hν) ⟨x, hx, y, hy, hxy, rfl⟩
      have hs : sSup (holderQuotientSet s g U ν) ≤ holderSeminorm s g U := by
        rw [holderSeminorm_def, Finset.le_fold_max]
        exact Or.inr ⟨ν, hν, le_rfl⟩
      exact mul_le_mul_of_nonneg_left (hq.trans hs) (abs_nonneg a)
  have hnorm_le : holderNorm s (fun y => a * g y) U ≤ L := by
    calc
      holderNorm s (fun y => a * g y) U
          = (∑ ν ∈ multiIndexFinsetLe d (ellSmooth s),
              supNormOn (partialDeriv ν (fun y => a * g y)) U) +
            holderSeminorm s (fun y => a * g y) U := holderNorm_def _ _ _
      _ ≤ (∑ ν ∈ multiIndexFinsetLe d (ellSmooth s), |a| * supNormOn (partialDeriv ν g) U) +
            |a| * holderSeminorm s g U :=
          add_le_add (Finset.sum_le_sum fun ν hν => hsup_le ν hν) hsem_le
      _ = |a| * holderNorm s g U := by
          rw [← Finset.mul_sum, ← mul_add, holderNorm_def]
      _ ≤ |a| * L₀ := mul_le_mul_of_nonneg_left hgB.norm_le (abs_nonneg a)
      _ ≤ L := haL
  rw [mem_holderBall_iff]
  exact ⟨hsmul_cd, hbdd_deriv, hbdd_holder, hnorm_le⟩

/-- Smooth compactly supported linear cutoff extension: for any `1 ≤ d`, `0 < s`, `0 < L`,
and open `U ⊇ [0, 1]^d`, there exist `a₀ > 0` and `g ∈ ℋ^s(L; U)` such that
`g x = a₀ * x 0` on `[0, 1]^d` (used in `prop:raw-close-pair`, `m.tex:2799`). -/
theorem exists_smooth_cutoff_linear_mem_holderBall {d : ℕ} (hd : 1 ≤ d) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hKU : unitCube d ⊆ U) :
    ∃ a₀ : ℝ, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      0 < a₀ ∧ g ∈ HolderBall s L U ∧ ∀ x ∈ unitCube d, g x = a₀ * x ⟨0, hd⟩ := by
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, _⟩ :=
    (isCompact_unitCube d).exists_contDiff_cutoff hU hKU
  let i0 : Fin d := ⟨0, hd⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x i0 * χ x
  have hproj_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => x i0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i0).contDiff
  have hφ_cd : ContDiff ℝ ∞ φ := hproj_cd.mul hχ_cd
  have hφ_cpt : HasCompactSupport φ := hχ_cpt.mul_left
  have hcpt_partial : ∀ ν : Fin d → ℕ, HasCompactSupport (partialDeriv ν φ) := by
    intro ν
    refine hφ_cpt.isCompact.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_tsupport φ))
    intro x hx
    by_contra hnot
    have hnb : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have heq : iteratedFDeriv ℝ (∑ j, ν j) φ x =
        iteratedFDeriv ℝ (∑ j, ν j) (0 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      (hnb.iteratedFDeriv ℝ (∑ j, ν j)).eq_of_nhds
    apply hx
    rw [partialDeriv_def]
    exact (congrFun (congrArg DFunLike.coe heq) (basisTuple ν)).trans (by simp)
  have hbdd_deriv : ∀ ν ∈ multiIndexFinsetLe d (ellSmooth s),
      BddAbove ((fun x => |partialDeriv ν φ x|) '' U) := by
    intro ν _
    let k : ℕ := ∑ j, ν j
    have hcont : Continuous (partialDeriv ν φ) := by
      have hcd_k : ContDiff ℝ (k : ℕ∞ω) φ := hφ_cd.of_le (by simp)
      have hcont_eval : Continuous fun x => iteratedFDeriv ℝ k φ x (basisTuple ν) :=
        (hcd_k.continuous_iteratedFDeriv le_rfl).eval_const (basisTuple ν)
      rw [show partialDeriv ν φ = fun x => iteratedFDeriv ℝ k φ x (basisTuple ν) by
        ext x; rw [partialDeriv_def]]
      exact hcont_eval
    obtain ⟨M, hM⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport (hcpt_partial ν).norm
    exact ⟨M, by rintro r ⟨x, _, rfl⟩; exact hM ⟨x, rfl⟩⟩
  have hbdd_holder : ∀ ν ∈ multiIndexFinsetEq d (ellSmooth s),
      BddAbove (holderQuotientSet s φ U ν) := by
    intro ν _
    have hcd_p : ContDiff ℝ ∞ (partialDeriv ν φ) := by
      have hcd_it : ContDiff ℝ ∞ (iteratedFDeriv ℝ (∑ j, ν j) φ) :=
        hφ_cd.iteratedFDeriv_right (by simp)
      have hcd_app : ContDiff ℝ ∞
          (fun x => iteratedFDeriv ℝ (∑ j, ν j) φ x (basisTuple ν)) :=
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin (∑ j, ν j) => EuclideanSpace ℝ (Fin d)) ℝ
          (basisTuple ν)).contDiff.comp hcd_it
      rw [show partialDeriv ν φ = fun x =>
          iteratedFDeriv ℝ (∑ j, ν j) φ x (basisTuple ν) by
        ext x; rw [partialDeriv_def]]
      exact hcd_app
    have hcpt_p := hcpt_partial ν
    obtain ⟨M₀, hM₀⟩ := hcd_p.continuous.norm.bddAbove_range_of_hasCompactSupport hcpt_p.norm
    obtain ⟨M₁, hM₁⟩ :=
      (hcd_p.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
        (hcpt_p.fderiv ℝ).norm
    have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
    have hM₁_nn : 0 ≤ max M₁ 0 := le_max_right _ _
    let K : ℝ := max (max M₁ 0) (2 * max M₀ 0)
    have hK_nn : 0 ≤ K := le_trans hM₁_nn (le_max_left _ _)
    refine ⟨K, ?_⟩
    rintro r ⟨x, _, y, _, hxy, rfl⟩
    have hα_pos : 0 < alphaSmooth s := alphaSmooth_pos hs
    have hα_le : alphaSmooth s ≤ 1 := alphaSmooth_le_one hs
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hrpow_pos : 0 < ‖x - y‖ ^ alphaSmooth s := Real.rpow_pos_of_pos hnorm_pos _
    rw [div_le_iff₀ hrpow_pos]
    by_cases hle1 : ‖x - y‖ ≤ 1
    · have hmv : |partialDeriv ν φ x - partialDeriv ν φ y| ≤ max M₁ 0 * ‖x - y‖ := by
        have h := Convex.norm_image_sub_le_of_norm_fderiv_le (C := max M₁ 0)
          (fun z _ => (hcd_p.differentiable (by simp)).differentiableAt)
          (fun z _ => (hM₁ ⟨z, rfl⟩).trans (le_max_left M₁ 0)) convex_univ
          (Set.mem_univ y) (Set.mem_univ x)
        simpa [Real.norm_eq_abs] using h
      have hrp : ‖x - y‖ ≤ ‖x - y‖ ^ alphaSmooth s := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hnorm_pos hle1 hα_le
      calc
        |partialDeriv ν φ x - partialDeriv ν φ y|
            ≤ max M₁ 0 * ‖x - y‖ := hmv
        _ ≤ max M₁ 0 * ‖x - y‖ ^ alphaSmooth s := mul_le_mul_of_nonneg_left hrp hM₁_nn
        _ ≤ K * ‖x - y‖ ^ alphaSmooth s :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le
    · push Not at hle1
      have h1 : 1 ≤ ‖x - y‖ ^ alphaSmooth s :=
        Real.one_le_rpow hle1.le hα_pos.le
      have htri : |partialDeriv ν φ x - partialDeriv ν φ y| ≤ 2 * max M₀ 0 := by
        calc
          |partialDeriv ν φ x - partialDeriv ν φ y|
              ≤ |partialDeriv ν φ x| + |partialDeriv ν φ y| := abs_sub _ _
          _ ≤ max M₀ 0 + max M₀ 0 :=
              add_le_add ((hM₀ ⟨x, rfl⟩).trans (le_max_left _ _))
                ((hM₀ ⟨y, rfl⟩).trans (le_max_left _ _))
          _ = 2 * max M₀ 0 := by ring
      calc
        |partialDeriv ν φ x - partialDeriv ν φ y|
            ≤ 2 * max M₀ 0 := htri
        _ = (2 * max M₀ 0) * 1 := by ring
        _ ≤ (2 * max M₀ 0) * ‖x - y‖ ^ alphaSmooth s :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ K * ‖x - y‖ ^ alphaSmooth s :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le
  let L₀ : ℝ := holderNorm s φ U
  have hφ_mem : φ ∈ HolderBall s L₀ U :=
    mem_holderBall_iff.mpr ⟨(hφ_cd.of_le (by simp)).contDiffOn, hbdd_deriv, hbdd_holder, le_rfl⟩
  let a₀ : ℝ := L / (L₀ + 1)
  have hL₀_nn : 0 ≤ L₀ := holderNorm_nonneg s φ U
  have ha₀_pos : 0 < a₀ := div_pos hL (by linarith)
  have ha₀_bound : |a₀| * L₀ ≤ L := by
    rw [abs_of_pos ha₀_pos, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨a₀, fun x => a₀ * φ x, ha₀_pos, smul_mem_holderBall hU hφ_mem a₀ ha₀_bound, ?_⟩
  intro x hx
  have hχx : χ x = 1 := Set.mem_preimage.mp (interior_subset (hχ_one hx))
  simp [φ, hχx, i0]

end Papers.arxiv_2609_08783
