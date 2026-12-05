module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Yiming Liu, Yilun Tang, "On
   the Real Waring Rank of a Biharmonic Form", arXiv:2610.17565,
   https://arxiv.org/abs/2610.17565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus

/-!
# Cycloidal Regions, Special Unitary Traces, and Exceptional Loci

Formalizes the epicycloidal and hypocycloidal regions $\mathscr{E}_r$, $\mathscr{H}_r$,
$\mathscr{E}_r^{\mathrm{dist}}$, $\mathscr{H}_r^{\mathrm{dist}}$, their parametrizations
$\mu_r : \mathscr{M}_r \to \mathbb{C}$ and $\nu_r : \mathscr{N}_r \to \mathbb{C}$, the
identification of $\mathscr{H}_r$ with the set of traces of $r \times r$ special unitary matrices,
the cycloidal curves $\Gamma_r$ and $\Pi_r$, the exceptional parameter loci $\mathscr{X}_r$ and
$\mathscr{Y}_r$, inclusions, rotation invariance, compactness, and origin membership.

## Main declarations

- `paramM`, `paramN`, `epicycloidMap`, `hypocycloidMap`, `regionE`, `regionH`, `regionEDist`,
  `regionHDist`, `epicycloidParam`, `hypocycloidParam`, `epicycloidCurve`, `hypocycloidCurve`,
  `exceptionalX`, `exceptionalY`.
- `regionH_eq_range_trace_specialUnitaryGroup`.
- `regionH_subset_regionE`, `regionHDist_subset_regionEDist`, `regionEDist_subset_regionE`,
  `regionHDist_subset_regionH`, `exceptionalX_subset_paramM`, `exceptionalY_subset_paramN`.
- `mul_mem_regionE_iff`, `mul_mem_regionH_iff`, `mul_mem_regionEDist_iff`,
  `mul_mem_regionHDist_iff`, `mul_mem_epicycloidCurve_iff`, `mul_mem_hypocycloidCurve_iff`.
- `isCompact_paramM`, `isCompact_paramN`, `isCompact_regionE`, `isCompact_regionH`.
- `epicycloidCurve_eq_image_Icc`, `hypocycloidCurve_eq_image_Icc`,
  `epicycloidCurve_subset_regionE`, `hypocycloidCurve_subset_regionH`,
  `zero_mem_regionHDist`, `zero_mem_regionEDist`, `zero_mem_regionH`, `zero_mem_regionE`.
- `mem_epicycloidCurve_of_mem_exceptionalX`, `mem_hypocycloidCurve_of_mem_exceptionalY`.

## Source correspondence

`documents/section-03.tex` (`arXiv:2610.17565`):
- `\label{definition:regions}`: `regionE`, `regionH`, `regionEDist`, `regionHDist`.
- Remark on $\mathrm{SU}(r)$ traces (`section-03.tex:63-69`):
  `regionH_eq_range_trace_specialUnitaryGroup`.
- `\label{observation:region-inclusion}`: `regionH_subset_regionE`,
  `regionHDist_subset_regionEDist`, `regionEDist_subset_regionE`, `regionHDist_subset_regionH`.
- Remark after `\label{theorem:region-crit}`: `mul_mem_regionE_iff`, `mul_mem_regionH_iff`,
  `mul_mem_regionEDist_iff`, `mul_mem_regionHDist_iff`, `mul_mem_epicycloidCurve_iff`,
  `mul_mem_hypocycloidCurve_iff`.
- Section 3.2 preamble: `paramM`, `paramN`, `epicycloidMap`, `hypocycloidMap`,
  `isCompact_paramM`, `isCompact_paramN`, `isCompact_regionE`, `isCompact_regionH`.
- `\label{observation:cycloid}`: `epicycloidParam`, `hypocycloidParam`, `epicycloidCurve`,
  `hypocycloidCurve`, `exceptionalX`, `exceptionalY`, `mem_epicycloidCurve_of_mem_exceptionalX`,
  `mem_hypocycloidCurve_of_mem_exceptionalY`.
-/

public section

namespace Papers.arxiv_2610_17565

open Function Metric Set

/-! ### 1. Parameter Domains, Cycloid Maps, Regions, and Exceptional Sets -/

/-- The torus parameter domain of `(r + 1)`-tuples of unit-modulus complex numbers. -/
def paramM (r : ℕ) : Set (Fin (r + 1) → ℂ) :=
  { ω | ∀ j, ‖ω j‖ = 1 }

/-- Definitional expansion of `paramM`. -/
theorem paramM_def (r : ℕ) : paramM r = { ω | ∀ j, ‖ω j‖ = 1 } := by rfl

@[simp, grind =]
theorem mem_paramM_iff {r : ℕ} {ω : Fin (r + 1) → ℂ} :
    ω ∈ paramM r ↔ ∀ j, ‖ω j‖ = 1 := by exact Iff.rfl

/-- The special-unitary-trace parameter domain of `r`-tuples of unit-modulus complex numbers
whose product equals `1`. -/
def paramN (r : ℕ) : Set (Fin r → ℂ) :=
  { ω | (∀ j, ‖ω j‖ = 1) ∧ ∏ j, ω j = 1 }

/-- Definitional expansion of `paramN`. -/
theorem paramN_def (r : ℕ) : paramN r = { ω | (∀ j, ‖ω j‖ = 1) ∧ ∏ j, ω j = 1 } := by rfl

@[simp, grind =]
theorem mem_paramN_iff {r : ℕ} {ω : Fin r → ℂ} :
    ω ∈ paramN r ↔ (∀ j, ‖ω j‖ = 1) ∧ ∏ j, ω j = 1 := by exact Iff.rfl

/-- The epicycloid parametrization map `ω ↦ ∑ j, ω j - ∏ j, ω j` on `(r + 1)`-tuples. -/
def epicycloidMap (r : ℕ) (ω : Fin (r + 1) → ℂ) : ℂ :=
  ∑ j, ω j - ∏ j, ω j

/-- Definitional expansion of `epicycloidMap`. -/
theorem epicycloidMap_def (r : ℕ) :
    epicycloidMap r = fun ω ↦ ∑ j, ω j - ∏ j, ω j := by rfl

@[simp, grind =]
theorem epicycloidMap_apply (r : ℕ) (ω : Fin (r + 1) → ℂ) :
    epicycloidMap r ω = ∑ j, ω j - ∏ j, ω j := by rfl

/-- The hypocycloid parametrization map `ω ↦ ∑ j, ω j` on `r`-tuples. -/
def hypocycloidMap (r : ℕ) (ω : Fin r → ℂ) : ℂ :=
  ∑ j, ω j

/-- Definitional expansion of `hypocycloidMap`. -/
theorem hypocycloidMap_def (r : ℕ) :
    hypocycloidMap r = fun ω ↦ ∑ j, ω j := by rfl

@[simp, grind =]
theorem hypocycloidMap_apply (r : ℕ) (ω : Fin r → ℂ) :
    hypocycloidMap r ω = ∑ j, ω j := by rfl

/-- The compact epicycloidal region `epicycloidMap r '' paramM r`. -/
def regionE (r : ℕ) : Set ℂ :=
  epicycloidMap r '' paramM r

/-- Definitional expansion of `regionE`. -/
theorem regionE_def (r : ℕ) : regionE r = epicycloidMap r '' paramM r := by rfl

@[simp, grind =]
theorem mem_regionE_iff {r : ℕ} {T : ℂ} :
    T ∈ regionE r ↔ ∃ ω : Fin (r + 1) → ℂ, (∀ j, ‖ω j‖ = 1) ∧ ∑ j, ω j - ∏ j, ω j = T := by
  exact Iff.rfl

/-- The compact hypocycloidal region `hypocycloidMap r '' paramN r`. -/
def regionH (r : ℕ) : Set ℂ :=
  hypocycloidMap r '' paramN r

/-- Definitional expansion of `regionH`. -/
theorem regionH_def (r : ℕ) : regionH r = hypocycloidMap r '' paramN r := by rfl

@[simp, grind =]
theorem mem_regionH_iff {r : ℕ} {T : ℂ} :
    T ∈ regionH r ↔ ∃ ω : Fin r → ℂ, ((∀ j, ‖ω j‖ = 1) ∧ ∏ j, ω j = 1) ∧ ∑ j, ω j = T := by
  exact Iff.rfl

/-- The distinct-parameter epicycloidal region obtained by requiring `ω` to be injective. -/
def regionEDist (r : ℕ) : Set ℂ :=
  epicycloidMap r '' { ω ∈ paramM r | Injective ω }

/-- Definitional expansion of `regionEDist`. -/
theorem regionEDist_def (r : ℕ) :
    regionEDist r = epicycloidMap r '' { ω ∈ paramM r | Injective ω } := by rfl

@[simp, grind =]
theorem mem_regionEDist_iff {r : ℕ} {T : ℂ} :
    T ∈ regionEDist r ↔
      ∃ ω : Fin (r + 1) → ℂ, ((∀ j, ‖ω j‖ = 1) ∧ Injective ω) ∧ ∑ j, ω j - ∏ j, ω j = T := by
  exact Iff.rfl

/-- The distinct-parameter hypocycloidal region obtained by requiring `ω` to be injective. -/
def regionHDist (r : ℕ) : Set ℂ :=
  hypocycloidMap r '' { ω ∈ paramN r | Injective ω }

/-- Definitional expansion of `regionHDist`. -/
theorem regionHDist_def (r : ℕ) :
    regionHDist r = hypocycloidMap r '' { ω ∈ paramN r | Injective ω } := by rfl

@[simp, grind =]
theorem mem_regionHDist_iff {r : ℕ} {T : ℂ} :
    T ∈ regionHDist r ↔
      ∃ ω : Fin r → ℂ, (((∀ j, ‖ω j‖ = 1) ∧ ∏ j, ω j = 1) ∧ Injective ω) ∧ ∑ j, ω j = T := by
  exact Iff.rfl

/-- The standard parametrization of the `r`-cusped epicycloid curve. -/
noncomputable def epicycloidParam (r : ℕ) (t : ℝ) : ℂ :=
  ((r : ℂ) + 1) * Complex.exp (Complex.I * t) -
    Complex.exp (Complex.I * ((r : ℂ) + 1) * t)

/-- Definitional expansion of `epicycloidParam`. -/
theorem epicycloidParam_def (r : ℕ) :
    epicycloidParam r = fun t : ℝ ↦
      ((r : ℂ) + 1) * Complex.exp (Complex.I * t) -
        Complex.exp (Complex.I * ((r : ℂ) + 1) * t) := by rfl

@[simp, grind =]
theorem epicycloidParam_apply (r : ℕ) (t : ℝ) :
    epicycloidParam r t =
      ((r : ℂ) + 1) * Complex.exp (Complex.I * t) -
        Complex.exp (Complex.I * ((r : ℂ) + 1) * t) := by rfl

/-- The standard parametrization of the `r`-cusped hypocycloid curve. -/
noncomputable def hypocycloidParam (r : ℕ) (t : ℝ) : ℂ :=
  ((r : ℂ) - 1) * Complex.exp (Complex.I * t) +
    Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t))

/-- Definitional expansion of `hypocycloidParam`. -/
theorem hypocycloidParam_def (r : ℕ) :
    hypocycloidParam r = fun t : ℝ ↦
      ((r : ℂ) - 1) * Complex.exp (Complex.I * t) +
        Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t)) := by rfl

@[simp, grind =]
theorem hypocycloidParam_apply (r : ℕ) (t : ℝ) :
    hypocycloidParam r t =
      ((r : ℂ) - 1) * Complex.exp (Complex.I * t) +
        Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t)) := by rfl

/-- The `r`-cusped epicycloid curve `Set.range (epicycloidParam r)`. -/
noncomputable def epicycloidCurve (r : ℕ) : Set ℂ :=
  Set.range (epicycloidParam r)

/-- Definitional expansion of `epicycloidCurve`. -/
theorem epicycloidCurve_def (r : ℕ) :
    epicycloidCurve r = Set.range (epicycloidParam r) := by rfl

@[simp, grind =]
theorem mem_epicycloidCurve_iff {r : ℕ} {T : ℂ} :
    T ∈ epicycloidCurve r ↔
      ∃ t : ℝ, ((r : ℂ) + 1) * Complex.exp (Complex.I * t) -
        Complex.exp (Complex.I * ((r : ℂ) + 1) * t) = T := by
  exact Iff.rfl

/-- The `r`-cusped hypocycloid curve `Set.range (hypocycloidParam r)`. -/
noncomputable def hypocycloidCurve (r : ℕ) : Set ℂ :=
  Set.range (hypocycloidParam r)

/-- Definitional expansion of `hypocycloidCurve`. -/
theorem hypocycloidCurve_def (r : ℕ) :
    hypocycloidCurve r = Set.range (hypocycloidParam r) := by rfl

@[simp, grind =]
theorem mem_hypocycloidCurve_iff {r : ℕ} {T : ℂ} :
    T ∈ hypocycloidCurve r ↔
      ∃ t : ℝ, ((r : ℂ) - 1) * Complex.exp (Complex.I * t) +
        Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t)) = T := by
  exact Iff.rfl

/-- The exceptional parameter locus inside `paramM r` consisting of constant tuples and
permutations of `(p, q, ..., q)` with `q ^ r = 1`. -/
def exceptionalX (r : ℕ) : Set (Fin (r + 1) → ℂ) :=
  { ω ∈ paramM r |
    (∃ p : ℂ, ‖p‖ = 1 ∧ ∀ j, ω j = p) ∨
      ∃ (p q : ℂ) (j₀ : Fin (r + 1)),
        ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ q ^ r = 1 ∧ ω j₀ = p ∧ ∀ j ≠ j₀, ω j = q }

/-- Definitional expansion of `exceptionalX`. -/
theorem exceptionalX_def (r : ℕ) :
    exceptionalX r =
      { ω ∈ paramM r |
        (∃ p : ℂ, ‖p‖ = 1 ∧ ∀ j, ω j = p) ∨
          ∃ (p q : ℂ) (j₀ : Fin (r + 1)),
            ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ q ^ r = 1 ∧ ω j₀ = p ∧ ∀ j ≠ j₀, ω j = q } := by rfl

@[simp, grind =]
theorem mem_exceptionalX_iff {r : ℕ} {ω : Fin (r + 1) → ℂ} :
    ω ∈ exceptionalX r ↔
      (∀ j, ‖ω j‖ = 1) ∧
        ((∃ p : ℂ, ‖p‖ = 1 ∧ ∀ j, ω j = p) ∨
          ∃ (p q : ℂ) (j₀ : Fin (r + 1)),
            ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ q ^ r = 1 ∧ ω j₀ = p ∧ ∀ j ≠ j₀, ω j = q) := by
  exact Iff.rfl

/-- The exceptional parameter locus inside `paramN r` consisting of permutations of
`(p, ..., p, (p ^ (r - 1))⁻¹)`. -/
def exceptionalY (r : ℕ) : Set (Fin r → ℂ) :=
  { ω ∈ paramN r |
    ∃ (p : ℂ) (j₀ : Fin r),
      ‖p‖ = 1 ∧ ω j₀ = (p ^ (r - 1))⁻¹ ∧ ∀ j ≠ j₀, ω j = p }

/-- Definitional expansion of `exceptionalY`. -/
theorem exceptionalY_def (r : ℕ) :
    exceptionalY r =
      { ω ∈ paramN r |
        ∃ (p : ℂ) (j₀ : Fin r),
          ‖p‖ = 1 ∧ ω j₀ = (p ^ (r - 1))⁻¹ ∧ ∀ j ≠ j₀, ω j = p } := by rfl

@[simp, grind =]
theorem mem_exceptionalY_iff {r : ℕ} {ω : Fin r → ℂ} :
    ω ∈ exceptionalY r ↔
      ((∀ j, ‖ω j‖ = 1) ∧ ∏ j, ω j = 1) ∧
        ∃ (p : ℂ) (j₀ : Fin r),
          ‖p‖ = 1 ∧ ω j₀ = (p ^ (r - 1))⁻¹ ∧ ∀ j ≠ j₀, ω j = p := by
  exact Iff.rfl

/-! ### 2. Special Unitary Trace, Inclusions, Rotation Invariance, Compactness, and Origin -/

private lemma exists_notMem_finset_exp_I (S : Finset ℂ) :
    ∃ t : ℝ, Complex.exp (Complex.I * t) ∉ S := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hinj : InjOn f (Ioo 0 (2 * Real.pi)) := fun x hx y hy hxy ↦
    Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by simp) ⟨hx.1, hx.2.le⟩
      ⟨hy.1, hy.2.le⟩ (Subtype.ext (by simpa [f, Circle.coe_exp, mul_comm] using hxy))
  have hnot : ¬ f '' Ioo 0 (2 * Real.pi) ⊆ (S : Set ℂ) := fun hsub ↦
    ((Set.Ioo_infinite Real.two_pi_pos).image hinj) (S.finite_toSet.subset hsub)
  obtain ⟨_, ⟨t, _, rfl⟩, htS⟩ := not_subset.mp hnot
  exact ⟨t, htS⟩

private lemma exp_I_arg_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * Complex.arg z) = z := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  simpa [c, Circle.coe_exp, mul_comm] using congrArg Subtype.val (Circle.exp_arg c)

private lemma exp_I_mul_ne_one_of_pos_of_lt_two_pi {x : ℝ} (hx0 : 0 < |x|)
    (hxpi : |x| < 2 * Real.pi) : Complex.exp (Complex.I * x) ≠ 1 := by
  intro h
  have hc : Circle.exp x = 1 := Subtype.ext (by simpa [Circle.coe_exp, mul_comm] using h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hc
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have : x ≤ -(2 * Real.pi) := by rw [hn]; nlinarith [Real.two_pi_pos]
    linarith [(abs_lt.mp hxpi).1]
  · simp [hn] at hx0
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : 2 * Real.pi ≤ x := by rw [hn]; nlinarith [Real.two_pi_pos]
    linarith [(abs_lt.mp hxpi).2]

private lemma norm_eq_one_of_pow_eq_one {r : ℕ} {ζ : ℂ} (hr : 1 ≤ r) (hζ : ζ ^ r = 1) :
    ‖ζ‖ = 1 := by
  have hr0 : r ≠ 0 := by omega
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hr0).mp (by rw [← norm_pow, hζ, norm_one])

/-- The hypocycloidal region `regionH r` equals the set of traces of `r × r` special unitary
complex matrices. -/
theorem regionH_eq_range_trace_specialUnitaryGroup (r : ℕ) :
    regionH r =
      Set.range (fun M : Matrix.specialUnitaryGroup (Fin r) ℂ ↦
        Matrix.trace (M : Matrix (Fin r) (Fin r) ℂ)) := by
  ext T
  rw [mem_regionH_iff, Set.mem_range]
  constructor
  · rintro ⟨ω, ⟨hnorm, hprod⟩, rfl⟩
    let z : Fin r → Circle := fun j ↦ ⟨ω j, mem_sphere_zero_iff_norm.mpr (hnorm j)⟩
    let U : Matrix.unitaryGroup (Fin r) ℂ := TauCeti.unitaryTorusHom (Fin r) z
    have hUcoe : (U : Matrix (Fin r) (Fin r) ℂ) = Matrix.diagonal ω := by
      simpa [U, z] using TauCeti.coe_unitaryTorusHom z
    have hSU : (U : Matrix (Fin r) (Fin r) ℂ) ∈ Matrix.specialUnitaryGroup (Fin r) ℂ :=
      Matrix.mem_specialUnitaryGroup_iff.mpr
        ⟨U.2, by rw [hUcoe, Matrix.det_diagonal, hprod]⟩
    refine ⟨⟨(U : Matrix (Fin r) (Fin r) ℂ), hSU⟩, ?_⟩
    change Matrix.trace (U : Matrix (Fin r) (Fin r) ℂ) = ∑ j, ω j
    rw [hUcoe, Matrix.trace_diagonal]
  · rintro ⟨M, rfl⟩
    obtain ⟨hMU, hMdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp M.2
    let g : Matrix.unitaryGroup (Fin r) ℂ := ⟨(M : Matrix (Fin r) (Fin r) ℂ), hMU⟩
    obtain ⟨z, hconj⟩ := TauCeti.exists_isConj_unitaryTorusHom g
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj
    let ω : Fin r → ℂ := fun j ↦ (z j : ℂ)
    have hmul_inv :
        (u : Matrix (Fin r) (Fin r) ℂ) * ((u⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) = 1 := by
      simp
    have hinv_mul :
        ((u⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
          (u : Matrix (Fin r) (Fin r) ℂ) = 1 := by
      simp
    have hdiag :
        (u : Matrix (Fin r) (Fin r) ℂ) * (M : Matrix (Fin r) (Fin r) ℂ) *
          ((u⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
          Matrix.diagonal ω := by
      simpa [g, ω, TauCeti.coe_unitaryTorusHom] using congrArg Subtype.val hu
    refine ⟨ω, ⟨fun j ↦ Circle.norm_coe (z j), ?_⟩, ?_⟩
    · rw [← Matrix.det_diagonal, ← hdiag, Matrix.det_mul, Matrix.det_mul]
      calc (u : Matrix (Fin r) (Fin r) ℂ).det * (M : Matrix (Fin r) (Fin r) ℂ).det *
            ((u⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ).det
          = (M : Matrix (Fin r) (Fin r) ℂ).det *
              ((u : Matrix (Fin r) (Fin r) ℂ).det *
                ((u⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ).det) := by ring
        _ = 1 * ((u : Matrix (Fin r) (Fin r) ℂ) *
              ((u⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)).det := by
              rw [hMdet, ← Matrix.det_mul]
        _ = 1 := by rw [hmul_inv, Matrix.det_one, mul_one]
    · rw [← Matrix.trace_diagonal, ← hdiag, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        hinv_mul, Matrix.one_mul]

/-- The hypocycloidal region `regionH r` is contained in `regionE r`. -/
theorem regionH_subset_regionE (r : ℕ) : regionH r ⊆ regionE r := by
  rintro T hT
  rw [mem_regionH_iff] at hT
  obtain ⟨ω, ⟨hnorm, hprod⟩, rfl⟩ := hT
  refine ⟨Fin.snoc ω 1, fun j ↦ ?_, ?_⟩
  · induction j using Fin.lastCases with
    | last => simp
    | cast k => simpa using hnorm k
  · simp [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, hprod]

/-- The distinct-parameter hypocycloidal region `regionHDist r` is contained in
`regionEDist r`. -/
theorem regionHDist_subset_regionEDist (r : ℕ) : regionHDist r ⊆ regionEDist r := by
  rintro T hT
  rw [mem_regionHDist_iff] at hT
  obtain ⟨ω, ⟨⟨hnorm, hprod⟩, hinj⟩, rfl⟩ := hT
  obtain ⟨t, ht⟩ := exists_notMem_finset_exp_I (Finset.image ω Finset.univ)
  let z : ℂ := Complex.exp (Complex.I * t)
  have hz_not : ∀ j : Fin r, ω j ≠ z := fun j hj ↦
    ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  refine ⟨Fin.snoc ω z, ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
  · induction j using Fin.lastCases with
    | last => simp [z]
    | cast k => simpa using hnorm k
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hinj hij)
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact (hz_not i hij).elim
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact (hz_not j hij.symm).elim
    · rfl
  · simp [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, hprod]

/-- Every element of `regionEDist r` lies in `regionE r`. -/
theorem regionEDist_subset_regionE (r : ℕ) : regionEDist r ⊆ regionE r := by
  rintro T hT
  rw [mem_regionEDist_iff] at hT
  obtain ⟨ω, ⟨hnorm, _⟩, rfl⟩ := hT
  exact ⟨ω, hnorm, rfl⟩

/-- Every element of `regionHDist r` lies in `regionH r`. -/
theorem regionHDist_subset_regionH (r : ℕ) : regionHDist r ⊆ regionH r := by
  rintro T hT
  rw [mem_regionHDist_iff] at hT
  obtain ⟨ω, ⟨hω, _⟩, rfl⟩ := hT
  exact ⟨ω, hω, rfl⟩

/-- Every element of `exceptionalX r` lies in `paramM r`. -/
theorem exceptionalX_subset_paramM (r : ℕ) : exceptionalX r ⊆ paramM r :=
  fun _ h ↦ h.1

/-- Every element of `exceptionalY r` lies in `paramN r`. -/
theorem exceptionalY_subset_paramN (r : ℕ) : exceptionalY r ⊆ paramN r :=
  fun _ h ↦ h.1

private lemma mul_mem_iff_of_closed (S : Set ℂ) {r : ℕ} (hr : 1 ≤ r) {ζ T : ℂ}
    (hζ : ζ ^ r = 1) (hclosed : ∀ {ξ z : ℂ}, ξ ^ r = 1 → z ∈ S → ξ * z ∈ S) :
    ζ * T ∈ S ↔ T ∈ S := by
  refine ⟨fun h ↦ ?_, hclosed hζ⟩
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_eq_one_of_pow_eq_one hr hζ])
  have hinv : ζ⁻¹ * (ζ * T) ∈ S := hclosed (by rw [inv_pow, hζ, inv_one]) h
  rwa [inv_mul_cancel_left₀ hζ0] at hinv

/-- Rotation invariance of `regionE r` under multiplication by an `r`-th root of unity. -/
theorem mul_mem_regionE_iff {r : ℕ} {ζ T : ℂ} (hr : 1 ≤ r) (hζ : ζ ^ r = 1) :
    ζ * T ∈ regionE r ↔ T ∈ regionE r := by
  refine mul_mem_iff_of_closed (regionE r) hr hζ fun {ξ z} hξ hz ↦ ?_
  rw [mem_regionE_iff] at hz ⊢
  obtain ⟨ω, hω, rfl⟩ := hz
  refine ⟨fun j ↦ ξ * ω j, fun j ↦ by simp [norm_eq_one_of_pow_eq_one hr hξ, hω j], ?_⟩
  rw [← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_succ, hξ, one_mul, ← mul_sub]

/-- Rotation invariance of `regionH r` under multiplication by an `r`-th root of unity. -/
theorem mul_mem_regionH_iff {r : ℕ} {ζ T : ℂ} (hr : 1 ≤ r) (hζ : ζ ^ r = 1) :
    ζ * T ∈ regionH r ↔ T ∈ regionH r := by
  refine mul_mem_iff_of_closed (regionH r) hr hζ fun {ξ z} hξ hz ↦ ?_
  rw [mem_regionH_iff] at hz ⊢
  obtain ⟨ω, ⟨hω, hprod⟩, rfl⟩ := hz
  refine ⟨fun j ↦ ξ * ω j, ⟨fun j ↦ by simp [norm_eq_one_of_pow_eq_one hr hξ, hω j], ?_⟩,
    by rw [← Finset.mul_sum]⟩
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hξ,
    hprod, one_mul]

/-- Rotation invariance of `regionEDist r` under multiplication by an `r`-th root of unity. -/
theorem mul_mem_regionEDist_iff {r : ℕ} {ζ T : ℂ} (hr : 1 ≤ r) (hζ : ζ ^ r = 1) :
    ζ * T ∈ regionEDist r ↔ T ∈ regionEDist r := by
  refine mul_mem_iff_of_closed (regionEDist r) hr hζ fun {ξ z} hξ hz ↦ ?_
  have hnorm : ‖ξ‖ = 1 := norm_eq_one_of_pow_eq_one hr hξ
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by simp [hnorm])
  rw [mem_regionEDist_iff] at hz ⊢
  obtain ⟨ω, ⟨hω, hinj⟩, rfl⟩ := hz
  refine ⟨fun j ↦ ξ * ω j, ⟨fun j ↦ by simp [hnorm, hω j],
    fun i j hij ↦ hinj (mul_left_cancel₀ hξ0 hij)⟩, ?_⟩
  rw [← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_succ, hξ, one_mul, ← mul_sub]

/-- Rotation invariance of `regionHDist r` under multiplication by an `r`-th root of unity. -/
theorem mul_mem_regionHDist_iff {r : ℕ} {ζ T : ℂ} (hr : 1 ≤ r) (hζ : ζ ^ r = 1) :
    ζ * T ∈ regionHDist r ↔ T ∈ regionHDist r := by
  refine mul_mem_iff_of_closed (regionHDist r) hr hζ fun {ξ z} hξ hz ↦ ?_
  have hnorm : ‖ξ‖ = 1 := norm_eq_one_of_pow_eq_one hr hξ
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by simp [hnorm])
  rw [mem_regionHDist_iff] at hz ⊢
  obtain ⟨ω, ⟨⟨hω, hprod⟩, hinj⟩, rfl⟩ := hz
  refine ⟨fun j ↦ ξ * ω j, ⟨⟨fun j ↦ by simp [hnorm, hω j], ?_⟩,
    fun i j hij ↦ hinj (mul_left_cancel₀ hξ0 hij)⟩, by rw [← Finset.mul_sum]⟩
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hξ,
    hprod, one_mul]

/-- Rotation invariance of `epicycloidCurve r` under multiplication by an `r`-th root of
unity. -/
theorem mul_mem_epicycloidCurve_iff {r : ℕ} {ζ T : ℂ} (hr : 1 ≤ r) (hζ : ζ ^ r = 1) :
    ζ * T ∈ epicycloidCurve r ↔ T ∈ epicycloidCurve r := by
  refine mul_mem_iff_of_closed (epicycloidCurve r) hr hζ fun {ξ z} hξ hz ↦ ?_
  let α : ℝ := Complex.arg ξ
  have hα : Complex.exp (Complex.I * α) = ξ :=
    exp_I_arg_eq_of_norm_eq_one (norm_eq_one_of_pow_eq_one hr hξ)
  rw [mem_epicycloidCurve_iff] at hz ⊢
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t + α, ?_⟩
  have h1 : Complex.exp (Complex.I * ↑(t + α)) = Complex.exp (Complex.I * t) * ξ := by
    push_cast; rw [mul_add, Complex.exp_add, hα]
  have h2 : Complex.exp (Complex.I * ((r : ℂ) + 1) * ↑(t + α)) =
      Complex.exp (Complex.I * ((r : ℂ) + 1) * t) * ξ := by
    have hpow : Complex.exp (Complex.I * ((r : ℂ) + 1) * α) = ξ := by
      have ha : Complex.I * ((r : ℂ) + 1) * α = ↑(r + 1) * (Complex.I * α) := by
        push_cast; ring
      rw [ha, Complex.exp_nat_mul, hα, pow_succ, hξ, one_mul]
    push_cast; rw [mul_add, Complex.exp_add, hpow]
  rw [h1, h2]; ring

/-- Rotation invariance of `hypocycloidCurve r` under multiplication by an `r`-th root of
unity. -/
theorem mul_mem_hypocycloidCurve_iff {r : ℕ} {ζ T : ℂ} (hr : 1 ≤ r) (hζ : ζ ^ r = 1) :
    ζ * T ∈ hypocycloidCurve r ↔ T ∈ hypocycloidCurve r := by
  refine mul_mem_iff_of_closed (hypocycloidCurve r) hr hζ fun {ξ z} hξ hz ↦ ?_
  let α : ℝ := Complex.arg ξ
  have hα : Complex.exp (Complex.I * α) = ξ :=
    exp_I_arg_eq_of_norm_eq_one (norm_eq_one_of_pow_eq_one hr hξ)
  rw [mem_hypocycloidCurve_iff] at hz ⊢
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t + α, ?_⟩
  have h1 : Complex.exp (Complex.I * ↑(t + α)) = Complex.exp (Complex.I * t) * ξ := by
    push_cast; rw [mul_add, Complex.exp_add, hα]
  have h2 : Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * ↑(t + α))) =
      Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t)) * ξ := by
    have hpow : Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * α)) = ξ := by
      have ha : Complex.I * ((r - 1 : ℕ) : ℂ) * α = ↑(r - 1) * (Complex.I * α) := by ring
      rw [Complex.exp_neg, ha, Complex.exp_nat_mul, hα]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ, Nat.sub_add_cancel hr, hξ])
    push_cast
    rw [show -(Complex.I * ((r - 1 : ℕ) : ℂ) * (↑t + ↑α)) =
      -(Complex.I * ((r - 1 : ℕ) : ℂ) * ↑t) + -(Complex.I * ((r - 1 : ℕ) : ℂ) * ↑α) by ring,
      Complex.exp_add, hpow]
  rw [h1, h2]; ring

/-- The parameter domain `paramM r` is compact. -/
theorem isCompact_paramM (r : ℕ) : IsCompact (paramM r) := by
  have heq : paramM r = Set.univ.pi (fun _ : Fin (r + 1) ↦ sphere (0 : ℂ) 1) := by
    ext ω; simp
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1

/-- The parameter domain `paramN r` is compact. -/
theorem isCompact_paramN (r : ℕ) : IsCompact (paramN r) := by
  have heq : paramN r =
      Set.univ.pi (fun _ : Fin r ↦ sphere (0 : ℂ) 1) ∩ { ω : Fin r → ℂ | ∏ j, ω j = 1 } := by
    ext ω; simp
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1).inter_right
    (isClosed_eq (by fun_prop : Continuous fun ω : Fin r → ℂ ↦ ∏ j, ω j) continuous_const)

/-- The epicycloidal region `regionE r` is compact. -/
theorem isCompact_regionE (r : ℕ) : IsCompact (regionE r) := by
  rw [regionE_def, epicycloidMap_def]
  exact (isCompact_paramM r).image (by fun_prop)

/-- The hypocycloidal region `regionH r` is compact. -/
theorem isCompact_regionH (r : ℕ) : IsCompact (regionH r) := by
  rw [regionH_def, hypocycloidMap_def]
  exact (isCompact_paramN r).image (by fun_prop)

private lemma exp_I_mul_nat_periodic (k : ℕ) (t : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * ↑(t + 2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * t) := by
  push_cast
  rw [mul_add, Complex.exp_add,
    show Complex.I * (k : ℂ) * (2 * ↑Real.pi) = ↑k * (2 * ↑Real.pi * Complex.I) by ring,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- The epicycloid curve equals the image of `[0, 2π]` under `epicycloidParam r`. -/
theorem epicycloidCurve_eq_image_Icc (r : ℕ) :
    epicycloidCurve r = epicycloidParam r '' Icc 0 (2 * Real.pi) := by
  have hper : Periodic (epicycloidParam r) (2 * Real.pi) := fun t ↦ by
    have h1 : Complex.exp (Complex.I * ↑(t + 2 * Real.pi)) = Complex.exp (Complex.I * t) := by
      simpa using exp_I_mul_nat_periodic 1 t
    have h2 : Complex.exp (Complex.I * ((r : ℂ) + 1) * ↑(t + 2 * Real.pi)) =
        Complex.exp (Complex.I * ((r : ℂ) + 1) * t) := by
      simpa [Nat.cast_add, Nat.cast_one] using exp_I_mul_nat_periodic (r + 1) t
    rw [epicycloidParam_apply, epicycloidParam_apply, h1, h2]
  rw [epicycloidCurve_def]
  simpa using (hper.image_Icc Real.two_pi_pos 0).symm

/-- The hypocycloid curve equals the image of `[0, 2π]` under `hypocycloidParam r`. -/
theorem hypocycloidCurve_eq_image_Icc (r : ℕ) :
    hypocycloidCurve r = hypocycloidParam r '' Icc 0 (2 * Real.pi) := by
  have hper : Periodic (hypocycloidParam r) (2 * Real.pi) := fun t ↦ by
    have h1 : Complex.exp (Complex.I * ↑(t + 2 * Real.pi)) = Complex.exp (Complex.I * t) := by
      simpa using exp_I_mul_nat_periodic 1 t
    have h2 : Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * ↑(t + 2 * Real.pi))) =
        Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t)) := by
      simp only [Complex.exp_neg, exp_I_mul_nat_periodic]
    rw [hypocycloidParam_apply, hypocycloidParam_apply, h1, h2]
  rw [hypocycloidCurve_def]
  simpa using (hper.image_Icc Real.two_pi_pos 0).symm

/-- The `r`-cusped epicycloid curve is contained in `regionE r`. -/
theorem epicycloidCurve_subset_regionE (r : ℕ) : epicycloidCurve r ⊆ regionE r := by
  rintro T hT
  rw [mem_epicycloidCurve_iff] at hT
  rw [mem_regionE_iff]
  obtain ⟨t, rfl⟩ := hT
  refine ⟨fun _ ↦ Complex.exp (Complex.I * t), fun _ ↦ Complex.norm_exp_I_mul_ofReal t, ?_⟩
  rw [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Complex.exp_nat_mul]
  have h1 : ((r + 1 : ℕ) : ℂ) = (r : ℂ) + 1 := by push_cast; ring
  have h2 : ((r + 1 : ℕ) : ℂ) * (Complex.I * t) = Complex.I * ((r : ℂ) + 1) * t := by
    push_cast; ring
  rw [h2, h1]

/-- The `r`-cusped hypocycloid curve is contained in `regionH r` for `1 ≤ r`. -/
theorem hypocycloidCurve_subset_regionH {r : ℕ} (hr : 1 ≤ r) :
    hypocycloidCurve r ⊆ regionH r := by
  rintro T hT
  rw [mem_hypocycloidCurve_iff] at hT
  rw [mem_regionH_iff]
  obtain ⟨t, rfl⟩ := hT
  let j₀ : Fin r := ⟨0, hr⟩
  let p : ℂ := Complex.exp (Complex.I * t)
  let q : ℂ := Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t))
  let ω : Fin r → ℂ := fun j ↦ if j = j₀ then q else p
  have hprod_erase : ∏ j ∈ Finset.univ.erase j₀, ω j = p ^ (r - 1) := by
    have hc : ∏ j ∈ Finset.univ.erase j₀, ω j = ∏ _j ∈ Finset.univ.erase j₀, p :=
      Finset.prod_congr rfl fun j hj ↦ by simp [ω, Finset.ne_of_mem_erase hj]
    rw [hc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin]
  have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, ω j = ((r - 1 : ℕ) : ℂ) * p := by
    have hc : ∑ j ∈ Finset.univ.erase j₀, ω j = ∑ _j ∈ Finset.univ.erase j₀, p :=
      Finset.sum_congr rfl fun j hj ↦ by simp [ω, Finset.ne_of_mem_erase hj]
    rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  refine ⟨ω, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · dsimp only [ω]
    split_ifs
    · have : -(Complex.I * ((r - 1 : ℕ) : ℂ) * t) =
          Complex.I * (-(((r - 1 : ℕ) : ℝ) * t) : ℝ) := by push_cast; ring
      simpa [q, this] using Complex.norm_exp_I_mul_ofReal (-(((r - 1 : ℕ) : ℝ) * t))
    · exact Complex.norm_exp_I_mul_ofReal t
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hprod_erase]
    have hω0 : ω j₀ = q := by simp [ω]
    rw [hω0]
    dsimp only [q, p]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : -(Complex.I * ((r - 1 : ℕ) : ℂ) * ↑t) + ↑(r - 1) * (Complex.I * ↑t) = 0 := by ring
    rw [hexp, Complex.exp_zero]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hsum_erase]
    have hω0 : ω j₀ = q := by simp [ω]
    have hsub : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
    rw [hω0, add_comm]
    dsimp only [p, q]
    congr 1
    rw [hsub]

private lemma two_mul_sum_fin_cast (r : ℕ) :
    2 * ∑ j : Fin r, (j : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast; linarith

/-- The origin belongs to `regionHDist r` for `2 ≤ r`. -/
theorem zero_mem_regionHDist {r : ℕ} (hr : 2 ≤ r) : (0 : ℂ) ∈ regionHDist r := by
  rw [mem_regionHDist_iff]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let α₀ : ℝ := Real.pi * ((r : ℝ) - 1) / r
  let φ : ℝ := 2 * Real.pi / r
  let θ : Fin r → ℝ := fun j ↦ α₀ + 2 * Real.pi * j / r
  let ω : Fin r → ℂ := fun j ↦ Complex.exp (Complex.I * θ j)
  let ζ : ℂ := Complex.exp (Complex.I * φ)
  have hζr : ζ ^ r = 1 := by
    dsimp only [ζ, φ]
    rw [← Complex.exp_nat_mul]
    have : ↑r * (Complex.I * ↑(2 * Real.pi / (r : ℝ))) = 2 * ↑Real.pi * Complex.I := by
      push_cast
      field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast (by omega : r ≠ 0)]
    rw [this, Complex.exp_two_pi_mul_I]
  have hφ_pos : 0 < φ := div_pos Real.two_pi_pos hrpos
  have hζ1 : ζ ≠ 1 := exp_I_mul_ne_one_of_pos_of_lt_two_pi
    (by rw [abs_of_pos hφ_pos]; exact hφ_pos)
    (by rw [abs_of_pos hφ_pos]
        exact div_lt_self Real.two_pi_pos (by exact_mod_cast (by omega : 1 < r)))
  refine ⟨ω, ⟨⟨fun j ↦ Complex.norm_exp_I_mul_ofReal (θ j), ?_⟩, ?_⟩, ?_⟩
  · have hsumθ : ∑ j : Fin r, θ j = (2 * Real.pi) * ((r - 1 : ℕ) : ℝ) := by
      have hsumj := two_mul_sum_fin_cast r
      have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      simp only [θ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp_rw [div_eq_mul_inv, mul_assoc (2 * Real.pi), ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [α₀]
      have hr0 : (r : ℝ) ≠ 0 := hrpos.ne'
      rw [hsub]
      calc (r : ℝ) * (Real.pi * ((r : ℝ) - 1) * (r : ℝ)⁻¹) +
            2 * Real.pi * ((∑ j : Fin r, (j : ℝ)) * (r : ℝ)⁻¹)
          = Real.pi * ((r : ℝ) - 1) +
            Real.pi * (2 * ∑ j : Fin r, (j : ℝ)) * (r : ℝ)⁻¹ := by
              field_simp [hr0]
        _ = Real.pi * ((r : ℝ) - 1) + Real.pi * ((r : ℝ) * ((r : ℝ) - 1)) * (r : ℝ)⁻¹ := by
              rw [hsumj]
        _ = 2 * Real.pi * ((r : ℝ) - 1) := by field_simp [hr0]; ring
    have hprod : ∏ j : Fin r, ω j = Complex.exp (Complex.I * ∑ j : Fin r, θ j) := by
      rw [← Complex.exp_sum]
      push_cast
      rw [Finset.mul_sum]
    rw [hprod, hsumθ]
    have ha : Complex.I * ↑(2 * Real.pi * ((r - 1 : ℕ) : ℝ)) =
        ↑(r - 1) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
    rw [ha, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  · intro j k hjk
    by_contra hne
    dsimp only [ω] at hjk
    have hdiv : Complex.exp (Complex.I * ↑(θ j - θ k)) = 1 := by
      rw [show Complex.I * ↑(θ j - θ k) = Complex.I * ↑(θ j) - Complex.I * ↑(θ k) by
        push_cast; ring, Complex.exp_sub, hjk, div_self (Complex.exp_ne_zero _)]
    have hdiff : θ j - θ k = 2 * Real.pi * ((j : ℝ) - k) / r := by dsimp only [θ]; ring
    have hpos : 0 < |θ j - θ k| := by
      rw [hdiff, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hrpos]
      have hjkR : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne)
      positivity [Real.two_pi_pos, abs_pos.mpr hjkR]
    have hlt : |θ j - θ k| < 2 * Real.pi := by
      rw [hdiff, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hrpos, mul_div_assoc,
        mul_lt_iff_lt_one_right Real.two_pi_pos, div_lt_one hrpos]
      exact abs_lt.mpr ⟨by linarith [(by exact_mod_cast k.isLt : (k : ℝ) < r),
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ j)], by linarith [(by exact_mod_cast j.isLt : (j : ℝ) < r),
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ k)]⟩
    exact exp_I_mul_ne_one_of_pos_of_lt_two_pi hpos hlt hdiv
  · have hω : ∀ j : Fin r, ω j = Complex.exp (Complex.I * α₀) * ζ ^ (j : ℕ) := fun j ↦ by
      dsimp only [ω, θ, ζ, φ]; push_cast
      rw [mul_add, Complex.exp_add, ← Complex.exp_nat_mul]; congr 2; ring
    simp_rw [hω, ← Finset.mul_sum]
    have h1 : (ζ - 1) * ∑ j : Fin r, ζ ^ (j : ℕ) = ζ ^ r - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ ζ ^ n), mul_comm]; exact geom_sum_mul ζ r
    rw [hζr, sub_self] at h1
    rw [(mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hζ1), mul_zero]

/-- The origin belongs to `regionEDist r` for `2 ≤ r`. -/
theorem zero_mem_regionEDist {r : ℕ} (hr : 2 ≤ r) : (0 : ℂ) ∈ regionEDist r :=
  regionHDist_subset_regionEDist r (zero_mem_regionHDist hr)

/-- The origin belongs to `regionH r` for `2 ≤ r`. -/
theorem zero_mem_regionH {r : ℕ} (hr : 2 ≤ r) : (0 : ℂ) ∈ regionH r :=
  regionHDist_subset_regionH r (zero_mem_regionHDist hr)

/-- The origin belongs to `regionE r` for all `r : ℕ`. -/
theorem zero_mem_regionE (r : ℕ) : (0 : ℂ) ∈ regionE r := by
  rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · have hr : r = 0 := by omega
    subst hr
    exact ⟨fun _ ↦ 1, fun _ ↦ norm_one, by simp⟩
  · rw [mem_regionE_iff]
    let c : ℝ := Real.pi / 3
    let ω : Fin 2 → ℂ := fun j ↦
      if j = 0 then Complex.exp (Complex.I * ↑c) else Complex.exp (Complex.I * ↑(-c))
    refine ⟨ω, fun j ↦ ?_, ?_⟩
    · dsimp only [ω]
      split_ifs <;> exact Complex.norm_exp_I_mul_ofReal _
    · rw [Fin.sum_univ_two, Fin.prod_univ_two]
      have h0 : ω 0 = Complex.exp (Complex.I * ↑c) := by simp [ω]
      have h1 : ω 1 = Complex.exp (Complex.I * ↑(-c)) := by simp [ω]
      rw [h0, h1]
      have hmul : Complex.exp (Complex.I * ↑c) * Complex.exp (Complex.I * ↑(-c)) = 1 := by
        rw [← Complex.exp_add]
        have : Complex.I * ↑c + Complex.I * ↑(-c) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      have hadd : Complex.exp (Complex.I * ↑c) + Complex.exp (Complex.I * ↑(-c)) = 1 := by
        rw [show Complex.I * ↑c = ↑c * Complex.I by ring,
          show Complex.I * ↑(-c) = ↑(-c) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        dsimp only [c]
        norm_num [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three]; ring
      rw [hmul, hadd, sub_self]
  · exact regionEDist_subset_regionE r (zero_mem_regionEDist hr2)

/-! ### 3. Exceptional Parameter Loci Map to Cycloidal Curves -/

/-- Any tuple in `exceptionalX r` maps under `epicycloidMap r` onto the `r`-cusped
epicycloid curve `epicycloidCurve r`. -/
theorem mem_epicycloidCurve_of_mem_exceptionalX {r : ℕ} {ω : Fin (r + 1) → ℂ}
    (hω : ω ∈ exceptionalX r) : epicycloidMap r ω ∈ epicycloidCurve r := by
  rw [mem_exceptionalX_iff] at hω
  rcases hω with ⟨_, ⟨p, hp, hconst⟩ | ⟨p, q, j₀, _, hq, hqr, hj₀, hrest⟩⟩
  · have harg := exp_I_arg_eq_of_norm_eq_one hp
    refine ⟨Complex.arg p, ?_⟩
    have hsum : ∑ j : Fin (r + 1), ω j = ((r : ℂ) + 1) * p := by
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hprod : ∏ j : Fin (r + 1), ω j = p ^ (r + 1) := by
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : Complex.exp (Complex.I * ((r : ℂ) + 1) * ↑(Complex.arg p)) = p ^ (r + 1) := by
      rw [show Complex.I * ((r : ℂ) + 1) * ↑(Complex.arg p) =
        ↑(r + 1) * (Complex.I * ↑(Complex.arg p)) by push_cast; ring,
        Complex.exp_nat_mul, harg]
    rw [epicycloidParam_apply, epicycloidMap_apply, harg, hpow, hsum, hprod]
  · have harg := exp_I_arg_eq_of_norm_eq_one hq
    refine ⟨Complex.arg q, ?_⟩
    have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, ω j = (r : ℂ) * q := by
      rw [Finset.sum_congr rfl fun j hj ↦ hrest j (Finset.ne_of_mem_erase hj), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul]
    have hprod_erase : ∏ j ∈ Finset.univ.erase j₀, ω j = q ^ r := by
      rw [Finset.prod_congr rfl fun j hj ↦ hrest j (Finset.ne_of_mem_erase hj), Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    have hsum : ∑ j : Fin (r + 1), ω j = p + (r : ℂ) * q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, hsum_erase]
    have hprod : ∏ j : Fin (r + 1), ω j = p := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hj₀, hprod_erase, hqr, mul_one]
    have hpow : Complex.exp (Complex.I * ((r : ℂ) + 1) * ↑(Complex.arg q)) = q := by
      rw [show Complex.I * ((r : ℂ) + 1) * ↑(Complex.arg q) =
        ↑(r + 1) * (Complex.I * ↑(Complex.arg q)) by push_cast; ring,
        Complex.exp_nat_mul, harg, pow_succ, hqr, one_mul]
    rw [epicycloidParam_apply, epicycloidMap_apply, harg, hpow, hsum, hprod]; ring

/-- For `1 ≤ r`, any tuple in `exceptionalY r` maps under `hypocycloidMap r` onto the
`r`-cusped hypocycloid curve `hypocycloidCurve r`. -/
theorem mem_hypocycloidCurve_of_mem_exceptionalY {r : ℕ} (hr : 1 ≤ r) {ω : Fin r → ℂ}
    (hω : ω ∈ exceptionalY r) : hypocycloidMap r ω ∈ hypocycloidCurve r := by
  rw [mem_exceptionalY_iff] at hω
  rcases hω with ⟨_, p, j₀, hp, hj₀, hrest⟩
  have harg := exp_I_arg_eq_of_norm_eq_one hp
  refine ⟨Complex.arg p, ?_⟩
  have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, ω j = ((r - 1 : ℕ) : ℂ) * p := by
    rw [Finset.sum_congr rfl fun j hj ↦ hrest j (Finset.ne_of_mem_erase hj), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsum : ∑ j : Fin r, ω j = ((r : ℂ) - 1) * p + (p ^ (r - 1))⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, hsum_erase,
      Nat.cast_sub hr, Nat.cast_one, add_comm]
  have hpow : Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * ↑(Complex.arg p))) =
      (p ^ (r - 1))⁻¹ := by
    rw [Complex.exp_neg, show Complex.I * ((r - 1 : ℕ) : ℂ) * ↑(Complex.arg p) =
      ↑(r - 1) * (Complex.I * ↑(Complex.arg p)) by ring, Complex.exp_nat_mul, harg]
  rw [hypocycloidParam_apply, hypocycloidMap_apply, harg, hpow, hsum]

end Papers.arxiv_2610_17565

end
