module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.SurfaceClasses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lie-Sphere Subclasses of `Ω`-Surfaces (Sections 3.2.1–3.2.4)

This module formalizes Sections 3.2.1–3.2.4 of Cho, Pember, and Rossman (`arXiv:2603.21870`):

1. **Riemannian and Lorentzian isothermic surfaces (Section 3.2.1)**:
   - `IsSmoothIsothermicViaOmega`, `IsSmoothRiemannianIsothermicViaOmega`,
     `IsSmoothLorentzianIsothermicViaOmega`, `IsDiscreteIsothermicViaOmega`,
     `IsDiscreteRiemannianIsothermicViaOmega`, `IsDiscreteLorentzianIsothermicViaOmega`,
     `isothermicViaOmega_smooth_preserved_on_lattice`,
     `discreteIsothermicViaOmega_from_lattice`, `discreteRiemannianIsothermicViaOmega_from_lattice`,
     and `discreteLorentzianIsothermicViaOmega_from_lattice`.
2. **Guichard surfaces and Eisenhart transformations (Section 3.2.2, Corollary 3.4)**:
   - `inner_poly_linear_iff`, `IsSmoothGuichardSurface`, `IsDiscreteGuichardSurface`,
     `guichard_smooth_preserved_on_lattice`, and `discreteGuichard_from_eisenhart_lattice`
     (Corollary 3.4).
3. **`L`-isothermic surfaces and Bianchi–Darboux transformations (Section 3.2.3, Corollary 3.5)**:
   - `IsSmoothLIsothermicSurface`, `IsDiscreteLIsothermicSurface`,
     `lIsothermic_smooth_preserved_on_lattice`, and
     `discreteLIsothermic_from_bianchiDarboux_lattice` (Corollary 3.5).
4. **Linear Weingarten and Bryant/Bianchi-type linear Weingarten surfaces
   (Section 3.2.4, Corollaries 3.6 and 3.7)**:
   - `IsSmoothLinearWeingartenSurface`, `IsDiscreteLinearWeingartenSurface`,
     `linearWeingarten_smooth_preserved_on_lattice`, `discreteLinearWeingarten_from_lattice`
     (Corollary 3.6), `IsSmoothBryantOrBianchiLW`, `IsDiscreteBryantOrBianchiLW`,
     `bryantOrBianchiLW_smooth_preserved_on_lattice`, and
     `discreteBryantOrBianchiLW_from_lattice` (Corollary 3.7).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section OmegaSubclasses

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-! ### Section 3.2.1: Isothermic Surfaces in Riemannian and Lorentzian Space Forms -/

/-- **Section 3.2.1 (Smooth isothermic surface in a Riemannian or Lorentzian space form)**:
an `Ω`-surface `(SPlus, SNeg)` where `SPlus` admits a constant conserved quantity
`p(t) = 𝔭` (`d = 0`, serving as point sphere complex: timelike `(𝔭, 𝔭) < 0` for Riemannian
space forms; spacelike `(𝔭, 𝔭) > 0` for Lorentzian space forms: Minkowski, de Sitter, and
anti-de Sitter `3`-space). -/
@[expose] def IsSmoothIsothermicViaOmega
    (SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M)
    (pVec : PseudoEuclideanSpace 3 1) : Prop :=
  IsSmoothOmegaSurface SPlus SNeg ∧
  pVec ≠ 0 ∧
  ∃ p : PolynomialConservedQuantity I M SPlus.eta 0, ∀ x : M, p.coeff 0 x = pVec

/-- **Section 3.2.1 (Smooth isothermic surface in a Riemannian `3`-space form)**:
`IsSmoothIsothermicViaOmega` with timelike point sphere complex `(𝔭, 𝔭) < 0`. -/
@[expose] def IsSmoothRiemannianIsothermicViaOmega
    (SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M)
    (pVec : PseudoEuclideanSpace 3 1) : Prop :=
  pseudoMetric 3 1 pVec pVec < 0 ∧ IsSmoothIsothermicViaOmega SPlus SNeg pVec

/-- **Section 3.2.1 (Smooth isothermic surface in a Lorentzian `3`-space form)**:
`IsSmoothIsothermicViaOmega` with spacelike point sphere complex `0 < (𝔭, 𝔭)`. -/
@[expose] def IsSmoothLorentzianIsothermicViaOmega
    (SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M)
    (pVec : PseudoEuclideanSpace 3 1) : Prop :=
  0 < pseudoMetric 3 1 pVec pVec ∧ IsSmoothIsothermicViaOmega SPlus SNeg pVec

/-- **Section 3.2.1 (Discrete isothermic surface in a Riemannian or Lorentzian space form)**:
a discrete `Ω`-surface `(FPlus, FNeg)` whose enveloping discrete sphere congruence `FPlus`
admits a discrete constant conserved quantity `P(t)_v = 𝔭`. -/
def IsDiscreteIsothermicViaOmega {D : Set (ℤ × ℤ)}
    (FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D)
    (pVec : PseudoEuclideanSpace 3 1) : Prop :=
  IsDiscreteOmegaSurface FPlus FNeg ∧
  pVec ≠ 0 ∧
  ∃ P : DiscretePolynomialConservedQuantity (pseudoMetric 3 1) D FPlus.F FPlus.edgeLabel 0,
    ∀ v ∈ D, P.coeff 0 v = pVec

/-- **Section 3.2.1 (Discrete isothermic surface in a Riemannian `3`-space form)**:
`IsDiscreteIsothermicViaOmega` with timelike point sphere complex `(𝔭, 𝔭) < 0`. -/
def IsDiscreteRiemannianIsothermicViaOmega {D : Set (ℤ × ℤ)}
    (FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D)
    (pVec : PseudoEuclideanSpace 3 1) : Prop :=
  pseudoMetric 3 1 pVec pVec < 0 ∧ IsDiscreteIsothermicViaOmega FPlus FNeg pVec

/-- **Section 3.2.1 (Discrete isothermic surface in a Lorentzian `3`-space form)**:
`IsDiscreteIsothermicViaOmega` with spacelike point sphere complex `0 < (𝔭, 𝔭)`. -/
def IsDiscreteLorentzianIsothermicViaOmega {D : Set (ℤ × ℤ)}
    (FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D)
    (pVec : PseudoEuclideanSpace 3 1) : Prop :=
  0 < pseudoMetric 3 1 pVec pVec ∧ IsDiscreteIsothermicViaOmega FPlus FNeg pVec

/-- Smooth preservation of the isothermic-via-`Ω` condition along an `OmegaBianchiLattice`. -/
theorem isothermicViaOmega_smooth_preserved_on_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (pVec : PseudoEuclideanSpace 3 1) (hpVec : pVec ≠ 0)
    (hp_init : ∀ x : M, (bdPlus.pRow 0).coeff 0 x = pVec)
    (m n : ℕ) :
    IsSmoothIsothermicViaOmega (L.SPlus m n) (L.SNeg m n) pVec := by
  refine ⟨L.omega m n, hpVec, bdPlus.p m n, fun x ↦ ?_⟩
  have hc := natQuadGrid_coeff_zero_const (bdPlus.sampleConservedQuantity x) m n
  simp only [BacklundBoundaryData.sampleConservedQuantity_coeff, Int.toNat_natCast,
    Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hc
  exact hc.trans (hp_init x)

/-- **Section 3.2.1**: Discrete isothermic surfaces in Riemannian (`(𝔭, 𝔭) < 0`) and Lorentzian
(`(𝔭, 𝔭) > 0`: Minkowski, de Sitter, anti-de Sitter) `3`-dimensional space forms arise from
Bianchi quadrilaterals / lattices of Darboux transformations preserving the point sphere complex
`𝔭` (derived across the lattice from the initial vertex `(0, 0)`). -/
theorem discreteIsothermicViaOmega_from_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (pVec : PseudoEuclideanSpace 3 1) (hpVec : pVec ≠ 0)
    (hp_init : ∀ x : M, (bdPlus.pRow 0).coeff 0 x = pVec)
    (x : M) :
    IsDiscreteIsothermicViaOmega (L.samplePlus x) (L.sampleNeg x) pVec := by
  let P0 := bdPlus.sampleConservedQuantity x
  have hP0 : ∀ v ∈ natQuadGrid, P0.coeff 0 v = pVec := by
    intro v hv
    rcases (mem_natQuadGrid v).mp hv with ⟨hv1, hv2⟩
    have hpair : ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) = v := by
      ext <;> simp [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2]
    have hc := natQuadGrid_coeff_zero_const P0 v.1.toNat v.2.toNat
    rw [hpair] at hc
    simp only [P0, BacklundBoundaryData.sampleConservedQuantity_coeff,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hc
    exact hc.trans (hp_init x)
  exact ⟨discreteOmega_from_lieDarboux_lattice L x, hpVec, P0, hP0⟩

/-- **Section 3.2.1 (Riemannian case)**: Discrete isothermic surfaces in Riemannian `3`-space
forms arise from `Ω`-surface Bianchi lattices with timelike `(𝔭, 𝔭) < 0` at `(0, 0)`. -/
theorem discreteRiemannianIsothermicViaOmega_from_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (pVec : PseudoEuclideanSpace 3 1) (hpVec : pVec ≠ 0)
    (hp_timelike : pseudoMetric 3 1 pVec pVec < 0)
    (hp_init : ∀ x : M, (bdPlus.pRow 0).coeff 0 x = pVec)
    (x : M) :
    IsDiscreteRiemannianIsothermicViaOmega (L.samplePlus x) (L.sampleNeg x) pVec :=
  ⟨hp_timelike, discreteIsothermicViaOmega_from_lattice L bdPlus pVec hpVec hp_init x⟩

/-- **Section 3.2.1 (Lorentzian case)**: Discrete isothermic surfaces in Lorentzian `3`-space
forms arise from `Ω`-surface Bianchi lattices with spacelike `0 < (𝔭, 𝔭)` at `(0, 0)`. -/
theorem discreteLorentzianIsothermicViaOmega_from_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (pVec : PseudoEuclideanSpace 3 1) (hpVec : pVec ≠ 0)
    (hp_spacelike : 0 < pseudoMetric 3 1 pVec pVec)
    (hp_init : ∀ x : M, (bdPlus.pRow 0).coeff 0 x = pVec)
    (x : M) :
    IsDiscreteLorentzianIsothermicViaOmega (L.samplePlus x) (L.sampleNeg x) pVec :=
  ⟨hp_spacelike, discreteIsothermicViaOmega_from_lattice L bdPlus pVec hpVec hp_init x⟩

/-! ### Section 3.2.2: Guichard Surfaces and Eisenhart Transformations (Corollary 3.4) -/

/-- A quadratic form `B(p₀ + t p₁, p₀ + t p₁)` is strictly linear in `t` with nonzero constant
term `a ≠ 0` and nonzero linear coefficient `b ≠ 0` if and only if `B p₁ p₁ = 0`, `B p₀ p₁ ≠ 0`,
and `B p₀ p₀ ≠ 0`. -/
theorem inner_poly_linear_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (p₀ p₁ : V) :
    (∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ t : ℝ, B (p₀ + t • p₁) (p₀ + t • p₁) = a + b * t) ↔
      B p₁ p₁ = 0 ∧ B p₀ p₁ ≠ 0 ∧ B p₀ p₀ ≠ 0 := by
  have hexp (t : ℝ) :
      B (p₀ + t • p₁) (p₀ + t • p₁) = B p₀ p₀ + (2 * B p₀ p₁) * t + B p₁ p₁ * t ^ 2 := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB.eq p₁ p₀]
    ring
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    let c : Fin 3 → ℝ := ![B p₀ p₀ - a, 2 * B p₀ p₁ - b, B p₁ p₁]
    have hc_eval : ∀ t : ℝ, ∑ ι : Fin 3, c ι * t ^ ι.1 = 0 := by
      intro t
      simp only [c, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      linarith [hexp t, h t]
    have hc := fin_real_poly_coeff_eq_zero c hc_eval
    have hc0 := hc 0
    have hc1 := hc 1
    have hc2 := hc 2
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hc0 hc1 hc2
    exact ⟨hc2, fun h0 ↦ hb (by linarith), fun h0 ↦ ha (by linarith)⟩
  · rintro ⟨h11, h01, h00⟩
    refine ⟨B p₀ p₀, 2 * B p₀ p₁, h00, mul_ne_zero (by norm_num) h01, fun t ↦ ?_⟩
    rw [hexp t, h11]
    ring

/-- **Section 3.2.2 (Smooth Guichard surface, [BP19, Theorem 5.7])**: an `Ω`-surface
`(SPlus, SNeg)` where `SPlus` admits a linear conserved quantity `p(t) = p^{(0)} + t p^{(1)}`
(`d = 1`) such that `(p(t), p(t))` is linear in `t` with nonzero constant term:
`(p^{(1)}, p^{(1)}) = 0`, `(p^{(0)}, p^{(1)}) ≠ 0`, and `(p^{(0)}, p^{(0)}) ≠ 0`. -/
@[expose] def IsSmoothGuichardSurface
    (SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M) : Prop :=
  IsSmoothOmegaSurface SPlus SNeg ∧
  ∃ p : LinearConservedQuantity SPlus.eta,
    (∀ x : M, pseudoMetric 3 1 (p.coeff 1 x) (p.coeff 1 x) = 0) ∧
    (∀ x : M, pseudoMetric 3 1 (p.coeff 0 x) (p.coeff 1 x) ≠ 0) ∧
    (∀ x : M, pseudoMetric 3 1 (p.coeff 0 x) (p.coeff 0 x) ≠ 0)

/-- **Section 3.2.2 (Discrete Guichard surface, [BHJ+23, Theorem 7.11])**: a discrete
`Ω`-surface `(FPlus, FNeg)` where `FPlus` admits a discrete linear conserved quantity
`P(t)_v = P^{(0)}_v + t P^{(1)}_v` (`d = 1`) with `(P^{(1)}_v, P^{(1)}_v) = 0`,
`(P^{(0)}_v, P^{(1)}_v) ≠ 0`, and `(P^{(0)}_v, P^{(0)}_v) ≠ 0` at every vertex `v ∈ D`. -/
def IsDiscreteGuichardSurface {D : Set (ℤ × ℤ)}
    (FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D) : Prop :=
  IsDiscreteOmegaSurface FPlus FNeg ∧
  ∃ P : DiscretePolynomialConservedQuantity (pseudoMetric 3 1) D FPlus.F FPlus.edgeLabel 1,
    (∀ v ∈ D, pseudoMetric 3 1 (P.coeff 1 v) (P.coeff 1 v) = 0) ∧
    (∀ v ∈ D, pseudoMetric 3 1 (P.coeff 0 v) (P.coeff 1 v) ≠ 0) ∧
    (∀ v ∈ D, pseudoMetric 3 1 (P.coeff 0 v) (P.coeff 0 v) ≠ 0)

/-- Smooth preservation of the Guichard surface condition along an `OmegaBianchiLattice`. -/
theorem guichard_smooth_preserved_on_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 1)
    (hguichard_init : ∀ x : M,
      pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 1 x) ((bdPlus.pRow 0).coeff 1 x) = 0 ∧
      pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 0 x) ((bdPlus.pRow 0).coeff 1 x) ≠ 0 ∧
      pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 0 x) ((bdPlus.pRow 0).coeff 0 x) ≠ 0)
    (m n : ℕ) :
    IsSmoothGuichardSurface (L.SPlus m n) (L.SNeg m n) := by
  have hinv (x : M) := natQuadGrid_linear_invariants (pseudoMetric_isSymm 3 1)
    (bdPlus.sampleConservedQuantity x) m n
  simp only [BacklundBoundaryData.sampleConservedQuantity_coeff, Int.toNat_natCast,
    Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinv
  exact ⟨L.omega m n, bdPlus.p m n,
    fun x ↦ (hinv x).2.2.trans (hguichard_init x).1,
    fun x ↦ by rw [(hinv x).2.1]; exact (hguichard_init x).2.1,
    fun x ↦ by rw [(hinv x).1]; exact (hguichard_init x).2.2⟩

/-- **Corollary 3.4**: Discrete Guichard surfaces are obtained as Bianchi quadrilaterals /
lattices of Eisenhart transformations (Bäcklund-type Lie–Darboux transformations of
Guichard surfaces). -/
theorem discreteGuichard_from_eisenhart_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 1)
    (hguichard_init : ∀ x : M,
      pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 1 x) ((bdPlus.pRow 0).coeff 1 x) = 0 ∧
      pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 0 x) ((bdPlus.pRow 0).coeff 1 x) ≠ 0 ∧
      pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 0 x) ((bdPlus.pRow 0).coeff 0 x) ≠ 0)
    (x : M) :
    IsDiscreteGuichardSurface (L.samplePlus x) (L.sampleNeg x) := by
  let P0 := bdPlus.sampleConservedQuantity x
  have hinv_at (v : ℤ × ℤ) (hv : v ∈ natQuadGrid) := by
    rcases (mem_natQuadGrid v).mp hv with ⟨hv1, hv2⟩
    have hinv := natQuadGrid_linear_invariants (pseudoMetric_isSymm 3 1) P0 v.1.toNat v.2.toNat
    have hpair : ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) = v := by
      ext <;> simp [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2]
    rw [hpair] at hinv
    simp only [P0, BacklundBoundaryData.sampleConservedQuantity_coeff,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinv
    exact hinv
  refine ⟨discreteOmega_from_lieDarboux_lattice L x, P0,
    fun v hv ↦ by
      simp only [P0, BacklundBoundaryData.sampleConservedQuantity_coeff]
      exact (hinv_at v hv).2.2.trans (hguichard_init x).1,
    fun v hv ↦ by
      simp only [P0, BacklundBoundaryData.sampleConservedQuantity_coeff]
      rw [(hinv_at v hv).2.1]
      exact (hguichard_init x).2.1,
    fun v hv ↦ by
      simp only [P0, BacklundBoundaryData.sampleConservedQuantity_coeff]
      rw [(hinv_at v hv).1]
      exact (hguichard_init x).2.2⟩

/-! ### Section 3.2.3: `L`-Isothermic Surfaces and Bianchi–Darboux Transformations
(Corollary 3.5) -/

/-- **Section 3.2.3 (Smooth `L`-isothermic surface)**: an `Ω`-surface `(SPlus, SNeg)` where
`SPlus` admits a constant lightlike conserved quantity `p(t) = p^{(0)}` (`d = 0`, `p^{(0)} ≠ 0`,
`(p^{(0)}, p^{(0)}) = 0`). -/
@[expose] def IsSmoothLIsothermicSurface
    (SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M) : Prop :=
  IsSmoothOmegaSurface SPlus SNeg ∧
  ∃ p : PolynomialConservedQuantity I M SPlus.eta 0,
    (∀ x : M, p.coeff 0 x ≠ 0) ∧
    (∀ x : M, pseudoMetric 3 1 (p.coeff 0 x) (p.coeff 0 x) = 0)

/-- **Section 3.2.3 (Discrete `L`-isothermic surface)**: a discrete `Ω`-surface `(FPlus, FNeg)`
where `FPlus` admits a discrete constant lightlike conserved quantity `P(t)_v = P^{(0)}_v`
(`d = 0`, `P^{(0)}_v ≠ 0`, `(P^{(0)}_v, P^{(0)}_v) = 0`). -/
def IsDiscreteLIsothermicSurface {D : Set (ℤ × ℤ)}
    (FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D) : Prop :=
  IsDiscreteOmegaSurface FPlus FNeg ∧
  ∃ P : DiscretePolynomialConservedQuantity (pseudoMetric 3 1) D FPlus.F FPlus.edgeLabel 0,
    (∀ v ∈ D, P.coeff 0 v ≠ 0) ∧
    (∀ v ∈ D, pseudoMetric 3 1 (P.coeff 0 v) (P.coeff 0 v) = 0)

/-- Smooth preservation of the `L`-isothermic condition along an `OmegaBianchiLattice`. -/
theorem lIsothermic_smooth_preserved_on_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (hliso_init : ∀ x : M,
      pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 0 x) ((bdPlus.pRow 0).coeff 0 x) = 0)
    (m n : ℕ) :
    IsSmoothLIsothermicSurface (L.SPlus m n) (L.SNeg m n) := by
  refine ⟨L.omega m n, bdPlus.p m n, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases bdPlus.p_nonzero m n x with ⟨ι, hι⟩
    rwa [Fin.fin_one_eq_zero ι] at hι
  · have hinv := natQuadGrid_const_invariant (pseudoMetric_isSymm 3 1)
      (bdPlus.sampleConservedQuantity x) m n
    simp only [BacklundBoundaryData.sampleConservedQuantity_coeff, Int.toNat_natCast,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinv
    exact hinv.trans (hliso_init x)

/-- **Corollary 3.5**: Discrete `L`-isothermic surfaces are obtained as Bianchi quadrilaterals /
lattices of Bianchi–Darboux transformations (Bäcklund-type Lie–Darboux transformations of
`L`-isothermic surfaces). -/
theorem discreteLIsothermic_from_bianchiDarboux_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (hliso_init : ∀ x : M,
      pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 0 x) ((bdPlus.pRow 0).coeff 0 x) = 0)
    (x : M) :
    IsDiscreteLIsothermicSurface (L.samplePlus x) (L.sampleNeg x) := by
  let P0 := bdPlus.sampleConservedQuantity x
  have hP0_nz : ∀ v ∈ natQuadGrid, P0.coeff 0 v ≠ 0 := by
    intro v hv
    rcases P0.nonzero v hv with ⟨ι, hι⟩
    rw [Fin.fin_one_eq_zero ι] at hι
    exact hι
  have hP0_null : ∀ v ∈ natQuadGrid,
      pseudoMetric 3 1 (P0.coeff 0 v) (P0.coeff 0 v) = 0 := by
    intro v hv
    rcases (mem_natQuadGrid v).mp hv with ⟨hv1, hv2⟩
    have hinv := natQuadGrid_const_invariant (pseudoMetric_isSymm 3 1) P0 v.1.toNat v.2.toNat
    have hpair : ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) = v := by
      ext <;> simp [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2]
    rw [hpair] at hinv
    simp only [P0, BacklundBoundaryData.sampleConservedQuantity_coeff,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinv
    exact hinv.trans (hliso_init x)
  exact ⟨discreteOmega_from_lieDarboux_lattice L x, P0, hP0_nz, hP0_null⟩

/-! ### Section 3.2.4: Linear Weingarten and Bryant/Bianchi-Type Linear Weingarten Surfaces
(Corollaries 3.6 and 3.7) -/

/-- **Section 3.2.4 (Smooth linear Weingarten surface, [BHR12])**: an `Ω`-surface `(SPlus, SNeg)`
where BOTH enveloping isothermic sphere congruences `SPlus` and `SNeg` admit constant conserved
quantities (`d = 0`). -/
@[expose] def IsSmoothLinearWeingartenSurface
    (SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M) : Prop :=
  IsSmoothOmegaSurface SPlus SNeg ∧
  IsSpecialIsothermic SPlus 0 ∧
  IsSpecialIsothermic SNeg 0

/-- **Section 3.2.4 (Discrete linear Weingarten surface, [BHR18])**: a discrete `Ω`-surface
`(FPlus, FNeg)` where BOTH `FPlus` and `FNeg` admit discrete constant conserved quantities
(`d = 0`). -/
def IsDiscreteLinearWeingartenSurface {D : Set (ℤ × ℤ)}
    (FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D) : Prop :=
  IsDiscreteOmegaSurface FPlus FNeg ∧
  IsDiscreteSpecialIsothermic (pseudoMetric 3 1) D FPlus 0 ∧
  IsDiscreteSpecialIsothermic (pseudoMetric 3 1) D FNeg 0

/-- Smooth preservation of the linear Weingarten condition along an `OmegaBianchiLattice`. -/
theorem linearWeingarten_smooth_preserved_on_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (bdNeg : BacklundBoundaryData L.toDarbouxLatticeNeg 0)
    (m n : ℕ) :
    IsSmoothLinearWeingartenSurface (L.SPlus m n) (L.SNeg m n) :=
  ⟨L.omega m n, ⟨bdPlus.p m n, bdPlus.p_nonzero m n⟩, ⟨bdNeg.p m n, bdNeg.p_nonzero m n⟩⟩

/-- **Corollary 3.6**: Discrete linear Weingarten surfaces are obtained as Bianchi quadrilaterals
/ lattices of Lie–Darboux transformations keeping the linear Weingarten condition. -/
theorem discreteLinearWeingarten_from_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (bdNeg : BacklundBoundaryData L.toDarbouxLatticeNeg 0)
    (x : M) :
    IsDiscreteLinearWeingartenSurface (L.samplePlus x) (L.sampleNeg x) :=
  ⟨discreteOmega_from_lieDarboux_lattice L x,
    bdPlus.discreteSpecialIsothermic x, bdNeg.discreteSpecialIsothermic x⟩

/-- **Section 3.2.4 (Smooth linear Weingarten surface of Bryant-type or Bianchi-type, [BHR12])**:
an `Ω`-surface `(SPlus, SNeg)` where both `SPlus` and `SNeg` admit constant conserved quantities
`p^+, p^-` (`d = 0`) and one of `p^+, p^-` is globally lightlike. -/
@[expose] def IsSmoothBryantOrBianchiLW
    (SPlus SNeg : SmoothIsothermicSurface (pseudoMetric 3 1) I M) : Prop :=
  IsSmoothOmegaSurface SPlus SNeg ∧
  ∃ (pPlus : PolynomialConservedQuantity I M SPlus.eta 0)
    (pNeg : PolynomialConservedQuantity I M SNeg.eta 0),
    (∀ x : M, pPlus.coeff 0 x ≠ 0) ∧
    (∀ x : M, pNeg.coeff 0 x ≠ 0) ∧
    ((∀ x : M, pseudoMetric 3 1 (pPlus.coeff 0 x) (pPlus.coeff 0 x) = 0) ∨
      (∀ x : M, pseudoMetric 3 1 (pNeg.coeff 0 x) (pNeg.coeff 0 x) = 0))

/-- **Section 3.2.4 (Discrete linear Weingarten surface of Bryant-type or Bianchi-type,
[Pem23])**: a discrete `Ω`-surface `(FPlus, FNeg)` where both `FPlus` and `FNeg` admit discrete
constant conserved quantities `P^+, P^-` (`d = 0`) and one of `P^+, P^-` is lightlike on all of
`D`. -/
def IsDiscreteBryantOrBianchiLW {D : Set (ℤ × ℤ)}
    (FPlus FNeg : DiscreteIsothermicSurface (pseudoMetric 3 1) D) : Prop :=
  IsDiscreteOmegaSurface FPlus FNeg ∧
  ∃ (PPlus : DiscretePolynomialConservedQuantity (pseudoMetric 3 1) D FPlus.F FPlus.edgeLabel 0)
    (PNeg : DiscretePolynomialConservedQuantity (pseudoMetric 3 1) D FNeg.F FNeg.edgeLabel 0),
    (∀ v ∈ D, PPlus.coeff 0 v ≠ 0) ∧
    (∀ v ∈ D, PNeg.coeff 0 v ≠ 0) ∧
    ((∀ v ∈ D, pseudoMetric 3 1 (PPlus.coeff 0 v) (PPlus.coeff 0 v) = 0) ∨
      (∀ v ∈ D, pseudoMetric 3 1 (PNeg.coeff 0 v) (PNeg.coeff 0 v) = 0))

/-- Smooth preservation of the Bryant-type or Bianchi-type linear Weingarten condition along an
`OmegaBianchiLattice`. -/
theorem bryantOrBianchiLW_smooth_preserved_on_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (bdNeg : BacklundBoundaryData L.toDarbouxLatticeNeg 0)
    (hlight_init :
      (∀ x : M, pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 0 x) ((bdPlus.pRow 0).coeff 0 x) = 0) ∨
      (∀ x : M, pseudoMetric 3 1 ((bdNeg.pRow 0).coeff 0 x) ((bdNeg.pRow 0).coeff 0 x) = 0))
    (m n : ℕ) :
    IsSmoothBryantOrBianchiLW (L.SPlus m n) (L.SNeg m n) := by
  refine ⟨L.omega m n, bdPlus.p m n, bdNeg.p m n,
    fun x ↦ by rcases bdPlus.p_nonzero m n x with ⟨ι, hι⟩; rwa [Fin.fin_one_eq_zero ι] at hι,
    fun x ↦ by rcases bdNeg.p_nonzero m n x with ⟨ι, hι⟩; rwa [Fin.fin_one_eq_zero ι] at hι, ?_⟩
  rcases hlight_init with hp0 | hn0
  · refine Or.inl fun x ↦ ?_
    have hinv := natQuadGrid_const_invariant (pseudoMetric_isSymm 3 1)
      (bdPlus.sampleConservedQuantity x) m n
    simp only [BacklundBoundaryData.sampleConservedQuantity_coeff, Int.toNat_natCast,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinv
    exact hinv.trans (hp0 x)
  · refine Or.inr fun x ↦ ?_
    have hinv := natQuadGrid_const_invariant (pseudoMetric_isSymm 3 1)
      (bdNeg.sampleConservedQuantity x) m n
    simp only [BacklundBoundaryData.sampleConservedQuantity_coeff, Int.toNat_natCast,
      Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinv
    exact hinv.trans (hn0 x)

/-- **Corollary 3.7**: Discrete linear Weingarten surfaces of Bryant-type or Bianchi-type are
obtained as Bianchi quadrilaterals / lattices of Lie–Darboux transformations keeping the
Bryant-type or Bianchi-type linear Weingarten condition, respectively. -/
theorem discreteBryantOrBianchiLW_from_lattice
    (L : OmegaBianchiLattice I M)
    (bdPlus : BacklundBoundaryData L.toDarbouxLatticePlus 0)
    (bdNeg : BacklundBoundaryData L.toDarbouxLatticeNeg 0)
    (hlight_init :
      (∀ x : M, pseudoMetric 3 1 ((bdPlus.pRow 0).coeff 0 x) ((bdPlus.pRow 0).coeff 0 x) = 0) ∨
      (∀ x : M, pseudoMetric 3 1 ((bdNeg.pRow 0).coeff 0 x) ((bdNeg.pRow 0).coeff 0 x) = 0))
    (x : M) :
    IsDiscreteBryantOrBianchiLW (L.samplePlus x) (L.sampleNeg x) := by
  let PPlus0 := bdPlus.sampleConservedQuantity x
  let PNeg0 := bdNeg.sampleConservedQuantity x
  have nz_zero {F : DiscreteIsothermicSurface (pseudoMetric 3 1) natQuadGrid}
      (P : DiscretePolynomialConservedQuantity (pseudoMetric 3 1) natQuadGrid F.F F.edgeLabel 0)
      (v : ℤ × ℤ) (hv : v ∈ natQuadGrid) : P.coeff 0 v ≠ 0 := by
    rcases P.nonzero v hv with ⟨ι, hι⟩
    rw [Fin.fin_one_eq_zero ι] at hι
    exact hι
  have hlight :
      (∀ v ∈ natQuadGrid, pseudoMetric 3 1 (PPlus0.coeff 0 v) (PPlus0.coeff 0 v) = 0) ∨
      (∀ v ∈ natQuadGrid, pseudoMetric 3 1 (PNeg0.coeff 0 v) (PNeg0.coeff 0 v) = 0) := by
    rcases hlight_init with hp0 | hn0
    · refine Or.inl fun v hv ↦ ?_
      rcases (mem_natQuadGrid v).mp hv with ⟨hv1, hv2⟩
      have hpair : ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) = v := by
        ext <;> simp [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2]
      have hinvPlus :=
        natQuadGrid_const_invariant (pseudoMetric_isSymm 3 1) PPlus0 v.1.toNat v.2.toNat
      rw [hpair] at hinvPlus
      simp only [PPlus0, BacklundBoundaryData.sampleConservedQuantity_coeff,
        Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinvPlus
      exact hinvPlus.trans (hp0 x)
    · refine Or.inr fun v hv ↦ ?_
      rcases (mem_natQuadGrid v).mp hv with ⟨hv1, hv2⟩
      have hpair : ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) = v := by
        ext <;> simp [Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hv2]
      have hinvNeg :=
        natQuadGrid_const_invariant (pseudoMetric_isSymm 3 1) PNeg0 v.1.toNat v.2.toNat
      rw [hpair] at hinvNeg
      simp only [PNeg0, BacklundBoundaryData.sampleConservedQuantity_coeff,
        Int.toNat_zero, BacklundBoundaryData.p_zero_zero] at hinvNeg
      exact hinvNeg.trans (hn0 x)
  exact ⟨discreteOmega_from_lieDarboux_lattice L x, PPlus0, PNeg0,
    nz_zero PPlus0, nz_zero PNeg0, hlight⟩

end OmegaSubclasses

end Papers.arxiv_2603_21870
