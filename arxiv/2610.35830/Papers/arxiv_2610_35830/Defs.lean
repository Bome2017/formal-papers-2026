module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Zubrilina,
   "Improved lattice-packing bounds in small dimensions", arXiv:2610.35830 (v1),
   https://arxiv.org/abs/2610.35830. Original paper copyright (c) 2026 Nina Zubrilina,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.CohnElkies.PoissonBound
public import TauCeti.Algebra.Module.ZLattice.Quotient

import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Lattice Point Density, Modulo-`2` Cosets, Coherence Counts, and Step-Weight Budgets

Foundational definitions and algebraic/analytic API for the modified Cohn–Elkies linear program of
Nina Zubrilina (`arXiv:2610.35830v1`):

- **Point density and optimal lattice packing density**: inverse covolume `pointDensity`
  ($\rho(\Lambda) = 1 / \mathrm{vol}(\mathbb{R}^n / \Lambda)$) and the optimal lattice packing
  density `optimalLatticePackingDensity`
  ($\Delta_n^{\mathrm{lat}} = v_n 2^{-n} \sup_\Lambda \rho(\Lambda)$), together with its exact
  identification with `EuclideanGeometry.latticePackingDensity`.
- **Modulo-`2` coset classes and opposite-pair counts**: the quotient `ModTwoClass`
  ($\Lambda / 2\Lambda$), ambient coset subsets `modTwoCoset`, open-ball coset slices
  `cosetShortSet`, and opposite-pair counts `cosetPairCount`
  ($N_C(t) = \frac{1}{2} \#\{v \in C : |v| < t\}$) with parity, monotonicity, and unit-minimum
  vanishing properties.
- **Coherence parameters and integer pair-counting bounds**: the upper radius threshold
  `cosetRadiusLimit` ($\min\{2, \sqrt{2 / (1 - n^{-1/2})}\}$), unconditional
  coherence `cosetCoherence` ($c(s) = 1 - 2 / s^2$), unconditional Welch pair
  bound `uncondPairBound` ($B(s)$), relative coherences
  `shortCoherence` ($c_a$) and `projCoherence` ($c'_a$), and
  conditional pair bound `condPairBound` ($A(a, s)$).
- **Admissible step weight functions and class budgets**: `StepWeight`, its
  totalized partition/height accessors `partPt` and `heightExt`, admissibility predicate
  `StepWeight.IsAdmissible`, step evaluation `StepWeight.eval` ($G(t)$), and class budgets
  `StepWeight.emptyBudget` ($\kappa_\emptyset$), `StepWeight.shortBudget` ($\kappa_j$), and
  `StepWeight.budget` ($\kappa(G)$), together with explicit admissible witnesses `zeroStepWeight`
  and `unitStepWeight` in every dimension $n \ge 2$.

## Main declarations

- **Point density and optimal lattice packing density (`Papers.arxiv_2610_35830`)**:
  `pointDensity`, `pointDensity_def`, `pointDensity_pos`,
  `optimalLatticePackingDensity`,
  `optimalLatticePackingDensity_def`,
  `optimalLatticePackingDensity_eq_latticePackingDensity`,
  `optimalLatticePackingDensity_pos`,
  `optimalLatticePackingDensity_le_one`,
  `mul_pointDensity_le_optimalLatticePackingDensity`,
  `optimalLatticePackingDensity_le_of_pointDensity_le`.
- **Modulo-`2` classes and opposite-pair counts (`Papers.arxiv_2610_35830`)**:
  `ModTwoClass`, `modTwoCoset`, `modTwoCoset_def`,
  `mem_modTwoCoset`, `modTwoCoset_subset`, `zero_mem_modTwoCoset_iff`,
  `zero_notMem_modTwoCoset`, `ne_zero_of_mem_modTwoCoset`,
  `neg_mem_modTwoCoset`, `modTwoCoset_zero`,
  `exists_sub_eq_two_smul_of_mem_modTwoCoset`,
  `exists_add_eq_two_smul_of_mem_modTwoCoset`,
  `pairwiseDisjoint_modTwoCoset`, `iUnion_modTwoCoset`,
  `card_modTwoClass`, `card_nonzero_modTwoClass`,
  `cosetShortSet`, `cosetShortSet_def`, `mem_cosetShortSet`,
  `neg_mem_cosetShortSet`, `cosetShortSet_mono`, `finite_cosetShortSet`,
  `even_ncard_cosetShortSet`, `cosetPairCount`, `cosetPairCount_def`,
  `two_mul_cosetPairCount`, `cast_cosetPairCount_eq_half_ncard`,
  `cosetPairCount_mono`, `cosetPairCount_eq_zero_of_le_one`.
- **Coherence parameters and integer pair bounds (`Papers.arxiv_2610_35830`)**:
  `cosetRadiusLimit`, `cosetRadiusLimit_def`,
  `cosetRadiusLimit_le_two`, `sqrt_two_lt_cosetRadiusLimit`,
  `cosetCoherence`, `cosetCoherence_def`,
  `cosetCoherence_sqrt_two`, `cosetCoherence_nonneg`,
  `cosetCoherence_lt_inv_sqrt`,
  `mul_cosetCoherence_sq_lt_one`,
  `uncondPairBound`, `uncondPairBound_def`,
  `uncondPairBound_sqrt_two`, `natCast_le_uncondPairBound`,
  `shortCoherence`, `shortCoherence_def`,
  `projCoherence`, `projCoherence_def`,
  `shortCoherence_pos_and_lt_one`, `projCoherence_pos`,
  `condPairBound`, `condPairBound_def`,
  `condPairBound_of_le_four`,
  `condPairBound_of_gt_four_of_lt_one`,
  `condPairBound_of_gt_four_of_ge_one`,
  `condPairBound_nonneg`,
  `condPairBound_le_uncondPairBound_sub_one`.
- **Step weights and class budgets (`Papers.arxiv_2610_35830`)**:
  `StepWeight`, `StepWeight.partPt`,
  `StepWeight.heightExt`, `StepWeight.IsAdmissible`,
  `StepWeight.eval`, `StepWeight.emptyBudget`,
  `StepWeight.shortBudget`, `StepWeight.budget`,
  `StepWeight.le_budget_emptyBudget`,
  `StepWeight.le_budget_shortBudget`,
  `StepWeight.budget_le_iff`,
  `StepWeight.budget_nonneg`,
  `StepWeight.budget_eq_zero_of_g_eq_zero`,
  `zeroStepWeight`, `isAdmissible_zeroStepWeight`,
  `budget_zeroStepWeight`, `unitStepWeight`,
  `isAdmissible_unitStepWeight`, `budget_unitStepWeight_pos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.35830v1`):
- Section 1 (Introduction): `pointDensity`,
  `optimalLatticePackingDensity`,
  `optimalLatticePackingDensity_eq_latticePackingDensity`.
- Section 2:
  - Modulo-$2$ classes $\Lambda / 2\Lambda$ and opposite-pair counts $N_C(t)$:
    `ModTwoClass`, `modTwoCoset`, `cosetShortSet`,
    `cosetPairCount`.
  - `\label{eq:B}`: `cosetRadiusLimit`, `cosetCoherence`,
    `uncondPairBound`.
  - `\label{eq:A}`: `shortCoherence`, `projCoherence`,
    `condPairBound`.
  - `\label{eq:weight}`: `StepWeight`,
    `StepWeight.IsAdmissible`, `StepWeight.eval`.
  - `\label{eq:kappa}`: `StepWeight.emptyBudget`,
    `StepWeight.shortBudget`, `StepWeight.budget`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35830

open EuclideanGeometry MeasureTheory Module ZLattice
open scoped FourierTransform Pointwise SchwartzMap

/-! ### 1. Point density $\rho(\Lambda)$ and optimal lattice packing density -/

section PointDensity

/-- Point density $\rho(\Lambda) = (\mathrm{covolume}(\Lambda))^{-1}$ of a $\mathbb{Z}$-submodule
`Λ` with respect to the canonical ambient volume measure. -/
noncomputable def pointDensity {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (Λ : Submodule ℤ E) : ℝ :=
  (ZLattice.covolume Λ)⁻¹

/-- Definitional unfolding of `pointDensity`. -/
theorem pointDensity_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (Λ : Submodule ℤ E) :
    pointDensity Λ = (ZLattice.covolume Λ)⁻¹ := rfl

/-- The point density of any full discrete $\mathbb{Z}$-lattice in a finite-dimensional real inner
product space is strictly positive. -/
theorem pointDensity_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    0 < pointDensity Λ := by
  rw [pointDensity_def]
  exact inv_pos.mpr (ZLattice.covolume_pos Λ MeasureTheory.volume)

end PointDensity

section OptimalLatticePackingDensity

/-- Optimal Euclidean lattice sphere-packing density
$\Delta_n^{\mathrm{lat}} = \frac{v_n}{2^n} \sup_\Lambda \rho(\Lambda)$, where the supremum ranges
over all full discrete lattices $\Lambda \subset \mathbb{R}^n$ of minimal nonzero vector norm $1$.
-/
noncomputable def optimalLatticePackingDensity (n : ℕ) : ℝ :=
  unitBallVolume n / (2 : ℝ) ^ n *
    sSup {ρ : ℝ | ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology Λ)
      (_ : IsZLattice ℝ Λ), ZLattice.IsUnitMinNorm Λ ∧ ρ = pointDensity Λ}

/-- Definitional unfolding of `optimalLatticePackingDensity`. -/
theorem optimalLatticePackingDensity_def (n : ℕ) :
    optimalLatticePackingDensity n =
      unitBallVolume n / (2 : ℝ) ^ n *
        sSup {ρ : ℝ | ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology Λ)
          (_ : IsZLattice ℝ Λ), ZLattice.IsUnitMinNorm Λ ∧ ρ = pointDensity Λ} := rfl

/-- In dimension $n \ge 1$, `optimalLatticePackingDensity n` coincides with
`EuclideanGeometry.latticePackingDensity n`. -/
theorem optimalLatticePackingDensity_eq_latticePackingDensity {n : ℕ} (hn : 1 ≤ n) :
    optimalLatticePackingDensity n = latticePackingDensity n := by
  rw [optimalLatticePackingDensity_def,
    latticePackingDensity_eq_unitBallVolume_div_two_pow_mul_sSup hn]
  simp_rw [pointDensity_def]

/-- In dimension $n \ge 1$, the optimal lattice packing density is strictly positive. -/
theorem optimalLatticePackingDensity_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < optimalLatticePackingDensity n := by
  rw [optimalLatticePackingDensity_eq_latticePackingDensity hn]
  exact latticePackingDensity_pos n

/-- In dimension $n \ge 1$, the optimal lattice packing density is at most $1$. -/
theorem optimalLatticePackingDensity_le_one {n : ℕ} (hn : 1 ≤ n) :
    optimalLatticePackingDensity n ≤ 1 := by
  rw [optimalLatticePackingDensity_eq_latticePackingDensity hn]
  exact latticePackingDensity_le_one n

private theorem unitMinNorm_pointDensity_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {ρ : ℝ | ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology Λ)
      (_ : IsZLattice ℝ Λ), ZLattice.IsUnitMinNorm Λ ∧ ρ = pointDensity Λ}.Nonempty := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let L := Submodule.span ℤ (Set.range o.toBasis)
  have hL : ZLattice.IsUnitMinNorm L := by
    dsimp only [L]
    rw [o.coe_toBasis]
    exact ZLattice.isUnitMinNorm_span_orthonormalBasis o
  exact ⟨pointDensity L, L, inferInstance, inferInstance, hL, rfl⟩

private theorem bddAbove_unitMinNorm_pointDensity {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {ρ : ℝ | ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology Λ)
      (_ : IsZLattice ℝ Λ), ZLattice.IsUnitMinNorm Λ ∧ ρ = pointDensity Λ} := by
  obtain ⟨h, -, h_re_nonneg, h_pos, h_nonpos, -⟩ := exists_cohnElkies_schwartz_witness hn
  refine ⟨h 0 / (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re, ?_⟩
  rintro _ ⟨Λ, hd, hz, hΛ, rfl⟩
  rw [pointDensity_def]
  exact ZLattice.covolume_inv_le_of_cohnElkies Λ
    (fun v hv hv0 ↦ hΛ.norm_ge_one hv hv0) h_re_nonneg h_pos h_nonpos

/-- Every full discrete lattice $\Lambda \subset \mathbb{R}^n$ ($n \ge 1$) of minimal nonzero norm
$1$ achieves packing density $v_n 2^{-n} \rho(\Lambda) \le \Delta_n^{\mathrm{lat}}$. -/
theorem mul_pointDensity_le_optimalLatticePackingDensity {n : ℕ} (hn : 1 ≤ n)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ZLattice.IsUnitMinNorm Λ) :
    unitBallVolume n / (2 : ℝ) ^ n * pointDensity Λ ≤
      optimalLatticePackingDensity n := by
  rw [optimalLatticePackingDensity_def]
  have hc_nonneg : 0 ≤ unitBallVolume n / (2 : ℝ) ^ n :=
    div_nonneg (unitBallVolume_pos n).le (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
  exact le_csSup (bddAbove_unitMinNorm_pointDensity hn) ⟨Λ, inferInstance, inferInstance, hΛ, rfl⟩

/-- Any uniform upper bound $B$ on `pointDensity Λ` over all full discrete unit-minimum
lattices $\Lambda \subset \mathbb{R}^n$ ($n \ge 1$) yields
$\Delta_n^{\mathrm{lat}} \le v_n 2^{-n} B$. -/
theorem optimalLatticePackingDensity_le_of_pointDensity_le {n : ℕ} (hn : 1 ≤ n) {B : ℝ}
    (hB : ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ]
      [IsZLattice ℝ Λ], ZLattice.IsUnitMinNorm Λ → pointDensity Λ ≤ B) :
    optimalLatticePackingDensity n ≤ unitBallVolume n / (2 : ℝ) ^ n * B := by
  rw [optimalLatticePackingDensity_def]
  have hc_nonneg : 0 ≤ unitBallVolume n / (2 : ℝ) ^ n :=
    div_nonneg (unitBallVolume_pos n).le (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
  refine csSup_le (unitMinNorm_pointDensity_nonempty hn) ?_
  rintro _ ⟨Λ, hd, hz, hΛ, rfl⟩
  exact hB Λ hΛ

end OptimalLatticePackingDensity

/-! ### 2. Modulo-`2` classes $\Lambda / 2\Lambda$ and opposite-pair counts $N_C(t)$ -/

section ModTwoCosets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quotient module $\Lambda / 2\Lambda$ of modulo-$2$ classes of a $\mathbb{Z}$-submodule `Λ` in a
real normed space. -/
abbrev ModTwoClass (Λ : Submodule ℤ E) : Type _ :=
  Λ ⧸ (((2 : ℕ) : ℝ) • Λ).submoduleOf Λ

/-- Ambient subset of `E` consisting of all lattice vectors in `Λ` projecting to the modulo-$2$
class `C : ModTwoClass Λ`. -/
def modTwoCoset (Λ : Submodule ℤ E) (C : ModTwoClass Λ) : Set E :=
  {v : E | ∃ x : Λ, (x : E) = v ∧ Submodule.Quotient.mk x = C}

/-- Definitional unfolding of `modTwoCoset`. -/
theorem modTwoCoset_def (Λ : Submodule ℤ E) (C : ModTwoClass Λ) :
    modTwoCoset Λ C = {v : E | ∃ x : Λ, (x : E) = v ∧ Submodule.Quotient.mk x = C} := rfl

@[simp, grind =]
theorem mem_modTwoCoset {Λ : Submodule ℤ E} {C : ModTwoClass Λ} {v : E} :
    v ∈ modTwoCoset Λ C ↔ ∃ x : Λ, (x : E) = v ∧ Submodule.Quotient.mk x = C := Iff.rfl

/-- Every modulo-$2$ coset of `Λ` is contained in `(Λ : Set E)`. -/
theorem modTwoCoset_subset (Λ : Submodule ℤ E) (C : ModTwoClass Λ) :
    modTwoCoset Λ C ⊆ (Λ : Set E) := by
  rintro v ⟨x, rfl, -⟩
  exact x.2

/-- The zero vector belongs to `modTwoCoset Λ C` if and only if `C = 0`. -/
theorem zero_mem_modTwoCoset_iff {Λ : Submodule ℤ E} {C : ModTwoClass Λ} :
    (0 : E) ∈ modTwoCoset Λ C ↔ C = 0 := by
  rw [mem_modTwoCoset]
  constructor
  · rintro ⟨x, hx0, rfl⟩
    have hx : x = 0 := Subtype.ext hx0
    rw [hx, Submodule.Quotient.mk_zero]
  · rintro rfl
    exact ⟨0, Submodule.coe_zero, Submodule.Quotient.mk_zero _⟩

/-- A nonzero modulo-$2$ class of `Λ` does not contain `0`. -/
theorem zero_notMem_modTwoCoset {Λ : Submodule ℤ E} {C : ModTwoClass Λ} (hC : C ≠ 0) :
    (0 : E) ∉ modTwoCoset Λ C :=
  mt zero_mem_modTwoCoset_iff.mp hC

/-- Every vector in a nonzero modulo-$2$ coset of `Λ` is nonzero. -/
theorem ne_zero_of_mem_modTwoCoset {Λ : Submodule ℤ E} {C : ModTwoClass Λ} (hC : C ≠ 0)
    {v : E} (hv : v ∈ modTwoCoset Λ C) : v ≠ 0 := by
  rintro rfl
  exact zero_notMem_modTwoCoset hC hv

/-- Every modulo-$2$ coset of `Λ` is symmetric under negation (`v` and `-v` differ by `2 • v`). -/
theorem neg_mem_modTwoCoset {Λ : Submodule ℤ E} {C : ModTwoClass Λ}
    {v : E} (hv : v ∈ modTwoCoset Λ C) : -v ∈ modTwoCoset Λ C := by
  rcases hv with ⟨x, rfl, rfl⟩
  refine ⟨-x, rfl, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [ZLattice.mem_smul_submoduleOf_iff]
  exact ⟨-x, by rw [two_nsmul, sub_eq_add_neg]⟩

/-- The zero class in $\Lambda / 2\Lambda$ is precisely
$2\Lambda = (2 : \mathbb{R}) \bullet \Lambda$. -/
theorem modTwoCoset_zero (Λ : Submodule ℤ E) :
    modTwoCoset Λ 0 = (2 : ℝ) • (Λ : Set E) := by
  ext v
  simp only [mem_modTwoCoset, Submodule.Quotient.mk_eq_zero, ZLattice.mem_smul_submoduleOf_iff,
    Set.mem_smul_set, SetLike.mem_coe]
  constructor
  · rintro ⟨x, rfl, w, rfl⟩
    refine ⟨(w : E), w.2, ?_⟩
    rw [AddSubmonoidClass.coe_nsmul, two_nsmul, two_smul]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(2 : ℕ) • ⟨u, hu⟩, ?_, ⟨u, hu⟩, rfl⟩
    rw [AddSubmonoidClass.coe_nsmul, two_nsmul, two_smul]

/-- If `v` and `w` lie in the same modulo-$2$ coset of `Λ`, then `v - w = 2 • u` for some `u ∈ Λ`.
-/
theorem exists_sub_eq_two_smul_of_mem_modTwoCoset {Λ : Submodule ℤ E} {C : ModTwoClass Λ}
    {v w : E} (hv : v ∈ modTwoCoset Λ C) (hw : w ∈ modTwoCoset Λ C) :
    ∃ u ∈ Λ, v - w = (2 : ℝ) • u := by
  rcases hv with ⟨x, rfl, rfl⟩
  rcases hw with ⟨y, rfl, hxy⟩
  have hmem : x - y ∈ (((2 : ℕ) : ℝ) • Λ).submoduleOf Λ :=
    (Submodule.Quotient.eq _).mp hxy.symm
  obtain ⟨u, hu⟩ := (ZLattice.mem_smul_submoduleOf_iff (c := 2)).mp hmem
  refine ⟨(u : E), u.2, ?_⟩
  have hcoe : ((x - y : Λ) : E) = (((2 : ℕ) • u : Λ) : E) := congrArg Subtype.val hu.symm
  rw [Submodule.coe_sub, AddSubmonoidClass.coe_nsmul, two_nsmul] at hcoe
  rw [two_smul]
  exact hcoe

/-- If `v` and `w` lie in the same modulo-$2$ coset of `Λ`, then `v + w = 2 • u` for some `u ∈ Λ`.
-/
theorem exists_add_eq_two_smul_of_mem_modTwoCoset {Λ : Submodule ℤ E} {C : ModTwoClass Λ}
    {v w : E} (hv : v ∈ modTwoCoset Λ C) (hw : w ∈ modTwoCoset Λ C) :
    ∃ u ∈ Λ, v + w = (2 : ℝ) • u := by
  obtain ⟨u, hu, hsub⟩ := exists_sub_eq_two_smul_of_mem_modTwoCoset hv (neg_mem_modTwoCoset hw)
  rw [sub_neg_eq_add] at hsub
  exact ⟨u, hu, hsub⟩

/-- Distinct modulo-$2$ classes of `Λ` have disjoint ambient cosets in `E`. -/
theorem pairwiseDisjoint_modTwoCoset (Λ : Submodule ℤ E) :
    Pairwise (Function.onFun Disjoint (modTwoCoset Λ)) := by
  intro C₁ C₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro v ⟨x₁, rfl, rfl⟩ ⟨x₂, hx₂, hC₂⟩
  have hx : x₂ = x₁ := Subtype.ext hx₂
  subst hx
  exact hne hC₂

/-- The modulo-$2$ cosets of `Λ` partition `(Λ : Set E)`. -/
theorem iUnion_modTwoCoset (Λ : Submodule ℤ E) :
    (⋃ C : ModTwoClass Λ, modTwoCoset Λ C) = (Λ : Set E) := by
  ext v
  simp only [Set.mem_iUnion, mem_modTwoCoset, SetLike.mem_coe]
  constructor
  · rintro ⟨_, x, rfl, -⟩
    exact x.2
  · intro hv
    exact ⟨Submodule.Quotient.mk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩

/-- Subset $\{v \in C : \|v\| < t\}$ of vectors strictly shorter than `t` in a modulo-$2$ coset
`C`. -/
def cosetShortSet (Λ : Submodule ℤ E) (C : ModTwoClass Λ) (t : ℝ) : Set E :=
  {v ∈ modTwoCoset Λ C | ‖v‖ < t}

/-- Definitional unfolding of `cosetShortSet`. -/
theorem cosetShortSet_def (Λ : Submodule ℤ E) (C : ModTwoClass Λ) (t : ℝ) :
    cosetShortSet Λ C t = {v ∈ modTwoCoset Λ C | ‖v‖ < t} := rfl

@[simp, grind =]
theorem mem_cosetShortSet {Λ : Submodule ℤ E} {C : ModTwoClass Λ} {t : ℝ} {v : E} :
    v ∈ cosetShortSet Λ C t ↔ v ∈ modTwoCoset Λ C ∧ ‖v‖ < t := Iff.rfl

/-- `cosetShortSet Λ C t` is invariant under negation. -/
theorem neg_mem_cosetShortSet {Λ : Submodule ℤ E} {C : ModTwoClass Λ} {t : ℝ}
    {v : E} (hv : v ∈ cosetShortSet Λ C t) : -v ∈ cosetShortSet Λ C t :=
  ⟨neg_mem_modTwoCoset hv.1, by simpa only [norm_neg] using hv.2⟩

/-- `cosetShortSet Λ C t` is monotone in the radius bound `t`. -/
theorem cosetShortSet_mono {Λ : Submodule ℤ E} {C : ModTwoClass Λ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    cosetShortSet Λ C t₁ ⊆ cosetShortSet Λ C t₂ :=
  fun _ hv ↦ ⟨hv.1, hv.2.trans_le ht⟩

/-- Opposite-pair count $N_C(t) = \lfloor \#\{v \in C : \|v\| < t\} / 2 \rfloor$, equal to exact
half-cardinality for every nonzero class `C` of a discrete lattice. -/
noncomputable def cosetPairCount (Λ : Submodule ℤ E) (C : ModTwoClass Λ) (t : ℝ) : ℕ :=
  (cosetShortSet Λ C t).ncard / 2

/-- Definitional unfolding of `cosetPairCount`. -/
theorem cosetPairCount_def (Λ : Submodule ℤ E) (C : ModTwoClass Λ) (t : ℝ) :
    cosetPairCount Λ C t = (cosetShortSet Λ C t).ncard / 2 := rfl

/-- If every nonzero vector of `Λ` has norm at least `1`, then for any nonzero modulo-$2$ class `C`
and `t ≤ 1`, `cosetPairCount Λ C t = 0`. -/
theorem cosetPairCount_eq_zero_of_le_one {Λ : Submodule ℤ E}
    (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {C : ModTwoClass Λ} (hC : C ≠ 0) {t : ℝ} (ht : t ≤ 1) :
    cosetPairCount Λ C t = 0 := by
  have hempty : cosetShortSet Λ C t = ∅ := by
    ext v
    simp only [mem_cosetShortSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hlt
    have hge : 1 ≤ ‖v‖ :=
      hΛ v (modTwoCoset_subset Λ C hv) (ne_zero_of_mem_modTwoCoset hC hv)
    linarith
  rw [cosetPairCount_def, hempty, Set.ncard_empty]

end ModTwoCosets

section FiniteCosetCounts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a full discrete lattice `Λ` in a finite-dimensional real normed space `E`, the quotient
`ModTwoClass Λ` has cardinality $2^{\dim_{\mathbb{R}} E}$. -/
theorem card_modTwoClass (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Fintype.card (ModTwoClass Λ) = 2 ^ Module.finrank ℝ E := by
  rw [← Nat.card_eq_fintype_card]
  exact ZLattice.card_quotient_smul_submoduleOf Λ 2

/-- For a full discrete lattice `Λ` in `E`, there are $2^{\dim_{\mathbb{R}} E} - 1$ nonzero
modulo-$2$ classes in `ModTwoClass Λ`. -/
theorem card_nonzero_modTwoClass (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    [DecidableEq (ModTwoClass Λ)] :
    ((Finset.univ : Finset (ModTwoClass Λ)).erase 0).card = 2 ^ Module.finrank ℝ E - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_modTwoClass]

/-- For any discrete $\mathbb{Z}$-submodule `Λ` of a finite-dimensional real normed space, the set
`cosetShortSet Λ C t` of coset vectors of norm strictly less than `t` is finite. -/
theorem finite_cosetShortSet (Λ : Submodule ℤ E) [DiscreteTopology Λ] (C : ModTwoClass Λ)
    (t : ℝ) :
    (cosetShortSet Λ C t).Finite :=
  (Λ.toAddSubgroup.finite_inter Metric.isBounded_ball).subset fun _ hv ↦
    ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hv.2, modTwoCoset_subset Λ C hv.1⟩

private theorem even_card_of_involutive_ne {α : Type*} (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hxs⟩
    · rw [Finset.card_empty] at hn
      subst hn
      exact ⟨0, rfl⟩
    · have hfx_s : f x ∈ s := hmem x hxs
      have hfx_ne : f x ≠ x := hne x hxs
      let s' : Finset α := (s.erase x).erase (f x)
      have hfx_er : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx_s⟩
      have hcard_er : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hxs
      have hcard_s' : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_er
      have hlt : s'.card < n := by omega
      have hmem' : ∀ z ∈ s', f z ∈ s' := by
        intro z hz
        have hz_ne_fx : z ≠ f x := (Finset.mem_erase.mp hz).1
        have hz_er : z ∈ s.erase x := (Finset.mem_erase.mp hz).2
        have hz_ne_x : z ≠ x := (Finset.mem_erase.mp hz_er).1
        have hz_s : z ∈ s := (Finset.mem_erase.mp hz_er).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hz_s⟩⟩
        · intro hfz
          apply hz_ne_x
          rw [← hinv z hz_s, hfz, hinv x hxs]
        · intro hfz
          apply hz_ne_fx
          rw [← hinv z hz_s, hfz]
      have hsub : s' ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hev' : Even s'.card :=
        ih s'.card hlt s' (fun z hz ↦ hmem' z hz) (fun z hz ↦ hinv z (hsub hz))
          (fun z hz ↦ hne z (hsub hz)) rfl
      have hadd : s.card = s'.card + 2 := by omega
      rw [← hn, hadd]
      exact hev'.add ⟨1, rfl⟩

/-- In any nonzero modulo-$2$ class `C` of a discrete $\mathbb{Z}$-submodule `Λ`, the short-vector
set `cosetShortSet Λ C t` has even cardinality (paired into $\{\pm v\}$ with $-v \ne v$). -/
theorem even_ncard_cosetShortSet {Λ : Submodule ℤ E} [DiscreteTopology Λ] {C : ModTwoClass Λ}
    (hC : C ≠ 0) (t : ℝ) :
    Even (cosetShortSet Λ C t).ncard := by
  classical
  let hfin := finite_cosetShortSet Λ C t
  let F := hfin.toFinset
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  refine even_card_of_involutive_ne F (fun v ↦ -v) ?_ (fun v _ ↦ neg_neg v) ?_
  · intro v hv
    exact hfin.mem_toFinset.mpr (neg_mem_cosetShortSet (hfin.mem_toFinset.mp hv))
  · intro v hv heq
    have hv_mem : v ∈ cosetShortSet Λ C t := hfin.mem_toFinset.mp hv
    have hv_ne : v ≠ 0 := ne_zero_of_mem_modTwoCoset hC hv_mem.1
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rw 1 [← heq]
      exact neg_add_cancel v
    rcases smul_eq_zero.mp h2 with h20 | hv0
    · norm_num at h20
    · exact hv_ne hv0

/-- For any nonzero modulo-$2$ class `C` of a discrete lattice `Λ`, twice the opposite-pair count
`cosetPairCount Λ C t` equals `(cosetShortSet Λ C t).ncard`. -/
theorem two_mul_cosetPairCount {Λ : Submodule ℤ E} [DiscreteTopology Λ] {C : ModTwoClass Λ}
    (hC : C ≠ 0) (t : ℝ) :
    2 * cosetPairCount Λ C t = (cosetShortSet Λ C t).ncard := by
  rw [cosetPairCount_def]
  obtain ⟨k, hk⟩ := even_ncard_cosetShortSet hC t
  rw [hk]
  omega

/-- Real-cast form of $N_C(t) = \frac{1}{2} \#\{v \in C : \|v\| < t\}$ for a nonzero class `C`. -/
theorem cast_cosetPairCount_eq_half_ncard {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    {C : ModTwoClass Λ} (hC : C ≠ 0) (t : ℝ) :
    (cosetPairCount Λ C t : ℝ) = (1 / 2 : ℝ) * ((cosetShortSet Λ C t).ncard : ℝ) := by
  have h2 := congrArg (Nat.cast (R := ℝ)) (two_mul_cosetPairCount hC t)
  push_cast at h2
  linarith

/-- Monotonicity of the opposite-pair count `cosetPairCount Λ C t` in `t`. -/
theorem cosetPairCount_mono {Λ : Submodule ℤ E} [DiscreteTopology Λ] {C : ModTwoClass Λ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    cosetPairCount Λ C t₁ ≤ cosetPairCount Λ C t₂ := by
  rw [cosetPairCount_def, cosetPairCount_def]
  exact Nat.div_le_div_right
    (Set.ncard_le_ncard (cosetShortSet_mono ht) (finite_cosetShortSet Λ C t₂))

end FiniteCosetCounts

/-! ### 3. Counting bound functions $c(s)$, $B(s)$, $c_a$, $c'_a$, and $A(a, s)$ -/

section CountingBoundFunctions

/-- Upper radius limit $\min\{2, \sqrt{2 / (1 - n^{-1/2})}\}$ for admissible partition points in
dimension `n`. -/
noncomputable def cosetRadiusLimit (n : ℕ) : ℝ :=
  min 2 (Real.sqrt (2 / (1 - (n : ℝ) ^ (-(1 / 2 : ℝ)))))

/-- Definitional unfolding of `cosetRadiusLimit`. -/
theorem cosetRadiusLimit_def (n : ℕ) :
    cosetRadiusLimit n = min 2 (Real.sqrt (2 / (1 - (n : ℝ) ^ (-(1 / 2 : ℝ))))) := rfl

/-- `cosetRadiusLimit n` never exceeds `2`. -/
theorem cosetRadiusLimit_le_two (n : ℕ) : cosetRadiusLimit n ≤ 2 :=
  min_le_left _ _

private theorem rpow_neg_half_eq_inv_sqrt (n : ℕ) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]

private theorem inv_sqrt_pos_and_lt_one {n : ℕ} (hn : 2 ≤ n) :
    0 < (Real.sqrt (n : ℝ))⁻¹ ∧ (Real.sqrt (n : ℝ))⁻¹ < 1 := by
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsqrt_gt_one : 1 < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hn_gt_one
  exact ⟨inv_pos.mpr ( zero_lt_one.trans hsqrt_gt_one ), inv_lt_one_of_one_lt₀ hsqrt_gt_one⟩

private theorem one_lt_sqrt_two_and_lt_two : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

/-- For every dimension $n \ge 2$, $\sqrt{2} < \mathrm{cosetRadiusLimit}(n)$. -/
theorem sqrt_two_lt_cosetRadiusLimit {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt 2 < cosetRadiusLimit n := by
  rw [cosetRadiusLimit_def, lt_min_iff, rpow_neg_half_eq_inv_sqrt]
  refine ⟨one_lt_sqrt_two_and_lt_two.2, ?_⟩
  obtain ⟨hinv_pos, hinv_lt⟩ := inv_sqrt_pos_and_lt_one hn
  have hden_pos : 0 < 1 - (Real.sqrt (n : ℝ))⁻¹ := sub_pos.mpr hinv_lt
  have hgt_two : 2 < 2 / (1 - (Real.sqrt (n : ℝ))⁻¹) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  exact Real.sqrt_lt_sqrt zero_le_two hgt_two

/-- Unconditional coset coherence bound $c(s) = 1 - 2 / s^2$. -/
noncomputable def cosetCoherence (s : ℝ) : ℝ :=
  1 - 2 / s ^ 2

/-- Definitional unfolding of `cosetCoherence`. -/
theorem cosetCoherence_def (s : ℝ) : cosetCoherence s = 1 - 2 / s ^ 2 := rfl

/-- At $s = \sqrt{2}$, the unconditional coherence $c(\sqrt{2})$ vanishes. -/
theorem cosetCoherence_sqrt_two : cosetCoherence (Real.sqrt 2) = 0 := by
  rw [cosetCoherence_def, Real.sq_sqrt zero_le_two, div_self two_ne_zero, sub_self]

/-- For $s \ge \sqrt{2}$, the coherence $c(s)$ is nonnegative. -/
theorem cosetCoherence_nonneg {s : ℝ} (hs : Real.sqrt 2 ≤ s) : 0 ≤ cosetCoherence s := by
  rw [cosetCoherence_def, sub_nonneg]
  have hs_pos : 0 < s := (zero_lt_one.trans one_lt_sqrt_two_and_lt_two.1).trans_le hs
  have hsq : 2 ≤ s ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [Real.sqrt_nonneg 2]
  exact (div_le_one (sq_pos_of_pos hs_pos)).mpr hsq

/-- For $n \ge 2$ and $\sqrt{2} \le s < \mathrm{cosetRadiusLimit}(n)$, $c(s) < 1 / \sqrt{n}$. -/
theorem cosetCoherence_lt_inv_sqrt {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs_lo : Real.sqrt 2 ≤ s) (hs_hi : s < cosetRadiusLimit n) :
    cosetCoherence s < 1 / Real.sqrt (n : ℝ) := by
  rw [cosetRadiusLimit_def, lt_min_iff, rpow_neg_half_eq_inv_sqrt] at hs_hi
  obtain ⟨hinv_pos, hinv_lt⟩ := inv_sqrt_pos_and_lt_one hn
  have hden_pos : 0 < 1 - (Real.sqrt (n : ℝ))⁻¹ := sub_pos.mpr hinv_lt
  have hs_pos : 0 < s := (zero_lt_one.trans one_lt_sqrt_two_and_lt_two.1).trans_le hs_lo
  have hfrac_pos : 0 < 2 / (1 - (Real.sqrt (n : ℝ))⁻¹) := div_pos zero_lt_two hden_pos
  have hsq_lt : s ^ 2 < 2 / (1 - (Real.sqrt (n : ℝ))⁻¹) := by
    have hsq := sq_lt_sq₀ hs_pos.le (Real.sqrt_nonneg _) |>.mpr hs_hi.2
    rwa [Real.sq_sqrt hfrac_pos.le] at hsq
  have hmul_lt : s ^ 2 * (1 - (Real.sqrt (n : ℝ))⁻¹) < 2 := (lt_div_iff₀ hden_pos).mp hsq_lt
  have hdiv_gt : 1 - (Real.sqrt (n : ℝ))⁻¹ < 2 / s ^ 2 :=
    (lt_div_iff₀ (sq_pos_of_pos hs_pos)).mpr (by linarith)
  rw [cosetCoherence_def, one_div]
  linarith

/-- For $n \ge 2$ and $\sqrt{2} \le s < \mathrm{cosetRadiusLimit}(n)$, $n \cdot c(s)^2 < 1$. -/
theorem mul_cosetCoherence_sq_lt_one {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs_lo : Real.sqrt 2 ≤ s) (hs_hi : s < cosetRadiusLimit n) :
    (n : ℝ) * cosetCoherence s ^ 2 < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc_nn : 0 ≤ cosetCoherence s := cosetCoherence_nonneg hs_lo
  have hc_lt : cosetCoherence s < 1 / Real.sqrt (n : ℝ) :=
    cosetCoherence_lt_inv_sqrt hn hs_lo hs_hi
  have hsq_lt : cosetCoherence s ^ 2 < (1 / Real.sqrt (n : ℝ)) ^ 2 :=
    sq_lt_sq₀ hc_nn (by positivity) |>.mpr hc_lt
  rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le] at hsq_lt
  have hmul := mul_lt_mul_of_pos_left hsq_lt hn_pos
  rwa [mul_one_div_cancel hn_pos.ne'] at hmul

/-- Unconditional integer upper bound $B(s) = \lfloor n(1 - c(s)^2) / (1 - n c(s)^2) \rfloor$ on
the number of opposite pairs shorter than $s$ in a nonzero modulo-$2$ coset. -/
noncomputable def uncondPairBound (n : ℕ) (s : ℝ) : ℤ :=
  ⌊(n : ℝ) * (1 - cosetCoherence s ^ 2) / (1 - (n : ℝ) * cosetCoherence s ^ 2)⌋

/-- Definitional unfolding of `uncondPairBound`. -/
theorem uncondPairBound_def (n : ℕ) (s : ℝ) :
    uncondPairBound n s =
      ⌊(n : ℝ) * (1 - cosetCoherence s ^ 2) / (1 - (n : ℝ) * cosetCoherence s ^ 2)⌋ := rfl

/-- At $s = \sqrt{2}$, the unconditional bound satisfies $B(\sqrt{2}) = n$. -/
theorem uncondPairBound_sqrt_two (n : ℕ) : uncondPairBound n (Real.sqrt 2) = (n : ℤ) := by
  simp [uncondPairBound_def, cosetCoherence_sqrt_two]

/-- For $n \ge 2$ and $\sqrt{2} \le s < \mathrm{cosetRadiusLimit}(n)$, $n \le B(s)$. -/
theorem natCast_le_uncondPairBound {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs_lo : Real.sqrt 2 ≤ s) (hs_hi : s < cosetRadiusLimit n) :
    (n : ℤ) ≤ uncondPairBound n s := by
  rw [uncondPairBound_def, Int.le_floor, Int.cast_natCast]
  have hden_pos : 0 < 1 - (n : ℝ) * cosetCoherence s ^ 2 :=
    sub_pos.mpr (mul_cosetCoherence_sq_lt_one hn hs_lo hs_hi)
  rw [le_div_iff₀ hden_pos]
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsub : 1 - (n : ℝ) * cosetCoherence s ^ 2 ≤ 1 - cosetCoherence s ^ 2 := by
    nlinarith [sq_nonneg (cosetCoherence s)]
  exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg n)

/-- Cross-coherence $c_a = (a^2 + s^2 - 4) / (2 a s)$ between a short pair of norm $< a$ and
another pair of norm $< s$ in the same modulo-$2$ coset. -/
noncomputable def shortCoherence (a s : ℝ) : ℝ :=
  (a ^ 2 + s ^ 2 - 4) / (2 * a * s)

/-- Definitional unfolding of `shortCoherence`. -/
theorem shortCoherence_def (a s : ℝ) :
    shortCoherence a s = (a ^ 2 + s ^ 2 - 4) / (2 * a * s) := rfl

/-- Projected coherence $c'_a = (c(s) + c_a^2) / (1 - c_a^2)$ on the orthogonal hyperplane to a
short vector of norm $< a$. -/
noncomputable def projCoherence (a s : ℝ) : ℝ :=
  (cosetCoherence s + shortCoherence a s ^ 2) / (1 - shortCoherence a s ^ 2)

/-- Definitional unfolding of `projCoherence`. -/
theorem projCoherence_def (a s : ℝ) :
    projCoherence a s =
      (cosetCoherence s + shortCoherence a s ^ 2) / (1 - shortCoherence a s ^ 2) := rfl

/-- For $1 \le a \le \sqrt{2} \le s < 2$ with $4 < a^2 + s^2$, the cross-coherence satisfies
$0 < c_a < 1$. -/
theorem shortCoherence_pos_and_lt_one {a s : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ Real.sqrt 2)
    (hs1 : Real.sqrt 2 ≤ s) (hs2 : s < 2) (hsum : 4 < a ^ 2 + s ^ 2) :
    0 < shortCoherence a s ∧ shortCoherence a s < 1 := by
  have ha_le_s : a ≤ s := ha2.trans hs1
  have hs_pos : 0 < s := (zero_lt_one.trans_le ha1).trans_le ha_le_s
  have hden_pos : 0 < 2 * a * s := by positivity
  rw [shortCoherence_def]
  refine ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr ?_⟩
  have hdiff_nn : 0 ≤ s - a := sub_nonneg.mpr ha_le_s
  have hdiff_lt : s - a < 1 := by linarith
  nlinarith

/-- For $1 \le a \le \sqrt{2} \le s < 2$ with $4 < a^2 + s^2$, the projected coherence $c'_a$ is
strictly positive. -/
theorem projCoherence_pos {a s : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ Real.sqrt 2)
    (hs1 : Real.sqrt 2 ≤ s) (hs2 : s < 2) (hsum : 4 < a ^ 2 + s ^ 2) :
    0 < projCoherence a s := by
  obtain ⟨hc_pos, hc_lt⟩ := shortCoherence_pos_and_lt_one ha1 ha2 hs1 hs2 hsum
  have hcs_nn : 0 ≤ cosetCoherence s := cosetCoherence_nonneg hs1
  have hsq_lt : shortCoherence a s ^ 2 < 1 := by nlinarith
  rw [projCoherence_def]
  exact div_pos (by nlinarith) (sub_pos.mpr hsq_lt)

/-- Conditional integer upper bound $A(a, s)$ on the number of remaining opposite pairs of norm
$< s$ in a modulo-$2$ coset containing a short pair of norm $< a$. -/
noncomputable def condPairBound (n : ℕ) (a s : ℝ) : ℤ :=
  if a ^ 2 + s ^ 2 ≤ 4 then 0
  else if ((n - 1 : ℕ) : ℝ) * projCoherence a s ^ 2 < 1 then
    min (uncondPairBound n s - 1)
      ⌊((n - 1 : ℕ) : ℝ) * (1 - projCoherence a s ^ 2) /
        (1 - ((n - 1 : ℕ) : ℝ) * projCoherence a s ^ 2)⌋
  else uncondPairBound n s - 1

/-- Definitional unfolding of `condPairBound`. -/
theorem condPairBound_def (n : ℕ) (a s : ℝ) :
    condPairBound n a s =
      if a ^ 2 + s ^ 2 ≤ 4 then 0
      else if ((n - 1 : ℕ) : ℝ) * projCoherence a s ^ 2 < 1 then
        min (uncondPairBound n s - 1)
          ⌊((n - 1 : ℕ) : ℝ) * (1 - projCoherence a s ^ 2) /
            (1 - ((n - 1 : ℕ) : ℝ) * projCoherence a s ^ 2)⌋
      else uncondPairBound n s - 1 := rfl

/-- When $a^2 + s^2 \le 4$, `condPairBound n a s = 0`. -/
theorem condPairBound_of_le_four (n : ℕ) {a s : ℝ} (h : a ^ 2 + s ^ 2 ≤ 4) :
    condPairBound n a s = 0 := by
  rw [condPairBound_def, ite_eq_left h]

/-- When $4 < a^2 + s^2$ and $(n - 1)(c'_a)^2 < 1$, `condPairBound n a s` takes the relative Welch
branch. -/
theorem condPairBound_of_gt_four_of_lt_one (n : ℕ) {a s : ℝ} (hsum : 4 < a ^ 2 + s ^ 2)
    (hproj : ((n - 1 : ℕ) : ℝ) * projCoherence a s ^ 2 < 1) :
    condPairBound n a s =
      min (uncondPairBound n s - 1)
        ⌊((n - 1 : ℕ) : ℝ) * (1 - projCoherence a s ^ 2) /
          (1 - ((n - 1 : ℕ) : ℝ) * projCoherence a s ^ 2)⌋ := by
  rw [condPairBound_def, ite_eq_right (not_le.mpr hsum), ite_eq_left hproj]

/-- When $4 < a^2 + s^2$ and $(n - 1)(c'_a)^2 \ge 1$, `condPairBound n a s = B(s) - 1`. -/
theorem condPairBound_of_gt_four_of_ge_one (n : ℕ) {a s : ℝ} (hsum : 4 < a ^ 2 + s ^ 2)
    (hproj : 1 ≤ ((n - 1 : ℕ) : ℝ) * projCoherence a s ^ 2) :
    condPairBound n a s = uncondPairBound n s - 1 := by
  rw [condPairBound_def, ite_eq_right (not_le.mpr hsum), ite_eq_right (not_lt.mpr hproj)]

/-- For $n \ge 2$ and $\sqrt{2} \le s < \mathrm{cosetRadiusLimit}(n)$, `condPairBound n a s` is
nonnegative for every `a : ℝ`. -/
theorem condPairBound_nonneg {n : ℕ} (hn : 2 ≤ n) {a s : ℝ}
    (hs1 : Real.sqrt 2 ≤ s) (hs2 : s < cosetRadiusLimit n) :
    0 ≤ condPairBound n a s := by
  have hB : (n : ℤ) ≤ uncondPairBound n s := natCast_le_uncondPairBound hn hs1 hs2
  have hn_int : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hB1 : 0 ≤ uncondPairBound n s - 1 := by omega
  rw [condPairBound_def]
  split_ifs with h4 hproj
  · exact le_rfl
  · refine le_min hB1 (Int.floor_nonneg.mpr ?_)
    have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hsq_lt_one : projCoherence a s ^ 2 < 1 := by nlinarith [sq_nonneg (projCoherence a s)]
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hsq_lt_one.le))
      (sub_pos.mpr hproj).le
  · exact hB1

/-- For $n \ge 2$ and $\sqrt{2} \le s < \mathrm{cosetRadiusLimit}(n)$,
`condPairBound n a s ≤ uncondPairBound n s - 1`. -/
theorem condPairBound_le_uncondPairBound_sub_one {n : ℕ} (hn : 2 ≤ n) {a s : ℝ}
    (hs1 : Real.sqrt 2 ≤ s) (hs2 : s < cosetRadiusLimit n) :
    condPairBound n a s ≤ uncondPairBound n s - 1 := by
  have hB : (n : ℤ) ≤ uncondPairBound n s := natCast_le_uncondPairBound hn hs1 hs2
  have hn_int : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  rw [condPairBound_def]
  split_ifs
  · omega
  · exact min_le_left _ _
  · exact le_rfl

end CountingBoundFunctions

/-! ### 4. Step functions $G$ and budgets $\kappa_\emptyset, \kappa_j, \kappa(G)$ -/

section StepWeightsAndBudgets

/-- Data of a step weight function $G : [0, \infty) \to [0, \infty)$ in dimension `n`, consisting
of an interval count `M`, the partition index `J` marking $\sqrt{2}$, partition points
$e_0, \dots, e_M$, and step heights $g_0, \dots, g_{M - 1}$. -/
@[ext]
structure StepWeight (n : ℕ) where
  /-- Number of partition intervals $[e_b, e_{b + 1})$. -/
  M : ℕ
  /-- Partition index at which $e_J = \sqrt{2}$. -/
  J : ℕ
  /-- Partition endpoints $e_0, \dots, e_M$. -/
  e : Fin (M + 1) → ℝ
  /-- Step heights $g_0, \dots, g_{M - 1}$ on $[e_b, e_{b + 1})$. -/
  g : Fin M → ℝ

namespace StepWeight

variable {n : ℕ}

/-- Totalized partition-point accessor returning `G.e ⟨k, hk⟩` for `k < G.M + 1` and `0` otherwise.
-/
def partPt (G : StepWeight n) (k : ℕ) : ℝ :=
  if hk : k < G.M + 1 then G.e ⟨k, hk⟩ else 0

/-- Definitional unfolding of `StepWeight.partPt`. -/
theorem partPt_def (G : StepWeight n) (k : ℕ) :
    G.partPt k = if hk : k < G.M + 1 then G.e ⟨k, hk⟩ else 0 := rfl

@[simp, grind =]
theorem partPt_coe (G : StepWeight n) (k : Fin (G.M + 1)) :
    G.partPt k = G.e k :=
  dite_eq_left k.isLt

/-- Evaluation of `G.partPt k` when `k < G.M + 1`. -/
theorem partPt_of_lt (G : StepWeight n) {k : ℕ} (hk : k < G.M + 1) :
    G.partPt k = G.e ⟨k, hk⟩ :=
  dite_eq_left hk

@[simp, grind =]
theorem partPt_of_ge (G : StepWeight n) {k : ℕ} (hk : G.M + 1 ≤ k) :
    G.partPt k = 0 :=
  dite_eq_right (not_lt.mpr hk)

/-- Totalized step-height accessor returning `G.g ⟨b, hb⟩` for `b < G.M` and `0` for `b ≥ G.M`
(in particular encoding the convention $g_M = 0$). -/
def heightExt (G : StepWeight n) (b : ℕ) : ℝ :=
  if hb : b < G.M then G.g ⟨b, hb⟩ else 0

/-- Definitional unfolding of `StepWeight.heightExt`. -/
theorem heightExt_def (G : StepWeight n) (b : ℕ) :
    G.heightExt b = if hb : b < G.M then G.g ⟨b, hb⟩ else 0 := rfl

@[simp, grind =]
theorem heightExt_coe (G : StepWeight n) (b : Fin G.M) :
    G.heightExt b = G.g b :=
  dite_eq_left b.isLt

/-- Evaluation of `G.heightExt b` when `b < G.M`. -/
theorem heightExt_of_lt (G : StepWeight n) {b : ℕ} (hb : b < G.M) :
    G.heightExt b = G.g ⟨b, hb⟩ :=
  dite_eq_left hb

@[simp, grind =]
theorem heightExt_of_ge (G : StepWeight n) {b : ℕ} (hb : G.M ≤ b) :
    G.heightExt b = 0 :=
  dite_eq_right (not_lt.mpr hb)

/-- Admissibility conditions on a `StepWeight n`: $0 < J < M$, $1 = e_0 < \dots < e_M <
\mathrm{cosetRadiusLimit}(n)$, $e_J = \sqrt{2}$, $g_b \ge 0$ for all $0 \le b < M$, and
$g_J \ge \dots \ge g_{M - 1}$. -/
def IsAdmissible (G : StepWeight n) : Prop :=
  0 < G.J ∧ G.J < G.M ∧ G.e 0 = 1 ∧ StrictMono G.e ∧
    G.partPt G.J = Real.sqrt 2 ∧ G.e (Fin.last G.M) < cosetRadiusLimit n ∧
    (∀ b : Fin G.M, 0 ≤ G.g b) ∧
    (∀ b₁ b₂ : Fin G.M, G.J ≤ b₁.1 → b₁ ≤ b₂ → G.g b₂ ≤ G.g b₁)

/-- Definitional unfolding of `StepWeight.IsAdmissible`. -/
theorem isAdmissible_def (G : StepWeight n) :
    G.IsAdmissible =
      (0 < G.J ∧ G.J < G.M ∧ G.e 0 = 1 ∧ StrictMono G.e ∧
        G.partPt G.J = Real.sqrt 2 ∧ G.e (Fin.last G.M) < cosetRadiusLimit n ∧
        (∀ b : Fin G.M, 0 ≤ G.g b) ∧
        (∀ b₁ b₂ : Fin G.M, G.J ≤ b₁.1 → b₁ ≤ b₂ → G.g b₂ ≤ G.g b₁)) := rfl

@[simp, grind =]
theorem isAdmissible_iff {G : StepWeight n} :
    G.IsAdmissible ↔
      0 < G.J ∧ G.J < G.M ∧ G.e 0 = 1 ∧ StrictMono G.e ∧
        G.partPt G.J = Real.sqrt 2 ∧ G.e (Fin.last G.M) < cosetRadiusLimit n ∧
        (∀ b : Fin G.M, 0 ≤ G.g b) ∧
        (∀ b₁ b₂ : Fin G.M, G.J ≤ b₁.1 → b₁ ≤ b₂ → G.g b₂ ≤ G.g b₁) := Iff.rfl

namespace IsAdmissible

/-- An admissible `StepWeight` satisfies `0 < G.J`. -/
theorem J_pos {G : StepWeight n} (hG : G.IsAdmissible) : 0 < G.J := hG.1

/-- An admissible `StepWeight` satisfies `G.J < G.M`. -/
theorem J_lt_M {G : StepWeight n} (hG : G.IsAdmissible) : G.J < G.M := hG.2.1

/-- An admissible `StepWeight` has at least two intervals (`2 ≤ G.M`). -/
theorem two_le_M {G : StepWeight n} (hG : G.IsAdmissible) : 2 ≤ G.M := by
  have := hG.J_pos
  have := hG.J_lt_M
  omega

/-- An admissible `StepWeight` satisfies `G.e 0 = 1`. -/
theorem e_zero {G : StepWeight n} (hG : G.IsAdmissible) : G.e 0 = 1 := hG.2.2.1

/-- An admissible `StepWeight` has strictly increasing partition points `G.e`. -/
theorem strictMono_e {G : StepWeight n} (hG : G.IsAdmissible) : StrictMono G.e := hG.2.2.2.1

/-- An admissible `StepWeight` satisfies `G.partPt G.J = √2`. -/
theorem partPt_J {G : StepWeight n} (hG : G.IsAdmissible) : G.partPt G.J = Real.sqrt 2 :=
  hG.2.2.2.2.1

/-- An admissible `StepWeight` satisfies `G.e (Fin.last G.M) < cosetRadiusLimit n`. -/
theorem e_last_lt {G : StepWeight n} (hG : G.IsAdmissible) :
    G.e (Fin.last G.M) < cosetRadiusLimit n :=
  hG.2.2.2.2.2.1

/-- Every step height `G.g b` of an admissible `StepWeight` is nonnegative. -/
theorem g_nonneg {G : StepWeight n} (hG : G.IsAdmissible) (b : Fin G.M) : 0 ≤ G.g b :=
  hG.2.2.2.2.2.2.1 b

/-- Every extended height `G.heightExt b` of an admissible `StepWeight` is nonnegative. -/
theorem heightExt_nonneg {G : StepWeight n} (hG : G.IsAdmissible) (b : ℕ) :
    0 ≤ G.heightExt b := by
  rw [heightExt_def]
  split_ifs with hb
  · exact hG.g_nonneg ⟨b, hb⟩
  · exact le_rfl

/-- Above `G.J`, step heights `G.g` of an admissible `StepWeight` are nonincreasing. -/
theorem g_antitone_of_J_le {G : StepWeight n} (hG : G.IsAdmissible) {b₁ b₂ : Fin G.M}
    (hb₁ : G.J ≤ b₁.1) (hle : b₁ ≤ b₂) :
    G.g b₂ ≤ G.g b₁ :=
  hG.2.2.2.2.2.2.2 b₁ b₂ hb₁ hle

/-- Strict monotonicity of `G.partPt` on `{0, ..., G.M}` for an admissible `StepWeight`. -/
theorem partPt_strictMono {G : StepWeight n} (hG : G.IsAdmissible) {i j : ℕ}
    (hij : i < j) (hj : j < G.M + 1) :
    G.partPt i < G.partPt j := by
  rw [G.partPt_of_lt (hij.trans hj), G.partPt_of_lt hj]
  exact hG.strictMono_e (Fin.mk_lt_mk.mpr hij)

/-- Monotonicity of `G.partPt` on `{0, ..., G.M}` for an admissible `StepWeight`. -/
theorem partPt_mono {G : StepWeight n} (hG : G.IsAdmissible) {i j : ℕ}
    (hij : i ≤ j) (hj : j < G.M + 1) :
    G.partPt i ≤ G.partPt j := by
  rw [G.partPt_of_lt (hij.trans_lt hj), G.partPt_of_lt hj]
  exact hG.strictMono_e.monotone (Fin.mk_le_mk.mpr hij)

/-- For `k < G.M + 1`, `1 ≤ G.partPt k`. -/
theorem one_le_partPt {G : StepWeight n} (hG : G.IsAdmissible) {k : ℕ} (hk : k < G.M + 1) :
    1 ≤ G.partPt k := by
  have h0 : G.partPt 0 = 1 := by
    rw [G.partPt_of_lt (Nat.succ_pos G.M)]
    exact hG.e_zero
  rw [← h0]
  exact hG.partPt_mono (Nat.zero_le k) hk

/-- For `k ≤ G.J`, `G.partPt k ≤ √2`. -/
theorem partPt_le_sqrt_two {G : StepWeight n} (hG : G.IsAdmissible) {k : ℕ} (hk : k ≤ G.J) :
    G.partPt k ≤ Real.sqrt 2 := by
  rw [← hG.partPt_J]
  exact hG.partPt_mono hk (by have := hG.J_lt_M; omega)

/-- For `G.J ≤ k < G.M + 1`, `√2 ≤ G.partPt k`. -/
theorem sqrt_two_le_partPt {G : StepWeight n} (hG : G.IsAdmissible) {k : ℕ}
    (hkJ : G.J ≤ k) (hkM : k < G.M + 1) :
    Real.sqrt 2 ≤ G.partPt k := by
  rw [← hG.partPt_J]
  exact hG.partPt_mono hkJ hkM

/-- For `k < G.M + 1`, `G.partPt k < cosetRadiusLimit n`. -/
theorem partPt_lt_cosetRadiusLimit {G : StepWeight n} (hG : G.IsAdmissible) {k : ℕ}
    (hk : k < G.M + 1) :
    G.partPt k < cosetRadiusLimit n := by
  rw [G.partPt_of_lt hk]
  exact (hG.strictMono_e.monotone (Fin.le_last ⟨k, hk⟩)).trans_lt hG.e_last_lt

/-- For `G.J ≤ b < G.M`, the consecutive extended height difference
`G.heightExt b - G.heightExt (b + 1)` is nonnegative. -/
theorem heightExt_sub_succ_nonneg {G : StepWeight n} (hG : G.IsAdmissible) {b : ℕ}
    (hbJ : G.J ≤ b) (hbM : b < G.M) :
    0 ≤ G.heightExt b - G.heightExt (b + 1) := by
  rw [G.heightExt_of_lt hbM, sub_nonneg]
  by_cases hb1 : b + 1 < G.M
  · rw [G.heightExt_of_lt hb1]
    exact hG.g_antitone_of_J_le hbJ (Fin.mk_le_mk.mpr (Nat.le_succ b))
  · rw [G.heightExt_of_ge (not_lt.mp hb1)]
    exact hG.g_nonneg ⟨b, hbM⟩

end IsAdmissible

/-- Step function evaluation $G(t)$, equal to $g_b$ on $[e_b, e_{b + 1})$ for $0 \le b < M$ and $0$
outside $[e_0, e_M)$. -/
noncomputable def eval (G : StepWeight n) (t : ℝ) : ℝ :=
  ∑ b : Fin G.M, if G.e b.castSucc ≤ t ∧ t < G.e b.succ then G.g b else 0

/-- Definitional unfolding of `StepWeight.eval`. -/
theorem eval_def (G : StepWeight n) (t : ℝ) :
    G.eval t = ∑ b : Fin G.M, if G.e b.castSucc ≤ t ∧ t < G.e b.succ then G.g b else 0 := rfl

/-- When `G.e` is strictly monotone and $t \in [e_b, e_{b + 1})$, `G.eval t = G.g b`. -/
theorem eval_of_mem_Ico {G : StepWeight n} (hmono : StrictMono G.e) (b : Fin G.M) {t : ℝ}
    (ht : G.e b.castSucc ≤ t ∧ t < G.e b.succ) :
    G.eval t = G.g b := by
  rw [eval_def, Finset.sum_eq_single b]
  · exact ite_eq_left ht
  · intro b' _ hne
    refine ite_eq_right ?_
    rintro ⟨hlo, hhi⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : G.e b'.succ ≤ G.e b.castSucc :=
        hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [ht.1]
    · have hle : G.e b.succ ≤ G.e b'.castSucc :=
        hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [ht.2]
  · intro habs
    exact False.elim (habs (Finset.mem_univ b))

/-- Below `G.e 0`, `G.eval t = 0` whenever `G.e` is strictly monotone. -/
theorem eval_of_lt_zero_pt {G : StepWeight n} (hmono : StrictMono G.e) {t : ℝ}
    (ht : t < G.e 0) :
    G.eval t = 0 := by
  rw [eval_def]
  refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right ?_
  rintro ⟨hlo, -⟩
  have h0 : G.e 0 ≤ G.e b.castSucc := hmono.monotone (Fin.zero_le b.castSucc)
  linarith

/-- At or above `G.e (Fin.last G.M)`, `G.eval t = 0` whenever `G.e` is strictly monotone. -/
theorem eval_of_ge_last_pt {G : StepWeight n} (hmono : StrictMono G.e) {t : ℝ}
    (ht : G.e (Fin.last G.M) ≤ t) :
    G.eval t = 0 := by
  rw [eval_def]
  refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right ?_
  rintro ⟨-, hhi⟩
  have hlast : G.e b.succ ≤ G.e (Fin.last G.M) := hmono.monotone (Fin.le_last b.succ)
  linarith

/-- Every point $t \in [\mathrm{partPt}(k_1), \mathrm{partPt}(k_2))$ with $k_1 \le k_2 \le M$ lies
in a sub-interval $[e_b, e_{b + 1})$ with $k_1 \le b < k_2$. -/
theorem exists_mem_Ico_of_partPt (G : StepWeight n) {k₁ k₂ : ℕ} (hk₂ : k₂ < G.M + 1) {t : ℝ}
    (ht₁ : G.partPt k₁ ≤ t) (ht₂ : t < G.partPt k₂) (hk : k₁ ≤ k₂) :
    ∃ b : Fin G.M, k₁ ≤ b.1 ∧ b.1 < k₂ ∧ G.e b.castSucc ≤ t ∧ t < G.e b.succ := by
  induction k₂ with
  | zero =>
    have hk₁0 : k₁ = 0 := Nat.eq_zero_of_le_zero hk
    subst hk₁0
    linarith
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exfalso
      exact lt_irrefl _ (ht₁.trans_lt ht₂)
    · have hm : m < G.M := Nat.lt_of_succ_lt_succ hk₂
      by_cases htm : G.partPt m ≤ t
      · refine ⟨⟨m, hm⟩, Nat.le_of_lt_succ hlt, Nat.lt_succ_self m, ?_, ?_⟩
        · simpa only [Fin.castSucc_mk, G.partPt_of_lt (Nat.lt_succ_of_lt hm)] using htm
        · simpa only [Fin.succ_mk, G.partPt_of_lt hk₂] using ht₂
      · obtain ⟨b, hb₁, hbm, hlo, hhi⟩ :=
          ih (Nat.lt_of_succ_lt hk₂) (lt_of_not_ge htm) (Nat.le_of_lt_succ hlt)
        exact ⟨b, hb₁, Nat.lt_succ_of_lt hbm, hlo, hhi⟩

/-- For an admissible `StepWeight`, `0 ≤ G.eval t` for all `t : ℝ`. -/
theorem eval_nonneg {G : StepWeight n} (hG : G.IsAdmissible) (t : ℝ) :
    0 ≤ G.eval t := by
  rw [eval_def]
  refine Finset.sum_nonneg fun b _ ↦ ?_
  split_ifs
  · exact hG.g_nonneg b
  · exact le_rfl

/-- Budget $\kappa_\emptyset = \sum_{b = J}^{M - 1} (g_b - g_{b + 1}) B(e_{b + 1})$ for a nonzero
modulo-$2$ class containing no pair shorter than $\sqrt{2}$. -/
noncomputable def emptyBudget (G : StepWeight n) : ℝ :=
  ∑ b ∈ Finset.Ico G.J G.M,
    (G.heightExt b - G.heightExt (b + 1)) * (uncondPairBound n (G.partPt (b + 1)) : ℝ)

/-- Definitional unfolding of `StepWeight.emptyBudget`. -/
theorem emptyBudget_def (G : StepWeight n) :
    G.emptyBudget =
      ∑ b ∈ Finset.Ico G.J G.M,
        (G.heightExt b - G.heightExt (b + 1)) *
          (uncondPairBound n (G.partPt (b + 1)) : ℝ) := rfl

/-- Budget $\kappa_j = g_j + \sum_{b = J}^{M - 1} (g_b - g_{b + 1}) A(e_{j + 1}, e_{b + 1})$ for a
nonzero modulo-$2$ class whose unique short pair has norm in $[e_j, e_{j + 1})$. -/
noncomputable def shortBudget (G : StepWeight n) (j : ℕ) : ℝ :=
  G.heightExt j +
    ∑ b ∈ Finset.Ico G.J G.M,
      (G.heightExt b - G.heightExt (b + 1)) *
        (condPairBound n (G.partPt (j + 1)) (G.partPt (b + 1)) : ℝ)

/-- Definitional unfolding of `StepWeight.shortBudget`. -/
theorem shortBudget_def (G : StepWeight n) (j : ℕ) :
    G.shortBudget j =
      G.heightExt j +
        ∑ b ∈ Finset.Ico G.J G.M,
          (G.heightExt b - G.heightExt (b + 1)) *
            (condPairBound n (G.partPt (j + 1)) (G.partPt (b + 1)) : ℝ) := rfl

/-- Overall class budget $\kappa(G) = \max\{\kappa_\emptyset, \kappa_0, \dots, \kappa_{J - 1}\}$. -/
noncomputable def budget (G : StepWeight n) : ℝ :=
  (insert G.emptyBudget ((Finset.range G.J).image G.shortBudget)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `StepWeight.budget`. -/
theorem budget_def (G : StepWeight n) :
    G.budget =
      (insert G.emptyBudget ((Finset.range G.J).image G.shortBudget)).max'
        (Finset.insert_nonempty _ _) := rfl

/-- `G.emptyBudget` is bounded above by `G.budget`. -/
theorem le_budget_emptyBudget (G : StepWeight n) : G.emptyBudget ≤ G.budget :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- For `j < G.J`, `G.shortBudget j` is bounded above by `G.budget`. -/
theorem le_budget_shortBudget (G : StepWeight n) {j : ℕ} (hj : j < G.J) :
    G.shortBudget j ≤ G.budget :=
  Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))

/-- Universal property of `G.budget` as the least upper bound of `G.emptyBudget` and
`G.shortBudget j` for `j < G.J`. -/
theorem budget_le_iff (G : StepWeight n) {B : ℝ} :
    G.budget ≤ B ↔ G.emptyBudget ≤ B ∧ ∀ j < G.J, G.shortBudget j ≤ B := by
  rw [budget_def, Finset.max'_le_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun j hj ↦ h _ (Or.inr ⟨j, hj, rfl⟩)⟩
  · rintro ⟨h0, hj⟩ x (rfl | ⟨j, hlt, rfl⟩)
    · exact h0
    · exact hj j hlt

/-- For $n \ge 2$ and an admissible `G : StepWeight n`, `0 ≤ G.emptyBudget`. -/
theorem emptyBudget_nonneg (hn : 2 ≤ n) {G : StepWeight n} (hG : G.IsAdmissible) :
    0 ≤ G.emptyBudget := by
  rw [emptyBudget_def]
  refine Finset.sum_nonneg fun b hb ↦ ?_
  obtain ⟨hbJ, hbM⟩ := Finset.mem_Ico.mp hb
  have hdiff : 0 ≤ G.heightExt b - G.heightExt (b + 1) :=
    hG.heightExt_sub_succ_nonneg hbJ hbM
  have hs1 : Real.sqrt 2 ≤ G.partPt (b + 1) :=
    hG.sqrt_two_le_partPt (Nat.le_succ_of_le hbJ) (Nat.succ_lt_succ hbM)
  have hs2 : G.partPt (b + 1) < cosetRadiusLimit n :=
    hG.partPt_lt_cosetRadiusLimit (Nat.succ_lt_succ hbM)
  have hB : (n : ℤ) ≤ uncondPairBound n (G.partPt (b + 1)) :=
    natCast_le_uncondPairBound hn hs1 hs2
  have hB_nn : (0 : ℝ) ≤ (uncondPairBound n (G.partPt (b + 1)) : ℝ) := by
    exact_mod_cast (Int.natCast_nonneg n).trans hB
  exact mul_nonneg hdiff hB_nn

/-- For $n \ge 2$ and an admissible `G : StepWeight n`, `0 ≤ G.budget`. -/
theorem budget_nonneg (hn : 2 ≤ n) {G : StepWeight n} (hG : G.IsAdmissible) :
    0 ≤ G.budget :=
  (emptyBudget_nonneg hn hG).trans G.le_budget_emptyBudget

/-- Whenever all step heights vanish (`G.g b = 0`), the class budget `G.budget` vanishes. -/
theorem budget_eq_zero_of_g_eq_zero {G : StepWeight n} (hg : ∀ b : Fin G.M, G.g b = 0) :
    G.budget = 0 := by
  have hhext : ∀ k : ℕ, G.heightExt k = 0 := fun k ↦ by
    rw [heightExt_def]
    split_ifs with hk
    · exact hg ⟨k, hk⟩
    · rfl
  have hemp : G.emptyBudget = 0 := by
    rw [emptyBudget_def]
    simp [hhext]
  have hsh : ∀ j : ℕ, G.shortBudget j = 0 := fun j ↦ by
    rw [shortBudget_def]
    simp [hhext]
  refine le_antisymm ?_ (hemp ▸ G.le_budget_emptyBudget)
  rw [budget_le_iff]
  exact ⟨hemp.le, fun j _ ↦ (hsh j).le⟩

end StepWeight

/-! ### 5. Explicit admissible `StepWeight` witnesses in dimensions $n \ge 2$ -/

private theorem strictMono_twoIntervalPts {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (![1, Real.sqrt 2, (Real.sqrt 2 + cosetRadiusLimit n) / 2] : Fin 3 → ℝ) := by
  have h12 : 1 < Real.sqrt 2 := one_lt_sqrt_two_and_lt_two.1
  have h2L : Real.sqrt 2 < cosetRadiusLimit n := sqrt_two_lt_cosetRadiusLimit hn
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Zero-height `2`-interval `StepWeight` witness in dimension `n`, with partition points
$1 < \sqrt{2} < (\sqrt{2} + \mathrm{cosetRadiusLimit}(n)) / 2$ and heights $g = 0$. -/
noncomputable def zeroStepWeight {n : ℕ} : StepWeight n where
  M := 2
  J := 1
  e := ![1, Real.sqrt 2, (Real.sqrt 2 + cosetRadiusLimit n) / 2]
  g := 0

/-- Definitional unfolding of `zeroStepWeight`. -/
theorem zeroStepWeight_def {n : ℕ} :
    zeroStepWeight (n := n) =
      ⟨2, 1, ![1, Real.sqrt 2, (Real.sqrt 2 + cosetRadiusLimit n) / 2], 0⟩ := rfl

/-- For every dimension $n \ge 2$, `zeroStepWeight` satisfies `StepWeight.IsAdmissible`. -/
theorem isAdmissible_zeroStepWeight {n : ℕ} (hn : 2 ≤ n) :
    (zeroStepWeight (n := n)).IsAdmissible := by
  have h2L : Real.sqrt 2 < cosetRadiusLimit n := sqrt_two_lt_cosetRadiusLimit hn
  refine ⟨zero_lt_one, one_lt_two, rfl, strictMono_twoIntervalPts hn, ?_, ?_,
    fun _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
  · simp [zeroStepWeight, StepWeight.partPt]
  · have hlast : (zeroStepWeight (n := n)).e (Fin.last (zeroStepWeight (n := n)).M) =
        (Real.sqrt 2 + cosetRadiusLimit n) / 2 := rfl
    rw [hlast]
    linarith

/-- The class budget of `zeroStepWeight` equals `0` (recovering the classical Cohn–Elkies bound). -/
theorem budget_zeroStepWeight (n : ℕ) : (zeroStepWeight (n := n)).budget = 0 :=
  StepWeight.budget_eq_zero_of_g_eq_zero fun _ ↦ rfl

/-- Unit-height `2`-interval `StepWeight` witness in dimension `n`, with partition points
$1 < \sqrt{2} < (\sqrt{2} + \mathrm{cosetRadiusLimit}(n)) / 2$ and constant heights $g = (1, 1)$. -/
noncomputable def unitStepWeight {n : ℕ} : StepWeight n where
  M := 2
  J := 1
  e := ![1, Real.sqrt 2, (Real.sqrt 2 + cosetRadiusLimit n) / 2]
  g := ![1, 1]

/-- Definitional unfolding of `unitStepWeight`. -/
theorem unitStepWeight_def {n : ℕ} :
    unitStepWeight (n := n) =
      ⟨2, 1, ![1, Real.sqrt 2, (Real.sqrt 2 + cosetRadiusLimit n) / 2], ![1, 1]⟩ := rfl

/-- For every dimension $n \ge 2$, `unitStepWeight` satisfies `StepWeight.IsAdmissible`. -/
theorem isAdmissible_unitStepWeight {n : ℕ} (hn : 2 ≤ n) :
    (unitStepWeight (n := n)).IsAdmissible := by
  have h2L : Real.sqrt 2 < cosetRadiusLimit n := sqrt_two_lt_cosetRadiusLimit hn
  refine ⟨zero_lt_one, one_lt_two, rfl, strictMono_twoIntervalPts hn, ?_, ?_, ?_, ?_⟩
  · simp [unitStepWeight, StepWeight.partPt]
  · have hlast : (unitStepWeight (n := n)).e (Fin.last (unitStepWeight (n := n)).M) =
        (Real.sqrt 2 + cosetRadiusLimit n) / 2 := rfl
    rw [hlast]
    linarith
  · change ∀ b : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) b
    intro b
    fin_cases b <;> norm_num
  · change ∀ b₁ b₂ : Fin 2, 1 ≤ b₁.1 → b₁ ≤ b₂ →
      (![1, 1] : Fin 2 → ℝ) b₂ ≤ (![1, 1] : Fin 2 → ℝ) b₁
    intro b₁ b₂ _ _
    fin_cases b₁ <;> fin_cases b₂ <;> norm_num

/-- For every dimension $n \ge 2$, `unitStepWeight` has strictly positive class budget
(`0 < unitStepWeight.budget`). -/
theorem budget_unitStepWeight_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (unitStepWeight (n := n)).budget := by
  have hG : (unitStepWeight (n := n)).IsAdmissible := isAdmissible_unitStepWeight hn
  have hs1 : Real.sqrt 2 ≤ (unitStepWeight (n := n)).partPt 2 :=
    hG.sqrt_two_le_partPt one_le_two (show 2 < 2 + 1 by omega)
  have hs2 : (unitStepWeight (n := n)).partPt 2 < cosetRadiusLimit n :=
    hG.partPt_lt_cosetRadiusLimit (show 2 < 2 + 1 by omega)
  have hB : (n : ℤ) ≤ uncondPairBound n ((unitStepWeight (n := n)).partPt 2) :=
    natCast_le_uncondPairBound hn hs1 hs2
  have hB_pos : (0 : ℝ) < (uncondPairBound n ((unitStepWeight (n := n)).partPt 2) : ℝ) := by
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
    exact_mod_cast hn_pos.trans_le hB
  have hemp : (unitStepWeight (n := n)).emptyBudget =
      (uncondPairBound n ((unitStepWeight (n := n)).partPt 2) : ℝ) := by
    rw [StepWeight.emptyBudget_def]
    have hIco : Finset.Ico (unitStepWeight (n := n)).J (unitStepWeight (n := n)).M = {1} :=
      rfl
    rw [hIco, Finset.sum_singleton]
    have h1 : (unitStepWeight (n := n)).heightExt 1 = 1 := by
      simp [unitStepWeight, StepWeight.heightExt]
    have h2 : (unitStepWeight (n := n)).heightExt (1 + 1) = 0 := by
      simp [unitStepWeight, StepWeight.heightExt]
    rw [h1, h2, sub_zero, one_mul]
  exact (hemp ▸ hB_pos).trans_le (unitStepWeight (n := n)).le_budget_emptyBudget

end StepWeightsAndBudgets

end Papers.arxiv_2610_35830
