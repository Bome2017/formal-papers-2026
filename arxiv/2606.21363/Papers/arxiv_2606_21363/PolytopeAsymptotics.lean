module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import PaperLib.Geometry.Hyperbolic.Simplex.Divergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2606_21363.ZombiePolytope
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope Asymptotics, Ehrhart Polynomiality, and Refined Growth Bounds

Lattice-point correspondence, Ehrhart polynomiality and leading coefficients on rational slices,
asymptotic convergence of the zombie fraction, strict conservativity (`z_∞ < 1`), refined
zombie-excluding growth bounds, and concrete multigraph and sharpness witnesses for
`arXiv:2606.21363v1` under standard Lean axioms.

## Main declarations

* `latticeSet_stdSimplexSet_iff`, `compSliceEquivLatticeSet`, `ehrCount_stdSimplexSet`,
  `ehrCount_projectedThresholdSlice`, `ambientSimplexEhrhartPoly`, `affineDim_stdSimplexSet`,
  `hasEhrhartRationalSeries_stdSimplexSet`: lattice correspondence and simplex Ehrhart theory.
* `ehrhart_latticePolytope_poly`, `ehrhart_latticePolytope_leading_coeff`,
  `ehrhart_leading_coeff`: lattice Ehrhart polynomiality and leading coefficients (general rational
  Ehrhart quasi-polynomiality across all residues is proved in `RationalEhrhart`).
* `measure_stdSimplexSet_inter_coneLinearFun_eq_zero`, `linearFeasibleCount_div_choose_tendsto`,
  `feasibleCount_div_choose_tendsto`, `zombie_fraction_tendsto`,
  `interior_projectedConeSimplex_nonempty`, `efficient_block_pos_cone_volume`: asymptotic
  convergence and strict conservativity `z_∞ < 1`.
* `sum_fiberCard_eq_sum_feasibleSlice`, `sum_fiberCard_le_feasibleCount_mul`,
  `refined_growth_bound`, `sum_feasibleCount_mul_pow_le_naive`: refined zombie-free bounds.
* `twoAtomSchema`, `twoAtomSchema_coeffs`, `twoAtomSchema_graph_realization`,
  `twoAtomSchema_zombie_impossible`, `twoAtomSchema_pos_cone`, `neutralZeroSharpnessSchema`,
  `neutralZeroSharpnessSchema_witness`: multigraph realization, impossibility, and sharpness checks.

## Source correspondence (`skeleton.tex`, `\label{sec:polytope}`)

* `\label{prop:ehrhart}`: `ehrCount_stdSimplexSet`, `ambientSimplexEhrhartPoly`,
  `ehrhart_leading_coeff` (see `RationalEhrhart` for full rational Ehrhart quasi-polynomiality).
* `\label{thm:zombie}` (2)–(3), `\label{rem:conservative}`: `zombie_fraction_tendsto`,
  `efficient_block_pos_cone_volume`, `refined_growth_bound`, `sum_feasibleCount_mul_pow_le_naive`.

## Formalization notes

* `prop:ehrhart` states period `lcm(v_1, ..., v_p)` and degree `m - 1`; the `+ 1` slack can induce
  larger periods and all-zombie systems have lower degree. Full quasi-polynomiality across all
  residues holds cleanly for rational slices of the cone (`ehrhart_projectedConeSimplex`).
* `thm:zombie` (2) asserts monotonicity of `z(S)` and limit `1 - Vol(P_val ∩ Δ)/Vol(Δ)`.
  Monotonicity can fail, and `P_val ∩ Δ` enforces `∑ c_i x_i ≤ 1` instead of the cone
  `∑ c_i x_i ≤ 0`; under `∃ i, c_i ≠ 0`, `z(S)` converges to `asymptoticZombieFraction`.
* `rem:conservative` states every composition supported on `c_i < 0` is feasible; this holds in
  `compositionPolytope` and for large `S`, while small `S` can fail ceiling feasibility.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Graph Pointwise Polynomial Topology

namespace Papers.arxiv_2606_21363

/-! ### Section 1: Lattice-Point Correspondence and Ehrhart Polynomiality -/

section EhrhartTheory

theorem latticeSet_stdSimplexSet_iff {n S : ℕ} {z : Fin n → ℤ} :
    z ∈ LatticePolytope.latticeSet (TauCeti.Hyperboloid.stdSimplexSet n) S ↔
      (∀ i : Fin n, 0 ≤ z i) ∧ ∑ i : Fin n, z i ≤ (S : ℤ) := by
  rw [LatticePolytope.mem_latticeSet, Set.mem_smul_set]
  constructor
  · rintro ⟨u, hu, hzu⟩
    rw [TauCeti.Hyperboloid.mem_stdSimplexSet] at hu
    have hnn : ∀ i : Fin n, 0 ≤ z i := fun i ↦ by
      have hi : (S : ℝ) * u i = (z i : ℝ) := congrFun hzu i
      exact_mod_cast (hi ▸ mul_nonneg (Nat.cast_nonneg S) (hu.1 i) : (0 : ℝ) ≤ (z i : ℝ))
    have hsum : ((∑ i : Fin n, z i : ℤ) : ℝ) ≤ (S : ℝ) := by
      have : (∑ i : Fin n, (z i : ℝ)) = (S : ℝ) * ∑ i : Fin n, u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (congrFun hzu i).symm
      rw [Int.cast_sum, this]; exact mul_le_of_le_one_right (Nat.cast_nonneg S) hu.2
    exact ⟨hnn, Int.cast_le.mp hsum⟩
  · rintro ⟨hnn, hsum⟩
    by_cases hS : S = 0
    · subst hS
      have hz0 : z = 0 := funext fun i ↦ le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans hsum) (hnn i)
      refine ⟨0, TauCeti.Hyperboloid.zero_mem_stdSimplexSet n, funext fun i ↦ ?_⟩
      simp [hz0]
    · have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
      refine ⟨fun i ↦ (z i : ℝ) / (S : ℝ), TauCeti.Hyperboloid.mem_stdSimplexSet.mpr
        ⟨fun i ↦ div_nonneg (by exact_mod_cast hnn i : (0 : ℝ) ≤ (z i : ℝ)) hSpos.le, ?_⟩,
        funext fun i ↦ ?_⟩
      · rw [← Finset.sum_div, div_le_one hSpos, ← Int.cast_sum]
        exact_mod_cast hsum
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_div_cancel₀ _ hSpos.ne'

/-- Canonical bijection between `compSlice (n + 1) S` and `latticeSet (stdSimplexSet n) S`. -/
def compSliceEquivLatticeSet (n S : ℕ) :
    compSlice (n + 1) S ≃ LatticePolytope.latticeSet (TauCeti.Hyperboloid.stdSimplexSet n) S where
  toFun α := ⟨fun i : Fin n ↦ (α.1 i.succ : ℤ),
    latticeSet_stdSimplexSet_iff.mpr ⟨fun _ ↦ Int.natCast_nonneg _, by
      have hs := mem_compSlice.mp α.2; rw [Fin.sum_univ_succ] at hs
      exact_mod_cast (by omega : ∑ i : Fin n, α.1 i.succ ≤ S)⟩⟩
  invFun z := ⟨Fin.cons (S - ∑ i : Fin n, (z.1 i).toNat) (fun i ↦ (z.1 i).toNat), by
    obtain ⟨hnn, hsum⟩ := latticeSet_stdSimplexSet_iff.mp z.2
    have hnat : ∑ i : Fin n, (z.1 i).toNat ≤ S := by
      have hcast : ((∑ i : Fin n, (z.1 i).toNat : ℕ) : ℤ) = ∑ i : Fin n, z.1 i := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnn i)
      exact_mod_cast hcast ▸ hsum
    rw [mem_compSlice, Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega⟩
  left_inv α := by
    ext j; refine Fin.cases ?_ (fun i ↦ by simp) j
    have hs := mem_compSlice.mp α.2; rw [Fin.sum_univ_succ] at hs
    simp only [Fin.cons_zero, Int.toNat_natCast]; omega
  right_inv z := by
    obtain ⟨hnn, _⟩ := latticeSet_stdSimplexSet_iff.mp z.2
    ext i; simpa only [Fin.cons_succ] using Int.toNat_of_nonneg (hnn i)

/-- Exact Ehrhart count of the standard affine `n`-simplex:
`LatticePolytope.ehrCount (stdSimplexSet n) S = (S + n).choose n`. -/
theorem ehrCount_stdSimplexSet (n S : ℕ) :
    LatticePolytope.ehrCount (TauCeti.Hyperboloid.stdSimplexSet n) S = (S + n).choose n := by
  rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (compSliceEquivLatticeSet n S), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_compSlice_eq_choose (Nat.succ_pos n) S]
  simp

private lemma baryCoord_compSlice_eq {n S : ℕ} {α : Fin (n + 1) → ℕ}
    (hα : ∑ j : Fin (n + 1), α j = S) (hS : 1 ≤ S) :
    TauCeti.Hyperboloid.baryCoord (fun i : Fin n ↦ (α i.succ : ℝ) / (S : ℝ)) =
      fun j ↦ (α j : ℝ) / (S : ℝ) := by
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hS)
  ext j; refine Fin.cases ?_ (fun i ↦ by simp) j
  rw [TauCeti.Hyperboloid.baryCoord_zero, Fin.sum_univ_succ] at *
  have hsumR : (∑ i : Fin n, (α i.succ : ℝ) / (S : ℝ)) =
      ((∑ i : Fin n, α i.succ : ℕ) : ℝ) / (S : ℝ) := by simp [Finset.sum_div]
  rw [hsumR, one_sub_div hS0]
  have hsub : (S : ℝ) - ((∑ i : Fin n, α i.succ : ℕ) : ℝ) = (α 0 : ℝ) := by
    rw [← Nat.cast_sub (by omega : ∑ i : Fin n, α i.succ ≤ S),
      show S - ∑ i : Fin n, α i.succ = α 0 by omega]
  rw [hsub]

/-- Exact count of compositions `α ∈ compSlice (n + 1) S` satisfying `∑ j, c_j * α_j ≤ c * S`
for `S ≥ 1` via `ehrCount (projectedThresholdSlice V c) S`. -/
theorem ehrCount_projectedThresholdSlice {p n : ℕ} (V : ValenceSchema p (n + 1)) (c : ℝ)
    {S : ℕ} (hS : 1 ≤ S) :
    ((compSlice (n + 1) S).filter
        fun α ↦ ∑ j : Fin (n + 1), linearCoeff V j * (α j : ℝ) ≤ c * (S : ℝ)).card =
      LatticePolytope.ehrCount (projectedThresholdSlice V c) S := by
  classical
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  let f := compSliceEquivLatticeSet n S
  have hbary_fun : ∀ (α : Fin (n + 1) → ℕ) (hα : ∑ j, α j = S),
      coneLinearFun V (fun i : Fin n ↦ (α i.succ : ℝ) / (S : ℝ)) ≤ c ↔
        ∑ j : Fin (n + 1), linearCoeff V j * (α j : ℝ) ≤ c * (S : ℝ) := fun α hα ↦ by
    rw [coneLinearFun_def, baryCoord_compSlice_eq hα hS]
    have hs : (∑ j : Fin (n + 1), linearCoeff V j * ((α j : ℝ) / (S : ℝ))) =
        (∑ j : Fin (n + 1), linearCoeff V j * (α j : ℝ)) / (S : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs, div_le_iff₀ hSpos]
  let subLat : Set (Fin n → ℤ) := LatticePolytope.latticeSet (projectedThresholdSlice V c) S
  have hz_sim :
      ∀ z ∈ subLat, z ∈ LatticePolytope.latticeSet (TauCeti.Hyperboloid.stdSimplexSet n) S :=
    fun z hz ↦ by
      rcases LatticePolytope.mem_latticeSet.mp hz with ⟨u, hu, hzu⟩
      exact LatticePolytope.mem_latticeSet.mpr ⟨u, hu.1, hzu⟩
  rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr ⟨fun z ↦ ⟨(f.symm ⟨z.1, hz_sim z.1 z.2⟩).1, ?_⟩,
    fun α ↦ ⟨(f ⟨α.1, (Finset.mem_filter.mp α.2).1⟩).1, ?_⟩,
    fun z ↦ ?_, fun α ↦ ?_⟩
  · rcases LatticePolytope.mem_latticeSet.mp z.2 with ⟨u, hu, hzu⟩
    let α := (f.symm ⟨z.1, hz_sim z.1 z.2⟩).1
    have hα_s : ∑ j, α j = S := mem_compSlice.mp (f.symm ⟨z.1, hz_sim z.1 z.2⟩).2
    have hu_eq : u = fun i : Fin n ↦ (α i.succ : ℝ) / (S : ℝ) := funext fun i ↦ by
      have hzi : (α i.succ : ℤ) = z.1 i :=
        congrFun (congrArg Subtype.val (f.apply_symm_apply ⟨z.1, hz_sim z.1 z.2⟩)) i
      have hi : (S : ℝ) * u i = (z.1 i : ℝ) := congrFun hzu i
      calc
        u i = ((S : ℝ) * u i) / (S : ℝ) := (mul_div_cancel_left₀ _ hSpos.ne').symm
        _ = (z.1 i : ℝ) / (S : ℝ) := by rw [hi]
        _ = (α i.succ : ℝ) / (S : ℝ) := by rw [← hzi, Int.cast_natCast]
    exact Finset.mem_filter.mpr ⟨mem_compSlice.mpr hα_s, (hbary_fun α hα_s).mp (hu_eq ▸ hu.2)⟩
  · have hαmem := Finset.mem_filter.mp α.2
    have hα_s := mem_compSlice.mp hαmem.1
    rw [LatticePolytope.mem_latticeSet, Set.mem_smul_set]
    refine ⟨fun i ↦ (α.1 i.succ : ℝ) / (S : ℝ), ⟨?_, (hbary_fun α.1 hα_s).mpr hαmem.2⟩,
      funext fun i ↦ ?_⟩
    · rw [TauCeti.Hyperboloid.mem_stdSimplexSet]
      refine ⟨fun _ ↦ by positivity, ?_⟩
      rw [← Finset.sum_div, div_le_one hSpos]
      rw [Fin.sum_univ_succ] at hα_s; exact_mod_cast (by omega : ∑ i : Fin n, α.1 i.succ ≤ S)
    · simp [f, compSliceEquivLatticeSet, mul_div_cancel₀ _ hSpos.ne']
  · ext i; exact congrFun (congrArg Subtype.val (f.apply_symm_apply ⟨z.1, hz_sim z.1 z.2⟩)) i
  · ext j; exact congrFun (congrArg Subtype.val
      (f.symm_apply_apply ⟨α.1, (Finset.mem_filter.mp α.2).1⟩)) j

/-- Explicit period-1 Ehrhart polynomial `(n!)⁻¹ ∏_{i=1}^n (X + i)` for `stdSimplexSet n`. -/
noncomputable def ambientSimplexEhrhartPoly (n : ℕ) : ℝ[X] :=
  Polynomial.C ((n.factorial : ℝ)⁻¹) *
    ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))

/-- Exact polynomial evaluation matching `ehrCount (stdSimplexSet n) S = (S + n).choose n`. -/
theorem ambientSimplexEhrhartPoly_eval (n S : ℕ) :
    (ambientSimplexEhrhartPoly n).eval (S : ℝ) =
      ((LatticePolytope.ehrCount (TauCeti.Hyperboloid.stdSimplexSet n) S : ℕ) : ℝ) := by
  rw [ehrCount_stdSimplexSet]
  induction n with
  | zero => simp [ambientSimplexEhrhartPoly]
  | succ n ih =>
    rw [ambientSimplexEhrhartPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Finset.prod_range_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hfacn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hih : (∏ i ∈ Finset.range n, ((S : ℝ) + ((i + 1 : ℕ) : ℝ))) =
        (n.factorial : ℝ) * (((S + n).choose n : ℕ) : ℝ) := by
      have h0 := ih
      rw [ambientSimplexEhrhartPoly, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod] at h0
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h0
      rw [← h0, ← mul_assoc, mul_inv_cancel₀ hfacn, one_mul]
    have hrec : ((S + n + 1 : ℕ) : ℝ) * (((S + n).choose n : ℕ) : ℝ) =
        (((S + (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [add_assoc] using Nat.add_one_mul_choose_eq (S + n) n)
    rw [hih, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    calc
      ((n + 1 : ℕ) : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹ *
          ((n.factorial : ℝ) * (((S + n).choose n : ℕ) : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)))
        = ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)) *
            (((S + n + 1 : ℕ) : ℝ) * (((S + n).choose n : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; ring
      _ = (((S + (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
            ((n + 1 : ℕ) : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hfacn, one_mul, hrec]
      _ = (((S + (n + 1)).choose (n + 1) : ℕ) : ℝ) := by
          rw [mul_assoc, mul_inv_cancel₀ hfac1, mul_one]

/-- Degree and leading coefficient of `ambientSimplexEhrhartPoly n`. -/
theorem ambientSimplexEhrhartPoly_natDegree_and_leadingCoeff (n : ℕ) :
    (ambientSimplexEhrhartPoly n).natDegree = n ∧
      (ambientSimplexEhrhartPoly n).leadingCoeff =
        MeasureTheory.Measure.real MeasureTheory.volume (TauCeti.Hyperboloid.stdSimplexSet n) := by
  let P : ℝ[X] := ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ))
  have hPmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
  have hPdeg : P.natDegree = n := by
    rw [show P = ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℝ)) from rfl,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hc0 : (n.factorial : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  refine ⟨by rw [ambientSimplexEhrhartPoly, Polynomial.natDegree_C_mul hc0, hPdeg], ?_⟩
  rw [ambientSimplexEhrhartPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    hPmonic.leadingCoeff, mul_one, Measure.real_def, TauCeti.Hyperboloid.volume_stdSimplexSet]

/-- The affine dimension of `TauCeti.Hyperboloid.stdSimplexSet n` is `n`. -/
theorem affineDim_stdSimplexSet (n : ℕ) :
    LatticePolytope.affineDim (TauCeti.Hyperboloid.stdSimplexSet n) = n := by
  have hint : (interior (TauCeti.Hyperboloid.stdSimplexSet n)).Nonempty := by
    let u0 : Fin n → ℝ := fun _ ↦ 1 / ((n : ℝ) + 2)
    let U : Set (Fin n → ℝ) := {u | (∀ i : Fin n, 0 < u i) ∧ ∑ i : Fin n, u i < 1}
    have hUopen : IsOpen U := by
      rw [show U = (⋂ i : Fin n, {u : Fin n → ℝ | 0 < u i}) ∩
          {u : Fin n → ℝ | ∑ i : Fin n, u i < 1} by ext u; simp [U]]
      exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (by fun_prop) continuous_const)
    have hu0U : u0 ∈ U := ⟨fun _ ↦ by positivity, by
      simp only [u0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      linarith⟩
    exact ⟨u0, mem_interior_iff_mem_nhds.mpr <|
      Filter.mem_of_superset (hUopen.mem_nhds hu0U) fun _ hu ↦
        TauCeti.Hyperboloid.mem_stdSimplexSet.mpr ⟨fun i ↦ (hu.1 i).le, hu.2.le⟩⟩
  simpa using LatticePolytope.affineDim_eq_card_of_nonempty_interior hint

/-- `stdSimplexSet n` has a rational Ehrhart series in `LatticePolytope`. -/
theorem hasEhrhartRationalSeries_stdSimplexSet (n : ℕ) :
    LatticePolytope.HasEhrhartRationalSeries (TauCeti.Hyperboloid.stdSimplexSet n) := by
  rw [LatticePolytope.hasEhrhartRationalSeries_iff_exists_poly, affineDim_stdSimplexSet]
  exact ⟨ambientSimplexEhrhartPoly n,
    (ambientSimplexEhrhartPoly_natDegree_and_leadingCoeff n).1.le,
    fun S ↦ (ambientSimplexEhrhartPoly_eval n S).symm⟩

private lemma poly_eq_sum_range_of_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ j ∈ Finset.range (n + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
  ext k; rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < n + 1
  · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk.symm])
      (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [show k ≠ j by omega]).symm

/-- Lattice-polytope Ehrhart polynomiality for any nonempty `latticePolytope Vtx`. -/
theorem ehrhart_latticePolytope_poly {n : ℕ} {Vtx : Finset (Fin n → ℤ)} (hVtx : Vtx.Nonempty) :
    ∃ p : ℝ[X], p.natDegree ≤ LatticePolytope.affineDim (LatticePolytope.latticePolytope Vtx) ∧
      ∀ q : ℕ, (LatticePolytope.ehrCount (LatticePolytope.latticePolytope Vtx) q : ℝ) =
        p.eval (q : ℝ) :=
  LatticePolytope.exists_ehrhartPoly_latticePolytope hVtx

/-- Leading coefficient of the Ehrhart polynomial of a full-dimensional lattice polytope in
`Fin n → ℝ` equals `volume.real P = h^*(P; 1) / n!`. -/
theorem ehrhart_latticePolytope_leading_coeff {n : ℕ} {Vtx : Finset (Fin n → ℤ)}
    (hVtx : Vtx.Nonempty)
    (hdim : LatticePolytope.affineDim (LatticePolytope.latticePolytope Vtx) = n) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      (∀ q : ℕ, (LatticePolytope.ehrCount (LatticePolytope.latticePolytope Vtx) q : ℝ) =
        p.eval (q : ℝ)) ∧
      p.coeff n =
        MeasureTheory.Measure.real MeasureTheory.volume (LatticePolytope.latticePolytope Vtx) ∧
      p.coeff n = (LatticePolytope.hStarPoly (LatticePolytope.latticePolytope Vtx)).eval 1 /
        (n.factorial : ℝ) := by
  obtain ⟨p, hdeg, heval⟩ := ehrhart_latticePolytope_poly hVtx
  rw [hdim] at hdeg
  have hlim1 := LatticePolytope.tendsto_ehrCount_div_pow_volume
    (LatticePolytope.isCompact_latticePolytope Vtx)
    (LatticePolytope.convex_latticePolytope Vtx)
  have hlim2 : Filter.Tendsto (fun q : ℕ ↦ (p.eval (q : ℝ)) / (q : ℝ) ^ n) Filter.atTop
      (nhds (p.coeff n)) := by
    have hsum : Filter.Tendsto
        (fun q : ℕ ↦ ∑ j ∈ Finset.range (n + 1), p.coeff j * ((q : ℝ) ^ j / (q : ℝ) ^ n))
        Filter.atTop (nhds (∑ j ∈ Finset.range (n + 1), if j = n then p.coeff n else 0)) := by
      refine tendsto_finsetSum (Finset.range (n + 1)) fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hj' with rfl | hjlt
      · simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with q hq
        rw [div_self (pow_ne_zero j (Nat.cast_ne_zero.mpr hq.ne')), mul_one]
      · simp only [hjlt.ne, ↓reduceIte]
        have htend : Filter.Tendsto (fun q : ℕ ↦ p.coeff j * ((q : ℝ) ^ (n - j))⁻¹)
            Filter.atTop (nhds (p.coeff j * 0)) :=
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hjlt)).comp tendsto_natCast_atTop_atTop))
        rw [mul_zero] at htend
        refine htend.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with q hq
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        have hexp : (q : ℝ) ^ n = (q : ℝ) ^ j * (q : ℝ) ^ (n - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjlt.le]
        rw [hexp]; field_simp [pow_ne_zero j hq0, pow_ne_zero (n - j) hq0]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hsum
    refine hsum.congr fun q ↦ ?_
    conv_rhs => rw [poly_eq_sum_range_of_le hdeg]
    rw [Polynomial.eval_finsetSum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_div_assoc]
  have hcoeff_vol : p.coeff n =
      MeasureTheory.Measure.real MeasureTheory.volume (LatticePolytope.latticePolytope Vtx) :=
    tendsto_nhds_unique hlim2 (hlim1.congr fun q ↦ by simp [heval q])
  have hnorm :
      MeasureTheory.Measure.real MeasureTheory.volume (LatticePolytope.latticePolytope Vtx) =
        (LatticePolytope.hStarPoly (LatticePolytope.latticePolytope Vtx)).eval 1 /
          (n.factorial : ℝ) := by
    have hvol := LatticePolytope.normalizedVolume_eq_eval_one_hStarPoly
      (LatticePolytope.isCompact_latticePolytope Vtx)
      (LatticePolytope.convex_latticePolytope Vtx)
      (LatticePolytope.hasEhrhartRationalSeries_latticePolytope hVtx)
      (hdim.trans (Fintype.card_fin n).symm)
    rw [LatticePolytope.normalizedVolume_def, Fintype.card_fin] at hvol
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by linarith)
  exact ⟨p, hdeg, heval, hcoeff_vol, hcoeff_vol.trans hnorm⟩

/-- Leading-coefficient relation `(1 - z_∞) / n! = volume.real (projectedConeSimplex V)`. -/
theorem ehrhart_leading_coeff {p n : ℕ} (V : ValenceSchema p (n + 1)) :
    (1 - asymptoticZombieFraction V) / (n.factorial : ℝ) =
      MeasureTheory.Measure.real MeasureTheory.volume (projectedConeSimplex V) := by
  rw [asymptoticZombieFraction_def, sub_sub_cancel]
  simp only [Measure.real_def, TauCeti.Hyperboloid.volume_stdSimplexSet]
  rw [div_inv_eq_mul, div_eq_mul_inv, mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one]

end EhrhartTheory

/-! ### Section 2: Asymptotic Zombie Fraction Convergence and Conservativity -/

section AsymptoticsAndConservativity

/-- Whenever `∃ j, linearCoeff V j ≠ 0`, `{u ∈ stdSimplexSet n | coneLinearFun V u = 0}` has
Lebesgue measure zero. -/
theorem measure_stdSimplexSet_inter_coneLinearFun_eq_zero {p n : ℕ}
    (V : ValenceSchema p (n + 1)) (hnonz : ∃ j : Fin (n + 1), linearCoeff V j ≠ 0) :
    MeasureTheory.volume
      {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u = 0} = 0 := by
  by_cases hall : ∀ i : Fin n, linearCoeff V i.succ - linearCoeff V 0 = 0
  · have hc0 : linearCoeff V 0 ≠ 0 := by
      rcases hnonz with ⟨j, hj⟩
      cases j using Fin.cases with
      | zero => exact hj
      | succ i => intro h0; exact hj (by linarith [hall i])
    have hempty : {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u = 0} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ heq; rw [coneLinearFun_eq_linear] at heq
      have h0 : ∑ i : Fin n, (linearCoeff V i.succ - linearCoeff V 0) * u i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_mul]
      rw [h0, add_zero] at heq; exact hc0 heq
    rw [hempty, measure_empty]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ ∑ i : Fin n, (linearCoeff V i.succ - linearCoeff V 0) * u i
        map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    let d0 : ℝ := linearCoeff V i₀.succ - linearCoeff V 0
    let p0 : Fin n → ℝ := (-linearCoeff V 0 / d0) • Pi.single i₀ (1 : ℝ)
    have hsingle : φ (Pi.single i₀ (1 : ℝ)) = d0 := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
        (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
      simp [d0]
    have hp0 : φ p0 = -linearCoeff V 0 := by
      have hd0 : d0 ≠ 0 := hi₀
      simp only [p0, map_smul, smul_eq_mul, hsingle]; field_simp [hd0]
    let A : AffineSubspace ℝ (Fin n → ℝ) := AffineSubspace.mk' p0 (LinearMap.ker φ)
    have hA_ne_top : A ≠ ⊤ := fun htop ↦ by
      have hmem : p0 + Pi.single i₀ (1 : ℝ) ∈ A := by rw [htop]; trivial
      rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker,
        hsingle] at hmem
      exact hi₀ hmem
    have hsub : {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u = 0} ⊆
        (A : Set (Fin n → ℝ)) := fun u ⟨_, hu⟩ ↦ by
      rw [coneLinearFun_eq_linear] at hu
      change u ∈ A
      rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hp0]
      have hφu : linearCoeff V 0 + φ u = 0 := hu
      linarith
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume A hA_ne_top)

private lemma tendsto_ehrCount_div_choose {p n : ℕ} (V : ValenceSchema p (n + 1)) (c : ℝ) :
    Filter.Tendsto
      (fun S : ℕ ↦ (LatticePolytope.ehrCount (projectedThresholdSlice V c) S : ℝ) /
        (((S + n).choose n : ℕ) : ℝ))
      Filter.atTop
      (nhds (MeasureTheory.Measure.real MeasureTheory.volume (projectedThresholdSlice V c) /
        MeasureTheory.Measure.real MeasureTheory.volume
          (TauCeti.Hyperboloid.stdSimplexSet n))) := by
  have hnum : Filter.Tendsto
      (fun S : ℕ ↦ (LatticePolytope.ehrCount (projectedThresholdSlice V c) S : ℝ) / (S : ℝ) ^ n)
      Filter.atTop (nhds (volume.real (projectedThresholdSlice V c))) := by
    simpa only [Fintype.card_fin] using LatticePolytope.tendsto_ehrCount_div_pow_volume
      (isCompact_projectedThresholdSlice V c) (convex_projectedThresholdSlice V c)
  have hden := (LatticePolytope.tendsto_ehrCount_div_pow_volume
    (TauCeti.Hyperboloid.isCompact_stdSimplexSet n) (convex_stdSimplexSet n)).congr
    fun S ↦ by rw [ehrCount_stdSimplexSet, Fintype.card_fin]
  have hvol_pos : volume.real (TauCeti.Hyperboloid.stdSimplexSet n) ≠ 0 := by
    rw [Measure.real_def, TauCeti.Hyperboloid.volume_stdSimplexSet]; positivity
  refine (hnum.div hden hvol_pos).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hcho0 : (((S + n).choose n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  change (LatticePolytope.ehrCount (projectedThresholdSlice V c) S : ℝ) / (S : ℝ) ^ n /
      ((((S + n).choose n : ℕ) : ℝ) / (S : ℝ) ^ n) =
    (LatticePolytope.ehrCount (projectedThresholdSlice V c) S : ℝ) /
      (((S + n).choose n : ℕ) : ℝ)
  field_simp [pow_ne_zero n hS0, hcho0]

private lemma tendsto_sandwich_div_choose {p n : ℕ} (V : ValenceSchema p (n + 1)) (cnt : ℕ → ℕ)
    (lo hi : ℕ → ℝ)
    (hlo : Filter.Tendsto (fun k ↦ volume.real (projectedThresholdSlice V (lo k)) /
      volume.real (TauCeti.Hyperboloid.stdSimplexSet n)) Filter.atTop
      (nhds (volume.real (projectedConeSimplex V) /
        volume.real (TauCeti.Hyperboloid.stdSimplexSet n))))
    (hhi : Filter.Tendsto (fun k ↦ volume.real (projectedThresholdSlice V (hi k)) /
      volume.real (TauCeti.Hyperboloid.stdSimplexSet n)) Filter.atTop
      (nhds (volume.real (projectedConeSimplex V) /
        volume.real (TauCeti.Hyperboloid.stdSimplexSet n))))
    (hsand : ∀ k : ℕ, ∀ᶠ S in Filter.atTop,
      LatticePolytope.ehrCount (projectedThresholdSlice V (lo k)) S ≤ cnt S ∧
        cnt S ≤ LatticePolytope.ehrCount (projectedThresholdSlice V (hi k)) S) :
    Filter.Tendsto (fun S : ℕ ↦ (cnt S : ℝ) / (((S + n).choose n : ℕ) : ℝ))
      Filter.atTop (nhds (volume.real (projectedConeSimplex V) /
        volume.real (TauCeti.Hyperboloid.stdSimplexSet n))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hlo (ε / 2) (by positivity)
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hhi (ε / 2) (by positivity)
  let k := max k₁ k₂
  have hk1 := Real.dist_eq _ _ ▸ hk₁ k (le_max_left _ _)
  have hk2 := Real.dist_eq _ _ ▸ hk₂ k (le_max_right _ _)
  have hlo_bd : volume.real (projectedConeSimplex V) /
      volume.real (TauCeti.Hyperboloid.stdSimplexSet n) - ε / 2 <
      volume.real (projectedThresholdSlice V (lo k)) /
        volume.real (TauCeti.Hyperboloid.stdSimplexSet n) := by linarith [(abs_lt.mp hk1).1]
  have hhi_bd : volume.real (projectedThresholdSlice V (hi k)) /
      volume.real (TauCeti.Hyperboloid.stdSimplexSet n) <
      volume.real (projectedConeSimplex V) /
        volume.real (TauCeti.Hyperboloid.stdSimplexSet n) + ε / 2 := by
    linarith [(abs_lt.mp hk2).2]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_ehrCount_div_choose V (lo k))
    (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_ehrCount_div_choose V (hi k))
    (ε / 2) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hsand k)
  refine ⟨max N₁ (max N₂ N₃), fun S hS ↦ ?_⟩
  have hdlo := hN₁ S ((le_max_left _ _).trans hS)
  have hdhi := hN₂ S (((le_max_left _ _).trans (le_max_right _ _)).trans hS)
  obtain ⟨hle1, hle2⟩ := hN₃ S (((le_max_right _ _).trans (le_max_right _ _)).trans hS)
  have hcho_pos : (0 : ℝ) < (((S + n).choose n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr1 := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hle1) hcho_pos.le
  have hr2 := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hle2) hcho_pos.le
  rw [Real.dist_eq, abs_lt] at hdlo hdhi ⊢
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_volume_projectedThresholdSlice_top {p n : ℕ}
    (V : ValenceSchema p (n + 1)) :
    Filter.Tendsto (fun k : ℕ ↦
      volume.real (projectedThresholdSlice V (1 / ((k : ℝ) + 1))) /
        volume.real (TauCeti.Hyperboloid.stdSimplexSet n)) Filter.atTop
      (nhds (volume.real (projectedConeSimplex V) /
        volume.real (TauCeti.Hyperboloid.stdSimplexSet n))) := by
  have hvol_fin : volume (TauCeti.Hyperboloid.stdSimplexSet n) ≠ ⊤ :=
    (TauCeti.Hyperboloid.isBounded_stdSimplexSet n).measure_lt_top.ne
  let s : ℕ → Set (Fin n → ℝ) := fun k ↦ projectedThresholdSlice V (1 / ((k : ℝ) + 1))
  have hs_inter : (⋂ k : ℕ, s k) = projectedConeSimplex V := by
    ext u; simp only [Set.mem_iInter, s, mem_projectedThresholdSlice, mem_projectedConeSimplex]
    refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩, fun ⟨hu, hle⟩ k ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [(h k).2, show 1 / ((k : ℝ) + 1) < ε by simpa [Nat.cast_add, Nat.cast_one] using hk]
    · exact ⟨hu, hle.trans (by positivity)⟩
  have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := volume) (s := s)
    (fun k ↦ (measurableSet_projectedThresholdSlice V _).nullMeasurableSet)
    (fun k l hkl u hu ↦ (mem_projectedThresholdSlice V).mpr
      ⟨((mem_projectedThresholdSlice V).mp hu).1,
       ((mem_projectedThresholdSlice V).mp hu).2.trans
         (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
           (by exact_mod_cast Nat.add_le_add_right hkl 1 : (k : ℝ) + 1 ≤ (l : ℝ) + 1))⟩)
    ⟨0, ne_top_of_le_ne_top hvol_fin
      (measure_mono fun _ hu ↦ ((mem_projectedThresholdSlice V).mp hu).1)⟩
  rw [hs_inter] at ht
  exact ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top hvol_fin
    (measure_mono fun _ hu ↦ ((mem_projectedConeSimplex V).mp hu).1))).comp ht).div_const _

/-- Unconditional asymptotic convergence of the linear-relaxation feasibility ratio:
`linearFeasibleCount V S / (S + n).choose n → Vol(projectedConeSimplex V) / Vol(stdSimplexSet n)`.
-/
theorem linearFeasibleCount_div_choose_tendsto {p n : ℕ} (V : ValenceSchema p (n + 1)) :
    Filter.Tendsto
      (fun S : ℕ ↦ (linearFeasibleCount V S : ℝ) / (((S + n).choose n : ℕ) : ℝ))
      Filter.atTop
      (nhds (MeasureTheory.Measure.real MeasureTheory.volume (projectedConeSimplex V) /
        MeasureTheory.Measure.real MeasureTheory.volume
          (TauCeti.Hyperboloid.stdSimplexSet n))) := by
  refine tendsto_sandwich_div_choose V (linearFeasibleCount V) (fun _ ↦ 0)
    (fun k ↦ 1 / ((k : ℝ) + 1))
    (by rw [projectedThresholdSlice_zero]; exact tendsto_const_nhds)
    (tendsto_volume_projectedThresholdSlice_top V) fun k ↦ ?_
  rw [Filter.eventually_atTop]
  refine ⟨k + 1, fun S hS ↦ ?_⟩
  have hS1 : 1 ≤ S := (Nat.succ_le_succ (Nat.zero_le k)).trans hS
  refine ⟨?_, ?_⟩
  · rw [← ehrCount_projectedThresholdSlice V 0 hS1, linearFeasibleCount_def]
    refine Finset.card_le_card fun α hα ↦ ?_
    rw [Finset.mem_filter, mem_compSlice] at hα
    exact (mem_linearFeasibleSlice V).mpr ⟨hα.1, (mem_compositionPolytope_iff_linearCoeff V).mpr
      ⟨fun _ ↦ Nat.cast_nonneg _,
       (by simpa only [zero_mul] using hα.2 :
         ∑ j : Fin (n + 1), linearCoeff V j * (α j : ℝ) ≤ 0).trans zero_le_one⟩⟩
  · rw [← ehrCount_projectedThresholdSlice V (1 / ((k : ℝ) + 1)) hS1, linearFeasibleCount_def]
    refine Finset.card_le_card fun α hα ↦ ?_
    rw [mem_linearFeasibleSlice] at hα
    refine Finset.mem_filter.mpr ⟨mem_compSlice.mpr hα.1,
      ((mem_compositionPolytope_iff_linearCoeff V).mp hα.2).2.trans ?_⟩
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_mul]
    exact_mod_cast hS

/-- Asymptotic feasibility ratio for exact ceiling feasibility when `∃ j, linearCoeff V j ≠ 0`:
`feasibleCount V S / (S + n).choose n → Vol(projectedConeSimplex V) / Vol(stdSimplexSet n)`. -/
theorem feasibleCount_div_choose_tendsto {p n : ℕ} (V : ValenceSchema p (n + 1))
    (hnonz : ∃ j : Fin (n + 1), linearCoeff V j ≠ 0) :
    Filter.Tendsto
      (fun S : ℕ ↦ (feasibleCount V S : ℝ) / (((S + n).choose n : ℕ) : ℝ))
      Filter.atTop
      (nhds (MeasureTheory.Measure.real MeasureTheory.volume (projectedConeSimplex V) /
        MeasureTheory.Measure.real MeasureTheory.volume
          (TauCeti.Hyperboloid.stdSimplexSet n))) := by
  have hvol_fin : volume (TauCeti.Hyperboloid.stdSimplexSet n) ≠ ⊤ :=
    (TauCeti.Hyperboloid.isBounded_stdSimplexSet n).measure_lt_top.ne
  let s : ℕ → Set (Fin n → ℝ) := fun k ↦ projectedThresholdSlice V (-(1 / ((k : ℝ) + 1)))
  have hs_union : (⋃ k : ℕ, s k) =
      {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u < 0} := by
    ext u; simp only [Set.mem_iUnion, s, mem_projectedThresholdSlice, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hu, hle⟩ ↦ ⟨hu, hle.trans_lt (neg_lt_zero.mpr (by positivity))⟩,
      fun ⟨hu, hlt⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
    have hk1 : 1 / ((k : ℝ) + 1) < -coneLinearFun V u := by
      simpa [Nat.cast_add, Nat.cast_one] using hk
    exact ⟨k, hu, by linarith⟩
  have hvol_open : volume {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u < 0} =
      volume (projectedConeSimplex V) := by
    have hsplit : projectedConeSimplex V =
        {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u < 0} ∪
          {u ∈ TauCeti.Hyperboloid.stdSimplexSet n | coneLinearFun V u = 0} := by
      ext u; simp only [mem_projectedConeSimplex, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hu, hle⟩ ↦ (lt_or_eq_of_le hle).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩),
        fun h ↦ h.elim (fun ⟨hu, hlt⟩ ↦ ⟨hu, hlt.le⟩) (fun ⟨hu, heq⟩ ↦ ⟨hu, heq.le⟩)⟩
    refine le_antisymm (measure_mono fun u ⟨hu, hlt⟩ ↦ ⟨hu, hlt.le⟩) ?_
    conv_lhs => rw [hsplit]
    exact (measure_union_le _ _).trans_eq
      (by rw [measure_stdSimplexSet_inter_coneLinearFun_eq_zero V hnonz, add_zero])
  have hlo : Filter.Tendsto (fun k : ℕ ↦ volume.real (s k) /
      volume.real (TauCeti.Hyperboloid.stdSimplexSet n)) Filter.atTop
      (nhds (volume.real (projectedConeSimplex V) /
        volume.real (TauCeti.Hyperboloid.stdSimplexSet n))) := by
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume) (s := s)
      fun k l hkl u hu ↦ (mem_projectedThresholdSlice V).mpr
        ⟨((mem_projectedThresholdSlice V).mp hu).1,
         ((mem_projectedThresholdSlice V).mp hu).2.trans
           (neg_le_neg (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
             (by exact_mod_cast Nat.add_le_add_right hkl 1 : (k : ℝ) + 1 ≤ (l : ℝ) + 1)))⟩
    rw [hs_union, hvol_open] at ht
    exact ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top hvol_fin
      (measure_mono fun _ hu ↦ ((mem_projectedConeSimplex V).mp hu).1))).comp ht).div_const _
  let C_ceil : ℝ := ∑ t : Fin p, ((V.valence t : ℝ) - 1) / (V.valence t : ℝ)
  refine tendsto_sandwich_div_choose V (feasibleCount V)
    (fun k ↦ -(1 / ((k : ℝ) + 1))) (fun k ↦ 1 / ((k : ℝ) + 1))
    hlo (tendsto_volume_projectedThresholdSlice_top V) fun k ↦ ?_
  obtain ⟨Nceil, hNceil⟩ := exists_nat_gt ((C_ceil - 1) * ((k : ℝ) + 1))
  rw [Filter.eventually_atTop]
  refine ⟨max Nceil (k + 1), fun S hS ↦ ?_⟩
  have hS1 : 1 ≤ S := (Nat.succ_le_succ (Nat.zero_le k)).trans ((le_max_right _ _).trans hS)
  refine ⟨?_, (feasibleCount_le_linearFeasibleCount V S).trans ?_⟩
  · rw [← ehrCount_projectedThresholdSlice V (-(1 / ((k : ℝ) + 1))) hS1, feasibleCount_def]
    refine Finset.card_le_card fun α hα ↦ ?_
    rw [Finset.mem_filter, mem_compSlice] at hα
    refine (mem_feasibleSlice V).mpr ⟨hα.1, isValenceFeasible_of_linear_margin V ?_⟩
    have hSc : (C_ceil - 1) * ((k : ℝ) + 1) < (S : ℝ) :=
      hNceil.trans_le (by exact_mod_cast (le_max_left Nceil (k + 1)).trans hS)
    have hdiv : C_ceil - 1 < (S : ℝ) / ((k : ℝ) + 1) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr hSc
    exact hα.2.trans (by rw [neg_mul, one_div_mul_eq_div]; linarith)
  · rw [← ehrCount_projectedThresholdSlice V (1 / ((k : ℝ) + 1)) hS1, linearFeasibleCount_def]
    refine Finset.card_le_card fun α hα ↦ ?_
    rw [mem_linearFeasibleSlice] at hα
    refine Finset.mem_filter.mpr ⟨mem_compSlice.mpr hα.1,
      ((mem_compositionPolytope_iff_linearCoeff V).mp hα.2).2.trans ?_⟩
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_mul]
    exact_mod_cast (le_max_right Nceil (k + 1)).trans hS

/-- **Asymptotic Zombie Fraction Theorem**: whenever `∃ j, linearCoeff V j ≠ 0`,
`zombieFraction V S` converges as `S → ∞` to `asymptoticZombieFraction V`. -/
theorem zombie_fraction_tendsto {p n : ℕ} (V : ValenceSchema p (n + 1))
    (hnonz : ∃ j : Fin (n + 1), linearCoeff V j ≠ 0) :
    Filter.Tendsto (zombieFraction V) Filter.atTop (nhds (asymptoticZombieFraction V)) := by
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (feasibleCount_div_choose_tendsto V hnonz)
  rw [asymptoticZombieFraction_def]
  exact hsub.congr fun S ↦ (zombieFraction_eq_choose (Nat.succ_pos n) V S).symm

/-- Whenever `V` possesses an efficient building block `j₀`, the topological interior of
`projectedConeSimplex V` in `Fin n → ℝ` is nonempty. -/
theorem interior_projectedConeSimplex_nonempty {p n : ℕ} (V : ValenceSchema p (n + 1))
    {j₀ : Fin (n + 1)} (heff : IsEfficientBlock V j₀) :
    (interior (projectedConeSimplex V)).Nonempty := by
  let u0 : Fin n → ℝ := Fin.cases 0 (fun i₀ ↦ Pi.single i₀ (1 : ℝ)) j₀
  have hu0_simp : u0 ∈ TauCeti.Hyperboloid.stdSimplexSet n := by
    cases j₀ using Fin.cases with
    | zero => simp [u0]
    | succ i₀ =>
      rw [TauCeti.Hyperboloid.mem_stdSimplexSet]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp [u0]; by_cases h : i = i₀ <;> simp [h]
      · dsimp [u0]; simp
  have hu0_coords := TauCeti.Hyperboloid.mem_stdSimplexSet.mp hu0_simp
  have hbary_u0 : TauCeti.Hyperboloid.baryCoord u0 = Pi.single j₀ (1 : ℝ) := by
    cases j₀ using Fin.cases with
    | zero =>
      ext j; cases j using Fin.cases with
      | zero => simp [u0, TauCeti.Hyperboloid.baryCoord_zero]
      | succ i => simp [u0, TauCeti.Hyperboloid.baryCoord_succ]
    | succ i₀ =>
      ext j; cases j using Fin.cases with
      | zero => simp [u0, TauCeti.Hyperboloid.baryCoord_zero]
      | succ i =>
        rw [TauCeti.Hyperboloid.baryCoord_succ]
        by_cases hi : i = i₀
        · subst hi; simp [u0]
        · have hne : i.succ ≠ i₀.succ := fun h ↦ hi (Fin.succ_injective _ h)
          simp [u0, hi, hne]
  have hu0_val : coneLinearFun V u0 = linearCoeff V j₀ := by
    rw [coneLinearFun_def, hbary_u0, Finset.sum_eq_single j₀
      (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
    simp
  let w : Fin n → ℝ := fun _ ↦ 1 / ((n : ℝ) + 2)
  have hw_sum : ∑ i : Fin n, w i < 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith
  have hc_neg : coneLinearFun V u0 < 0 := hu0_val ▸ heff
  let M : ℝ := |coneLinearFun V w| + |coneLinearFun V u0| + 1
  let t : ℝ := min (1 / 2) ((-coneLinearFun V u0) / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hc_neg) (by positivity))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let u1 : Fin n → ℝ := (1 - t) • u0 + t • w
  let U : Set (Fin n → ℝ) :=
    {u | (∀ i : Fin n, 0 < u i) ∧ ∑ i : Fin n, u i < 1 ∧ coneLinearFun V u < 0}
  have hUopen : IsOpen U := by
    rw [show U = (⋂ i : Fin n, {u : Fin n → ℝ | 0 < u i}) ∩
        {u : Fin n → ℝ | ∑ i : Fin n, u i < 1} ∩
        {u : Fin n → ℝ | coneLinearFun V u < 0} by ext u; simp [U, and_assoc]]
    exact ((isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter
      (isOpen_lt (continuous_coneLinearFun V) continuous_const)
  have hu1_pos : ∀ i : Fin n, 0 < u1 i := fun i ↦ by
    have h1 : 0 ≤ (1 - t) * u0 i := mul_nonneg (sub_pos.mpr ht_lt1).le (hu0_coords.1 i)
    have h2 : 0 < t * w i := mul_pos ht_pos (by positivity)
    change 0 < (1 - t) * u0 i + t * w i; linarith
  have hu1_sum : ∑ i : Fin n, u1 i < 1 := by
    have hsum : ∑ i : Fin n, u1 i = (1 - t) * ∑ i, u0 i + t * ∑ i, w i := by
      simp only [u1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    rw [hsum]; nlinarith [mul_le_of_le_one_right (sub_pos.mpr ht_lt1).le hu0_coords.2, hw_sum]
  have hu1_lin : coneLinearFun V u1 < 0 := by
    rw [coneLinearFun_affine_comb V (by ring : (1 - t) + t = 1)]
    have hdiff : coneLinearFun V w - coneLinearFun V u0 ≤ M := by
      have := le_abs_self (coneLinearFun V w); have := neg_le_abs (coneLinearFun V u0)
      dsimp [M]; linarith
    have ht_le0 : t ≤ (-coneLinearFun V u0) / (2 * M) := min_le_right _ _
    have ht_le : t * M ≤ (-coneLinearFun V u0) / 2 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp ht_le0
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff ht_pos.le
    linarith
  exact ⟨u1, mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (hUopen.mem_nhds ⟨hu1_pos, hu1_sum, hu1_lin⟩) fun _ hu ↦
      ⟨TauCeti.Hyperboloid.mem_stdSimplexSet.mpr ⟨fun i ↦ (hu.1 i).le, hu.2.1.le⟩, hu.2.2.le⟩⟩

/-- **Strict Conservativity Theorem**: if `V` possesses at least one efficient building block
`j₀` (`IsEfficientBlock V j₀`), then `projectedConeSimplex V` has strictly positive Lebesgue volume
and `asymptoticZombieFraction V < 1`. -/
theorem efficient_block_pos_cone_volume {p n : ℕ} (V : ValenceSchema p (n + 1))
    {j₀ : Fin (n + 1)} (heff : IsEfficientBlock V j₀) :
    0 < MeasureTheory.Measure.real MeasureTheory.volume (projectedConeSimplex V) ∧
      asymptoticZombieFraction V < 1 := by
  rcases interior_projectedConeSimplex_nonempty V heff with ⟨u_int, hu_int⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u_int hu_int
  have hpos_meas : 0 < volume (projectedConeSimplex V) :=
    (Metric.measure_ball_pos volume u_int hr).trans_le (measure_mono (hball.trans interior_subset))
  have hfin_meas : volume (projectedConeSimplex V) ≠ ⊤ :=
    ne_top_of_le_ne_top (TauCeti.Hyperboloid.isBounded_stdSimplexSet n).measure_lt_top.ne
      (measure_mono fun _ h ↦ ((mem_projectedConeSimplex V).mp h).1)
  have hpos_real := ENNReal.toReal_pos hpos_meas.ne' hfin_meas
  have hsim_pos : 0 < volume.real (TauCeti.Hyperboloid.stdSimplexSet n) := by
    rw [Measure.real_def, TauCeti.Hyperboloid.volume_stdSimplexSet]; positivity
  refine ⟨hpos_real, ?_⟩
  rw [asymptoticZombieFraction_def, sub_lt_self_iff]
  exact div_pos hpos_real hsim_pos

end AsymptoticsAndConservativity

/-! ### Section 3: Refined Growth Bound Excluding Zombie Compositions -/

section RefinedGrowth

/-- Summing a fiber-cardinality function `fibCard` vanishing on zombies over compositions of size
`1 ≤ S ≤ M` restricts identically to `feasibleSlice V S`. -/
theorem sum_fiberCard_eq_sum_feasibleSlice {p m : ℕ} (V : ValenceSchema p m) (M : ℕ)
    (fibCard : (Fin m → ℕ) → ℕ)
    (hzero : ∀ S ∈ Finset.Icc 1 M, ∀ α ∈ compSlice m S, IsZombie V α → fibCard α = 0) :
    ∑ S ∈ Finset.Icc 1 M, ∑ α ∈ compSlice m S, fibCard α =
      ∑ S ∈ Finset.Icc 1 M, ∑ α ∈ feasibleSlice V S, fibCard α := by
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [feasibleSlice_def]; symm
  exact Finset.sum_subset (Finset.filter_subset _ (compSlice m S))
    fun α hα hnot ↦ hzero S hS α hα (by simpa [Finset.mem_filter, hα] using hnot)

/-- Upper bound by `feasibleCount V S * g S` whenever each feasible fiber at size `S` has
cardinality at most `g S`. -/
theorem sum_fiberCard_le_feasibleCount_mul {p m : ℕ} (V : ValenceSchema p m) (M : ℕ)
    (fibCard : (Fin m → ℕ) → ℕ) (g : ℕ → ℕ)
    (hzero : ∀ S ∈ Finset.Icc 1 M, ∀ α ∈ compSlice m S, IsZombie V α → fibCard α = 0)
    (hfib : ∀ S ∈ Finset.Icc 1 M, ∀ α ∈ feasibleSlice V S, fibCard α ≤ g S) :
    ∑ S ∈ Finset.Icc 1 M, ∑ α ∈ compSlice m S, fibCard α ≤
      ∑ S ∈ Finset.Icc 1 M, feasibleCount V S * g S := by
  rw [sum_fiberCard_eq_sum_feasibleSlice V M fibCard hzero]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  exact (Finset.sum_le_sum fun α hα ↦ hfib S hS α hα).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, feasibleCount_def])

/-- **Refined Zombie-Free Growth Bound**: if `N` is bounded by the total fiber cardinality over
`1 ≤ S ≤ M`, zombies have zero fiber cardinality, feasible fibers at size `S` have cardinality at
most `g S`, and `(g S : ℝ) ≤ γ ^ S`, then `N ≤ ∑ feasibleCount * g ≤ ∑ feasibleCount * γ^S`. -/
theorem refined_growth_bound {p m : ℕ} (V : ValenceSchema p m) (M N : ℕ)
    (fibCard : (Fin m → ℕ) → ℕ) (g : ℕ → ℕ) (γ : ℝ)
    (hN : N ≤ ∑ S ∈ Finset.Icc 1 M, ∑ α ∈ compSlice m S, fibCard α)
    (hzero : ∀ S ∈ Finset.Icc 1 M, ∀ α ∈ compSlice m S, IsZombie V α → fibCard α = 0)
    (hfib : ∀ S ∈ Finset.Icc 1 M, ∀ α ∈ feasibleSlice V S, fibCard α ≤ g S)
    (hγ : ∀ S ∈ Finset.Icc 1 M, (g S : ℝ) ≤ γ ^ S) :
    (N : ℝ) ≤ ∑ S ∈ Finset.Icc 1 M, (feasibleCount V S : ℝ) * (g S : ℝ) ∧
      ∑ S ∈ Finset.Icc 1 M, (feasibleCount V S : ℝ) * (g S : ℝ) ≤
        ∑ S ∈ Finset.Icc 1 M, (feasibleCount V S : ℝ) * γ ^ S := by
  have h1 : N ≤ ∑ S ∈ Finset.Icc 1 M, feasibleCount V S * g S :=
    hN.trans (sum_fiberCard_le_feasibleCount_mul V M fibCard g hzero hfib)
  refine ⟨by exact_mod_cast (by simpa only [Nat.cast_sum, Nat.cast_mul] using h1), ?_⟩
  exact Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hγ S hS) (Nat.cast_nonneg _)

/-- The refined zombie-free sum is bounded above by the unconstrained stars-and-bars sum, and
strictly smaller whenever `0 < γ` and at least one size `S ∈ [1, M]` contains a zombie. -/
theorem sum_feasibleCount_mul_pow_le_naive {p m : ℕ} (hm : 0 < m) (V : ValenceSchema p m) (M : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (∑ S ∈ Finset.Icc 1 M, (feasibleCount V S : ℝ) * γ ^ S ≤
      ∑ S ∈ Finset.Icc 1 M, (((S + m - 1).choose (m - 1) : ℕ) : ℝ) * γ ^ S) ∧
    (0 < γ → (∃ S ∈ Finset.Icc 1 M, 0 < zombieCount V S) →
      ∑ S ∈ Finset.Icc 1 M, (feasibleCount V S : ℝ) * γ ^ S <
        ∑ S ∈ Finset.Icc 1 M, (((S + m - 1).choose (m - 1) : ℕ) : ℝ) * γ ^ S) := by
  have hle : ∀ S ∈ Finset.Icc 1 M, (feasibleCount V S : ℝ) * γ ^ S ≤
      (((S + m - 1).choose (m - 1) : ℕ) : ℝ) * γ ^ S := fun S _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (zombie_stars_and_bars_bound hm V S))
      (pow_nonneg hγ S)
  refine ⟨Finset.sum_le_sum hle, fun hγpos ⟨S0, hS0, hz0⟩ ↦ Finset.sum_lt_sum hle ⟨S0, hS0, ?_⟩⟩
  have hlt : feasibleCount V S0 < (S0 + m - 1).choose (m - 1) := by
    have := feasibleCount_add_zombieCount V S0; rw [card_compSlice_eq_choose hm S0] at this; omega
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (pow_pos hγpos S0)

end RefinedGrowth

/-! ### Section 4: Non-Vacuity, Graph Realization, and Sharpness Witnesses -/

section Witnesses

/-- Concrete two-atom (`C` valence `4`, `O` valence `2`), three-bond (`C–C`, `C–O`, `O=O`)
valence schema. -/
def twoAtomSchema : ValenceSchema 2 3 where
  valence := ![4, 2]
  valence_pos t := by fin_cases t <;> decide
  demandMat := !![2, 1, 0; 0, 1, 4]

/-- Exact linear coefficients of `twoAtomSchema`: `C–C` (`-1/2`) and `C–O` (`-1/4`) are efficient,
while `O=O` (`+1`) is a zombie generator. -/
theorem twoAtomSchema_coeffs :
    linearCoeffRat twoAtomSchema 0 = -1 / 2 ∧
      linearCoeffRat twoAtomSchema 1 = -1 / 4 ∧
      linearCoeffRat twoAtomSchema 2 = 1 ∧
      IsEfficientBlock twoAtomSchema 0 ∧
      IsEfficientBlock twoAtomSchema 1 ∧
      IsZombieGenerator twoAtomSchema 2 := by
  have h0 : linearCoeffRat twoAtomSchema 0 = -1 / 2 := by
    rw [linearCoeffRat_def, Fin.sum_univ_two]; norm_num [twoAtomSchema]
  have h1 : linearCoeffRat twoAtomSchema 1 = -1 / 4 := by
    rw [linearCoeffRat_def, Fin.sum_univ_two]; norm_num [twoAtomSchema]
  have h2 : linearCoeffRat twoAtomSchema 2 = 1 := by
    rw [linearCoeffRat_def, Fin.sum_univ_two]; norm_num [twoAtomSchema]
  refine ⟨h0, h1, h2, ?_, ?_, ?_⟩
  · rw [isEfficientBlock_iff_rat, h0]; norm_num
  · rw [isEfficientBlock_iff_rat, h1]; norm_num
  · rw [isZombieGenerator_iff_rat, h2]; norm_num

/-- Genuine connected multigraph `C–C–C–O` on `Fin 4` vertices and `Fin 3` edges realizing
`![2, 1, 0]` in `twoAtomSchema`. -/
theorem twoAtomSchema_graph_realization :
    IsValenceFeasible twoAtomSchema ![2, 1, 0] := by
  let G : Graph (Fin 4) (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun e u v ↦ (u.1 = e.1 ∧ v.1 = e.1 + 1) ∨ (v.1 = e.1 ∧ u.1 = e.1 + 1)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink := fun e x y v w h1 h2 ↦ by
        rcases h1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases h2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
        · exact Or.inl (Fin.ext (h11.trans h21.symm))
        · exact Or.inr (Fin.ext (h11.trans h21.symm))
        · exact Or.inr (Fin.ext (h12.trans h22.symm))
        · exact Or.inl (Fin.ext (h12.trans h22.symm))
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun _ ↦ ⟨⟨e.1, by omega⟩, ⟨e.1 + 1, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
  have hconn : G.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have r01 : G.Reachable 0 1 :=
      (Graph.Walk.cons 0 (Or.inl ⟨rfl, rfl⟩ : G.IsLink 0 0 1) .nil).reachable trivial
    have r12 : G.Reachable 1 2 :=
      (Graph.Walk.cons 1 (Or.inl ⟨rfl, rfl⟩ : G.IsLink 1 1 2) .nil).reachable trivial
    have r23 : G.Reachable 2 3 :=
      (Graph.Walk.cons 2 (Or.inl ⟨rfl, rfl⟩ : G.IsLink 2 2 3) .nil).reachable trivial
    have h0 : ∀ x : Fin 4, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Graph.Reachable.refl trivial
      · exact r01
      · exact r01.trans r12
      · exact (r01.trans r12).trans r23
    exact ⟨⟨0, trivial⟩, fun u v _ _ ↦ (h0 u).symm.trans (h0 v)⟩
  let vtype : V(G) → Fin 2 := fun v ↦ if v.1 = 3 then 1 else 0
  let etype : E(G) → Fin 3 := fun e ↦ if e.1 = 2 then 1 else 0
  have hcomp : ∀ i : Fin 3, (Finset.univ.filter (fun e : E(G) ↦ etype e = i)).card =
      ![2, 1, 0] i := fun i ↦ by
    have h0 : (Finset.univ.filter (fun e : E(G) ↦ etype e = 0)) =
        {⟨0, trivial⟩, ⟨1, trivial⟩} := by
      ext ⟨e, he⟩; fin_cases e <;> simp [etype, Subtype.ext_iff]
    have h1 : (Finset.univ.filter (fun e : E(G) ↦ etype e = 1)) = {⟨2, trivial⟩} := by
      ext ⟨e, he⟩; fin_cases e <;> simp [etype, Subtype.ext_iff]
    have h2 : (Finset.univ.filter (fun e : E(G) ↦ etype e = 2)) = ∅ := by
      ext ⟨e, he⟩; fin_cases e <;> simp [etype]
    fin_cases i
    · change (Finset.univ.filter (fun e : E(G) ↦ etype e = 0)).card = ![2, 1, 0] 0
      rw [h0]; decide
    · change (Finset.univ.filter (fun e : E(G) ↦ etype e = 1)).card = ![2, 1, 0] 1
      rw [h1]; decide
    · change (Finset.univ.filter (fun e : E(G) ↦ etype e = 2)).card = ![2, 1, 0] 2
      rw [h2]; decide
  have hlink : ∀ (e : E(G)) (u w : V(G)), G.IsLink e.1 u.1 w.1 → ∀ t : Fin 2,
      (if vtype u = t then 1 else 0) + (if vtype w = t then 1 else 0) =
        twoAtomSchema.demandMat t (etype e) := fun ⟨e, _⟩ ⟨u, _⟩ ⟨w, _⟩ hl t ↦ by
    fin_cases e <;> fin_cases t <;> fin_cases u <;> fin_cases w <;>
      simp_all [G, vtype, etype, twoAtomSchema]
  have hval : ∀ v : V(G), G.degree v.1 ≤ twoAtomSchema.valence (vtype v) := fun ⟨v, _⟩ ↦ by
    have hloop : G.loopSet v = ∅ := by
      ext e; simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    rw [G.degree_eq_ncard_add_ncard (Set.toFinite _), hloop, Set.ncard_empty, add_zero]
    have hbd3 : (G.incidenceSet v).ncard ≤ 3 :=
      (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp)
    fin_cases v
    · exact hbd3.trans (by decide : 3 ≤ 4)
    · exact hbd3.trans (by decide : 3 ≤ 4)
    · exact hbd3.trans (by decide : 3 ≤ 4)
    · have hsub : G.incidenceSet 3 ⊆ {2} := fun e ⟨w, hw⟩ ↦ by
        fin_cases e <;> fin_cases w <;> simp_all [G]
      have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton 2)
      simpa [vtype, twoAtomSchema] using h1.trans (by decide : 1 ≤ 2)
  exact isValenceFeasible_of_connected_typedGraph twoAtomSchema G hconn vtype etype ![2, 1, 0]
    hcomp hlink hval

/-- The zombie composition `![0, 0, 2]` (two `O=O` double bonds) is a zombie in `twoAtomSchema`
and admits no connected multigraph realization. -/
theorem twoAtomSchema_zombie_impossible :
    IsZombie twoAtomSchema ![0, 0, 2] ∧
      ∀ {α β : Type*} (G : Graph α β) [Fintype V(G)] [Finite E(G)],
        G.Connected → ∀ vtype : V(G) → Fin 2,
          (∀ t : Fin 2,
            (∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ vtype v = t), G.degree v.1) =
              degreeDemand twoAtomSchema ![0, 0, 2] t) →
          (∀ v : V(G), G.degree v.1 ≤ twoAtomSchema.valence (vtype v)) →
          E(G).ncard = (∑ i : Fin 3, (![0, 0, 2] : Fin 3 → ℕ) i) → False := by
  have hz : IsZombie twoAtomSchema ![0, 0, 2] := by
    rw [isZombie_iff_not_isValenceFeasible, isValenceFeasible_def]; decide
  exact ⟨hz, fun G _ _ hc vt hdeg hval hedge ↦
    soundness_zero_false_positives twoAtomSchema hz G hc vt hdeg hval hedge⟩

/-- Positive cone volume and strict conservativity `z_∞ < 1` on `twoAtomSchema`. -/
theorem twoAtomSchema_pos_cone :
    0 < MeasureTheory.Measure.real MeasureTheory.volume (projectedConeSimplex twoAtomSchema) ∧
      asymptoticZombieFraction twoAtomSchema < 1 :=
  efficient_block_pos_cone_volume twoAtomSchema twoAtomSchema_coeffs.2.2.2.1

/-- Sharpness witness showing `∀ i, linearCoeff i = 0` does not ensure ceiling feasibility at
`S = 2` (`feasibleCount 2 < 3`). -/
def neutralZeroSharpnessSchema : ValenceSchema 4 2 where
  valence := ![2, 2, 2, 2]
  valence_pos t := by fin_cases t <;> decide
  demandMat := !![1, 0; 1, 0; 0, 1; 0, 1]

/-- Verification that `neutralZeroSharpnessSchema` has `∀ i, linearCoeff i = 0`, `![1, 1]` lies
in `compositionPolytope` yet is a ceiling zombie, and `feasibleCount 2 < 3`. -/
theorem neutralZeroSharpnessSchema_witness :
    (∀ i : Fin 2, linearCoeff neutralZeroSharpnessSchema i = 0) ∧
      (fun i ↦ ((![1, 1] : Fin 2 → ℕ) i : ℝ)) ∈
        compositionPolytope neutralZeroSharpnessSchema ∧
      IsZombie neutralZeroSharpnessSchema ![1, 1] ∧
      feasibleCount neutralZeroSharpnessSchema 2 < (2 + 2 - 1).choose (2 - 1) := by
  have hlin : ∀ i : Fin 2, linearCoeff neutralZeroSharpnessSchema i = 0 := fun i ↦ by
    rw [← linearCoeffRat_cast]
    fin_cases i <;>
      · rw [linearCoeffRat_def, Fin.sum_univ_four]; norm_num [neutralZeroSharpnessSchema]
  have hmem : (fun i ↦ ((![1, 1] : Fin 2 → ℕ) i : ℝ)) ∈
      compositionPolytope neutralZeroSharpnessSchema :=
    mem_compositionPolytope_of_all_nonpos neutralZeroSharpnessSchema
      (fun i ↦ (hlin i).le) (fun _ ↦ Nat.cast_nonneg _)
  have hz : IsZombie neutralZeroSharpnessSchema ![1, 1] := by
    rw [isZombie_iff_not_isValenceFeasible, isValenceFeasible_def]; decide
  have hsub : feasibleSlice neutralZeroSharpnessSchema 2 ⊂ compSlice 2 2 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    exact hz (mem_feasibleSlice neutralZeroSharpnessSchema |>.mp
      (heq ▸ (mem_compSlice.mpr (by decide) : ![1, 1] ∈ compSlice 2 2))).2
  have hlt : feasibleCount neutralZeroSharpnessSchema 2 < (2 + 2 - 1).choose (2 - 1) := by
    rw [feasibleCount_def, ← card_compSlice_eq_choose (by decide : 0 < 2) 2]
    exact Finset.card_lt_card hsub
  exact ⟨hlin, hmem, hz, hlt⟩

end Witnesses

end Papers.arxiv_2606_21363
