module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francis Brown, "Multivariable Vandermonde
   determinants, amalgams of matrices and Specht modules", arXiv:2604.20390v1,
   https://arxiv.org/abs/2604.20390v1, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.040.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2604_20390.Vandermonde

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Weighted Transfinite Diameter Multiplicativity

Formalization of Section 6 of Francis Brown, *Multivariable Vandermonde determinants, amalgams of
matrices and Specht modules* (`arXiv:2604.20390v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

We define sup-norms and normalized roots of multivariable Vandermonde determinants over compact
subsets of `ℂ^r`, formulate the weighted transfinite diameter `t_w(K)` along natural numbers
divisible by the denominators of `w`, prove the hook-length asymptotic
`((m * n)! / H_{m, n})^{1 / D} → 1`, deduce Brown's weighted and unweighted transfinite diameter
multiplicativity theorem for products `K₁ × K₂`, and exhibit the unit disc and unit bidisc as
non-degenerate compact witnesses with transfinite diameter `1`.

## Source correspondence

* Section 6 (sup-norm, normalized root, and weighted/unweighted transfinite diameters):
  `mvVandermondeSup`, `mvVandermondeRoot`, `divisibleFilter`, `scaledDegree`,
  `HasWeightedTransfiniteDiameter`, `HasTransfiniteDiameter`, `productSet`.
* Section 6 (finite-degree bounds and hook-length asymptotic): `mvVandermondeSup_productSet_le`,
  `le_mvVandermondeSup_productSet`, `mvVandermondeRoot_productSet_le`,
  `le_mvVandermondeRoot_productSet`, `tendsto_factorial_div_brownHookProd_rpow_one`.
* Section 6 (Theorem 6.1, weighted and unweighted multiplicativity):
  `hasWeightedTransfiniteDiameter_productSet`, `weightedTransfiniteDiameter_productSet`,
  `hasTransfiniteDiameter_productSet`, `transfiniteDiameter_productSet`.
* Non-vacuity witnesses: `unitDisc1`, `hasTransfiniteDiameter_unitDisc1`,
  `hasTransfiniteDiameter_unitBidisc`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_20390

open Filter Set TauCeti YoungDiagram

/-! ### 1. Sup-Norms and Normalized Roots of Multivariable Vandermonde Determinants -/

/-- Supremum of `‖det V_N(z)‖` over all `(∏ i, N i)`-tuples of points in `K ⊆ ℂ^r`. -/
noncomputable def mvVandermondeSup {r : ℕ} (N : Fin r → ℕ) (K : Set (Fin r → ℂ)) : ℝ :=
  sSup {x : ℝ | ∃ z : Fin (∏ i, N i) → Fin r → ℂ, (∀ p, z p ∈ K) ∧
    x = ‖(mvVandermonde N z).det‖}

/-- Definitional unfolding of `mvVandermondeSup`. -/
theorem mvVandermondeSup_def {r : ℕ} (N : Fin r → ℕ) (K : Set (Fin r → ℂ)) :
    mvVandermondeSup N K =
      sSup {x : ℝ | ∃ z : Fin (∏ i, N i) → Fin r → ℂ, (∀ p, z p ∈ K) ∧
        x = ‖(mvVandermonde N z).det‖} := by rfl

/-- The normalized root `(mvVandermondeSup N K) ^ (D_N⁻¹)` of the Vandermonde supremum. -/
noncomputable def mvVandermondeRoot {r : ℕ} (N : Fin r → ℕ) (K : Set (Fin r → ℂ)) : ℝ :=
  (mvVandermondeSup N K) ^ ((mvVandermondeDegree N : ℝ)⁻¹)

/-- Definitional unfolding of `mvVandermondeRoot`. -/
theorem mvVandermondeRoot_def {r : ℕ} (N : Fin r → ℕ) (K : Set (Fin r → ℂ)) :
    mvVandermondeRoot N K = (mvVandermondeSup N K) ^ ((mvVandermondeDegree N : ℝ)⁻¹) := by rfl

/-- The map `z ↦ ‖det V_N(z)‖` is continuous on `(Fin (∏ i, N i) → Fin r → ℂ)`. -/
theorem continuous_norm_det_mvVandermonde {r : ℕ} (N : Fin r → ℕ) :
    Continuous (fun z : Fin (∏ i, N i) → Fin r → ℂ ↦ ‖(mvVandermonde N z).det‖) := by
  refine Continuous.norm ?_
  have hdet : (fun z : Fin (∏ i, N i) → Fin r → ℂ ↦ (mvVandermonde N z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin (∏ i, N i)),
        (Equiv.Perm.sign σ : ℂ) * ∏ p : Fin (∏ i, N i),
          ∏ i : Fin r, z (σ p) i ^ ((colexEquiv N).symm p i : ℕ) := by
    funext z
    rw [Matrix.det_apply']
    simp only [mvVandermonde_apply, mvMonomial_def]
  rw [hdet]
  fun_prop

/-- `mvVandermondeSup N K` is always nonnegative. -/
theorem mvVandermondeSup_nonneg {r : ℕ} (N : Fin r → ℕ) (K : Set (Fin r → ℂ)) :
    0 ≤ mvVandermondeSup N K := by
  rw [mvVandermondeSup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

/-- `mvVandermondeRoot N K` is always nonnegative. -/
theorem mvVandermondeRoot_nonneg {r : ℕ} (N : Fin r → ℕ) (K : Set (Fin r → ℂ)) :
    0 ≤ mvVandermondeRoot N K := by
  rw [mvVandermondeRoot_def]
  exact Real.rpow_nonneg (mvVandermondeSup_nonneg N K) _

private lemma mvVandermondeSup_set_eq_image {r : ℕ} (N : Fin r → ℕ) (K : Set (Fin r → ℂ)) :
    {x : ℝ | ∃ z : Fin (∏ i, N i) → Fin r → ℂ, (∀ p, z p ∈ K) ∧
      x = ‖(mvVandermonde N z).det‖} =
      (fun z : Fin (∏ i, N i) → Fin r → ℂ ↦ ‖(mvVandermonde N z).det‖) ''
        Set.pi Set.univ (fun _ : Fin (∏ i, N i) ↦ K) := by
  ext x
  simp [Set.mem_pi, eq_comm]

/-- On a compact subset `K ⊆ ℂ^r`, every tuple of points in `K` satisfies
`‖det V_N(z)‖ ≤ mvVandermondeSup N K`. -/
theorem le_mvVandermondeSup {r : ℕ} (N : Fin r → ℕ) {K : Set (Fin r → ℂ)} (hK : IsCompact K)
    {z : Fin (∏ i, N i) → Fin r → ℂ} (hz : ∀ p, z p ∈ K) :
    ‖(mvVandermonde N z).det‖ ≤ mvVandermondeSup N K := by
  rw [mvVandermondeSup_def, mvVandermondeSup_set_eq_image]
  have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin (∏ i, N i) ↦ K)) :=
    isCompact_univ_pi fun _ ↦ hK
  have hbdd : BddAbove ((fun w : Fin (∏ i, N i) → Fin r → ℂ ↦ ‖(mvVandermonde N w).det‖) ''
      Set.pi Set.univ (fun _ : Fin (∏ i, N i) ↦ K)) :=
    (hpi.image (continuous_norm_det_mvVandermonde N)).bddAbove
  exact le_csSup hbdd ⟨z, fun p _ ↦ hz p, rfl⟩

/-- Upper bound criterion for `mvVandermondeSup N K`. -/
theorem mvVandermondeSup_le {r : ℕ} (N : Fin r → ℕ) {K : Set (Fin r → ℂ)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : Fin (∏ i, N i) → Fin r → ℂ, (∀ p, z p ∈ K) → ‖(mvVandermonde N z).det‖ ≤ M) :
    mvVandermondeSup N K ≤ M := by
  rw [mvVandermondeSup_def]
  refine Real.sSup_le ?_ hM
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- On a compact nonempty subset `K ⊆ ℂ^r`, there exists a tuple of points in `K` attaining
`mvVandermondeSup N K`. -/
theorem exists_maximizer_mvVandermonde {r : ℕ} (N : Fin r → ℕ) {K : Set (Fin r → ℂ)}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ z : Fin (∏ i, N i) → Fin r → ℂ, (∀ p, z p ∈ K) ∧
      ‖(mvVandermonde N z).det‖ = mvVandermondeSup N K := by
  let S : Set (Fin (∏ i, N i) → Fin r → ℂ) := Set.pi Set.univ (fun _ ↦ K)
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ hK
  obtain ⟨x₀, hx₀⟩ := hKne
  have hSne : S.Nonempty := ⟨fun _ ↦ x₀, fun _ _ ↦ hx₀⟩
  obtain ⟨z, hzS, hzmax⟩ :=
    hS.exists_isMaxOn hSne (continuous_norm_det_mvVandermonde N).continuousOn
  refine ⟨z, fun p ↦ hzS p (Set.mem_univ p), ?_⟩
  refine le_antisymm (le_mvVandermondeSup N hK fun p ↦ hzS p (Set.mem_univ p)) ?_
  exact mvVandermondeSup_le N (norm_nonneg _) fun w hw ↦
    hzmax (fun p _ ↦ hw p)

/-- For `r = 0` and nonempty `K ⊆ ℂ^0`, `mvVandermondeSup N K = 1`. -/
theorem mvVandermondeSup_zero {N : Fin 0 → ℕ} {K : Set (Fin 0 → ℂ)} (hKne : K.Nonempty) :
    mvVandermondeSup N K = 1 := by
  have hdet : ∀ z : Fin (∏ i : Fin 0, N i) → Fin 0 → ℂ, ‖(mvVandermonde N z).det‖ = 1 := by
    intro z
    have hM : mvVandermonde N z = 1 := by
      ext i j
      have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
      have hj : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
      subst hi; subst hj
      simp [mvVandermonde_apply, mvMonomial_def]
    simp [hM]
  obtain ⟨x₀, hx₀⟩ := hKne
  refine le_antisymm (mvVandermondeSup_le N zero_le_one fun z _ ↦ (hdet z).le) ?_
  rw [mvVandermondeSup_def]
  have hbdd : BddAbove {x : ℝ | ∃ z : Fin (∏ i : Fin 0, N i) → Fin 0 → ℂ, (∀ p, z p ∈ K) ∧
      x = ‖(mvVandermonde N z).det‖} := ⟨1, by rintro _ ⟨z, _, rfl⟩; exact (hdet z).le⟩
  exact le_csSup hbdd ⟨fun _ ↦ x₀, fun _ ↦ hx₀, (hdet _).symm⟩

/-! ### 2. Rational Weight Scaling, Product Sets, and Weighted Transfinite Diameter -/

/-- Filter of natural numbers `N → ∞` divisible by the denominator of every weight `w i`. -/
def divisibleFilter {r : ℕ} (w : Fin r → ℚ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {N : ℕ | ∀ i : Fin r, (w i).den ∣ N}

/-- Definitional unfolding of `divisibleFilter`. -/
theorem divisibleFilter_def {r : ℕ} (w : Fin r → ℚ) :
    divisibleFilter w = Filter.atTop ⊓ Filter.principal {N : ℕ | ∀ i : Fin r, (w i).den ∣ N} :=
  by rfl

/-- `divisibleFilter w` is nontrivial (`NeBot`) for every rational weight vector `w`. -/
theorem divisibleFilter_neBot {r : ℕ} (w : Fin r → ℚ) : (divisibleFilter w).NeBot := by
  rw [divisibleFilter_def, Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs
  let q : ℕ := ∏ i : Fin r, (w i).den
  have hq : 0 < q := Finset.prod_pos fun i _ ↦ (w i).den_pos
  refine ⟨(M + 1) * q, hM _ ?_, fun i ↦ ?_⟩
  · have : M ≤ M + 1 := Nat.le_succ M
    calc M ≤ M + 1 := this
      _ = (M + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (M + 1) * q := Nat.mul_le_mul_left _ hq
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j ↦ (w j).den) (Finset.mem_univ i)) _

/-- For the all-ones weight vector, `divisibleFilter` equals `Filter.atTop`. -/
theorem divisibleFilter_ones (r : ℕ) :
    divisibleFilter (fun _ : Fin r ↦ (1 : ℚ)) = Filter.atTop := by
  rw [divisibleFilter_def]
  have hset : {N : ℕ | ∀ _ : Fin r, (1 : ℚ).den ∣ N} = Set.univ := by
    ext N; simp
  rw [hset, Filter.principal_univ, inf_top_eq]

/-- `divisibleFilter (Fin.append w₁ w₂)` is finer than `divisibleFilter w₁`. -/
theorem divisibleFilter_append_le_left {k l : ℕ} (w₁ : Fin k → ℚ) (w₂ : Fin l → ℚ) :
    divisibleFilter (Fin.append w₁ w₂) ≤ divisibleFilter w₁ := by
  rw [divisibleFilter_def, divisibleFilter_def]
  refine inf_le_inf_left _ (Filter.principal_mono.mpr fun N hN i ↦ ?_)
  simpa [Fin.append_left] using hN (Fin.castAdd l i)

/-- `divisibleFilter (Fin.append w₁ w₂)` is finer than `divisibleFilter w₂`. -/
theorem divisibleFilter_append_le_right {k l : ℕ} (w₁ : Fin k → ℚ) (w₂ : Fin l → ℚ) :
    divisibleFilter (Fin.append w₁ w₂) ≤ divisibleFilter w₂ := by
  rw [divisibleFilter_def, divisibleFilter_def]
  refine inf_le_inf_left _ (Filter.principal_mono.mpr fun N hN j ↦ ?_)
  simpa [Fin.append_right] using hN (Fin.natAdd k j)

/-- Integer degree vector `i ↦ (w_i · N)` obtained by scaling rational weights by `N`. -/
def scaledDegree {r : ℕ} (w : Fin r → ℚ) (N : ℕ) : Fin r → ℕ :=
  fun i ↦ (w i * (N : ℚ)).num.toNat

/-- Definitional unfolding of `scaledDegree`. -/
theorem scaledDegree_def {r : ℕ} (w : Fin r → ℚ) (N : ℕ) :
    scaledDegree w N = fun i ↦ (w i * (N : ℚ)).num.toNat := by rfl

/-- Coordinatewise evaluation of `scaledDegree`. -/
@[simp, grind =]
theorem scaledDegree_apply {r : ℕ} (w : Fin r → ℚ) (N : ℕ) (i : Fin r) :
    scaledDegree w N i = (w i * (N : ℚ)).num.toNat := by rfl

/-- For the all-ones weight vector, `scaledDegree` is the constant vector `N`. -/
@[simp, grind =]
theorem scaledDegree_ones (r N : ℕ) :
    scaledDegree (fun _ : Fin r ↦ (1 : ℚ)) N = fun _ ↦ N := by
  funext i
  simp [scaledDegree_apply]

/-- `scaledDegree` commutes with `Fin.append`. -/
theorem scaledDegree_append {k l : ℕ} (w₁ : Fin k → ℚ) (w₂ : Fin l → ℚ) (N : ℕ) :
    scaledDegree (Fin.append w₁ w₂) N = Fin.append (scaledDegree w₁ N) (scaledDegree w₂ N) := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [scaledDegree_apply, Fin.append_left, Fin.append_right]

private lemma rat_mul_nat_eq_natCast {q : ℚ} {N : ℕ} (hq : 0 ≤ q) (hdvd : q.den ∣ N) :
    ((q * (N : ℚ)).num.toNat : ℚ) = q * (N : ℚ) := by
  obtain ⟨t, rfl⟩ := hdvd
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hval : q * ((q.den * t : ℕ) : ℚ) = ((q.num.toNat * t : ℕ) : ℚ) := by
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hqdiv : q * (q.den : ℚ) = (q.num : ℚ) := by
      calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den]
        _ = (q.num : ℚ) := div_mul_cancel₀ _ hden_ne
    have htoNat : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum
    rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, hqdiv, htoNat]
  rw [hval]
  simp only [Rat.num_natCast, Int.toNat_natCast]

private lemma scaledDegree_cast_real {r : ℕ} {w : Fin r → ℚ} {N : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hN : ∀ i, (w i).den ∣ N) (i : Fin r) :
    ((scaledDegree w N i : ℕ) : ℝ) = (w i : ℝ) * (N : ℝ) := by
  have hq : ((scaledDegree w N i : ℕ) : ℚ) = w i * (N : ℚ) :=
    rat_mul_nat_eq_natCast (hw i) (hN i)
  have hr := congrArg (Rat.cast (K := ℝ)) hq
  simpa using hr

/-- Predicate expressing that the weighted transfinite diameter `t_w(K)` equals `L`. -/
def HasWeightedTransfiniteDiameter {r : ℕ} (w : Fin r → ℚ) (K : Set (Fin r → ℂ)) (L : ℝ) :
    Prop :=
  Filter.Tendsto (fun N : ℕ ↦ mvVandermondeRoot (scaledDegree w N) K) (divisibleFilter w) (nhds L)

/-- Definitional unfolding of `HasWeightedTransfiniteDiameter`. -/
theorem hasWeightedTransfiniteDiameter_def {r : ℕ} (w : Fin r → ℚ) (K : Set (Fin r → ℂ))
    (L : ℝ) :
    HasWeightedTransfiniteDiameter w K L ↔
      Filter.Tendsto (fun N : ℕ ↦ mvVandermondeRoot (scaledDegree w N) K)
        (divisibleFilter w) (nhds L) :=
  Iff.rfl

/-- Predicate expressing that the unweighted transfinite diameter `t_r(K)` equals `L`. -/
def HasTransfiniteDiameter {r : ℕ} (K : Set (Fin r → ℂ)) (L : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ mvVandermondeRoot (fun _ : Fin r ↦ N) K) Filter.atTop (nhds L)

/-- Definitional unfolding of `HasTransfiniteDiameter`. -/
theorem hasTransfiniteDiameter_def {r : ℕ} (K : Set (Fin r → ℂ)) (L : ℝ) :
    HasTransfiniteDiameter K L ↔
      Filter.Tendsto (fun N : ℕ ↦ mvVandermondeRoot (fun _ : Fin r ↦ N) K)
        Filter.atTop (nhds L) :=
  Iff.rfl

/-- Uniqueness of the weighted transfinite diameter limit. -/
theorem HasWeightedTransfiniteDiameter.unique {r : ℕ} {w : Fin r → ℚ} {K : Set (Fin r → ℂ)}
    {L₁ L₂ : ℝ} (h₁ : HasWeightedTransfiniteDiameter w K L₁)
    (h₂ : HasWeightedTransfiniteDiameter w K L₂) : L₁ = L₂ := by
  have : (divisibleFilter w).NeBot := divisibleFilter_neBot w
  exact tendsto_nhds_unique h₁ h₂

/-- The weighted transfinite diameter is nonnegative whenever it exists. -/
theorem HasWeightedTransfiniteDiameter.nonneg {r : ℕ} {w : Fin r → ℚ} {K : Set (Fin r → ℂ)}
    {L : ℝ} (h : HasWeightedTransfiniteDiameter w K L) : 0 ≤ L := by
  have : (divisibleFilter w).NeBot := divisibleFilter_neBot w
  exact ge_of_tendsto' h fun N ↦ mvVandermondeRoot_nonneg (scaledDegree w N) K

/-- Uniqueness of the unweighted transfinite diameter limit. -/
theorem HasTransfiniteDiameter.unique {r : ℕ} {K : Set (Fin r → ℂ)} {L₁ L₂ : ℝ}
    (h₁ : HasTransfiniteDiameter K L₁) (h₂ : HasTransfiniteDiameter K L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- For `w = (1, …, 1)`, weighted and unweighted transfinite diameters coincide:
`t_{(1, …, 1)}(K) = t_r(K)`. -/
theorem hasWeightedTransfiniteDiameter_ones_iff {r : ℕ} (K : Set (Fin r → ℂ)) (L : ℝ) :
    HasWeightedTransfiniteDiameter (fun _ : Fin r ↦ (1 : ℚ)) K L ↔
      HasTransfiniteDiameter K L := by
  rw [hasWeightedTransfiniteDiameter_def, hasTransfiniteDiameter_def, divisibleFilter_ones]
  simp only [scaledDegree_ones]

/-- Cartesian product `K₁ × K₂` viewed as a subset of `Fin (k + l) → ℂ`. -/
def productSet {k l : ℕ} (K₁ : Set (Fin k → ℂ)) (K₂ : Set (Fin l → ℂ)) :
    Set (Fin (k + l) → ℂ) :=
  {z | (fun i ↦ z (Fin.castAdd l i)) ∈ K₁ ∧ (fun j ↦ z (Fin.natAdd k j)) ∈ K₂}

/-- Definitional unfolding of `productSet`. -/
theorem productSet_def {k l : ℕ} (K₁ : Set (Fin k → ℂ)) (K₂ : Set (Fin l → ℂ)) :
    productSet K₁ K₂ =
      {z | (fun i ↦ z (Fin.castAdd l i)) ∈ K₁ ∧ (fun j ↦ z (Fin.natAdd k j)) ∈ K₂} := by rfl

/-- Membership characterization for `productSet`. -/
@[simp, grind =]
theorem mem_productSet {k l : ℕ} {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    {z : Fin (k + l) → ℂ} :
    z ∈ productSet K₁ K₂ ↔
      (fun i ↦ z (Fin.castAdd l i)) ∈ K₁ ∧ (fun j ↦ z (Fin.natAdd k j)) ∈ K₂ :=
  Iff.rfl

/-- Product of compact sets `productSet K₁ K₂` is compact. -/
theorem isCompact_productSet {k l : ℕ} {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) : IsCompact (productSet K₁ K₂) := by
  have hcont : Continuous (fun p : (Fin k → ℂ) × (Fin l → ℂ) ↦ Fin.append p.1 p.2) := by
    refine continuous_pi fun i ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply a).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply b).comp continuous_snd
  have himg : (fun p : (Fin k → ℂ) × (Fin l → ℂ) ↦ Fin.append p.1 p.2) '' (K₁ ×ˢ K₂) =
      productSet K₁ K₂ := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      simpa [mem_productSet, Fin.append_left, Fin.append_right] using ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      refine ⟨(fun i ↦ z (Fin.castAdd l i), fun j ↦ z (Fin.natAdd k j)), ⟨hx, hy⟩, ?_⟩
      funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
        simp [Fin.append_left, Fin.append_right]
  rw [← himg]
  exact (hK₁.prod hK₂).image hcont

/-- Product of nonempty sets `productSet K₁ K₂` is nonempty. -/
theorem nonempty_productSet {k l : ℕ} {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) : (productSet K₁ K₂).Nonempty := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  refine ⟨Fin.append x y, ?_⟩
  simpa [mem_productSet, Fin.append_left, Fin.append_right] using ⟨hx, hy⟩

/-! ### 3. Finite-Degree Upper and Lower Bounds on Product Sets -/

/-- Upper bound on `mvVandermondeSup` over a product set `K₁ × K₂`, deduced from Brown's second
multivariable Vandermonde determinant formula. -/
theorem mvVandermondeSup_productSet_le {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    mvVandermondeSup (Fin.append N₁ N₂) (productSet K₁ K₂) ≤
      (((∏ i, N₁ i) * (∏ j, N₂ j)).factorial : ℝ) /
        (brownHookProd (∏ i, N₁ i) (∏ j, N₂ j) : ℝ) *
        mvVandermondeSup N₁ K₁ ^ (∏ j, N₂ j) * mvVandermondeSup N₂ K₂ ^ (∏ i, N₁ i) := by
  set m := ∏ i, N₁ i
  set n := ∏ j, N₂ j
  have hM₁ : 0 ≤ mvVandermondeSup N₁ K₁ := mvVandermondeSup_nonneg N₁ K₁
  have hM₂ : 0 ≤ mvVandermondeSup N₂ K₂ := mvVandermondeSup_nonneg N₂ K₂
  have hHpos : (0 : ℝ) < (brownHookProd m n : ℝ) := Nat.cast_pos.mpr (brownHookProd_pos m n)
  refine mvVandermondeSup_le (Fin.append N₁ N₂) (by positivity) fun z hz ↦ ?_
  let z' : Fin (m * n) → Fin (k + l) → ℂ := z ∘ finCongr (prod_fin_append N₁ N₂).symm
  have hz_eq : z' ∘ finCongr (prod_fin_append N₁ N₂) = z := by
    funext p; simp [z']
  have hdet := second_mvVandermonde_formula_div (K := ℂ) N₁ N₂ z'
  rw [hz_eq] at hdet
  rw [hdet, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
          (Equiv.Perm.sign σ : ℂ) *
            (∏ j : Fin n,
              (mvVandermonde N₁ (tableauColPoints z' (YoungTableau.relabel σ
                (StandardYoungTableau.colSuperstandard
                  (YoungDiagram.rectangle m n)).toTableau) j)).det) *
            (∏ i : Fin m,
              (mvVandermonde N₂ (tableauRowPoints z' (YoungTableau.relabel σ
                (StandardYoungTableau.colSuperstandard
                  (YoungDiagram.rectangle m n)).toTableau) i)).det)‖ ≤
        ((m * n).factorial : ℝ) * mvVandermondeSup N₁ K₁ ^ n * mvVandermondeSup N₂ K₂ ^ m := by
    calc ‖∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card), _‖
        ≤ ∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
            ‖(Equiv.Perm.sign σ : ℂ) *
              (∏ j : Fin n,
                (mvVandermonde N₁ (tableauColPoints z' (YoungTableau.relabel σ
                  (StandardYoungTableau.colSuperstandard
                    (YoungDiagram.rectangle m n)).toTableau) j)).det) *
              (∏ i : Fin m,
                (mvVandermonde N₂ (tableauRowPoints z' (YoungTableau.relabel σ
                  (StandardYoungTableau.colSuperstandard
                    (YoungDiagram.rectangle m n)).toTableau) i)).det)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card),
            (mvVandermondeSup N₁ K₁ ^ n * mvVandermondeSup N₂ K₂ ^ m) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [norm_mul, norm_mul, norm_prod, norm_prod]
          have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
          refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg hM₁ n)
          · have hcol : ∀ j : Fin n,
                ‖(mvVandermonde N₁ (tableauColPoints z' (YoungTableau.relabel σ
                  (StandardYoungTableau.colSuperstandard
                    (YoungDiagram.rectangle m n)).toTableau) j)).det‖ ≤
                mvVandermondeSup N₁ K₁ := fun j ↦
              le_mvVandermondeSup N₁ hK₁ fun i ↦ by
                rw [tableauColPoints_apply, splitPointsLeft_def]
                exact (mem_productSet.mp (hz _)).1
            refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hcol j).trans ?_
            simp
          · have hrow : ∀ i : Fin m,
                ‖(mvVandermonde N₂ (tableauRowPoints z' (YoungTableau.relabel σ
                  (StandardYoungTableau.colSuperstandard
                    (YoungDiagram.rectangle m n)).toTableau) i)).det‖ ≤
                mvVandermondeSup N₂ K₂ := fun i ↦
              le_mvVandermondeSup N₂ hK₂ fun j ↦ by
                rw [tableauRowPoints_apply, splitPointsRight_def]
                exact (mem_productSet.mp (hz _)).2
            refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hrow i).trans ?_
            simp
      _ = ((m * n).factorial : ℝ) * mvVandermondeSup N₁ K₁ ^ n * mvVandermondeSup N₂ K₂ ^ m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            YoungDiagram.card_rectangle, nsmul_eq_mul, mul_assoc]
  calc (brownHookProd m n : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card), _‖
      ≤ (brownHookProd m n : ℝ)⁻¹ *
          (((m * n).factorial : ℝ) * mvVandermondeSup N₁ K₁ ^ n * mvVandermondeSup N₂ K₂ ^ m) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hHpos.le)
    _ = ((m * n).factorial : ℝ) / (brownHookProd m n : ℝ) *
          mvVandermondeSup N₁ K₁ ^ n * mvVandermondeSup N₂ K₂ ^ m := by ring

/-- Lower bound on `mvVandermondeSup` over a product set `K₁ × K₂`, obtained by evaluating at the
Kronecker product of maximizing point configurations in `K₁` and `K₂`. -/
theorem le_mvVandermondeSup_productSet {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁ne : K₁.Nonempty) (hK₂ne : K₂.Nonempty) :
    mvVandermondeSup N₁ K₁ ^ (∏ j, N₂ j) * mvVandermondeSup N₂ K₂ ^ (∏ i, N₁ i) ≤
      mvVandermondeSup (Fin.append N₁ N₂) (productSet K₁ K₂) := by
  obtain ⟨z₁, hz₁, hmax₁⟩ := exists_maximizer_mvVandermonde N₁ hK₁ hK₁ne
  obtain ⟨z₂, hz₂, hmax₂⟩ := exists_maximizer_mvVandermonde N₂ hK₂ hK₂ne
  let z := productPoints z₁ z₂ ∘ finCongr (prod_fin_append N₁ N₂)
  have hz : ∀ p, z p ∈ productSet K₁ K₂ := fun p ↦ by
    rw [mem_productSet]
    refine ⟨?_, ?_⟩
    · simpa [z, productPoints_def, Fin.append_left] using hz₁ _
    · simpa [z, productPoints_def, Fin.append_right] using hz₂ _
  have hdet := det_mvVandermonde_product_config (R := ℂ) N₁ N₂ z₁ z₂
  have hnorm : ‖(mvVandermonde (Fin.append N₁ N₂) z).det‖ =
      mvVandermondeSup N₁ K₁ ^ (∏ j, N₂ j) * mvVandermondeSup N₂ K₂ ^ (∏ i, N₁ i) := by
    rw [show z = productPoints z₁ z₂ ∘ finCongr (prod_fin_append N₁ N₂) from rfl, hdet,
      norm_mul, norm_pow, norm_pow, hmax₁, hmax₂]
  rw [← hnorm]
  exact le_mvVandermondeSup (Fin.append N₁ N₂) (isCompact_productSet hK₁ hK₂) hz

private lemma root_pow_eq_sup_pow_rpow {r : ℕ} (N : Fin r → ℕ) (K : Set (Fin r → ℂ))
    {D : ℕ} (hD₁ : 0 < mvVandermondeDegree N) (n : ℕ) :
    (mvVandermondeSup N K ^ n) ^ (D : ℝ)⁻¹ =
      mvVandermondeRoot N K ^ ((((n * mvVandermondeDegree N : ℕ) : ℝ)) / (D : ℝ)) := by
  have hx : 0 ≤ mvVandermondeSup N K := mvVandermondeSup_nonneg N K
  have hD₁' : (mvVandermondeDegree N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁.ne'
  rw [mvVandermondeRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx]
  congr 1
  rw [Nat.cast_mul]
  field_simp [hD₁']

/-- Finite-degree upper bound in normalized-root form. -/
theorem mvVandermondeRoot_productSet_le {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (hD₁ : 0 < mvVandermondeDegree N₁) (hD₂ : 0 < mvVandermondeDegree N₂)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    mvVandermondeRoot (Fin.append N₁ N₂) (productSet K₁ K₂) ≤
      ((((∏ i, N₁ i) * (∏ j, N₂ j)).factorial : ℝ) /
        (brownHookProd (∏ i, N₁ i) (∏ j, N₂ j) : ℝ)) ^
          ((mvVandermondeDegree (Fin.append N₁ N₂) : ℝ)⁻¹) *
        mvVandermondeRoot N₁ K₁ ^
          ((((∏ j, N₂ j) * mvVandermondeDegree N₁ : ℕ) : ℝ) /
            (mvVandermondeDegree (Fin.append N₁ N₂) : ℝ)) *
        mvVandermondeRoot N₂ K₂ ^
          ((((∏ i, N₁ i) * mvVandermondeDegree N₂ : ℕ) : ℝ) /
            (mvVandermondeDegree (Fin.append N₁ N₂) : ℝ)) := by
  set m := ∏ i, N₁ i
  set n := ∏ j, N₂ j
  set D := mvVandermondeDegree (Fin.append N₁ N₂)
  have hM₁ : 0 ≤ mvVandermondeSup N₁ K₁ := mvVandermondeSup_nonneg N₁ K₁
  have hM₂ : 0 ≤ mvVandermondeSup N₂ K₂ := mvVandermondeSup_nonneg N₂ K₂
  have hC : 0 ≤ ((m * n).factorial : ℝ) / (brownHookProd m n : ℝ) := by positivity
  rw [mvVandermondeRoot_def]
  calc (mvVandermondeSup (Fin.append N₁ N₂) (productSet K₁ K₂)) ^ (D : ℝ)⁻¹
      ≤ (((m * n).factorial : ℝ) / (brownHookProd m n : ℝ) *
          mvVandermondeSup N₁ K₁ ^ n * mvVandermondeSup N₂ K₂ ^ m) ^ (D : ℝ)⁻¹ :=
        Real.rpow_le_rpow (mvVandermondeSup_nonneg _ _)
          (mvVandermondeSup_productSet_le N₁ N₂ hK₁ hK₂) (by positivity)
    _ = (((m * n).factorial : ℝ) / (brownHookProd m n : ℝ)) ^ (D : ℝ)⁻¹ *
          (mvVandermondeSup N₁ K₁ ^ n) ^ (D : ℝ)⁻¹ *
          (mvVandermondeSup N₂ K₂ ^ m) ^ (D : ℝ)⁻¹ := by
        rw [Real.mul_rpow (mul_nonneg hC (pow_nonneg hM₁ n)) (pow_nonneg hM₂ m),
          Real.mul_rpow hC (pow_nonneg hM₁ n)]
    _ = (((m * n).factorial : ℝ) / (brownHookProd m n : ℝ)) ^ (D : ℝ)⁻¹ *
          mvVandermondeRoot N₁ K₁ ^ (((n * mvVandermondeDegree N₁ : ℕ) : ℝ) / (D : ℝ)) *
          mvVandermondeRoot N₂ K₂ ^ (((m * mvVandermondeDegree N₂ : ℕ) : ℝ) / (D : ℝ)) := by
        rw [root_pow_eq_sup_pow_rpow N₁ K₁ hD₁ n, root_pow_eq_sup_pow_rpow N₂ K₂ hD₂ m]

/-- Finite-degree lower bound in normalized-root form. -/
theorem le_mvVandermondeRoot_productSet {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (hD₁ : 0 < mvVandermondeDegree N₁) (hD₂ : 0 < mvVandermondeDegree N₂)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁ne : K₁.Nonempty) (hK₂ne : K₂.Nonempty) :
    mvVandermondeRoot N₁ K₁ ^
        ((((∏ j, N₂ j) * mvVandermondeDegree N₁ : ℕ) : ℝ) /
          (mvVandermondeDegree (Fin.append N₁ N₂) : ℝ)) *
      mvVandermondeRoot N₂ K₂ ^
        ((((∏ i, N₁ i) * mvVandermondeDegree N₂ : ℕ) : ℝ) /
          (mvVandermondeDegree (Fin.append N₁ N₂) : ℝ)) ≤
      mvVandermondeRoot (Fin.append N₁ N₂) (productSet K₁ K₂) := by
  set m := ∏ i, N₁ i
  set n := ∏ j, N₂ j
  set D := mvVandermondeDegree (Fin.append N₁ N₂)
  have hM₁ : 0 ≤ mvVandermondeSup N₁ K₁ := mvVandermondeSup_nonneg N₁ K₁
  have hM₂ : 0 ≤ mvVandermondeSup N₂ K₂ := mvVandermondeSup_nonneg N₂ K₂
  rw [← root_pow_eq_sup_pow_rpow N₁ K₁ hD₁ n, ← root_pow_eq_sup_pow_rpow N₂ K₂ hD₂ m,
    mvVandermondeRoot_def, ← Real.mul_rpow (pow_nonneg hM₁ n) (pow_nonneg hM₂ m)]
  exact Real.rpow_le_rpow (mul_nonneg (pow_nonneg hM₁ n) (pow_nonneg hM₂ m))
    (le_mvVandermondeSup_productSet N₁ N₂ hK₁ hK₂ hK₁ne hK₂ne) (by positivity)

/-! ### 4. Elementary Hook-Length Bounds and the Asymptotic `((mn)! / H_{m,n})^{1/D} → 1` -/

private lemma factorial_mul_le_pow_mul_factorial_pow (m n : ℕ) :
    (m * n).factorial ≤ n ^ (m * n) * m.factorial ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hchoose : (m * (n + 1)).choose m * m.factorial * (m * n).factorial =
        (m * (n + 1)).factorial := by
      have hsub : m * (n + 1) - m = m * n := by rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa [hsub] using Nat.choose_mul_factorial_mul_factorial
        (Nat.le_mul_of_pos_right m (Nat.succ_pos n))
    have hbinom : (m * (n + 1)).choose m * n ^ (m * n) ≤ (n + 1) ^ (m * (n + 1)) := by
      have hpow := add_pow (1 : ℕ) n (m * (n + 1))
      rw [add_comm 1 n] at hpow
      rw [hpow]
      have hmem : m ∈ Finset.range (m * (n + 1) + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right m (Nat.succ_pos n)))
      have hterm := Finset.single_le_sum (f := fun k ↦ 1 ^ k * n ^ (m * (n + 1) - k) *
        (m * (n + 1)).choose k) (fun _ _ ↦ Nat.zero_le _) hmem
      have hsub : m * (n + 1) - m = m * n := by rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa [hsub, mul_comm] using hterm
    calc (m * (n + 1)).factorial
        = (m * (n + 1)).choose m * m.factorial * (m * n).factorial := hchoose.symm
      _ ≤ (m * (n + 1)).choose m * m.factorial * (n ^ (m * n) * m.factorial ^ n) :=
          Nat.mul_le_mul_left _ ih
      _ = ((m * (n + 1)).choose m * n ^ (m * n)) * m.factorial ^ (n + 1) := by
          rw [pow_succ]; ring
      _ ≤ (n + 1) ^ (m * (n + 1)) * m.factorial ^ (n + 1) :=
          Nat.mul_le_mul_right _ hbinom

private lemma factorial_pow_le_brownHookProd (m n : ℕ) :
    m.factorial ^ n ≤ brownHookProd m n := by
  rw [brownHookProd_def]
  calc m.factorial ^ n
      = ∏ _i ∈ Finset.range n, m.factorial := by simp
    _ ≤ ∏ i ∈ Finset.range n, (m + i).factorial / i.factorial := by
        refine Finset.prod_le_prod fun i _ ↦ ?_
        rw [Nat.le_div_iff_mul_le (Nat.factorial_pos i)]
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m i)
        rw [Nat.add_sub_cancel_left] at hch
        have hpos : 1 ≤ (m + i).choose m := Nat.choose_pos (Nat.le_add_right m i)
        calc m.factorial * i.factorial
            = 1 * m.factorial * i.factorial := by ring
          _ ≤ (m + i).choose m * m.factorial * i.factorial :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos)
          _ = (m + i).factorial := hch

/-- Brown's hook product `H_{m, n}` divides and is bounded above by `(m * n)!`. -/
theorem brownHookProd_le_factorial_mul (m n : ℕ) :
    brownHookProd m n ≤ (m * n).factorial := by
  rw [brownHookProd_eq_hookProd, hookProd_def]
  have hdvd := YoungDiagram.prod_hookLength_dvd_factorial (YoungDiagram.rectangle m n)
  rw [YoungDiagram.card_rectangle] at hdvd
  exact Nat.le_of_dvd (Nat.factorial_pos (m * n)) hdvd

/-- Elementary upper bound `(m * n)! / H_{m, n} ≤ n ^ (m * n)`. -/
theorem factorial_div_brownHookProd_le_pow (m n : ℕ) :
    ((m * n).factorial : ℝ) / (brownHookProd m n : ℝ) ≤ (n : ℝ) ^ (m * n) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (brownHookProd_pos m n))]
  have h1 : ((m * n).factorial : ℝ) ≤ (n : ℝ) ^ (m * n) * (m.factorial : ℝ) ^ n := by
    exact_mod_cast factorial_mul_le_pow_mul_factorial_pow m n
  have h2 : (m.factorial : ℝ) ^ n ≤ (brownHookProd m n : ℝ) := by
    exact_mod_cast factorial_pow_le_brownHookProd m n
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg n) _))

private lemma eventually_two_le_scaledDegree {r : ℕ} {w : Fin r → ℚ} (hw : ∀ i, 0 < w i) :
    ∀ᶠ N : ℕ in divisibleFilter w, ∀ i : Fin r, 2 ≤ scaledDegree w N i := by
  have hdiv : ∀ᶠ N : ℕ in divisibleFilter w, ∀ i : Fin r, (w i).den ∣ N :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hlarge : ∀ᶠ N : ℕ in divisibleFilter w,
      ∀ i : Fin r, (2 : ℝ) ≤ (w i : ℝ) * (N : ℝ) := by
    refine Filter.mem_inf_of_left (Filter.eventually_all.mpr fun i ↦ ?_)
    have hwi : (0 : ℝ) < (w i : ℝ) := Rat.cast_pos.mpr (hw i)
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((2 : ℝ) / (w i : ℝ)))] with N hN
    have h1 : (2 : ℝ) / (w i : ℝ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    exact (div_le_iff₀' hwi).mp h1
  filter_upwards [hdiv, hlarge] with N hNdvd hNlarge i
  have hcast := scaledDegree_cast_real (fun j ↦ (hw j).le) hNdvd i
  have h2 : (2 : ℝ) ≤ ((scaledDegree w N i : ℕ) : ℝ) := by rw [hcast]; exact hNlarge i
  exact_mod_cast h2

private lemma tendsto_log_div_linear {W C : ℝ} (hW : 0 < W) :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (W * (N : ℝ) - C))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa [pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlogN : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun N : ℕ ↦ W - C / (N : ℝ)) Filter.atTop (nhds W) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hquot : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ) / (N : ℝ)) / (W - C / (N : ℝ)))
      Filter.atTop (nhds (0 / W)) := hlogN.div hden hW.ne'
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN']

private lemma tendsto_const_div_linear {A W C : ℝ} (hW : 0 < W) :
    Filter.Tendsto (fun N : ℕ ↦ A / (W * (N : ℝ) - C)) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun N : ℕ ↦ W * (N : ℝ) - C) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hW tendsto_natCast_atTop_atTop)
      tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hlin

/-- Asymptotic hook-length ratio: for `k ≥ 1`, `l ≥ 1` and positive rational weights `w₁, w₂`,
`((m_N * n_N)! / H_{m_N, n_N}) ^ (1 / D_N) → 1` along `divisibleFilter (Fin.append w₁ w₂)`. -/
theorem tendsto_factorial_div_brownHookProd_rpow_one {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {w₁ : Fin k → ℚ} {w₂ : Fin l → ℚ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((((∏ i, scaledDegree w₁ N i) * (∏ j, scaledDegree w₂ N j)).factorial : ℝ) /
          (brownHookProd (∏ i, scaledDegree w₁ N i) (∏ j, scaledDegree w₂ N j) : ℝ)) ^
            ((mvVandermondeDegree (scaledDegree (Fin.append w₁ w₂) N) : ℝ)⁻¹))
      (divisibleFilter (Fin.append w₁ w₂)) (nhds 1) := by
  let w := Fin.append w₁ w₂
  have hw : ∀ i, 0 < w i := fun i ↦ Fin.addCases (fun a ↦ by simpa [w, Fin.append_left] using hw₁ a)
    (fun b ↦ by simpa [w, Fin.append_right] using hw₂ b) i
  set W : ℝ := ∑ i : Fin (k + l), (w i : ℝ)
  have hW : 0 < W := Finset.sum_pos (fun i _ ↦ Rat.cast_pos.mpr (hw i))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  set P₂ : ℝ := ∏ j : Fin l, (w₂ j : ℝ)
  have hP₂ : 0 < P₂ := Finset.prod_pos fun j _ ↦ Rat.cast_pos.mpr (hw₂ j)
  let upper : ℕ → ℝ := fun N ↦
    Real.exp (2 * (Real.log P₂ + (l : ℝ) * Real.log (N : ℝ)) / (W * (N : ℝ) - ((k + l : ℕ) : ℝ)))
  have hupper_tendsto : Filter.Tendsto upper Filter.atTop (nhds 1) := by
    have hexp0 : Filter.Tendsto
        (fun N : ℕ ↦ 2 * Real.log P₂ / (W * (N : ℝ) - ((k + l : ℕ) : ℝ)) +
          2 * (l : ℝ) * (Real.log (N : ℝ) / (W * (N : ℝ) - ((k + l : ℕ) : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_div_linear (A := 2 * Real.log P₂) (C := ((k + l : ℕ) : ℝ)) hW).add
        ((tendsto_log_div_linear (C := ((k + l : ℕ) : ℝ)) hW).const_mul (2 * (l : ℝ)))
    have hfun : ∀ N : ℕ,
        2 * Real.log P₂ / (W * (N : ℝ) - ((k + l : ℕ) : ℝ)) +
          2 * (l : ℝ) * (Real.log (N : ℝ) / (W * (N : ℝ) - ((k + l : ℕ) : ℝ))) =
        2 * (Real.log P₂ + (l : ℝ) * Real.log (N : ℝ)) / (W * (N : ℝ) - ((k + l : ℕ) : ℝ)) := by
      intro N; ring
    have hexp1 : Filter.Tendsto
        (fun N : ℕ ↦
          Real.exp (2 * Real.log P₂ / (W * (N : ℝ) - ((k + l : ℕ) : ℝ)) +
            2 * (l : ℝ) * (Real.log (N : ℝ) / (W * (N : ℝ) - ((k + l : ℕ) : ℝ)))))
        Filter.atTop (nhds 1) := by
      rw [← Real.exp_zero]
      exact (Real.continuous_exp.tendsto 0).comp hexp0
    exact hexp1.congr fun N ↦ by simp only [upper, hfun N]
  have hupper_div : Filter.Tendsto upper (divisibleFilter w) (nhds 1) :=
    hupper_tendsto.mono_left inf_le_left
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_div ?_ ?_
  · refine Filter.Eventually.of_forall fun N ↦ ?_
    have h1 : (1 : ℝ) ≤
        (((∏ i, scaledDegree w₁ N i) * (∏ j, scaledDegree w₂ N j)).factorial : ℝ) /
          (brownHookProd (∏ i, scaledDegree w₁ N i) (∏ j, scaledDegree w₂ N j) : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr (brownHookProd_pos _ _))]
      exact_mod_cast brownHookProd_le_factorial_mul _ _
    exact Real.one_le_rpow h1 (by positivity)
  · have hdiv : ∀ᶠ N : ℕ in divisibleFilter w, ∀ i : Fin (k + l), (w i).den ∣ N :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    have hNpos : ∀ᶠ N : ℕ in divisibleFilter w, 0 < N :=
      Filter.mem_inf_of_left (Filter.eventually_gt_atTop 0)
    filter_upwards [hdiv, eventually_two_le_scaledDegree hw, hNpos] with N hNdvd hN2 hNpos
    set N₁ := scaledDegree w₁ N
    set N₂ := scaledDegree w₂ N
    set m := ∏ i, N₁ i
    set n := ∏ j, N₂ j
    set D := mvVandermondeDegree (scaledDegree w N)
    have hN1_pos : ∀ i, 1 ≤ scaledDegree w N i := fun i ↦ le_trans (by decide) (hN2 i)
    have hsum_pos : 0 < ∑ i : Fin (k + l), (scaledDegree w N i - 1) :=
      Finset.sum_pos (fun i _ ↦ Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (hN2 i)))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ by
      have h := hN2 (Fin.castAdd l i)
      rw [scaledDegree_append, Fin.append_left] at h
      exact Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    have hn_pos : 0 < n := Finset.prod_pos fun j _ ↦ by
      have h := hN2 (Fin.natAdd k j)
      rw [scaledDegree_append, Fin.append_right] at h
      exact Nat.lt_of_lt_of_le (by decide : 0 < 2) h
    have hprod_eq : (∏ i : Fin (k + l), scaledDegree w N i) = m * n := by
      rw [scaledDegree_append, prod_fin_append]
    have h2D : 2 * D = (m * n) * (∑ i : Fin (k + l), (scaledDegree w N i - 1)) := by
      rw [← hprod_eq]; exact two_mul_mvVandermondeDegree (scaledDegree w N)
    have hD_pos : 0 < D := by
      have : 0 < 2 * D := by rw [h2D]; exact Nat.mul_pos (Nat.mul_pos hm_pos hn_pos) hsum_pos
      omega
    have hsum_cast : ((∑ i : Fin (k + l), (scaledDegree w N i - 1) : ℕ) : ℝ) =
        W * (N : ℝ) - ((k + l : ℕ) : ℝ) := by
      have hsub : (∑ i : Fin (k + l), (scaledDegree w N i - 1)) + (k + l) =
          ∑ i : Fin (k + l), scaledDegree w N i := by
        calc (∑ i : Fin (k + l), (scaledDegree w N i - 1)) + (k + l)
            = ∑ i : Fin (k + l), (scaledDegree w N i - 1) + ∑ _i : Fin (k + l), 1 := by simp
          _ = ∑ i : Fin (k + l), (scaledDegree w N i - 1 + 1) := Finset.sum_add_distrib.symm
          _ = ∑ i : Fin (k + l), scaledDegree w N i :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hN1_pos i)
      have hcast_sum : ((∑ i : Fin (k + l), scaledDegree w N i : ℕ) : ℝ) = W * (N : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ scaledDegree_cast_real (fun j ↦ (hw j).le) hNdvd i
      have hsubR : ((∑ i : Fin (k + l), (scaledDegree w N i - 1) : ℕ) : ℝ) + ((k + l : ℕ) : ℝ) =
          W * (N : ℝ) := by
        rw [← hcast_sum]; exact_mod_cast hsub
      linarith
    have hn_cast : (n : ℝ) = P₂ * (N : ℝ) ^ l := by
      have hNdvd₂ : ∀ j : Fin l, (w₂ j).den ∣ N := fun j ↦ by
        simpa [w, Fin.append_right] using hNdvd (Fin.natAdd k j)
      calc (n : ℝ) = ∏ j : Fin l, ((N₂ j : ℕ) : ℝ) := by simp [n]
        _ = ∏ j : Fin l, ((w₂ j : ℝ) * (N : ℝ)) :=
            Finset.prod_congr rfl fun j _ ↦ scaledDegree_cast_real (fun a ↦ (hw₂ a).le) hNdvd₂ j
        _ = P₂ * (N : ℝ) ^ l := by rw [Finset.prod_mul_distrib]; simp [P₂]
    have hlog_n : Real.log (n : ℝ) = Real.log P₂ + (l : ℝ) * Real.log (N : ℝ) := by
      rw [hn_cast, Real.log_mul hP₂.ne' (pow_ne_zero l (Nat.cast_ne_zero.mpr hNpos.ne')),
        Real.log_pow]
    have hexp_eq : ((m * n : ℕ) : ℝ) * (D : ℝ)⁻¹ =
        2 / (W * (N : ℝ) - ((k + l : ℕ) : ℝ)) := by
      have h2DR : (2 : ℝ) * (D : ℝ) =
          ((m * n : ℕ) : ℝ) * (W * (N : ℝ) - ((k + l : ℕ) : ℝ)) := by
        rw [← hsum_cast]; exact_mod_cast h2D
      have hden_ne : W * (N : ℝ) - ((k + l : ℕ) : ℝ) ≠ 0 := by
        rw [← hsum_cast]; exact Nat.cast_ne_zero.mpr hsum_pos.ne'
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      field_simp [hden_ne, hD_ne]
      linarith
    calc (((m * n).factorial : ℝ) / (brownHookProd m n : ℝ)) ^ (D : ℝ)⁻¹
        ≤ ((n : ℝ) ^ (m * n)) ^ (D : ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) (factorial_div_brownHookProd_le_pow m n) (by positivity)
      _ = (n : ℝ) ^ (((m * n : ℕ) : ℝ) * (D : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      _ = Real.exp (Real.log (n : ℝ) * (2 / (W * (N : ℝ) - ((k + l : ℕ) : ℝ)))) := by
          rw [hexp_eq, Real.rpow_def_of_pos (Nat.cast_pos.mpr hn_pos)]
      _ = upper N := by
          simp only [upper]
          rw [hlog_n]
          congr 1; ring

/-! ### 5. Section 6 Main Theorem: Weighted & Unweighted Transfinite Diameter Multiplicativity -/

private lemma tendsto_exponent_left {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {w₁ : Fin k → ℚ} {w₂ : Fin l → ℚ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((((∏ j, scaledDegree w₂ N j) * mvVandermondeDegree (scaledDegree w₁ N) : ℕ) : ℝ) /
          (mvVandermondeDegree (scaledDegree (Fin.append w₁ w₂) N) : ℝ)))
      (divisibleFilter (Fin.append w₁ w₂))
      (nhds ((∑ i : Fin k, (w₁ i : ℝ)) /
        (∑ i : Fin (k + l), ((Fin.append w₁ w₂ i : ℚ) : ℝ)))) := by
  let w := Fin.append w₁ w₂
  have hw : ∀ i, 0 < w i := fun i ↦ Fin.addCases (fun a ↦ by simpa [w, Fin.append_left] using hw₁ a)
    (fun b ↦ by simpa [w, Fin.append_right] using hw₂ b) i
  set W₁ : ℝ := ∑ i : Fin k, (w₁ i : ℝ)
  set W : ℝ := ∑ i : Fin (k + l), (w i : ℝ)
  have hW : 0 < W := Finset.sum_pos (fun i _ ↦ Rat.cast_pos.mpr (hw i))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hrat : Filter.Tendsto
      (fun N : ℕ ↦ (W₁ - (k : ℝ) / (N : ℝ)) / (W - ((k + l : ℕ) : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (W₁ / W)) := by
    have hnum : Filter.Tendsto (fun N : ℕ ↦ W₁ - (k : ℝ) / (N : ℝ)) Filter.atTop (nhds W₁) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hden : Filter.Tendsto (fun N : ℕ ↦ W - ((k + l : ℕ) : ℝ) / (N : ℝ))
        Filter.atTop (nhds W) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact hnum.div hden hW.ne'
  refine (hrat.mono_left inf_le_left).congr' ?_
  have hdiv : ∀ᶠ N : ℕ in divisibleFilter w, ∀ i : Fin (k + l), (w i).den ∣ N :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hNpos : ∀ᶠ N : ℕ in divisibleFilter w, 0 < N :=
    Filter.mem_inf_of_left (Filter.eventually_gt_atTop 0)
  filter_upwards [hdiv, eventually_two_le_scaledDegree hw, hNpos] with N hNdvd hN2 hNpos
  set N₁ := scaledDegree w₁ N
  set N₂ := scaledDegree w₂ N
  set m := ∏ i, N₁ i
  set n := ∏ j, N₂ j
  have hN1_pos : ∀ i, 1 ≤ scaledDegree w N i := fun i ↦ le_trans (by decide) (hN2 i)
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ by
    have h := hN2 (Fin.castAdd l i)
    rw [scaledDegree_append, Fin.append_left] at h
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  have hn_pos : 0 < n := Finset.prod_pos fun j _ ↦ by
    have h := hN2 (Fin.natAdd k j)
    rw [scaledDegree_append, Fin.append_right] at h
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  have hsum_pos : 0 < ∑ i : Fin (k + l), (scaledDegree w N i - 1) :=
    Finset.sum_pos (fun i _ ↦ Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (hN2 i)))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hprod_eq : (∏ i : Fin (k + l), scaledDegree w N i) = m * n := by
    rw [scaledDegree_append, prod_fin_append]
  have h2D : 2 * mvVandermondeDegree (scaledDegree w N) =
      (m * n) * (∑ i : Fin (k + l), (scaledDegree w N i - 1)) := by
    rw [← hprod_eq]; exact two_mul_mvVandermondeDegree (scaledDegree w N)
  have h2D₁ : 2 * mvVandermondeDegree N₁ = m * (∑ i : Fin k, (N₁ i - 1)) :=
    two_mul_mvVandermondeDegree N₁
  have hsum_all : ((∑ i : Fin (k + l), (scaledDegree w N i - 1) : ℕ) : ℝ) =
      W * (N : ℝ) - ((k + l : ℕ) : ℝ) := by
    have hsub : (∑ i : Fin (k + l), (scaledDegree w N i - 1)) + (k + l) =
        ∑ i : Fin (k + l), scaledDegree w N i := by
      calc (∑ i : Fin (k + l), (scaledDegree w N i - 1)) + (k + l)
          = ∑ i : Fin (k + l), (scaledDegree w N i - 1) + ∑ _i : Fin (k + l), 1 := by simp
        _ = ∑ i : Fin (k + l), (scaledDegree w N i - 1 + 1) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin (k + l), scaledDegree w N i :=
            Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hN1_pos i)
    have hcast_sum : ((∑ i : Fin (k + l), scaledDegree w N i : ℕ) : ℝ) = W * (N : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ scaledDegree_cast_real (fun j ↦ (hw j).le) hNdvd i
    have hsubR : ((∑ i : Fin (k + l), (scaledDegree w N i - 1) : ℕ) : ℝ) + ((k + l : ℕ) : ℝ) =
        W * (N : ℝ) := by rw [← hcast_sum]; exact_mod_cast hsub
    linarith
  have hsum_left : ((∑ i : Fin k, (N₁ i - 1) : ℕ) : ℝ) = W₁ * (N : ℝ) - (k : ℝ) := by
    have hN₁1 : ∀ i : Fin k, 1 ≤ N₁ i := fun i ↦ by
      have h := hN1_pos (Fin.castAdd l i)
      rwa [scaledDegree_append, Fin.append_left] at h
    have hNdvd₁ : ∀ i : Fin k, (w₁ i).den ∣ N := fun i ↦ by
      simpa [w, Fin.append_left] using hNdvd (Fin.castAdd l i)
    have hsub : (∑ i : Fin k, (N₁ i - 1)) + k = ∑ i : Fin k, N₁ i := by
      calc (∑ i : Fin k, (N₁ i - 1)) + k
          = ∑ i : Fin k, (N₁ i - 1) + ∑ _i : Fin k, 1 := by simp
        _ = ∑ i : Fin k, (N₁ i - 1 + 1) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin k, N₁ i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hN₁1 i)
    have hcast_sum : ((∑ i : Fin k, N₁ i : ℕ) : ℝ) = W₁ * (N : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ scaledDegree_cast_real (fun a ↦ (hw₁ a).le) hNdvd₁ i
    have hsubR : ((∑ i : Fin k, (N₁ i - 1) : ℕ) : ℝ) + (k : ℝ) = W₁ * (N : ℝ) := by
      rw [← hcast_sum]; exact_mod_cast hsub
    linarith
  have hD_pos : 0 < mvVandermondeDegree (scaledDegree w N) := by
    have : 0 < 2 * mvVandermondeDegree (scaledDegree w N) := by
      rw [h2D]; exact Nat.mul_pos (Nat.mul_pos hm_pos hn_pos) hsum_pos
    omega
  have h2DR : (2 : ℝ) * (mvVandermondeDegree (scaledDegree w N) : ℝ) =
      (m : ℝ) * (n : ℝ) * (W * (N : ℝ) - ((k + l : ℕ) : ℝ)) := by
    rw [← hsum_all]; exact_mod_cast h2D
  have h2D₁R : (2 : ℝ) * (mvVandermondeDegree N₁ : ℝ) = (m : ℝ) * (W₁ * (N : ℝ) - (k : ℝ)) := by
    rw [← hsum_left]; exact_mod_cast h2D₁
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hD' : (mvVandermondeDegree (scaledDegree w N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hden' : W * (N : ℝ) - ((k + l : ℕ) : ℝ) ≠ 0 := by
    rw [← hsum_all]; exact Nat.cast_ne_zero.mpr hsum_pos.ne'
  have hden_div : W - ((k + l : ℕ) : ℝ) / (N : ℝ) ≠ 0 := by
    intro h0
    apply hden'
    have := congrArg (· * (N : ℝ)) h0
    field_simp [hN'] at this
    linarith
  rw [Nat.cast_mul, div_eq_div_iff hden_div hD']
  have hmul : (W₁ - (k : ℝ) / (N : ℝ)) * (N : ℝ) = W₁ * (N : ℝ) - (k : ℝ) := by field_simp [hN']
  have hmul2 : (W - ((k + l : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) =
      W * (N : ℝ) - ((k + l : ℕ) : ℝ) := by field_simp [hN']
  apply mul_right_cancel₀ hN'
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  calc 2 * ((W₁ - (k : ℝ) / (N : ℝ)) * (mvVandermondeDegree (scaledDegree w N) : ℝ) * (N : ℝ))
      = ((W₁ - (k : ℝ) / (N : ℝ)) * (N : ℝ)) *
          (2 * (mvVandermondeDegree (scaledDegree w N) : ℝ)) := by ring
    _ = (W₁ * (N : ℝ) - (k : ℝ)) * ((m : ℝ) * (n : ℝ) * (W * (N : ℝ) - ((k + l : ℕ) : ℝ))) := by
        rw [hmul, h2DR]
    _ = (n : ℝ) * ((m : ℝ) * (W₁ * (N : ℝ) - (k : ℝ))) * (W * (N : ℝ) - ((k + l : ℕ) : ℝ)) := by
        ring
    _ = (n : ℝ) * (2 * (mvVandermondeDegree N₁ : ℝ)) *
          ((W - ((k + l : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ)) := by
        rw [h2D₁R, hmul2]
    _ = 2 * ((n : ℝ) * (mvVandermondeDegree N₁ : ℝ) *
          (W - ((k + l : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ)) := by ring

private lemma tendsto_exponent_right {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {w₁ : Fin k → ℚ} {w₂ : Fin l → ℚ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((((∏ i, scaledDegree w₁ N i) * mvVandermondeDegree (scaledDegree w₂ N) : ℕ) : ℝ) /
          (mvVandermondeDegree (scaledDegree (Fin.append w₁ w₂) N) : ℝ)))
      (divisibleFilter (Fin.append w₁ w₂))
      (nhds ((∑ j : Fin l, (w₂ j : ℝ)) /
        (∑ i : Fin (k + l), ((Fin.append w₁ w₂ i : ℚ) : ℝ)))) := by
  let w := Fin.append w₁ w₂
  have hw : ∀ i, 0 < w i := fun i ↦ Fin.addCases (fun a ↦ by simpa [w, Fin.append_left] using hw₁ a)
    (fun b ↦ by simpa [w, Fin.append_right] using hw₂ b) i
  have hleft := tendsto_exponent_left hk hl hw₁ hw₂
  have h1 : Filter.Tendsto
      (fun N : ℕ ↦ (1 : ℝ) -
        ((((∏ j, scaledDegree w₂ N j) * mvVandermondeDegree (scaledDegree w₁ N) : ℕ) : ℝ) /
          (mvVandermondeDegree (scaledDegree w N) : ℝ)))
      (divisibleFilter w)
      (nhds (1 - (∑ i : Fin k, (w₁ i : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ)))) :=
    tendsto_const_nhds.sub hleft
  have hW : (∑ i : Fin (k + l), (w i : ℝ)) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ Rat.cast_pos.mpr (hw i))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)).ne'
  have hlim : 1 - (∑ i : Fin k, (w₁ i : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ)) =
      (∑ j : Fin l, (w₂ j : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ)) := by
    have hadd : (∑ i : Fin (k + l), (w i : ℝ)) =
        (∑ i : Fin k, (w₁ i : ℝ)) + (∑ j : Fin l, (w₂ j : ℝ)) := by
      rw [Fin.sum_univ_add]
      simp [w, Fin.append_left, Fin.append_right]
    field_simp [hW]
    linarith
  rw [hlim] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_two_le_scaledDegree hw] with N hN2
  have hsum_pos : 0 < ∑ i : Fin (k + l), (scaledDegree w N i - 1) :=
    Finset.sum_pos (fun i _ ↦ Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (hN2 i)))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hprod_pos : 0 < ∏ i : Fin (k + l), scaledDegree w N i :=
    Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (by decide : 0 < 2) (hN2 i)
  have hD_pos : 0 < mvVandermondeDegree (scaledDegree w N) := by
    have h2D := two_mul_mvVandermondeDegree (scaledDegree w N)
    have : 0 < 2 * mvVandermondeDegree (scaledDegree w N) := by
      rw [h2D]; exact Nat.mul_pos hprod_pos hsum_pos
    omega
  have hD_ne : (mvVandermondeDegree (scaledDegree w N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hD_pos.ne'
  have haddD : mvVandermondeDegree (scaledDegree w N) =
      (∏ j, scaledDegree w₂ N j) * mvVandermondeDegree (scaledDegree w₁ N) +
        (∏ i, scaledDegree w₁ N i) * mvVandermondeDegree (scaledDegree w₂ N) := by
    rw [scaledDegree_append]
    exact mvVandermondeDegree_append (scaledDegree w₁ N) (scaledDegree w₂ N)
  have haddDR : (mvVandermondeDegree (scaledDegree w N) : ℝ) =
      (((∏ j, scaledDegree w₂ N j) * mvVandermondeDegree (scaledDegree w₁ N) : ℕ) : ℝ) +
        (((∏ i, scaledDegree w₁ N i) * mvVandermondeDegree (scaledDegree w₂ N) : ℕ) : ℝ) := by
    exact_mod_cast haddD
  dsimp only [w] at hD_ne haddDR ⊢
  field_simp [hD_ne]
  linarith

private lemma mvVandermondeRoot_append_zero_left {l : ℕ} (N₁ : Fin 0 → ℕ) (N₂ : Fin l → ℕ)
    {K₁ : Set (Fin 0 → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁ne : K₁.Nonempty) (hK₂ne : K₂.Nonempty) :
    mvVandermondeRoot (Fin.append N₁ N₂) (productSet K₁ K₂) = mvVandermondeRoot N₂ K₂ := by
  have hsup : mvVandermondeSup (Fin.append N₁ N₂) (productSet K₁ K₂) = mvVandermondeSup N₂ K₂ := by
    have h1 : mvVandermondeSup N₁ K₁ = 1 := mvVandermondeSup_zero hK₁ne
    have hH : brownHookProd 1 (∏ j, N₂ j) = (∏ j, N₂ j).factorial := by
      rw [brownHookProd_comm, brownHookProd_def, Finset.prod_range_one]
      simp
    refine le_antisymm ?_ ?_
    · have hle := mvVandermondeSup_productSet_le N₁ N₂ hK₁ hK₂
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_one, h1, one_pow,
        mul_one, hH] at hle
      have hfac : ((∏ j, N₂ j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rwa [div_self hfac, one_mul] at hle
    · have hge := le_mvVandermondeSup_productSet N₁ N₂ hK₁ hK₂ hK₁ne hK₂ne
      simpa [h1] using hge
  have hdeg : mvVandermondeDegree (Fin.append N₁ N₂) = mvVandermondeDegree N₂ := by
    rw [mvVandermondeDegree_append]
    have hd0 : mvVandermondeDegree N₁ = 0 := by simp [mvVandermondeDegree_def]
    simp [hd0]
  rw [mvVandermondeRoot_def, mvVandermondeRoot_def, hsup, hdeg]

private lemma mvVandermondeRoot_append_zero_right {k : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin 0 → ℕ)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin 0 → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁ne : K₁.Nonempty) (hK₂ne : K₂.Nonempty) :
    mvVandermondeRoot (Fin.append N₁ N₂) (productSet K₁ K₂) = mvVandermondeRoot N₁ K₁ := by
  have hsup : mvVandermondeSup (Fin.append N₁ N₂) (productSet K₁ K₂) = mvVandermondeSup N₁ K₁ := by
    have h2 : mvVandermondeSup N₂ K₂ = 1 := mvVandermondeSup_zero hK₂ne
    have hH : brownHookProd (∏ i, N₁ i) 1 = (∏ i, N₁ i).factorial := by
      rw [brownHookProd_def, Finset.prod_range_one]
      simp
    refine le_antisymm ?_ ?_
    · have hle := mvVandermondeSup_productSet_le N₁ N₂ hK₁ hK₂
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_one, h2, one_pow, hH] at hle
      have hfac : ((∏ i, N₁ i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rwa [div_self hfac, one_mul] at hle
    · have hge := le_mvVandermondeSup_productSet N₁ N₂ hK₁ hK₂ hK₁ne hK₂ne
      simpa [h2] using hge
  have hdeg : mvVandermondeDegree (Fin.append N₁ N₂) = mvVandermondeDegree N₁ := by
    rw [mvVandermondeDegree_append]
    have hd0 : mvVandermondeDegree N₂ = 0 := by simp [mvVandermondeDegree_def]
    simp [hd0]
  rw [mvVandermondeRoot_def, mvVandermondeRoot_def, hsup, hdeg]

/-- **Existence and Multiplicativity of Weighted Transfinite Diameter**:
if `K₁ ⊆ ℂ^k` and `K₂ ⊆ ℂ^l` are compact nonempty subsets (`k + l > 0`) with weighted transfinite
diameters `L₁` and `L₂` for positive rational weights `w₁` and `w₂`, then `K₁ × K₂` has weighted
transfinite diameter `L₁ ^ (|w₁| / |w|) * L₂ ^ (|w₂| / |w|)`. -/
theorem hasWeightedTransfiniteDiameter_productSet {k l : ℕ} (hkl : 0 < k + l)
    {w₁ : Fin k → ℚ} {w₂ : Fin l → ℚ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁ne : K₁.Nonempty) (hK₂ne : K₂.Nonempty)
    {L₁ L₂ : ℝ}
    (hL₁ : HasWeightedTransfiniteDiameter w₁ K₁ L₁)
    (hL₂ : HasWeightedTransfiniteDiameter w₂ K₂ L₂) :
    HasWeightedTransfiniteDiameter (Fin.append w₁ w₂) (productSet K₁ K₂)
      (L₁ ^ ((∑ i : Fin k, (w₁ i : ℝ)) /
          (∑ i : Fin (k + l), ((Fin.append w₁ w₂ i : ℚ) : ℝ))) *
        L₂ ^ ((∑ j : Fin l, (w₂ j : ℝ)) /
          (∑ i : Fin (k + l), ((Fin.append w₁ w₂ i : ℚ) : ℝ)))) := by
  by_cases hk : k = 0
  · subst hk
    have hW₂ : (∑ j : Fin l, (w₂ j : ℝ)) ≠ 0 :=
      (Finset.sum_pos (fun j _ ↦ Rat.cast_pos.mpr (hw₂ j))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)).ne'
    have hsum : (∑ i : Fin (0 + l), ((Fin.append w₁ w₂ i : ℚ) : ℝ)) =
        ∑ j : Fin l, (w₂ j : ℝ) := by
      rw [Fin.sum_univ_add]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.append_right]
    have h0 : (∑ i : Fin 0, (w₁ i : ℝ)) = 0 := by simp
    rw [hsum, h0, zero_div, Real.rpow_zero, one_mul, div_self hW₂, Real.rpow_one]
    rw [hasWeightedTransfiniteDiameter_def]
    refine (hL₂.mono_left (divisibleFilter_append_le_right w₁ w₂)).congr fun N ↦ ?_
    rw [scaledDegree_append]
    exact (mvVandermondeRoot_append_zero_left _ _ hK₁ hK₂ hK₁ne hK₂ne).symm
  · by_cases hl : l = 0
    · subst hl
      have hW₁ : (∑ i : Fin k, (w₁ i : ℝ)) ≠ 0 :=
        (Finset.sum_pos (fun i _ ↦ Rat.cast_pos.mpr (hw₁ i))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)).ne'
      have hsum : (∑ i : Fin (k + 0), ((Fin.append w₁ w₂ i : ℚ) : ℝ)) =
          ∑ i : Fin k, (w₁ i : ℝ) := by
        rw [Fin.sum_univ_add]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.append_left]
      have h0 : (∑ j : Fin 0, (w₂ j : ℝ)) = 0 := by simp
      rw [hsum, h0, zero_div, Real.rpow_zero, mul_one, div_self hW₁, Real.rpow_one]
      rw [hasWeightedTransfiniteDiameter_def]
      refine (hL₁.mono_left (divisibleFilter_append_le_left w₁ w₂)).congr fun N ↦ ?_
      rw [scaledDegree_append]
      exact (mvVandermondeRoot_append_zero_right _ _ hK₁ hK₂ hK₁ne hK₂ne).symm
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hlpos : 0 < l := Nat.pos_of_ne_zero hl
      let w := Fin.append w₁ w₂
      have hw : ∀ i, 0 < w i := fun i ↦ Fin.addCases
        (fun a ↦ by simpa [w, Fin.append_left] using hw₁ a)
        (fun b ↦ by simpa [w, Fin.append_right] using hw₂ b) i
      have hW : 0 < ∑ i : Fin (k + l), (w i : ℝ) :=
        Finset.sum_pos (fun i _ ↦ Rat.cast_pos.mpr (hw i))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      have hW₁ : 0 < ∑ i : Fin k, (w₁ i : ℝ) :=
        Finset.sum_pos (fun i _ ↦ Rat.cast_pos.mpr (hw₁ i))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hkpos⟩⟩)
      have hW₂ : 0 < ∑ j : Fin l, (w₂ j : ℝ) :=
        Finset.sum_pos (fun j _ ↦ Rat.cast_pos.mpr (hw₂ j))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hlpos⟩⟩)
      have hlim₁ : Filter.Tendsto
          (fun N : ℕ ↦ mvVandermondeRoot (scaledDegree w₁ N) K₁ ^
            ((((∏ j, scaledDegree w₂ N j) * mvVandermondeDegree (scaledDegree w₁ N) : ℕ) : ℝ) /
              (mvVandermondeDegree (scaledDegree w N) : ℝ)))
          (divisibleFilter w)
          (nhds (L₁ ^ ((∑ i : Fin k, (w₁ i : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ))))) :=
        (hL₁.mono_left (divisibleFilter_append_le_left w₁ w₂)).rpow
          (tendsto_exponent_left hkpos hlpos hw₁ hw₂) (Or.inr (div_pos hW₁ hW))
      have hlim₂ : Filter.Tendsto
          (fun N : ℕ ↦ mvVandermondeRoot (scaledDegree w₂ N) K₂ ^
            ((((∏ i, scaledDegree w₁ N i) * mvVandermondeDegree (scaledDegree w₂ N) : ℕ) : ℝ) /
              (mvVandermondeDegree (scaledDegree w N) : ℝ)))
          (divisibleFilter w)
          (nhds (L₂ ^ ((∑ j : Fin l, (w₂ j : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ))))) :=
        (hL₂.mono_left (divisibleFilter_append_le_right w₁ w₂)).rpow
          (tendsto_exponent_right hkpos hlpos hw₁ hw₂) (Or.inr (div_pos hW₂ hW))
      have hlow : Filter.Tendsto
          (fun N : ℕ ↦
            mvVandermondeRoot (scaledDegree w₁ N) K₁ ^
              ((((∏ j, scaledDegree w₂ N j) * mvVandermondeDegree (scaledDegree w₁ N) : ℕ) : ℝ) /
                (mvVandermondeDegree (scaledDegree w N) : ℝ)) *
            mvVandermondeRoot (scaledDegree w₂ N) K₂ ^
              ((((∏ i, scaledDegree w₁ N i) * mvVandermondeDegree (scaledDegree w₂ N) : ℕ) : ℝ) /
                (mvVandermondeDegree (scaledDegree w N) : ℝ)))
          (divisibleFilter w)
          (nhds (L₁ ^ ((∑ i : Fin k, (w₁ i : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ))) *
            L₂ ^ ((∑ j : Fin l, (w₂ j : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ))))) :=
        hlim₁.mul hlim₂
      have hhook := tendsto_factorial_div_brownHookProd_rpow_one hkpos hlpos hw₁ hw₂
      have hupp : Filter.Tendsto
          (fun N : ℕ ↦
            ((((∏ i, scaledDegree w₁ N i) * (∏ j, scaledDegree w₂ N j)).factorial : ℝ) /
              (brownHookProd (∏ i, scaledDegree w₁ N i) (∏ j, scaledDegree w₂ N j) : ℝ)) ^
                ((mvVandermondeDegree (scaledDegree w N) : ℝ)⁻¹) *
            mvVandermondeRoot (scaledDegree w₁ N) K₁ ^
              ((((∏ j, scaledDegree w₂ N j) * mvVandermondeDegree (scaledDegree w₁ N) : ℕ) : ℝ) /
                (mvVandermondeDegree (scaledDegree w N) : ℝ)) *
            mvVandermondeRoot (scaledDegree w₂ N) K₂ ^
              ((((∏ i, scaledDegree w₁ N i) * mvVandermondeDegree (scaledDegree w₂ N) : ℕ) : ℝ) /
                (mvVandermondeDegree (scaledDegree w N) : ℝ)))
          (divisibleFilter w)
          (nhds (L₁ ^ ((∑ i : Fin k, (w₁ i : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ))) *
            L₂ ^ ((∑ j : Fin l, (w₂ j : ℝ)) / (∑ i : Fin (k + l), (w i : ℝ))))) := by
        simpa [one_mul, mul_assoc] using (hhook.mul hlim₁).mul hlim₂
      rw [hasWeightedTransfiniteDiameter_def]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
      · filter_upwards [eventually_two_le_scaledDegree hw] with N hN2
        have hD₁ : 0 < mvVandermondeDegree (scaledDegree w₁ N) := by
          have h2 := two_mul_mvVandermondeDegree (scaledDegree w₁ N)
          have hp : 0 < ∏ i, scaledDegree w₁ N i := Finset.prod_pos fun i _ ↦ by
            have := hN2 (Fin.castAdd l i)
            simpa [w, scaledDegree_append, Fin.append_left] using
              Nat.lt_of_lt_of_le (by decide : 0 < 2) this
          have hs : 0 < ∑ i, (scaledDegree w₁ N i - 1) :=
            Finset.sum_pos (fun i _ ↦ by
              have h := hN2 (Fin.castAdd l i)
              simp only [scaledDegree_append, Fin.append_left] at h
              exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) h))
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hkpos⟩⟩)
          have : 0 < 2 * mvVandermondeDegree (scaledDegree w₁ N) := by
            rw [h2]; exact Nat.mul_pos hp hs
          omega
        have hD₂ : 0 < mvVandermondeDegree (scaledDegree w₂ N) := by
          have h2 := two_mul_mvVandermondeDegree (scaledDegree w₂ N)
          have hp : 0 < ∏ j, scaledDegree w₂ N j := Finset.prod_pos fun j _ ↦ by
            have := hN2 (Fin.natAdd k j)
            simpa [w, scaledDegree_append, Fin.append_right] using
              Nat.lt_of_lt_of_le (by decide : 0 < 2) this
          have hs : 0 < ∑ j, (scaledDegree w₂ N j - 1) :=
            Finset.sum_pos (fun j _ ↦ by
              have h := hN2 (Fin.natAdd k j)
              simp only [scaledDegree_append, Fin.append_right] at h
              exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) h))
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hlpos⟩⟩)
          have : 0 < 2 * mvVandermondeDegree (scaledDegree w₂ N) := by
            rw [h2]; exact Nat.mul_pos hp hs
          omega
        simpa [w, scaledDegree_append] using
          le_mvVandermondeRoot_productSet (scaledDegree w₁ N) (scaledDegree w₂ N)
            hD₁ hD₂ hK₁ hK₂ hK₁ne hK₂ne
      · filter_upwards [eventually_two_le_scaledDegree hw] with N hN2
        have hD₁ : 0 < mvVandermondeDegree (scaledDegree w₁ N) := by
          have h2 := two_mul_mvVandermondeDegree (scaledDegree w₁ N)
          have hp : 0 < ∏ i, scaledDegree w₁ N i := Finset.prod_pos fun i _ ↦ by
            have := hN2 (Fin.castAdd l i)
            simpa [w, scaledDegree_append, Fin.append_left] using
              Nat.lt_of_lt_of_le (by decide : 0 < 2) this
          have hs : 0 < ∑ i, (scaledDegree w₁ N i - 1) :=
            Finset.sum_pos (fun i _ ↦ by
              have h := hN2 (Fin.castAdd l i)
              simp only [scaledDegree_append, Fin.append_left] at h
              exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) h))
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hkpos⟩⟩)
          have : 0 < 2 * mvVandermondeDegree (scaledDegree w₁ N) := by
            rw [h2]; exact Nat.mul_pos hp hs
          omega
        have hD₂ : 0 < mvVandermondeDegree (scaledDegree w₂ N) := by
          have h2 := two_mul_mvVandermondeDegree (scaledDegree w₂ N)
          have hp : 0 < ∏ j, scaledDegree w₂ N j := Finset.prod_pos fun j _ ↦ by
            have := hN2 (Fin.natAdd k j)
            simpa [w, scaledDegree_append, Fin.append_right] using
              Nat.lt_of_lt_of_le (by decide : 0 < 2) this
          have hs : 0 < ∑ j, (scaledDegree w₂ N j - 1) :=
            Finset.sum_pos (fun j _ ↦ by
              have h := hN2 (Fin.natAdd k j)
              simp only [scaledDegree_append, Fin.append_right] at h
              exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) h))
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hlpos⟩⟩)
          have : 0 < 2 * mvVandermondeDegree (scaledDegree w₂ N) := by
            rw [h2]; exact Nat.mul_pos hp hs
          omega
        simpa [w, scaledDegree_append] using
          mvVandermondeRoot_productSet_le (scaledDegree w₁ N) (scaledDegree w₂ N)
            hD₁ hD₂ hK₁ hK₂

/-- **Multiplicativity of Weighted Transfinite Diameter (Equality Form)**:
if the weighted transfinite diameters `t_w(K₁ × K₂)`, `t_{w₁}(K₁)`, and `t_{w₂}(K₂)` exist, then
`t_w(K₁ × K₂) = t_{w₁}(K₁)^{|w₁| / |w|} * t_{w₂}(K₂)^{|w₂| / |w|}`. -/
theorem weightedTransfiniteDiameter_productSet {k l : ℕ} (hkl : 0 < k + l)
    {w₁ : Fin k → ℚ} {w₂ : Fin l → ℚ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁ne : K₁.Nonempty) (hK₂ne : K₂.Nonempty)
    {L L₁ L₂ : ℝ}
    (hL : HasWeightedTransfiniteDiameter (Fin.append w₁ w₂) (productSet K₁ K₂) L)
    (hL₁ : HasWeightedTransfiniteDiameter w₁ K₁ L₁)
    (hL₂ : HasWeightedTransfiniteDiameter w₂ K₂ L₂) :
    L = L₁ ^ ((∑ i : Fin k, (w₁ i : ℝ)) /
          (∑ i : Fin (k + l), ((Fin.append w₁ w₂ i : ℚ) : ℝ))) *
        L₂ ^ ((∑ j : Fin l, (w₂ j : ℝ)) /
          (∑ i : Fin (k + l), ((Fin.append w₁ w₂ i : ℚ) : ℝ))) :=
  hL.unique (hasWeightedTransfiniteDiameter_productSet hkl hw₁ hw₂ hK₁ hK₂ hK₁ne hK₂ne hL₁ hL₂)

/-- **Unweighted Transfinite Diameter Multiplicativity (Existence Form)**:
`t_{k+l}(K₁ × K₂) = t_k(K₁)^{k / (k + l)} * t_l(K₂)^{l / (k + l)}`. -/
theorem hasTransfiniteDiameter_productSet {k l : ℕ} (hkl : 0 < k + l)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁ne : K₁.Nonempty) (hK₂ne : K₂.Nonempty)
    {L₁ L₂ : ℝ} (hL₁ : HasTransfiniteDiameter K₁ L₁) (hL₂ : HasTransfiniteDiameter K₂ L₂) :
    HasTransfiniteDiameter (productSet K₁ K₂)
      (L₁ ^ ((k : ℝ) / ((k + l : ℕ) : ℝ)) * L₂ ^ ((l : ℝ) / ((k + l : ℕ) : ℝ))) := by
  have happ : Fin.append (fun _ : Fin k ↦ (1 : ℚ)) (fun _ : Fin l ↦ (1 : ℚ)) =
      fun _ : Fin (k + l) ↦ (1 : ℚ) := by
    funext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp
  have h := hasWeightedTransfiniteDiameter_productSet hkl
    (w₁ := fun _ : Fin k ↦ (1 : ℚ)) (w₂ := fun _ : Fin l ↦ (1 : ℚ))
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hK₁ hK₂ hK₁ne hK₂ne
    ((hasWeightedTransfiniteDiameter_ones_iff K₁ L₁).mpr hL₁)
    ((hasWeightedTransfiniteDiameter_ones_iff K₂ L₂).mpr hL₂)
  rw [happ, hasWeightedTransfiniteDiameter_ones_iff] at h
  simpa using h

/-- **Unweighted Transfinite Diameter Multiplicativity (Equality Form)**:
if the unweighted transfinite diameters exist, then
`t_{k+l}(K₁ × K₂) = t_k(K₁)^{k / (k + l)} * t_l(K₂)^{l / (k + l)}`. -/
theorem transfiniteDiameter_productSet {k l : ℕ} (hkl : 0 < k + l)
    {K₁ : Set (Fin k → ℂ)} {K₂ : Set (Fin l → ℂ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁ne : K₁.Nonempty) (hK₂ne : K₂.Nonempty)
    {L L₁ L₂ : ℝ} (hL : HasTransfiniteDiameter (productSet K₁ K₂) L)
    (hL₁ : HasTransfiniteDiameter K₁ L₁) (hL₂ : HasTransfiniteDiameter K₂ L₂) :
    L = L₁ ^ ((k : ℝ) / ((k + l : ℕ) : ℝ)) * L₂ ^ ((l : ℝ) / ((k + l : ℕ) : ℝ)) :=
  hL.unique (hasTransfiniteDiameter_productSet hkl hK₁ hK₂ hK₁ne hK₂ne hL₁ hL₂)

/-! ### 6. Concrete Non-Vacuity Witness: Closed Unit Disc and Bidisc -/

/-- The closed unit disc in `ℂ^1 ≅ (Fin 1 → ℂ)`. -/
def unitDisc1 : Set (Fin 1 → ℂ) := {z | ‖z 0‖ ≤ 1}

/-- Definitional unfolding of `unitDisc1`. -/
theorem unitDisc1_def : unitDisc1 = {z : Fin 1 → ℂ | ‖z 0‖ ≤ 1} := by rfl

/-- Membership characterization for `unitDisc1`. -/
@[simp, grind =]
theorem mem_unitDisc1 {z : Fin 1 → ℂ} : z ∈ unitDisc1 ↔ ‖z 0‖ ≤ 1 := Iff.rfl

/-- `unitDisc1` is compact. -/
theorem isCompact_unitDisc1 : IsCompact unitDisc1 := by
  have heq : unitDisc1 = Set.pi Set.univ (fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) 1) := by
    ext z
    simp [mem_unitDisc1, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1

/-- `unitDisc1` is nonempty. -/
theorem nonempty_unitDisc1 : unitDisc1.Nonempty := ⟨0, by simp⟩

private lemma det_vandermonde_roots_of_unity_norm_ge_one (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℝ) ≤ ‖(mvVandermonde (fun _ : Fin 1 ↦ N)
      (fun (p : Fin (∏ _ : Fin 1, N)) _ ↦
        Complex.exp (2 * Real.pi * Complex.I * (p.val : ℂ) / (N : ℂ)))).det‖ := by
  let N₁ : Fin 1 → ℕ := fun _ ↦ N
  let ζ : Fin (∏ _ : Fin 1, N) → Fin 1 → ℂ := fun p _ ↦
    Complex.exp (2 * Real.pi * Complex.I * (p.val : ℂ) / (N : ℂ))
  let M := mvVandermonde N₁ ζ
  have hcard : (∏ _ : Fin 1, N) = N := by simp
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMMH : M * Mᴴ = (N : ℂ) • (1 : Matrix (Fin (∏ _ : Fin 1, N)) (Fin (∏ _ : Fin 1, N)) ℂ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hentry : ∀ c : Fin (∏ _ : Fin 1, N),
        M a c * star (M b c) =
          (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ))) ^
            c.val := by
      intro c
      simp only [M, mvVandermonde_apply, mvMonomial_one, val_colexEquiv_symm_one, ζ]
      rw [star_pow, Complex.star_def, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (N : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (N : ℂ)) := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      rw [hconj, ← mul_pow, ← Complex.exp_add]
      congr 2
      ring
    simp_rw [hentry]
    by_cases hab : a = b
    · subst hab
      simp [N₁]
    · simp only [hab, ↓reduceIte]
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ))
      have hsum : (∑ c : Fin (∏ _ : Fin 1, N), ω ^ c.val) = ∑ k ∈ Finset.range N, ω ^ k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k) N]
        exact Fintype.sum_equiv (finCongr hcard) _ _ fun c ↦ by simp
      rw [hsum]
      have hωN : ω ^ N = 1 := by
        rw [← Complex.exp_nat_mul]
        have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ)) =
            (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hNne]
          push_cast; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I ((a.val : ℤ) - (b.val : ℤ))
      have hωne : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hdiv : ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ h2piI
          calc 2 * (Real.pi : ℂ) * Complex.I * (((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ))
              = 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ) := by ring
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
        have heqC : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
          have := (div_eq_iff hNne).mp hdiv
          push_cast; linear_combination this
        have heqZ : (a.val : ℤ) - (b.val : ℤ) = k * (N : ℤ) := Int.cast_injective heqC
        have ha : a.val < N := hcard ▸ a.isLt
        have hb : b.val < N := hcard ▸ b.isLt
        have hab_val : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        rcases lt_trichotomy k 0 with hklt | rfl | hkgt
        · nlinarith
        · omega
        · nlinarith
      have hgeom := geom_sum_mul ω N
      rw [hωN, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωne)
  have hdet := congrArg Matrix.det hMMH
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at hdet
  conv_rhs at hdet => rw [show (∏ i, N₁ i) = N from hcard]
  have hnorm : ‖M.det‖ ^ 2 = (N : ℝ) ^ N := by
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖) hdet
    simp only [norm_mul, norm_star, norm_pow, Complex.norm_natCast] at h1
    simpa [sq] using h1
  have hge : (1 : ℝ) ≤ ‖M.det‖ ^ 2 := by
    rw [hnorm]
    exact one_le_pow₀ (by exact_mod_cast hN)
  nlinarith [norm_nonneg M.det]

/-- The closed unit disc in `ℂ` has transfinite diameter `1`. -/
theorem hasTransfiniteDiameter_unitDisc1 : HasTransfiniteDiameter unitDisc1 1 := by
  rw [hasTransfiniteDiameter_def]
  have hupp_lim : Filter.Tendsto (fun N : ℕ ↦ Real.exp (2 * Real.log (N : ℝ) / ((N : ℝ) - 1)))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ 2 * (Real.log (N : ℝ) / (1 * (N : ℝ) - 1)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_log_div_linear (W := 1) (C := 1) one_pos).const_mul 2
    have h1 : Filter.Tendsto
        (fun N : ℕ ↦ Real.exp (2 * (Real.log (N : ℝ) / (1 * (N : ℝ) - 1))))
        Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp h0
      rwa [Real.exp_zero] at h
    exact h1.congr fun N ↦ by congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    let ζ : Fin (∏ _ : Fin 1, N) → Fin 1 → ℂ := fun p _ ↦
      Complex.exp (2 * Real.pi * Complex.I * (p.val : ℂ) / (N : ℂ))
    have hζ : ∀ p, ζ p ∈ unitDisc1 := fun p ↦ by
      rw [mem_unitDisc1]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (p.val : ℂ) / (N : ℂ) =
          (((2 * Real.pi * (p.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      simp only [ζ, harg, Complex.norm_exp_ofReal_mul_I, le_refl]
    have hsup : 1 ≤ mvVandermondeSup (fun _ : Fin 1 ↦ N) unitDisc1 :=
      (det_vandermonde_roots_of_unity_norm_ge_one N (by omega)).trans
        (le_mvVandermondeSup (fun _ : Fin 1 ↦ N) isCompact_unitDisc1 hζ)
    rw [mvVandermondeRoot_def]
    exact Real.one_le_rpow hsup (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hsup : mvVandermondeSup (fun _ : Fin 1 ↦ N) unitDisc1 ≤ (N : ℝ) ^ N := by
      refine mvVandermondeSup_le (fun _ : Fin 1 ↦ N) (by positivity) fun z hz ↦ ?_
      rw [Matrix.det_apply']
      calc ‖∑ σ : Equiv.Perm (Fin (∏ _ : Fin 1, N)),
              (Equiv.Perm.sign σ : ℂ) * ∏ p, mvVandermonde (fun _ : Fin 1 ↦ N) z (σ p) p‖
          ≤ ∑ σ : Equiv.Perm (Fin (∏ _ : Fin 1, N)),
              ‖(Equiv.Perm.sign σ : ℂ) * ∏ p, mvVandermonde (fun _ : Fin 1 ↦ N) z (σ p) p‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin (∏ _ : Fin 1, N)), (1 : ℝ) := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            rw [norm_mul, norm_prod]
            have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul]
            refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ ?_
            simp only [mvVandermonde_apply, mvMonomial_one, norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (mem_unitDisc1.mp (hz (σ p)))
        _ = (N.factorial : ℝ) := by simp [Fintype.card_perm]
        _ ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have h2D : 2 * mvVandermondeDegree (fun _ : Fin 1 ↦ N) = N * (N - 1) := by
      simpa using two_mul_mvVandermondeDegree_const 1 N
    have hD_pos : 0 < mvVandermondeDegree (fun _ : Fin 1 ↦ N) := by
      have : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hexp : (N : ℝ) * (mvVandermondeDegree (fun _ : Fin 1 ↦ N) : ℝ)⁻¹ =
        2 / ((N : ℝ) - 1) := by
      have h2DR : (2 : ℝ) * (mvVandermondeDegree (fun _ : Fin 1 ↦ N) : ℝ) =
          (N : ℝ) * ((N : ℝ) - 1) := by
        have h1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [← h1]; exact_mod_cast h2D
      have hDne : (mvVandermondeDegree (fun _ : Fin 1 ↦ N) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hD_pos.ne'
      have hN1ne : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      field_simp [hDne, hN1ne]
      linarith
    rw [mvVandermondeRoot_def]
    calc (mvVandermondeSup (fun _ : Fin 1 ↦ N) unitDisc1) ^
            ((mvVandermondeDegree (fun _ : Fin 1 ↦ N) : ℝ)⁻¹)
        ≤ ((N : ℝ) ^ N) ^ ((mvVandermondeDegree (fun _ : Fin 1 ↦ N) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (mvVandermondeSup_nonneg _ _) hsup (by positivity)
      _ = (N : ℝ) ^ ((N : ℝ) * (mvVandermondeDegree (fun _ : Fin 1 ↦ N) : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      _ = Real.exp (2 * Real.log (N : ℝ) / ((N : ℝ) - 1)) := by
          rw [hexp, Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
          congr 1; ring

/-- Concrete non-vacuity witness: the closed unit bidisc in `ℂ^2` has transfinite diameter `1`. -/
theorem hasTransfiniteDiameter_unitBidisc :
    HasTransfiniteDiameter (productSet unitDisc1 unitDisc1) 1 := by
  have h := hasTransfiniteDiameter_productSet (by decide : 0 < 1 + 1)
    isCompact_unitDisc1 isCompact_unitDisc1 nonempty_unitDisc1 nonempty_unitDisc1
    hasTransfiniteDiameter_unitDisc1 hasTransfiniteDiameter_unitDisc1
  simpa using h

end Papers.arxiv_2604_20390
