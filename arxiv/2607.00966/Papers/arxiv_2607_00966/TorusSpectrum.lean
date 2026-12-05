module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Kraizberg, "Dynamic Averaging on
   Regular Graphs", arXiv:2607.00966, https://arxiv.org/abs/2607.00966. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import PaperLib.Combinatorics.ElectricalNetwork.VoltageBounds
import PaperLib.Probability.CoveringHittingTimes.RegularCoverTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Cycle Edge-Transitivity, 2D Discrete Torus, and Spectral Effective Resistance Bound

Structural, symmetry, generic-chaining, and Fourier-spectral estimates for the cycle graph
$C_n$ (`SimpleGraph.cycleGraph n`) and the two-dimensional discrete torus
$\mathbb{T}_m^2 = C_m \mathbin{\square} C_m$ (`torusGraph m`), proved in Lean with standard
axioms.

## Main declarations

- **Cycle graphs ($n \ge 3$)**:
  - `isEdgeTransitive_cycleGraph`: edge-transitivity of `SimpleGraph.cycleGraph n` via cyclic
    translations.
  - `gamma2_sqrt_effectiveResistance_cycleGraph_le`: $\gamma_2(V(C_n), \sqrt{2 R_{\mathrm{eff}}})
    \le 12\sqrt{2}\sqrt{n}$.
- **2D discrete torus ($m \ge 2$)**:
  - `torusGraph`, `torusGraph_def`, `torusGraph_adj`: the 2-fold box power `boxPower 2
    (cycleGraph m)` on `Fin 2 → Fin m`.
  - `connected_torusGraph`, `isRegularOfDegree_torusGraph_two`, `isRegularOfDegree_torusGraph`,
    `isEdgeTransitive_torusGraph`: connectivity, regularity (`2` for `m = 2`, `4` for `m ≥ 3`),
    and edge-transitivity via coordinate translations and coordinate swap.
- **Fourier spectral resistance bound on the torus**:
  - `torusFourierBasis`, `torusFourierBasis_def`, `torusFourierBasis_apply`: orthonormal Fourier
    eigenbasis of `EuclideanSpace ℝ (Fin 2 → Fin m)`.
  - `torusEigenvalue`, `torusEigenvalue_def`, `torusEigenvalue_apply`,
    `torusEigenvalue_eq_sin_sq`: Laplacian eigenvalues
    $4\sin^2(\pi j/m) + 4\sin^2(\pi k/m)$.
  - `lapMatrix_mulVec_torusFourierBasis`,
    `resistorNetwork_laplacianMatrix_mulVec_torusFourierBasis`:
    Laplacian eigenvector identities for `torusGraph m`.
  - `torus_effectiveResistance_two_le`, `torus_effectiveResistance_three_le`,
    `torus_effectiveResistance_le`: explicit resistance bounds and the uniform $O(\log(m^2))$ bound
    for all $m \ge 2$.

## Source correspondence

Corresponds to `mainReg.tex`, Section `\label{sec:cycleandTorus}`
(proofs of `\label{cor:cycle-upper}` and `\label{cor:torus}`), establishing the cycle
edge-transitivity and $\gamma_2(\sqrt{2 R_{\mathrm{eff}}})$ upper bound and proving the $O(\log n)$
effective resistance bound on the 2D discrete torus $\mathbb{T}_m^2$ directly via its Fourier
eigenbasis rather than citing external resistance literature.

## Formalization Notes

None.
-/

public section

open Finset
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2607_00966

/-! ### 1. Cycle Graph Edge-Transitivity and Generic Chaining Bound -/

section CycleGraph

private def cycleShiftIso (k : ℕ) (a : Fin (k + 2)) :
    SimpleGraph.cycleGraph (k + 2) ≃g SimpleGraph.cycleGraph (k + 2) where
  toEquiv := Equiv.addRight a
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_addRight, SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

private lemma exists_cycle_shift_pair {k : ℕ} {a₁ b₁ a₂ b₂ : Fin (k + 2)}
    (h₁ : (SimpleGraph.cycleGraph (k + 2)).Adj a₁ b₁)
    (h₂ : (SimpleGraph.cycleGraph (k + 2)).Adj a₂ b₂) :
    ∃ c : Fin (k + 2), (a₁ + c = a₂ ∧ b₁ + c = b₂) ∨ (a₁ + c = b₂ ∧ b₁ + c = a₂) := by
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact ⟨b₂ - b₁, Or.inl ⟨by abel, by abel⟩⟩
  · exact ⟨a₂ - b₁, Or.inr ⟨by abel, by abel⟩⟩
  · exact ⟨b₂ - a₁, Or.inr ⟨by abel, by abel⟩⟩
  · exact ⟨a₂ - a₁, Or.inl ⟨by abel, by abel⟩⟩

private lemma isEdgeTransitive_cycleGraph_two_le {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.cycleGraph n).IsEdgeTransitive := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨c, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := exists_cycle_shift_pair h₁ h₂
  · refine ⟨cycleShiftIso k c, ?_⟩
    change s(u₁ + c, v₁ + c) = s(u₂, v₂)
    rw [hu, hv]
  · refine ⟨cycleShiftIso k c, ?_⟩
    change s(u₁ + c, v₁ + c) = s(u₂, v₂)
    rw [hu, hv, Sym2.eq_swap]

/-- For every `n ≥ 3`, the cycle graph `SimpleGraph.cycleGraph n` is edge-transitive. -/
theorem isEdgeTransitive_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsEdgeTransitive :=
  isEdgeTransitive_cycleGraph_two_le (by omega)

/-- Generic-chaining upper bound for the resistance metric `√(2 * R_eff)` on `cycleGraph n`
(`3 ≤ n`): `γ₂(Fin n, √(2 * R_eff)) ≤ 12 * √2 * √n`. -/
theorem gamma2_sqrt_effectiveResistance_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) :
    ProbabilityTheory.gamma2 Set.univ
        (fun u v : Fin n ↦ Real.sqrt (2 * (SimpleGraph.cycleGraph n).effectiveResistance 1 u v)) ≤
      12 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hconn : (SimpleGraph.cycleGraph (k + 1)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one
  have hmul :
      (fun u v : Fin (k + 1) ↦
          Real.sqrt (2 * (SimpleGraph.cycleGraph (k + 1)).effectiveResistance 1 u v)) =
        fun u v : Fin (k + 1) ↦
          Real.sqrt 2 * Real.sqrt ((SimpleGraph.cycleGraph (k + 1)).effectiveResistance 1 u v) := by
    ext u v
    exact Real.sqrt_mul zero_le_two _
  rw [hmul, ProbabilityTheory.gamma2_const_mul _ _ (Real.sqrt_nonneg 2)]
  have hle := SimpleGraph.gamma2_sqrt_effectiveResistance_le hconn
  rw [Fintype.card_fin] at hle
  calc
    Real.sqrt 2 *
        ProbabilityTheory.gamma2 Set.univ
          (fun u v : Fin (k + 1) ↦
            Real.sqrt ((SimpleGraph.cycleGraph (k + 1)).effectiveResistance 1 u v))
      ≤ Real.sqrt 2 * (12 * Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2)
    _ = 12 * Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by ring

end CycleGraph

/-! ### 2. The 2D Discrete Torus `torusGraph m` -/

section TorusGraph

/-- The two-dimensional discrete torus graph on `Fin 2 → Fin m`, defined as the 2-fold Cartesian
box power of `SimpleGraph.cycleGraph m`. -/
@[expose] def torusGraph (m : ℕ) : SimpleGraph (Fin 2 → Fin m) :=
  SimpleGraph.boxPower 2 (SimpleGraph.cycleGraph m)

/-- Definitional unfolding of `torusGraph`. -/
theorem torusGraph_def (m : ℕ) :
    torusGraph m = SimpleGraph.boxPower 2 (SimpleGraph.cycleGraph m) := rfl

/-- Adjacency characterization for `torusGraph m`. -/
@[simp, grind =]
theorem torusGraph_adj {m : ℕ} {x y : Fin 2 → Fin m} :
    (torusGraph m).Adj x y ↔
      ∃ i : Fin 2, (SimpleGraph.cycleGraph m).Adj (x i) (y i) ∧ ∀ j : Fin 2, j ≠ i → x j = y j :=
  Iff.rfl

/-- Decidable adjacency relation for `torusGraph m`. -/
instance instDecidableRelTorusGraphAdj (m : ℕ) : DecidableRel (torusGraph m).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.boxPower 2 (SimpleGraph.cycleGraph m)).Adj)

private def torusGraphIsoBoxProd (m : ℕ) :
    torusGraph m ≃g SimpleGraph.cycleGraph m □ SimpleGraph.cycleGraph m where
  toEquiv := finTwoArrowEquiv (Fin m)
  map_rel_iff' {x y} := by
    simp only [finTwoArrowEquiv_apply, SimpleGraph.boxProd_adj, torusGraph_adj,
      Fin.exists_fin_two, Fin.forall_fin_two]
    refine or_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_)
    · simp
    · simp

/-- For every `m ≥ 2`, the 2D discrete torus `torusGraph m` is connected. -/
theorem connected_torusGraph {m : ℕ} (hm : 2 ≤ m) : (torusGraph m).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [torusGraph_def]
  exact SimpleGraph.boxPower_connected SimpleGraph.connected_cycleGraph_add_one

/-- `torusGraph 2` is `2`-regular. -/
theorem isRegularOfDegree_torusGraph_two : (torusGraph 2).IsRegularOfDegree 2 := by
  intro x
  have hx : torusGraphIsoBoxProd 2 x = (x 0, x 1) := rfl
  have hd2 : ∀ u : Fin 2, (SimpleGraph.cycleGraph 2).degree u = 1 := by decide
  rw [← (torusGraphIsoBoxProd 2).degree_eq x, hx, SimpleGraph.degree_boxProd, hd2, hd2]

/-- For every `m ≥ 3`, `torusGraph m` is `4`-regular. -/
theorem isRegularOfDegree_torusGraph {m : ℕ} (hm : 3 ≤ m) :
    (torusGraph m).IsRegularOfDegree 4 := by
  intro x
  have hx : torusGraphIsoBoxProd m x = (x 0, x 1) := rfl
  rw [← (torusGraphIsoBoxProd m).degree_eq x, hx, SimpleGraph.degree_boxProd,
    SimpleGraph.isRegularOfDegree_cycleGraph hm (x 0),
    SimpleGraph.isRegularOfDegree_cycleGraph hm (x 1)]

private def torusShiftIso (k : ℕ) (a : Fin 2 → Fin (k + 2)) :
    torusGraph (k + 2) ≃g torusGraph (k + 2) where
  toFun x i := x i + a i
  invFun x i := x i - a i
  left_inv x := funext fun i ↦ add_sub_cancel_right (x i) (a i)
  right_inv x := funext fun i ↦ sub_add_cancel (x i) (a i)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, torusGraph_adj]
    refine exists_congr fun i ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
    · simp only [SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]
    · simp only [add_left_inj]

private def torusPermIso (m : ℕ) (τ : Equiv.Perm (Fin 2)) : torusGraph m ≃g torusGraph m where
  toFun x := x ∘ τ
  invFun x := x ∘ τ.symm
  left_inv x := funext fun i ↦ by simp
  right_inv x := funext fun i ↦ by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, torusGraph_adj, Function.comp_apply]
    constructor
    · rintro ⟨i, hadj, heq⟩
      exact ⟨τ i, hadj, fun j hj ↦ by
        simpa using heq (τ.symm j) (fun h ↦ hj (by rw [← h, τ.apply_symm_apply]))⟩
    · rintro ⟨i, hadj, heq⟩
      exact ⟨τ.symm i, by simpa using hadj, fun j hj ↦
        heq (τ j) (fun h ↦ hj (τ.injective (by simp [h])))⟩

/-- For every `m ≥ 2`, `torusGraph m` is edge-transitive. -/
theorem isEdgeTransitive_torusGraph {m : ℕ} (hm : 2 ≤ m) : (torusGraph m).IsEdgeTransitive := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨i₁, hadj₁, heq₁⟩ := torusGraph_adj.mp h₁
  obtain ⟨i₂, hadj₂, heq₂⟩ := torusGraph_adj.mp h₂
  let τ : Equiv.Perm (Fin 2) := Equiv.swap i₁ i₂
  let u₁' : Fin 2 → Fin (k + 2) := torusPermIso (k + 2) τ u₁
  let v₁' : Fin 2 → Fin (k + 2) := torusPermIso (k + 2) τ v₁
  have hadj₁' : (SimpleGraph.cycleGraph (k + 2)).Adj (u₁' i₂) (v₁' i₂) := by
    change (SimpleGraph.cycleGraph (k + 2)).Adj (u₁ (τ i₂)) (v₁ (τ i₂))
    simpa [τ] using hadj₁
  have heq₁' : ∀ j : Fin 2, j ≠ i₂ → u₁' j = v₁' j := fun j hj ↦ by
    change u₁ (τ j) = v₁ (τ j)
    exact heq₁ (τ j) fun h ↦ hj (by simpa [τ] using congrArg τ h)
  obtain ⟨c, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := exists_cycle_shift_pair hadj₁' hadj₂
  · let a : Fin 2 → Fin (k + 2) := fun j ↦ if j = i₂ then c else u₂ j - u₁' j
    refine ⟨(torusPermIso (k + 2) τ).trans (torusShiftIso k a), ?_⟩
    have hsu : (torusShiftIso k a) u₁' = u₂ := funext fun j ↦ by
      change u₁' j + a j = u₂ j
      by_cases hj : j = i₂
      · subst hj; simpa [a] using hu
      · simp only [a, hj, ↓reduceIte]; abel
    have hsv : (torusShiftIso k a) v₁' = v₂ := funext fun j ↦ by
      change v₁' j + a j = v₂ j
      by_cases hj : j = i₂
      · subst hj; simpa [a] using hv
      · simp only [a, hj, ↓reduceIte, ← heq₁' j hj, ← heq₂ j hj]; abel
    change s((torusShiftIso k a) u₁', (torusShiftIso k a) v₁') = s(u₂, v₂)
    rw [hsu, hsv]
  · let a : Fin 2 → Fin (k + 2) := fun j ↦ if j = i₂ then c else u₂ j - u₁' j
    refine ⟨(torusPermIso (k + 2) τ).trans (torusShiftIso k a), ?_⟩
    have hsu : (torusShiftIso k a) u₁' = v₂ := funext fun j ↦ by
      change u₁' j + a j = v₂ j
      by_cases hj : j = i₂
      · subst hj; simpa [a] using hu
      · simp only [a, hj, ↓reduceIte, ← heq₂ j hj]; abel
    have hsv : (torusShiftIso k a) v₁' = u₂ := funext fun j ↦ by
      change v₁' j + a j = u₂ j
      by_cases hj : j = i₂
      · subst hj; simpa [a] using hv
      · simp only [a, hj, ↓reduceIte, ← heq₁' j hj]; abel
    change s((torusShiftIso k a) u₁', (torusShiftIso k a) v₁') = s(u₂, v₂)
    rw [hsu, hsv, Sym2.eq_swap]

end TorusGraph

/-! ### 3. Torus Fourier Eigenbasis and Spectral Effective Resistance Bound -/

section TorusSpectrum

/-- Orthonormal Fourier eigenbasis of `EuclideanSpace ℝ (Fin 2 → Fin m)` obtained as the tensor
product of `SimpleGraph.cycleFourierBasis m` across the two torus coordinates. -/
noncomputable def torusFourierBasis (m : ℕ) [NeZero m] :
    OrthonormalBasis (Fin m × Fin m) ℝ (EuclideanSpace ℝ (Fin 2 → Fin m)) :=
  let v : Fin m × Fin m → EuclideanSpace ℝ (Fin 2 → Fin m) := fun p ↦
    WithLp.toLp 2 fun x : Fin 2 → Fin m ↦
      SimpleGraph.cycleFourierBasis m p.1 (x 0) * SimpleGraph.cycleFourierBasis m p.2 (x 1)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct]
    have hsum :
        (∑ x : Fin 2 → Fin m,
            SimpleGraph.cycleFourierBasis m q.1 (x 0) *
              SimpleGraph.cycleFourierBasis m q.2 (x 1) *
              (SimpleGraph.cycleFourierBasis m p.1 (x 0) *
                SimpleGraph.cycleFourierBasis m p.2 (x 1))) =
          (∑ a : Fin m,
              SimpleGraph.cycleFourierBasis m q.1 a * SimpleGraph.cycleFourierBasis m p.1 a) *
            (∑ b : Fin m,
              SimpleGraph.cycleFourierBasis m q.2 b * SimpleGraph.cycleFourierBasis m p.2 b) := by
      refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin m)) _
        (fun ab : Fin m × Fin m ↦
          SimpleGraph.cycleFourierBasis m q.1 ab.1 *
            SimpleGraph.cycleFourierBasis m q.2 ab.2 *
            (SimpleGraph.cycleFourierBasis m p.1 ab.1 *
              SimpleGraph.cycleFourierBasis m p.2 ab.2)) (fun _ ↦ rfl)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hdot : ∀ i j : Fin m,
        (∑ a : Fin m,
            SimpleGraph.cycleFourierBasis m i a * SimpleGraph.cycleFourierBasis m j a) =
          if i = j then 1 else 0 := fun i j ↦ by
      have hinner :
          ⟪SimpleGraph.cycleFourierBasis m j, SimpleGraph.cycleFourierBasis m i⟫_ℝ =
            ∑ a : Fin m,
              SimpleGraph.cycleFourierBasis m i a * SimpleGraph.cycleFourierBasis m j a := by
        rw [PiLp.inner_apply]
        simp [RCLike.inner_apply, conj_trivial]
      rw [← hinner, (SimpleGraph.cycleFourierBasis m).inner_eq_ite]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hsum, hdot q.1 p.1, hdot q.2 p.2]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [Prod.ext_iff, h1, h2, Ne.symm]
  OrthonormalBasis.mk hv_ortho
    (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      simp [Fintype.card_fin, sq])).ge

/-- Definitional vector expansion of `torusFourierBasis`. -/
theorem torusFourierBasis_def (m : ℕ) [NeZero m] (p : Fin m × Fin m) :
    torusFourierBasis m p = WithLp.toLp 2 fun x : Fin 2 → Fin m ↦
      SimpleGraph.cycleFourierBasis m p.1 (x 0) * SimpleGraph.cycleFourierBasis m p.2 (x 1) := by
  dsimp [torusFourierBasis]
  rw [OrthonormalBasis.coe_mk]

/-- Coordinate evaluation of `torusFourierBasis` at a torus vertex `x : Fin 2 → Fin m`. -/
@[simp, grind =]
theorem torusFourierBasis_apply (m : ℕ) [NeZero m] (p : Fin m × Fin m) (x : Fin 2 → Fin m) :
    torusFourierBasis m p x =
      SimpleGraph.cycleFourierBasis m p.1 (x 0) * SimpleGraph.cycleFourierBasis m p.2 (x 1) := by
  rw [torusFourierBasis_def]

/-- Laplacian eigenvalue of `torusGraph m` (`m ≥ 3`) associated to the Fourier index `p = (j, k)`.
-/
@[expose] noncomputable def torusEigenvalue (m : ℕ) (p : Fin m × Fin m) : ℝ :=
  (2 - 2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq m p.1 : ℝ) / (m : ℝ))) +
    (2 - 2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq m p.2 : ℝ) / (m : ℝ)))

/-- Definitional expansion of `torusEigenvalue`. -/
theorem torusEigenvalue_def (m : ℕ) (p : Fin m × Fin m) :
    torusEigenvalue m p =
      (2 - 2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq m p.1 : ℝ) / (m : ℝ))) +
        (2 - 2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq m p.2 : ℝ) / (m : ℝ))) :=
  rfl

/-- Evaluation of `torusEigenvalue` at `(j, k)`. -/
@[simp, grind =]
theorem torusEigenvalue_apply (m : ℕ) (j k : Fin m) :
    torusEigenvalue m (j, k) =
      (2 - 2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq m j : ℝ) / (m : ℝ))) +
        (2 - 2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq m k : ℝ) / (m : ℝ))) :=
  rfl

/-- Sine-squared representation of `torusEigenvalue`:
`4 * sin²(π f_j / m) + 4 * sin²(π f_k / m)`. -/
theorem torusEigenvalue_eq_sin_sq (m : ℕ) (j k : Fin m) :
    torusEigenvalue m (j, k) =
      4 * (Real.sin (Real.pi * (SimpleGraph.cycleFourierFreq m j : ℝ) / (m : ℝ))) ^ 2 +
        4 * (Real.sin (Real.pi * (SimpleGraph.cycleFourierFreq m k : ℝ) / (m : ℝ))) ^ 2 := by
  have hmul : ∀ x : ℝ, 2 * (Real.pi * x / (m : ℝ)) = 2 * Real.pi * x / (m : ℝ) := fun _ ↦ by ring
  rw [torusEigenvalue_apply, Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub, hmul, hmul]
  ring

private lemma adjMatrix_mulVec_cycleFourierBasis {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (SimpleGraph.cycleGraph m).adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis m i) =
      (2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq m i : ℝ) / (m : ℝ))) •
        ⇑(SimpleGraph.cycleFourierBasis m i) := by
  let sc : ℝ :=
    if i.val = 0 ∨ 2 * i.val = m then 1 / Real.sqrt (m : ℝ) else Real.sqrt (2 / (m : ℝ))
  have hcoe : (⇑(SimpleGraph.cycleFourierBasis m i) : Fin m → ℝ) =
      sc • ⇑(SimpleGraph.cycleFourierVec m i) := by
    ext v
    rw [SimpleGraph.cycleFourierBasis_apply]
    rfl
  rw [hcoe, Matrix.mulVec_smul, SimpleGraph.adjMatrix_mulVec_cycleFourierVec hm i, smul_comm]

private lemma adjMatrix_mulVec_torusGraph_prod {m : ℕ} (f g : Fin m → ℝ) (x : Fin 2 → Fin m) :
    ((torusGraph m).adjMatrix ℝ *ᵥ fun y ↦ f (y 0) * g (y 1)) x =
      ((SimpleGraph.cycleGraph m).adjMatrix ℝ *ᵥ f) (x 0) * g (x 1) +
        f (x 0) * ((SimpleGraph.cycleGraph m).adjMatrix ℝ *ᵥ g) (x 1) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin m)) _
    (fun ab : Fin m × Fin m ↦
      (torusGraph m).adjMatrix ℝ x ![ab.1, ab.2] * (f ab.1 * g ab.2))
    (fun y ↦ by simp [finTwoArrowEquiv_apply])).trans ?_
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a b : Fin m,
      (torusGraph m).adjMatrix ℝ x ![a, b] =
        (if (SimpleGraph.cycleGraph m).Adj (x 0) a ∧ b = x 1 then (1 : ℝ) else 0) +
          (if (SimpleGraph.cycleGraph m).Adj (x 1) b ∧ a = x 0 then (1 : ℝ) else 0) :=
    fun a b ↦ by
      have hadj_iff : (torusGraph m).Adj x ![a, b] ↔
          ((SimpleGraph.cycleGraph m).Adj (x 0) a ∧ b = x 1) ∨
            ((SimpleGraph.cycleGraph m).Adj (x 1) b ∧ a = x 0) := by
        simp [torusGraph_adj, Fin.exists_fin_two, Fin.forall_fin_two, eq_comm]
      rw [SimpleGraph.adjMatrix_apply]
      simp only [hadj_iff]
      by_cases h1 : (SimpleGraph.cycleGraph m).Adj (x 0) a ∧ b = x 1
      · simp [h1]
      · by_cases h2 : (SimpleGraph.cycleGraph m).Adj (x 1) b ∧ a = x 0
        · simp [h2]
        · simp [h1, h2]
  simp_rw [hsplit, add_mul, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun a b ↦
      (if (SimpleGraph.cycleGraph m).Adj (x 1) b ∧ a = x 0 then (1 : ℝ) else 0) * (f a * g b))]
  have hs1 :
      (∑ a : Fin m, ∑ b : Fin m,
          (if (SimpleGraph.cycleGraph m).Adj (x 0) a ∧ b = x 1 then (1 : ℝ) else 0) *
            (f a * g b)) =
        ((SimpleGraph.cycleGraph m).adjMatrix ℝ *ᵥ f) (x 0) * g (x 1) := by
    have hinner : ∀ a : Fin m,
        (∑ b : Fin m,
            (if (SimpleGraph.cycleGraph m).Adj (x 0) a ∧ b = x 1 then (1 : ℝ) else 0) *
              (f a * g b)) =
          ((SimpleGraph.cycleGraph m).adjMatrix ℝ (x 0) a * f a) * g (x 1) := fun a ↦ by
      by_cases ha : (SimpleGraph.cycleGraph m).Adj (x 0) a
      · simp [ha, SimpleGraph.adjMatrix_apply]
      · simp [ha, SimpleGraph.adjMatrix_apply]
    simp_rw [hinner, ← Finset.sum_mul, Matrix.mulVec, dotProduct]
  have hs2 :
      (∑ b : Fin m, ∑ a : Fin m,
          (if (SimpleGraph.cycleGraph m).Adj (x 1) b ∧ a = x 0 then (1 : ℝ) else 0) *
            (f a * g b)) =
        f (x 0) * ((SimpleGraph.cycleGraph m).adjMatrix ℝ *ᵥ g) (x 1) := by
    have hinner : ∀ b : Fin m,
        (∑ a : Fin m,
            (if (SimpleGraph.cycleGraph m).Adj (x 1) b ∧ a = x 0 then (1 : ℝ) else 0) *
              (f a * g b)) =
          f (x 0) * ((SimpleGraph.cycleGraph m).adjMatrix ℝ (x 1) b * g b) := fun b ↦ by
      by_cases hb : (SimpleGraph.cycleGraph m).Adj (x 1) b
      · simp [hb, SimpleGraph.adjMatrix_apply, mul_left_comm]
      · simp [hb, SimpleGraph.adjMatrix_apply]
    simp_rw [hinner, ← Finset.mul_sum, Matrix.mulVec, dotProduct]
  rw [hs1, hs2]

private lemma resistorNetwork_one_laplacianMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  ext i j
  rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply, SimpleGraph.lapMatrix,
    Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq,
      SimpleGraph.adjMatrix_apply, G.loopless.irrefl, sub_zero, SimpleGraph.degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : G.Adj i k <;> simp [h]
  · simp only [hij, ↓reduceIte, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hij,
      SimpleGraph.adjMatrix_apply, zero_sub]
    by_cases h : G.Adj i j <;> simp [h]

/-- Eigenvector equation of `torusFourierBasis` for `(torusGraph m).lapMatrix ℝ` (`m ≥ 3`). -/
theorem lapMatrix_mulVec_torusFourierBasis {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (p : Fin m × Fin m) :
    (torusGraph m).lapMatrix ℝ *ᵥ ⇑(torusFourierBasis m p) =
      torusEigenvalue m p • ⇑(torusFourierBasis m p) := by
  ext x
  have hvec : (⇑(torusFourierBasis m p) : (Fin 2 → Fin m) → ℝ) = fun y ↦
      SimpleGraph.cycleFourierBasis m p.1 (y 0) * SimpleGraph.cycleFourierBasis m p.2 (y 1) :=
    funext fun y ↦ torusFourierBasis_apply m p y
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    (isRegularOfDegree_torusGraph hm).degMatrix_eq ℝ, Matrix.natCast_mulVec, hvec,
    adjMatrix_mulVec_torusGraph_prod, adjMatrix_mulVec_cycleFourierBasis hm p.1,
    adjMatrix_mulVec_cycleFourierBasis hm p.2]
  simp only [Pi.smul_apply, smul_eq_mul, torusEigenvalue_def, Nat.cast_ofNat]
  ring

/-- Eigenvector equation of `torusFourierBasis` for
`((torusGraph m).resistorNetwork 1).laplacianMatrix` (`m ≥ 3`). -/
theorem resistorNetwork_laplacianMatrix_mulVec_torusFourierBasis {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (p : Fin m × Fin m) :
    ((torusGraph m).resistorNetwork 1).laplacianMatrix *ᵥ ⇑(torusFourierBasis m p) =
      torusEigenvalue m p • ⇑(torusFourierBasis m p) := by
  rw [resistorNetwork_one_laplacianMatrix_eq]
  exact lapMatrix_mulVec_torusFourierBasis hm p

private lemma abs_cycleFourierBasis_le {m : ℕ} [NeZero m] (i u : Fin m) :
    |SimpleGraph.cycleFourierBasis m i u| ≤ Real.sqrt (2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [SimpleGraph.cycleFourierBasis_apply, PiLp.smul_apply, smul_eq_mul, abs_mul]
  have hvec : |SimpleGraph.cycleFourierVec m i u| ≤ 1 := by
    rw [SimpleGraph.cycleFourierVec_apply]
    split_ifs
    · rw [SimpleGraph.cycleCosVec_apply]
      exact Real.abs_cos_le_one _
    · rw [SimpleGraph.cycleSinVec_apply]
      exact Real.abs_sin_le_one _
  have hsc :
      |if i.val = 0 ∨ 2 * i.val = m then 1 / Real.sqrt (m : ℝ) else Real.sqrt (2 / (m : ℝ))| ≤
        Real.sqrt (2 / (m : ℝ)) := by
    split_ifs
    · rw [abs_of_nonneg (by positivity), one_div, ← Real.sqrt_inv (m : ℝ), ← one_div]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right one_le_two hm_pos.le)
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    |if i.val = 0 ∨ 2 * i.val = m then 1 / Real.sqrt (m : ℝ) else Real.sqrt (2 / (m : ℝ))| *
        |SimpleGraph.cycleFourierVec m i u|
      ≤ Real.sqrt (2 / (m : ℝ)) * 1 :=
        mul_le_mul hsc hvec (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 / (m : ℝ)) := mul_one _

private lemma sq_sub_torusFourierBasis_le {m : ℕ} [NeZero m] (p : Fin m × Fin m)
    (s t : Fin 2 → Fin m) :
    (torusFourierBasis m p s - torusFourierBasis m p t) ^ 2 ≤ 16 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hpt : ∀ x : Fin 2 → Fin m, |torusFourierBasis m p x| ≤ 2 / (m : ℝ) := fun x ↦ by
    rw [torusFourierBasis_apply, abs_mul]
    calc
      |SimpleGraph.cycleFourierBasis m p.1 (x 0)| * |SimpleGraph.cycleFourierBasis m p.2 (x 1)|
        ≤ Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ)) :=
          mul_le_mul (abs_cycleFourierBasis_le p.1 (x 0)) (abs_cycleFourierBasis_le p.2 (x 1))
            (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 / (m : ℝ) := Real.mul_self_sqrt (by positivity)
  have hdiff : |torusFourierBasis m p s - torusFourierBasis m p t| ≤ 4 / (m : ℝ) := by
    calc
      |torusFourierBasis m p s - torusFourierBasis m p t|
        ≤ |torusFourierBasis m p s| + |torusFourierBasis m p t| := abs_sub _ _
      _ ≤ 2 / (m : ℝ) + 2 / (m : ℝ) := add_le_add (hpt s) (hpt t)
      _ = 4 / (m : ℝ) := by ring
  calc
    (torusFourierBasis m p s - torusFourierBasis m p t) ^ 2
      = |torusFourierBasis m p s - torusFourierBasis m p t| ^ 2 := (sq_abs _).symm
    _ ≤ (4 / (m : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    _ = 16 / (m : ℝ) ^ 2 := by ring

private lemma torusEigenvalue_lower_bound {m : ℕ} [NeZero m] (j k : Fin m) :
    (16 / (m : ℝ) ^ 2) *
        ((SimpleGraph.cycleFourierFreq m j : ℝ) ^ 2 +
          (SimpleGraph.cycleFourierFreq m k : ℝ) ^ 2) ≤
      torusEigenvalue m (j, k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hcomp : ∀ i : Fin m,
      (16 / (m : ℝ) ^ 2) * (SimpleGraph.cycleFourierFreq m i : ℝ) ^ 2 ≤
        4 * (Real.sin (Real.pi * (SimpleGraph.cycleFourierFreq m i : ℝ) / (m : ℝ))) ^ 2 :=
    fun i ↦ by
      let f : ℝ := (SimpleGraph.cycleFourierFreq m i : ℝ)
      have hf2 : 2 * f ≤ (m : ℝ) := by
        dsimp only [f]
        exact_mod_cast SimpleGraph.two_mul_cycleFourierFreq_le i
      have hx0 : 0 ≤ Real.pi * f / (m : ℝ) := by positivity
      have hxpi : Real.pi * f / (m : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hm_pos zero_lt_two]
        nlinarith [Real.pi_pos]
      have hsin := Real.mul_le_sin hx0 hxpi
      have hlin : 2 / Real.pi * (Real.pi * f / (m : ℝ)) = 2 * f / (m : ℝ) := by
        field_simp [Real.pi_ne_zero]
      rw [hlin] at hsin
      have hsq : (2 * f / (m : ℝ)) ^ 2 ≤
          (Real.sin (Real.pi * f / (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin 2
      calc
        (16 / (m : ℝ) ^ 2) * f ^ 2 = 4 * (2 * f / (m : ℝ)) ^ 2 := by ring
        _ ≤ 4 * (Real.sin (Real.pi * f / (m : ℝ))) ^ 2 := by linarith
  rw [torusEigenvalue_eq_sin_sq]
  linarith [hcomp j, hcomp k]

private lemma cycleFourierFreq_eq_zero_iff {m : ℕ} [NeZero m] (i : Fin m) :
    SimpleGraph.cycleFourierFreq m i = 0 ↔ i = 0 := by
  rw [SimpleGraph.cycleFourierFreq_apply]
  have hilt := i.isLt
  by_cases hi : 2 * i.val ≤ m
  · simp only [hi, ↓reduceIte]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ by simp [h]⟩
  · simp only [hi, ↓reduceIte, Fin.ext_iff, Fin.val_zero]
    omega

private lemma torusFourierBasis_zero_zero_sub {m : ℕ} [NeZero m] (s t : Fin 2 → Fin m) :
    torusFourierBasis m (0, 0) s - torusFourierBasis m (0, 0) t = 0 := by
  have hm_pos : 0 < m := NeZero.pos m
  have h0 : (0 : Fin m) = ⟨0, hm_pos⟩ := rfl
  have hconst : ∀ x : Fin m,
      SimpleGraph.cycleFourierBasis m (0 : Fin m) x = 1 / Real.sqrt (m : ℝ) := fun x ↦ by
    rw [SimpleGraph.cycleFourierBasis_apply]
    simp only [true_or, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, h0,
      SimpleGraph.cycleFourierVec_zero hm_pos, mul_one]
  simp only [torusFourierBasis_apply]
  simp_rw [hconst]
  ring

private lemma inv_torusEigenvalue_mul_sq_le {m : ℕ} [NeZero m] {p : Fin m × Fin m}
    (hp : p ≠ (0, 0)) (s t : Fin 2 → Fin m) :
    (torusEigenvalue m p)⁻¹ * (torusFourierBasis m p s - torusFourierBasis m p t) ^ 2 ≤
      ((SimpleGraph.cycleFourierFreq m p.1 : ℝ) ^ 2 +
        (SimpleGraph.cycleFourierFreq m p.2 : ℝ) ^ 2)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let f1 : ℝ := (SimpleGraph.cycleFourierFreq m p.1 : ℝ)
  let f2 : ℝ := (SimpleGraph.cycleFourierFreq m p.2 : ℝ)
  have hfreq_pos : 0 < f1 ^ 2 + f2 ^ 2 := by
    have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hp (Prod.ext hboth.1 hboth.2)
    rcases hne with h1 | h2
    · have hf1 : 1 ≤ SimpleGraph.cycleFourierFreq m p.1 :=
        Nat.pos_of_ne_zero (fun h ↦ h1 ((cycleFourierFreq_eq_zero_iff p.1).mp h))
      have h1r : (1 : ℝ) ≤ f1 := by
        dsimp only [f1]
        exact_mod_cast hf1
      nlinarith [sq_nonneg f2]
    · have hf2 : 1 ≤ SimpleGraph.cycleFourierFreq m p.2 :=
        Nat.pos_of_ne_zero (fun h ↦ h2 ((cycleFourierFreq_eq_zero_iff p.2).mp h))
      have h2r : (1 : ℝ) ≤ f2 := by
        dsimp only [f2]
        exact_mod_cast hf2
      nlinarith [sq_nonneg f1]
  have hlb := torusEigenvalue_lower_bound p.1 p.2
  change (16 / (m : ℝ) ^ 2) * (f1 ^ 2 + f2 ^ 2) ≤ torusEigenvalue m p at hlb
  have hlb_pos : 0 < (16 / (m : ℝ) ^ 2) * (f1 ^ 2 + f2 ^ 2) := by positivity
  have hinv_le : (torusEigenvalue m p)⁻¹ ≤
      ((m : ℝ) ^ 2 / 16) * (f1 ^ 2 + f2 ^ 2)⁻¹ := by
    calc
      (torusEigenvalue m p)⁻¹
        ≤ ((16 / (m : ℝ) ^ 2) * (f1 ^ 2 + f2 ^ 2))⁻¹ := inv_anti₀ hlb_pos hlb
      _ = ((m : ℝ) ^ 2 / 16) * (f1 ^ 2 + f2 ^ 2)⁻¹ := by
          field_simp [hm_ne, hfreq_pos.ne']
  have hnum_le := sq_sub_torusFourierBasis_le p s t
  calc
    (torusEigenvalue m p)⁻¹ * (torusFourierBasis m p s - torusFourierBasis m p t) ^ 2
      ≤ (((m : ℝ) ^ 2 / 16) * (f1 ^ 2 + f2 ^ 2)⁻¹) * (16 / (m : ℝ) ^ 2) :=
        mul_le_mul hinv_le hnum_le (sq_nonneg _) (by positivity)
    _ = (f1 ^ 2 + f2 ^ 2)⁻¹ := by field_simp [hm_ne]

private lemma sum_inv_freq_sq_le {m : ℕ} [NeZero m] :
    ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).erase (0, 0),
        ((SimpleGraph.cycleFourierFreq m p.1 : ℝ) ^ 2 +
          (SimpleGraph.cycleFourierFreq m p.2 : ℝ) ^ 2)⁻¹ ≤
      16 * (1 + Real.log (m : ℝ)) := by
  let enc : Fin m → Bool × ℕ := fun i ↦
    (decide (2 * i.val ≤ m), SimpleGraph.cycleFourierFreq m i)
  have henc_inj : Function.Injective enc := fun i₁ i₂ h ↦ by
    have hb : decide (2 * i₁.val ≤ m) = decide (2 * i₂.val ≤ m) := congrArg Prod.fst h
    have hf : SimpleGraph.cycleFourierFreq m i₁ = SimpleGraph.cycleFourierFreq m i₂ :=
      congrArg Prod.snd h
    by_cases h1 : 2 * i₁.val ≤ m
    · have h2 : 2 * i₂.val ≤ m := of_decide_eq_true (hb ▸ decide_eq_true h1)
      simp only [SimpleGraph.cycleFourierFreq_apply, h1, h2, ↓reduceIte] at hf
      exact Fin.ext hf
    · have h2 : ¬ 2 * i₂.val ≤ m := fun ht ↦ h1 (of_decide_eq_true (hb.symm ▸ decide_eq_true ht))
      simp only [SimpleGraph.cycleFourierFreq_apply, h1, h2, ↓reduceIte] at hf
      have hi₁ := i₁.isLt
      have hi₂ := i₂.isLt
      exact Fin.ext (by omega)
  let Φ : Fin m × Fin m → (Bool × Bool) × Σ _ : ℕ, ℕ := fun p ↦
    ((decide (2 * p.1.val ≤ m), decide (2 * p.2.val ≤ m)),
      ⟨SimpleGraph.cycleFourierFreq m p.1 + SimpleGraph.cycleFourierFreq m p.2,
        SimpleGraph.cycleFourierFreq m p.1⟩)
  have hΦ_inj : Function.Injective Φ := fun p q hpq ↦ by
    have hbb : (Φ p).1 = (Φ q).1 := congrArg Prod.fst hpq
    have hsig : (Φ p).2 = (Φ q).2 := congrArg Prod.snd hpq
    have hr : (Φ p).2.1 = (Φ q).2.1 := congrArg Sigma.fst hsig
    have hfst : (Φ p).2.2 = (Φ q).2.2 := by
      have heq := congrArg Sigma.snd hsig
      simpa using heq
    dsimp only [Φ] at hr hfst hbb
    have hb1 : decide (2 * p.1.val ≤ m) = decide (2 * q.1.val ≤ m) := congrArg Prod.fst hbb
    have hb2 : decide (2 * p.2.val ≤ m) = decide (2 * q.2.val ≤ m) := congrArg Prod.snd hbb
    have hsnd : SimpleGraph.cycleFourierFreq m p.2 = SimpleGraph.cycleFourierFreq m q.2 := by
      omega
    have hp1 : p.1 = q.1 := henc_inj <| by
      dsimp only [enc]
      exact Prod.ext hb1 hfst
    have hp2 : p.2 = q.2 := henc_inj <| by
      dsimp only [enc]
      exact Prod.ext hb2 hsnd
    exact Prod.ext hp1 hp2
  let F : ((Bool × Bool) × Σ _ : ℕ, ℕ) → ℝ := fun q ↦
    ((q.2.2 : ℝ) ^ 2 + ((q.2.1 - q.2.2 : ℕ) : ℝ) ^ 2)⁻¹
  have hF_eval : ∀ p : Fin m × Fin m,
      F (Φ p) =
        ((SimpleGraph.cycleFourierFreq m p.1 : ℝ) ^ 2 +
          (SimpleGraph.cycleFourierFreq m p.2 : ℝ) ^ 2)⁻¹ := fun p ↦ by
    dsimp only [F, Φ]
    rw [Nat.add_sub_cancel_left]
  let S : Finset ((Bool × Bool) × Σ _ : ℕ, ℕ) :=
    (Finset.univ : Finset (Bool × Bool)) ×ˢ
      ((Finset.Icc 1 m).sigma fun r ↦ Finset.range (r + 1))
  have hsub :
      ((Finset.univ : Finset (Fin m × Fin m)).erase (0, 0)).image Φ ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
    have h1 : 1 ≤ SimpleGraph.cycleFourierFreq m p.1 + SimpleGraph.cycleFourierFreq m p.2 := by
      by_contra hlt
      have hz1 : SimpleGraph.cycleFourierFreq m p.1 = 0 := by omega
      have hz2 : SimpleGraph.cycleFourierFreq m p.2 = 0 := by omega
      exact hp0 (Prod.ext ((cycleFourierFreq_eq_zero_iff p.1).mp hz1)
        ((cycleFourierFreq_eq_zero_iff p.2).mp hz2))
    have h2 : SimpleGraph.cycleFourierFreq m p.1 + SimpleGraph.cycleFourierFreq m p.2 ≤ m := by
      have hf1 := SimpleGraph.two_mul_cycleFourierFreq_le p.1
      have hf2 := SimpleGraph.two_mul_cycleFourierFreq_le p.2
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_range.mpr (by dsimp only [Φ]; omega)⟩⟩
  have hrewrite :
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).erase (0, 0),
          ((SimpleGraph.cycleFourierFreq m p.1 : ℝ) ^ 2 +
            (SimpleGraph.cycleFourierFreq m p.2 : ℝ) ^ 2)⁻¹) =
        ∑ q ∈ ((Finset.univ : Finset (Fin m × Fin m)).erase (0, 0)).image Φ, F q := by
    rw [Finset.sum_image (fun p _ q _ h ↦ hΦ_inj h)]
    exact Finset.sum_congr rfl fun p _ ↦ (hF_eval p).symm
  have hle_S :
      (∑ q ∈ ((Finset.univ : Finset (Fin m × Fin m)).erase (0, 0)).image Φ, F q) ≤
        ∑ q ∈ S, F q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ by
      dsimp only [F]
      positivity
  have hS_eq :
      ∑ q ∈ S, F q =
        4 * ∑ r ∈ Finset.Icc 1 m, ∑ a ∈ Finset.range (r + 1),
          ((a : ℝ) ^ 2 + ((r - a : ℕ) : ℝ) ^ 2)⁻¹ := by
    dsimp only [S, F]
    rw [Finset.sum_product]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_sigma _ _ _]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul]
    norm_num
  have hinner : ∀ r ∈ Finset.Icc 1 m,
      ∑ a ∈ Finset.range (r + 1), ((a : ℝ) ^ 2 + ((r - a : ℕ) : ℝ) ^ 2)⁻¹ ≤ 4 / (r : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hterm : ∀ a ∈ Finset.range (r + 1),
        ((a : ℝ) ^ 2 + ((r - a : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / (r : ℝ) ^ 2 := fun a ha ↦ by
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hcast : ((r - a : ℕ) : ℝ) = (r : ℝ) - (a : ℝ) := by
        rw [Nat.cast_sub har]
      rw [hcast]
      have hsq : (r : ℝ) ^ 2 / 2 ≤ (a : ℝ) ^ 2 + ((r : ℝ) - (a : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (2 * (a : ℝ) - (r : ℝ))]
      have hpos : 0 < (a : ℝ) ^ 2 + ((r : ℝ) - (a : ℝ)) ^ 2 := by
        have hr2_pos : 0 < (r : ℝ) ^ 2 / 2 := by positivity
        linarith
      rw [← one_div, div_le_div_iff₀ hpos (by positivity)]
      linarith
    have hsum_le :
        ∑ a ∈ Finset.range (r + 1), ((a : ℝ) ^ 2 + ((r - a : ℕ) : ℝ) ^ 2)⁻¹ ≤
          ((r + 1 : ℕ) : ℝ) * (2 / (r : ℝ) ^ 2) := by
      calc
        ∑ a ∈ Finset.range (r + 1), ((a : ℝ) ^ 2 + ((r - a : ℕ) : ℝ) ^ 2)⁻¹
          ≤ ∑ _a ∈ Finset.range (r + 1), (2 / (r : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = ((r + 1 : ℕ) : ℝ) * (2 / (r : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hr_two : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (by omega : r + 1 ≤ 2 * r)
    calc
      ∑ a ∈ Finset.range (r + 1), ((a : ℝ) ^ 2 + ((r - a : ℕ) : ℝ) ^ 2)⁻¹
        ≤ ((r + 1 : ℕ) : ℝ) * (2 / (r : ℝ) ^ 2) := hsum_le
      _ ≤ (2 * (r : ℝ)) * (2 / (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hr_two (by positivity)
      _ = 4 / (r : ℝ) := by field_simp [hr_pos.ne']; norm_num
  have hharm : (∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹) ≤ 1 + Real.log (m : ℝ) := by
    have heq : (∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹) = (harmonic m : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp [Rat.cast_inv, Rat.cast_natCast]
    rw [heq]
    exact harmonic_le_one_add_log m
  calc
    ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).erase (0, 0),
        ((SimpleGraph.cycleFourierFreq m p.1 : ℝ) ^ 2 +
          (SimpleGraph.cycleFourierFreq m p.2 : ℝ) ^ 2)⁻¹
      = ∑ q ∈ ((Finset.univ : Finset (Fin m × Fin m)).erase (0, 0)).image Φ, F q := hrewrite
    _ ≤ ∑ q ∈ S, F q := hle_S
    _ = 4 * ∑ r ∈ Finset.Icc 1 m, ∑ a ∈ Finset.range (r + 1),
          ((a : ℝ) ^ 2 + ((r - a : ℕ) : ℝ) ^ 2)⁻¹ := hS_eq
    _ ≤ 4 * ∑ r ∈ Finset.Icc 1 m, (4 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by norm_num)
    _ = 16 * ∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹ := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]; ring
    _ ≤ 16 * (1 + Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hharm (by norm_num)

/-- Uniform effective-resistance bound on `torusGraph 2`: `R_eff(1; s, t) ≤ 2`. -/
theorem torus_effectiveResistance_two_le (s t : Fin 2 → Fin 2) :
    (torusGraph 2).effectiveResistance 1 s t ≤ 2 := by
  have hconn := connected_torusGraph (m := 2) (by norm_num)
  have hle_dist := SimpleGraph.effectiveResistance_le_dist (hconn.preconnected s t)
  let z : Fin 2 → Fin 2 := ![t 0, s 1]
  have hdist_le : (torusGraph 2).dist s t ≤ 2 := by
    have hd1 : (torusGraph 2).dist s z ≤ 1 := by
      by_cases h0 : s 0 = t 0
      · have heq : s = z := funext fun i ↦ by fin_cases i <;> simp [z, h0]
        simp [heq]
      · have hadj : (torusGraph 2).Adj s z := by
          rw [torusGraph_adj]
          refine ⟨0, ?_, fun j hj ↦ ?_⟩
          · rw [SimpleGraph.cycleGraph_two_eq_top]
            exact h0
          · fin_cases j
            · exact absurd rfl hj
            · rfl
        exact SimpleGraph.dist_le hadj.toWalk
    have hd2 : (torusGraph 2).dist z t ≤ 1 := by
      by_cases h1 : s 1 = t 1
      · have heq : z = t := funext fun i ↦ by fin_cases i <;> simp [z, h1]
        simp [heq]
      · have hadj : (torusGraph 2).Adj z t := by
          rw [torusGraph_adj]
          refine ⟨1, ?_, fun j hj ↦ ?_⟩
          · rw [SimpleGraph.cycleGraph_two_eq_top]
            exact h1
          · fin_cases j
            · rfl
            · exact absurd rfl hj
        exact SimpleGraph.dist_le hadj.toWalk
    exact (hconn.dist_triangle (u := s) (v := z) (w := t)).trans (by omega)
  have hdist_real : ((torusGraph 2).dist s t : ℝ) ≤ 2 := by exact_mod_cast hdist_le
  exact hle_dist.trans hdist_real

/-- Spectral effective-resistance upper bound on `torusGraph m` for `3 ≤ m`:
`R_eff(1; s, t) ≤ 16 * (1 + Real.log m)`. -/
theorem torus_effectiveResistance_three_le {m : ℕ} (hm : 3 ≤ m) (s t : Fin 2 → Fin m) :
    (torusGraph m).effectiveResistance 1 s t ≤ 16 * (1 + Real.log (m : ℝ)) := by
  have : NeZero m := ⟨by omega⟩
  have hconn := connected_torusGraph (by omega : 2 ≤ m)
  have hreach : ((torusGraph m).resistorNetwork 1).supportGraph.Reachable s t := by
    rw [SimpleGraph.resistorNetwork_supportGraph_of_pos _ one_pos]
    exact hconn.preconnected s t
  rw [SimpleGraph.effectiveResistance_def,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_orthonormalBasis
      ((torusGraph m).resistorNetwork 1) (torusFourierBasis m) (torusEigenvalue m)
      (resistorNetwork_laplacianMatrix_mulVec_torusFourierBasis hm) hreach]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0, 0)),
    torusFourierBasis_zero_zero_sub, zero_pow two_ne_zero, mul_zero, zero_add]
  have hterm :
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).erase (0, 0),
          (torusEigenvalue m p)⁻¹ * (torusFourierBasis m p s - torusFourierBasis m p t) ^ 2) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).erase (0, 0),
          ((SimpleGraph.cycleFourierFreq m p.1 : ℝ) ^ 2 +
            (SimpleGraph.cycleFourierFreq m p.2 : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum fun p hp ↦
      inv_torusEigenvalue_mul_sq_le (Finset.mem_erase.mp hp).1 s t
  exact hterm.trans sum_inv_freq_sq_le

/-- **Torus resistance upper bound.** There exists a universal constant `C > 0` such that for
every `m ≥ 2` and all vertices `s, t` of `torusGraph m`,
`(torusGraph m).effectiveResistance 1 s t ≤ C * Real.log (m ^ 2)`. -/
theorem torus_effectiveResistance_le :
    ∃ C > 0, ∀ m ≥ 2, ∀ s t : Fin 2 → Fin m,
      (torusGraph m).effectiveResistance 1 s t ≤ C * Real.log ((m : ℝ) ^ 2) := by
  refine ⟨24, by norm_num, fun m hm s t ↦ ?_⟩
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log zero_lt_two hm_ge2
  have hlog_sq : Real.log ((m : ℝ) ^ 2) = 2 * Real.log (m : ℝ) := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have h1_le_sq : (1 : ℝ) ≤ Real.log ((m : ℝ) ^ 2) := by
    rw [hlog_sq]
    linarith
  rcases eq_or_lt_of_le hm with rfl | hm3
  · exact (torus_effectiveResistance_two_le s t).trans (by linarith)
  · have h3 : 3 ≤ m := hm3
    calc
      (torusGraph m).effectiveResistance 1 s t
        ≤ 16 * (1 + Real.log (m : ℝ)) := torus_effectiveResistance_three_le h3 s t
      _ = 16 * 1 + 8 * (2 * Real.log (m : ℝ)) := by ring
      _ ≤ 16 * Real.log ((m : ℝ) ^ 2) + 8 * Real.log ((m : ℝ) ^ 2) := by
          rw [← hlog_sq]
          linarith
      _ = 24 * Real.log ((m : ℝ) ^ 2) := by ring

end TorusSpectrum

end Papers.arxiv_2607_00966

end
