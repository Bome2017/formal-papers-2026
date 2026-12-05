module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tue Do and Daniel Alabi, "Diffusion Sensitivity Geometry and Strong Duality for Optimal
Privacy-Utility Tradeoffs", arXiv:2610.28991 (v1), https://arxiv.org/abs/2610.28991. Original
paper copyright (c) 2026 Tue Do and Daniel Alabi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2610_28991.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Diffusion Sensitivity Geometry and Two-Record Reduction

This module formalizes Section 3 (`\label{sec:sensitivity}`) of
*Diffusion Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs*
(`arXiv:2610.28991v1`):

1. **Exact record deletion identities, diameter bound, and query Jacobian**:
   - Convex recursion `posteriorMean_cons` and exact deletion formulas
     `deletionShift_eq_responsibility_smul_sub_erase` and
     `deletionShift_eq_div_one_sub_smul_sub` (`\label{eq:delete}`), plus indexed dataset forms.
   - Bounded-domain diameter bound `norm_deletionShift_le` (`\label{eq:deletebound}`).
   - Query Jacobian matrix `posteriorJacobian`, positive semidefiniteness
     `posteriorJacobian_posSemidef`, and Fréchet derivative `hasFDerivAt_posteriorMeanVec`
     (`\label{eq:jacobian}`).
2. **Replacement-to-add/remove triangle inequality**:
   - Exact decomposition `replacement_sub_eq_add_deletionShifts` via the augmented multiset
     $V = (u, a, b)$ and Mahalanobis squared bound `replacementSensitivitySet_mahalanobis_le`
     showing $\rho_{\mathrm{rep}} \le 4 \rho_{\mathrm{ar}}$ (`\label{eq:triangle-mahalanobis}`).
3. **Convex-hull supremum lemma, Two-Record Reduction, finite $m(m-1)$ reduction, and uniform
   query corollary**:
   - Lemma 1 (`\label{lem:convex-hull-sup}`): `sSup_image_convexHull` showing
     $\sup_{\mathrm{conv}(S)} f = \sup_S f$ for any convex function $f$.
   - Two-record shift `twoPointShift` (`\label{eq:twopoint}`), Theorem 1 (`\label{thm:twopoint}`):
     equality of symmetric convex hulls `convexHull_addRemoveSensitivitySet_eq` and closed
     symmetric convex hulls `closure_convexHull_addRemoveSensitivitySet_eq`, and worst-case
     Mahalanobis equality `sSup_mahalanobis_addRemoveSensitivitySet_eq` (`\label{eq:twopointsup}`).
   - Finite-domain reduction to at most $m(m-1)$ off-diagonal pairs `card_offDiagPairs` and
     `sSup_mahalanobis_finset_eq_offDiag`.
   - Corollary 1 (`\label{cor:allqueries}`): `iSup_sSup_mahalanobis_addRemoveSensitivitySet_eq`
     showing $\sup_{g, D, k} s_k(g; D)^{\mathsf{T}} \Sigma^{-1} s_k(g; D) =
     \sup_{x, y \in K} (x - y)^{\mathsf{T}} \Sigma^{-1} (x - y)$ (`\label{eq:allg}`).

## Main declarations

* `Papers.«arxiv-2610.28991».posteriorMean_cons`,
  `Papers.«arxiv-2610.28991».deletionShift_eq_responsibility_smul_sub_erase`,
  `Papers.«arxiv-2610.28991».deletionShift_eq_div_one_sub_smul_sub`,
  `Papers.«arxiv-2610.28991».norm_deletionShift_le`.
* `Papers.«arxiv-2610.28991».posteriorJacobian`,
  `Papers.«arxiv-2610.28991».posteriorJacobian_posSemidef`,
  `Papers.«arxiv-2610.28991».hasFDerivAt_posteriorMeanVec`.
* `Papers.«arxiv-2610.28991».replacement_sub_eq_add_deletionShifts`,
  `Papers.«arxiv-2610.28991».replacementSensitivitySet_mahalanobis_le`.
* `Papers.«arxiv-2610.28991».sSup_image_convexHull`, `Papers.«arxiv-2610.28991».twoPointShift`,
  `Papers.«arxiv-2610.28991».convexHull_addRemoveSensitivitySet_eq`,
  `Papers.«arxiv-2610.28991».closure_convexHull_addRemoveSensitivitySet_eq`,
  `Papers.«arxiv-2610.28991».sSup_mahalanobis_addRemoveSensitivitySet_eq`,
  `Papers.«arxiv-2610.28991».offDiagPairs`, `Papers.«arxiv-2610.28991».card_offDiagPairs`,
  `Papers.«arxiv-2610.28991».sSup_mahalanobis_finset_eq_offDiag`,
  `Papers.«arxiv-2610.28991».iSup_sSup_mahalanobis_addRemoveSensitivitySet_eq`.

## Source correspondence

* Section 3.1 (`\label{eq:delete}`, `\label{eq:deletebound}`, `\label{eq:jacobian}`):
  `posteriorMean_cons`, `deletionShift_eq_responsibility_smul_sub_erase`,
  `deletionShift_eq_div_one_sub_smul_sub`, `norm_deletionShift_le`, `posteriorJacobian`,
  `hasFDerivAt_posteriorMeanVec`.
* Section 3.2 (`\label{eq:triangle-mahalanobis}`): `replacement_sub_eq_add_deletionShifts`,
  `replacementSensitivitySet_mahalanobis_le`.
* Section 3.3 (`\label{lem:convex-hull-sup}`, `\label{thm:twopoint}`, `\label{eq:twopoint}`,
  `\label{eq:twopointsup}`, `\label{cor:allqueries}`, `\label{eq:allg}`):
  `sSup_image_convexHull`, `twoPointShift`, `convexHull_addRemoveSensitivitySet_eq`,
  `closure_convexHull_addRemoveSensitivitySet_eq`, `sSup_mahalanobis_addRemoveSensitivitySet_eq`,
  `card_offDiagPairs`, `sSup_mahalanobis_finset_eq_offDiag`,
  `iSup_sSup_mahalanobis_addRemoveSensitivitySet_eq`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2610_28991

/-! ### 1. Exact deletion identities, diameter bound, and query Jacobian -/

section DeletionAndJacobian

variable {d : ℕ}

/-- Convex recursion for adding one record `x` to a nonempty multiset dataset `D`:
$m_g(x :: D) = \frac{w_g(x)}{W(x :: D)} x + \frac{W(D)}{W(x :: D)} m_g(D)$. -/
theorem posteriorMean_cons (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d))
    {D : Multiset (EuclideanSpace ℝ (Fin d))} (hD : D ≠ 0) :
    posteriorMean σ g (x ::ₘ D) =
      (gaussianWeight σ g x / totalWeight σ g (x ::ₘ D)) • x +
        (totalWeight σ g D / totalWeight σ g (x ::ₘ D)) • posteriorMean σ g D := by
  have hWD : totalWeight σ g D ≠ 0 := (totalWeight_pos σ g hD).ne'
  rw [posteriorMean_def, posteriorMean_def, Multiset.map_cons, Multiset.sum_cons, smul_add]
  congr 1
  · rw [div_eq_inv_mul, smul_smul]
  · rw [div_eq_inv_mul, smul_smul]
    congr 1
    field_simp [hWD]

/-- **Exact deletion identity (first form, Eq. `eq:delete`)**: if `x ∈ D` and `D.erase x ≠ 0`,
with responsibility $r_x = w_g(x) / W(D)$, then
$m_g(D) - m_g(D \setminus \{x\}) = r_x (x - m_g(D \setminus \{x\}))$. -/
theorem deletionShift_eq_responsibility_smul_sub_erase (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {D : Multiset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (herase : D.erase x ≠ 0) :
    deletionShift σ g D x =
      (gaussianWeight σ g x / totalWeight σ g D) • (x - posteriorMean σ g (D.erase x)) := by
  obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.erase_cons_head] at herase ⊢
  set r := gaussianWeight σ g x / totalWeight σ g (x ::ₘ D')
  have htot : totalWeight σ g (x ::ₘ D') ≠ 0 :=
    (totalWeight_pos σ g Multiset.cons_ne_zero).ne'
  have hcompl : totalWeight σ g D' / totalWeight σ g (x ::ₘ D') = 1 - r := by
    dsimp [r]
    rw [← div_self htot, ← sub_div, totalWeight_cons, add_sub_cancel_left]
  rw [deletionShift_def, Multiset.erase_cons_head, posteriorMean_cons σ g x herase, hcompl]
  module

/-- **Exact deletion identity (second form, Eq. `eq:delete`)**: if `x ∈ D` and `D.erase x ≠ 0`,
with responsibility $r_x = w_g(x) / W(D)$, then
$m_g(D) - m_g(D \setminus \{x\}) = \frac{r_x}{1 - r_x} (x - m_g(D))$. -/
theorem deletionShift_eq_div_one_sub_smul_sub (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {D : Multiset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (herase : D.erase x ≠ 0) :
    let r := gaussianWeight σ g x / totalWeight σ g D
    deletionShift σ g D x = (r / (1 - r)) • (x - posteriorMean σ g D) := by
  obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hx
  have herase_orig : (x ::ₘ D').erase x ≠ 0 := herase
  rw [Multiset.erase_cons_head] at herase
  dsimp only
  set r := gaussianWeight σ g x / totalWeight σ g (x ::ₘ D')
  have htot : totalWeight σ g (x ::ₘ D') ≠ 0 :=
    (totalWeight_pos σ g Multiset.cons_ne_zero).ne'
  have h1r : 1 - r = totalWeight σ g D' / totalWeight σ g (x ::ₘ D') := by
    dsimp [r]
    rw [← div_self htot, ← sub_div, totalWeight_cons, add_sub_cancel_left]
  have h1r_pos : 0 < 1 - r := by
    rw [h1r]
    exact div_pos (totalWeight_pos σ g herase) (totalWeight_pos σ g Multiset.cons_ne_zero)
  rw [deletionShift_eq_responsibility_smul_sub_erase σ g (Multiset.mem_cons_self x D') herase_orig,
    Multiset.erase_cons_head, posteriorMean_cons σ g x herase]
  have hcompl_r : gaussianWeight σ g x / totalWeight σ g (x ::ₘ D') = r := rfl
  have hcompl_rest : totalWeight σ g D' / totalWeight σ g (x ::ₘ D') = 1 - r := h1r.symm
  have hvec : x - ((gaussianWeight σ g x / totalWeight σ g (x ::ₘ D')) • x +
      (totalWeight σ g D' / totalWeight σ g (x ::ₘ D')) • posteriorMean σ g D') =
      (1 - r) • (x - posteriorMean σ g D') := by
    rw [hcompl_r, hcompl_rest]
    module
  rw [hvec, smul_smul, div_mul_cancel₀ _ h1r_pos.ne']

/-- Indexed deletion multiset equality: erasing the `k`-th record from an indexed dataset
`x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)` coincides with mapping `x ∘ k.succAbove` over
`Finset.univ : Finset (Fin n)`. -/
lemma erase_map_univ_succAbove {n : ℕ} (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin (n + 1)) :
    ((Finset.univ : Finset (Fin (n + 1))).val.map x).erase (x k) =
      (Finset.univ : Finset (Fin n)).val.map (x ∘ k.succAbove) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))).val =
      k ::ₘ (Finset.univ : Finset (Fin n)).val.map k.succAbove := by
    have hfin : (Finset.univ : Finset (Fin (n + 1))) =
        Finset.cons k ((Finset.univ : Finset (Fin n)).map k.succAboveEmb) (by simp) :=
      Fin.univ_succAbove n k
    rw [hfin, Finset.cons_val, Finset.map_val]
    rfl
  rw [huniv, Multiset.map_cons, Multiset.erase_cons_head, Multiset.map_map]

/-- Indexed exact deletion identity (`\label{eq:delete}`): for `0 < n`, removing record `k` from
`x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)` gives
$m_g(x) - m_g(x_{-k}) = r_k (x_k - m_g(x_{-k})) = \frac{r_k}{1 - r_k} (x_k - m_g(x))$. -/
theorem deletionShift_indexed_eq {n : ℕ} (hn : 0 < n) (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    posteriorMeanVec σ g x - posteriorMeanVec σ g (x ∘ k.succAbove) =
      responsibility σ g x k • (x k - posteriorMeanVec σ g (x ∘ k.succAbove)) ∧
    posteriorMeanVec σ g x - posteriorMeanVec σ g (x ∘ k.succAbove) =
      (responsibility σ g x k / (1 - responsibility σ g x k)) •
        (x k - posteriorMeanVec σ g x) := by
  let D : Multiset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ : Finset (Fin (n + 1))).val.map x
  have hx : x k ∈ D := Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have herase_eq : D.erase (x k) = (Finset.univ : Finset (Fin n)).val.map (x ∘ k.succAbove) :=
    erase_map_univ_succAbove x k
  have herase_ne : D.erase (x k) ≠ 0 := by
    rw [herase_eq]
    intro h0
    have hcard := congrArg Multiset.card h0
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Multiset.card_zero] at hcard
    omega
  have hr : gaussianWeight σ g (x k) / totalWeight σ g D = responsibility σ g x k := by
    rw [totalWeight_map_univ, responsibility_def]
  have h1 := deletionShift_eq_responsibility_smul_sub_erase σ g hx herase_ne
  have h2 := deletionShift_eq_div_one_sub_smul_sub σ g hx herase_ne
  dsimp only at h2
  rw [deletionShift_def, herase_eq, posteriorMean_map_univ, posteriorMean_map_univ, hr] at h1 h2
  exact ⟨h1, h2⟩

/-- **Deletion diameter bound (Eq. `eq:deletebound`)**: on a bounded domain $K$, if every record of
$D$ lies in $K$, $x \in D$, and $D \setminus \{x\} \ne 0$, then
$\|s_x(g; D)\| \le r_x(g; D)\,\mathrm{diam}(K)$. -/
theorem norm_deletionShift_le (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    {D : Multiset (EuclideanSpace ℝ (Fin d))} (hDK : ∀ y ∈ D, y ∈ K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (herase : D.erase x ≠ 0) :
    ‖deletionShift σ g D x‖ ≤
      (gaussianWeight σ g x / totalWeight σ g D) * Metric.diam K := by
  rw [deletionShift_eq_responsibility_smul_sub_erase σ g hx herase, norm_smul]
  have hr_nonneg : 0 ≤ gaussianWeight σ g x / totalWeight σ g D :=
    div_nonneg (gaussianWeight_nonneg σ g x) (totalWeight_nonneg σ g D)
  rw [Real.norm_of_nonneg hr_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ hr_nonneg
  let D' := D.erase x
  let L := D'.toList
  have hL : (L : Multiset (EuclideanSpace ℝ (Fin d))) = D' := Multiset.coe_toList D'
  have hL_eq : (Finset.univ : Finset (Fin L.length)).val.map (fun i : Fin L.length ↦ L[i]) =
      D' := by
    change Multiset.map (fun i : Fin L.length ↦ L[i]) ↑(List.finRange L.length) = D'
    simp only [Multiset.map_coe, ← List.ofFn_eq_map, Fin.getElem_fin, List.ofFn_getElem, hL]
  have hn : 0 < L.length := Nat.pos_of_ne_zero fun h0 ↦ by
    have hnil : L = [] := List.length_eq_zero_iff.mp h0
    rw [hnil] at hL
    exact herase hL.symm
  have hDK' : ∀ y ∈ D', y ∈ K := fun y hy ↦ hDK y (Multiset.mem_of_mem_erase hy)
  have hmemK : ∀ i : Fin L.length, L[i] ∈ K := fun i ↦
    hDK' L[i] (hL ▸ Multiset.mem_coe.mpr (List.getElem_mem ..))
  rw [show posteriorMean σ g D' = posteriorMeanVec σ g (fun i : Fin L.length ↦ L[i]) by
    rw [← posteriorMean_map_univ, hL_eq], posteriorMeanVec_def]
  have hx_sum : (∑ i : Fin L.length,
      responsibility σ g (fun j : Fin L.length ↦ L[j]) i) • x = x := by
    rw [sum_responsibility_eq_one hn, one_smul]
  conv_lhs =>
    arg 1; arg 1
    rw [← hx_sum, Finset.sum_smul]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin L.length,
        ‖responsibility σ g (fun j ↦ L[j]) i • x -
          responsibility σ g (fun j ↦ L[j]) i • L[i]‖
      = ∑ i : Fin L.length,
          responsibility σ g (fun j ↦ L[j]) i * dist x L[i] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_sub, norm_smul,
          Real.norm_of_nonneg (responsibility_nonneg σ g (fun j ↦ L[j]) i), dist_eq_norm]
    _ ≤ ∑ i : Fin L.length,
          responsibility σ g (fun j ↦ L[j]) i * Metric.diam K := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
          (responsibility_nonneg σ g (fun j ↦ L[j]) i)
        exact Metric.dist_le_diam_of_mem hK (hDK x hx) (hmemK i)
    _ = Metric.diam K := by
        rw [← Finset.sum_mul, sum_responsibility_eq_one hn, one_mul]

/-- Indexed deletion diameter bound (`\label{eq:deletebound}`): for `0 < n` and bounded $K$
containing all records $x_0, \ldots, x_n$,
$\|m_g(x) - m_g(x_{-k})\| \le r_k(g; x)\,\mathrm{diam}(K)$. -/
theorem norm_deletionShift_indexed_le {n : ℕ} (hn : 0 < n) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hxK : ∀ i, x i ∈ K) (k : Fin (n + 1)) :
    ‖posteriorMeanVec σ g x - posteriorMeanVec σ g (x ∘ k.succAbove)‖ ≤
      responsibility σ g x k * Metric.diam K := by
  let D : Multiset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ : Finset (Fin (n + 1))).val.map x
  have hDK : ∀ y ∈ D, y ∈ K := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy
    exact hxK i
  have hxk : x k ∈ D := Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have herase_eq : D.erase (x k) = (Finset.univ : Finset (Fin n)).val.map (x ∘ k.succAbove) :=
    erase_map_univ_succAbove x k
  have herase_ne : D.erase (x k) ≠ 0 := by
    rw [herase_eq]
    intro h0
    have hcard := congrArg Multiset.card h0
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Multiset.card_zero] at hcard
    omega
  have hle := norm_deletionShift_le σ g hK hDK hxk herase_ne
  rwa [deletionShift_def, herase_eq, posteriorMean_map_univ, posteriorMean_map_univ,
    totalWeight_map_univ, ← responsibility_def] at hle

/-- Query Jacobian matrix
$\nabla_g m_g(D) = \sigma^{-2} \sum_{i=1}^n r_i(g; D) (x_i - m_g(D))(x_i - m_g(D))^{\mathsf{T}}$. -/
noncomputable def posteriorJacobian {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (σ ^ 2)⁻¹ • ∑ i : Fin n,
    responsibility σ g x i •
      Matrix.vecMulVec (x i - posteriorMeanVec σ g x).ofLp
        (x i - posteriorMeanVec σ g x).ofLp

/-- Definitional unfolding of `posteriorJacobian`. -/
lemma posteriorJacobian_def {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    posteriorJacobian σ g x = (σ ^ 2)⁻¹ • ∑ i : Fin n,
      responsibility σ g x i •
        Matrix.vecMulVec (x i - posteriorMeanVec σ g x).ofLp
          (x i - posteriorMeanVec σ g x).ofLp := rfl

private lemma isHermitian_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `posteriorJacobian σ g x` is symmetric (`IsHermitian`). -/
lemma posteriorJacobian_isHermitian {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (posteriorJacobian σ g x).IsHermitian := by
  rw [posteriorJacobian_def]
  refine (isHermitian_finset_sum Finset.univ _ fun i _ ↦ ?_).smul (isSelfAdjoint_iff.mpr rfl)
  refine Matrix.IsHermitian.smul ?_ (isSelfAdjoint_iff.mpr rfl)
  ext a b
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- `posteriorJacobian σ g x` is positive semidefinite. -/
theorem posteriorJacobian_posSemidef {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (posteriorJacobian σ g x).PosSemidef := by
  rw [posteriorJacobian_def]
  refine (posSemidef_finset_sum Finset.univ _ fun i _ ↦ ?_).smul (inv_nonneg.mpr (sq_nonneg σ))
  refine Matrix.PosSemidef.smul ?_ (responsibility_nonneg σ g x i)
  simpa [Matrix.vecMulVec_eq Unit, Matrix.conjTranspose_replicateRow] using
    (Matrix.PosSemidef.one (R := ℝ) (n := Unit)).mul_mul_conjTranspose_same
      (Matrix.replicateCol Unit (x i - posteriorMeanVec σ g x).ofLp)

private lemma toEuclideanLin_vecMulVec_self (u v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin v = ⟪u, v⟫ • u := by
  ext a
  have happly : ((Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin v).ofLp =
      (Matrix.vecMulVec u.ofLp u.ofLp).mulVec v.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) (Matrix.vecMulVec u.ofLp u.ofLp) v
  change ((Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin v).ofLp a = (⟪u, v⟫ • u).ofLp a
  rw [happly, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, star_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Query Jacobian theorem (Eq. `eq:jacobian`)**: for `0 < n` and `σ ≠ 0`, the Fréchet
derivative of $g \mapsto m_g(D)$ at $g$ is the linear operator induced by
$\nabla_g m_g(D) = \sigma^{-2} \sum_{i=1}^n r_i(g; D) (x_i - m_g(D))(x_i - m_g(D))^{\mathsf{T}}$.
-/
theorem hasFDerivAt_posteriorMeanVec {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun g' ↦ posteriorMeanVec σ g' x)
      (posteriorJacobian σ g x).toEuclideanLin.toContinuousLinearMap g := by
  have hw_deriv : ∀ y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun g' ↦ gaussianWeight σ g' y)
        ((-(σ ^ 2)⁻¹ * gaussianWeight σ g y) • innerSL ℝ (g - y)) g := fun y ↦ by
    have hnorm : HasFDerivAt (fun g' ↦ ‖g' - y‖ ^ 2) (2 • innerSL ℝ (g - y)) g := by
      simpa using ((hasFDerivAt_id g).sub_const y).norm_sq
    have hdiv : HasFDerivAt (fun g' ↦ -‖g' - y‖ ^ 2 / (2 * σ ^ 2))
        ((-(2 * σ ^ 2)⁻¹) • (2 • innerSL ℝ (g - y))) g :=
      (hnorm.const_mul (-(2 * σ ^ 2)⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun g' ↦ by ring)
    have hexp : HasFDerivAt (fun g' ↦ Real.exp (-‖g' - y‖ ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-‖g - y‖ ^ 2 / (2 * σ ^ 2)) •
          ((-(2 * σ ^ 2)⁻¹) • (2 • innerSL ℝ (g - y)))) g :=
      hdiv.exp
    convert hexp using 1
    · ext g'
      exact gaussianWeight_def σ g' y
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [← gaussianWeight_def σ g y]
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun g' ↦ ∑ j : Fin n, gaussianWeight σ g' (x j)
  let S' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    ∑ j : Fin n, (-(σ ^ 2)⁻¹ * gaussianWeight σ g (x j)) • innerSL ℝ (g - x j)
  have hS : HasFDerivAt S S' g := by
    convert HasFDerivAt.sum (u := Finset.univ) (fun j _ ↦ hw_deriv (x j)) using 1
    ext g'
    simp [S]
  have hS_pos : 0 < S g := sum_gaussianWeight_pos hn σ g x
  let N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun g' ↦ ∑ i : Fin n, gaussianWeight σ g' (x i) • x i
  let N' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin n,
      ((-(σ ^ 2)⁻¹ * gaussianWeight σ g (x i)) • innerSL ℝ (g - x i)).smulRight (x i)
  have hN : HasFDerivAt N N' g := by
    convert HasFDerivAt.sum (u := Finset.univ) (fun i _ ↦ (hw_deriv (x i)).smul_const (x i)) using 1
    funext g'
    simp [N]
  have hquot : HasFDerivAt (fun g' ↦ (S g')⁻¹ • N g')
      ((S g)⁻¹ • N' + (ContinuousLinearMap.toSpanSingleton ℝ (-(S g ^ 2)⁻¹) ∘SL S').smulRight (N g))
      g :=
    ((hasStrictFDerivAt_inv hS_pos.ne').hasFDerivAt.comp g hS).smul hN
  have heq_fun : (fun g' ↦ (S g')⁻¹ • N g') = fun g' ↦ posteriorMeanVec σ g' x := by
    funext g'
    rw [posteriorMeanVec_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [responsibility_def, div_eq_inv_mul, smul_smul]
  rw [heq_fun] at hquot
  refine hquot.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  dsimp only [S', N']
  have hin_sl : ∀ u : EuclideanSpace ℝ (Fin d), (innerSL ℝ u) v = ⟪u, v⟫ := fun _ ↦ rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    LinearMap.coe_toContinuousLinearMap', hin_sl, posteriorJacobian_def,
    map_smul, map_sum, toEuclideanLin_vecMulVec_self, smul_eq_mul]
  have hN_eq : N g = S g • posteriorMeanVec σ g x := by
    have h0 : (S g)⁻¹ • N g = posteriorMeanVec σ g x := by
      simpa [S, N] using congrFun heq_fun g
    rw [← h0, smul_inv_smul₀ hS_pos.ne']
  rw [hN_eq]
  have hsum_r : ∑ i : Fin n, responsibility σ g x i = 1 := sum_responsibility_eq_one hn σ g x
  have hsum_zero : ∑ i : Fin n, responsibility σ g x i • (x i - posteriorMeanVec σ g x) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_r, one_smul,
      ← posteriorMeanVec_def, sub_self]
  have hr_eq : ∀ i : Fin n,
      (S g)⁻¹ * (-(σ ^ 2)⁻¹ * gaussianWeight σ g (x i) * ⟪g - x i, v⟫) =
        -(σ ^ 2)⁻¹ * (responsibility σ g x i * ⟪g - x i, v⟫) := fun i ↦ by
    rw [responsibility_def]
    ring
  have hterm1 :
      (S g)⁻¹ • ∑ i : Fin n,
          (-(σ ^ 2)⁻¹ * gaussianWeight σ g (x i) * ⟪g - x i, v⟫) • x i =
        -(σ ^ 2)⁻¹ • ∑ i : Fin n,
          (responsibility σ g x i * ⟪g - x i, v⟫) • x i := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, hr_eq i]
  have hterm2 :
      ((∑ j : Fin n, -(σ ^ 2)⁻¹ * gaussianWeight σ g (x j) * ⟪g - x j, v⟫) * -(S g ^ 2)⁻¹) •
          (S g • posteriorMeanVec σ g x) =
        (σ ^ 2)⁻¹ • ∑ i : Fin n,
          (responsibility σ g x i * ⟪g - x i, v⟫) • posteriorMeanVec σ g x := by
    rw [smul_smul, Finset.sum_mul, Finset.sum_mul, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hS_eq : (∑ j : Fin n, gaussianWeight σ g (x j)) = S g := rfl
    rw [responsibility_def, hS_eq]
    field_simp [hS_pos.ne']
  rw [← Finset.sum_mul, hterm1, hterm2, neg_smul, ← smul_neg, ← smul_add, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  set m := posteriorMeanVec σ g x
  have hkill_gm :
      ∑ i : Fin n, (-(responsibility σ g x i * ⟪g - m, v⟫)) • (x i - m) = 0 := by
    have hterm : ∀ i : Fin n,
        (-(responsibility σ g x i * ⟪g - m, v⟫)) • (x i - m) =
          (-⟪g - m, v⟫) • (responsibility σ g x i • (x i - m)) := fun i ↦ by
      rw [smul_smul]
      congr 1
      ring
    simp_rw [hterm, ← Finset.smul_sum]
    rw [hsum_zero, smul_zero]
  have hsum_split :
      ∑ i : Fin n,
          (-((responsibility σ g x i * ⟪g - x i, v⟫) • x i) +
            (responsibility σ g x i * ⟪g - x i, v⟫) • m) =
        ∑ i : Fin n,
          ((-(responsibility σ g x i * ⟪g - m, v⟫)) • (x i - m) +
            responsibility σ g x i • ⟪x i - m, v⟫ • (x i - m)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : g - x i = (g - m) - (x i - m) := by abel
    have hin : ⟪g - x i, v⟫ = ⟪g - m, v⟫ - ⟪x i - m, v⟫ := by
      rw [hsub, inner_sub_left]
    rw [hin]
    simp only [mul_sub, sub_smul, smul_sub, neg_smul, smul_smul]
    abel
  rw [hsum_split, Finset.sum_add_distrib, hkill_gm, zero_add]

end DeletionAndJacobian

/-! ### 2. Replacement-to-add/remove triangle bridge -/

section ReplacementBridge

variable {d : ℕ}

/-- **Replacement decomposition via augmented multiset $V = (u, a, b)$ (Eq.
`eq:triangle-mahalanobis`)**: if `replacementAdjacent K D D'`, then `posteriorMean σ g D -
posteriorMean σ g D'` is the sum of two vectors in `addRemoveSensitivitySet σ g K`. -/
theorem replacement_sub_eq_add_deletionShifts (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} {D D' : Multiset (EuclideanSpace ℝ (Fin d))}
    (h : replacementAdjacent K D D') :
    ∃ s₁ ∈ addRemoveSensitivitySet σ g K, ∃ s₂ ∈ addRemoveSensitivitySet σ g K,
      posteriorMean σ g D - posteriorMean σ g D' = s₁ + s₂ := by
  obtain ⟨D₀, hD₀K, hD₀ne, a, haK, b, hbK, rfl, rfl⟩ := (replacementAdjacent_iff K D D').mp h
  let V : Multiset (EuclideanSpace ℝ (Fin d)) := a ::ₘ b ::ₘ D₀
  have hVK : ∀ y ∈ V, y ∈ K := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · exact haK
    · rcases Multiset.mem_cons.mp hy' with rfl | hy''
      · exact hbK
      · exact hD₀K y hy''
  have hVcard : 2 ≤ V.card := by
    have hpos : 0 < D₀.card := Multiset.card_pos.mpr hD₀ne
    simp only [V, Multiset.card_cons]
    omega
  have haV : a ∈ V := Multiset.mem_cons_self a _
  have hbV : b ∈ V := Multiset.mem_cons_of_mem (Multiset.mem_cons_self b D₀)
  have ha_mem : deletionShift σ g V a ∈ addRemoveSensitivitySet σ g K :=
    (mem_addRemoveSensitivitySet_iff σ g K _).mpr ⟨V, hVK, hVcard, a, haV, Or.inl rfl⟩
  have hb_mem : -deletionShift σ g V b ∈ addRemoveSensitivitySet σ g K :=
    (mem_addRemoveSensitivitySet_iff σ g K _).mpr ⟨V, hVK, hVcard, b, hbV, Or.inr rfl⟩
  refine ⟨-deletionShift σ g V b, hb_mem, deletionShift σ g V a, ha_mem, ?_⟩
  have hVa : V.erase a = b ::ₘ D₀ := Multiset.erase_cons_head a (b ::ₘ D₀)
  have hVb : V.erase b = a ::ₘ D₀ := by
    rw [show V = b ::ₘ a ::ₘ D₀ from (Multiset.cons_swap b a D₀).symm, Multiset.erase_cons_head]
  rw [deletionShift_def, deletionShift_def, hVa, hVb]
  abel

private lemma inner_toEuclideanLin_nonneg {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, B.toEuclideanLin v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin (p := 2) (q := 2) B v,
    dotProduct_comm]
  simpa [Matrix.toLin'_apply] using hB.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_toEuclideanLin_comm {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, B.toEuclideanLin v⟫ = ⟪v, B.toEuclideanLin u⟫ := by
  have hadj : LinearMap.adjoint B.toEuclideanLin = B.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB.eq]
  conv_lhs => rw [← hadj, LinearMap.adjoint_inner_right]
  exact real_inner_comm _ _

/-- Parallelogram Mahalanobis inequality: for any positive semidefinite matrix `B` and vectors
`u, v`,
$\langle u + v, B(u + v) \rangle \le 2\langle u, B u \rangle + 2\langle v, B v \rangle$. -/
lemma inner_toEuclideanLin_add_le {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u + v, B.toEuclideanLin (u + v)⟫ ≤
      2 * ⟪u, B.toEuclideanLin u⟫ + 2 * ⟪v, B.toEuclideanLin v⟫ := by
  have hnonneg : 0 ≤ ⟪u - v, B.toEuclideanLin (u - v)⟫ :=
    inner_toEuclideanLin_nonneg hB (u - v)
  have hsymm : ⟪u, B.toEuclideanLin v⟫ = ⟪v, B.toEuclideanLin u⟫ :=
    inner_toEuclideanLin_comm hB.isHermitian u v
  have hid : ⟪u + v, B.toEuclideanLin (u + v)⟫ + ⟪u - v, B.toEuclideanLin (u - v)⟫ =
      2 * ⟪u, B.toEuclideanLin u⟫ + 2 * ⟪v, B.toEuclideanLin v⟫ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsymm]
    ring
  linarith

/-- **Replacement-to-add/remove Mahalanobis bound (Eq. `eq:triangle-mahalanobis`)**: if
$S \succeq 0$ and every add/remove sensitivity vector $s \in \mathcal{S}_g^{\mathrm{ar}}$
satisfies $s^{\mathsf{T}} S^{-1} s \le \rho_{\mathrm{ar}}$, then every replacement sensitivity
vector $s \in \mathcal{S}_g^{\mathrm{rep}}$ satisfies
$s^{\mathsf{T}} S^{-1} s \le 4 \rho_{\mathrm{ar}}$. -/
theorem replacementSensitivitySet_mahalanobis_le (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {ρ_ar : ℝ}
    (har : ∀ s ∈ addRemoveSensitivitySet σ g K, ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ ρ_ar) :
    ∀ s ∈ replacementSensitivitySet σ g K, ⟪s, S⁻¹.toEuclideanLin s⟫ ≤ 4 * ρ_ar := by
  intro s hs
  rw [replacementSensitivitySet_eq_image_adjacent] at hs
  obtain ⟨D, D', hadj, rfl⟩ := hs
  obtain ⟨s₁, hs₁, s₂, hs₂, heq⟩ := replacement_sub_eq_add_deletionShifts σ g hadj
  rw [heq]
  have hle := inner_toEuclideanLin_add_le hS.inv s₁ s₂
  linarith [har s₁ hs₁, har s₂ hs₂]

end ReplacementBridge

/-! ### 3. Convex-hull supremum, Two-Record Reduction, and Uniform-Query Corollary -/

section TwoRecordAndUniform

variable {d : ℕ}

/-- **Lemma 1 (`\label{lem:convex-hull-sup}`)**: for any convex function $f$ on $\mathrm{conv}(S)$,
$\sup_{\mathrm{conv}(S)} f = \sup_S f$. -/
theorem sSup_image_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) {f : E → ℝ} (hf : ConvexOn ℝ (convexHull ℝ S) f) :
    sSup (f '' convexHull ℝ S) = sSup (f '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hbdd : BddAbove (f '' S)
  · have hbdd_conv : BddAbove (f '' convexHull ℝ S) :=
      hf.bddAbove_convexHull (subset_convexHull ℝ S) hbdd
    refine le_antisymm ?_ (csSup_le_csSup hbdd_conv (hne.image f)
      (Set.image_mono (subset_convexHull ℝ S)))
    refine csSup_le ((hne.mono (subset_convexHull ℝ S)).image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hf.exists_ge_of_mem_convexHull (subset_convexHull ℝ S) hx
    exact hxy.trans (le_csSup hbdd ⟨y, hy, rfl⟩)
  · have hnb : ¬ BddAbove (f '' convexHull ℝ S) := fun h ↦
      hbdd (h.mono (Set.image_mono (subset_convexHull ℝ S)))
    rw [Real.sSup_of_not_bddAbove hnb, Real.sSup_of_not_bddAbove hbdd]

/-- Two-record shift vector
$t_g(x, y) = \frac{w_g(x)}{w_g(x) + w_g(y)} (x - y)$ (`\label{eq:twopoint}`). -/
noncomputable def twoPointShift (σ : ℝ) (g x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (gaussianWeight σ g x / (gaussianWeight σ g x + gaussianWeight σ g y)) • (x - y)

/-- Definitional unfolding of `twoPointShift`. -/
lemma twoPointShift_def (σ : ℝ) (g x y : EuclideanSpace ℝ (Fin d)) :
    twoPointShift σ g x y =
      (gaussianWeight σ g x / (gaussianWeight σ g x + gaussianWeight σ g y)) • (x - y) := rfl

@[simp, grind =]
lemma twoPointShift_self (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    twoPointShift σ g x x = 0 := by
  simp [twoPointShift_def]

/-- `twoPointShift σ g x y` equals the single-record deletion shift of `{x, y}` at `x`. -/
theorem twoPointShift_eq_deletionShift (σ : ℝ) (g x y : EuclideanSpace ℝ (Fin d)) :
    twoPointShift σ g x y = deletionShift σ g (x ::ₘ y ::ₘ 0) x := by
  rw [twoPointShift_def, deletionShift_def, Multiset.erase_cons_head, posteriorMean_pair]
  have hy_single : posteriorMean σ g (y ::ₘ 0) = y := posteriorMean_singleton σ g y
  rw [hy_single]
  have hsum : gaussianWeight σ g x + gaussianWeight σ g y ≠ 0 :=
    (add_pos (gaussianWeight_pos σ g x) (gaussianWeight_pos σ g y)).ne'
  have h1 : gaussianWeight σ g x / (gaussianWeight σ g x + gaussianWeight σ g y) +
      gaussianWeight σ g y / (gaussianWeight σ g x + gaussianWeight σ g y) = 1 := by
    rw [← add_div, div_self hsum]
  have h2 : gaussianWeight σ g y / (gaussianWeight σ g x + gaussianWeight σ g y) - 1 =
      -(gaussianWeight σ g x / (gaussianWeight σ g x + gaussianWeight σ g y)) := by
    rw [← h1]
    ring
  have hsub_y :
      (gaussianWeight σ g y / (gaussianWeight σ g x + gaussianWeight σ g y)) • y - y =
        -(gaussianWeight σ g x / (gaussianWeight σ g x + gaussianWeight σ g y)) • y := by
    calc
      (gaussianWeight σ g y / (gaussianWeight σ g x + gaussianWeight σ g y)) • y - y
        = (gaussianWeight σ g y / (gaussianWeight σ g x + gaussianWeight σ g y) - 1) • y := by
            rw [sub_smul, one_smul]
      _ = -(gaussianWeight σ g x / (gaussianWeight σ g x + gaussianWeight σ g y)) • y := by
            rw [h2]
  rw [smul_sub, add_sub_assoc, hsub_y, neg_smul, sub_eq_add_neg]

/-- Every two-record shift `twoPointShift σ g x y` with `x, y ∈ K` belongs to
`addRemoveSensitivitySet σ g K`. -/
theorem twoPointShift_mem_addRemoveSensitivitySet (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ K) (hy : y ∈ K) :
    twoPointShift σ g x y ∈ addRemoveSensitivitySet σ g K := by
  rw [mem_addRemoveSensitivitySet_iff, twoPointShift_eq_deletionShift]
  refine ⟨x ::ₘ y ::ₘ 0, fun z hz ↦ ?_, by simp, x, Multiset.mem_cons_self x _, Or.inl rfl⟩
  rcases Multiset.mem_cons.mp hz with rfl | hz'
  · exact hx
  · rcases Multiset.mem_cons.mp hz' with rfl | hz''
    · exact hy
    · exact absurd hz'' (Multiset.notMem_zero z)

private lemma deletionShift_indexed_mem_convexHull_twoPointShift {m : ℕ}
    (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    {x : Fin (m + 2) → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ K) (k : Fin (m + 2)) :
    posteriorMeanVec σ g x - posteriorMeanVec σ g (x ∘ k.succAbove) ∈
      convexHull ℝ {t | ∃ a ∈ K, ∃ b ∈ K, t = twoPointShift σ g a b} := by
  have hm : 0 < m + 1 := Nat.succ_pos m
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | ∃ a ∈ K, ∃ b ∈ K, t = twoPointShift σ g a b}
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ T :=
    subset_convexHull ℝ T ⟨x k, hx k, x k, hx k, (twoPointShift_self σ g (x k)).symm⟩
  let w : Fin (m + 2) → ℝ := fun i ↦ gaussianWeight σ g (x i)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ gaussianWeight_pos σ g (x i)
  let S : ℝ := ∑ i : Fin (m + 2), w i
  let S_rest : ℝ := ∑ i : Fin (m + 1), w (k.succAbove i)
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  have hS_rest_pos : 0 < S_rest := Finset.sum_pos (fun i _ ↦ hw_pos _) Finset.univ_nonempty
  have hS_split : S = w k + S_rest := by
    simpa [S, S_rest, w] using (Fin.sum_univ_succAbove (fun i ↦ gaussianWeight σ g (x i)) k)
  let c : Fin (m + 1) → ℝ := fun i ↦
    w (k.succAbove i) * (w (k.succAbove i) + w k) / (S * S_rest)
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦
    div_nonneg (mul_nonneg (hw_pos _).le (add_nonneg (hw_pos _).le (hw_pos k).le))
      (mul_nonneg hS_pos.le hS_rest_pos.le)
  have hsum_sq : ∑ i : Fin (m + 1), w (k.succAbove i) ^ 2 ≤ S_rest ^ 2 := by
    rw [sq]
    have hle : ∀ i : Fin (m + 1), w (k.succAbove i) ^ 2 ≤ w (k.succAbove i) * S_rest := fun i ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ (hw_pos _).le) (Finset.mem_univ i)) (hw_pos _).le
    calc
      ∑ i : Fin (m + 1), w (k.succAbove i) ^ 2
        ≤ ∑ i : Fin (m + 1), w (k.succAbove i) * S_rest := Finset.sum_le_sum fun i _ ↦ hle i
      _ = S_rest * S_rest := by rw [← Finset.sum_mul]
  have hc_sum_le : ∑ i : Fin (m + 1), c i ≤ 1 := by
    have hnum : ∑ i : Fin (m + 1), w (k.succAbove i) * (w (k.succAbove i) + w k) =
        (∑ i : Fin (m + 1), w (k.succAbove i) ^ 2) + w k * S_rest := by
      calc
        ∑ i : Fin (m + 1), w (k.succAbove i) * (w (k.succAbove i) + w k)
          = ∑ i : Fin (m + 1), (w (k.succAbove i) ^ 2 + w k * w (k.succAbove i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = (∑ i : Fin (m + 1), w (k.succAbove i) ^ 2) + w k * S_rest := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_div, hnum, div_le_one (mul_pos hS_pos hS_rest_pos), hS_split]
    nlinarith
  let c₀ : ℝ := 1 - ∑ i : Fin (m + 1), c i
  have hc₀_nonneg : 0 ≤ c₀ := sub_nonneg.mpr hc_sum_le
  have hexpand : posteriorMeanVec σ g x - posteriorMeanVec σ g (x ∘ k.succAbove) =
      c₀ • (0 : EuclideanSpace ℝ (Fin d)) +
        ∑ i : Fin (m + 1), c i • twoPointShift σ g (x k) (x (k.succAbove i)) := by
    rw [smul_zero, zero_add]
    have hdel := (deletionShift_indexed_eq hm σ g x k).2
    rw [hdel]
    have hrk : responsibility σ g x k = w k / S := rfl
    have h1rk : 1 - responsibility σ g x k = S_rest / S := by
      rw [hrk, ← div_self hS_pos.ne', ← sub_div, hS_split, add_sub_cancel_left]
    have hsub_mean : x k - posteriorMeanVec σ g x =
        ∑ i : Fin (m + 1), responsibility σ g x (k.succAbove i) •
          (x k - x (k.succAbove i)) := by
      have h1sum : (∑ j : Fin (m + 2), responsibility σ g x j) • x k = x k := by
        rw [sum_responsibility_eq_one (Nat.succ_pos (m + 1)), one_smul]
      conv_lhs =>
        arg 1
        rw [← h1sum, Finset.sum_smul]
      rw [posteriorMeanVec_def, ← Finset.sum_sub_distrib]
      have hzero : responsibility σ g x k • x k - responsibility σ g x k • x k = 0 := sub_self _
      have hsplit := Fin.sum_univ_succAbove
        (fun j : Fin (m + 2) ↦ responsibility σ g x j • x k - responsibility σ g x j • x j) k
      rw [hsplit, hzero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_sub]
    rw [hsub_mean, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [twoPointShift_def, smul_smul, smul_smul]
    congr 1
    have hri : responsibility σ g x (k.succAbove i) = w (k.succAbove i) / S := rfl
    have hwk_rest : w k + w (k.succAbove i) ≠ 0 :=
      (add_pos (hw_pos k) (hw_pos (k.succAbove i))).ne'
    have h1rk' : 1 - w k / S = S_rest / S := h1rk
    rw [hrk, h1rk', hri]
    change (w k / S / (S_rest / S)) * (w (k.succAbove i) / S) =
      c i * (w k / (w k + w (k.succAbove i)))
    dsimp only [c]
    field_simp [hS_pos.ne', hS_rest_pos.ne', hwk_rest]
    ring
  rw [hexpand]
  let W : Option (Fin (m + 1)) → ℝ := fun o ↦ match o with
    | none => c₀
    | some i => c i
  let Z : Option (Fin (m + 1)) → EuclideanSpace ℝ (Fin d) := fun o ↦ match o with
    | none => 0
    | some i => twoPointShift σ g (x k) (x (k.succAbove i))
  have hcomb : (∑ o : Option (Fin (m + 1)), W o • Z o) =
      c₀ • (0 : EuclideanSpace ℝ (Fin d)) +
        ∑ i : Fin (m + 1), c i • twoPointShift σ g (x k) (x (k.succAbove i)) := by
    rw [Fintype.sum_option]
  rw [← hcomb]
  refine (convex_convexHull ℝ T).sum_mem (fun o _ ↦ ?_) ?_ (fun o _ ↦ ?_)
  · cases o with
    | none => exact hc₀_nonneg
    | some i => exact hc_nonneg i
  · rw [Fintype.sum_option]
    change c₀ + ∑ i : Fin (m + 1), c i = 1
    dsimp [c₀]
    ring
  · cases o with
    | none => exact h0_mem
    | some i => exact subset_convexHull ℝ T ⟨x k, hx k, x (k.succAbove i), hx (k.succAbove i), rfl⟩

/-- Every deletion shift `deletionShift σ g D x` with `D ⊂ K` and `2 ≤ D.card` lies in the
convex hull of two-record shifts `{t_g(a, b) : a, b ∈ K}`. -/
theorem deletionShift_mem_convexHull_twoPointShift (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} {D : Multiset (EuclideanSpace ℝ (Fin d))}
    (hDK : ∀ y ∈ D, y ∈ K) (hcard : 2 ≤ D.card) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    deletionShift σ g D x ∈
      convexHull ℝ {t | ∃ a ∈ K, ∃ b ∈ K, t = twoPointShift σ g a b} := by
  let L := D.toList
  have hL : (L : Multiset (EuclideanSpace ℝ (Fin d))) = D := Multiset.coe_toList D
  have hlen : 2 ≤ L.length := by simpa [L] using hcard
  have hxL : x ∈ L := Multiset.mem_coe.mp (hL ▸ hx)
  obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem.mp hxL
  let xvec : Fin L.length → EuclideanSpace ℝ (Fin d) := fun i ↦ L[i]
  have hxvecK : ∀ i, xvec i ∈ K := fun i ↦
    hDK L[i] (hL ▸ Multiset.mem_coe.mpr (List.getElem_mem ..))
  have hL_map : (Finset.univ : Finset (Fin L.length)).val.map xvec = D := by
    change Multiset.map xvec ↑(List.finRange L.length) = D
    simp only [xvec, Multiset.map_coe, ← List.ofFn_eq_map, Fin.getElem_fin, List.ofFn_getElem, hL]
  obtain ⟨m, hm_len⟩ := Nat.exists_eq_add_of_le' hlen
  let e : Fin L.length ≃ Fin (m + 2) := finCongr hm_len
  let k' : Fin (m + 2) := e ⟨k, hk_eq.1⟩
  have hmap_e : D = (Finset.univ : Finset (Fin (m + 2))).val.map (fun i ↦ xvec (e.symm i)) := by
    rw [← hL_map]
    symm
    calc
      Multiset.map (fun i ↦ xvec (e.symm i)) Finset.univ.val
        = Multiset.map (fun i ↦ xvec (e.symm i))
            (Finset.univ.map e.toEmbedding).val := by simp
      _ = Multiset.map xvec Finset.univ.val := by
            rw [Finset.map_val, Multiset.map_map]
            simp
  have hxk_e : xvec (e.symm k') = x := by
    simp [xvec, k', e, hk_eq.2]
  have herase : D.erase x = (Finset.univ : Finset (Fin (m + 1))).val.map
      ((fun i ↦ xvec (e.symm i)) ∘ k'.succAbove) := by
    conv_lhs => rw [hmap_e, ← hxk_e]
    exact erase_map_univ_succAbove (fun i ↦ xvec (e.symm i)) k'
  have hsub := deletionShift_indexed_mem_convexHull_twoPointShift σ g
    (fun i ↦ hxvecK (e.symm i)) k'
  have hm1 : posteriorMeanVec σ g (fun i ↦ xvec (e.symm i)) = posteriorMean σ g D := by
    rw [← posteriorMean_map_univ, ← hmap_e]
  have hm2 : posteriorMeanVec σ g ((fun i ↦ xvec (e.symm i)) ∘ k'.succAbove) =
      posteriorMean σ g (D.erase x) := by
    rw [← posteriorMean_map_univ, herase]
  rwa [hm1, hm2, ← deletionShift_def] at hsub

/-- **Theorem 1 (part 1, `\label{thm:twopoint}`): symmetric convex-hull equality**:
for fixed $\sigma, g$, the symmetric convex hull of $\mathcal{S}_g^{\mathrm{ar}}$ equals the
symmetric convex hull of $\{t_g(x, y) : x, y \in K\}$. -/
theorem convexHull_addRemoveSensitivitySet_eq (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    convexHull ℝ (addRemoveSensitivitySet σ g K) =
      convexHull ℝ ({t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y} ∪
        -{t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y}) := by
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y}
  refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · intro s hs
    obtain ⟨D, hDK, hcard, x, hx, rfl | rfl⟩ := (mem_addRemoveSensitivitySet_iff σ g K s).mp hs
    · exact convexHull_mono Set.subset_union_left
        (deletionShift_mem_convexHull_twoPointShift σ g hDK hcard hx)
    · have hneg : -deletionShift σ g D x ∈ convexHull ℝ (-T) := by
        rw [convexHull_neg]
        exact Set.neg_mem_neg.mpr (deletionShift_mem_convexHull_twoPointShift σ g hDK hcard hx)
      exact convexHull_mono Set.subset_union_right hneg
  · rintro s (⟨x, hx, y, hy, rfl⟩ | hs_neg)
    · exact subset_convexHull ℝ _ (twoPointShift_mem_addRemoveSensitivitySet σ g hx hy)
    · obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_neg.mp hs_neg
      have hs_eq : s = -twoPointShift σ g x y := neg_eq_iff_eq_neg.mp hxy
      rw [hs_eq]
      exact subset_convexHull ℝ _
        (neg_mem_addRemoveSensitivitySet (twoPointShift_mem_addRemoveSensitivitySet σ g hx hy))

/-- **Theorem 1 (part 1b, `\label{thm:twopoint}`): closed symmetric convex-hull equality**:
the closed symmetric convex hull of $\mathcal{S}_g^{\mathrm{ar}}$ equals that generated by all
$t_g(x, y)$ with $x, y \in K$. -/
theorem closure_convexHull_addRemoveSensitivitySet_eq (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    closure (convexHull ℝ (addRemoveSensitivitySet σ g K)) =
      closure (convexHull ℝ ({t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y} ∪
        -{t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y})) :=
  congrArg closure (convexHull_addRemoveSensitivitySet_eq σ g K)

/-- Quadratic form $v \mapsto \langle v, B v \rangle$ is convex on `Set.univ` whenever
$B \succeq 0$. -/
lemma convexOn_inner_toEuclideanLin {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, B.toEuclideanLin v⟫) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hnonneg : 0 ≤ ⟪u - v, B.toEuclideanLin (u - v)⟫ :=
    inner_toEuclideanLin_nonneg hB (u - v)
  have hsymm : ⟪u, B.toEuclideanLin v⟫ = ⟪v, B.toEuclideanLin u⟫ :=
    inner_toEuclideanLin_comm hB.isHermitian u v
  have hab_prod : 0 ≤ a * b := mul_nonneg ha hb
  have hdiff : a * ⟪u, B.toEuclideanLin u⟫ + b * ⟪v, B.toEuclideanLin v⟫ -
      ⟪a • u + b • v, B.toEuclideanLin (a • u + b • v)⟫ =
      (a * b) * ⟪u - v, B.toEuclideanLin (u - v)⟫ := by
    have ha_sub : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have hb_sub : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right, hsymm]
    calc
      a * ⟪u, B.toEuclideanLin u⟫ + b * ⟪v, B.toEuclideanLin v⟫ -
          (a * (a * ⟪u, B.toEuclideanLin u⟫ + b * ⟪v, B.toEuclideanLin u⟫) +
            b * (a * ⟪v, B.toEuclideanLin u⟫ + b * ⟪v, B.toEuclideanLin v⟫))
        = (a - a ^ 2) * ⟪u, B.toEuclideanLin u⟫ - 2 * (a * b) * ⟪v, B.toEuclideanLin u⟫ +
            (b - b ^ 2) * ⟪v, B.toEuclideanLin v⟫ := by ring
      _ = (a * b) * ⟪u, B.toEuclideanLin u⟫ - 2 * (a * b) * ⟪v, B.toEuclideanLin u⟫ +
            (a * b) * ⟪v, B.toEuclideanLin v⟫ := by rw [ha_sub, hb_sub]
      _ = (a * b) * (⟪u, B.toEuclideanLin u⟫ - ⟪v, B.toEuclideanLin u⟫ -
            (⟪v, B.toEuclideanLin u⟫ - ⟪v, B.toEuclideanLin v⟫)) := by ring
  change ⟪a • u + b • v, B.toEuclideanLin (a • u + b • v)⟫ ≤
    a * ⟪u, B.toEuclideanLin u⟫ + b * ⟪v, B.toEuclideanLin v⟫
  linarith [mul_nonneg hab_prod hnonneg]

/-- **Theorem 1 (part 2, `\label{thm:twopoint}`, Eq. `eq:twopointsup`)**: for every
positive-definite (or positive-semidefinite) covariance matrix $S$,
$\sup_{s \in \mathcal{S}_g^{\mathrm{ar}}} s^{\mathsf{T}} S^{-1} s =
\sup_{x, y \in K} t_g(x, y)^{\mathsf{T}} S^{-1} t_g(x, y)$. -/
theorem sSup_mahalanobis_addRemoveSensitivitySet_eq (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    sSup ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' addRemoveSensitivitySet σ g K) =
      sSup {val | ∃ x ∈ K, ∃ y ∈ K,
        val = ⟪twoPointShift σ g x y, S⁻¹.toEuclideanLin (twoPointShift σ g x y)⟫} := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_inner_toEuclideanLin hS.inv
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | ∃ x ∈ K, ∃ y ∈ K, t = twoPointShift σ g x y}
  have h1 : sSup (f '' addRemoveSensitivitySet σ g K) =
      sSup (f '' convexHull ℝ (addRemoveSensitivitySet σ g K)) :=
    (sSup_image_convexHull _ (hf_conv.subset (Set.subset_univ _) (convex_convexHull ℝ _))).symm
  have h2 : sSup (f '' (T ∪ -T)) = sSup (f '' convexHull ℝ (T ∪ -T)) :=
    (sSup_image_convexHull _ (hf_conv.subset (Set.subset_univ _) (convex_convexHull ℝ _))).symm
  have himg_union : f '' (T ∪ -T) = f '' T := by
    ext y
    simp only [Set.mem_image, Set.mem_union, Set.mem_neg, f]
    constructor
    · rintro ⟨v, hv | hv_neg, rfl⟩
      · exact ⟨v, hv, rfl⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hv_neg
        have hv_eq : v = -twoPointShift σ g x y := neg_eq_iff_eq_neg.mp hxy
        rw [hv_eq]
        exact ⟨twoPointShift σ g x y, ⟨x, hx, y, hy, rfl⟩, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, Or.inl hv, rfl⟩
  have himg_T : f '' T = {val | ∃ x ∈ K, ∃ y ∈ K,
      val = ⟪twoPointShift σ g x y, S⁻¹.toEuclideanLin (twoPointShift σ g x y)⟫} := by
    ext val
    simp only [Set.mem_image, Set.mem_ofPred_eq, T, f]
    constructor
    · rintro ⟨t, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨twoPointShift σ g x y, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  rw [h1, convexHull_addRemoveSensitivitySet_eq σ g K, ← h2, himg_union, himg_T]

/-- Off-diagonal ordered pairs `(x, y)` in a finite domain `K : Finset α` with `x ≠ y`. -/
def offDiagPairs {α : Type*} (K : Finset α) : Finset (α × α) :=
  K.offDiag

lemma mem_offDiagPairs {α : Type*} {K : Finset α} {p : α × α} :
    p ∈ offDiagPairs K ↔ p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 :=
  Finset.mem_offDiag

/-- For a finite domain $K$ of size $m$, the off-diagonal pair set has cardinality $m(m - 1)$. -/
theorem card_offDiagPairs {α : Type*} (K : Finset α) :
    (offDiagPairs K).card = K.card * (K.card - 1) := by
  rw [offDiagPairs, Finset.offDiag_card, Nat.mul_sub_one]

/-- **Finite-domain $m(m-1)$ reduction**: on a finite public domain $K$ of cardinality $m$
($S \succeq 0$), all diagonal shifts $t_g(x, x) = 0$ drop out so the worst-case Mahalanobis
sensitivity equals the maximum over the $m(m-1)$ off-diagonal pairs $(x, y) \in K \times K$
with $x \ne y$. -/
theorem sSup_mahalanobis_finset_eq_offDiag (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Finset (EuclideanSpace ℝ (Fin d))) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    sSup ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' addRemoveSensitivitySet σ g (K : Set _)) =
      sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪twoPointShift σ g p.1 p.2, S⁻¹.toEuclideanLin (twoPointShift σ g p.1 p.2)⟫) ''
        ((offDiagPairs K : Finset _) : Set _)) := by
  rw [sSup_mahalanobis_addRemoveSensitivitySet_eq σ g (K : Set _) hS]
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ⟪twoPointShift σ g p.1 p.2, S⁻¹.toEuclideanLin (twoPointShift σ g p.1 p.2)⟫
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦
    inner_toEuclideanLin_nonneg hS.inv (twoPointShift σ g p.1 p.2)
  have hall_eq : {val | ∃ x ∈ (K : Set _), ∃ y ∈ (K : Set _), val = f (x, y)} =
      f '' ((K ×ˢ K : Finset _) : Set _) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  rw [hall_eq]
  by_cases hoff_empty : offDiagPairs K = ∅
  · rw [Finset.coe_eq_empty.mpr hoff_empty, Set.image_empty, Real.sSup_empty]
    by_cases hkk_empty : K ×ˢ K = ∅
    · rw [Finset.coe_eq_empty.mpr hkk_empty, Set.image_empty, Real.sSup_empty]
    · obtain ⟨⟨x, y⟩, hxy⟩ := Finset.nonempty_iff_ne_empty.mpr hkk_empty
      have himg_zero : f '' ((K ×ˢ K : Finset _) : Set _) = {0} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨⟨x, y⟩, hxy, ?_⟩, fun v hv ↦ ?_⟩
        · have hnot : (x, y) ∉ offDiagPairs K := hoff_empty ▸ Finset.notMem_empty _
          rw [mem_offDiagPairs] at hnot
          rw [Finset.mem_product] at hxy
          have h12 : x = y := by tauto
          simp [f, h12]
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := hv
          have hnot : (a, b) ∉ offDiagPairs K := hoff_empty ▸ Finset.notMem_empty _
          rw [mem_offDiagPairs] at hnot
          rw [Finset.mem_coe, Finset.mem_product] at hab
          have h12 : a = b := by tauto
          simp [f, h12]
      rw [himg_zero, csSup_singleton]
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hoff_empty
    have hoff_sub : offDiagPairs K ⊆ K ×ˢ K := fun p hp ↦
      Finset.mem_product.mpr ⟨(mem_offDiagPairs.mp hp).1, (mem_offDiagPairs.mp hp).2.1⟩
    have hoff_set_ne : ((offDiagPairs K : Finset _) : Set _).Nonempty := ⟨p₀, hp₀⟩
    have hkk_ne : ((K ×ˢ K : Finset _) : Set _).Nonempty := ⟨p₀, hoff_sub hp₀⟩
    have hbdd_all : BddAbove (f '' ((K ×ˢ K : Finset _) : Set _)) :=
      (K ×ˢ K).finite_toSet.image f |>.bddAbove
    have hbdd_off : BddAbove (f '' ((offDiagPairs K : Finset _) : Set _)) :=
      (offDiagPairs K).finite_toSet.image f |>.bddAbove
    refine le_antisymm ?_ (csSup_le_csSup hbdd_all (hoff_set_ne.image f)
      (Set.image_mono (Finset.coe_subset.mpr hoff_sub)))
    refine csSup_le (hkk_ne.image f) ?_
    rintro v ⟨⟨a, b⟩, hab, rfl⟩
    by_cases h12 : a = b
    · subst h12
      simp only [f, twoPointShift_self, map_zero, inner_zero_right]
      exact (hf_nonneg p₀).trans (le_csSup hbdd_off ⟨p₀, hp₀, rfl⟩)
    · rw [Finset.mem_coe, Finset.mem_product] at hab
      exact le_csSup hbdd_off ⟨(a, b), mem_offDiagPairs.mpr ⟨hab.1, hab.2, h12⟩, rfl⟩

private lemma tendsto_twoPointShift_line {σ : ℝ} (hσ : σ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun γ : ℝ ↦ twoPointShift σ (x + γ • (x - y)) x y) atTop (𝓝 (x - y)) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  have hnorm_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hden_pos : 0 < 2 * σ ^ 2 := by positivity
  have hratio : ∀ γ : ℝ,
      gaussianWeight σ (x + γ • (x - y)) x /
        (gaussianWeight σ (x + γ • (x - y)) x + gaussianWeight σ (x + γ • (x - y)) y) =
      (1 + Real.exp (-((2 * γ + 1) * ‖x - y‖ ^ 2 / (2 * σ ^ 2))))⁻¹ := fun γ ↦ by
    rw [gaussianWeight_def, gaussianWeight_def]
    have hx_sub : x + γ • (x - y) - x = γ • (x - y) := by module
    have hy_sub : x + γ • (x - y) - y = (γ + 1) • (x - y) := by module
    rw [hx_sub, hy_sub, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    set a := -(γ ^ 2 * ‖x - y‖ ^ 2) / (2 * σ ^ 2)
    set b := -((γ + 1) ^ 2 * ‖x - y‖ ^ 2) / (2 * σ ^ 2)
    have hba : b - a = -((2 * γ + 1) * ‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
      dsimp [a, b]
      ring
    have hexp_a : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    calc
      Real.exp a / (Real.exp a + Real.exp b)
        = Real.exp a / (Real.exp a * (1 + Real.exp (b - a))) := by
          congr 1
          rw [mul_add, mul_one, ← Real.exp_add, add_sub_cancel]
      _ = (1 + Real.exp (b - a))⁻¹ := by
          rw [div_mul_cancel_left₀ hexp_a, inv_eq_one_div]
      _ = _ := by rw [hba]
  have hexp_tendsto :
      Tendsto (fun γ : ℝ ↦ Real.exp (-((2 * γ + 1) * ‖x - y‖ ^ 2 / (2 * σ ^ 2)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun γ : ℝ ↦ (2 * γ + 1) * ‖x - y‖ ^ 2 / (2 * σ ^ 2)) atTop atTop :=
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
        hnorm_pos |>.atTop_div_const hden_pos
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  have hscalar : Tendsto (fun γ : ℝ ↦
      gaussianWeight σ (x + γ • (x - y)) x /
        (gaussianWeight σ (x + γ • (x - y)) x + gaussianWeight σ (x + γ • (x - y)) y))
      atTop (𝓝 1) := by
    simp_rw [hratio]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp_tendsto |>.inv₀ (by norm_num)
  simpa only [twoPointShift_def, one_smul] using hscalar.smul_const (x - y)

private lemma bddAbove_mahalanobis_diff_of_twoPointShift {σ : ℝ} (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef)
    (hbdd : BddAbove {val | ∃ x ∈ K, ∃ y ∈ K,
      val = ⟪twoPointShift σ g x y, B.toEuclideanLin (twoPointShift σ g x y)⟫}) :
    BddAbove {val | ∃ x ∈ K, ∃ y ∈ K, val = ⟪x - y, B.toEuclideanLin (x - y)⟫} := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪v, B.toEuclideanLin v⟫
  have hq_nonneg : ∀ v, 0 ≤ q v := inner_toEuclideanLin_nonneg hB
  have hq_add : ∀ u v, q (u + v) ≤ 2 * q u + 2 * q v := inner_toEuclideanLin_add_le hB
  have hq_neg : ∀ v, q (-v) = q v := fun v ↦ by simp [q]
  obtain ⟨M, hM⟩ := hbdd
  have hM_nonneg : 0 ≤ M := by
    have h0 : q (twoPointShift σ g x₀ x₀) ≤ M := hM ⟨x₀, hx₀, x₀, hx₀, rfl⟩
    simpa [q] using h0
  set w₀ := gaussianWeight σ g x₀
  have hw₀ : 0 < w₀ := gaussianWeight_pos σ g x₀
  set K_scale : ℝ := ((w₀ + 1) / w₀) ^ 2
  have hK_nonneg : 0 ≤ K_scale := sq_nonneg _
  refine ⟨4 * K_scale * M, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hanchor : ∀ z ∈ K, q (x₀ - z) ≤ K_scale * M := fun z hz ↦ by
    have hwz : gaussianWeight σ g z ≤ 1 := by
      rw [gaussianWeight_def, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hratio : w₀ / (w₀ + 1) ≤ w₀ / (w₀ + gaussianWeight σ g z) :=
      div_le_div_of_nonneg_left hw₀.le (add_pos hw₀ (gaussianWeight_pos σ g z)) (by linarith)
    have hratio_pos : 0 < w₀ / (w₀ + 1) := by positivity
    have htp : q (twoPointShift σ g x₀ z) =
        (w₀ / (w₀ + gaussianWeight σ g z)) ^ 2 * q (x₀ - z) := by
      dsimp [q, w₀]
      rw [twoPointShift_def, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hleM : q (twoPointShift σ g x₀ z) ≤ M := hM ⟨x₀, hx₀, z, hz, rfl⟩
    have hquad_le : (w₀ / (w₀ + 1)) ^ 2 * q (x₀ - z) ≤ M := by
      calc
        (w₀ / (w₀ + 1)) ^ 2 * q (x₀ - z)
          ≤ (w₀ / (w₀ + gaussianWeight σ g z)) ^ 2 * q (x₀ - z) := by
            gcongr
            exact hq_nonneg (x₀ - z)
        _ = q (twoPointShift σ g x₀ z) := htp.symm
        _ ≤ M := hleM
    calc
      q (x₀ - z) = K_scale * ((w₀ / (w₀ + 1)) ^ 2 * q (x₀ - z)) := by
        dsimp [K_scale]
        field_simp [hw₀.ne']
      _ ≤ K_scale * M := mul_le_mul_of_nonneg_left hquad_le hK_nonneg
  have hdecomp : x - y = -(x₀ - x) + (x₀ - y) := by abel
  calc
    q (x - y) = q (-(x₀ - x) + (x₀ - y)) := by rw [hdecomp]
    _ ≤ 2 * q (-(x₀ - x)) + 2 * q (x₀ - y) := hq_add _ _
    _ = 2 * q (x₀ - x) + 2 * q (x₀ - y) := by rw [hq_neg]
    _ ≤ 2 * (K_scale * M) + 2 * (K_scale * M) := by
        gcongr
        · exact hanchor x hx
        · exact hanchor y hy
    _ = 4 * K_scale * M := by ring

/-- **Corollary 1 (`\label{cor:allqueries}`, Eq. `eq:allg`)**: when a single positive-semidefinite
(or positive-definite) covariance $S$ must serve every query $g \in \mathbb{R}^d$ ($\sigma \ne 0$),
the worst-case Mahalanobis sensitivity across all queries and datasets equals the largest
Mahalanobis distance squared between two points of $K$:
$\sup_{g, D, k} s_k(g; D)^{\mathsf{T}} S^{-1} s_k(g; D) =
\sup_{x, y \in K} (x - y)^{\mathsf{T}} S^{-1} (x - y)$. -/
theorem iSup_sSup_mahalanobis_addRemoveSensitivitySet_eq {σ : ℝ} (hσ : σ ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin d))) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (⨆ g : EuclideanSpace ℝ (Fin d),
        sSup ((fun s ↦ ⟪s, S⁻¹.toEuclideanLin s⟫) '' addRemoveSensitivitySet σ g K)) =
      sSup {val | ∃ x ∈ K, ∃ y ∈ K, val = ⟪x - y, S⁻¹.toEuclideanLin (x - y)⟫} := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪v, S⁻¹.toEuclideanLin v⟫
  have hq_nonneg : ∀ v, 0 ≤ q v := inner_toEuclideanLin_nonneg hS.inv
  have hq_cont : Continuous q := by
    dsimp [q]
    exact continuous_id.inner S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  let Rset : Set ℝ := {val | ∃ x ∈ K, ∃ y ∈ K, val = q (x - y)}
  let Gfun : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun g ↦ sSup (q '' addRemoveSensitivitySet σ g K)
  have hG_eq : ∀ g, Gfun g = sSup {val | ∃ x ∈ K, ∃ y ∈ K, val = q (twoPointShift σ g x y)} :=
    fun g ↦ sSup_mahalanobis_addRemoveSensitivitySet_eq σ g K hS
  have hpt_le : ∀ g x y, q (twoPointShift σ g x y) ≤ q (x - y) := fun g x y ↦ by
    rw [twoPointShift_def]
    dsimp [q]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    set c := gaussianWeight σ g x / (gaussianWeight σ g x + gaussianWeight σ g y)
    have hc0 : 0 ≤ c := div_nonneg (gaussianWeight_nonneg σ g x)
      (add_nonneg (gaussianWeight_nonneg σ g x) (gaussianWeight_nonneg σ g y))
    have hc1 : c ≤ 1 := div_le_one_of_le₀
      (le_add_of_nonneg_right (gaussianWeight_nonneg σ g y))
      (add_nonneg (gaussianWeight_nonneg σ g x) (gaussianWeight_nonneg σ g y))
    have hcsq : c ^ 2 ≤ 1 := by nlinarith
    calc
      c * (c * q (x - y)) = c ^ 2 * q (x - y) := by ring
      _ ≤ 1 * q (x - y) := mul_le_mul_of_nonneg_right hcsq (hq_nonneg (x - y))
      _ = q (x - y) := one_mul _
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hG0 : ∀ g, Gfun g = 0 := fun g ↦ by
      rw [hG_eq g]
      simp
    have hR0 : Rset = ∅ := by
      ext v
      simp [Rset]
    change (⨆ g, Gfun g) = sSup Rset
    simp_rw [hG0]
    rw [hR0, Real.sSup_empty, ciSup_const]
  · have hR_ne : Rset.Nonempty := ⟨q (x₀ - x₀), x₀, hx₀, x₀, hx₀, rfl⟩
    by_cases hbdd_R : BddAbove Rset
    · have hG_le : ∀ g, Gfun g ≤ sSup Rset := fun g ↦ by
        rw [hG_eq g]
        refine csSup_le ⟨q (twoPointShift σ g x₀ x₀), x₀, hx₀, x₀, hx₀, rfl⟩ ?_
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact (hpt_le g x y).trans (le_csSup hbdd_R ⟨x, hx, y, hy, rfl⟩)
      have hbdd_G : BddAbove (Set.range Gfun) :=
        ⟨sSup Rset, by rintro _ ⟨g, rfl⟩; exact hG_le g⟩
      refine le_antisymm (ciSup_le hG_le) (csSup_le hR_ne ?_)
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hlim : Tendsto (fun γ : ℝ ↦ q (twoPointShift σ (x + γ • (x - y)) x y))
          atTop (𝓝 (q (x - y))) :=
        hq_cont.continuousAt.tendsto.comp (tendsto_twoPointShift_line hσ x y)
      refine le_of_tendsto hlim (Eventually.of_forall fun γ ↦ ?_)
      have hle_G : q (twoPointShift σ (x + γ • (x - y)) x y) ≤ Gfun (x + γ • (x - y)) := by
        rw [hG_eq]
        have hbdd_g : BddAbove {val | ∃ a ∈ K, ∃ b ∈ K,
            val = q (twoPointShift σ (x + γ • (x - y)) a b)} :=
          ⟨sSup Rset, by
            rintro _ ⟨a, ha, b, hb, rfl⟩
            exact (hpt_le _ a b).trans (le_csSup hbdd_R ⟨a, ha, b, hb, rfl⟩)⟩
        exact le_csSup hbdd_g ⟨x, hx, y, hy, rfl⟩
      exact hle_G.trans (le_ciSup hbdd_G (x + γ • (x - y)))
    · have hG0 : ∀ g, Gfun g = 0 := fun g ↦ by
        rw [hG_eq g]
        have hnb_g : ¬ BddAbove {val | ∃ x ∈ K, ∃ y ∈ K, val = q (twoPointShift σ g x y)} :=
          fun hg ↦ hbdd_R (bddAbove_mahalanobis_diff_of_twoPointShift g hx₀ hS.inv hg)
        exact Real.sSup_of_not_bddAbove hnb_g
      change (⨆ g, Gfun g) = sSup Rset
      simp_rw [hG0]
      rw [Real.sSup_of_not_bddAbove hbdd_R, ciSup_const]

end TwoRecordAndUniform

/-! ### 4. Closed symmetric convex-hull invariance and boundedness -/

section HullInvarianceAndBoundedness

variable {d : ℕ}

/-- Continuity preserves the supremum under topological closure when the base set is nonempty and
bounded above (or unbounded on both). -/
theorem sSup_image_closure_of_continuous {E : Type*} [TopologicalSpace E]
    (S : Set E) {f : E → ℝ} (hf : Continuous f) :
    sSup (f '' closure S) = sSup (f '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hbdd : BddAbove (f '' S)
  · obtain ⟨M, hM⟩ := hbdd
    have hM_cl : ∀ y ∈ f '' closure S, y ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((isClosed_Iic.preimage hf).closure_subset_iff.mpr fun a ha ↦ hM ⟨a, ha, rfl⟩) hx
    have hbdd_cl : BddAbove (f '' closure S) := ⟨M, hM_cl⟩
    exact le_antisymm
      (csSup_le ((hne.mono subset_closure).image f) fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        exact ((isClosed_Iic.preimage hf).closure_subset_iff.mpr
          fun a ha ↦ le_csSup ⟨M, hM⟩ ⟨a, ha, rfl⟩) hx)
      (csSup_le_csSup hbdd_cl (hne.image f) (Set.image_mono subset_closure))
  · have hnb : ¬ BddAbove (f '' closure S) := fun h ↦
      hbdd (h.mono (Set.image_mono subset_closure))
    rw [Real.sSup_of_not_bddAbove hnb, Real.sSup_of_not_bddAbove hbdd]

/-- Mahalanobis supremum invariance under replacing a sensitivity set by any set with the same
closed symmetric convex hull. -/
theorem sSup_mahalanobis_eq_of_closure_convexHull_symm_eq
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : closure (convexHull ℝ (S₁ ∪ -S₁)) = closure (convexHull ℝ (S₂ ∪ -S₂))) :
    sSup ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' S₁) =
      sSup ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' S₂) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ ⟪s, B.toEuclideanLin s⟫
  have hq_cont : Continuous q :=
    continuous_id.inner B.toEuclideanLin.toContinuousLinearMap.continuous
  have hq_conv : ConvexOn ℝ Set.univ q := convexOn_inner_toEuclideanLin hB
  have himg_symm : ∀ S : Set (EuclideanSpace ℝ (Fin d)), q '' (S ∪ -S) = q '' S := by
    intro S
    ext y
    simp only [Set.mem_image, Set.mem_union, Set.mem_neg, q]
    constructor
    · rintro ⟨v, hv | hv_neg, rfl⟩
      · exact ⟨v, hv, rfl⟩
      · refine ⟨-v, hv_neg, ?_⟩
        simp
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, Or.inl hv, rfl⟩
  have heq_set : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      sSup (q '' closure (convexHull ℝ (S ∪ -S))) = sSup (q '' S) := by
    intro S
    rw [sSup_image_closure_of_continuous _ hq_cont,
      sSup_image_convexHull _ (hq_conv.subset (Set.subset_univ _) (convex_convexHull ℝ _)),
      himg_symm S]
  rw [← heq_set S₁, hclosed, heq_set S₂]

/-- On a bounded domain `K`, every vector in `addRemoveSensitivitySet σ g K` has norm at most
`Metric.diam K`. -/
lemma norm_le_diam_of_mem_addRemoveSensitivitySet {σ : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ addRemoveSensitivitySet σ g K) :
    ‖s‖ ≤ Metric.diam K := by
  obtain ⟨D, hDK, hcard, x, hx, rfl | rfl⟩ := (mem_addRemoveSensitivitySet_iff σ g K s).mp hs
  · have herase : D.erase x ≠ 0 := by
      intro h0
      have hsub := Multiset.card_erase_add_one hx
      rw [h0, Multiset.card_zero] at hsub
      omega
    have hle := norm_deletionShift_le σ g hK hDK hx herase
    have hr_le : gaussianWeight σ g x / totalWeight σ g D ≤ 1 := by
      obtain ⟨D', hD'⟩ := Multiset.exists_cons_of_mem hx
      have htot_pos : 0 < totalWeight σ g D := by
        rw [hD']
        exact totalWeight_pos σ g Multiset.cons_ne_zero
      refine div_le_one_of_le₀ ?_ htot_pos.le
      rw [hD', totalWeight_cons]
      exact le_add_of_nonneg_right (totalWeight_nonneg σ g D')
    exact hle.trans (mul_le_of_le_one_left Metric.diam_nonneg hr_le)
  · rw [norm_neg]
    have herase : D.erase x ≠ 0 := by
      intro h0
      have hsub := Multiset.card_erase_add_one hx
      rw [h0, Multiset.card_zero] at hsub
      omega
    have hle := norm_deletionShift_le σ g hK hDK hx herase
    have hr_le : gaussianWeight σ g x / totalWeight σ g D ≤ 1 := by
      obtain ⟨D', hD'⟩ := Multiset.exists_cons_of_mem hx
      have htot_pos : 0 < totalWeight σ g D := by
        rw [hD']
        exact totalWeight_pos σ g Multiset.cons_ne_zero
      refine div_le_one_of_le₀ ?_ htot_pos.le
      rw [hD', totalWeight_cons]
      exact le_add_of_nonneg_right (totalWeight_nonneg σ g D')
    exact hle.trans (mul_le_of_le_one_left Metric.diam_nonneg hr_le)

/-- For any bounded domain `K` and matrix `B`, `{⟪s, B s⟫ | s ∈ S}` is bounded above whenever
`S` is bounded in norm. -/
lemma bddAbove_mahalanobis_of_bounded {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) (B : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let T := B.toEuclideanLin.toContinuousLinearMap
  refine ⟨‖T‖ * R ^ 2, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs_norm : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hs
  calc ⟪s, T s⟫ ≤ |⟪s, T s⟫| := le_abs_self _
    _ ≤ ‖s‖ * ‖T s‖ := abs_real_inner_le_norm s (T s)
    _ ≤ ‖s‖ * (‖T‖ * ‖s‖) := mul_le_mul_of_nonneg_left (T.le_opNorm s) (norm_nonneg s)
    _ = ‖T‖ * ‖s‖ ^ 2 := by ring
    _ ≤ ‖T‖ * R ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg s) hs_norm 2) (norm_nonneg T)

/-- On a bounded domain `K`, `addRemoveSensitivitySet σ g K` is bounded. -/
lemma isBounded_addRemoveSensitivitySet (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K) :
    Bornology.IsBounded (addRemoveSensitivitySet σ g K) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨Metric.diam K, fun s hs ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_diam_of_mem_addRemoveSensitivitySet hK hs

/-- On a bounded domain `K`, `replacementSensitivitySet σ g K` is bounded. -/
lemma isBounded_replacementSensitivitySet (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K) :
    Bornology.IsBounded (replacementSensitivitySet σ g K) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨2 * Metric.diam K, fun s hs ↦ ?_⟩
  rw [replacementSensitivitySet_eq_image_adjacent] at hs
  obtain ⟨D, D', hadj, rfl⟩ := hs
  obtain ⟨s₁, hs₁, s₂, hs₂, heq⟩ := replacement_sub_eq_add_deletionShifts σ g hadj
  rw [heq, Metric.mem_closedBall, dist_zero_right]
  calc ‖s₁ + s₂‖ ≤ ‖s₁‖ + ‖s₂‖ := norm_add_le s₁ s₂
    _ ≤ Metric.diam K + Metric.diam K :=
        add_le_add (norm_le_diam_of_mem_addRemoveSensitivitySet hK hs₁)
          (norm_le_diam_of_mem_addRemoveSensitivitySet hK hs₂)
    _ = 2 * Metric.diam K := by ring

/-- On a bounded domain `K`, the add/remove Mahalanobis sensitivity set is bounded above. -/
lemma bddAbove_mahalanobis_addRemoveSensitivitySet (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' addRemoveSensitivitySet σ g K) :=
  bddAbove_mahalanobis_of_bounded (isBounded_addRemoveSensitivitySet σ g hK) B

/-- On a bounded domain `K`, the replacement Mahalanobis sensitivity set is bounded above. -/
lemma bddAbove_mahalanobis_replacementSensitivitySet (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove ((fun s ↦ ⟪s, B.toEuclideanLin s⟫) '' replacementSensitivitySet σ g K) :=
  bddAbove_mahalanobis_of_bounded (isBounded_replacementSensitivitySet σ g hK) B

end HullInvarianceAndBoundedness

end Papers.arxiv_2610_28991
