module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import Papers.arxiv_2606_23887.CarterLength

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Carter Roots, Bipartitioned Reflections, and Carter Matrices

This module formalizes Carter-root decompositions `\sigma = \sigma_+ \sigma_-`, the Carter matrix
`K`, the intermediate equations `(\ref{opposite-equation})`, `(\ref{summation-equation})`, and
`(\ref{square-equation})`, and Carter's Lemma 3 (`CarterRoots.linearIndependent`) from Section 2
of Martin T. Luu, *Weyl orbit particles* (`arXiv:2606.23887`, `JPA-Toda-mathematics-revised.tex`).

## Main declarations

* `Papers.arxiv_2606_23887.CarterRoots`: bipartitioned Carter roots `\xi_1, \dots, \xi_r`
  for `\sigma = \sigma_+ \sigma_-`.
* `Papers.arxiv_2606_23887.CarterRoots.carterMatrix`: the Carter matrix `K_{i,j}`.
* `Papers.arxiv_2606_23887.CarterRoots.admissibleWeight`: admissible-diagram multiplicity
  `N_{i,j} = K_{i,j} K_{j,i}`.
* `Papers.arxiv_2606_23887.CarterRoots.isDottedCarterEdge`: positive off-diagonal pairing
  indicator for Carter diagrams.
* `Papers.arxiv_2606_23887.CarterRoots.sigmaPlus_add_sigmaMinus_sq`: equation
  `(\ref{square-equation})`, `(\sigma_+ + \sigma_-)^2 = 2 + \sigma + \sigma^{-1}`.
* `Papers.arxiv_2606_23887.CarterRoots.linearIndependent`,
  `Papers.arxiv_2606_23887.CarterRoots.basis`: basis of Carter roots when `l(\sigma) = r`.

## Source correspondence

* Carter roots and Carter matrix (`JPA-Toda-mathematics-revised.tex:119-126,145-150`):
  `CarterRoots`, `CarterRoots.carterMatrix`, `CarterRoots.carterMatrix_eq_two_mul_form_div`,
  `CarterRoots.admissibleWeight`, `CarterRoots.isDottedCarterEdge`.
* Proof equations `(\ref{opposite-equation})`, `(\ref{summation-equation})`,
  `(\ref{square-equation})` (`JPA-Toda-mathematics-revised.tex:186-244`):
  `CarterRoots.sigmaPlus_root_of_not_isPlus`, `CarterRoots.sigmaMinus_root_of_isPlus`,
  `CarterRoots.sigmaPlus_add_sigmaMinus_root`, `CarterRoots.sigmaPlus_add_sigmaMinus_sq`.
* Carter's Lemma 3 (`JPA-Toda-mathematics-revised.tex:124`): `CarterRoots.linearIndependent`,
  `CarterRoots.basis`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex Matrix RootPairing Submodule
open scoped Matrix

/-! ### 1. Carter Roots, Bipartitioned Reflections, and Carter Matrices -/

section CarterRootsDef

/-- A bipartitioned system of Carter roots `\xi_1, \dots, \xi_r`
(`r = \mathrm{finrank}_\mathbb{C} M`) for a Weyl group element `\sigma = \sigma_+ \sigma_-`, where
`\sigma_\pm = \prod r_{\xi^\pm_i}` factors into commuting reflections in mutually orthogonal
roots (`JPA-Toda-mathematics-revised.tex:119-125`). -/
@[ext]
structure CarterRoots {ι M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N) (σ : P.weylGroup) where
  /-- Root indices `\xi_1, \dots, \xi_r` ordered arbitrarily on `Fin (finrank ℂ M)`. -/
  idx : Fin (Module.finrank ℂ M) → ι
  /-- Bipartition sign: `true` for `\xi^+` (`c_i = +1`), `false` for `\xi^-` (`c_i = -1`). -/
  isPlus : Fin (Module.finrank ℂ M) → Bool
  /-- Roots carrying the same bipartition sign are mutually orthogonal. -/
  ortho_of_eq : ∀ {i j : Fin (Module.finrank ℂ M)},
    i ≠ j → isPlus i = isPlus j → P.pairing (idx i) (idx j) = 0
  /-- Factorization `\sigma = \sigma_+ \sigma_-`. -/
  prod_eq :
    (((List.finRange (Module.finrank ℂ M)).filter fun i ↦ isPlus i).map
        fun i ↦ RootPairing.weylGroup.ofIdx P (idx i)).prod *
    (((List.finRange (Module.finrank ℂ M)).filter fun i ↦ !isPlus i).map
        fun i ↦ RootPairing.weylGroup.ofIdx P (idx i)).prod = σ

namespace CarterRoots

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} {σ : P.weylGroup}

/-- The `+`-part `\sigma_+ = \prod_{c_i = +1} r_{\xi_i}` of a Carter root decomposition. -/
noncomputable def sigmaPlus (cr : CarterRoots P σ) : P.weylGroup :=
  (((List.finRange (Module.finrank ℂ M)).filter fun i ↦ cr.isPlus i).map
    fun i ↦ RootPairing.weylGroup.ofIdx P (cr.idx i)).prod

/-- The `-`-part `\sigma_- = \prod_{c_i = -1} r_{\xi_i}` of a Carter root decomposition. -/
noncomputable def sigmaMinus (cr : CarterRoots P σ) : P.weylGroup :=
  (((List.finRange (Module.finrank ℂ M)).filter fun i ↦ !cr.isPlus i).map
    fun i ↦ RootPairing.weylGroup.ofIdx P (cr.idx i)).prod

theorem sigmaPlus_def (cr : CarterRoots P σ) :
    cr.sigmaPlus = (((List.finRange (Module.finrank ℂ M)).filter fun i ↦ cr.isPlus i).map
      fun i ↦ RootPairing.weylGroup.ofIdx P (cr.idx i)).prod :=
  rfl

theorem sigmaMinus_def (cr : CarterRoots P σ) :
    cr.sigmaMinus = (((List.finRange (Module.finrank ℂ M)).filter fun i ↦ !cr.isPlus i).map
      fun i ↦ RootPairing.weylGroup.ofIdx P (cr.idx i)).prod :=
  rfl

theorem sigmaPlus_mul_sigmaMinus (cr : CarterRoots P σ) :
    cr.sigmaPlus * cr.sigmaMinus = σ :=
  cr.prod_eq

/-- Bipartition sign `c_i \in \{+1, -1\}` as a complex scalar. -/
def sign (cr : CarterRoots P σ) (i : Fin (Module.finrank ℂ M)) : ℂ :=
  if cr.isPlus i then 1 else -1

theorem sign_def (cr : CarterRoots P σ) (i : Fin (Module.finrank ℂ M)) :
    cr.sign i = if cr.isPlus i then 1 else -1 :=
  rfl

@[simp, grind =]
theorem sign_pos (cr : CarterRoots P σ) {i : Fin (Module.finrank ℂ M)}
    (hi : cr.isPlus i = true) : cr.sign i = 1 := by
  simp [sign_def, hi]

@[simp, grind =]
theorem sign_neg (cr : CarterRoots P σ) {i : Fin (Module.finrank ℂ M)}
    (hi : cr.isPlus i = false) : cr.sign i = -1 := by
  simp [sign_def, hi]

@[simp]
theorem sign_sq (cr : CarterRoots P σ) (i : Fin (Module.finrank ℂ M)) :
    cr.sign i ^ 2 = 1 := by
  by_cases h : cr.isPlus i <;> simp [h]

theorem sign_ne_zero (cr : CarterRoots P σ) (i : Fin (Module.finrank ℂ M)) :
    cr.sign i ≠ 0 := by
  by_cases h : cr.isPlus i <;> simp [h]

/-- The **Carter matrix** `K` associated with Carter roots `\xi_1, \dots, \xi_r`, given by
`K_{i,j} = \langle \xi_i, \xi_j^\vee \rangle = 2 B(\xi_i, \xi_j) / B(\xi_j, \xi_j)`
(`JPA-Toda-mathematics-revised.tex:125-126`). -/
noncomputable def carterMatrix (cr : CarterRoots P σ) :
    Matrix (Fin (Module.finrank ℂ M)) (Fin (Module.finrank ℂ M)) ℂ :=
  Matrix.of fun i j ↦ P.pairing (cr.idx i) (cr.idx j)

@[simp, grind =]
theorem carterMatrix_apply (cr : CarterRoots P σ) (i j : Fin (Module.finrank ℂ M)) :
    cr.carterMatrix i j = P.pairing (cr.idx i) (cr.idx j) :=
  rfl

theorem carterMatrix_diag (cr : CarterRoots P σ) (i : Fin (Module.finrank ℂ M)) :
    cr.carterMatrix i i = 2 :=
  P.pairing_same (cr.idx i)

theorem carterMatrix_eq_zero_of_ne_of_sign_eq (cr : CarterRoots P σ)
    {i j : Fin (Module.finrank ℂ M)} (hij : i ≠ j) (hs : cr.isPlus i = cr.isPlus j) :
    cr.carterMatrix i j = 0 :=
  cr.ortho_of_eq hij hs

/-- Relation `K_{i,j} = 2 B(\xi_i, \xi_j) / B(\xi_j, \xi_j)` for any invariant bilinear form
`B : P.InvariantForm` (`JPA-Toda-mathematics-revised.tex:125-126`). -/
theorem carterMatrix_eq_two_mul_form_div (cr : CarterRoots P σ) (B : P.InvariantForm)
    (i j : Fin (Module.finrank ℂ M)) :
    cr.carterMatrix i j =
      2 * B.form (P.root (cr.idx i)) (P.root (cr.idx j)) /
        B.form (P.root (cr.idx j)) (P.root (cr.idx j)) := by
  have htwo := B.two_mul_apply_root_root (cr.idx i) (cr.idx j)
  have hne : B.form (P.root (cr.idx j)) (P.root (cr.idx j)) ≠ 0 := B.ne_zero (cr.idx j)
  rw [carterMatrix_apply]
  field_simp
  exact htwo.symm

/-- Admissible-diagram edge multiplicity `N_{i,j} = K_{i,j} K_{j,i}` between vertices `i` and `j`
(`JPA-Toda-mathematics-revised.tex:146`). -/
noncomputable def admissibleWeight (cr : CarterRoots P σ) (i j : Fin (Module.finrank ℂ M)) : ℂ :=
  cr.carterMatrix i j * cr.carterMatrix j i

theorem admissibleWeight_def (cr : CarterRoots P σ) (i j : Fin (Module.finrank ℂ M)) :
    cr.admissibleWeight i j = cr.carterMatrix i j * cr.carterMatrix j i :=
  rfl

/-- Predicate recording whether the edge `(i, j)` of the Carter diagram is dotted, i.e., `i \ne j`
and the pairing `K_{i,j}` is positive (`JPA-Toda-mathematics-revised.tex:149`). -/
def isDottedCarterEdge [P.IsCrystallographic] (cr : CarterRoots P σ)
    (i j : Fin (Module.finrank ℂ M)) : Prop :=
  i ≠ j ∧ 0 < P.pairingIn ℤ (cr.idx i) (cr.idx j)

theorem isDottedCarterEdge_def [P.IsCrystallographic] (cr : CarterRoots P σ)
    (i j : Fin (Module.finrank ℂ M)) :
    cr.isDottedCarterEdge i j ↔ i ≠ j ∧ 0 < P.pairingIn ℤ (cr.idx i) (cr.idx j) :=
  Iff.rfl

end CarterRoots

end CarterRootsDef

/-! ### 2. Orthogonal Reflection-List Calculus and Linear Independence -/

section OrthoReflectionList

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} {σ : P.weylGroup}

private lemma pairwise_orthogonal_list_prod_sq (l : List ι)
    (hortho : l.Pairwise (fun a b ↦ P.IsOrthogonal a b)) :
    (l.map (RootPairing.weylGroup.ofIdx P)).prod *
      (l.map (RootPairing.weylGroup.ofIdx P)).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hortho
    have hcomm : Commute (RootPairing.weylGroup.ofIdx P a)
        (l.map (RootPairing.weylGroup.ofIdx P)).prod := by
      refine Commute.list_prod_right _ _ fun w hw ↦ ?_
      rw [List.mem_map] at hw
      obtain ⟨b, hb, rfl⟩ := hw
      exact RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal (P := P) (hortho.1 b hb)
    simp only [List.map_cons, List.prod_cons]
    have h1 : RootPairing.weylGroup.ofIdx P a *
        (l.map (RootPairing.weylGroup.ofIdx P)).prod *
        (RootPairing.weylGroup.ofIdx P a *
        (l.map (RootPairing.weylGroup.ofIdx P)).prod) =
        (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P a) *
          ((l.map (RootPairing.weylGroup.ofIdx P)).prod *
            (l.map (RootPairing.weylGroup.ofIdx P)).prod) := by
      rw [mul_assoc (RootPairing.weylGroup.ofIdx P a),
        ← mul_assoc ((l.map _).prod) (RootPairing.weylGroup.ofIdx P a) _,
        ← hcomm.eq]
      simp only [mul_assoc]
    rw [h1, RootPairing.weylGroup.ofIdx_mul_self, ih hortho.2, mul_one]

private lemma reflection_sum_eq_self_of_isOrthogonal (a : ι) (y : M) :
    ∀ l : List ι, (∀ x ∈ l, P.IsOrthogonal a x) →
      P.reflection a (l.map fun b ↦ P.coroot' b y • P.root b).sum =
        (l.map fun b ↦ P.coroot' b y • P.root b).sum := by
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    intro hortho
    rw [List.map_cons, List.sum_cons, map_add, map_smul]
    have hba : P.IsOrthogonal b a := (hortho b (by simp)).symm
    rw [hba.reflection_apply_left, ih fun x hx ↦ hortho x (by simp [hx])]

private lemma pairwise_orthogonal_list_prod_smul (l : List ι)
    (hortho : l.Pairwise (fun a b ↦ P.IsOrthogonal a b)) (y : M) :
    (l.map (RootPairing.weylGroup.ofIdx P)).prod • y =
      y - (l.map fun a ↦ P.coroot' a y • P.root a).sum := by
  induction l generalizing y with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hortho
    simp only [List.map_cons, List.prod_cons, mul_smul, ih hortho.2 y,
      List.sum_cons]
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul, map_sub,
      reflection_sum_eq_self_of_isOrthogonal a y l hortho.1, P.reflection_apply]
    abel

private lemma filter_pairwise_ortho (cr : CarterRoots P σ) (b : Bool) :
    (((List.finRange (Module.finrank ℂ M)).filter fun i ↦ cr.isPlus i == b).map cr.idx).Pairwise
      (fun u v ↦ P.IsOrthogonal u v) := by
  have hnodup : ((List.finRange (Module.finrank ℂ M)).filter fun i ↦ cr.isPlus i == b).Nodup :=
    (List.nodup_finRange _).filter _
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hnodup)
  intro i j hi hj hij
  rw [List.mem_filter, beq_iff_eq] at hi hj
  exact P.isOrthogonal_iff_pairing_eq_zero.mpr (cr.ortho_of_eq hij (hi.2.trans hj.2.symm))

private lemma list_map_filter_sum {β : Type*} [AddCommMonoid β] (n : ℕ) (p : Fin n → Bool)
    (f : Fin n → β) :
    (((List.finRange n).filter fun i ↦ p i).map f).sum =
      ∑ i : Fin n with p i, f i := by
  classical
  have hnd : ((List.finRange n).filter fun i ↦ p i).Nodup := (List.nodup_finRange n).filter _
  have h1 : (((List.finRange n).filter fun i ↦ p i).map f).sum =
      ∑ i ∈ ((List.finRange n).filter fun i ↦ p i).toFinset, f i :=
    (List.sum_toFinset f hnd).symm
  rw [h1]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

namespace CarterRoots

@[simp]
theorem sigmaPlus_mul_self (cr : CarterRoots P σ) : cr.sigmaPlus * cr.sigmaPlus = 1 := by
  rw [sigmaPlus_def]
  have h := filter_pairwise_ortho cr true
  simp only [beq_true] at h
  simpa [List.map_map, Function.comp_def] using pairwise_orthogonal_list_prod_sq _ h

@[simp]
theorem sigmaMinus_mul_self (cr : CarterRoots P σ) : cr.sigmaMinus * cr.sigmaMinus = 1 := by
  rw [sigmaMinus_def]
  have h := filter_pairwise_ortho cr false
  simp only [beq_false] at h
  simpa [List.map_map, Function.comp_def] using pairwise_orthogonal_list_prod_sq _ h

@[simp]
theorem sigmaPlus_inv (cr : CarterRoots P σ) : cr.sigmaPlus⁻¹ = cr.sigmaPlus :=
  (mul_eq_one_iff_eq_inv.mp cr.sigmaPlus_mul_self).symm

@[simp]
theorem sigmaMinus_inv (cr : CarterRoots P σ) : cr.sigmaMinus⁻¹ = cr.sigmaMinus :=
  (mul_eq_one_iff_eq_inv.mp cr.sigmaMinus_mul_self).symm

theorem sigmaPlus_smul_self (cr : CarterRoots P σ) (x : M) :
    cr.sigmaPlus • (cr.sigmaPlus • x) = x := by
  rw [← mul_smul, cr.sigmaPlus_mul_self, one_smul]

theorem sigmaMinus_smul_self (cr : CarterRoots P σ) (x : M) :
    cr.sigmaMinus • (cr.sigmaMinus • x) = x := by
  rw [← mul_smul, cr.sigmaMinus_mul_self, one_smul]

/-- Equation `(\ref{square-equation})`: `(\sigma_+ + \sigma_-)^2 = 2 + \sigma + \sigma^{-1}`
(`JPA-Toda-mathematics-revised.tex:241-244`). -/
theorem sigmaPlus_add_sigmaMinus_sq (cr : CarterRoots P σ) :
    (P.weylGroupRootRep cr.sigmaPlus + P.weylGroupRootRep cr.sigmaMinus) ^ 2 =
      2 • (1 : Module.End ℂ M) + P.weylGroupRootRep σ + P.weylGroupRootRep σ⁻¹ := by
  have h1 : P.weylGroupRootRep cr.sigmaPlus * P.weylGroupRootRep cr.sigmaPlus = 1 := by
    rw [← map_mul, cr.sigmaPlus_mul_self, map_one]
  have h2 : P.weylGroupRootRep cr.sigmaMinus * P.weylGroupRootRep cr.sigmaMinus = 1 := by
    rw [← map_mul, cr.sigmaMinus_mul_self, map_one]
  have h12 : P.weylGroupRootRep cr.sigmaPlus * P.weylGroupRootRep cr.sigmaMinus =
      P.weylGroupRootRep σ := by
    rw [← map_mul, cr.sigmaPlus_mul_sigmaMinus]
  have hinv : σ⁻¹ = cr.sigmaMinus * cr.sigmaPlus := by
    conv_lhs => rw [← cr.sigmaPlus_mul_sigmaMinus]
    rw [_root_.mul_inv_rev, cr.sigmaPlus_inv, cr.sigmaMinus_inv]
  have h21 : P.weylGroupRootRep cr.sigmaMinus * P.weylGroupRootRep cr.sigmaPlus =
      P.weylGroupRootRep σ⁻¹ := by
    rw [hinv, map_mul]
  rw [sq, add_mul, mul_add, mul_add, h1, h2, h12, h21, two_smul]
  abel

private lemma sigmaPart_smul_eq (cr : CarterRoots P σ) (b : Bool) (y : M) :
    ((((List.finRange (Module.finrank ℂ M)).filter fun i ↦ cr.isPlus i == b).map
        fun i ↦ RootPairing.weylGroup.ofIdx P (cr.idx i)).prod) • y =
      y - ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
        P.coroot' (cr.idx i) y • P.root (cr.idx i) := by
  have h := pairwise_orthogonal_list_prod_smul _ (filter_pairwise_ortho cr b) y
  simp only [List.map_map, Function.comp_def] at h
  rw [h, list_map_filter_sum _ (fun i ↦ cr.isPlus i == b)
    (fun i ↦ P.coroot' (cr.idx i) y • P.root (cr.idx i))]

theorem sigmaPlus_smul (cr : CarterRoots P σ) (y : M) :
    cr.sigmaPlus • y =
      y - ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i,
        P.coroot' (cr.idx i) y • P.root (cr.idx i) := by
  rw [sigmaPlus_def]
  have h := sigmaPart_smul_eq cr true y
  simpa only [beq_true] using h

theorem sigmaMinus_smul (cr : CarterRoots P σ) (y : M) :
    cr.sigmaMinus • y =
      y - ∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i,
        P.coroot' (cr.idx i) y • P.root (cr.idx i) := by
  rw [sigmaMinus_def]
  have h := sigmaPart_smul_eq cr false y
  simpa only [beq_false, Bool.not_eq_true'] using h

private lemma sigmaPart_root_of_eq (cr : CarterRoots P σ) (b : Bool)
    {j : Fin (Module.finrank ℂ M)} (hj : cr.isPlus j = b) :
    ((((List.finRange (Module.finrank ℂ M)).filter fun i ↦ cr.isPlus i == b).map
        fun i ↦ RootPairing.weylGroup.ofIdx P (cr.idx i)).prod) • P.root (cr.idx j) =
      -P.root (cr.idx j) := by
  classical
  rw [sigmaPart_smul_eq]
  have hterm : (∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i == b,
      P.coroot' (cr.idx i) (P.root (cr.idx j)) • P.root (cr.idx i)) =
      (2 : ℂ) • P.root (cr.idx j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi
      simp [P.root_coroot'_eq_pairing, cr.ortho_of_eq hij.symm (hj.trans hi.symm)]
    · intro hj'
      simp [hj] at hj'
  rw [hterm]
  module

/-- Equation `(\ref{opposite-equation})` for `\sigma_+`:
`\sigma_+ \xi_j = -\xi_j` when `j \in +`. -/
theorem sigmaPlus_root_of_isPlus (cr : CarterRoots P σ) {j : Fin (Module.finrank ℂ M)}
    (hj : cr.isPlus j = true) :
    cr.sigmaPlus • P.root (cr.idx j) = -P.root (cr.idx j) := by
  simpa only [sigmaPlus_def, beq_true] using sigmaPart_root_of_eq cr true hj

/-- Equation `(\ref{opposite-equation})` for `\sigma_-`:
`\sigma_- \xi_j = -\xi_j` when `j \in -`. -/
theorem sigmaMinus_root_of_not_isPlus (cr : CarterRoots P σ) {j : Fin (Module.finrank ℂ M)}
    (hj : cr.isPlus j = false) :
    cr.sigmaMinus • P.root (cr.idx j) = -P.root (cr.idx j) := by
  simpa only [sigmaMinus_def, beq_false, Bool.not_eq_true'] using sigmaPart_root_of_eq cr false hj

/-- Equation `(\ref{opposite-equation})` for `\sigma_+` on `j \in -`:
`\sigma_+ \xi_j = \xi_j - \sum_{i \in +} K_{j,i} \xi_i`. -/
theorem sigmaPlus_root_of_not_isPlus (cr : CarterRoots P σ) {j : Fin (Module.finrank ℂ M)}
    (_hj : cr.isPlus j = false) :
    cr.sigmaPlus • P.root (cr.idx j) =
      P.root (cr.idx j) -
        ∑ i : Fin (Module.finrank ℂ M) with cr.isPlus i,
          cr.carterMatrix j i • P.root (cr.idx i) := by
  rw [cr.sigmaPlus_smul]
  simp only [P.root_coroot'_eq_pairing, carterMatrix_apply]

/-- Equation `(\ref{opposite-equation})` for `\sigma_-` on `j \in +`:
`\sigma_- \xi_j = \xi_j - \sum_{i \in -} K_{j,i} \xi_i`. -/
theorem sigmaMinus_root_of_isPlus (cr : CarterRoots P σ) {j : Fin (Module.finrank ℂ M)}
    (_hj : cr.isPlus j = true) :
    cr.sigmaMinus • P.root (cr.idx j) =
      P.root (cr.idx j) -
        ∑ i : Fin (Module.finrank ℂ M) with !cr.isPlus i,
          cr.carterMatrix j i • P.root (cr.idx i) := by
  rw [cr.sigmaMinus_smul]
  simp only [P.root_coroot'_eq_pairing, carterMatrix_apply]

/-- Equation `(\ref{summation-equation})`: `(\sigma_+ + \sigma_-)(\xi_i) =
\sum_j (2\delta_{i,j} - K_{i,j}) \xi_j` (`JPA-Toda-mathematics-revised.tex:196-200`). -/
theorem sigmaPlus_add_sigmaMinus_root (cr : CarterRoots P σ) (i : Fin (Module.finrank ℂ M)) :
    (P.weylGroupRootRep cr.sigmaPlus + P.weylGroupRootRep cr.sigmaMinus) (P.root (cr.idx i)) =
      ∑ j : Fin (Module.finrank ℂ M),
        ((if i = j then (2 : ℂ) else 0) - cr.carterMatrix i j) • P.root (cr.idx j) := by
  classical
  have splitSum :
      (∑ j : Fin (Module.finrank ℂ M),
          ((if i = j then (2 : ℂ) else 0) - cr.carterMatrix i j) • P.root (cr.idx j)) =
        (2 : ℂ) • P.root (cr.idx i) -
          ∑ j : Fin (Module.finrank ℂ M), cr.carterMatrix i j • P.root (cr.idx j) := by
    simp [sub_smul, Finset.sum_sub_distrib]
  rw [splitSum, LinearMap.add_apply]
  change cr.sigmaPlus • P.root (cr.idx i) + cr.sigmaMinus • P.root (cr.idx i) = _
  have hdiag : ∀ b : Bool, cr.isPlus i = b →
      (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j == b,
        cr.carterMatrix i j • P.root (cr.idx j)) = (2 : ℂ) • P.root (cr.idx i) := by
    intro b hib
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hj
      rw [cr.carterMatrix_eq_zero_of_ne_of_sign_eq hji.symm (hib.trans hj.symm), zero_smul]
    · intro hi'
      simp [hib] at hi'
  have hpart : (∑ j : Fin (Module.finrank ℂ M), cr.carterMatrix i j • P.root (cr.idx j)) =
      (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j,
        cr.carterMatrix i j • P.root (cr.idx j)) +
      (∑ j : Fin (Module.finrank ℂ M) with !cr.isPlus j,
        cr.carterMatrix i j • P.root (cr.idx j)) := by
    simpa [Bool.not_eq_true'] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ cr.isPlus j = true)
        (fun j ↦ cr.carterMatrix i j • P.root (cr.idx j))).symm
  by_cases hi : cr.isPlus i = true
  · rw [cr.sigmaPlus_root_of_isPlus hi, cr.sigmaMinus_root_of_isPlus hi]
    have hd := hdiag true hi
    simp only [beq_true] at hd
    rw [hpart, hd]
    module
  · have hif : cr.isPlus i = false := Bool.eq_false_iff.mpr hi
    rw [cr.sigmaPlus_root_of_not_isPlus hif, cr.sigmaMinus_root_of_not_isPlus hif]
    have hd : (∑ j : Fin (Module.finrank ℂ M) with !cr.isPlus j,
        cr.carterMatrix i j • P.root (cr.idx j)) = (2 : ℂ) • P.root (cr.idx i) := by
      simpa only [beq_false] using hdiag false hif
    rw [hpart, hd]
    module

/-- **Carter's Lemma 3 for Carter roots**: when `l(\sigma) = r`, the Carter roots
`\xi_1, \dots, \xi_r` are linearly independent (`JPA-Toda-mathematics-revised.tex:124`). -/
theorem linearIndependent [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (cr : CarterRoots P σ) (hfull : weylReflectionLength P σ = Module.finrank ℂ M) :
    LinearIndependent ℂ (fun j ↦ P.root (cr.idx j)) := by
  classical
  let lPos : List (Fin (Module.finrank ℂ M)) :=
    (List.finRange (Module.finrank ℂ M)).filter fun i ↦ cr.isPlus i
  let lNeg : List (Fin (Module.finrank ℂ M)) :=
    (List.finRange (Module.finrank ℂ M)).filter fun i ↦ !cr.isPlus i
  let lAll : List (Fin (Module.finrank ℂ M)) := lPos ++ lNeg
  have hperm : lAll.Perm (List.finRange (Module.finrank ℂ M)) := by
    simpa [lAll, lPos, lNeg] using
      (List.filter_append_perm (fun i : Fin (Module.finrank ℂ M) ↦ cr.isPlus i)
        (List.finRange (Module.finrank ℂ M)))
  have hlen : lAll.length = Module.finrank ℂ M := by
    rw [hperm.length_eq, List.length_finRange]
  let f : Fin (Module.finrank ℂ M) → Fin (Module.finrank ℂ M) :=
    fun j ↦ lAll[j.1]'(hlen.symm ▸ j.2)
  have hprod :
      (List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (cr.idx (f j)))).prod = σ := by
    have hofFn : List.ofFn f = lAll := by
      refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
      simp [f]
    have hmap : List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (cr.idx (f j))) =
        lAll.map (fun i ↦ RootPairing.weylGroup.ofIdx P (cr.idx i)) := by
      rw [← hofFn, List.map_ofFn]
      rfl
    rw [hmap, show lAll = lPos ++ lNeg from rfl, List.map_append, List.prod_append]
    exact cr.prod_eq
  have hli : LinearIndependent ℂ (fun j ↦ P.root (cr.idx (f j))) :=
    linearIndependent_of_listProd_ofIdx_eq P hfull (fun j ↦ cr.idx (f j)) hprod
  have hf_inj : Function.Injective f := by
    have hnodup : lAll.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
    intro j₁ j₂ hj
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hj)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let e : Fin (Module.finrank ℂ M) ≃ Fin (Module.finrank ℂ M) := Equiv.ofBijective f hf_bij
  have hcomp : (fun j ↦ P.root (cr.idx j)) =
      (fun j ↦ P.root (cr.idx (f j))) ∘ e.symm := by
    ext j
    change P.root (cr.idx j) = P.root (cr.idx (e (e.symm j)))
    rw [e.apply_symm_apply]
  rw [hcomp]
  exact hli.comp _ e.symm.injective

/-- Basis of `M` formed by Carter roots `\xi_1, \dots, \xi_r` when `l(\sigma) = r`. -/
noncomputable def basis [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (cr : CarterRoots P σ) (hfull : weylReflectionLength P σ = Module.finrank ℂ M) :
    Module.Basis (Fin (Module.finrank ℂ M)) ℂ M :=
  have : FiniteDimensional ℂ M := by
    have : Module.Finite ℂ (Submodule.span ℂ (Set.range P.root)) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range P.root)
    exact LinearMap.finiteDimensional_of_surjective (Submodule.span ℂ (Set.range P.root)).subtype
      (by simp [RootPairing.IsRootSystem.span_root_eq_top])
  Module.Basis.mk (cr.linearIndependent hfull)
    ((cr.linearIndependent hfull).span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge

@[simp]
theorem basis_apply [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (cr : CarterRoots P σ) (hfull : weylReflectionLength P σ = Module.finrank ℂ M)
    (j : Fin (Module.finrank ℂ M)) :
    cr.basis hfull j = P.root (cr.idx j) := by
  simp [basis]

end CarterRoots

end OrthoReflectionList

end Papers.arxiv_2606_23887
