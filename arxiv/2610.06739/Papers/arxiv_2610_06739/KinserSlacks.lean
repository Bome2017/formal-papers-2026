module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Gharahi, Diego Ponterio, "Symmetric
   Grassmann Formulas: Monotone Dimension-Defect Hierarchies", arXiv:2610.06739,
   https://arxiv.org/abs/2610.06739v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06739.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Representability-Specific Refinements and Kinser Slacks

This module establishes the geometric relative-dimension decomposition of the Kinser slack, its
nonnegativity and equality characterization, its specialization to the four-subspace Ingleton
slack, the permutation-symmetrized identity expressing averaged Kinser slacks via the second
defect curvature, the quotient-contracted Kinser representation and rigidity criterion for higher
defect gaps, and the canonical arrangement confining all linear dependence to the final defect
curvature. All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_06739.kinserSlack_eq_relDim_decomposition`,
  `Papers.arxiv_2610_06739.kinserSlack_nonneg`,
  `Papers.arxiv_2610_06739.kinserSlack_four_eq_ingleton`,
  `Papers.arxiv_2610_06739.kinserSlack_eq_zero_iff`: geometric relative-dimension decomposition,
  Kinser's inequality, equality characterization, and four-subspace Ingleton specialization.
- `Papers.arxiv_2610_06739.perm_avg_permutedKinserSlack_eq_avgRankProfile`,
  `Papers.arxiv_2610_06739.perm_avg_permutedKinserSlack_eq_defectGap`: full permutation average
  of the Kinser slack in terms of the average rank profile and second defect gap.
- `Papers.arxiv_2610_06739.defectGap_eq_conditioned_kinser_avg`,
  `Papers.arxiv_2610_06739.defectGap_eq_zero_iff_contractedKinserSlack_eq_zero`: conditioned
  contraction formula for defect gaps and rigidity of vanishing defect curvature.
- `Papers.arxiv_2610_06739.finalCurvatureArrangement`: arrangement of $n$ lines in
  $\mathbb{F}^{n-1}$ whose contracted Kinser slacks all vanish while the total defect equals `1`.

## Source correspondence

- Source: Masoud Gharahi, Diego Ponterio, *Symmetric Grassmann Formulas: Monotone
  Dimension-Defect Hierarchies*, `arXiv:2610.06739v1`
  (`Sym-Grassmann.tex`, Section 4.2 `\label{subsec:Kinser}`):
  `\label{Kinser-nonnegative}`, `\label{ex:final-curvature}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06739

universe u v

section KinserDecomposition

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

private theorem finrank_inf_real [FiniteDimensional 𝔽 V] (A B : Submodule 𝔽 V) :
    (Module.finrank 𝔽 ↥(A ⊓ B) : ℝ) = (Module.finrank 𝔽 ↥A : ℝ) +
      (Module.finrank 𝔽 ↥B : ℝ) - (Module.finrank 𝔽 ↥(A ⊔ B) : ℝ) := by
  have h : (Module.finrank 𝔽 ↥(A ⊔ B) : ℝ) + (Module.finrank 𝔽 ↥(A ⊓ B) : ℝ) =
      (Module.finrank 𝔽 ↥A : ℝ) + (Module.finrank 𝔽 ↥B : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B
  linarith

private theorem sup_sup_self_left (A B C : Submodule 𝔽 V) : (A ⊔ B) ⊔ (A ⊔ C) = A ⊔ B ⊔ C :=
  le_antisymm
    (sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right))
      (sup_le (le_sup_of_le_left le_sup_left) le_sup_right))
    (sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right))
      (le_sup_of_le_right le_sup_right))

private theorem kinserCore_le_of_two_le {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {i : Fin n}
    (hi : 2 ≤ i.1) : kinserCore Vfam ≤ Vfam i := by
  rw [kinserCore_eq]; exact iInf₂_le i hi

/-- Inclusion of $V_0 + V_1$ into $K + V_0 + V_1$ for the first Kinser remainder term. -/
theorem sup_le_kinserCore_sup {n : ℕ} (hn : 4 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨1, by omega⟩ ≤
      kinserCore Vfam ⊔ Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨1, by omega⟩ :=
  sup_le (le_sup_of_le_left le_sup_right) le_sup_right

/-- Inclusion of $V_0 + K$ into $(V_0 + V_2) \cap (V_0 + V_{n-1})$ for $n \ge 4$. -/
theorem sup_kinserCore_le_inf {n : ℕ} (hn : 4 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    Vfam ⟨0, by omega⟩ ⊔ kinserCore Vfam ≤
      (Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨2, by omega⟩) ⊓
        (Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨n - 1, by omega⟩) :=
  le_inf (sup_le_sup_left (kinserCore_le_of_two_le Vfam (by simp)) _)
    (sup_le_sup_left (kinserCore_le_of_two_le Vfam (by dsimp; omega)) _)

/-- Inclusion of $K$ into $(K + V_0) \cap (K + V_1)$. -/
theorem kinserCore_le_inf_sup {n : ℕ} (hn : 4 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    kinserCore Vfam ≤
      (kinserCore Vfam ⊔ Vfam ⟨0, by omega⟩) ⊓ (kinserCore Vfam ⊔ Vfam ⟨1, by omega⟩) :=
  le_inf le_sup_left le_sup_left

/-- Inclusion of $V_i + \bigcap_{1 \le j < i} V_j$ into $(V_i + V_1) \cap (V_i + V_{i-1})$ for
every tail index $i \ge 3$. -/
theorem sup_chainInter_le_inf_sup {n : ℕ} (hn : 4 ≤ n) (Vfam : Fin n → Submodule 𝔽 V)
    {i : Fin n} (hi : 3 ≤ i.1) :
    Vfam i ⊔ subspaceInter Vfam (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < i.1) ≤
      (Vfam i ⊔ Vfam ⟨1, by omega⟩) ⊓ (Vfam i ⊔ Vfam ⟨i.1 - 1, by omega⟩) := by
  refine le_inf (sup_le_sup_left (subspaceInter_le_of_mem _ ?_) _)
    (sup_le_sup_left (subspaceInter_le_of_mem _ ?_) _)
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private def chainInter {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (m : ℕ) : Submodule 𝔽 V :=
  subspaceInter Vfam (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < m)

private theorem chainInter_two {n : ℕ} (hn : 4 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    chainInter Vfam 2 = Vfam ⟨1, by omega⟩ := by
  have h : (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < 2) = {⟨1, by omega⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [chainInter, h, subspaceInter_singleton]

private theorem chainInter_last {n : ℕ} (hn : 4 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    chainInter Vfam n = Vfam ⟨1, by omega⟩ ⊓ kinserCore Vfam := by
  rw [chainInter, subspaceInter_eq_biInf, kinserCore_eq]
  refine le_antisymm
    (le_inf (iInf₂_le (⟨1, by omega⟩ : Fin n)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_rfl, Nat.lt_of_lt_of_le (by decide : 1 < 4) hn⟩))
      (le_iInf₂ fun j hj ↦ iInf₂_le j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_trans (by decide : 1 ≤ 2) hj, j.2⟩)))
    (le_iInf₂ fun j hj ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rcases eq_or_lt_of_le hj.1 with h1 | h2
  · have hj1 : j = ⟨1, by omega⟩ := Fin.ext h1.symm
    rw [hj1]; exact inf_le_left
  · exact inf_le_of_right_le (iInf₂_le j h2)

private theorem chainInter_succ {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) :
    chainInter Vfam (m + 1) = chainInter Vfam m ⊓ Vfam ⟨m, hmn⟩ := by
  have h : (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < m + 1) =
      insert ⟨m, hmn⟩ (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < m) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [chainInter, chainInter, h, subspaceInter_insert, inf_comm]

private theorem sum_Ico_sub_consecutive (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (f m - f (m + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih]; linarith

/-- Geometric decomposition of the Kinser slack into explicit relative subspace dimensions. -/
theorem kinserSlack_eq_relDim_decomposition [FiniteDimensional 𝔽 V] {n : ℕ} (hn : 4 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    let K := kinserCore Vfam
    let v0 := Vfam ⟨0, by omega⟩
    let v1 := Vfam ⟨1, by omega⟩
    let v2 := Vfam ⟨2, by omega⟩
    let vn := Vfam ⟨n - 1, by omega⟩
    let tail : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1
    kinserSlack Vfam =
      relDim (K ⊔ v0 ⊔ v1) (v0 ⊔ v1) +
        relDim ((v0 ⊔ v2) ⊓ (v0 ⊔ vn)) (v0 ⊔ K) +
        relDim ((K ⊔ v0) ⊓ (K ⊔ v1)) K +
        ∑ i ∈ tail, relDim ((Vfam i ⊔ v1) ⊓ (Vfam i ⊔ Vfam ⟨i.1 - 1, by omega⟩))
          (Vfam i ⊔ subspaceInter Vfam
            (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < i.1)) := by
  intro K v0 v1 v2 vn tail
  let L0 : ℝ := relDim (K ⊔ v0 ⊔ v1) (K ⊔ v0)
  let R0 : ℝ := relDim (K ⊔ v1) K
  have hmid : R0 - L0 = relDim ((K ⊔ v0) ⊓ (K ⊔ v1)) K := by
    have h := finrank_inf_real (K ⊔ v0) (K ⊔ v1)
    rw [sup_sup_self_left] at h; simp only [L0, R0, relDim_eq]; linarith
  have hleft : L0 =
      (Module.finrank 𝔽 ↥(v0 ⊔ v1) : ℝ) + (Module.finrank 𝔽 ↥(v0 ⊔ v2 ⊔ vn) : ℝ) -
        (Module.finrank 𝔽 ↥(v0 ⊔ v2) : ℝ) - (Module.finrank 𝔽 ↥(v0 ⊔ vn) : ℝ) +
        relDim (K ⊔ v0 ⊔ v1) (v0 ⊔ v1) + relDim ((v0 ⊔ v2) ⊓ (v0 ⊔ vn)) (v0 ⊔ K) := by
    have h := finrank_inf_real (v0 ⊔ v2) (v0 ⊔ vn)
    rw [sup_sup_self_left] at h
    have hc : K ⊔ v0 = v0 ⊔ K := sup_comm K v0
    have hL : L0 = (Module.finrank 𝔽 ↥(K ⊔ v0 ⊔ v1) : ℝ) - (Module.finrank 𝔽 ↥(v0 ⊔ K) : ℝ) := by
      dsimp [L0]; rw [relDim_eq, hc]
    have hK : (Module.finrank 𝔽 ↥(K ⊔ v0 ⊔ v1) : ℝ) =
        (Module.finrank 𝔽 ↥(v0 ⊔ K ⊔ v1) : ℝ) := by rw [hc]
    simp only [relDim_eq]; linarith
  have htele :
      R0 = ∑ m ∈ Finset.Ico 2 n, relDim (chainInter Vfam m) (chainInter Vfam (m + 1)) := by
    have h1 := finrank_inf_real v1 K
    have hs := sum_Ico_sub_consecutive
      (fun m ↦ (Module.finrank 𝔽 ↥(chainInter Vfam m) : ℝ)) (by omega : 2 ≤ n)
    rw [chainInter_two hn Vfam, chainInter_last hn Vfam] at hs
    simp only [R0, relDim_eq] at h1 hs ⊢; rw [sup_comm K v1]; linarith
  have hIco : Finset.Ico 2 n = insert 2 (Finset.Ico 3 n) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hi3 : relDim (chainInter Vfam 2) (chainInter Vfam 3) =
      (Module.finrank 𝔽 ↥(v1 ⊔ v2) : ℝ) - (Module.finrank 𝔽 ↥v2 : ℝ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, chainInter_succ Vfam (m := 2) (by omega) (by omega),
      chainInter_two hn Vfam]
    have h := finrank_inf_real v1 v2; simp only [relDim_eq]; linarith
  have htail_bij : ∑ m ∈ Finset.Ico 3 n, relDim (chainInter Vfam m) (chainInter Vfam (m + 1)) =
      ∑ i ∈ tail, relDim (chainInter Vfam i.1) (chainInter Vfam (i.1 + 1)) :=
    Finset.sum_bij (fun m hm ↦ ⟨m, (Finset.mem_Ico.mp hm).2⟩)
      (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.1, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have htail_step : ∀ i ∈ tail,
      relDim (chainInter Vfam i.1) (chainInter Vfam (i.1 + 1)) =
        (Module.finrank 𝔽 ↥(v1 ⊔ Vfam i) : ℝ) +
          (Module.finrank 𝔽 ↥(Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ) -
          (Module.finrank 𝔽 ↥(v1 ⊔ Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ) -
          (Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
          relDim ((Vfam i ⊔ v1) ⊓ (Vfam i ⊔ Vfam ⟨i.1 - 1, by omega⟩))
            (Vfam i ⊔ chainInter Vfam i.1) := by
    intro i hi
    have hi3' : 3 ≤ i.1 := (Finset.mem_filter.mp hi).2
    let iprev : Fin n := ⟨i.1 - 1, by omega⟩
    rw [chainInter_succ Vfam (m := i.1) (by omega) i.2]
    have hX := finrank_inf_real (chainInter Vfam i.1) (Vfam i)
    have hV := finrank_inf_real (Vfam i ⊔ v1) (Vfam i ⊔ Vfam iprev)
    have hV1 : (Module.finrank 𝔽 ↥(Vfam i ⊔ v1) : ℝ) =
        (Module.finrank 𝔽 ↥(v1 ⊔ Vfam i) : ℝ) := by rw [sup_comm]
    have hV2 : (Module.finrank 𝔽 ↥(Vfam i ⊔ Vfam iprev) : ℝ) =
        (Module.finrank 𝔽 ↥(Vfam iprev ⊔ Vfam i) : ℝ) := by rw [sup_comm]
    have hV3 : (Module.finrank 𝔽 ↥((Vfam i ⊔ v1) ⊔ (Vfam i ⊔ Vfam iprev)) : ℝ) =
        (Module.finrank 𝔽 ↥(v1 ⊔ Vfam iprev ⊔ Vfam i) : ℝ) := by
      rw [sup_sup_self_left, sup_comm (Vfam i) v1, sup_right_comm]
    have hcommX : (Module.finrank 𝔽 ↥(chainInter Vfam i.1 ⊔ Vfam i) : ℝ) =
        (Module.finrank 𝔽 ↥(Vfam i ⊔ chainInter Vfam i.1) : ℝ) := by rw [sup_comm]
    simp only [Fin.eta, relDim_eq]; linarith
  have hR : R0 = (Module.finrank 𝔽 ↥(v1 ⊔ v2) : ℝ) - (Module.finrank 𝔽 ↥v2 : ℝ) +
      ((∑ i ∈ tail, (Module.finrank 𝔽 ↥(v1 ⊔ Vfam i) : ℝ)) +
        (∑ i ∈ tail, (Module.finrank 𝔽 ↥(Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ)) -
        (∑ i ∈ tail, (Module.finrank 𝔽 ↥(v1 ⊔ Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ)) -
        (∑ i ∈ tail, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) -
        ∑ i ∈ tail, relDim ((Vfam i ⊔ v1) ⊓ (Vfam i ⊔ Vfam ⟨i.1 - 1, by omega⟩))
          (Vfam i ⊔ chainInter Vfam i.1)) := by
    rw [htele, hIco, Finset.sum_insert (by simp), hi3, htail_bij,
      Finset.sum_congr rfl htail_step]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [kinserSlack_eq_of_four_le hn Vfam]; simp only [Finset.sum_add_distrib]
  change _ = relDim (K ⊔ v0 ⊔ v1) (v0 ⊔ v1) + relDim ((v0 ⊔ v2) ⊓ (v0 ⊔ vn)) (v0 ⊔ K) +
    relDim ((K ⊔ v0) ⊓ (K ⊔ v1)) K +
    ∑ i ∈ tail, relDim ((Vfam i ⊔ v1) ⊓ (Vfam i ⊔ Vfam ⟨i.1 - 1, by omega⟩))
      (Vfam i ⊔ chainInter Vfam i.1)
  linarith [hmid, hleft, hR]

/-- Kinser's inequality: the Kinser slack of any finite-dimensional subspace arrangement of size
$n \ge 4$ is nonnegative. -/
theorem kinserSlack_nonneg [FiniteDimensional 𝔽 V] {n : ℕ} (hn : 4 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) : 0 ≤ kinserSlack Vfam := by
  rw [kinserSlack_eq_relDim_decomposition hn Vfam]
  have h1 := relDim_nonneg (sup_le_kinserCore_sup hn Vfam)
  have h2 := relDim_nonneg (sup_kinserCore_le_inf hn Vfam)
  have h3 := relDim_nonneg (kinserCore_le_inf_sup hn Vfam)
  have h4 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1),
      relDim ((Vfam i ⊔ Vfam ⟨1, by omega⟩) ⊓ (Vfam i ⊔ Vfam ⟨i.1 - 1, by omega⟩))
        (Vfam i ⊔ subspaceInter Vfam
          (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < i.1)) :=
    Finset.sum_nonneg fun i hi ↦
      relDim_nonneg (sup_chainInter_le_inf_sup hn Vfam (Finset.mem_filter.mp hi).2)
  linarith

/-- Equality characterization in Kinser's inequality in terms of four geometric subspace
identities. -/
theorem kinserSlack_eq_zero_iff [FiniteDimensional 𝔽 V] {n : ℕ} (hn : 4 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    kinserSlack Vfam = 0 ↔
      (kinserCore Vfam ≤ Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨1, by omega⟩) ∧
      ((Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨2, by omega⟩) ⊓
        (Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨n - 1, by omega⟩) =
        Vfam ⟨0, by omega⟩ ⊔ kinserCore Vfam) ∧
      ((kinserCore Vfam ⊔ Vfam ⟨0, by omega⟩) ⊓ (kinserCore Vfam ⊔ Vfam ⟨1, by omega⟩) =
        kinserCore Vfam) ∧
      (∀ i : Fin n, 3 ≤ i.1 →
        (Vfam i ⊔ Vfam ⟨1, by omega⟩) ⊓ (Vfam i ⊔ Vfam ⟨i.1 - 1, by omega⟩) =
          Vfam i ⊔ subspaceInter Vfam
            (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < i.1)) := by
  let tail : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1
  let f : Fin n → ℝ := fun i ↦
    relDim ((Vfam i ⊔ Vfam ⟨1, by omega⟩) ⊓ (Vfam i ⊔ Vfam ⟨i.1 - 1, by omega⟩))
      (Vfam i ⊔ subspaceInter Vfam (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < i.1))
  have h1 := relDim_nonneg (sup_le_kinserCore_sup hn Vfam)
  have h2 := relDim_nonneg (sup_kinserCore_le_inf hn Vfam)
  have h3 := relDim_nonneg (kinserCore_le_inf_sup hn Vfam)
  have hf : ∀ i ∈ tail, 0 ≤ f i := fun i hi ↦
    relDim_nonneg (sup_chainInter_le_inf_sup hn Vfam (Finset.mem_filter.mp hi).2)
  rw [kinserSlack_eq_relDim_decomposition hn Vfam,
    add_eq_zero_iff_of_nonneg (by linarith) (Finset.sum_nonneg hf),
    add_eq_zero_iff_of_nonneg (by linarith) h3, add_eq_zero_iff_of_nonneg h1 h2,
    relDim_eq_zero_iff_eq (sup_le_kinserCore_sup hn Vfam),
    relDim_eq_zero_iff_eq (sup_kinserCore_le_inf hn Vfam),
    relDim_eq_zero_iff_eq (kinserCore_le_inf_sup hn Vfam),
    Finset.sum_eq_zero_iff_of_nonneg hf]
  have hfirst : (kinserCore Vfam ⊔ Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨1, by omega⟩ =
      Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨1, by omega⟩) ↔
      kinserCore Vfam ≤ Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨1, by omega⟩ :=
    ⟨fun h ↦ h ▸ le_sup_of_le_left le_sup_left,
     fun h ↦ le_antisymm (sup_le (sup_le h le_sup_left) le_sup_right)
       (sup_le_kinserCore_sup hn Vfam)⟩
  simp only [hfirst, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i hi ↦ (relDim_eq_zero_iff_eq (sup_chainInter_le_inf_sup hn Vfam hi)).mp
      (h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)),
     fun h i hi ↦ have hi3 : 3 ≤ i.1 := (Finset.mem_filter.mp hi).2
      (relDim_eq_zero_iff_eq (sup_chainInter_le_inf_sup hn Vfam hi3)).mpr (h i hi3)⟩

/-- For four subspaces, the Kinser core reduces to $V_2 \cap V_3$. -/
theorem kinserCore_four (Vfam : Fin 4 → Submodule 𝔽 V) :
    kinserCore Vfam = Vfam 2 ⊓ Vfam 3 := by
  rw [kinserCore_eq]
  refine le_antisymm (le_inf (iInf₂_le 2 (by decide)) (iInf₂_le 3 (by decide)))
    (le_iInf₂ fun i hi ↦ ?_)
  fin_cases i <;> simp at hi <;> [exact inf_le_left; exact inf_le_right]

/-- For $n = 4$, `kinserSlack` specializes to Ingleton's four-subspace expression. -/
theorem kinserSlack_four_eq_ingleton (Vfam : Fin 4 → Submodule 𝔽 V) :
    kinserSlack Vfam =
      (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 2) : ℝ) + (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 3) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam 1 ⊔ Vfam 2) : ℝ) + (Module.finrank 𝔽 ↥(Vfam 1 ⊔ Vfam 3) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam 2 ⊔ Vfam 3) : ℝ) - (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 1) : ℝ) -
        (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 2 ⊔ Vfam 3) : ℝ) -
        (Module.finrank 𝔽 ↥(Vfam 1 ⊔ Vfam 2 ⊔ Vfam 3) : ℝ) -
        (Module.finrank 𝔽 ↥(Vfam 2) : ℝ) - (Module.finrank 𝔽 ↥(Vfam 3) : ℝ) := by
  rw [kinserSlack_eq_of_four_le (le_rfl : 4 ≤ 4) Vfam,
    show (Finset.univ.filter fun i : Fin 4 ↦ 3 ≤ i.1) = {3} by ext i; fin_cases i <;> decide,
    Finset.sum_singleton, Finset.sum_singleton]
  change (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 2) : ℝ) + (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 3) : ℝ) +
      (Module.finrank 𝔽 ↥(Vfam 1 ⊔ Vfam 2) : ℝ) + ((Module.finrank 𝔽 ↥(Vfam 1 ⊔ Vfam 3) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam 2 ⊔ Vfam 3) : ℝ)) -
      (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 1) : ℝ) -
      (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 2 ⊔ Vfam 3) : ℝ) - (Module.finrank 𝔽 ↥(Vfam 2) : ℝ) -
      ((Module.finrank 𝔽 ↥(Vfam 3) : ℝ) + (Module.finrank 𝔽 ↥(Vfam 1 ⊔ Vfam 2 ⊔ Vfam 3) : ℝ)) = _
  ring

/-- Four-subspace specialization of the Kinser relative-dimension decomposition into Ingleton
non-distributivity defects. -/
theorem kinserSlack_four_eq_relDim_decomposition [FiniteDimensional 𝔽 V]
    (Vfam : Fin 4 → Submodule 𝔽 V) :
    kinserSlack Vfam =
      relDim ((Vfam 2 ⊓ Vfam 3) ⊔ Vfam 0 ⊔ Vfam 1) (Vfam 0 ⊔ Vfam 1) +
        relDim ((Vfam 0 ⊔ Vfam 2) ⊓ (Vfam 0 ⊔ Vfam 3)) (Vfam 0 ⊔ (Vfam 2 ⊓ Vfam 3)) +
        relDim (((Vfam 2 ⊓ Vfam 3) ⊔ Vfam 0) ⊓ ((Vfam 2 ⊓ Vfam 3) ⊔ Vfam 1))
          (Vfam 2 ⊓ Vfam 3) +
        relDim ((Vfam 3 ⊔ Vfam 1) ⊓ (Vfam 3 ⊔ Vfam 2)) (Vfam 3 ⊔ (Vfam 1 ⊓ Vfam 2)) := by
  rw [kinserSlack_eq_relDim_decomposition (le_rfl : 4 ≤ 4) Vfam, kinserCore_four,
    show (Finset.univ.filter fun i : Fin 4 ↦ 3 ≤ i.1) = {3} by ext i; fin_cases i <;> decide,
    Finset.sum_singleton]
  change relDim ((Vfam 2 ⊓ Vfam 3) ⊔ Vfam 0 ⊔ Vfam 1) (Vfam 0 ⊔ Vfam 1) +
      relDim ((Vfam 0 ⊔ Vfam 2) ⊓ (Vfam 0 ⊔ Vfam 3)) (Vfam 0 ⊔ (Vfam 2 ⊓ Vfam 3)) +
      relDim (((Vfam 2 ⊓ Vfam 3) ⊔ Vfam 0) ⊓ ((Vfam 2 ⊓ Vfam 3) ⊔ Vfam 1))
        (Vfam 2 ⊓ Vfam 3) +
      relDim ((Vfam 3 ⊔ Vfam 1) ⊓ (Vfam 3 ⊔ Vfam 2))
        (Vfam 3 ⊔ subspaceInter Vfam (Finset.univ.filter fun j : Fin 4 ↦ 1 ≤ j.1 ∧ j.1 < 3)) = _
  rw [show (Finset.univ.filter fun j : Fin 4 ↦ 1 ≤ j.1 ∧ j.1 < 3) = {1, 2} by
      ext j; fin_cases j <;> decide,
    subspaceInter_insert, subspaceInter_singleton]

end KinserDecomposition

section SymmetrizedAndConditionedKinser

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

private theorem avgRankProfile_one {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgRankProfile Vfam 1 = (n : ℝ)⁻¹ * ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ) := by
  rw [avgRankProfile_eq, Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (Module.finrank 𝔽 ↥(subspaceSum Vfam {i}) : ℝ) = _
  rw [subspaceSum_singleton]

private theorem sum_powersetCard_erase {n k : ℕ} (hk : 1 ≤ k) (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ T, F (T.erase i) i =
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ i ∈ Finset.univ \ U, F U i := by
  rw [Finset.sum_sigma' ((Finset.univ : Finset (Fin n)).powersetCard k) (fun T ↦ T)
      (fun T i ↦ F (T.erase i) i),
    Finset.sum_sigma' ((Finset.univ : Finset (Fin n)).powersetCard (k - 1))
      (fun U ↦ Finset.univ \ U) (fun U i ↦ F U i)]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨T, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hp.2, hp.1.2]⟩,
      Finset.notMem_erase i T⟩
  · rintro ⟨T₁, i₁⟩ hp₁ ⟨T₂, i₂⟩ hp₂ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨her, rfl⟩
    simp only [Finset.mem_sigma] at hp₁ hp₂
    have hT : T₁ = T₂ := by rw [← Finset.insert_erase hp₁.2, her, Finset.insert_erase hp₂.2]
    subst hT; rfl
  · rintro ⟨U, i⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hq
    exact ⟨⟨insert i U, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hq.2, hq.1.2]; omega⟩,
      Finset.mem_insert_self i U⟩, by simp [Finset.erase_insert hq.2]⟩

private theorem gradedDefect_eq_avgRankProfile [FiniteDimensional 𝔽 V] {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    gradedDefect Vfam k =
      avgRankProfile Vfam 1 + avgRankProfile Vfam (k - 1) - avgRankProfile Vfam k := by
  rw [gradedDefect_eq]
  have hsum :
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ T, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ) =
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ T, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) +
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ T, (Module.finrank 𝔽 ↥(subspaceSum Vfam (T.erase i)) : ℝ)) -
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ _i ∈ T, (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ)) := by
    have hterm : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∀ i ∈ T,
        (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ) =
          (Module.finrank 𝔽 ↥(Vfam i) : ℝ) +
            (Module.finrank 𝔽 ↥(subspaceSum Vfam (T.erase i)) : ℝ) -
            (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ) := by
      intro T _ i hi
      have h := finrank_inf_real (Vfam i) (subspaceSum Vfam (T.erase i))
      rw [← subspaceSum_insert, Finset.insert_erase hi] at h; exact h
    rw [Finset.sum_congr rfl fun T hT ↦ Finset.sum_congr rfl fun i hi ↦ hterm T hT i hi]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ i ∈ T, (Module.finrank 𝔽 ↥(Vfam i) : ℝ) =
      (((n - 1).choose (k - 1) : ℕ) : ℝ) * ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ) := by
    rw [sum_powersetCard_erase (by omega) (fun _ i ↦ (Module.finrank 𝔽 ↥(Vfam i) : ℝ))]
    have hsplit : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ i ∈ Finset.univ \ U, (Module.finrank 𝔽 ↥(Vfam i) : ℝ) =
          ∑ i : Fin n, if i ∈ Finset.univ \ U then (Module.finrank 𝔽 ↥(Vfam i) : ℝ) else 0 := by
      intro U _
      rw [Finset.sum_ite_mem Finset.univ (Finset.univ \ U)
          (fun i ↦ (Module.finrank 𝔽 ↥(Vfam i) : ℝ)), Finset.univ_inter]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcon : ∑ x ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        (if i ∈ Finset.univ \ x then (Module.finrank 𝔽 ↥(Vfam i) : ℝ) else 0) =
        ∑ x ∈ ((Finset.univ : Finset (Fin n)).powersetCard (k - 1)).filter (i ∉ ·),
          (Module.finrank 𝔽 ↥(Vfam i) : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by simp
    have hflt : ((Finset.univ : Finset (Fin n)).powersetCard (k - 1)).filter (i ∉ ·) =
        (Finset.univ.erase i).powersetCard (k - 1) := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
    rw [hcon, hflt, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hs2 : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ i ∈ T, (Module.finrank 𝔽 ↥(subspaceSum Vfam (T.erase i)) : ℝ) =
      ((n - (k - 1) : ℕ) : ℝ) * ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        (Module.finrank 𝔽 ↥(subspaceSum Vfam U) : ℝ) := by
    rw [sum_powersetCard_erase (by omega)
        (fun U _ ↦ (Module.finrank 𝔽 ↥(subspaceSum Vfam U) : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
      Fintype.card_fin, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]
  have hs3 : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ _i ∈ T, (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ) =
      (k : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT ↦ by
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  rw [hsum, hs1, hs2, hs3, mul_sub, mul_add]
  have ht1 : grassmannCoeff n k * ((((n - 1).choose (k - 1) : ℕ) : ℝ) *
      ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) = avgRankProfile Vfam 1 := by
    rw [grassmannCoeff_eq_inv_mul_choose_pred (by omega), avgRankProfile_one Vfam]
    have h1 : (((n - 1).choose (k - 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h2 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have ht2 : grassmannCoeff n k * (((n - (k - 1) : ℕ) : ℝ) *
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        (Module.finrank 𝔽 ↥(subspaceSum Vfam U) : ℝ)) = avgRankProfile Vfam (k - 1) := by
    rw [grassmannCoeff_eq, avgRankProfile_eq]
    have hch : n.choose k * k = n.choose (k - 1) * (n - (k - 1)) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using Nat.choose_succ_right_eq n (k - 1)
    have hchR : (k : ℝ) * (n.choose k : ℝ) =
        (n.choose (k - 1) : ℝ) * ((n - (k - 1) : ℕ) : ℝ) := by
      have : (n.choose k : ℝ) * (k : ℝ) = (n.choose (k - 1) : ℝ) * ((n - (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hch
      linarith
    have h1 : ((n - (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (n.choose (k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [hchR]; field_simp
  have ht3 : grassmannCoeff n k * ((k : ℝ) *
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ)) = avgRankProfile Vfam k := by
    rw [grassmannCoeff_eq, avgRankProfile_eq]
    have h1 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    field_simp
  rw [ht1, ht2, ht3]

private theorem defectGap_eq_avgRankProfile [FiniteDimensional 𝔽 V] {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam k =
      2 * avgRankProfile Vfam k - avgRankProfile Vfam (k - 1) - avgRankProfile Vfam (k + 1) := by
  rw [defectGap_eq, gradedDefect_eq_avgRankProfile (by omega) hkn Vfam,
    gradedDefect_eq_avgRankProfile hk2 (by omega) Vfam, Nat.add_sub_cancel]
  linarith

private theorem exists_perm_image_eq {n : ℕ} (S₀ T : Finset (Fin n)) (hcard : T.card = S₀.card) :
    ∃ σ : Equiv.Perm (Fin n), S₀.image σ = T := by
  let e₁ : ↥S₀ ≃ ↥T := Finset.equivOfCardEq hcard.symm
  let e₂ : {x : Fin n // x ∉ S₀} ≃ {x : Fin n // x ∉ T} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {x : Fin n // x ∉ S₀} = (Finset.univ \ S₀).card := by
        simpa [Finset.mem_sdiff] using Fintype.card_coe (Finset.univ \ S₀)
      have h2 : Fintype.card {x : Fin n // x ∉ T} = (Finset.univ \ T).card := by
        simpa [Finset.mem_sdiff] using Fintype.card_coe (Finset.univ \ T)
      rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ S₀),
        Finset.card_sdiff_of_subset (Finset.subset_univ T), hcard])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₀)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [Finset.card_image_of_injective S₀ σ.injective, hcard])⟩
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  simp [σ, Equiv.sumCompl_symm_apply_of_pos hx, (e₁ ⟨x, hx⟩).2]

/-- Uniform permutation averaging of the rank of any fixed subset `S₀` recovers the cardinality
profile `avgRankProfile Vfam S₀.card`. -/
theorem perm_avg_subspaceRankReal_image {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S₀ : Finset (Fin n)) :
    (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), subspaceRankReal Vfam (S₀.image π) =
      avgRankProfile Vfam S₀.card := by
  let r := S₀.card
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      S₀.image π ∈ (Finset.univ : Finset (Fin n)).powersetCard r := fun π _ ↦
    Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_image_of_injective S₀ π.injective⟩
  have hfiber : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S₀.image π = T).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S₀.image π = S₀).card := by
    intro T hT
    obtain ⟨σ, hσ⟩ := exists_perm_image_eq S₀ T (Finset.mem_powersetCard.mp hT).2
    symm
    refine Finset.card_bij (fun π _ ↦ π.trans σ) ?_ (fun _ _ _ _ h ↦
      Equiv.ext fun x ↦ σ.injective (Equiv.congr_fun h x)) ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      change S₀.image (σ ∘ π) = T; rw [← Finset.image_image, hπ, hσ]
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨τ.trans σ.symm, Finset.image_injective σ.injective ?_, by ext x; simp⟩
      rw [Finset.image_image, show (σ ∘ ⇑(τ.trans σ.symm)) = ⇑τ from funext fun x ↦ by simp,
        hτ, hσ]
  let c₀ := (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S₀.image π = S₀).card
  have htot : (n.factorial : ℝ) = (n.choose r : ℝ) * (c₀ : ℝ) := by
    have hn : n.factorial = n.choose r * c₀ := by
      have hc : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [← hc, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    exact_mod_cast hn
  have hsum : ∑ π : Equiv.Perm (Fin n), subspaceRankReal Vfam (S₀.image π) =
      (c₀ : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hc : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ S₀.image π = T),
        subspaceRankReal Vfam (S₀.image π) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ S₀.image π = T),
          (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ) :=
      Finset.sum_congr rfl fun π hπ ↦ by
        rw [(Finset.mem_filter.mp hπ).2, subspaceRankReal_eq, subspaceRank_eq]
    rw [hc, Finset.sum_const, hfiber T hT, nsmul_eq_mul]
  rw [hsum, avgRankProfile_eq, ← mul_assoc]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have hc0 : (c₀ : ℝ) ≠ 0 := fun h ↦ by rw [h, mul_zero] at htot; exact hfn htot
  rw [htot, mul_inv_rev, mul_assoc (c₀ : ℝ)⁻¹, mul_comm (n.choose r : ℝ)⁻¹ (c₀ : ℝ),
    ← mul_assoc (c₀ : ℝ)⁻¹, inv_mul_cancel₀ hc0, one_mul]

private theorem perm_avg_finrank_singleton {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (a : Fin n) :
    (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), (Module.finrank 𝔽 ↥(Vfam (π a)) : ℝ) =
      avgRankProfile Vfam 1 := by
  have h := perm_avg_subspaceRankReal_image Vfam {a}
  rw [Finset.card_singleton] at h; rw [← h]; congr 1
  exact Finset.sum_congr rfl fun π _ ↦ by
    rw [Finset.image_singleton, subspaceRankReal_eq, subspaceRank_eq, subspaceSum_singleton]

private theorem perm_avg_finrank_pair {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {a b : Fin n}
    (hab : a ≠ b) :
    (n.factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (Module.finrank 𝔽 ↥(Vfam (π a) ⊔ Vfam (π b)) : ℝ) =
      avgRankProfile Vfam 2 := by
  have h := perm_avg_subspaceRankReal_image Vfam {a, b}
  rw [Finset.card_pair hab] at h; rw [← h]; congr 1
  exact Finset.sum_congr rfl fun π _ ↦ by
    rw [Finset.image_insert, Finset.image_singleton, subspaceRankReal_eq, subspaceRank_eq,
      subspaceSum_insert, subspaceSum_singleton]

private theorem perm_avg_finrank_triple {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (n.factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          (Module.finrank 𝔽 ↥(Vfam (π a) ⊔ Vfam (π b) ⊔ Vfam (π c)) : ℝ) =
      avgRankProfile Vfam 3 := by
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have h := perm_avg_subspaceRankReal_image Vfam {a, b, c}
  rw [hcard] at h; rw [← h]; congr 1
  exact Finset.sum_congr rfl fun π _ ↦ by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, subspaceRankReal_eq,
      subspaceRank_eq, subspaceSum_insert, subspaceSum_insert, subspaceSum_singleton, sup_assoc]

/-- Full permutation average of the Kinser slack in terms of the average rank profile
$(n - 2)(2 R_2 - R_1 - R_3)$. -/
theorem perm_avg_permutedKinserSlack_eq_avgRankProfile {n : ℕ} (hn : 4 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), permutedKinserSlack Vfam π =
      ((n : ℝ) - 2) *
        (2 * avgRankProfile Vfam 2 - avgRankProfile Vfam 1 - avgRankProfile Vfam 3) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩; let in1 : Fin n := ⟨n - 1, by omega⟩
  let tail : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1
  have hcard_tail : (tail.card : ℝ) = (n : ℝ) - 3 := by
    have hbij : tail.card = (Finset.Ico 3 n).card := Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico, Nat.cast_sub (by omega)]; norm_num
  have hterm : ∀ π : Equiv.Perm (Fin n), permutedKinserSlack Vfam π =
      ((Module.finrank 𝔽 ↥(Vfam (π i0) ⊔ Vfam (π i2)) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam (π i0) ⊔ Vfam (π in1)) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam (π i1) ⊔ Vfam (π i2)) : ℝ)) +
      (∑ i ∈ tail, (Module.finrank 𝔽 ↥(Vfam (π i1) ⊔ Vfam (π i)) : ℝ)) +
      (∑ i ∈ tail, (Module.finrank 𝔽 ↥(Vfam (π ⟨i.1 - 1, by omega⟩) ⊔ Vfam (π i)) : ℝ)) -
      ((Module.finrank 𝔽 ↥(Vfam (π i0) ⊔ Vfam (π i1)) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam (π i0) ⊔ Vfam (π i2) ⊔ Vfam (π in1)) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam (π i2)) : ℝ)) -
      (∑ i ∈ tail, (Module.finrank 𝔽 ↥(Vfam (π i)) : ℝ)) -
      (∑ i ∈ tail,
        (Module.finrank 𝔽 ↥(Vfam (π i1) ⊔ Vfam (π ⟨i.1 - 1, by omega⟩) ⊔ Vfam (π i)) : ℝ)) := by
    intro π; rw [permutedKinserSlack_eq, kinserSlack_eq_of_four_le hn]
    simp only [Finset.sum_add_distrib]; ring
  rw [Finset.sum_congr rfl fun π _ ↦ hterm π]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hlin : ∀ a b d e f g j k l m : ℝ,
      (n.factorial : ℝ)⁻¹ * (a + b + d + e + f - (g + j + k) - l - m) =
        ((n.factorial : ℝ)⁻¹ * a + (n.factorial : ℝ)⁻¹ * b + (n.factorial : ℝ)⁻¹ * d) +
        ((n.factorial : ℝ)⁻¹ * e + (n.factorial : ℝ)⁻¹ * f) -
        ((n.factorial : ℝ)⁻¹ * g + (n.factorial : ℝ)⁻¹ * j + (n.factorial : ℝ)⁻¹ * k) -
        (n.factorial : ℝ)⁻¹ * l - (n.factorial : ℝ)⁻¹ * m := fun _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hlin, perm_avg_finrank_pair Vfam (Fin.ne_of_val_ne (by dsimp [i0, i2]; omega)),
    perm_avg_finrank_pair Vfam (Fin.ne_of_val_ne (by dsimp [i0, in1]; omega)),
    perm_avg_finrank_pair Vfam (Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)),
    perm_avg_finrank_pair Vfam (Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)),
    perm_avg_finrank_triple Vfam (Fin.ne_of_val_ne (by dsimp [i0, i2]; omega))
      (Fin.ne_of_val_ne (by dsimp [i0, in1]; omega))
      (Fin.ne_of_val_ne (by dsimp [i2, in1]; omega)),
    perm_avg_finrank_singleton Vfam i2]
  have htail_avg : ∀ (g : Fin n → Equiv.Perm (Fin n) → ℝ) (v : ℝ),
      (∀ i ∈ tail, (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), g i π = v) →
      (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑ i ∈ tail, g i π = ((n : ℝ) - 3) * v := by
    intro g v hg
    rw [Finset.sum_comm (s := Finset.univ) (t := tail), Finset.mul_sum,
      Finset.sum_congr rfl hg, Finset.sum_const, nsmul_eq_mul, hcard_tail]
  rw [htail_avg _ _ (fun i hi ↦ have hi3 : 3 ≤ i.1 := (Finset.mem_filter.mp hi).2
      perm_avg_finrank_pair Vfam (Fin.ne_of_val_ne (by dsimp [i1]; omega))),
    htail_avg _ _ (fun i hi ↦ have hi3 : 3 ≤ i.1 := (Finset.mem_filter.mp hi).2
      perm_avg_finrank_pair Vfam (Fin.ne_of_val_ne (by dsimp; omega))),
    htail_avg _ _ (fun i _ ↦ perm_avg_finrank_singleton Vfam i),
    htail_avg _ _ (fun i hi ↦ have hi3 : 3 ≤ i.1 := (Finset.mem_filter.mp hi).2
      perm_avg_finrank_triple Vfam (Fin.ne_of_val_ne (by dsimp [i1]; omega))
        (Fin.ne_of_val_ne (by dsimp [i1]; omega)) (Fin.ne_of_val_ne (by dsimp; omega)))]
  ring

/-- Full permutation average of the Kinser slack equals $(n - 2) B_2$. -/
theorem perm_avg_permutedKinserSlack_eq_defectGap [FiniteDimensional 𝔽 V] {n : ℕ} (hn : 4 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), permutedKinserSlack Vfam π =
      ((n : ℝ) - 2) * defectGap Vfam 2 := by
  rw [perm_avg_permutedKinserSlack_eq_avgRankProfile hn Vfam,
    defectGap_eq_avgRankProfile (by omega : 2 ≤ 2) (by omega : 2 + 1 ≤ n) Vfam]

private theorem finrank_map_mkQ_of_le [FiniteDimensional 𝔽 V] {U W : Submodule 𝔽 V}
    (hUW : U ≤ W) :
    (Module.finrank 𝔽 ↥(W.map U.mkQ) : ℝ) =
      (Module.finrank 𝔽 ↥W : ℝ) - (Module.finrank 𝔽 ↥U : ℝ) := by
  let f : ↥W →ₗ[𝔽] V ⧸ U := U.mkQ.comp W.subtype
  have hker : LinearMap.range (Submodule.inclusion hUW) = LinearMap.ker f := by
    ext ⟨x, hxW⟩
    simp only [LinearMap.mem_range, Submodule.inclusion_apply, Subtype.mk.injEq, Subtype.exists,
      exists_prop, exists_eq_right, f, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hker_dim : Module.finrank 𝔽 ↥(LinearMap.ker f) = Module.finrank 𝔽 ↥U := by
    rw [← hker]
    exact (LinearEquiv.ofInjective (Submodule.inclusion hUW)
      (Submodule.inclusion_injective hUW)).finrank_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_comp, Submodule.range_subtype, hker_dim] at hrn
  have hrnR : (Module.finrank 𝔽 ↥(W.map U.mkQ) : ℝ) + (Module.finrank 𝔽 ↥U : ℝ) =
      (Module.finrank 𝔽 ↥W : ℝ) := by exact_mod_cast hrn
  linarith

private theorem avgRankProfile_quotient_eq [FiniteDimensional 𝔽 V] {n : ℕ}
    (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n))
    (e₀ : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S)) (j : ℕ) :
    avgRankProfile (fun r ↦ quotientSubspace Vfam S (e₀ r).1) j =
      (((Finset.univ \ S).card.choose j : ℝ))⁻¹ *
        ∑ T ∈ (Finset.univ \ S).powersetCard j,
          ((Module.finrank 𝔽 ↥(subspaceSum Vfam (S ∪ T)) : ℝ) -
            (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ)) := by
  rw [avgRankProfile_eq]
  congr 1
  let emb : Fin (Finset.univ \ S).card ↪ Fin n :=
    ⟨fun r ↦ (e₀ r).1, fun _ _ h ↦ e₀.injective (Subtype.ext h)⟩
  refine Finset.sum_bij (fun A _ ↦ A.map emb)
    (fun A hA ↦ Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩; exact (e₀ r).2,
      by rw [Finset.card_map, (Finset.mem_powersetCard.mp hA).2]⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective emb h) ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    let A : Finset (Fin (Finset.univ \ S).card) := Finset.univ.filter fun r ↦ (e₀ r).1 ∈ T
    have hmap : A.map emb = T := by
      ext x
      simp only [A, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hxT ↦
        ⟨e₀.symm ⟨x, hT.1 hxT⟩, by simpa [Equiv.apply_symm_apply] using hxT,
          congrArg Subtype.val (Equiv.apply_symm_apply e₀ ⟨x, hT.1 hxT⟩)⟩⟩
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [← Finset.card_map emb, hmap, hT.2]⟩, hmap⟩
  · intro A _
    have hsup : subspaceSum (fun r ↦ quotientSubspace Vfam S (e₀ r).1) A =
        (subspaceSum Vfam (S ∪ A.map emb)).map (subspaceSum Vfam S).mkQ := by
      have hm : ∀ B : Finset (Fin (Finset.univ \ S).card),
          subspaceSum (fun r ↦ quotientSubspace Vfam S (e₀ r).1) B =
            (subspaceSum Vfam (B.map emb)).map (subspaceSum Vfam S).mkQ := by
        intro B
        induction B using Finset.induction with
        | empty => simp [subspaceSum_empty]
        | @insert r B _ ih =>
          rw [Finset.map_insert, subspaceSum_insert, subspaceSum_insert, Submodule.map_sup,
            ih, quotientSubspace_eq_map_mkQ]
          rfl
      rw [hm A, subspaceSum_union, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
    rw [hsup]
    exact finrank_map_mkQ_of_le (subspaceSum_mono Vfam Finset.subset_union_left)

private theorem avg_quotient_rank_over_powersetCard {n s j : ℕ}
    (hsj : s + j ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    ((n.choose s : ℝ))⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ((((n - s).choose j : ℝ))⁻¹ *
            ∑ T ∈ (Finset.univ \ S).powersetCard j,
              ((Module.finrank 𝔽 ↥(subspaceSum Vfam (S ∪ T)) : ℝ) -
                (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ))) =
      avgRankProfile Vfam (s + j) - avgRankProfile Vfam s := by
  have hsplit : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (((n - s).choose j : ℝ))⁻¹ * ∑ T ∈ (Finset.univ \ S).powersetCard j,
          ((Module.finrank 𝔽 ↥(subspaceSum Vfam (S ∪ T)) : ℝ) -
            (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ)) =
        (((n - s).choose j : ℝ))⁻¹ * ∑ T ∈ (Finset.univ \ S).powersetCard j,
          (Module.finrank 𝔽 ↥(subspaceSum Vfam (S ∪ T)) : ℝ) -
          (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ) := by
    intro S hS
    have hTcard : ((Finset.univ \ S).powersetCard j).card = (n - s).choose j := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]
    have hpos : ((n - s).choose j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, hTcard, nsmul_eq_mul,
      inv_mul_cancel_left₀ hpos]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, mul_sub]
  congr 1
  · calc ((n.choose s : ℝ))⁻¹ *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (((n - s).choose j : ℝ))⁻¹ * ∑ T ∈ (Finset.univ \ S).powersetCard j,
              (Module.finrank 𝔽 ↥(subspaceSum Vfam (S ∪ T)) : ℝ)
        = ((n.choose s : ℝ))⁻¹ * (((n - s).choose j : ℝ))⁻¹ *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              ∑ T ∈ (Finset.univ \ S).powersetCard j,
                (Module.finrank 𝔽 ↥(subspaceSum Vfam (S ∪ T)) : ℝ) := by
            rw [← Finset.mul_sum, mul_assoc]
      _ = ((n.choose s : ℝ))⁻¹ * (((n - s).choose j : ℝ))⁻¹ *
            ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).sigma
              (fun S ↦ (Finset.univ \ S).powersetCard j),
              (Module.finrank 𝔽 ↥(subspaceSum Vfam (p.1 ∪ p.2)) : ℝ) := by
            rw [Finset.sum_sigma' ((Finset.univ : Finset (Fin n)).powersetCard s)
              (fun S ↦ (Finset.univ \ S).powersetCard j)
              (fun S T ↦ (Module.finrank 𝔽 ↥(subspaceSum Vfam (S ∪ T)) : ℝ))]
      _ = ((n.choose s : ℝ))⁻¹ * (((n - s).choose j : ℝ))⁻¹ *
            ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard (s + j)).sigma
              (fun W ↦ W.powersetCard s),
              (Module.finrank 𝔽 ↥(subspaceSum Vfam q.1) : ℝ) := by
            congr 1
            refine Finset.sum_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · rintro ⟨S, T⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
              have hd : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
                (Finset.mem_sdiff.mp (hp.2.1 hxT)).2 hxS
              exact ⟨⟨Finset.subset_univ _,
                by rw [Finset.card_union_of_disjoint hd, hp.1.2, hp.2.2]⟩,
                ⟨Finset.subset_union_left, hp.1.2⟩⟩
            · rintro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ h
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              rcases h with ⟨hU, rfl⟩
              simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
              have hd₁ : Disjoint S₁ T₁ := Finset.disjoint_left.mpr fun x hxS hxT ↦
                (Finset.mem_sdiff.mp (hp₁.2.1 hxT)).2 hxS
              have hd₂ : Disjoint S₁ T₂ := Finset.disjoint_left.mpr fun x hxS hxT ↦
                (Finset.mem_sdiff.mp (hp₂.2.1 hxT)).2 hxS
              have hT : T₁ = T₂ := by
                rw [← Finset.union_sdiff_cancel_left hd₁, hU, Finset.union_sdiff_cancel_left hd₂]
              subst hT; rfl
            · rintro ⟨W, S⟩ hq
              simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
              refine ⟨⟨S, W \ S⟩, Finset.mem_sigma.mpr ?_,
                by simp [Finset.union_sdiff_of_subset hq.2.1]⟩
              refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq.2.2⟩,
                Finset.mem_powersetCard.mpr
                  ⟨Finset.sdiff_subset_sdiff hq.1.1 (fun _ hx ↦ hx), ?_⟩⟩
              rw [Finset.card_sdiff_of_subset hq.2.1, hq.1.2, hq.2.2, Nat.add_sub_cancel_left]
      _ = ((n.choose s : ℝ))⁻¹ * (((n - s).choose j : ℝ))⁻¹ *
            ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + j),
              (((s + j).choose s : ℕ) : ℝ) * (Module.finrank 𝔽 ↥(subspaceSum Vfam W) : ℝ) := by
            rw [← Finset.sum_sigma' ((Finset.univ : Finset (Fin n)).powersetCard (s + j))
              (fun W ↦ W.powersetCard s)
              (fun W _ ↦ (Module.finrank 𝔽 ↥(subspaceSum Vfam W) : ℝ))]
            congr 1; refine Finset.sum_congr rfl fun W hW ↦ ?_
            rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hW).2,
              nsmul_eq_mul]
      _ = avgRankProfile Vfam (s + j) := by
            rw [← Finset.mul_sum, ← mul_assoc, avgRankProfile_eq]
            congr 1
            have hmul : n.choose (s + j) * (s + j).choose s = n.choose s * (n - s).choose j := by
              simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right s j) (n := n)
            have hmulR : ((s + j).choose s : ℝ) * (n.choose (s + j) : ℝ) =
                (n.choose s : ℝ) * ((n - s).choose j : ℝ) := by
              have : (n.choose (s + j) : ℝ) * ((s + j).choose s : ℝ) =
                  (n.choose s : ℝ) * ((n - s).choose j : ℝ) := by exact_mod_cast hmul
              linarith
            have hc1 : (n.choose s : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            have hc2 : ((n - s).choose j : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            have hc3 : (n.choose (s + j) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos hsj).ne'
            field_simp; exact hmulR
  · rw [avgRankProfile_eq]

/-- Conditioned Kinser representation of successive defect gaps $B_k$ ($2 \le k \le n - 2$) via
uniform averages of contracted Kinser slacks over $(k - 2)$-element subsets and quotient
orderings. -/
theorem defectGap_eq_conditioned_kinser_avg [FiniteDimensional 𝔽 V] {n k : ℕ} (hn : 4 ≤ n)
    (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam k =
      (((n - k : ℕ) : ℝ) * (n.choose (k - 2) : ℝ))⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 2),
          (((n - k + 2).factorial : ℝ)⁻¹ *
            ∑ π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S),
              contractedKinserSlack Vfam S π) := by
  let s := k - 2
  let Qsum : Finset (Fin n) → ℕ → ℝ := fun S j ↦
    (((n - s).choose j : ℝ))⁻¹ * ∑ T ∈ (Finset.univ \ S).powersetCard j,
      ((Module.finrank 𝔽 ↥(subspaceSum Vfam (S ∪ T)) : ℝ) -
        (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ))
  have hfixed_S : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (((n - k + 2).factorial : ℝ)⁻¹ *
        ∑ π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S), contractedKinserSlack Vfam S π) =
      ((n - k : ℕ) : ℝ) * (2 * Qsum S 2 - Qsum S 1 - Qsum S 3) := by
    intro S hS
    have hcompl : (Finset.univ \ S).card = n - s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
        (Finset.mem_powersetCard.mp hS).2]
    have hcompl_eq : n - s = n - k + 2 := by omega
    let e₀ : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S) := (Finset.univ \ S).equivFin.symm
    let Qfam : Fin (Finset.univ \ S).card → Submodule 𝔽 (V ⧸ subspaceSum Vfam S) :=
      fun r ↦ quotientSubspace Vfam S (e₀ r).1
    have hsum_perm : ∑ π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S),
        contractedKinserSlack Vfam S π =
        ∑ σ : Equiv.Perm (Fin (Finset.univ \ S).card), permutedKinserSlack Qfam σ := by
      refine Finset.sum_bij (fun π _ ↦ π.trans e₀.symm) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Equiv.ext fun r ↦ e₀.symm.injective (Equiv.congr_fun h r))
        (fun σ _ ↦ ⟨σ.trans e₀, Finset.mem_univ _, by ext r; simp⟩) ?_
      intro π _
      rw [contractedKinserSlack_eq, permutedKinserSlack_eq]
      congr 1; ext r; simp [Qfam]
    have h4c : 4 ≤ (Finset.univ \ S).card := by
      have : 4 ≤ n := hn
      omega
    have havg := perm_avg_permutedKinserSlack_eq_avgRankProfile h4c Qfam
    rw [hsum_perm, ← hcompl_eq, ← hcompl, havg,
      avgRankProfile_quotient_eq Vfam S e₀ 1, avgRankProfile_quotient_eq Vfam S e₀ 2,
      avgRankProfile_quotient_eq Vfam S e₀ 3, hcompl]
    have hcast : ((n - s : ℕ) : ℝ) - 2 = ((n - k : ℕ) : ℝ) := by
      rw [show n - s = (n - k) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]; ring
    rw [hcast]
  change defectGap Vfam k =
    (((n - k : ℕ) : ℝ) * (n.choose s : ℝ))⁻¹ *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, _
  rw [Finset.sum_congr rfl hfixed_S, ← Finset.mul_sum]
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcs_ne : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hinv : (((n - k : ℕ) : ℝ) * (n.choose s : ℝ))⁻¹ * ((n - k : ℕ) : ℝ) =
      ((n.choose s : ℝ))⁻¹ := by field_simp
  rw [← mul_assoc, hinv]
  simp_rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
  have hj1 := avg_quotient_rank_over_powersetCard (s := s) (j := 1) (by omega) Vfam
  have hj2 := avg_quotient_rank_over_powersetCard (s := s) (j := 2) (by omega) Vfam
  have hj3 := avg_quotient_rank_over_powersetCard (s := s) (j := 3) (by omega) Vfam
  have h2 : ((n.choose s : ℝ))⁻¹ * (2 * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      Qsum S 2) = 2 * (avgRankProfile Vfam (s + 2) - avgRankProfile Vfam s) := by
    rw [mul_left_comm]; exact congrArg (2 * ·) hj2
  rw [h2, hj1, hj3, show s + 1 = k - 1 by omega, show s + 2 = k by omega,
    show s + 3 = k + 1 by omega, defectGap_eq_avgRankProfile hk2 (by omega) Vfam]
  ring

/-- Nonnegativity of every quotient-contracted Kinser slack. -/
theorem contractedKinserSlack_nonneg [FiniteDimensional 𝔽 V] {n : ℕ}
    (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n))
    (π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S)) :
    0 ≤ contractedKinserSlack Vfam S π := by
  rw [contractedKinserSlack_eq]
  by_cases h : 4 ≤ (Finset.univ \ S).card
  · exact kinserSlack_nonneg h _
  · rw [kinserSlack_of_lt_four (by omega)]

/-- Kinser rigidity for vanishing defect curvature: for $2 \le k \le n - 2$, $B_k = 0$ holds iff
every quotient arrangement obtained by contracting $k - 2$ subspaces has zero Kinser slack under
every ordering. -/
theorem defectGap_eq_zero_iff_contractedKinserSlack_eq_zero [FiniteDimensional 𝔽 V] {n k : ℕ}
    (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam k = 0 ↔
      ∀ S : Finset (Fin n), S.card = k - 2 →
        ∀ π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S),
          contractedKinserSlack Vfam S π = 0 := by
  rw [defectGap_eq_conditioned_kinser_avg hn hk2 hkn Vfam]
  have hc1_ne : (((n - k : ℕ) : ℝ) * (n.choose (k - 2) : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))
  have hc2_pos : 0 < (((n - k + 2).factorial : ℝ))⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have houter_nn : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 2),
      0 ≤ (((n - k + 2).factorial : ℝ)⁻¹ *
        ∑ π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S),
          contractedKinserSlack Vfam S π) := fun S _ ↦
    mul_nonneg hc2_pos.le (Finset.sum_nonneg fun π _ ↦ contractedKinserSlack_nonneg Vfam S π)
  rw [mul_eq_zero, or_iff_right hc1_ne, Finset.sum_eq_zero_iff_of_nonneg houter_nn]
  refine ⟨fun h S hScard π ↦ ?_, fun h S hS ↦ by
    rw [Finset.sum_eq_zero fun π _ ↦ h S (Finset.mem_powersetCard.mp hS).2 π, mul_zero]⟩
  have h0 := (mul_eq_zero.mp (h S (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ S, hScard⟩))).resolve_left hc2_pos.ne'
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun π' _ ↦ contractedKinserSlack_nonneg Vfam S π')).mp h0 π (Finset.mem_univ π)

end SymmetrizedAndConditionedKinser

section FinalCurvatureExample

/-- Arrangement of $n$ lines in $\mathbb{F}^{n-1}$ spanned by the standard basis vectors
$e_0,\ldots,e_{n-2}$ together with $e_0 + \cdots + e_{n-2}$, confining all linear dependence to
the final defect curvature $B_{n-1}$. -/
def finalCurvatureArrangement (𝔽 : Type u) [Field 𝔽] (n : ℕ) (i : Fin n) :
    Submodule 𝔽 (Fin (n - 1) → 𝔽) :=
  if h : i.1 < n - 1 then
    Submodule.span 𝔽 {Pi.single ⟨i.1, h⟩ 1}
  else
    Submodule.span 𝔽 {∑ r : Fin (n - 1), Pi.single r 1}

theorem finalCurvatureArrangement_def (𝔽 : Type u) [Field 𝔽] (n : ℕ) :
    finalCurvatureArrangement 𝔽 n = fun i : Fin n ↦
      if h : i.1 < n - 1 then
        Submodule.span 𝔽 {Pi.single ⟨i.1, h⟩ 1}
      else
        Submodule.span 𝔽 {∑ r : Fin (n - 1), Pi.single r 1} := by rfl

@[simp, grind =]
theorem finalCurvatureArrangement_apply (𝔽 : Type u) [Field 𝔽] (n : ℕ) (i : Fin n) :
    finalCurvatureArrangement 𝔽 n i =
      if h : i.1 < n - 1 then
        Submodule.span 𝔽 {Pi.single ⟨i.1, h⟩ 1}
      else
        Submodule.span 𝔽 {∑ r : Fin (n - 1), Pi.single r 1} := by rfl

/-- On the first $n - 1$ indices, `finalCurvatureArrangement` is the coordinate line spanned by
$e_i$. -/
theorem finalCurvatureArrangement_of_lt (𝔽 : Type u) [Field 𝔽] {n : ℕ} {i : Fin n}
    (hi : i.1 < n - 1) :
    finalCurvatureArrangement 𝔽 n i = Submodule.span 𝔽 {Pi.single ⟨i.1, hi⟩ 1} := by
  simp [hi]

/-- On the final index $n - 1$, `finalCurvatureArrangement` is the line spanned by the all-ones
vector. -/
theorem finalCurvatureArrangement_last (𝔽 : Type u) [Field 𝔽] {n : ℕ} (hn : 1 ≤ n) :
    finalCurvatureArrangement 𝔽 n ⟨n - 1, by omega⟩ =
      Submodule.span 𝔽 {∑ r : Fin (n - 1), Pi.single r 1} := by
  simp

private def finalGen (𝔽 : Type u) [Field 𝔽] (n : ℕ) (i : Fin n) : Fin (n - 1) → 𝔽 :=
  if h : i.1 < n - 1 then Pi.single ⟨i.1, h⟩ 1 else ∑ r : Fin (n - 1), Pi.single r 1

private theorem finalGen_apply_last (𝔽 : Type u) [Field 𝔽] {n : ℕ} {i : Fin n}
    (hi : ¬i.1 < n - 1) (r : Fin (n - 1)) : finalGen 𝔽 n i r = 1 := by
  simp [finalGen, hi, Finset.sum_apply, Pi.single_apply]

private theorem finalCurvatureArrangement_eq_span_finalGen (𝔽 : Type u) [Field 𝔽] (n : ℕ)
    (i : Fin n) :
    finalCurvatureArrangement 𝔽 n i = Submodule.span 𝔽 {finalGen 𝔽 n i} := by
  rw [finalCurvatureArrangement_apply, finalGen]; split_ifs <;> rfl

private theorem finrank_subspaceSum_finalCurvatureArrangement (𝔽 : Type u) [Field 𝔽] {n : ℕ}
    (hn : 4 ≤ n) (S : Finset (Fin n)) :
    Module.finrank 𝔽 ↥(subspaceSum (finalCurvatureArrangement 𝔽 n) S) = min S.card (n - 1) := by
  by_cases hSu : S = Finset.univ
  · subst hSu
    have htop : subspaceSum (finalCurvatureArrangement 𝔽 n) Finset.univ = ⊤ := by
      rw [eq_top_iff]; intro v _
      rw [show v = ∑ r : Fin (n - 1), v r • Pi.single r 1 from by
        ext s; simp [Finset.sum_apply, Pi.single_apply]]
      refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ (v r) ?_
      apply le_subspaceSum_of_mem (finalCurvatureArrangement 𝔽 n)
        (Finset.mem_univ (⟨r.1, by omega⟩ : Fin n))
      rw [finalCurvatureArrangement_of_lt 𝔽 r.2]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [htop, finrank_top, Module.finrank_fin_fun, Finset.card_univ, Fintype.card_fin]; omega
  · have hScard : S.card ≤ n - 1 := by
      have hlt : S.card < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSu⟩)
      rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
    have hspan : subspaceSum (finalCurvatureArrangement 𝔽 n) S =
        Submodule.span 𝔽 (Set.range fun x : ↥S ↦ finalGen 𝔽 n x.1) := by
      rw [subspaceSum_eq_biSup]
      simp_rw [finalCurvatureArrangement_eq_span_finalGen, ← Submodule.span_iUnion]
      congr 1; ext v
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range, Subtype.exists]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩,
        by rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩⟩
    have hli : LinearIndependent 𝔽 (fun x : ↥S ↦ finalGen 𝔽 n x.1) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ∉ S := by
        by_contra hall; push Not at hall; exact hSu (Finset.eq_univ_iff_forall.mpr hall)
      let iLast : Fin n := ⟨n - 1, by omega⟩
      have hglast : ∀ x : ↥S, x.1 = iLast → g x = 0 := by
        intro x hx
        have hj₀_lt : j₀.1 < n - 1 := by
          have := j₀.2
          have hx_val : x.1.1 = n - 1 := congrArg Fin.val hx
          have hne : j₀.1 ≠ n - 1 := fun h ↦ hj₀ (Fin.ext (h.trans hx_val.symm) ▸ x.2)
          omega
        let r₀ : Fin (n - 1) := ⟨j₀.1, hj₀_lt⟩
        have heval := congr_fun hg r₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        have hother : ∀ y ∈ (Finset.univ : Finset ↥S), y ≠ x → g y * finalGen 𝔽 n y.1 r₀ = 0 := by
          intro y _ hyx
          have hx_val : x.1.1 = n - 1 := congrArg Fin.val hx
          have hy_lt : y.1.1 < n - 1 := by
            have := y.1.2
            have hne : y.1.1 ≠ n - 1 := fun h ↦
              hyx (Subtype.ext (Fin.ext (h.trans hx_val.symm)))
            omega
          have hy_r : (⟨y.1.1, hy_lt⟩ : Fin (n - 1)) ≠ r₀ := fun hr ↦
            hj₀ (Fin.ext (by simpa [r₀] using congrArg Fin.val hr) ▸ y.2)
          simp [finalGen, hy_lt, Pi.single_eq_of_ne' hy_r]
        rw [Finset.sum_eq_single x hother (by simp),
          finalGen_apply_last 𝔽 (by rw [hx]; dsimp [iLast]; omega) r₀, mul_one] at heval
        exact heval
      intro x
      by_cases hxlast : x.1 = iLast
      · exact hglast x hxlast
      · have hx_lt : x.1.1 < n - 1 := by
          have := x.1.2
          have hne : x.1.1 ≠ n - 1 := fun h ↦ hxlast (Fin.ext h)
          omega
        let rx : Fin (n - 1) := ⟨x.1.1, hx_lt⟩
        have heval := congr_fun hg rx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        have hother : ∀ y ∈ (Finset.univ : Finset ↥S), y ≠ x → g y * finalGen 𝔽 n y.1 rx = 0 := by
          intro y _ hyx
          by_cases hylast : y.1 = iLast
          · rw [hglast y hylast, zero_mul]
          · have hy_lt : y.1.1 < n - 1 := by
              have := y.1.2; have hne : y.1.1 ≠ n - 1 := fun h ↦ hylast (Fin.ext h); omega
            have hy_rx : (⟨y.1.1, hy_lt⟩ : Fin (n - 1)) ≠ rx := fun hr ↦
              hyx (Subtype.ext (Fin.ext (by simpa [rx] using congrArg Fin.val hr)))
            simp [finalGen, hy_lt, Pi.single_eq_of_ne' hy_rx]
        rw [Finset.sum_eq_single x hother (by simp)] at heval
        simpa [finalGen, hx_lt, rx] using heval
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe, Nat.min_eq_left hScard]

/-- The average rank profile of `finalCurvatureArrangement` satisfies $R_k = \min(k, n - 1)$ for
all $0 \le k \le n$. -/
theorem avgRankProfile_finalCurvatureArrangement (𝔽 : Type u) [Field 𝔽] {n k : ℕ}
    (hn : 4 ≤ n) (hk : k ≤ n) :
    avgRankProfile (finalCurvatureArrangement 𝔽 n) k = ((min k (n - 1) : ℕ) : ℝ) := by
  rw [avgRankProfile_eq]
  have hcongr : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (Module.finrank 𝔽 ↥(subspaceSum (finalCurvatureArrangement 𝔽 n) S) : ℝ) =
        ((min k (n - 1) : ℕ) : ℝ) := fun S hS ↦ by
    rw [finrank_subspaceSum_finalCurvatureArrangement 𝔽 hn S, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne') _

/-- All proper graded defects $A_2,\ldots,A_{n-1}$ vanish on `finalCurvatureArrangement`. -/
theorem gradedDefect_finalCurvatureArrangement_eq_zero (𝔽 : Type u) [Field 𝔽] {n k : ℕ}
    (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k < n) :
    gradedDefect (finalCurvatureArrangement 𝔽 n) k = 0 := by
  rw [gradedDefect_eq_avgRankProfile hk2 hkn.le,
    avgRankProfile_finalCurvatureArrangement 𝔽 hn (by omega),
    avgRankProfile_finalCurvatureArrangement 𝔽 hn (by omega),
    avgRankProfile_finalCurvatureArrangement 𝔽 hn hkn.le,
    Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
    Nat.cast_sub (by omega)]
  norm_num

/-- The top graded defect $A_n$ of `finalCurvatureArrangement` equals `1`. -/
theorem gradedDefect_finalCurvatureArrangement_last (𝔽 : Type u) [Field 𝔽] {n : ℕ}
    (hn : 4 ≤ n) :
    gradedDefect (finalCurvatureArrangement 𝔽 n) n = 1 := by
  rw [gradedDefect_eq_avgRankProfile (by omega) le_rfl,
    avgRankProfile_finalCurvatureArrangement 𝔽 hn (by omega),
    avgRankProfile_finalCurvatureArrangement 𝔽 hn (by omega),
    avgRankProfile_finalCurvatureArrangement 𝔽 hn le_rfl,
    Nat.min_eq_left (by omega), Nat.min_self, Nat.min_eq_right (by omega)]
  norm_num

/-- All non-final defect gaps $B_2,\ldots,B_{n-2}$ vanish on `finalCurvatureArrangement`. -/
theorem defectGap_finalCurvatureArrangement_eq_zero (𝔽 : Type u) [Field 𝔽] {n k : ℕ}
    (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) :
    defectGap (finalCurvatureArrangement 𝔽 n) k = 0 := by
  rw [defectGap_eq,
    gradedDefect_finalCurvatureArrangement_eq_zero 𝔽 hn (by omega) (by omega),
    gradedDefect_finalCurvatureArrangement_eq_zero 𝔽 hn hk2 (by omega), sub_zero]

/-- The final defect curvature $B_{n-1}$ of `finalCurvatureArrangement` equals `1`. -/
theorem defectGap_finalCurvatureArrangement_pred (𝔽 : Type u) [Field 𝔽] {n : ℕ}
    (hn : 4 ≤ n) :
    defectGap (finalCurvatureArrangement 𝔽 n) (n - 1) = 1 := by
  rw [defectGap_eq, show n - 1 + 1 = n by omega, gradedDefect_finalCurvatureArrangement_last 𝔽 hn,
    gradedDefect_finalCurvatureArrangement_eq_zero 𝔽 hn (by omega) (by omega), sub_zero]

/-- The total dimension defect of `finalCurvatureArrangement` equals `1`. -/
theorem dimDefect_finalCurvatureArrangement (𝔽 : Type u) [Field 𝔽] {n : ℕ} (hn : 4 ≤ n) :
    dimDefect (finalCurvatureArrangement 𝔽 n) = 1 := by
  rw [dimDefect_eq]
  have hsingle : ∀ i : Fin n, (Module.finrank 𝔽 ↥(finalCurvatureArrangement 𝔽 n i) : ℝ) = 1 :=
    fun i ↦ by
      rw [← subspaceSum_singleton (finalCurvatureArrangement 𝔽 n) i,
        finrank_subspaceSum_finalCurvatureArrangement 𝔽 hn {i},
        Finset.card_singleton, Nat.min_eq_left (by omega), Nat.cast_one]
  have huniv : Module.finrank 𝔽 ↥(⨆ i : Fin n, finalCurvatureArrangement 𝔽 n i) = n - 1 := by
    rw [← subspaceSum_univ (finalCurvatureArrangement 𝔽 n),
      finrank_subspaceSum_finalCurvatureArrangement 𝔽 hn Finset.univ,
      Finset.card_univ, Fintype.card_fin, Nat.min_eq_right (by omega)]
  simp_rw [hsingle]
  rw [huniv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- Every contracted Kinser slack of `finalCurvatureArrangement` at interaction orders
$2 \le k \le n - 2$ vanishes, even though its total dimension defect equals `1`. -/
theorem contractedKinserSlack_finalCurvatureArrangement_eq_zero (𝔽 : Type u) [Field 𝔽]
    {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k - 2)
    (π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S)) :
    contractedKinserSlack (finalCurvatureArrangement 𝔽 n) S π = 0 :=
  (defectGap_eq_zero_iff_contractedKinserSlack_eq_zero hn hk2 hkn
    (finalCurvatureArrangement 𝔽 n)).mp
    (defectGap_finalCurvatureArrangement_eq_zero 𝔽 hn hk2 hkn) S hS π

end FinalCurvatureExample

end Papers.arxiv_2610_06739
