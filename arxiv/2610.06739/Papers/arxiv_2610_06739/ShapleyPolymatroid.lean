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

public import PaperLib.Combinatorics.Polymatroid.Basic
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.GameTheory.RandomOrderValue
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2610_06739.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearly Representable Polymatroids and the Shapley–Grassmann Correspondence

This module establishes the polymatroidal and cooperative-game-theoretic structure of finite
subspace arrangements over an arbitrary field:

- **Representable integral polymatroids**: monotonicity and submodularity of `subspaceRank` and
  `subspaceRankReal` via the two-subspace Grassmann formula, the finite integer polymatroid
  `subspacePolymatroid`, and bridges to `IsPolymatroidFn` and
  `InformationTheory.IsPolymatroidRank`.
- **Marginal dimension and Shapley–Grassmann correspondence**: exact marginal rank identity
  `subspaceRankReal_insert_sub`, weight bridge `shapleyWeight_eq_grassmannCoeff`, the
  Shapley–Grassmann formula `shapleyValue_subspaceRankReal`, and Shapley-efficiency recovery of
  the symmetric Grassmann identity (`sum_shapleyValue_subspaceRankReal`,
  `finrank_iSup_eq_sum_via_shapley`).
- **Expected marginal dimension and polymatroid polyhedra**: uniform permutation-average formula
  `shapleyValue_subspaceRankReal_eq_perm_avg`, membership of ordered marginal allocations and the
  Shapley allocation in `basePolyhedron`, fractional Shapley shares (`2 / 3`) on `threeLines`, and
  complete rank, inclusion–exclusion discrepancy (`threePlanes_inclusion_exclusion_eq_four`),
  Grassmann-contribution, Shapley, independence-polytope, base-polyhedron, extreme-point vertex
  (`extremePoints_basePolyhedron_threePlanes_eq_permutations`), and convex-hull
  (`basePolyhedron_threePlanes_eq_convexHull_extremePoints`) characterizations for three planes
  sharing a common line (`threePlanes`) over any field.

All results hold under standard Lean axioms.

## Source correspondence

- Source: Masoud Gharahi, Diego Ponterio, *Symmetric Grassmann Formulas: Monotone
  Dimension-Defect Hierarchies*, `arXiv:2610.06739v1`
  (`Sym-Grassmann.tex`):
  `\label{rank-function-S}`,
  `\label{fig:polymatroid-Shapley}`.
-/

public section

namespace Papers.arxiv_2610_06739

universe u v

section RepresentablePolymatroid

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Inclusion $U_{A \cap B} \subseteq U_A \cap U_B$ between partial subspace sums. -/
theorem subspaceSum_inter_le_inf {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (A B : Finset (Fin n)) :
    subspaceSum Vfam (A ∩ B) ≤ subspaceSum Vfam A ⊓ subspaceSum Vfam B :=
  le_inf (subspaceSum_mono Vfam Finset.inter_subset_left)
    (subspaceSum_mono Vfam Finset.inter_subset_right)

variable [FiniteDimensional 𝔽 V]

/-- Two-subspace Grassmann identity $\dim(U_A + U_B) + \dim(U_A \cap U_B) =
\mathfrak{r}(A) + \mathfrak{r}(B)$ for partial subspace sums. -/
theorem finrank_subspaceSum_sup_add_inf {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (A B : Finset (Fin n)) :
    Module.finrank 𝔽 ↥(subspaceSum Vfam A ⊔ subspaceSum Vfam B) +
      Module.finrank 𝔽 ↥(subspaceSum Vfam A ⊓ subspaceSum Vfam B) =
      subspaceRank Vfam A + subspaceRank Vfam B := by
  rw [subspaceRank_eq, subspaceRank_eq, Submodule.finrank_sup_add_finrank_inf_eq]

/-- Monotonicity of the natural-number subspace-sum rank function `subspaceRank Vfam`. -/
theorem subspaceRank_mono {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    Monotone (subspaceRank Vfam) := fun _ _ hAB ↦ by
  rw [subspaceRank_eq, subspaceRank_eq]; exact Submodule.finrank_mono (subspaceSum_mono Vfam hAB)

/-- Submodularity $\mathfrak{r}(A \cup B) + \mathfrak{r}(A \cap B) \le \mathfrak{r}(A) +
\mathfrak{r}(B)$ of `subspaceRank Vfam` from the two-subspace Grassmann formula. -/
theorem subspaceRank_submodular {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (A B : Finset (Fin n)) :
    subspaceRank Vfam (A ∪ B) + subspaceRank Vfam (A ∩ B) ≤
      subspaceRank Vfam A + subspaceRank Vfam B := by
  rw [← finrank_subspaceSum_sup_add_inf Vfam A B, subspaceRank_eq Vfam (A ∪ B),
    subspaceSum_union, subspaceRank_eq Vfam (A ∩ B)]
  exact Nat.add_le_add_left (Submodule.finrank_mono (subspaceSum_inter_le_inf Vfam A B)) _

/-- Monotonicity of the real-valued polymatroid rank function `subspaceRankReal Vfam`. -/
theorem subspaceRankReal_mono {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    Monotone (subspaceRankReal Vfam) := fun _ _ hAB ↦ by
  rw [subspaceRankReal_eq, subspaceRankReal_eq]
  exact Nat.cast_le.mpr (subspaceRank_mono Vfam hAB)

/-- Submodularity of the real-valued polymatroid rank function `subspaceRankReal Vfam`. -/
theorem subspaceRankReal_submodular {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (A B : Finset (Fin n)) :
    subspaceRankReal Vfam (A ∪ B) + subspaceRankReal Vfam (A ∩ B) ≤
      subspaceRankReal Vfam A + subspaceRankReal Vfam B := by
  simp only [subspaceRankReal_eq, ← Nat.cast_add, Nat.cast_le]
  exact subspaceRank_submodular Vfam A B

/-- `subspaceRankReal Vfam` is a real-valued polymatroid rank function (`IsPolymatroidFn`). -/
theorem isPolymatroidFn_subspaceRankReal {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    IsPolymatroidFn (subspaceRankReal Vfam) :=
  ⟨subspaceRankReal_empty Vfam, subspaceRankReal_mono Vfam,
    (TauCeti.isSubmodular_def _).mpr (subspaceRankReal_submodular Vfam)⟩

/-- `subspaceRankReal Vfam` satisfies `InformationTheory.IsPolymatroidRank`. -/
theorem isPolymatroidRank_subspaceRankReal {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    InformationTheory.IsPolymatroidRank (subspaceRankReal Vfam) :=
  InformationTheory.isPolymatroidRank_iff.mpr
    ⟨subspaceRankReal_empty Vfam, subspaceRankReal_mono Vfam, subspaceRankReal_submodular Vfam⟩

/-- The finite integer `Polymatroid (Fin n)` linearly represented by `Vfam` on `Set.univ`. -/
noncomputable def subspacePolymatroid {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    Polymatroid (Fin n) :=
  Polymatroid.ofSetRank Set.univ Set.finite_univ
    (fun X ↦ subspaceRank Vfam (Set.finite_univ.subset (Set.subset_univ X)).toFinset) (by simp)
    (fun _ _ hXY _ ↦ subspaceRank_mono Vfam (Set.Finite.toFinset_subset_toFinset.mpr hXY))
    (fun X Y _ _ ↦ by
      rw [Set.Finite.toFinset_inter, Set.Finite.toFinset_union, add_comm]
      exact subspaceRank_submodular Vfam _ _)

theorem subspacePolymatroid_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspacePolymatroid Vfam =
      Polymatroid.ofSetRank Set.univ Set.finite_univ
        (fun X ↦ subspaceRank Vfam (Set.finite_univ.subset (Set.subset_univ X)).toFinset)
        (by simp)
        (fun _ _ hXY _ ↦ subspaceRank_mono Vfam (Set.Finite.toFinset_subset_toFinset.mpr hXY))
        (fun X Y _ _ ↦ by
          rw [Set.Finite.toFinset_inter, Set.Finite.toFinset_union, add_comm]
          exact subspaceRank_submodular Vfam _ _) := by rfl

@[simp, grind =] theorem subspacePolymatroid_ground {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    (subspacePolymatroid Vfam).E = Set.univ := by
  rw [subspacePolymatroid_def, Polymatroid.ofSetRank_ground]

/-- Evaluating `(subspacePolymatroid Vfam).rk X` agrees with `subspaceRank Vfam` on `X`. -/
theorem subspacePolymatroid_rk {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (X : Set (Fin n)) :
    (subspacePolymatroid Vfam).rk X =
      subspaceRank Vfam (Set.finite_univ.subset (Set.subset_univ X)).toFinset := by
  rw [subspacePolymatroid_def, Polymatroid.ofSetRank_rk, Set.inter_univ]

@[simp, grind =] theorem subspacePolymatroid_rk_coe {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) :
    (subspacePolymatroid Vfam).rk (S : Set (Fin n)) = subspaceRank Vfam S := by
  rw [subspacePolymatroid_rk]; congr 1; ext; simp

@[simp, grind =] theorem subspacePolymatroid_r {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    (subspacePolymatroid Vfam).r = Module.finrank 𝔽 ↥(⨆ i, Vfam i) := by
  rw [Polymatroid.r_def, subspacePolymatroid_ground, ← Finset.coe_univ,
    subspacePolymatroid_rk_coe, subspaceRank_univ]

end RepresentablePolymatroid

section ShapleyGrassmann

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Shapley efficiency for `subspaceRankReal Vfam`: the Shapley allocations sum to
$\dim(\sum_i V_i)$. -/
theorem sum_shapleyValue_subspaceRankReal {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    ∑ i : Fin n, GameTheory.shapleyValue (subspaceRankReal Vfam) i =
      (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) := by
  rw [GameTheory.sum_shapleyValue_of_empty (subspaceRankReal_empty Vfam), subspaceRankReal_univ]

/-- Total dimension defect equals $\sum_i (\dim(V_i) - \phi_i(\mathfrak{r}))$. -/
theorem dimDefect_eq_sum_sub_shapleyValue {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam =
      ∑ i : Fin n,
        ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
          GameTheory.shapleyValue (subspaceRankReal Vfam) i) := by
  rw [dimDefect_eq, Finset.sum_sub_distrib, sum_shapleyValue_subspaceRankReal]

variable [FiniteDimensional 𝔽 V]

/-- Marginal rank identity $\mathfrak{r}(S \cup \{i\}) - \mathfrak{r}(S) =
\dim(V_i) - \dim(V_i \cap \sum_{j \in S} V_j)$. -/
theorem subspaceRankReal_insert_sub {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n)
    (S : Finset (Fin n)) :
    subspaceRankReal Vfam (insert i S) - subspaceRankReal Vfam S =
      (Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
        (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) := by
  have hgrass :
      (Module.finrank 𝔽 ↥(Vfam i ⊔ subspaceSum Vfam S) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) =
        (Module.finrank 𝔽 ↥(Vfam i) : ℝ) + (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (Vfam i) (subspaceSum Vfam S)
  rw [subspaceRankReal_eq, subspaceRankReal_eq, subspaceRank_eq, subspaceRank_eq,
    subspaceSum_insert]; linarith

/-- Expresses `marginalReturn (subspaceRankReal Vfam) i S` via intersection dimension loss. -/
theorem marginalReturn_subspaceRankReal {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n)
    (S : Finset (Fin n)) :
    marginalReturn (subspaceRankReal Vfam) i S =
      (Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
        (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) := by
  rw [marginalReturn_def, subspaceRankReal_insert_sub]

/-- For `s < n`, `GameTheory.shapleyWeight n s` equals `grassmannCoeff n (s + 1)`. -/
theorem shapleyWeight_eq_grassmannCoeff {n s : ℕ} (hs : s < n) :
    GameTheory.shapleyWeight n s = grassmannCoeff n (s + 1) := by
  rw [GameTheory.shapleyWeight_eq_inv_succ_mul_choose hs, grassmannCoeff_eq]

/-- **Shapley–Grassmann correspondence**: for `subspaceRankReal Vfam`, player `i`'s Shapley value
equals $\dim(V_i)$ minus the `grassmannCoeff`-weighted intersection losses over nonempty
$S \subseteq [n] \setminus \{i\}$. -/
theorem shapleyValue_subspaceRankReal {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    GameTheory.shapleyValue (subspaceRankReal Vfam) i =
      (Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
        ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
          grassmannCoeff n (S.card + 1) *
            (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) := by
  rw [GameTheory.shapleyValue_eq]
  have hterm : ∀ S ∈ (Finset.univ.erase i).powerset,
      GameTheory.shapleyWeight (Fintype.card (Fin n)) S.card *
          (subspaceRankReal Vfam (insert i S) - subspaceRankReal Vfam S) =
        GameTheory.shapleyWeight (Fintype.card (Fin n)) S.card *
          (Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
        grassmannCoeff n (S.card + 1) *
          (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) := by
    intro S hS
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    rw [subspaceRankReal_insert_sub, mul_sub]; congr 1
    rw [Fintype.card_fin, shapleyWeight_eq_grassmannCoeff (by have := i.pos; omega)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    GameTheory.sum_shapleyWeight_powerset_erase i, one_mul]
  congr 1; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with hne
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, subspaceSum_empty, inf_bot_eq, finrank_bot]; simp

/-- Deducing the symmetric Grassmann formula directly from `shapleyValue_subspaceRankReal` and
Shapley efficiency (`GameTheory.sum_shapleyValue_of_empty`). -/
theorem finrank_iSup_eq_sum_via_shapley {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) =
      ∑ i : Fin n,
        ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
          ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
            grassmannCoeff n (S.card + 1) *
              (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)) := by
  rw [← sum_shapleyValue_subspaceRankReal Vfam]
  exact Finset.sum_congr rfl fun i _ ↦ shapleyValue_subspaceRankReal Vfam i

end ShapleyGrassmann

section ExpectedMarginalDimension

/-- Agreement of `GameTheory.orderPred π i` and `predSet π i` for `π : Equiv.Perm (Fin n)`. -/
theorem orderPred_eq_predSet {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    GameTheory.orderPred π i = predSet π i := by
  ext j; rw [GameTheory.mem_orderPred_iff, mem_predSet_iff]

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
  [FiniteDimensional 𝔽 V]

/-- Expected marginal dimension formula: `GameTheory.shapleyValue (subspaceRankReal Vfam) i`
equals the uniform average over $\pi \in \mathfrak{S}_n$ of
$\dim(V_i) - \dim(V_i \cap \sum_{j \in \mathrm{Pred}_\pi(i)} V_j)$. -/
theorem shapleyValue_subspaceRankReal_eq_perm_avg {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (i : Fin n) :
    GameTheory.shapleyValue (subspaceRankReal Vfam) i =
      (n.factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
            (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (predSet π i)) : ℝ)) := by
  rw [GameTheory.shapleyValue_fin_eq_perm_avg]; congr 1
  exact Finset.sum_congr rfl fun π _ ↦ by rw [orderPred_eq_predSet, subspaceRankReal_insert_sub]

/-- Along every permutation `π : Equiv.Perm (Fin n)`, the ordered marginal-dimension allocation
`i ↦ marginalReturn (subspaceRankReal Vfam) i (predSet π i)` lies in `basePolyhedron`. -/
theorem marginalReturn_predSet_mem_basePolyhedron {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (π : Equiv.Perm (Fin n)) :
    (fun i ↦ marginalReturn (subspaceRankReal Vfam) i (predSet π i)) ∈
      basePolyhedron (subspaceRankReal Vfam) := by
  set f := subspaceRankReal Vfam
  have hf : IsPolymatroidFn f := isPolymatroidFn_subspaceRankReal Vfam
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]; refine ⟨fun S ↦ ?_, ?_⟩
  · let pref : ℕ → Finset (Fin n) := fun m ↦
      ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m).image π) ∩ S
    have hpref0 : pref 0 = ∅ := by ext; simp [pref]
    have hprefn : pref n = S := by
      ext x; simp only [pref, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨⟨π.symm x, (π.symm x).isLt, π.apply_symm_apply x⟩, hx⟩⟩
    have hstep : ∀ k : Fin n,
        (if π k ∈ S then marginalReturn f (π k) (predSet π (π k)) else 0) ≤
          f (pref ((k : ℕ) + 1)) - f (pref (k : ℕ)) := by
      intro k
      have hflt0 : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ)) = Finset.Iio k := by
        ext; simp
      have hflt1 : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ) + 1) =
          insert k (Finset.Iio k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_Iio, Fin.ext_iff]; omega
      have hp0 : pref (k : ℕ) = ((Finset.Iio k).image π) ∩ S := by dsimp [pref]; rw [hflt0]
      have hp1 : pref ((k : ℕ) + 1) = (insert (π k) ((Finset.Iio k).image π)) ∩ S := by
        dsimp [pref]; rw [hflt1, Finset.image_insert]
      rw [hp0, hp1, predSet_apply_eq_image_Iio]; split_ifs with hk
      · rw [Finset.insert_inter_of_mem hk, ← marginalReturn_def]
        exact hf.marginalReturn_le_of_subset Finset.inter_subset_left (π k)
      · rw [Finset.insert_inter_of_notMem hk, sub_self]
    calc
      (∑ i ∈ S, marginalReturn f i (predSet π i)) =
          ∑ i : Fin n, if i ∈ S then marginalReturn f i (predSet π i) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ k : Fin n, if π k ∈ S then marginalReturn f (π k) (predSet π (π k)) else 0 := by
            rw [← Equiv.sum_comp π]
      _ ≤ ∑ k : Fin n, (f (pref ((k : ℕ) + 1)) - f (pref (k : ℕ))) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∑ m ∈ Finset.range n, (f (pref (m + 1)) - f (pref m)) :=
            Fin.sum_univ_eq_sum_range (fun m ↦ f (pref (m + 1)) - f (pref m)) n
      _ = f (pref n) - f (pref 0) := Finset.sum_range_sub (fun m ↦ f (pref m)) n
      _ = f S := by rw [hprefn, hpref0, hf.map_empty, sub_zero]
  · have htel := GameTheory.sum_marginal_orderPred π f
    simp_rw [orderPred_eq_predSet, ← marginalReturn_def] at htel
    rw [htel, hf.map_empty, sub_zero]

/-- `GameTheory.shapleyValue (subspaceRankReal Vfam)` lies in `basePolyhedron` as the barycenter
of the ordered marginal-dimension vertices. -/
theorem shapleyValue_subspaceRankReal_mem_basePolyhedron {n : ℕ}
    (Vfam : Fin n → Submodule 𝔽 V) :
    GameTheory.shapleyValue (subspaceRankReal Vfam) ∈ basePolyhedron (subspaceRankReal Vfam) := by
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]; refine ⟨fun S ↦ ?_, ?_⟩
  · have havg : ∀ i ∈ S, GameTheory.shapleyValue (subspaceRankReal Vfam) i =
        (n.factorial : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n), marginalReturn (subspaceRankReal Vfam) i (predSet π i) := by
      intro i _; rw [shapleyValue_subspaceRankReal_eq_perm_avg]
      simp_rw [marginalReturn_subspaceRankReal]
    rw [Finset.sum_congr rfl havg, ← Finset.mul_sum, Finset.sum_comm]
    have hbound : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        (∑ i ∈ S, marginalReturn (subspaceRankReal Vfam) i (predSet π i)) ≤
          subspaceRankReal Vfam S :=
      fun π _ ↦ (marginalReturn_predSet_mem_basePolyhedron Vfam π).1 S
    calc
      (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
          ∑ i ∈ S, marginalReturn (subspaceRankReal Vfam) i (predSet π i) ≤
        (n.factorial : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin n), subspaceRankReal Vfam S :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)
      _ = subspaceRankReal Vfam S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  · rw [sum_shapleyValue_subspaceRankReal, subspaceRankReal_univ]

end ExpectedMarginalDimension

private lemma fin3_pair_of_two_le_card {S : Finset (Fin 3)} (hS : 2 ≤ S.card) :
    (0 ∈ S ∧ 1 ∈ S) ∨ (0 ∈ S ∧ 2 ∈ S) ∨ (1 ∈ S ∧ 2 ∈ S) := by
  by_contra hnot
  have : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  omega

section ThreeLinesShapley

variable {𝔽 : Type u} [Field 𝔽]

private lemma finrank_threeLines_aux (i : Fin 3) :
    Module.finrank 𝔽 ↥(threeLines 𝔽 i) = 1 := by
  fin_cases i
  · change Module.finrank 𝔽 ↥(threeLines 𝔽 0) = 1; rw [threeLines_zero]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 0)
  · change Module.finrank 𝔽 ↥(threeLines 𝔽 1) = 1; rw [threeLines_one]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 1)
  · change Module.finrank 𝔽 ↥(threeLines 𝔽 2) = 1; rw [threeLines_two]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 0)

private lemma subspaceSum_threeLines_eq_top {S : Finset (Fin 3)} (hS : 2 ≤ S.card) :
    subspaceSum (threeLines 𝔽) S = ⊤ := by
  have he0 : Pi.single 0 (1 : 𝔽) ∈ threeLines 𝔽 0 := by
    rw [threeLines_zero]; exact Submodule.subset_span (Set.mem_singleton _)
  have he1 : Pi.single 1 (1 : 𝔽) ∈ threeLines 𝔽 1 := by
    rw [threeLines_one]; exact Submodule.subset_span (Set.mem_singleton _)
  have he01 : Pi.single 0 (1 : 𝔽) + Pi.single 1 1 ∈ threeLines 𝔽 2 := by
    rw [threeLines_two]; exact Submodule.subset_span (Set.mem_singleton _)
  have hmem : Pi.single 0 (1 : 𝔽) ∈ subspaceSum (threeLines 𝔽) S ∧
      Pi.single 1 (1 : 𝔽) ∈ subspaceSum (threeLines 𝔽) S := by
    rcases fin3_pair_of_two_le_card hS with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_subspaceSum_of_mem _ h0 he0, le_subspaceSum_of_mem _ h1 he1⟩
    · have ha := le_subspaceSum_of_mem (threeLines 𝔽) h0 he0
      have hab := le_subspaceSum_of_mem (threeLines 𝔽) h2 he01
      exact ⟨ha, by simpa using (subspaceSum (threeLines 𝔽) S).sub_mem hab ha⟩
    · have hb := le_subspaceSum_of_mem (threeLines 𝔽) h1 he1
      have hab := le_subspaceSum_of_mem (threeLines 𝔽) h2 he01
      exact ⟨by simpa using (subspaceSum (threeLines 𝔽) S).sub_mem hab hb, hb⟩
  rw [eq_top_iff]; intro v _
  have hv : v = v 0 • Pi.single 0 (1 : 𝔽) + v 1 • Pi.single 1 (1 : 𝔽) := by
    ext k; fin_cases k <;> simp
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem.1) (Submodule.smul_mem _ _ hmem.2)

private lemma subspaceRank_threeLines (S : Finset (Fin 3)) :
    subspaceRank (threeLines 𝔽) S = min S.card 2 := by
  rcases hcard : S.card with _ | _ | m
  · rw [Finset.card_eq_zero.mp hcard, subspaceRank_empty]; rfl
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [subspaceRank_singleton, finrank_threeLines_aux]; rfl
  · rw [subspaceRank_eq, subspaceSum_threeLines_eq_top (by omega), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega

private lemma subspaceRankReal_threeLines_eq_capTwoGame :
    subspaceRankReal (threeLines 𝔽) = GameTheory.capTwoGame := by
  ext S; rw [subspaceRankReal_eq, subspaceRank_threeLines, GameTheory.capTwoGame_apply]

/-- Non-integrality of the Shapley allocation on `threeLines`: each planar line receives share
$2 / 3$ of the total dimension $2$ over any field `𝔽`. -/
theorem shapleyValue_threeLines (i : Fin 3) :
    GameTheory.shapleyValue (subspaceRankReal (threeLines 𝔽)) i = 2 / 3 := by
  rw [subspaceRankReal_threeLines_eq_capTwoGame, GameTheory.shapleyValue_capTwoGame]

/-- The Shapley value $2 / 3$ assigned to each line in `threeLines 𝔽` is not an integer. -/
theorem shapleyValue_threeLines_ne_intCast (i : Fin 3) (m : ℤ) :
    GameTheory.shapleyValue (subspaceRankReal (threeLines 𝔽)) i ≠ (m : ℝ) := by
  rw [shapleyValue_threeLines]; intro h
  have : 3 * m = 2 := by exact_mod_cast (by linarith : (3 : ℝ) * (m : ℝ) = 2)
  omega

end ThreeLinesShapley

section ThreePlanes

/-- Arrangement of three planes in $\mathbb{F}^3$ sharing the common line spanned by $e_0$:
$\mathrm{span}\{e_0, e_1\}$, $\mathrm{span}\{e_0, e_2\}$, and
$\mathrm{span}\{e_0, e_1 + e_2\}$. -/
def threePlanes (𝔽 : Type u) [Field 𝔽] (i : Fin 3) : Submodule 𝔽 (Fin 3 → 𝔽) :=
  match i with
  | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1, Pi.single 1 1}
  | ⟨1, _⟩ => Submodule.span 𝔽 {Pi.single 0 1, Pi.single 2 1}
  | ⟨2, _⟩ => Submodule.span 𝔽 {Pi.single 0 1, Pi.single 1 1 + Pi.single 2 1}

theorem threePlanes_def (𝔽 : Type u) [Field 𝔽] :
    threePlanes 𝔽 = fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1, Pi.single 1 1}
      | ⟨1, _⟩ => Submodule.span 𝔽 {Pi.single 0 1, Pi.single 2 1}
      | ⟨2, _⟩ => Submodule.span 𝔽 {Pi.single 0 1, Pi.single 1 1 + Pi.single 2 1} := by rfl

@[simp, grind =] theorem threePlanes_zero (𝔽 : Type u) [Field 𝔽] :
    threePlanes 𝔽 0 = Submodule.span 𝔽 {Pi.single 0 1, Pi.single 1 1} := by rfl
@[simp, grind =] theorem threePlanes_one (𝔽 : Type u) [Field 𝔽] :
    threePlanes 𝔽 1 = Submodule.span 𝔽 {Pi.single 0 1, Pi.single 2 1} := by rfl
@[simp, grind =] theorem threePlanes_two (𝔽 : Type u) [Field 𝔽] :
    threePlanes 𝔽 2 = Submodule.span 𝔽 {Pi.single 0 1, Pi.single 1 1 + Pi.single 2 1} := by rfl

variable {𝔽 : Type u} [Field 𝔽]

private lemma mem_threePlanes_zero_iff (v : Fin 3 → 𝔽) : v ∈ threePlanes 𝔽 0 ↔ v 2 = 0 := by
  rw [threePlanes_zero, Submodule.mem_span_pair]
  exact ⟨by rintro ⟨a, b, rfl⟩; simp,
    fun hv ↦ ⟨v 0, v 1, by ext k; fin_cases k <;> simp [hv]⟩⟩

private lemma mem_threePlanes_one_iff (v : Fin 3 → 𝔽) : v ∈ threePlanes 𝔽 1 ↔ v 1 = 0 := by
  rw [threePlanes_one, Submodule.mem_span_pair]
  exact ⟨by rintro ⟨a, b, rfl⟩; simp,
    fun hv ↦ ⟨v 0, v 2, by ext k; fin_cases k <;> simp [hv]⟩⟩

private lemma mem_threePlanes_two_iff (v : Fin 3 → 𝔽) : v ∈ threePlanes 𝔽 2 ↔ v 1 = v 2 := by
  rw [threePlanes_two, Submodule.mem_span_pair]
  exact ⟨by rintro ⟨a, b, rfl⟩; simp,
    fun hv ↦ ⟨v 0, v 1, by ext k; fin_cases k <;> simp [hv]⟩⟩

private lemma mem_span_e0_iff (v : Fin 3 → 𝔽) :
    v ∈ Submodule.span 𝔽 ({Pi.single 0 (1 : 𝔽)} : Set (Fin 3 → 𝔽)) ↔ v 1 = 0 ∧ v 2 = 0 := by
  rw [Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨a, rfl⟩; simp,
    fun ⟨hv1, hv2⟩ ↦ ⟨v 0, by ext k; fin_cases k <;> simp [hv1, hv2]⟩⟩

private lemma finrank_span_pair_of_linIndep {u w : Fin 3 → 𝔽}
    (h : ∀ a b : 𝔽, a • u + b • w = 0 → a = 0 ∧ b = 0) :
    Module.finrank 𝔽 ↥(Submodule.span 𝔽 ({u, w} : Set (Fin 3 → 𝔽))) = 2 := by
  have hrange : Set.range ![u, w] = ({u, w} : Set (Fin 3 → 𝔽)) := by ext; simp [or_comm]
  have hli : LinearIndependent 𝔽 ![u, w] := Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
    rw [Fin.sum_univ_two] at hg; obtain ⟨h0, h1⟩ := h (g 0) (g 1) hg; fin_cases k <;> assumption
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Each of the three planes in `threePlanes 𝔽` has dimension `2` over any field `𝔽`. -/
theorem finrank_threePlanes (i : Fin 3) : Module.finrank 𝔽 ↥(threePlanes 𝔽 i) = 2 := by
  fin_cases i
  · change Module.finrank 𝔽 ↥(threePlanes 𝔽 0) = 2; rw [threePlanes_zero]
    exact finrank_span_pair_of_linIndep fun a b hab ↦
      ⟨by simpa using congr_fun hab 0, by simpa using congr_fun hab 1⟩
  · change Module.finrank 𝔽 ↥(threePlanes 𝔽 1) = 2; rw [threePlanes_one]
    exact finrank_span_pair_of_linIndep fun a b hab ↦
      ⟨by simpa using congr_fun hab 0, by simpa using congr_fun hab 2⟩
  · change Module.finrank 𝔽 ↥(threePlanes 𝔽 2) = 2; rw [threePlanes_two]
    exact finrank_span_pair_of_linIndep fun a b hab ↦
      ⟨by simpa using congr_fun hab 0, by simpa using congr_fun hab 1⟩

private lemma threePlanes_inf_of_lt {i j : Fin 3} (hij : i < j) :
    threePlanes 𝔽 i ⊓ threePlanes 𝔽 j = Submodule.span 𝔽 {Pi.single 0 1} := by
  rw [Fin.lt_def] at hij; ext v; rw [Submodule.mem_inf, mem_span_e0_iff]
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;> dsimp at hij
  · omega
  · change v ∈ threePlanes 𝔽 0 ∧ v ∈ threePlanes 𝔽 1 ↔ v 1 = 0 ∧ v 2 = 0
    rw [mem_threePlanes_zero_iff, mem_threePlanes_one_iff, and_comm]
  · change v ∈ threePlanes 𝔽 0 ∧ v ∈ threePlanes 𝔽 2 ↔ v 1 = 0 ∧ v 2 = 0
    rw [mem_threePlanes_zero_iff, mem_threePlanes_two_iff]
    exact ⟨fun ⟨h2, h12⟩ ↦ ⟨h12.trans h2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.trans h2.symm⟩⟩
  · omega
  · omega
  · omega
  · change v ∈ threePlanes 𝔽 1 ∧ v ∈ threePlanes 𝔽 2 ↔ v 1 = 0 ∧ v 2 = 0
    rw [mem_threePlanes_one_iff, mem_threePlanes_two_iff]
    exact ⟨fun ⟨h1, h12⟩ ↦ ⟨h1, h12.symm.trans h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.trans h2.symm⟩⟩
  all_goals omega

/-- Every pair of distinct planes in `threePlanes 𝔽` intersects in $\mathrm{span}\{e_0\}$. -/
theorem threePlanes_inf_eq_span_e0 {i j : Fin 3} (hij : i ≠ j) :
    threePlanes 𝔽 i ⊓ threePlanes 𝔽 j = Submodule.span 𝔽 {Pi.single 0 1} := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact threePlanes_inf_of_lt hlt
  · exact (hij rfl).elim
  · rw [inf_comm]; exact threePlanes_inf_of_lt hgt

/-- The global intersection `commonCore (threePlanes 𝔽)` equals $\mathrm{span}\{e_0\}$. -/
theorem commonCore_threePlanes :
    commonCore (threePlanes 𝔽) = Submodule.span 𝔽 {Pi.single 0 1} := by
  rw [commonCore_eq]; refine le_antisymm ?_ (le_iInf fun i ↦ ?_)
  · rw [← threePlanes_inf_eq_span_e0 (by decide : (0 : Fin 3) ≠ 1)]
    exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]; rcases i with ⟨_ | _ | _ | i, hi⟩
    · change Pi.single 0 (1 : 𝔽) ∈ threePlanes 𝔽 0; rw [mem_threePlanes_zero_iff]; simp
    · change Pi.single 0 (1 : 𝔽) ∈ threePlanes 𝔽 1; rw [mem_threePlanes_one_iff]; simp
    · change Pi.single 0 (1 : 𝔽) ∈ threePlanes 𝔽 2; rw [mem_threePlanes_two_iff]; simp
    · omega

/-- Every pair of distinct planes in `threePlanes 𝔽` has intersection dimension `1`. -/
theorem finrank_threePlanes_inf {i j : Fin 3} (hij : i ≠ j) :
    Module.finrank 𝔽 ↥(threePlanes 𝔽 i ⊓ threePlanes 𝔽 j) = 1 := by
  rw [threePlanes_inf_eq_span_e0 hij]
  exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 0)

private lemma subspaceSum_threePlanes_eq_top_of_two_le {S : Finset (Fin 3)} (hS : 2 ≤ S.card) :
    subspaceSum (threePlanes 𝔽) S = ⊤ := by
  have he0_0 : Pi.single 0 (1 : 𝔽) ∈ threePlanes 𝔽 0 := by rw [mem_threePlanes_zero_iff]; simp
  have he1_0 : Pi.single 1 (1 : 𝔽) ∈ threePlanes 𝔽 0 := by rw [mem_threePlanes_zero_iff]; simp
  have he0_1 : Pi.single 0 (1 : 𝔽) ∈ threePlanes 𝔽 1 := by rw [mem_threePlanes_one_iff]; simp
  have he2_1 : Pi.single 2 (1 : 𝔽) ∈ threePlanes 𝔽 1 := by rw [mem_threePlanes_one_iff]; simp
  have he12_2 : Pi.single 1 (1 : 𝔽) + Pi.single 2 1 ∈ threePlanes 𝔽 2 := by
    rw [mem_threePlanes_two_iff]; simp
  have hbasis : Pi.single 0 (1 : 𝔽) ∈ subspaceSum (threePlanes 𝔽) S ∧
      Pi.single 1 (1 : 𝔽) ∈ subspaceSum (threePlanes 𝔽) S ∧
      Pi.single 2 (1 : 𝔽) ∈ subspaceSum (threePlanes 𝔽) S := by
    rcases fin3_pair_of_two_le_card hS with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_subspaceSum_of_mem _ h0 he0_0, le_subspaceSum_of_mem _ h0 he1_0,
        le_subspaceSum_of_mem _ h1 he2_1⟩
    · have he1 := le_subspaceSum_of_mem (threePlanes 𝔽) h0 he1_0
      have he12 := le_subspaceSum_of_mem (threePlanes 𝔽) h2 he12_2
      exact ⟨le_subspaceSum_of_mem _ h0 he0_0, he1,
        by simpa using (subspaceSum (threePlanes 𝔽) S).sub_mem he12 he1⟩
    · have he2 := le_subspaceSum_of_mem (threePlanes 𝔽) h1 he2_1
      have he12 := le_subspaceSum_of_mem (threePlanes 𝔽) h2 he12_2
      exact ⟨le_subspaceSum_of_mem _ h1 he0_1,
        by simpa using (subspaceSum (threePlanes 𝔽) S).sub_mem he12 he2, he2⟩
  rw [eq_top_iff]; intro v _
  have hv : v = v 0 • Pi.single 0 (1 : 𝔽) + v 1 • Pi.single 1 (1 : 𝔽) +
      v 2 • Pi.single 2 (1 : 𝔽) := by ext k; fin_cases k <;> simp
  rw [hv]; exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hbasis.1) (Submodule.smul_mem _ _ hbasis.2.1))
    (Submodule.smul_mem _ _ hbasis.2.2)

/-- Any coalition `S` of at least two planes in `threePlanes 𝔽` has polymatroid rank `3`. -/
theorem subspaceRank_threePlanes_of_two_le {S : Finset (Fin 3)} (hS : 2 ≤ S.card) :
    subspaceRank (threePlanes 𝔽) S = 3 := by
  rw [subspaceRank_eq, subspaceSum_threePlanes_eq_top_of_two_le hS, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Each plane in `threePlanes 𝔽` meets the sum of the remaining two planes in dimension `2`. -/
theorem finrank_threePlanes_inf_properSum (i : Fin 3) :
    Module.finrank 𝔽 ↥(threePlanes 𝔽 i ⊓ properSum (threePlanes 𝔽) i) = 2 := by
  have hcard : 2 ≤ (Finset.univ.erase i : Finset (Fin 3)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [properSum_eq, subspaceSum_threePlanes_eq_top_of_two_le hcard, inf_top_eq,
    finrank_threePlanes]

private lemma subspaceRankReal_threePlanes_eq_subadditiveThreeGame :
    subspaceRankReal (threePlanes 𝔽) = GameTheory.subadditiveThreeGame := by
  ext S; rw [subspaceRankReal_eq, GameTheory.subadditiveThreeGame_apply]
  rcases hcard : S.card with _ | _ | m
  · rw [Finset.card_eq_zero.mp hcard, subspaceRank_empty]; simp
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [subspaceRank_singleton, finrank_threePlanes]; simp
  · rw [subspaceRank_threePlanes_of_two_le (by omega)]; simp

/-- Every plane in `threePlanes 𝔽` receives Shapley share `1` over any field `𝔽`. -/
theorem shapleyValue_threePlanes (i : Fin 3) :
    GameTheory.shapleyValue (subspaceRankReal (threePlanes 𝔽)) i = 1 := by
  rw [subspaceRankReal_threePlanes_eq_subadditiveThreeGame,
    GameTheory.shapleyValue_subadditiveThreeGame]

/-- Exact independence polytope $P(\mathfrak{r}) = \{x \in [0, 2]^3 \mid x_0 + x_1 + x_2 \le 3\}$
of `threePlanes 𝔽`. -/
theorem polymatroid_threePlanes :
    polymatroid (subspaceRankReal (threePlanes 𝔽)) =
      {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 2) ∧ x 0 + x 1 + x 2 ≤ 3} := by
  ext x; rw [mem_polymatroid_iff, mem_extendedPolymatroid_iff]
  change ((∀ i, 0 ≤ x i) ∧ ∀ S, ∑ i ∈ S, x i ≤ subspaceRankReal (threePlanes 𝔽) S) ↔
    (∀ i, 0 ≤ x i ∧ x i ≤ 2) ∧ x 0 + x 1 + x 2 ≤ 3
  constructor
  · rintro ⟨hx0, hS⟩; refine ⟨fun i ↦ ⟨hx0 i, ?_⟩, ?_⟩
    · have hi := hS {i}
      rw [Finset.sum_singleton, subspaceRankReal_singleton, finrank_threePlanes] at hi
      norm_num at hi; exact hi
    · have huniv := hS Finset.univ
      rw [Fin.sum_univ_three, subspaceRankReal_eq,
        subspaceRank_threePlanes_of_two_le (by simp)] at huniv
      norm_num at huniv; exact huniv
  · rintro ⟨h02, hsum⟩; refine ⟨fun i ↦ (h02 i).1, fun S ↦ ?_⟩
    rcases hcard : S.card with _ | _ | m
    · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, subspaceRankReal_empty]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.sum_singleton, subspaceRankReal_singleton, finrank_threePlanes]
      norm_num; exact (h02 i).2
    · rw [subspaceRankReal_eq, subspaceRank_threePlanes_of_two_le (by omega)]
      have hle : ∑ i ∈ S, x i ≤ ∑ i : Fin 3, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ (h02 i).1
      rw [Fin.sum_univ_three] at hle; norm_num; linarith

/-- Exact base polyhedron $\mathcal{B}(\mathfrak{r}) =
\{x \in [0, 2]^3 \mid x_0 + x_1 + x_2 = 3\}$ of `threePlanes 𝔽`. -/
theorem basePolyhedron_threePlanes :
    basePolyhedron (subspaceRankReal (threePlanes 𝔽)) =
      {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 2) ∧ x 0 + x 1 + x 2 = 3} := by
  ext x; constructor
  · intro hx
    have hpoly : x ∈ polymatroid (subspaceRankReal (threePlanes 𝔽)) :=
      (isPolymatroidFn_subspaceRankReal (threePlanes 𝔽)).basePolyhedron_subset_polymatroid hx
    rw [polymatroid_threePlanes] at hpoly; have htot := hx.2
    rw [Fin.sum_univ_three, subspaceRankReal_eq,
      subspaceRank_threePlanes_of_two_le (by simp)] at htot
    norm_num at htot; exact ⟨hpoly.1, htot⟩
  · rintro ⟨h02, htot⟩
    have hpoly : x ∈ polymatroid (subspaceRankReal (threePlanes 𝔽)) := by
      rw [polymatroid_threePlanes]; exact ⟨h02, htot.le⟩
    rw [mem_basePolyhedron_iff, Fin.sum_univ_three, subspaceRankReal_eq,
      subspaceRank_threePlanes_of_two_le (by simp)]; norm_num; exact ⟨hpoly.2, htot⟩

/-- Under each `π : Equiv.Perm (Fin 3)`, the ordered marginal allocation of `threePlanes 𝔽` is
`i ↦ ![2, 1, 0] (π.symm i)`. -/
theorem marginalReturn_threePlanes_predSet (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i) =
      ![(2 : ℝ), 1, 0] (π.symm i) := by
  rw [marginalReturn_def, subspaceRankReal_threePlanes_eq_subadditiveThreeGame,
    GameTheory.subadditiveThreeGame_apply, GameTheory.subadditiveThreeGame_apply,
    Finset.card_insert_of_notMem (notMem_predSet_self π i), card_predSet]
  rcases π.symm i with ⟨_ | _ | _ | m, hm⟩
  · norm_num
  · norm_num
  · norm_num
  · omega

/-- Every ordered marginal allocation of `threePlanes 𝔽` lies in `basePolyhedron`. -/
theorem marginalReturn_threePlanes_mem_basePolyhedron (π : Equiv.Perm (Fin 3)) :
    (fun i ↦ marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i)) ∈
      basePolyhedron (subspaceRankReal (threePlanes 𝔽)) :=
  marginalReturn_predSet_mem_basePolyhedron (threePlanes 𝔽) π

/-- Uniform average of the six ordered marginal-allocation vertices of `threePlanes 𝔽`. -/
theorem avg_marginalReturn_threePlanes :
    ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ • (∑ π : Equiv.Perm (Fin 3),
      fun i ↦ marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i)) =
      fun _ ↦ (1 : ℝ) := by
  ext i; rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp_rw [marginalReturn_subspaceRankReal]
  rw [← shapleyValue_subspaceRankReal_eq_perm_avg, shapleyValue_threePlanes]

/-- The Shapley centre `(1, 1, 1)` belongs to `basePolyhedron`. -/
theorem ones_mem_basePolyhedron_threePlanes :
    (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ basePolyhedron (subspaceRankReal (threePlanes 𝔽)) := by
  have heq : GameTheory.shapleyValue (subspaceRankReal (threePlanes 𝔽)) = fun _ ↦ (1 : ℝ) :=
    funext shapleyValue_threePlanes
  exact heq ▸ shapleyValue_subspaceRankReal_mem_basePolyhedron (threePlanes 𝔽)

/-- The sum of the three planes in `threePlanes 𝔽` spans all of $\mathbb{F}^3$ (dimension `3`). -/
theorem finrank_iSup_threePlanes : Module.finrank 𝔽 ↥(⨆ i, threePlanes 𝔽 i) = 3 := by
  rw [← subspaceSum_univ, ← subspaceRank_eq, subspaceRank_threePlanes_of_two_le (by decide)]

private lemma finrank_commonCore_threePlanes :
    Module.finrank 𝔽 ↥(commonCore (threePlanes 𝔽)) = 1 := by
  rw [commonCore_threePlanes]
  exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 0)

/-- Ordinary inclusion–exclusion for `threePlanes 𝔽` evaluates to $6 - 3 + 1 = 4$. -/
theorem threePlanes_inclusion_exclusion_eq_four :
    (∑ i : Fin 3, (Module.finrank 𝔽 ↥(threePlanes 𝔽 i) : ℤ)) -
        (∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
          (Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) S) : ℤ)) +
      (Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) Finset.univ) : ℤ) = 4 := by
  have h1 : (∑ i : Fin 3, (Module.finrank 𝔽 ↥(threePlanes 𝔽 i) : ℤ)) = 6 := by
    simp_rw [finrank_threePlanes, Fin.sum_univ_three]
    norm_num
  have h01 : Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) ({0, 1} : Finset (Fin 3))) = 1 := by
    rw [subspaceInter_insert, subspaceInter_singleton]
    exact finrank_threePlanes_inf (by decide)
  have h02 : Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) ({0, 2} : Finset (Fin 3))) = 1 := by
    rw [subspaceInter_insert, subspaceInter_singleton]
    exact finrank_threePlanes_inf (by decide)
  have h12 : Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) ({1, 2} : Finset (Fin 3))) = 1 := by
    rw [subspaceInter_insert, subspaceInter_singleton]
    exact finrank_threePlanes_inf (by decide)
  have h2 :
      (∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        (Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) S) : ℤ)) = 3 := by
    rw [show (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), h01, h02, h12]
    norm_num
  have h3 : (Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) Finset.univ) : ℤ) = 1 := by
    rw [subspaceInter_univ, ← commonCore_eq, finrank_commonCore_threePlanes]
    norm_num
  rw [h1, h2, h3]
  norm_num

/-- Ordinary inclusion–exclusion (`4`) fails to match $\dim(\sum_i V_i) = 3$ on `threePlanes 𝔽`. -/
theorem threePlanes_inclusion_exclusion_ne_finrank_iSup :
    (∑ i : Fin 3, (Module.finrank 𝔽 ↥(threePlanes 𝔽 i) : ℤ)) -
        (∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
          (Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) S) : ℤ)) +
      (Module.finrank 𝔽 ↥(subspaceInter (threePlanes 𝔽) Finset.univ) : ℤ) ≠
      (Module.finrank 𝔽 ↥(⨆ i, threePlanes 𝔽 i) : ℤ) := by
  rw [threePlanes_inclusion_exclusion_eq_four, finrank_iSup_threePlanes]
  norm_num

/-- For each plane in `threePlanes 𝔽`, the symmetric Grassmann contribution
$2 - (1 / 6 + 1 / 6 + 2 / 3)$ evaluates to `1`. -/
theorem threePlanes_grassmann_contribution (i : Fin 3) :
    (Module.finrank 𝔽 ↥(threePlanes 𝔽 i) : ℝ) -
      ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
        grassmannCoeff 3 (S.card + 1) *
          (Module.finrank 𝔽 ↥(threePlanes 𝔽 i ⊓ subspaceSum (threePlanes 𝔽) S) : ℝ) = 1 := by
  rw [← shapleyValue_subspaceRankReal (threePlanes 𝔽) i, shapleyValue_threePlanes]

/-- Every ordered marginal allocation of `threePlanes 𝔽` is an extreme point of
`basePolyhedron`. -/
theorem marginalReturn_threePlanes_mem_extremePoints_basePolyhedron (π : Equiv.Perm (Fin 3)) :
    (fun i ↦ marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i)) ∈
      (basePolyhedron (subspaceRankReal (threePlanes 𝔽))).extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨marginalReturn_threePlanes_mem_basePolyhedron π, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hx
  rw [openSegment_eq_image₂] at hx
  rcases hx with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hcomb⟩
  rw [basePolyhedron_threePlanes] at hx₁ hx₂
  have hcoord : ∀ k : Fin 3,
      a * x₁ (π k) + b * x₂ (π k) = ![(2 : ℝ), 1, 0] k := by
    intro k
    have hk := congr_fun hcomb (π k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      marginalReturn_threePlanes_predSet, Equiv.symm_apply_apply] at hk
    exact hk
  have h0 : x₁ (π 0) = 2 ∧ x₂ (π 0) = 2 := by
    have hc := hcoord 0
    change a * x₁ (π 0) + b * x₂ (π 0) = 2 at hc
    have h1 := (hx₁.1 (π 0)).2
    have h2 := (hx₂.1 (π 0)).2
    constructor <;> nlinarith
  have h2 : x₁ (π 2) = 0 ∧ x₂ (π 2) = 0 := by
    have hc := hcoord 2
    change a * x₁ (π 2) + b * x₂ (π 2) = 0 at hc
    have h1 := (hx₁.1 (π 2)).1
    have h2 := (hx₂.1 (π 2)).1
    constructor <;> nlinarith
  have hsum₁ : x₁ (π 0) + x₁ (π 1) + x₁ (π 2) = 3 := by
    have := Equiv.sum_comp π x₁
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [hx₁.2]
  have hsum₂ : x₂ (π 0) + x₂ (π 1) + x₂ (π 2) = 3 := by
    have := Equiv.sum_comp π x₂
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [hx₂.2]
  have h1 : x₁ (π 1) = 1 ∧ x₂ (π 1) = 1 := ⟨by linarith, by linarith⟩
  have hfun (y : Fin 3 → ℝ) (hy0 : y (π 0) = 2) (hy1 : y (π 1) = 1) (hy2 : y (π 2) = 0) :
      y = fun i ↦ marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i) := by
    ext i
    rw [marginalReturn_threePlanes_predSet]
    conv_lhs => rw [← π.apply_symm_apply i]
    have hm : ∀ k : Fin 3, y (π k) = ![(2 : ℝ), 1, 0] k := by
      intro k; fin_cases k <;> simp [hy0, hy1, hy2]
    exact hm (π.symm i)
  exact ⟨hfun x₁ h0.1 h1.1 h2.1, hfun x₂ h0.2 h1.2 h2.2⟩

/-- Distinct permutations in $\mathfrak{S}_3$ yield distinct ordered marginal allocations on
`threePlanes 𝔽`. -/
theorem marginalReturn_threePlanes_injective :
    Function.Injective fun π : Equiv.Perm (Fin 3) ↦
      fun i ↦ marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i) := by
  intro π₁ π₂ h
  have hinj : Function.Injective ![(2 : ℝ), 1, 0] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num at hab)
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro i
  have hi := congr_fun h i
  dsimp only at hi
  rw [marginalReturn_threePlanes_predSet, marginalReturn_threePlanes_predSet] at hi
  exact hinj hi

private lemma mem_sixPerm_of_vals_of_injective {w : Fin 3 → ℝ}
    (hvals : ∀ i, w i = 2 ∨ w i = 1 ∨ w i = 0) (hinj : Function.Injective w) :
    w ∈ ({![(2 : ℝ), 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]} :
      Set (Fin 3 → ℝ)) := by
  have hw : w = ![w 0, w 1, w 2] := by ext k; fin_cases k <;> rfl
  have h01 : w 0 ≠ w 1 := fun h ↦ absurd (hinj h) (by decide)
  have h02 : w 0 ≠ w 2 := fun h ↦ absurd (hinj h) (by decide)
  have h12 : w 1 ≠ w 2 := fun h ↦ absurd (hinj h) (by decide)
  rcases hvals 0 with h0 | h0 | h0 <;> rcases hvals 1 with h1 | h1 | h1 <;>
    rcases hvals 2 with h2 | h2 | h2
  all_goals first
    | exact absurd (h0.trans h1.symm) h01
    | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | (rw [hw, h0, h1, h2]; simp)

private lemma range_marginalReturn_threePlanes_eq_permutations :
    (Set.range fun π : Equiv.Perm (Fin 3) ↦
        fun i ↦ marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i)) =
      {![(2 : ℝ), 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]} := by
  ext v
  constructor
  · rintro ⟨π, rfl⟩
    refine mem_sixPerm_of_vals_of_injective (fun i ↦ ?_) (fun a b hab ↦ ?_)
    · dsimp only
      rw [marginalReturn_threePlanes_predSet]
      generalize hm : π.symm i = m
      fin_cases m <;> simp
    · dsimp only at hab
      rw [marginalReturn_threePlanes_predSet, marginalReturn_threePlanes_predSet] at hab
      have hvec : Function.Injective ![(2 : ℝ), 1, 0] := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; norm_num at hxy)
      exact π.symm.injective (hvec hab)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩, ?_⟩
      ext k; rw [marginalReturn_threePlanes_predSet]; fin_cases k <;> rfl
    · refine ⟨⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, ?_⟩
      ext k; rw [marginalReturn_threePlanes_predSet]; fin_cases k <;> rfl
    · refine ⟨⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, ?_⟩
      ext k; rw [marginalReturn_threePlanes_predSet]; fin_cases k <;> rfl
    · refine ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, ?_⟩
      ext k; rw [marginalReturn_threePlanes_predSet]; fin_cases k <;> rfl
    · refine ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, ?_⟩
      ext k; rw [marginalReturn_threePlanes_predSet]; fin_cases k <;> rfl
    · refine ⟨⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩, ?_⟩
      ext k; rw [marginalReturn_threePlanes_predSet]; fin_cases k <;> rfl

private lemma convex_comb3_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {u v w : E} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • u + b • v + c • w ∈ S := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    simpa [ha0, hb0, hc1] using hw
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have huv : (a / (a + b)) • u + (b / (a + b)) • v ∈ S :=
      convex_iff_add_mem.mp hS hu hv (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
        (by rw [← add_div, div_self hab])
    have hfull := convex_iff_add_mem.mp hS huv hw hab_pos.le hc habc
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab,
      mul_div_cancel₀ _ hab] at hfull

private lemma sorted_mem_convexHull_six {y : Fin 3 → ℝ} (hy0 : 0 ≤ y 2) (hy21 : y 2 ≤ y 1)
    (hy10 : y 1 ≤ y 0) (hytop : y 0 ≤ 2) (hsum : y 0 + y 1 + y 2 = 3) :
    y ∈ convexHull ℝ
      ({![(2 : ℝ), 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]} :
        Set (Fin 3 → ℝ)) := by
  set V : Set (Fin 3 → ℝ) :=
    {![(2 : ℝ), 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]}
  have hconv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
  have hv210 : ![(2 : ℝ), 1, 0] ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have hv201 : ![(2 : ℝ), 0, 1] ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have hv120 : ![(1 : ℝ), 2, 0] ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have hv012 : ![(0 : ℝ), 1, 2] ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have hones : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ convexHull ℝ V := by
    have heq : (fun _ : Fin 3 ↦ (1 : ℝ)) =
        (1 / 2 : ℝ) • ![(2 : ℝ), 1, 0] + (1 / 2 : ℝ) • ![(0 : ℝ), 1, 2] := by
      ext k; fin_cases k <;> norm_num
    rw [heq]
    exact convex_iff_add_mem.mp hconv hv210 hv012 (by norm_num) (by norm_num) (by norm_num)
  have h32 : ![(3 / 2 : ℝ), 3 / 2, 0] ∈ convexHull ℝ V := by
    have heq : ![(3 / 2 : ℝ), 3 / 2, 0] =
        (1 / 2 : ℝ) • ![(2 : ℝ), 1, 0] + (1 / 2 : ℝ) • ![(1 : ℝ), 2, 0] := by
      ext k; fin_cases k <;> norm_num
    rw [heq]
    exact convex_iff_add_mem.mp hconv hv210 hv120 (by norm_num) (by norm_num) (by norm_num)
  have h212 : ![(2 : ℝ), 1 / 2, 1 / 2] ∈ convexHull ℝ V := by
    have heq : ![(2 : ℝ), 1 / 2, 1 / 2] =
        (1 / 2 : ℝ) • ![(2 : ℝ), 1, 0] + (1 / 2 : ℝ) • ![(2 : ℝ), 0, 1] := by
      ext k; fin_cases k <;> norm_num
    rw [heq]
    exact convex_iff_add_mem.mp hconv hv210 hv201 (by norm_num) (by norm_num) (by norm_num)
  by_cases hle : y 0 - y 1 ≤ y 1 - y 2
  · have heq : y = (y 0 - y 1) • ![(2 : ℝ), 1, 0] +
        ((2 / 3 : ℝ) * (2 * y 1 - y 0 - y 2)) • ![(3 / 2 : ℝ), 3 / 2, 0] +
        y 2 • (fun _ : Fin 3 ↦ (1 : ℝ)) := by
      ext k; fin_cases k <;> simp <;> linarith
    rw [heq]
    exact convex_comb3_mem hconv hv210 h32 hones (by linarith) (by linarith) hy0 (by linarith)
  · have heq : y = (y 1 - y 2) • ![(2 : ℝ), 1, 0] +
        ((2 / 3 : ℝ) * (y 0 - 2 * y 1 + y 2)) • ![(2 : ℝ), 1 / 2, 1 / 2] +
        (2 - y 0) • (fun _ : Fin 3 ↦ (1 : ℝ)) := by
      ext k; fin_cases k <;> simp <;> linarith
    rw [heq]
    exact convex_comb3_mem hconv hv210 h212 hones (by linarith) (by linarith) (by linarith)
      (by linarith)

private lemma exists_perm_antitone_fin3 (x : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), x (σ 2) ≤ x (σ 1) ∧ x (σ 1) ≤ x (σ 0) := by
  rcases le_total (x 0) (x 1) with h01 | h10 <;>
    rcases le_total (x 1) (x 2) with h12 | h21 <;>
    rcases le_total (x 0) (x 2) with h02 | h20
  · exact ⟨⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩, h01, h12⟩
  · exact ⟨1, le_trans h20 h01, le_trans h12 h20⟩
  · exact ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, h02, h21⟩
  · exact ⟨Equiv.swap 0 1, h20, h01⟩
  · exact ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, h10, h02⟩
  · exact ⟨Equiv.swap 1 2, h12, h20⟩
  · exact ⟨1, h21, h10⟩
  · exact ⟨1, h21, h10⟩

private lemma basePolyhedron_threePlanes_eq_convexHull_permutations :
    basePolyhedron (subspaceRankReal (threePlanes 𝔽)) = convexHull ℝ
      ({![(2 : ℝ), 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]} :
        Set (Fin 3 → ℝ)) := by
  set V : Set (Fin 3 → ℝ) :=
    {![(2 : ℝ), 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]}
  refine subset_antisymm ?_ (convexHull_min ?_ (convex_basePolyhedron _))
  · intro x hx
    rw [basePolyhedron_threePlanes] at hx
    obtain ⟨σ, h21, h10⟩ := exists_perm_antitone_fin3 x
    let y : Fin 3 → ℝ := fun i ↦ x (σ i)
    have hy_sum : y 0 + y 1 + y 2 = 3 := by
      have hcomp := Equiv.sum_comp σ x
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hcomp
      linarith [hx.2]
    have hy_mem : y ∈ convexHull ℝ V :=
      sorted_mem_convexHull_six (hx.1 (σ 2)).1 h21 h10 (hx.1 (σ 0)).2 hy_sum
    let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun v i ↦ v (σ.symm i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hTx : T y = x := by ext i; simp [T, y]
    have hTV : T '' V ⊆ V := by
      rintro _ ⟨v, hv, rfl⟩
      simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      refine mem_sixPerm_of_vals_of_injective (fun i ↦ ?_) (fun a b hab ↦ ?_)
      · generalize hm : σ.symm i = m
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          fin_cases m <;> simp [T, hm]
      · have hvinj : Function.Injective v := by
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
            intro p q hpq <;> fin_cases p <;> fin_cases q <;>
            first | rfl | (exfalso; norm_num at hpq)
        exact σ.symm.injective (hvinj hab)
    rw [← hTx]
    exact convexHull_mono hTV (LinearMap.image_convexHull T V ▸ Set.mem_image_of_mem T hy_mem)
  · dsimp only [V]
    rw [← range_marginalReturn_threePlanes_eq_permutations (𝔽 := 𝔽)]
    rintro _ ⟨π, rfl⟩
    exact marginalReturn_threePlanes_mem_basePolyhedron π

/-- The extreme points of the base polyhedron of `threePlanes 𝔽` are precisely the ordered
marginal allocations indexed by permutations in $\mathfrak{S}_3$. -/
theorem extremePoints_basePolyhedron_threePlanes_eq_range :
    (basePolyhedron (subspaceRankReal (threePlanes 𝔽))).extremePoints ℝ =
      Set.range fun π : Equiv.Perm (Fin 3) ↦
        fun i ↦ marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i) := by
  refine subset_antisymm ?_ ?_
  · rw [basePolyhedron_threePlanes_eq_convexHull_permutations (𝔽 := 𝔽),
      ← range_marginalReturn_threePlanes_eq_permutations (𝔽 := 𝔽)]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨π, rfl⟩
    exact marginalReturn_threePlanes_mem_extremePoints_basePolyhedron π

/-- Explicit list of the six extreme-point vertices of the base polyhedron of `threePlanes 𝔽`. -/
theorem extremePoints_basePolyhedron_threePlanes_eq_permutations :
    (basePolyhedron (subspaceRankReal (threePlanes 𝔽))).extremePoints ℝ =
      {![(2 : ℝ), 1, 0], ![2, 0, 1], ![1, 2, 0], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]} := by
  rw [extremePoints_basePolyhedron_threePlanes_eq_range,
    range_marginalReturn_threePlanes_eq_permutations]

/-- There are exactly `6` distinct ordered marginal-allocation vertices of `threePlanes 𝔽`. -/
theorem card_image_marginalReturn_threePlanes :
    (Finset.univ.image fun π : Equiv.Perm (Fin 3) ↦
      fun i ↦ marginalReturn (subspaceRankReal (threePlanes 𝔽)) i (predSet π i)).card = 6 := by
  rw [Finset.card_image_of_injective _ marginalReturn_threePlanes_injective, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- The base polyhedron of `threePlanes 𝔽` equals the convex hull of its extreme points. -/
theorem basePolyhedron_threePlanes_eq_convexHull_extremePoints :
    basePolyhedron (subspaceRankReal (threePlanes 𝔽)) =
      convexHull ℝ ((basePolyhedron (subspaceRankReal (threePlanes 𝔽))).extremePoints ℝ) := by
  rw [extremePoints_basePolyhedron_threePlanes_eq_permutations,
    basePolyhedron_threePlanes_eq_convexHull_permutations]

/-- The Shapley allocation `(1, 1, 1)` belongs to the convex hull of the extreme points of the
base polyhedron of `threePlanes 𝔽`. -/
theorem ones_mem_convexHull_extremePoints_basePolyhedron_threePlanes :
    (fun _ : Fin 3 ↦ (1 : ℝ)) ∈
      convexHull ℝ ((basePolyhedron (subspaceRankReal (threePlanes 𝔽))).extremePoints ℝ) := by
  rw [← basePolyhedron_threePlanes_eq_convexHull_extremePoints]
  exact ones_mem_basePolyhedron_threePlanes

end ThreePlanes

end Papers.arxiv_2610_06739
