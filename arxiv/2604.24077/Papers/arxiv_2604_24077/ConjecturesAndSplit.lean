module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongzhang Chen, Jianxi Li, Yongtao Li, Lele
   Liu, Bo Ning, "An exponentially small gap of the Perron vector on independent sets",
   arXiv:2604.24077, https://arxiv.org/abs/2604.24077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.PerronVector
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.NormNum

/-!
# Split Graphs, Gregory and Liu–Ning Conjectures, and Odd-Cycle Counterexamples

This module formalizes the split graph family `S_{k-1, n} = K_{k-1} ∨ I_{n-k+1}`, the spectral
and independent Perron mass calculations on `S_{k-1, n}`, the formal statements of Gregory's
conjecture (both split-graph and numerical forms) and the modified Liu–Ning polynomial-gap
conjecture, their equivalence, and the odd-cycle refutation of Gregory's conjecture for all odd
orders `n ≥ 7`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Split graph family (`splitExtremalGraph`)**: `splitExtremalGraph`, `splitExtremalGraph_def`,
  `splitExtremalGraph_card`, `splitExtremalGraph_connected`, `splitExtremalGraph_chromaticNumber`,
  `splitExtremalGraph_adjSpectralRadius`, `splitExtremalGraph_perronVector_inl`,
  `splitExtremalGraph_perronVector_inr`, `splitExtremalGraph_perronMass_range_inr`,
  `isIndepSet_splitExtremalGraph_range_inr`,
  `splitExtremalGraph_indepPerronMass_eq_perronMass_range_inr`,
  `splitExtremalGraph_indepPerronMass`.
- **Conjectures and equivalence**: `gregoryConjectureSigma`, `gregoryConjectureNumeric`,
  `gregoryConjectureSigma_iff_numeric`, `liuNingConjecture`.
- **Odd-cycle counterexamples**: `isRegularOfDegree_cycleGraph`, `adjSpectralRadius_cycleGraph`,
  `perronVector_cycleGraph`, `card_le_of_isIndepSet_cycleGraph`,
  `ncard_le_of_isIndepSet_cycleGraph`, `oddCycleMaxIndepSet`, `oddCycleMaxIndepSet_card`,
  `isIndepSet_oddCycleMaxIndepSet`, `isMaximumIndepSet_oddCycleMaxIndepSet`,
  `indepNum_cycleGraph_of_odd`, `card_eq_of_isMaximumIndepSet_cycleGraph`,
  `perronMass_cycleGraph_of_isMaximumIndepSet`, `perronMass_cycleGraph_oddCycleMaxIndepSet`,
  `indepPerronMass_cycleGraph_of_odd`, `oddCycle_gap_lt_gregory_bound`,
  `perronMass_cycleGraph_gt_gregory_bound`, `not_gregoryConjectureNumeric`,
  `not_gregoryConjectureSigma`.
-/

public section

namespace Papers.arxiv_2604_24077

open SimpleGraph
open scoped Matrix

/-! ### 1. Split Graph `S_{k-1, n} = K_{k-1} ∨ I_{n-k+1}` -/

section SplitExtremalGraph

/-- The split graph `S_{k-1, n} = K_{k-1} ∨ I_{n-k+1}` obtained by joining a clique of size
`k - 1` to an independent set of size `n - k + 1`. -/
@[expose] def splitExtremalGraph (k n : ℕ) : SimpleGraph (Fin (k - 1) ⊕ Fin (n - k + 1)) :=
  (⊤ : SimpleGraph (Fin (k - 1))).join (⊥ : SimpleGraph (Fin (n - k + 1)))

/-- Definitional unfolding of `splitExtremalGraph`. -/
theorem splitExtremalGraph_def (k n : ℕ) :
    splitExtremalGraph k n =
      (⊤ : SimpleGraph (Fin (k - 1))).join (⊥ : SimpleGraph (Fin (n - k + 1))) :=
  rfl

/-- Decidability of adjacency in `splitExtremalGraph k n`. -/
instance instDecidableRelSplitExtremalGraph (k n : ℕ) :
    DecidableRel (splitExtremalGraph k n).Adj :=
  SimpleGraph.instDecidableRelJoinAdj
    (⊤ : SimpleGraph (Fin (k - 1))) (⊥ : SimpleGraph (Fin (n - k + 1)))

/-- Adjacency between clique vertices in `splitExtremalGraph k n`. -/
@[simp]
theorem splitExtremalGraph_adj_inl {k n : ℕ} {u v : Fin (k - 1)} :
    (splitExtremalGraph k n).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  rw [splitExtremalGraph_def, join_adj_inl, top_adj]

/-- No two vertices in the independent part of `splitExtremalGraph k n` are adjacent. -/
@[simp]
theorem splitExtremalGraph_adj_inr {k n : ℕ} {u v : Fin (n - k + 1)} :
    ¬ (splitExtremalGraph k n).Adj (.inr u) (.inr v) := by
  rw [splitExtremalGraph_def, join_adj_inr]
  simp

/-- Every vertex in the clique part of `splitExtremalGraph k n` is adjacent to every vertex in the
independent part. -/
@[simp]
theorem splitExtremalGraph_adj_inl_inr {k n : ℕ} (u : Fin (k - 1)) (v : Fin (n - k + 1)) :
    (splitExtremalGraph k n).Adj (.inl u) (.inr v) := by
  rw [splitExtremalGraph_def]
  exact join_adj_inl_inr u v

/-- Every vertex in the independent part of `splitExtremalGraph k n` is adjacent to every vertex
in the clique part. -/
@[simp]
theorem splitExtremalGraph_adj_inr_inl {k n : ℕ} (v : Fin (n - k + 1)) (u : Fin (k - 1)) :
    (splitExtremalGraph k n).Adj (.inr v) (.inl u) := by
  rw [splitExtremalGraph_def]
  exact join_adj_inr_inl v u

/-- Vertex count of `splitExtremalGraph k n` when `1 ≤ k ≤ n`. -/
theorem splitExtremalGraph_card {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Fintype.card (Fin (k - 1) ⊕ Fin (n - k + 1)) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- For `2 ≤ k`, `splitExtremalGraph k n` is connected. -/
theorem splitExtremalGraph_connected {k n : ℕ} (hk : 2 ≤ k) :
    (splitExtremalGraph k n).Connected := by
  let u₀ : Fin (k - 1) := ⟨0, by omega⟩
  let w₀ : Fin (n - k + 1) := ⟨0, Nat.succ_pos _⟩
  have : Nonempty (Fin (k - 1) ⊕ Fin (n - k + 1)) := ⟨.inl u₀⟩
  refine Connected.mk fun x y ↦ ?_
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      exact (splitExtremalGraph_adj_inl_inr u w₀).reachable.trans
        (splitExtremalGraph_adj_inr_inl w₀ v).reachable
    | inr w => exact (splitExtremalGraph_adj_inl_inr u w).reachable
  | inr w =>
    cases y with
    | inl u => exact (splitExtremalGraph_adj_inr_inl w u).reachable
    | inr w' =>
      exact (splitExtremalGraph_adj_inr_inl w u₀).reachable.trans
        (splitExtremalGraph_adj_inl_inr u₀ w').reachable

/-- For `1 ≤ k`, `splitExtremalGraph k n` has chromatic number `k`. -/
theorem splitExtremalGraph_chromaticNumber {k n : ℕ} (hk : 1 ≤ k) :
    (splitExtremalGraph k n).chromaticNumber = k := by
  let c : (splitExtremalGraph k n).Coloring (Fin k) :=
    Coloring.mk
      (fun x ↦ match x with
        | .inl u => ⟨u.1, by omega⟩
        | .inr _ => ⟨k - 1, by omega⟩)
      (by
        intro x y hxy heq
        cases x with
        | inl u =>
          cases y with
          | inl v =>
            have huv : u ≠ v := splitExtremalGraph_adj_inl.mp hxy
            exact huv (Fin.ext (Fin.mk.inj heq))
          | inr w =>
            have hlt : u.1 < k - 1 := u.isLt
            have hval := Fin.mk.inj heq
            omega
        | inr w =>
          cases y with
          | inl u =>
            have hlt : u.1 < k - 1 := u.isLt
            have hval := Fin.mk.inj heq
            omega
          | inr w' => exact splitExtremalGraph_adj_inr hxy)
  have hle : (splitExtremalGraph k n).chromaticNumber ≤ k := by
    simpa using c.colorable.chromaticNumber_le
  let w₀ : Fin (n - k + 1) := ⟨0, Nat.succ_pos _⟩
  let K : Finset (Fin (k - 1) ⊕ Fin (n - k + 1)) :=
    ((Finset.univ : Finset (Fin (k - 1))).map ⟨Sum.inl, Sum.inl_injective⟩) ∪ {Sum.inr w₀}
  have hdisj :
      Sum.inr w₀ ∉ (Finset.univ : Finset (Fin (k - 1))).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    simp
  have hK_card : K.card = k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hdisj),
      Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    omega
  have hK_clique :
      (splitExtremalGraph k n).IsClique (K : Set (Fin (k - 1) ⊕ Fin (n - k + 1))) := by
    intro x hx y hy hxy
    simp only [K, Finset.coe_union, Finset.coe_map, Finset.coe_univ, Set.image_univ,
      Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hx hy
    rcases hx with ⟨u, rfl⟩ | rfl <;> rcases hy with ⟨v, rfl⟩ | rfl
    · exact splitExtremalGraph_adj_inl.mpr (fun h ↦ hxy (congrArg Sum.inl h))
    · exact splitExtremalGraph_adj_inl_inr u w₀
    · exact splitExtremalGraph_adj_inr_inl w₀ v
    · exact False.elim (hxy rfl)
  have hge : (k : ℕ∞) ≤ (splitExtremalGraph k n).chromaticNumber := by
    simpa [hK_card] using hK_clique.card_le_chromaticNumber
  exact le_antisymm hle hge

private lemma split_discriminant_pos {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    0 < ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  nlinarith

private lemma split_k_sub_one_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) - 1 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private lemma split_sqrt_discriminant_pos {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    0 < Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)) :=
  Real.sqrt_pos.mpr (split_discriminant_pos hk hkn)

private lemma split_eigenvalue_pos {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    0 < (((k : ℝ) - 2) + Real.sqrt (((k : ℝ) - 2) ^ 2 +
      4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1))) / 2 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt := split_sqrt_discriminant_pos hk hkn
  linarith

private lemma split_u_pos {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let Δ : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)
    let ρ : ℝ := (((k : ℝ) - 2) + Real.sqrt Δ) / 2
    0 < Real.sqrt (ρ / (((k : ℝ) - 1) * Real.sqrt Δ)) :=
  Real.sqrt_pos.mpr (div_pos (split_eigenvalue_pos hk hkn)
    (mul_pos (split_k_sub_one_pos hk) (split_sqrt_discriminant_pos hk hkn)))

private lemma split_eigenvalue_quad {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let Δ : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)
    let ρ : ℝ := (((k : ℝ) - 2) + Real.sqrt Δ) / 2
    ρ ^ 2 - ((k : ℝ) - 2) * ρ - ((k : ℝ) - 1) * ((n : ℝ) - k + 1) = 0 := by
  intro Δ ρ
  have hΔ : 0 ≤ Δ := (split_discriminant_pos hk hkn).le
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  dsimp only [ρ]
  linear_combination hsq / 4

private lemma split_neighbor_sum_elim (k n : ℕ) (u v : ℝ)
    (x : Fin (k - 1) ⊕ Fin (n - k + 1)) :
    ((splitExtremalGraph k n).adjMatrix ℝ *ᵥ Sum.elim (fun _ ↦ u) (fun _ ↦ v)) x =
      match x with
      | .inl _ => ((k - 1 : ℕ) - 1 : ℝ) * u + ((n - k + 1 : ℕ) : ℝ) * v
      | .inr _ => ((k - 1 : ℕ) : ℝ) * u := by
  let f : Fin (k - 1) ⊕ Fin (n - k + 1) → ℝ := Sum.elim (fun _ ↦ u) (fun _ ↦ v)
  rw [adjMatrix_mulVec_apply]
  cases x with
  | inl i =>
    have hsum : ∑ w : Fin (k - 1) ⊕ Fin (n - k + 1),
        (if (splitExtremalGraph k n).Adj (.inl i) w then f w else 0) =
        (∑ j : Fin (k - 1), if i ≠ j then u else 0) + ∑ _j : Fin (n - k + 1), v := by
      rw [Fintype.sum_sum_type]
      simp [f]
    have h1 : ∑ w ∈ (splitExtremalGraph k n).neighborFinset (.inl i), f w =
        ∑ w : Fin (k - 1) ⊕ Fin (n - k + 1),
          (if (splitExtremalGraph k n).Adj (.inl i) w then f w else 0) := by
      rw [neighborFinset_eq_filter, Finset.sum_filter]
    have hleft : (∑ j : Fin (k - 1), if i ≠ j then u else 0) =
        ((k - 1 : ℕ) - 1 : ℝ) * u := by
      have hsplit : ∑ j : Fin (k - 1), (if i ≠ j then u else 0) + u =
          ∑ _j : Fin (k - 1), u := by
        have h' : ∀ j : Fin (k - 1),
            (if i ≠ j then u else 0) + (if j = i then u else 0) = u := fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp
          · have hij : i ≠ j := Ne.symm hj
            simp [hij, hj]
        calc ∑ j : Fin (k - 1), (if i ≠ j then u else 0) + u
            = ∑ j : Fin (k - 1), (if i ≠ j then u else 0) +
                ∑ j : Fin (k - 1), (if j = i then u else 0) := by
              simp
          _ = ∑ j : Fin (k - 1), ((if i ≠ j then u else 0) + (if j = i then u else 0)) :=
              (Finset.sum_add_distrib).symm
          _ = ∑ _j : Fin (k - 1), u := Finset.sum_congr rfl fun j _ ↦ h' j
      have hconst : ∑ _j : Fin (k - 1), u = ((k - 1 : ℕ) : ℝ) * u := by
        simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    rw [h1, hsum, hleft]
    simp [Finset.sum_const, nsmul_eq_mul]
  | inr j =>
    have h1 : ∑ w ∈ (splitExtremalGraph k n).neighborFinset (.inr j), f w =
        ∑ w : Fin (k - 1) ⊕ Fin (n - k + 1),
          (if (splitExtremalGraph k n).Adj (.inr j) w then f w else 0) := by
      rw [neighborFinset_eq_filter, Finset.sum_filter]
    rw [h1, Fintype.sum_sum_type]
    have hl : ∑ i : Fin (k - 1),
        (if (splitExtremalGraph k n).Adj (.inr j) (.inl i) then f (.inl i) else 0) =
        ((k - 1 : ℕ) : ℝ) * u := by
      simp [f, Finset.sum_const, nsmul_eq_mul]
    have hr : ∑ i : Fin (n - k + 1),
        (if (splitExtremalGraph k n).Adj (.inr j) (.inr i) then f (.inr i) else 0) = 0 := by
      simp
    rw [hl, hr, add_zero]

private lemma split_eigenvector_mulVec {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (u : ℝ) :
    let Δ : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)
    let ρ : ℝ := (((k : ℝ) - 2) + Real.sqrt Δ) / 2
    let v : ℝ := (((k : ℝ) - 1) / ρ) * u
    (splitExtremalGraph k n).adjMatrix ℝ *ᵥ Sum.elim (fun _ ↦ u) (fun _ ↦ v) =
      ρ • Sum.elim (fun _ ↦ u) (fun _ ↦ v) := by
  intro Δ ρ v
  have hρ_pos : 0 < ρ := split_eigenvalue_pos hk hkn
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hquad : ρ ^ 2 - ((k : ℝ) - 2) * ρ - ((k : ℝ) - 1) * ((n : ℝ) - k + 1) = 0 :=
    split_eigenvalue_quad hk hkn
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnk_cast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
  ext x
  rw [split_neighbor_sum_elim, Pi.smul_apply, smul_eq_mul]
  cases x with
  | inl i =>
    simp only [Sum.elim_inl, hk1_cast, hnk_cast]
    dsimp only [v]
    field_simp [hρ_ne]
    linear_combination -u * hquad
  | inr j =>
    simp only [Sum.elim_inr, hk1_cast]
    dsimp only [v]
    field_simp [hρ_ne]

private lemma split_unit_eigenvector_sq_norm {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let Δ : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)
    let ρ : ℝ := (((k : ℝ) - 2) + Real.sqrt Δ) / 2
    let u : ℝ := Real.sqrt (ρ / (((k : ℝ) - 1) * Real.sqrt Δ))
    let v : ℝ := (((k : ℝ) - 1) / ρ) * u
    let x : Fin (k - 1) ⊕ Fin (n - k + 1) → ℝ := Sum.elim (fun _ ↦ u) (fun _ ↦ v)
    x ⬝ᵥ x = 1 := by
  intro Δ ρ u v x
  have hsqrt_pos : 0 < Real.sqrt Δ := split_sqrt_discriminant_pos hk hkn
  have hρ_pos : 0 < ρ := split_eigenvalue_pos hk hkn
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := split_k_sub_one_pos hk
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnk_cast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
  have hu_sq : u ^ 2 = ρ / (((k : ℝ) - 1) * Real.sqrt Δ) :=
    Real.sq_sqrt (div_nonneg hρ_pos.le (mul_pos hk1_pos hsqrt_pos).le)
  have hquad : ρ ^ 2 - ((k : ℝ) - 2) * ρ - ((k : ℝ) - 1) * ((n : ℝ) - k + 1) = 0 :=
    split_eigenvalue_quad hk hkn
  have hfactor : ρ ^ 2 + ((k : ℝ) - 1) * ((n : ℝ) - k + 1) = ρ * Real.sqrt Δ := by
    have h2ρ : 2 * ρ - ((k : ℝ) - 2) = Real.sqrt Δ := by
      dsimp only [ρ]
      ring
    linear_combination -hquad + ρ * h2ρ
  calc x ⬝ᵥ x
      = ∑ z : Fin (k - 1) ⊕ Fin (n - k + 1), x z ^ 2 := by
        simp only [dotProduct, sq]
    _ = ((k - 1 : ℕ) : ℝ) * u ^ 2 + ((n - k + 1 : ℕ) : ℝ) * v ^ 2 := by
        rw [Fintype.sum_sum_type]
        simp [x, Finset.sum_const, nsmul_eq_mul]
    _ = ((k : ℝ) - 1) * u ^ 2 + ((n : ℝ) - k + 1) * ((((k : ℝ) - 1) / ρ) * u) ^ 2 := by
        rw [hk1_cast, hnk_cast]
    _ = ((k : ℝ) - 1) * (ρ / (((k : ℝ) - 1) * Real.sqrt Δ)) *
          (ρ ^ 2 + ((k : ℝ) - 1) * ((n : ℝ) - k + 1)) / ρ ^ 2 := by
        rw [← hu_sq]
        field_simp [hρ_pos.ne']
    _ = ((k : ℝ) - 1) * (ρ / (((k : ℝ) - 1) * Real.sqrt Δ)) *
          (ρ * Real.sqrt Δ) / ρ ^ 2 := by
        rw [hfactor]
    _ = 1 := by
        field_simp [hk1_pos.ne', hsqrt_pos.ne', hρ_pos.ne']

/-- Exact adjacency spectral radius of `splitExtremalGraph k n` for `2 ≤ k ≤ n`. -/
theorem splitExtremalGraph_adjSpectralRadius {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (splitExtremalGraph k n).adjSpectralRadius =
      (((k : ℝ) - 2) + Real.sqrt (((k : ℝ) - 2) ^ 2 +
        4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1))) / 2 := by
  let Δ : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)
  let ρ : ℝ := (((k : ℝ) - 2) + Real.sqrt Δ) / 2
  let u : ℝ := Real.sqrt (ρ / (((k : ℝ) - 1) * Real.sqrt Δ))
  let v : ℝ := (((k : ℝ) - 1) / ρ) * u
  let x : Fin (k - 1) ⊕ Fin (n - k + 1) → ℝ := Sum.elim (fun _ ↦ u) (fun _ ↦ v)
  have hconn := splitExtremalGraph_connected (n := n) hk
  have hu_pos : 0 < u := split_u_pos hk hkn
  have hv_pos : 0 < v :=
    mul_pos (div_pos (split_k_sub_one_pos hk) (split_eigenvalue_pos hk hkn)) hu_pos
  have hx_nn : ∀ z, 0 ≤ x z := by
    rintro (i | j)
    · exact hu_pos.le
    · exact hv_pos.le
  have hx_ne : x ≠ 0 := by
    refine Function.ne_iff.mpr ⟨.inl ⟨0, by omega⟩, ?_⟩
    exact hu_pos.ne'
  exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hx_nn hx_ne
    (split_eigenvector_mulVec hk hkn u)).symm

private lemma splitExtremalGraph_perronVector_eq {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let Δ : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)
    let ρ : ℝ := (((k : ℝ) - 2) + Real.sqrt Δ) / 2
    let u : ℝ := Real.sqrt (ρ / (((k : ℝ) - 1) * Real.sqrt Δ))
    let v : ℝ := (((k : ℝ) - 1) / ρ) * u
    (splitExtremalGraph k n).perronVector = Sum.elim (fun _ ↦ u) (fun _ ↦ v) := by
  intro Δ ρ u v
  let x : Fin (k - 1) ⊕ Fin (n - k + 1) → ℝ := Sum.elim (fun _ ↦ u) (fun _ ↦ v)
  have hconn := splitExtremalGraph_connected (n := n) hk
  have hu_pos : 0 < u := split_u_pos hk hkn
  have hv_pos : 0 < v :=
    mul_pos (div_pos (split_k_sub_one_pos hk) (split_eigenvalue_pos hk hkn)) hu_pos
  have hx_pos : ∀ z, 0 < x z := by
    rintro (i | j)
    · exact hu_pos
    · exact hv_pos
  exact (hconn.eq_perronVector_of_pos_unit_eigenvector hx_pos
    (split_unit_eigenvector_sq_norm hk hkn) (split_eigenvector_mulVec hk hkn u)).symm

/-- Exact value of the Perron vector on the clique vertices of `splitExtremalGraph k n` for
`2 ≤ k ≤ n`. -/
theorem splitExtremalGraph_perronVector_inl {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (i : Fin (k - 1)) :
    (splitExtremalGraph k n).perronVector (.inl i) =
      Real.sqrt (((((k : ℝ) - 2) + Real.sqrt (((k : ℝ) - 2) ^ 2 +
        4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1))) / 2) /
        (((k : ℝ) - 1) * Real.sqrt (((k : ℝ) - 2) ^ 2 +
          4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)))) := by
  rw [splitExtremalGraph_perronVector_eq hk hkn]
  rfl

/-- Exact value of the Perron vector on the independent-set vertices of `splitExtremalGraph k n`
for `2 ≤ k ≤ n`. -/
theorem splitExtremalGraph_perronVector_inr {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (j : Fin (n - k + 1)) :
    (splitExtremalGraph k n).perronVector (.inr j) =
      (((k : ℝ) - 1) / ((((k : ℝ) - 2) + Real.sqrt (((k : ℝ) - 2) ^ 2 +
        4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1))) / 2)) *
        Real.sqrt (((((k : ℝ) - 2) + Real.sqrt (((k : ℝ) - 2) ^ 2 +
          4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1))) / 2) /
          (((k : ℝ) - 1) * Real.sqrt (((k : ℝ) - 2) ^ 2 +
            4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)))) := by
  rw [splitExtremalGraph_perronVector_eq hk hkn]
  rfl

/-- Exact Perron mass of the independent part `Set.range Sum.inr` in `splitExtremalGraph k n`
for `2 ≤ k ≤ n`. -/
theorem splitExtremalGraph_perronMass_range_inr {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (splitExtremalGraph k n).perronMass (Set.range Sum.inr) =
      1 / 2 - ((k : ℝ) - 2) / (2 * Real.sqrt (((k : ℝ) - 2) ^ 2 +
        4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1))) := by
  let Δ : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)
  let ρ : ℝ := (((k : ℝ) - 2) + Real.sqrt Δ) / 2
  have hsqrt_pos : 0 < Real.sqrt Δ := split_sqrt_discriminant_pos hk hkn
  have hρ_pos : 0 < ρ := split_eigenvalue_pos hk hkn
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := split_k_sub_one_pos hk
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcompl :
      (Set.range Sum.inr : Set (Fin (k - 1) ⊕ Fin (n - k + 1)))ᶜ = Set.range Sum.inl := by
    ext (i | j) <;> simp
  have hrange : (Set.range Sum.inl : Set (Fin (k - 1) ⊕ Fin (n - k + 1))) =
      ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
        Finset (Fin (k - 1) ⊕ Fin (n - k + 1))) : Set (Fin (k - 1) ⊕ Fin (n - k + 1))) := by
    ext (i | j) <;> simp
  have hconn := splitExtremalGraph_connected (n := n) hk
  have hinl_mass :
      (splitExtremalGraph k n).perronMass (Set.range Sum.inl) = ρ / Real.sqrt Δ := by
    rw [hrange, perronMass_finset, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsq : ∀ i : Fin (k - 1),
        (splitExtremalGraph k n).perronVector (.inl i) ^ 2 =
          ρ / (((k : ℝ) - 1) * Real.sqrt Δ) := fun i ↦ by
      rw [splitExtremalGraph_perronVector_inl hk hkn i,
        Real.sq_sqrt (div_nonneg hρ_pos.le (mul_pos hk1_pos hsqrt_pos).le)]
    rw [Finset.sum_congr rfl fun i _ ↦ hsq i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hk1_cast]
    field_simp [hk1_pos.ne', hsqrt_pos.ne']
  calc (splitExtremalGraph k n).perronMass (Set.range Sum.inr)
      = 1 - (splitExtremalGraph k n).perronMass (Set.range Sum.inr)ᶜ := by
        linarith [hconn.perronMass_add_perronMass_compl (Set.range Sum.inr)]
    _ = 1 - (splitExtremalGraph k n).perronMass (Set.range Sum.inl) := by rw [hcompl]
    _ = 1 - ρ / Real.sqrt Δ := by rw [hinl_mass]
    _ = 1 / 2 - ((k : ℝ) - 2) / (2 * Real.sqrt Δ) := by
        dsimp only [ρ]
        field_simp [hsqrt_pos.ne']
        ring

/-- The independent part `Set.range Sum.inr` is an independent set of `splitExtremalGraph k n`. -/
theorem isIndepSet_splitExtremalGraph_range_inr (k n : ℕ) :
    (splitExtremalGraph k n).IsIndepSet (Set.range Sum.inr) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ hadj
  exact splitExtremalGraph_adj_inr hadj

private lemma perronMass_mono {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Set V} (hST : S ⊆ T) :
    G.perronMass S ≤ G.perronMass T := by
  classical
  rw [perronMass_def, perronMass_def]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hvS : v ∈ S
  · simp [hvS, hST hvS]
  · by_cases hvT : v ∈ T <;> simp [hvS, hvT, sq_nonneg]

private lemma perronMass_singleton_inl_le_range_inr {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (i : Fin (k - 1)) :
    (splitExtremalGraph k n).perronMass {Sum.inl i} ≤
      (splitExtremalGraph k n).perronMass (Set.range Sum.inr) := by
  let Δ : ℝ := ((k : ℝ) - 2) ^ 2 + 4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1)
  let ρ : ℝ := (((k : ℝ) - 2) + Real.sqrt Δ) / 2
  have hsqrt_pos : 0 < Real.sqrt Δ := split_sqrt_discriminant_pos hk hkn
  have hρ_pos : 0 < ρ := split_eigenvalue_pos hk hkn
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := split_k_sub_one_pos hk
  have hmass_inl :
      (splitExtremalGraph k n).perronMass {Sum.inl i} = ρ / (((k : ℝ) - 1) * Real.sqrt Δ) := by
    rw [← Finset.coe_singleton (Sum.inl i), perronMass_finset, Finset.sum_singleton,
      splitExtremalGraph_perronVector_inl hk hkn i,
      Real.sq_sqrt (div_nonneg hρ_pos.le (mul_pos hk1_pos hsqrt_pos).le)]
  rw [hmass_inl, splitExtremalGraph_perronMass_range_inr hk hkn]
  have hle_sqrt : (k : ℝ) ≤ Real.sqrt Δ := by
    refine Real.le_sqrt_of_sq_le ?_
    dsimp only [Δ]
    nlinarith
  have hprod : ((k : ℝ) - 2) * (k : ℝ) ≤ ((k : ℝ) - 2) * Real.sqrt Δ :=
    mul_le_mul_of_nonneg_left hle_sqrt (by linarith)
  rw [div_le_iff₀ (mul_pos hk1_pos hsqrt_pos)]
  calc ρ
      = 1 / 2 * ((k : ℝ) - 2 + Real.sqrt Δ) := by dsimp only [ρ]; ring
    _ = ((1 / 2 - ((k : ℝ) - 2) / (2 * Real.sqrt Δ)) * (((k : ℝ) - 1) * Real.sqrt Δ)) -
          (((k : ℝ) - 2) * (Real.sqrt Δ - (k : ℝ))) / 2 := by
        field_simp [hsqrt_pos.ne']
        ring
    _ ≤ (1 / 2 - ((k : ℝ) - 2) / (2 * Real.sqrt Δ)) * (((k : ℝ) - 1) * Real.sqrt Δ) := by
        linarith

/-- For `2 ≤ k ≤ n`, the independent Perron mass of `splitExtremalGraph k n` is attained at the
independent part `Set.range Sum.inr`. -/
theorem splitExtremalGraph_indepPerronMass_eq_perronMass_range_inr {k n : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) :
    (splitExtremalGraph k n).indepPerronMass =
      (splitExtremalGraph k n).perronMass (Set.range Sum.inr) := by
  refine le_antisymm ?_
    ((isIndepSet_splitExtremalGraph_range_inr k n).perronMass_le_indepPerronMass)
  obtain ⟨S, hS, hSeq⟩ := (splitExtremalGraph k n).exists_isIndepSet_perronMass_eq_indepPerronMass
  rw [← hSeq]
  by_cases hex : ∃ i : Fin (k - 1), Sum.inl i ∈ S
  · obtain ⟨i₀, hi₀⟩ := hex
    have hS_eq : S = {Sum.inl i₀} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · cases x with
        | inl i =>
          by_cases hi : i = i₀
          · subst hi; rfl
          · exact absurd (splitExtremalGraph_adj_inl.mpr (Ne.symm hi))
              (hS hi₀ hx (fun h ↦ hi (Sum.inl_injective h).symm))
        | inr j =>
          exact absurd (splitExtremalGraph_adj_inl_inr i₀ j) (hS hi₀ hx (by simp))
      · rw [Set.mem_singleton_iff] at hx
        rwa [hx]
    rw [hS_eq]
    exact perronMass_singleton_inl_le_range_inr hk hkn i₀
  · push Not at hex
    have hsub : S ⊆ Set.range Sum.inr := by
      intro x hx
      cases x with
      | inl i => exact absurd hx (hex i)
      | inr j => exact ⟨j, rfl⟩
    exact perronMass_mono (splitExtremalGraph k n) hsub

/-- Exact independent Perron mass of `splitExtremalGraph k n` for `2 ≤ k ≤ n`. -/
theorem splitExtremalGraph_indepPerronMass {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (splitExtremalGraph k n).indepPerronMass =
      1 / 2 - ((k : ℝ) - 2) / (2 * Real.sqrt (((k : ℝ) - 2) ^ 2 +
        4 * ((k : ℝ) - 1) * ((n : ℝ) - k + 1))) := by
  rw [splitExtremalGraph_indepPerronMass_eq_perronMass_range_inr hk hkn,
    splitExtremalGraph_perronMass_range_inr hk hkn]

end SplitExtremalGraph

/-! ### 2. Gregory's Conjectures and the Liu–Ning Conjecture -/

section Conjectures

/-- Gregory's conjecture in split-graph comparison form: for every connected finite graph `G`
with chromatic number `k ≥ 3`, `G.indepPerronMass` is bounded above by that of the split graph
`S_{k-1, |V|}`. -/
def gregoryConjectureSigma.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
      G.indepPerronMass ≤ (splitExtremalGraph k (Fintype.card V)).indepPerronMass

/-- Definitional unfolding of `gregoryConjectureSigma`. -/
theorem gregoryConjectureSigma_def.{u} :
    gregoryConjectureSigma.{u} =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
          G.indepPerronMass ≤ (splitExtremalGraph k (Fintype.card V)).indepPerronMass) := by
  rfl

/-- Equivalence unfolding `gregoryConjectureSigma`. -/
theorem gregoryConjectureSigma_iff.{u} :
    gregoryConjectureSigma.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
          G.indepPerronMass ≤ (splitExtremalGraph k (Fintype.card V)).indepPerronMass := by
  exact Iff.rfl

/-- Gregory's conjecture in explicit numerical gap form for graphs of chromatic number `k ≥ 3`. -/
def gregoryConjectureNumeric.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
      ∀ S : Set V, G.IsIndepSet S →
        ((k : ℝ) - 2) / (2 * Real.sqrt (((k : ℝ) - 2) ^ 2 +
          4 * ((k : ℝ) - 1) * ((Fintype.card V : ℝ) - k + 1))) ≤
          1 / 2 - G.perronMass S

/-- Definitional unfolding of `gregoryConjectureNumeric`. -/
theorem gregoryConjectureNumeric_def.{u} :
    gregoryConjectureNumeric.{u} =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
          ∀ S : Set V, G.IsIndepSet S →
            ((k : ℝ) - 2) / (2 * Real.sqrt (((k : ℝ) - 2) ^ 2 +
              4 * ((k : ℝ) - 1) * ((Fintype.card V : ℝ) - k + 1))) ≤
              1 / 2 - G.perronMass S) := by
  rfl

/-- Equivalence unfolding `gregoryConjectureNumeric`. -/
theorem gregoryConjectureNumeric_iff.{u} :
    gregoryConjectureNumeric.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
          ∀ S : Set V, G.IsIndepSet S →
            ((k : ℝ) - 2) / (2 * Real.sqrt (((k : ℝ) - 2) ^ 2 +
              4 * ((k : ℝ) - 1) * ((Fintype.card V : ℝ) - k + 1))) ≤
              1 / 2 - G.perronMass S := by
  exact Iff.rfl

/-- Equivalence between the split-graph comparison form `gregoryConjectureSigma` and the explicit
numerical form `gregoryConjectureNumeric`. -/
theorem gregoryConjectureSigma_iff_numeric.{u} :
    gregoryConjectureSigma.{u} ↔ gregoryConjectureNumeric.{u} := by
  rw [gregoryConjectureSigma_iff, gregoryConjectureNumeric_iff]
  have hcard : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ},
      G.chromaticNumber = k → k ≤ Fintype.card V := by
    intro V _ G k hch
    have hle : (k : ℕ∞) ≤ Fintype.card V := by
      rw [← hch]
      exact G.colorable_of_fintype.chromaticNumber_le
    exact Nat.cast_le.mp hle
  constructor
  · intro hsig V _ G _ hG k hk hch S hS
    have hkn : k ≤ Fintype.card V := hcard hch
    have hbound := hsig G hG k hk hch
    rw [splitExtremalGraph_indepPerronMass (by omega) hkn] at hbound
    have hS_le : G.perronMass S ≤ G.indepPerronMass := hS.perronMass_le_indepPerronMass
    linarith
  · intro hnum V _ G _ hG k hk hch
    have hkn : k ≤ Fintype.card V := hcard hch
    obtain ⟨S, hS, hSeq⟩ := G.exists_isIndepSet_perronMass_eq_indepPerronMass
    have hbound := hnum G hG k hk hch S hS
    rw [splitExtremalGraph_indepPerronMass (by omega) hkn, ← hSeq]
    linarith

/-- The modified Liu–Ning polynomial lower bound conjecture: there exists a universal constant
`c > 0` such that `c * k^5 / n^3 ≤ 1 / 2 - σ(S)` for every connected graph of order `n` and
chromatic number `k ≥ 3` and every independent set `S`. -/
def liuNingConjecture.{u} : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
        ∀ S : Set V, G.IsIndepSet S →
          c * (k : ℝ) ^ 5 / (Fintype.card V : ℝ) ^ 3 ≤ 1 / 2 - G.perronMass S

/-- Definitional unfolding of `liuNingConjecture`. -/
theorem liuNingConjecture_def.{u} :
    liuNingConjecture.{u} =
      (∃ c : ℝ, 0 < c ∧
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
            ∀ S : Set V, G.IsIndepSet S →
              c * (k : ℝ) ^ 5 / (Fintype.card V : ℝ) ^ 3 ≤ 1 / 2 - G.perronMass S) := by
  rfl

/-- Equivalence unfolding `liuNingConjecture`. -/
theorem liuNingConjecture_iff.{u} :
    liuNingConjecture.{u} ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.Connected → ∀ k : ℕ, 3 ≤ k → G.chromaticNumber = k →
            ∀ S : Set V, G.IsIndepSet S →
              c * (k : ℝ) ^ 5 / (Fintype.card V : ℝ) ^ 3 ≤ 1 / 2 - G.perronMass S := by
  exact Iff.rfl

end Conjectures

/-! ### 3. Odd-Cycle Counterexample to Gregory's Conjecture -/

section OddCycleCounterexample

/-- For `n ≥ 3`, `cycleGraph n` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro v
  exact cycleGraph_degree_three_le

/-- For `n ≥ 3`, `cycleGraph n` has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).adjSpectralRadius = 2 := by
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  let v : Fin n → ℝ := Function.const (Fin n) 1
  have hv_nn : ∀ i, 0 ≤ v i := fun _ ↦ zero_le_one
  have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨⟨0, by omega⟩, by simp [v]⟩
  have heig : (cycleGraph n).adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
    ext i
    dsimp only [v]
    rw [adjMatrix_mulVec_const_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply,
      mul_one, (isRegularOfDegree_cycleGraph hn).degree_eq i]
    norm_num
  exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hv_nn hv_ne heig).symm

/-- For `n ≥ 3`, every coordinate of `(cycleGraph n).perronVector` equals `1 / √n`. -/
theorem perronVector_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).perronVector v = 1 / Real.sqrt n := by
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_cycleGraph_add_one
  simpa [Fintype.card_fin] using
    hconn.perronVector_eq_of_isRegularOfDegree (isRegularOfDegree_cycleGraph hn) v

/-- Every independent `Finset` in an odd cycle `cycleGraph n` (`n ≥ 2`) has cardinality at most
`(n - 1) / 2`. -/
theorem card_le_of_isIndepSet_cycleGraph {n : ℕ} (hn : 2 ≤ n) (hOdd : Odd n)
    {S : Finset (Fin n)} (hS : (cycleGraph n).IsIndepSet (S : Set (Fin n))) :
    S.card ≤ (n - 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hadj_succ : ∀ v : Fin (m + 2), (cycleGraph (m + 2)).Adj v (v + 1) := fun v ↦ by
    rw [cycleGraph_adj]
    right
    exact add_sub_cancel_left v 1
  have hne_succ : ∀ v : Fin (m + 2), v ≠ v + 1 := fun v h ↦ by
    have h1 : (1 : Fin (m + 2)) = 0 := by
      have := congrArg (· - v) h
      simpa using this.symm
    have h1_val : ((1 : Fin (m + 2)) : ℕ) = 0 := congrArg Fin.val h1
    rw [Fin.val_one' (m + 2), Nat.mod_eq_of_lt (by omega)] at h1_val
    omega
  have hdisj : Disjoint S (S.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hximg
    rw [Finset.mem_image] at hximg
    obtain ⟨u, hu, rfl⟩ := hximg
    exact hS hu hx (hne_succ u) (hadj_succ u)
  have hcard_img : (S.image (· + 1)).card = S.card :=
    Finset.card_image_of_injective S (add_left_injective 1)
  have hle_n : S.card + S.card ≤ m + 2 := by
    calc S.card + S.card
        = S.card + (S.image (· + 1)).card := by rw [hcard_img]
      _ = (S ∪ S.image (· + 1)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin (m + 2))).card := Finset.card_le_univ _
      _ = m + 2 := Finset.card_fin (m + 2)
  obtain ⟨k, hk⟩ := hOdd
  omega

/-- Every independent set `S : Set (Fin n)` in an odd cycle `cycleGraph n` (`n ≥ 2`) satisfies
`S.ncard ≤ (n - 1) / 2`. -/
theorem ncard_le_of_isIndepSet_cycleGraph {n : ℕ} (hn : 2 ≤ n) (hOdd : Odd n)
    {S : Set (Fin n)} (hS : (cycleGraph n).IsIndepSet S) :
    S.ncard ≤ (n - 1) / 2 := by
  classical
  have hSfin : (cycleGraph n).IsIndepSet (S.toFinset : Set (Fin n)) := by
    simpa only [Set.coe_toFinset] using hS
  rw [← Set.coe_toFinset S, Set.ncard_coe_finset]
  exact card_le_of_isIndepSet_cycleGraph hn hOdd hSfin

/-- Canonical maximum independent set `{0, 2, ..., 2 * ((n - 1) / 2 - 1)}` of an odd cycle
`cycleGraph n`. -/
def oddCycleMaxIndepSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.1 % 2 = 0 ∧ v.1 < 2 * ((n - 1) / 2)

/-- Definitional unfolding of `oddCycleMaxIndepSet`. -/
theorem oddCycleMaxIndepSet_def (n : ℕ) :
    oddCycleMaxIndepSet n =
      Finset.univ.filter fun v : Fin n ↦ v.1 % 2 = 0 ∧ v.1 < 2 * ((n - 1) / 2) := by
  rfl

/-- Membership characterization for `oddCycleMaxIndepSet n`. -/
@[simp]
theorem mem_oddCycleMaxIndepSet_iff {n : ℕ} {v : Fin n} :
    v ∈ oddCycleMaxIndepSet n ↔ v.1 % 2 = 0 ∧ v.1 < 2 * ((n - 1) / 2) := by
  rw [oddCycleMaxIndepSet_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Cardinality of `oddCycleMaxIndepSet n` is `(n - 1) / 2`. -/
theorem oddCycleMaxIndepSet_card (n : ℕ) : (oddCycleMaxIndepSet n).card = (n - 1) / 2 := by
  rw [← Fintype.card_fin ((n - 1) / 2), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (v : Fin n) hv ↦ ⟨v.1 / 2, by rw [mem_oddCycleMaxIndepSet_iff] at hv; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a ha b hb hab
    rw [mem_oddCycleMaxIndepSet_iff] at ha hb
    have hval := congrArg Fin.val hab
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro i _
    have hi : 2 * i.1 < n := by have := i.isLt; omega
    refine ⟨⟨2 * i.1, hi⟩, mem_oddCycleMaxIndepSet_iff.mpr
      ⟨by dsimp only; omega, by have := i.isLt; dsimp only; omega⟩, ?_⟩
    ext
    dsimp only
    omega

/-- For odd `n ≥ 3`, `oddCycleMaxIndepSet n` is an independent set of `cycleGraph n`. -/
theorem isIndepSet_oddCycleMaxIndepSet {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    (cycleGraph n).IsIndepSet (oddCycleMaxIndepSet n : Set (Fin n)) := by
  intro u hu v hv _ hadj
  simp only [Finset.mem_coe, mem_oddCycleMaxIndepSet_iff] at hu hv
  obtain ⟨m, rfl⟩ := hOdd
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm] at hu hv
  rw [cycleGraph_adj'] at hadj
  have hsub_ne : ∀ {a b : Fin (2 * m + 1)},
      a.1 % 2 = 0 → a.1 < 2 * m → b.1 % 2 = 0 → b.1 < 2 * m → (a - b).val ≠ 1 := by
    intro a b ha0 _ hb0 _ h1
    by_cases hle : b ≤ a
    · rw [Fin.sub_val_of_le hle] at h1
      omega
    · have hlt : a < b := lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr hlt] at h1
      omega
  rcases hadj with h1 | h1
  · exact hsub_ne hu.1 hu.2 hv.1 hv.2 h1
  · exact hsub_ne hv.1 hv.2 hu.1 hu.2 h1

/-- For odd `n ≥ 3`, `oddCycleMaxIndepSet n` is a maximum independent set of `cycleGraph n`. -/
theorem isMaximumIndepSet_oddCycleMaxIndepSet {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    (cycleGraph n).IsMaximumIndepSet (oddCycleMaxIndepSet n) := by
  refine ⟨isIndepSet_oddCycleMaxIndepSet hn hOdd, fun S hS ↦ ?_⟩
  rw [oddCycleMaxIndepSet_card]
  exact card_le_of_isIndepSet_cycleGraph (by omega) hOdd hS

/-- For odd `n ≥ 3`, the independence number of `cycleGraph n` is `(n - 1) / 2`. -/
theorem indepNum_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    (cycleGraph n).indepNum = (n - 1) / 2 := by
  rw [← (cycleGraph n).maximumIndepSet_card_eq_indepNum (oddCycleMaxIndepSet n)
    (isMaximumIndepSet_oddCycleMaxIndepSet hn hOdd), oddCycleMaxIndepSet_card]

/-- Every maximum independent set of `cycleGraph n` (odd `n ≥ 3`) has cardinality
`(n - 1) / 2`. -/
theorem card_eq_of_isMaximumIndepSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n)
    {S : Finset (Fin n)} (hS : (cycleGraph n).IsMaximumIndepSet S) :
    S.card = (n - 1) / 2 := by
  rw [(cycleGraph n).maximumIndepSet_card_eq_indepNum S hS, indepNum_cycleGraph_of_odd hn hOdd]

/-- For odd `n ≥ 3` and any maximum independent set `S` of `cycleGraph n`, the Perron mass of `S`
equals `(n - 1) / (2 * n)`. -/
theorem perronMass_cycleGraph_of_isMaximumIndepSet {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n)
    {S : Finset (Fin n)} (hS : (cycleGraph n).IsMaximumIndepSet S) :
    (cycleGraph n).perronMass (S : Set (Fin n)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hcard : S.card = (n - 1) / 2 := card_eq_of_isMaximumIndepSet_cycleGraph hn hOdd hS
  have hn_pos : (0 : ℝ) < n := by positivity
  have hhalf : ((S.card : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 := by
    rw [hcard]
    obtain ⟨m, rfl⟩ := hOdd
    have hm : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hm]
    push_cast
    ring
  rw [perronMass_finset]
  have hterm : ∀ v ∈ S, (cycleGraph n).perronVector v ^ 2 = 1 / (n : ℝ) := fun v _ ↦ by
    rw [perronVector_cycleGraph hn v, div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hhalf]
  ring

/-- For odd `n ≥ 3`, `(cycleGraph n).perronMass (oddCycleMaxIndepSet n) = (n - 1) / (2 * n)`. -/
theorem perronMass_cycleGraph_oddCycleMaxIndepSet {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    (cycleGraph n).perronMass (oddCycleMaxIndepSet n : Set (Fin n)) =
      ((n : ℝ) - 1) / (2 * (n : ℝ)) :=
  perronMass_cycleGraph_of_isMaximumIndepSet hn hOdd
    (isMaximumIndepSet_oddCycleMaxIndepSet hn hOdd)

/-- For odd `n ≥ 3`, the independent Perron mass of `cycleGraph n` is `(n - 1) / (2 * n)`. -/
theorem indepPerronMass_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    (cycleGraph n).indepPerronMass = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hSeq⟩ := (cycleGraph n).exists_isIndepSet_perronMass_eq_indepPerronMass
    classical
    have hSfin_indep : (cycleGraph n).IsIndepSet (S.toFinset : Set (Fin n)) := by
      simpa only [Set.coe_toFinset] using hS
    have hcard_le : S.toFinset.card ≤ (oddCycleMaxIndepSet n).card := by
      rw [oddCycleMaxIndepSet_card]
      exact card_le_of_isIndepSet_cycleGraph (by omega) hOdd hSfin_indep
    have hn_pos : (0 : ℝ) < n := by positivity
    have hS_mass : (cycleGraph n).perronMass S = (S.toFinset.card : ℝ) / (n : ℝ) := by
      conv_lhs => rw [← Set.coe_toFinset S]
      rw [perronMass_finset]
      have hterm : ∀ v ∈ S.toFinset, (cycleGraph n).perronVector v ^ 2 = 1 / (n : ℝ) :=
        fun v _ ↦ by rw [perronVector_cycleGraph hn v, div_pow, one_pow, Real.sq_sqrt hn_pos.le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hle_real : (S.toFinset.card : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      have hc : (S.toFinset.card : ℝ) ≤ ((oddCycleMaxIndepSet n).card : ℝ) := by
        exact_mod_cast hcard_le
      rw [oddCycleMaxIndepSet_card] at hc
      obtain ⟨m, rfl⟩ := hOdd
      have hm : (2 * m + 1 - 1) / 2 = m := by omega
      rw [hm] at hc
      push_cast at hc ⊢
      linarith
    rw [← hSeq, hS_mass]
    calc (S.toFinset.card : ℝ) / (n : ℝ)
        ≤ (((n : ℝ) - 1) / 2) / (n : ℝ) := div_le_div_of_nonneg_right hle_real hn_pos.le
      _ = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by ring
  · rw [← perronMass_cycleGraph_oddCycleMaxIndepSet hn hOdd]
    exact (isIndepSet_oddCycleMaxIndepSet hn hOdd).perronMass_le_indepPerronMass

/-- For `n ≥ 7`, the odd-cycle gap `1 / (2 * n)` is strictly smaller than Gregory's conjectured
lower bound `1 / (2 * √(8n - 15))`. -/
theorem oddCycle_gap_lt_gregory_bound {n : ℕ} (hn : 7 ≤ n) :
    1 / 2 - ((n : ℝ) - 1) / (2 * (n : ℝ)) <
      ((3 : ℝ) - 2) / (2 * Real.sqrt (((3 : ℝ) - 2) ^ 2 +
        4 * ((3 : ℝ) - 1) * ((n : ℝ) - 3 + 1))) := by
  have hn_real : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hrad_eq :
      ((3 : ℝ) - 2) ^ 2 + 4 * ((3 : ℝ) - 1) * ((n : ℝ) - 3 + 1) = 8 * (n : ℝ) - 15 := by
    ring
  have hrad_pos : 0 < 8 * (n : ℝ) - 15 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (8 * (n : ℝ) - 15) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_lt : Real.sqrt (8 * (n : ℝ) - 15) < n := by
    refine Real.sqrt_lt' (by linarith) |>.mpr ?_
    nlinarith
  have hlhs : 1 / 2 - ((n : ℝ) - 1) / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']
    ring
  rw [hlhs, hrad_eq]
  have hnum : ((3 : ℝ) - 2) = 1 := by norm_num
  rw [hnum]
  exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)

/-- For odd `n ≥ 7` and any maximum independent set `S` of `cycleGraph n`, `S` violates
Gregory's conjectured lower bound with `k = 3`. -/
theorem perronMass_cycleGraph_gt_gregory_bound {n : ℕ} (hn : 7 ≤ n) (hOdd : Odd n)
    {S : Finset (Fin n)} (hS : (cycleGraph n).IsMaximumIndepSet S) :
    1 / 2 - 1 / (2 * Real.sqrt (8 * (n : ℝ) - 15)) <
      (cycleGraph n).perronMass (S : Set (Fin n)) := by
  rw [perronMass_cycleGraph_of_isMaximumIndepSet (by omega) hOdd hS]
  have hgap := oddCycle_gap_lt_gregory_bound hn
  have hrad_eq :
      ((3 : ℝ) - 2) ^ 2 + 4 * ((3 : ℝ) - 1) * ((n : ℝ) - 3 + 1) = 8 * (n : ℝ) - 15 := by
    ring
  have hnum : (3 : ℝ) - 2 = 1 := by norm_num
  rw [hrad_eq, hnum] at hgap
  linarith

/-- Refutation of Gregory's numerical conjecture `gregoryConjectureNumeric` using the `7`-cycle.
-/
theorem not_gregoryConjectureNumeric.{u} : ¬ gregoryConjectureNumeric.{u} := by
  classical
  intro hgre
  rw [gregoryConjectureNumeric_iff] at hgre
  let G : SimpleGraph (ULift.{u} (Fin 7)) := (cycleGraph 7).comap ULift.down
  let e : cycleGraph 7 ≃g G :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  have hconn7 : (cycleGraph 7).Connected := connected_cycleGraph_add_one (n := 6)
  have hconnG : G.Connected := Connected.mk fun x y ↦ by
    obtain ⟨w⟩ := hconn7 x.down y.down
    exact ⟨w.map e.toHom⟩
  have hch7 : (cycleGraph 7).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 7 (by decide) (by decide)
  have hchG : G.chromaticNumber = 3 := (chromaticNumber_congr e.symm).trans hch7
  let S : Set (ULift.{u} (Fin 7)) := e '' (oddCycleMaxIndepSet 7 : Set (Fin 7))
  have hS_indep : G.IsIndepSet S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact (isIndepSet_oddCycleMaxIndepSet (n := 7) (by decide) (by decide)) ha hb
      (fun h ↦ hab (congrArg e h)) (e.map_rel_iff.mp hadj)
  have hbound := hgre G hconnG 3 (le_refl 3) hchG S hS_indep
  have hmass : G.perronMass S = (cycleGraph 7).perronMass (oddCycleMaxIndepSet 7 : Set (Fin 7)) :=
    Connected.Iso.perronMass_image hconn7 e (oddCycleMaxIndepSet 7 : Set (Fin 7))
  rw [hmass, perronMass_cycleGraph_oddCycleMaxIndepSet (n := 7) (by decide) (by decide)] at hbound
  have hcard : Fintype.card (ULift.{u} (Fin 7)) = 7 := by simp
  rw [hcard] at hbound
  have hgap := oddCycle_gap_lt_gregory_bound (n := 7) (le_refl 7)
  linarith

/-- Refutation of Gregory's split-graph conjecture `gregoryConjectureSigma` using the `7`-cycle.
-/
theorem not_gregoryConjectureSigma.{u} : ¬ gregoryConjectureSigma.{u} := by
  rw [gregoryConjectureSigma_iff_numeric]
  exact not_gregoryConjectureNumeric.{u}

end OddCycleCounterexample

end Papers.arxiv_2604_24077
