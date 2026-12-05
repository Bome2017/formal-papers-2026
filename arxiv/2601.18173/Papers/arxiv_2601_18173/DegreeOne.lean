module

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2601_18173.GridGraph

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Degree-1 Vertices in Grid Graphs of 213-Avoiding Permutations

Formalization of Section 6 (Degree-1 vertices) of N. B. Huamaní,
*Vertex degrees in grid graphs associated with 213-avoiding permutations*
(`arXiv:2601.18173v1`): total degree counts `Q_r(n)`, boundary criteria for degree-1 vertices
in the first and last columns, Catalan enumeration of initial descents `D_m` and final ascents
`A_m` in `Av_m(213)`, the external contribution `Q_1^{ext}(n) = 4 C_{n-1}`, the block-gluing
identity and repaired recurrence/generating-function closure for internal degree-1 vertices
`Q_1^{int}(n) = (n - 2) C_{n-1}`, and the global formula `Q_1(n) = (n + 2) C_{n-1}` together with
concrete small-`n` witnesses and explicit counterexamples to two discrepant intermediate equations
in the source proof.

## Main declarations

- `totalDegCount`, `totalDegCount_def`: global degree-`r` vertex total `Q_r(n)` over
  `avoidsFinset n PatternPerm.perm213`.
- `deg1ColZero`, `deg1ColLast`, `deg1ColZero_eq`, `deg1ColLast_eq`: degree-1 vertex counts in the
  first and last columns for `2 ≤ n`.
- `initDescCount`, `finalAscCount`, `initDescCount_eq`, `finalAscCount_eq`,
  `errata_lem_frontback213_reversal_fin3`: Catalan counts `D_m = A_m = catalan (m - 1)` for `2 ≤ m`,
  plus `Perm (Fin 3)` witnesses for reversal, reverse-complement, and inversion on `Av_3(213)`.
- `totalDeg1Ext`, `totalDeg1Ext_eq`: external degree-1 total `Q_1^{ext}(n) = 4 * catalan (n - 1)`
  for `2 ≤ n`.
- `deg1IntColCount`, `totalDeg1Int`, `deg1IntColCount_splitGlueCast`, `totalDeg1Int_repaired_rec`,
  `deg1IntSeries`, `deg1IntSeries_repaired_functional_eq`, `deg1IntSeries_eq`, `totalDeg1Int_eq`:
  internal degree-1 peak gluing, repaired recurrence, generating-function identity, and closed
  formula `(n - 2) * catalan (n - 1)` for `3 ≤ n`.
- `errata_lem_Q1int_recurrence_n3`, `errata_lem_Q1int_ogf_coeff3`: counterexamples witnessing the
  two discrepant intermediate formulas in the source proof.
- `degCount_one_eq`, `totalDegCount_one_eq`, `totalDegCount_one_eq_rat`, `totalDegCount_one_two`,
  `totalDegCount_one_three`: decomposition and closed formulas for `Q_1(n)` (`2 ≤ n`), plus
  concrete small-`n` values.

## Source correspondence

Section 6 and Section 5 (`eq:Qr`) of
`sample-dmtcs-episciences.tex`:
- Section 5 (`Q_r(n)`): `totalDegCount`, `totalDegCount_def`.
- `\label{lem:deg1external}`: `deg1ColZero`, `deg1ColLast`, `deg1ColZero_eq`, `deg1ColLast_eq`.
- `\label{lem:frontback213}`: `initDescCount`, `finalAscCount`, `initDescCount_eq`,
  `finalAscCount_eq`, `errata_lem_frontback213_reversal_fin3`.
- `\label{lem:Q1ext}`: `totalDeg1Ext`, `totalDeg1Ext_eq`.
- `\label{lem:Q1int}`: `deg1IntColCount`, `totalDeg1Int`, `deg1IntColCount_splitGlueCast`,
  `totalDeg1Int_repaired_rec`, `deg1IntSeries`, `deg1IntSeries_repaired_functional_eq`,
  `deg1IntSeries_eq`, `totalDeg1Int_eq`, `errata_lem_Q1int_recurrence_n3`,
  `errata_lem_Q1int_ogf_coeff3`.
- `\label{cor:Q1}`: `degCount_one_eq`, `totalDegCount_one_eq`, `totalDegCount_one_eq_rat`,
  `totalDegCount_one_two`, `totalDegCount_one_three`.

## Formalization Notes

- As in `GridGraph.lean`, `\label{lem:deg1external}` uses the paper's standing `2 ≤ n` assumption
  (stated at line 171), made explicit in `deg1ColZero_eq` and `deg1ColLast_eq`.
- In the proof of `\label{lem:frontback213}` (line 514), the source attributes `A_m = C_{m-1}` to
  left--right reversal symmetry. In fact, left--right reversal maps `Av_m(213)` to `Av_m(312)`
  (witnessed at `m = 3` by `312 ↦ 213`), reverse-complement maps `Av_m(213)` to `Av_m(132)`
  (witnessed by `132 ↦ 213`), and the unique non-trivial dihedral symmetry stabilizing
  `Av_m(213)` is inversion `γ ↦ γ⁻¹`, which sends `312` (initial descent) to `231` (final
  descent, not final ascent; see `errata_lem_frontback213_reversal_fin3`). Hence
  `finalAscCount_eq` proves `A_m = C_{m-1}` directly from `sum_avoidsFinset_perm213_succ` on the
  right block.
- In the proof of `\label{lem:Q1int}` (lines 573–591), the boundary contribution under
  `π = (α + j + 1) 1 (β + 1)` requires `i ≥ 2` and `j ≥ 2` (lines 567–568), giving
  `2 ∑_{i=2}^{n-1} C_{i-1} C_{n-1-i} = 2 (C_{n-1} - C_{n-2})` rather than `2 C_{n-1}`. Dropping
  these guards yields the discrepant recurrence `P_n = 2 ∑_{i+j=n-1} C_j P_i + 2 C_{n-1}` at line
  581 (`2 ≠ 4` at `n = 3`, see `errata_lem_Q1int_recurrence_n3`) and the discrepant functional
  equation `P(x) = 2 x C(x) P(x) + 2 x (C(x) - 1 - x)` at lines 586–590 (`4 ≠ 2` at `[x^3]`,
  see `errata_lem_Q1int_ogf_coeff3`). Replacing the boundary term by `2 (C_{n-1} - C_{n-2})` gives
  `(1 - 2 x C(x)) P(x) = 2 x ((1 - x) C(x) - 1)`, whose unique solution in `ℚ⟦X⟧` is
  `x (x C'(x) - C(x) + 1)`, so the closed OGF and `Q_1^{int}(n) = (n - 2) C_{n-1}` (`n ≥ 3`) hold.
-/

@[expose] public section

namespace Papers.arxiv_2601_18173

open Equiv (Perm)
open Equiv.Perm

section TotalDegCount

/-- Total number of degree-`r` vertices in the grid graphs of all `213`-avoiding permutations
of length `n` (`Q_r(n)`). -/
def totalDegCount (r n : ℕ) : ℕ :=
  ∑ π ∈ avoidsFinset n PatternPerm.perm213, degCount r π

/-- Definitional unfolding of `Papers.arxiv_2601_18173.totalDegCount`. -/
lemma totalDegCount_def (r n : ℕ) :
    totalDegCount r n = ∑ π ∈ avoidsFinset n PatternPerm.perm213, degCount r π := rfl

end TotalDegCount

section ExternalColumns

/-- Number of degree-`1` vertices in the first column (`x = 1`) of `gridGraph π`. -/
def deg1ColZero {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : gridVertexFinset π ↦
    v.1.1 = 1 ∧ (gridGraph π).degree v = 1).card

/-- Definitional unfolding of `Papers.arxiv_2601_18173.deg1ColZero`. -/
lemma deg1ColZero_def {n : ℕ} (π : Perm (Fin n)) :
    deg1ColZero π =
      (Finset.univ.filter fun v : gridVertexFinset π ↦
        v.1.1 = 1 ∧ (gridGraph π).degree v = 1).card := rfl

/-- Number of degree-`1` vertices in the last column (`x = n`) of `gridGraph π`. -/
def deg1ColLast {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : gridVertexFinset π ↦
    v.1.1 = (n : ℤ) ∧ (gridGraph π).degree v = 1).card

/-- Definitional unfolding of `Papers.arxiv_2601_18173.deg1ColLast`. -/
lemma deg1ColLast_def {n : ℕ} (π : Perm (Fin n)) :
    deg1ColLast π =
      (Finset.univ.filter fun v : gridVertexFinset π ↦
        v.1.1 = (n : ℤ) ∧ (gridGraph π).degree v = 1).card := rfl

private lemma card_filter_singleton_or_empty {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (x : α) (huniq : ∀ v, p v → v = x) :
    (Finset.univ.filter p).card = if p x then 1 else 0 := by
  classical
  by_cases hx : p x
  · have hset : Finset.univ.filter p = {x} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq v, fun h ↦ h ▸ hx⟩
    simp [hset, hx]
  · have hset : Finset.univ.filter p = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hv
      exact hx (huniq v hv ▸ hv)
    simp [hset, hx]

/-- For `2 ≤ n`, the number of degree-`1` vertices in the first column of `gridGraph π` equals
`1` (if `π 0 = 0`) plus `1` (if `π 1 < π 0`). -/
theorem deg1ColZero_eq {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    deg1ColZero π =
      (if (π ⟨0, by omega⟩).val = 0 then 1 else 0) +
        (if π ⟨1, by omega⟩ < π ⟨0, by omega⟩ then 1 else 0) := by
  rw [deg1ColZero_def]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let b : ℕ := (π i0).val + 1
  let top : gridVertexFinset π := gridVertex π i0 b (Nat.succ_pos _) le_rfl
  have huniq : ∀ v : gridVertexFinset π, v.1.1 = 1 ∧ (gridGraph π).degree v = 1 → v = top := by
    rintro v ⟨hv1, hvdeg⟩
    obtain ⟨j, hj1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
    have hji : j = i0 := Fin.ext (by dsimp [i0]; omega)
    subst hji
    let s : ℕ := v.1.2.toNat
    have hs1 : 1 ≤ s := by omega
    have hs2 : s ≤ b := by dsimp [b, s]; omega
    have hv_eq : v = gridVertex π i0 s hs1 hs2 := by
      apply Subtype.ext
      apply Prod.ext
      · simpa [gridVertex_coe, i0] using hv1
      · simp only [gridVertex_coe, s]; omega
    have hs_eq : s = b := by
      by_contra hne
      have hslt : s < (π ⟨0, by omega⟩).val + 1 := by
        change s < (π i0).val + 1
        dsimp [b] at hs2
        omega
      have hdeg := degree_gridVertex_zero hn π s hs1 hslt.le
      have hgv_eq : gridVertex π i0 s hs1 hs2 = gridVertex π ⟨0, by omega⟩ s hs1 hslt.le := by
        apply Subtype.ext; apply Prod.ext <;> simp [i0]
      rw [hv_eq, hgv_eq, hdeg] at hvdeg
      split_ifs at hvdeg <;> omega
    exact hv_eq.trans (by
      apply Subtype.ext
      apply Prod.ext <;> simp [top, i0, hs_eq])
  rw [card_filter_singleton_or_empty _ top huniq]
  have htop1 : top.1.1 = 1 := by simp [top, i0]
  have hdeg_top := degree_gridVertex_zero hn π b (Nat.succ_pos _) le_rfl
  change (if top.1.1 = 1 ∧ (gridGraph π).degree top = 1 then 1 else 0) = _
  simp only [htop1, true_and]
  have htop_eq : top = gridVertex π ⟨0, by omega⟩ b (Nat.succ_pos _) le_rfl := rfl
  rw [htop_eq, hdeg_top]
  have hself : ¬ b < (π ⟨0, by omega⟩).val + 1 := lt_irrefl _
  simp only [hself, ↓reduceIte, add_zero]
  have hne : π i0 ≠ π i1 := fun h ↦ by
    have hinj := congrArg Fin.val (π.injective h)
    dsimp [i0, i1] at hinj
    omega
  have hne_val : (π i0).val ≠ (π i1).val := fun h ↦ hne (Fin.ext h)
  change (if (if 1 < b then 1 else 0) + (if b ≤ (π i1).val + 1 then 1 else 0) = 1
      then 1 else 0) =
    (if (π i0).val = 0 then 1 else 0) + (if π i1 < π i0 then 1 else 0)
  simp only [Fin.lt_def]
  dsimp [b]
  split_ifs <;> omega

/-- For `2 ≤ n`, the number of degree-`1` vertices in the last column of `gridGraph π` equals
`1` (if `π (n - 1) = 0`) plus `1` (if `π (n - 2) < π (n - 1)`). -/
theorem deg1ColLast_eq {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    deg1ColLast π =
      (if (π ⟨n - 1, by omega⟩).val = 0 then 1 else 0) +
        (if π ⟨n - 2, by omega⟩ < π ⟨n - 1, by omega⟩ then 1 else 0) := by
  rw [deg1ColLast_def]
  let il : Fin n := ⟨n - 1, by omega⟩
  let ip : Fin n := ⟨n - 2, by omega⟩
  let b : ℕ := (π il).val + 1
  let top : gridVertexFinset π := gridVertex π il b (Nat.succ_pos _) le_rfl
  have huniq : ∀ v : gridVertexFinset π,
      v.1.1 = (n : ℤ) ∧ (gridGraph π).degree v = 1 → v = top := by
    rintro v ⟨hv1, hvdeg⟩
    obtain ⟨j, hj1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
    have hji : j = il := Fin.ext (by dsimp [il]; omega)
    subst hji
    let s : ℕ := v.1.2.toNat
    have hs1 : 1 ≤ s := by omega
    have hs2 : s ≤ b := by dsimp [b, s]; omega
    have hv_eq : v = gridVertex π il s hs1 hs2 := by
      apply Subtype.ext
      apply Prod.ext
      · have hil_val : (il.val : ℤ) = (n : ℤ) - 1 := by dsimp [il]; omega
        simpa [gridVertex_coe, hil_val] using hv1
      · simp only [gridVertex_coe, s]; omega
    have hs_eq : s = b := by
      by_contra hne
      have hslt : s < (π ⟨n - 1, by omega⟩).val + 1 := by
        change s < (π il).val + 1
        dsimp [b] at hs2
        omega
      have hdeg := degree_gridVertex_last hn π s hs1 hslt.le
      have hgv_eq : gridVertex π il s hs1 hs2 =
          gridVertex π ⟨n - 1, by omega⟩ s hs1 hslt.le := by
        apply Subtype.ext; apply Prod.ext <;> simp [il]
      rw [hv_eq, hgv_eq, hdeg] at hvdeg
      split_ifs at hvdeg <;> omega
    exact hv_eq.trans (by
      apply Subtype.ext
      apply Prod.ext <;> simp [top, il, hs_eq])
  rw [card_filter_singleton_or_empty _ top huniq]
  have htop1 : top.1.1 = (n : ℤ) := by simp only [top, gridVertex_coe, il]; omega
  have hdeg_top := degree_gridVertex_last hn π b (Nat.succ_pos _) le_rfl
  change (if top.1.1 = (n : ℤ) ∧ (gridGraph π).degree top = 1 then 1 else 0) = _
  simp only [htop1, true_and]
  have htop_eq : top = gridVertex π ⟨n - 1, by omega⟩ b (Nat.succ_pos _) le_rfl := rfl
  rw [htop_eq, hdeg_top]
  have hself : ¬ b < (π ⟨n - 1, by omega⟩).val + 1 := lt_irrefl _
  simp only [hself, ↓reduceIte, add_zero]
  have hne : π il ≠ π ip := fun h ↦ by
    have hinj := congrArg Fin.val (π.injective h)
    dsimp [il, ip] at hinj
    omega
  have hne_val : (π il).val ≠ (π ip).val := fun h ↦ hne (Fin.ext h)
  change (if (if 1 < b then 1 else 0) + (if b ≤ (π ip).val + 1 then 1 else 0) = 1
      then 1 else 0) =
    (if (π il).val = 0 then 1 else 0) + (if π ip < π il then 1 else 0)
  simp only [Fin.lt_def]
  dsimp [b]
  split_ifs <;> omega

end ExternalColumns

section BoundaryCounts

/-- Number of `213`-avoiding permutations of length `m` beginning with a descent (`γ 1 < γ 0`)
when `2 ≤ m`, and `0` otherwise (`D_m`). -/
def initDescCount (m : ℕ) : ℕ :=
  if hm : 2 ≤ m then
    ((avoidsFinset m PatternPerm.perm213).filter
      fun γ ↦ γ ⟨1, by omega⟩ < γ ⟨0, by omega⟩).card
  else 0

/-- Definitional unfolding of `Papers.arxiv_2601_18173.initDescCount`. -/
lemma initDescCount_def (m : ℕ) :
    initDescCount m =
      if hm : 2 ≤ m then
        ((avoidsFinset m PatternPerm.perm213).filter
          fun γ ↦ γ ⟨1, by omega⟩ < γ ⟨0, by omega⟩).card
      else 0 := rfl

private lemma initDescCount_eq_sum {m : ℕ} (hm : 2 ≤ m) :
    initDescCount m =
      ∑ γ ∈ avoidsFinset m PatternPerm.perm213,
        if γ ⟨1, by omega⟩ < γ ⟨0, by omega⟩ then 1 else 0 := by
  rw [initDescCount_def, dite_eq_left hm, Finset.card_filter]

/-- Number of `213`-avoiding permutations of length `m` ending with an ascent
(`γ (m - 2) < γ (m - 1)`) when `2 ≤ m`, and `0` otherwise (`A_m`). -/
def finalAscCount (m : ℕ) : ℕ :=
  if hm : 2 ≤ m then
    ((avoidsFinset m PatternPerm.perm213).filter
      fun γ ↦ γ ⟨m - 2, by omega⟩ < γ ⟨m - 1, by omega⟩).card
  else 0

/-- Definitional unfolding of `Papers.arxiv_2601_18173.finalAscCount`. -/
lemma finalAscCount_def (m : ℕ) :
    finalAscCount m =
      if hm : 2 ≤ m then
        ((avoidsFinset m PatternPerm.perm213).filter
          fun γ ↦ γ ⟨m - 2, by omega⟩ < γ ⟨m - 1, by omega⟩).card
      else 0 := rfl

private lemma finalAscCount_eq_sum {m : ℕ} (hm : 2 ≤ m) :
    finalAscCount m =
      ∑ γ ∈ avoidsFinset m PatternPerm.perm213,
        if γ ⟨m - 2, by omega⟩ < γ ⟨m - 1, by omega⟩ then 1 else 0 := by
  rw [finalAscCount_def, dite_eq_left hm, Finset.card_filter]

private lemma initDescCount_split_zero (n : ℕ) (hn1 : 1 ≤ n) :
    (∑ α ∈ avoidsFinset (0 : Fin (n + 1)).val PatternPerm.perm213,
      ∑ β ∈ avoidsFinset (n - (0 : Fin (n + 1)).val) PatternPerm.perm213,
        if splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (n + 1)).isLt)) α β
            ⟨1, by omega⟩ <
          splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (n + 1)).isLt)) α β
            ⟨0, by omega⟩
        then 1 else 0) = 0 := by
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  have h0 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (n + 1)).isLt))
      α β ⟨0, by omega⟩).val = 0 := val_splitGlueCast_eq _ α β rfl
  rw [ite_eq_right]
  intro hlt
  rw [Fin.lt_def, h0] at hlt
  exact (Nat.not_lt_zero _ hlt).elim

private lemma initDescCount_split_term {n : ℕ} (hn1 : 1 ≤ n) (p : Fin n)
    (hrec : 2 ≤ (Fin.succ p).val →
      initDescCount (Fin.succ p).val = catalan ((Fin.succ p).val - 1)) :
    (∑ α ∈ avoidsFinset (Fin.succ p).val PatternPerm.perm213,
      ∑ β ∈ avoidsFinset (n - (Fin.succ p).val) PatternPerm.perm213,
        if splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
            ⟨1, by omega⟩ <
          splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
            ⟨0, by omega⟩
        then 1 else 0) =
      catalan p.val * catalan (n - 1 - p.val) := by
  have hp_val : (Fin.succ p).val = p.val + 1 := Fin.val_succ p
  rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
  · have hcond : ∀ (α : Perm (Fin (Fin.succ p).val)) (β : Perm (Fin (n - (Fin.succ p).val))),
        splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
          ⟨1, by omega⟩ <
        splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
          ⟨0, by omega⟩ := by
      intro α β
      have h1 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt))
          α β ⟨1, by omega⟩).val = 0 :=
        val_splitGlueCast_eq _ α β (x := ⟨1, by omega⟩) (by dsimp; omega)
      have h0 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt))
          α β ⟨0, by omega⟩).val = (α ⟨0, by omega⟩).val + (n - (Fin.succ p).val) + 1 :=
        val_splitGlueCast_lt _ α β (x := ⟨0, by omega⟩) (by dsimp; omega)
      rw [Fin.lt_def, h1, h0]
      omega
    simp_rw [ite_eq_left (hcond _ _)]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, card_avoidsFinset_perm213, hp_val, hp0]
    simp [catalan_one, catalan_zero]
  · have h2le : 2 ≤ (Fin.succ p).val := by omega
    have hcond : ∀ (α : Perm (Fin (Fin.succ p).val)) (β : Perm (Fin (n - (Fin.succ p).val))),
        (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
            ⟨1, by omega⟩ <
          splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
            ⟨0, by omega⟩) ↔
        α ⟨1, by omega⟩ < α ⟨0, by omega⟩ := by
      intro α β
      have h1 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt))
          α β ⟨1, by omega⟩).val = (α ⟨1, by omega⟩).val + (n - (Fin.succ p).val) + 1 :=
        val_splitGlueCast_lt _ α β (x := ⟨1, by omega⟩) (by dsimp; omega)
      have h0 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt))
          α β ⟨0, by omega⟩).val = (α ⟨0, by omega⟩).val + (n - (Fin.succ p).val) + 1 :=
        val_splitGlueCast_lt _ α β (x := ⟨0, by omega⟩) (by dsimp; omega)
      rw [Fin.lt_def, Fin.lt_def, h1, h0]
      omega
    have hswap :
        (∑ α ∈ avoidsFinset (Fin.succ p).val PatternPerm.perm213,
          ∑ β ∈ avoidsFinset (n - (Fin.succ p).val) PatternPerm.perm213,
            if splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
                ⟨1, by omega⟩ <
              splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
                ⟨0, by omega⟩
            then 1 else 0) =
        (∑ α ∈ avoidsFinset (Fin.succ p).val PatternPerm.perm213,
          if α ⟨1, by omega⟩ < α ⟨0, by omega⟩ then 1 else 0) *
            (avoidsFinset (n - (Fin.succ p).val) PatternPerm.perm213).card := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp_rw [hcond α _]
      rw [Finset.sum_const, smul_eq_mul]
      split_ifs <;> ring
    rw [hswap, ← initDescCount_eq_sum h2le, hrec h2le, card_avoidsFinset_perm213]
    congr 2; omega

/-- For `2 ≤ m`, the number of `213`-avoiding permutations of length `m` with an initial descent
equals `catalan (m - 1)`. -/
theorem initDescCount_eq {m : ℕ} (hm : 2 ≤ m) : initDescCount m = catalan (m - 1) := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  rw [initDescCount_eq_sum hm, sum_avoidsFinset_perm213_succ n]
  have hn1 : 1 ≤ n := by omega
  rw [Fin.sum_univ_succ, initDescCount_split_zero n hn1, zero_add]
  have hsucc :
      ∑ p : Fin n,
        (∑ α ∈ avoidsFinset (Fin.succ p).val PatternPerm.perm213,
          ∑ β ∈ avoidsFinset (n - (Fin.succ p).val) PatternPerm.perm213,
            if splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
                ⟨1, by omega⟩ <
              splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt)) α β
                ⟨0, by omega⟩
            then 1 else 0) =
      ∑ p : Fin n, catalan p.val * catalan (n - 1 - p.val) :=
    Finset.sum_congr rfl fun p _ ↦
      initDescCount_split_term hn1 p (fun h2 ↦ ih (Fin.succ p).val (by omega) h2)
  rw [hsucc]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [show d + 1 + 1 - 1 = d + 1 by omega, catalan_succ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Nat.add_sub_cancel]

private lemma finalAscCount_split_last (n : ℕ) (hn1 : 1 ≤ n) :
    (∑ α ∈ avoidsFinset (Fin.last n).val PatternPerm.perm213,
      ∑ β ∈ avoidsFinset (n - (Fin.last n).val) PatternPerm.perm213,
        if splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last n).isLt)) α β
            ⟨n + 1 - 2, by omega⟩ <
          splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last n).isLt)) α β
            ⟨n + 1 - 1, by omega⟩
        then 1 else 0) = 0 := by
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  have hn_eq : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last n).isLt))
      α β ⟨n + 1 - 1, by omega⟩).val = 0 :=
    val_splitGlueCast_eq _ α β (x := ⟨n + 1 - 1, by omega⟩) (by dsimp)
  rw [ite_eq_right]
  intro hlt
  rw [Fin.lt_def, hn_eq] at hlt
  exact (Nat.not_lt_zero _ hlt).elim

private lemma finalAscCount_split_term {n : ℕ} (hn1 : 1 ≤ n) (p : Fin n)
    (hrec : 2 ≤ n - (Fin.castSucc p).val →
      finalAscCount (n - (Fin.castSucc p).val) = catalan (n - (Fin.castSucc p).val - 1)) :
    (∑ α ∈ avoidsFinset (Fin.castSucc p).val PatternPerm.perm213,
      ∑ β ∈ avoidsFinset (n - (Fin.castSucc p).val) PatternPerm.perm213,
        if splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
            ⟨n + 1 - 2, by omega⟩ <
          splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
            ⟨n + 1 - 1, by omega⟩
        then 1 else 0) =
      catalan p.val * catalan (n - 1 - p.val) := by
  have hp_val : (Fin.castSucc p).val = p.val := Fin.val_castSucc p
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt p.isLt) with hp_last | hp_lt
  · have hcond : ∀ (α : Perm (Fin (Fin.castSucc p).val))
        (β : Perm (Fin (n - (Fin.castSucc p).val))),
        splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
          ⟨n + 1 - 2, by omega⟩ <
        splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
          ⟨n + 1 - 1, by omega⟩ := by
      intro α β
      have h1 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt))
          α β ⟨n + 1 - 2, by omega⟩).val = 0 :=
        val_splitGlueCast_eq _ α β (x := ⟨n + 1 - 2, by omega⟩) (by dsimp; omega)
      have h2 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt))
          α β ⟨n + 1 - 1, by omega⟩).val =
          (β ⟨(n + 1 - 1) - ((Fin.castSucc p).val + 1), by omega⟩).val + 1 :=
        val_splitGlueCast_gt _ α β (x := ⟨n + 1 - 1, by omega⟩) (by dsimp; omega)
      rw [Fin.lt_def, h1, h2]
      omega
    simp_rw [ite_eq_left (hcond _ _)]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, card_avoidsFinset_perm213, hp_val, hp_last]
    have hsub : n - (n - 1) = 1 := by omega
    have hsub2 : n - 1 - (n - 1) = 0 := Nat.sub_self _
    rw [hsub, hsub2, catalan_one, catalan_zero]
  · have hj2 : 2 ≤ n - (Fin.castSucc p).val := by omega
    have hcond : ∀ (α : Perm (Fin (Fin.castSucc p).val))
        (β : Perm (Fin (n - (Fin.castSucc p).val))),
        (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
            ⟨n + 1 - 2, by omega⟩ <
          splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
            ⟨n + 1 - 1, by omega⟩) ↔
        β ⟨(n - (Fin.castSucc p).val) - 2, by omega⟩ <
          β ⟨(n - (Fin.castSucc p).val) - 1, by omega⟩ := by
      intro α β
      have h1 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt))
          α β ⟨n + 1 - 2, by omega⟩).val =
          (β ⟨(n + 1 - 2) - ((Fin.castSucc p).val + 1), by omega⟩).val + 1 :=
        val_splitGlueCast_gt _ α β (x := ⟨n + 1 - 2, by omega⟩) (by dsimp; omega)
      have h2 : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt))
          α β ⟨n + 1 - 1, by omega⟩).val =
          (β ⟨(n + 1 - 1) - ((Fin.castSucc p).val + 1), by omega⟩).val + 1 :=
        val_splitGlueCast_gt _ α β (x := ⟨n + 1 - 1, by omega⟩) (by dsimp; omega)
      rw [Fin.lt_def, Fin.lt_def, h1, h2]
      have hf1 : (⟨(n + 1 - 2) - ((Fin.castSucc p).val + 1), by omega⟩ :
          Fin (n - (Fin.castSucc p).val)) = ⟨(n - (Fin.castSucc p).val) - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hf2 : (⟨(n + 1 - 1) - ((Fin.castSucc p).val + 1), by omega⟩ :
          Fin (n - (Fin.castSucc p).val)) = ⟨(n - (Fin.castSucc p).val) - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hf1, hf2]
      omega
    have hprod :
        (∑ α ∈ avoidsFinset (Fin.castSucc p).val PatternPerm.perm213,
          ∑ β ∈ avoidsFinset (n - (Fin.castSucc p).val) PatternPerm.perm213,
            if splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
                ⟨n + 1 - 2, by omega⟩ <
              splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
                ⟨n + 1 - 1, by omega⟩
            then 1 else 0) =
        (avoidsFinset (Fin.castSucc p).val PatternPerm.perm213).card *
          (∑ β ∈ avoidsFinset (n - (Fin.castSucc p).val) PatternPerm.perm213,
            if β ⟨(n - (Fin.castSucc p).val) - 2, by omega⟩ <
                β ⟨(n - (Fin.castSucc p).val) - 1, by omega⟩
              then 1 else 0) := by
      simp_rw [hcond _ _]
      rw [Finset.sum_const, smul_eq_mul]
    rw [hprod, ← finalAscCount_eq_sum hj2, hrec hj2, card_avoidsFinset_perm213]
    congr 2; omega

/-- For `2 ≤ m`, the number of `213`-avoiding permutations of length `m` with a final ascent
equals `catalan (m - 1)` (proved directly from the right-block decomposition). -/
theorem finalAscCount_eq {m : ℕ} (hm : 2 ≤ m) : finalAscCount m = catalan (m - 1) := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  rw [finalAscCount_eq_sum hm, sum_avoidsFinset_perm213_succ n]
  have hn1 : 1 ≤ n := by omega
  rw [Fin.sum_univ_castSucc, finalAscCount_split_last n hn1, add_zero]
  have hcast :
      ∑ p : Fin n,
        (∑ α ∈ avoidsFinset (Fin.castSucc p).val PatternPerm.perm213,
          ∑ β ∈ avoidsFinset (n - (Fin.castSucc p).val) PatternPerm.perm213,
            if splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
                ⟨n + 1 - 2, by omega⟩ <
              splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt)) α β
                ⟨n + 1 - 1, by omega⟩
            then 1 else 0) =
      ∑ p : Fin n, catalan p.val * catalan (n - 1 - p.val) :=
    Finset.sum_congr rfl fun p _ ↦
      finalAscCount_split_term hn1 p (fun h2 ↦ ih (n - (Fin.castSucc p).val) (by omega) h2)
  rw [hcast]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [show d + 1 + 1 - 1 = d + 1 by omega, catalan_succ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Nat.add_sub_cancel]

/-- In `Perm (Fin 3)`, `312` (`Equiv.swap 0 2 * Equiv.swap 1 2`) avoids `213` and begins with a
descent while its left--right reversal `213` fails to avoid `213`; `132` (`Equiv.swap 1 2`) avoids
`213` while its reverse-complement `213` fails to avoid `213`; and the inverse `231` of `312`
avoids `213` yet ends with a descent rather than an ascent. -/
theorem errata_lem_frontback213_reversal_fin3 :
    let γ : Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2
    let δ : Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
    γ ∈ avoidsFinset 3 PatternPerm.perm213 ∧
      γ 1 < γ 0 ∧
      γ * Fin.revPerm ∉ avoidsFinset 3 PatternPerm.perm213 ∧
      δ ∈ avoidsFinset 3 PatternPerm.perm213 ∧
      Fin.revPerm * δ * Fin.revPerm ∉ avoidsFinset 3 PatternPerm.perm213 ∧
      γ⁻¹ ∈ avoidsFinset 3 PatternPerm.perm213 ∧
      γ⁻¹ 2 < γ⁻¹ 1 := by
  decide

private lemma sum_avoidsFinset_perm213_head_eq_zero (n : ℕ) :
    ∑ π ∈ avoidsFinset (n + 1) PatternPerm.perm213,
      (if (π ⟨0, by omega⟩).val = 0 then 1 else 0) = catalan n := by
  rw [sum_avoidsFinset_perm213_succ n, Fin.sum_univ_succ]
  have hzero :
      ∑ α ∈ avoidsFinset (0 : Fin (n + 1)).val PatternPerm.perm213,
        ∑ β ∈ avoidsFinset (n - (0 : Fin (n + 1)).val) PatternPerm.perm213,
          (if (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (n + 1)).isLt))
              α β ⟨0, by omega⟩).val = 0 then 1 else 0) = catalan n := by
    have hcond : ∀ (α : Perm (Fin (0 : Fin (n + 1)).val))
        (β : Perm (Fin (n - (0 : Fin (n + 1)).val))),
        (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (n + 1)).isLt))
            α β ⟨0, by omega⟩).val = 0 := fun α β ↦
      val_splitGlueCast_eq _ α β rfl
    simp_rw [ite_eq_left (hcond _ _)]
    simp [card_avoidsFinset_perm213]
  have hsucc :
      ∑ p : Fin n,
        ∑ α ∈ avoidsFinset (Fin.succ p).val PatternPerm.perm213,
          ∑ β ∈ avoidsFinset (n - (Fin.succ p).val) PatternPerm.perm213,
            (if (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt))
                α β ⟨0, by omega⟩).val = 0 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun α _ ↦
      Finset.sum_eq_zero fun β _ ↦ ?_
    have hval : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.succ p).isLt))
        α β ⟨0, by omega⟩).val =
        (α ⟨0, by dsimp; omega⟩).val + (n - (Fin.succ p).val) + 1 :=
      val_splitGlueCast_lt _ α β (by dsimp; omega)
    rw [ite_eq_right (by omega)]
  rw [hzero, hsucc, add_zero]

private lemma sum_avoidsFinset_perm213_last_eq_zero (n : ℕ) :
    ∑ π ∈ avoidsFinset (n + 1) PatternPerm.perm213,
      (if (π ⟨n, by omega⟩).val = 0 then 1 else 0) = catalan n := by
  rw [sum_avoidsFinset_perm213_succ n, Fin.sum_univ_castSucc]
  have hlast :
      ∑ α ∈ avoidsFinset (Fin.last n).val PatternPerm.perm213,
        ∑ β ∈ avoidsFinset (n - (Fin.last n).val) PatternPerm.perm213,
          (if (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last n).isLt))
              α β ⟨n, by omega⟩).val = 0 then 1 else 0) = catalan n := by
    have hcond : ∀ (α : Perm (Fin (Fin.last n).val))
        (β : Perm (Fin (n - (Fin.last n).val))),
        (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last n).isLt))
            α β ⟨n, by omega⟩).val = 0 := fun α β ↦
      val_splitGlueCast_eq _ α β rfl
    simp_rw [ite_eq_left (hcond _ _)]
    simp [card_avoidsFinset_perm213]
  have hcast :
      ∑ p : Fin n,
        ∑ α ∈ avoidsFinset (Fin.castSucc p).val PatternPerm.perm213,
          ∑ β ∈ avoidsFinset (n - (Fin.castSucc p).val) PatternPerm.perm213,
            (if (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt))
                α β ⟨n, by omega⟩).val = 0 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun α _ ↦
      Finset.sum_eq_zero fun β _ ↦ ?_
    have hval : (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).isLt))
        α β ⟨n, by omega⟩).val =
        (β ⟨n - ((Fin.castSucc p).val + 1), by dsimp; omega⟩).val + 1 :=
      val_splitGlueCast_gt _ α β (by dsimp; omega)
    rw [ite_eq_right (by omega)]
  rw [hcast, hlast, zero_add]

/-- Total number of degree-`1` vertices in the first and last columns summed over all
`213`-avoiding permutations of length `n` (`Q_1^{\mathrm{ext}}(n)`). -/
def totalDeg1Ext (n : ℕ) : ℕ :=
  ∑ π ∈ avoidsFinset n PatternPerm.perm213, (deg1ColZero π + deg1ColLast π)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.totalDeg1Ext`. -/
lemma totalDeg1Ext_def (n : ℕ) :
    totalDeg1Ext n =
      ∑ π ∈ avoidsFinset n PatternPerm.perm213, (deg1ColZero π + deg1ColLast π) := rfl

/-- For `2 ≤ n`, `totalDeg1Ext n = 4 * catalan (n - 1)`. -/
theorem totalDeg1Ext_eq {n : ℕ} (hn : 2 ≤ n) : totalDeg1Ext n = 4 * catalan (n - 1) := by
  rw [totalDeg1Ext_def]
  have heq : ∀ π ∈ avoidsFinset n PatternPerm.perm213,
      deg1ColZero π + deg1ColLast π =
        ((if (π ⟨0, by omega⟩).val = 0 then 1 else 0) +
          (if π ⟨1, by omega⟩ < π ⟨0, by omega⟩ then 1 else 0)) +
        ((if (π ⟨n - 1, by omega⟩).val = 0 then 1 else 0) +
          (if π ⟨n - 2, by omega⟩ < π ⟨n - 1, by omega⟩ then 1 else 0)) := fun π _ ↦ by
    rw [deg1ColZero_eq hn π, deg1ColLast_eq hn π]
  rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have h1 : ∑ π ∈ avoidsFinset (m + 1) PatternPerm.perm213,
      (if (π ⟨0, by omega⟩).val = 0 then 1 else 0) = catalan m :=
    sum_avoidsFinset_perm213_head_eq_zero m
  have h2 : ∑ π ∈ avoidsFinset (m + 1) PatternPerm.perm213,
      (if π ⟨1, by omega⟩ < π ⟨0, by omega⟩ then 1 else 0) = catalan m := by
    rw [← initDescCount_eq_sum hn, initDescCount_eq hn, Nat.add_sub_cancel]
  have h3 : ∑ π ∈ avoidsFinset (m + 1) PatternPerm.perm213,
      (if (π ⟨m + 1 - 1, by omega⟩).val = 0 then 1 else 0) = catalan m := by
    simpa [Nat.add_sub_cancel] using sum_avoidsFinset_perm213_last_eq_zero m
  have h4 : ∑ π ∈ avoidsFinset (m + 1) PatternPerm.perm213,
      (if π ⟨m + 1 - 2, by omega⟩ < π ⟨m + 1 - 1, by omega⟩ then 1 else 0) = catalan m := by
    rw [← finalAscCount_eq_sum hn, finalAscCount_eq hn, Nat.add_sub_cancel]
  rw [h1, h2, h3, h4, Nat.add_sub_cancel]
  ring

end BoundaryCounts

section InternalColumns

/-- Number of degree-`1` vertices in internal columns (`1 < x < n`) of `gridGraph π`. -/
def deg1IntColCount {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : gridVertexFinset π ↦
    1 < v.1.1 ∧ v.1.1 < (n : ℤ) ∧ (gridGraph π).degree v = 1).card

/-- Definitional unfolding of `Papers.arxiv_2601_18173.deg1IntColCount`. -/
lemma deg1IntColCount_def {n : ℕ} (π : Perm (Fin n)) :
    deg1IntColCount π =
      (Finset.univ.filter fun v : gridVertexFinset π ↦
        1 < v.1.1 ∧ v.1.1 < (n : ℤ) ∧ (gridGraph π).degree v = 1).card := rfl

private lemma eq_top_gridVertex_of_internal_deg_one {n : ℕ} {π : Perm (Fin n)}
    {v : gridVertexFinset π} {j : Fin n} (hj1 : v.1.1 = (j.val : ℤ) + 1)
    (hj0 : 0 < j.val) (hjn : j.val + 1 < n) (hvdeg : (gridGraph π).degree v = 1) :
    v = gridVertex π j ((π j).val + 1) (Nat.succ_pos _) le_rfl := by
  obtain ⟨j', hj1', hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
  have hjj : j' = j := Fin.ext (by omega)
  subst hjj
  let s : ℕ := v.1.2.toNat
  have hs1 : 1 ≤ s := by omega
  have hs2 : s ≤ (π j').val + 1 := by dsimp [s]; omega
  have hv_eq : v = gridVertex π j' s hs1 hs2 := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [gridVertex_coe] using hj1
    · simp only [gridVertex_coe, s]; omega
  have hs_top : s = (π j').val + 1 := by
    by_contra hne
    have hge := degree_non_top_internal_ge_two π j' hj0 hjn s hs1 (by omega)
    rw [← hv_eq] at hge
    omega
  exact hv_eq.trans (by apply Subtype.ext; apply Prod.ext <;> simp [gridVertex_coe, hs_top])

/-- Column-peak sum characterization of `Papers.arxiv_2601_18173.deg1IntColCount`: each
internal column `i` (`0 < i.val`, `i.val + 1 < n`) contributes `1` if and only if
`π (i - 1) < π i` and `π (i + 1) < π i`. -/
theorem deg1IntColCount_eq_sum {n : ℕ} (π : Perm (Fin n)) :
    deg1IntColCount π = ∑ i : Fin n,
      if hi : 0 < i.val ∧ i.val + 1 < n then
        if π ⟨i.val - 1, by omega⟩ < π i ∧ π ⟨i.val + 1, by omega⟩ < π i then 1 else 0
      else 0 := by
  rw [deg1IntColCount_def]
  let P : Fin n → Prop := fun i ↦ ∃ hi : 0 < i.val ∧ i.val + 1 < n,
    π ⟨i.val - 1, by omega⟩ < π i ∧ π ⟨i.val + 1, by omega⟩ < π i
  have hsum : (∑ i : Fin n,
      if hi : 0 < i.val ∧ i.val + 1 < n then
        if π ⟨i.val - 1, by omega⟩ < π i ∧ π ⟨i.val + 1, by omega⟩ < π i then 1 else 0
      else 0) = (Finset.univ.filter P).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < i.val ∧ i.val + 1 < n
    · simp only [hi]
      by_cases hp : π ⟨i.val - 1, by omega⟩ < π i ∧ π ⟨i.val + 1, by omega⟩ < π i
      · simp [hp]
      · simp [hp]
    · simp [hi]
  rw [hsum]
  refine Finset.card_bij
      (fun v _ ↦ ⟨(v.1.1 - 1).toNat, by
        obtain ⟨i, hi1, _⟩ := mem_gridVertexFinset.mp v.2
        omega⟩)
      (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun i hi ↦ ?_)
  · obtain ⟨_, hv1, hvn, hvdeg⟩ := Finset.mem_filter.mp hv
    obtain ⟨j, hj1, _⟩ := mem_gridVertexFinset.mp v.2
    have hji : (⟨(v.1.1 - 1).toNat, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    rw [hji]
    have hj0 : 0 < j.val := by omega
    have hjn : j.val + 1 < n := by omega
    rw [eq_top_gridVertex_of_internal_deg_one hj1 hj0 hjn hvdeg] at hvdeg
    obtain ⟨_, hmax⟩ := (degree_top_internal_eq_one_iff π j hj0 hjn).mp hvdeg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨hj0, hjn⟩, ?_, ?_⟩⟩
    · rw [Fin.lt_def]; exact Nat.lt_of_add_lt_add_right (lt_of_le_of_lt (le_max_left _ _) hmax)
    · rw [Fin.lt_def]; exact Nat.lt_of_add_lt_add_right (lt_of_le_of_lt (le_max_right _ _) hmax)
  · obtain ⟨_, hv1a, hvna, hvdega⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨_, hv1b, hvnb, hvdegb⟩ := Finset.mem_filter.mp hv₂
    obtain ⟨ja, hja1, _⟩ := mem_gridVertexFinset.mp v₁.2
    obtain ⟨jb, hjb1, _⟩ := mem_gridVertexFinset.mp v₂.2
    have hj_eq : ja = jb := by
      have hval := congrArg Fin.val h
      dsimp at hval
      exact Fin.ext (by omega)
    subst hj_eq
    have ht1 := eq_top_gridVertex_of_internal_deg_one hja1 (by omega) (by omega) hvdega
    have ht2 := eq_top_gridVertex_of_internal_deg_one hjb1 (by omega) (by omega) hvdegb
    exact ht1.trans ht2.symm
  · obtain ⟨_, ⟨⟨hi0, hin⟩, hleft, hright⟩⟩ := Finset.mem_filter.mp hi
    refine ⟨gridVertex π i ((π i).val + 1) (Nat.succ_pos _) le_rfl, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · simp only [gridVertex_coe]; omega
      · simp only [gridVertex_coe]; omega
      · rw [degree_top_internal_eq_one_iff π i hi0 hin]
        have h0 : (π ⟨i.val - 1, by omega⟩).val < (π i).val := hleft
        have h1 : (π ⟨i.val + 1, by omega⟩).val < (π i).val := hright
        exact ⟨by omega, max_lt_iff.mpr ⟨by omega, by omega⟩⟩
    · apply Fin.ext
      simp only [gridVertex_coe]
      omega

private def peakAt {m : ℕ} (σ : Perm (Fin m)) (t : ℕ) : ℕ :=
  if ht : 0 < t ∧ t + 1 < m then
    if σ ⟨t - 1, by omega⟩ < σ ⟨t, by omega⟩ ∧ σ ⟨t + 1, by omega⟩ < σ ⟨t, by omega⟩
    then 1 else 0
  else 0

private lemma deg1IntColCount_eq_sum_peakAt {m : ℕ} (σ : Perm (Fin m)) :
    deg1IntColCount σ = ∑ t : Fin m, peakAt σ t.val := by
  rw [deg1IntColCount_eq_sum]
  rfl

private lemma sum_fin_split_at {n i j : ℕ} (hij : i + j = n) (g : ℕ → ℕ) :
    (∑ t : Fin (n + 1), g t.val) =
      (∑ p : Fin i, g p.val) + g i + ∑ q : Fin j, g (i + 1 + q.val) := by
  have heq : (∑ t : Fin (n + 1), g t.val) = ∑ t : Fin (i + (1 + j)), g t.val :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, add_zero, add_assoc]

private lemma sum_fin_val_eq_ite {m k : ℕ} (hk : k < m) (c : ℕ) :
    (∑ p : Fin m, if p.val = k then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro p _ hp; exact ite_eq_right (fun h ↦ absurd (Fin.ext h) hp)
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma peakAt_splitGlueCast_mid {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) : peakAt (splitGlueCast hij α β) i = 0 := by
  by_cases hi : 0 < i ∧ i + 1 < n + 1
  · rw [peakAt, dite_eq_left hi, ite_eq_right]
    rintro ⟨hleft, _⟩
    have h0 : (splitGlueCast hij α β ⟨i, by omega⟩).val = 0 :=
      val_splitGlueCast_eq hij α β rfl
    rw [Fin.lt_def, h0] at hleft
    exact (Nat.not_lt_zero _ hleft).elim
  · rw [peakAt, dite_eq_right hi]

private lemma splitGlueCast_lt_left {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) {x y : ℕ} (hx : x < i) (hy : y < i) :
    splitGlueCast hij α β ⟨x, by omega⟩ < splitGlueCast hij α β ⟨y, by omega⟩ ↔
      α ⟨x, hx⟩ < α ⟨y, hy⟩ := by
  have h1 := val_splitGlueCast_lt hij α β (x := ⟨x, by omega⟩) hx
  have h2 := val_splitGlueCast_lt hij α β (x := ⟨y, by omega⟩) hy
  simp only [Fin.lt_def, h1, h2]
  omega

private lemma splitGlueCast_lt_right {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) {x y : ℕ} (hx : x < j) (hy : y < j) :
    splitGlueCast hij α β ⟨i + 1 + x, by omega⟩ <
        splitGlueCast hij α β ⟨i + 1 + y, by omega⟩ ↔
      β ⟨x, hx⟩ < β ⟨y, hy⟩ := by
  have h1 : (splitGlueCast hij α β ⟨i + 1 + x, by omega⟩).val = (β ⟨x, hx⟩).val + 1 := by
    rw [val_splitGlueCast_gt hij α β (by dsimp; omega)]
    exact congrArg (fun t ↦ (β t).val + 1) (Fin.ext (by dsimp; omega))
  have h2 : (splitGlueCast hij α β ⟨i + 1 + y, by omega⟩).val = (β ⟨y, hy⟩).val + 1 := by
    rw [val_splitGlueCast_gt hij α β (by dsimp; omega)]
    exact congrArg (fun t ↦ (β t).val + 1) (Fin.ext (by dsimp; omega))
  simp only [Fin.lt_def, h1, h2]
  omega

private lemma peakAt_splitGlueCast_left_term {n i j : ℕ} (hij : i + j = n)
    (α : Perm (Fin i)) (β : Perm (Fin j)) (p : Fin i) :
    peakAt (splitGlueCast hij α β) p.val =
      peakAt α p.val +
        if hi : 2 ≤ i then
          if p.val = i - 1 then
            if α ⟨i - 2, by omega⟩ < α ⟨i - 1, by omega⟩ then 1 else 0
          else 0
        else 0 := by
  by_cases hp0 : p.val = 0
  · have h1 : ¬ (0 < p.val ∧ p.val + 1 < n + 1) := by omega
    have h2 : ¬ (0 < p.val ∧ p.val + 1 < i) := by omega
    rw [peakAt, dite_eq_right h1, peakAt, dite_eq_right h2, zero_add]
    by_cases hi : 2 ≤ i
    · simp only [hi, show p.val ≠ i - 1 by omega, ↓reduceDIte, ↓reduceIte]
    · simp only [hi, ↓reduceDIte]
  · by_cases hpi : p.val + 1 < i
    · have ht : 0 < p.val ∧ p.val + 1 < n + 1 := by omega
      have hp : 0 < p.val ∧ p.val + 1 < i := by omega
      have hcond :
          (splitGlueCast hij α β ⟨p.val - 1, by omega⟩ <
              splitGlueCast hij α β ⟨p.val, by omega⟩ ∧
            splitGlueCast hij α β ⟨p.val + 1, by omega⟩ <
              splitGlueCast hij α β ⟨p.val, by omega⟩) ↔
          (α ⟨p.val - 1, by omega⟩ < α ⟨p.val, by omega⟩ ∧
            α ⟨p.val + 1, by omega⟩ < α ⟨p.val, by omega⟩) := by
        rw [splitGlueCast_lt_left hij α β (by omega) (by omega),
          splitGlueCast_lt_left hij α β (by omega) (by omega)]
      have htail :
          (if hi : 2 ≤ i then
            if p.val = i - 1 then
              if α ⟨i - 2, by omega⟩ < α ⟨i - 1, by omega⟩ then 1 else 0
            else 0 else 0) = 0 := by
        by_cases hi : 2 ≤ i
        · simp only [hi, show p.val ≠ i - 1 by omega, ↓reduceDIte, ↓reduceIte]
        · simp only [hi, ↓reduceDIte]
      rw [peakAt, dite_eq_left ht, peakAt, dite_eq_left hp, htail, add_zero]
      exact if_congr hcond rfl rfl
    · have hi2 : 2 ≤ i := by omega
      have hpeq : p.val = i - 1 := by omega
      have ht : 0 < p.val ∧ p.val + 1 < n + 1 := by omega
      have hnot_hp : ¬ (0 < p.val ∧ p.val + 1 < i) := by omega
      rw [peakAt, dite_eq_left ht, peakAt, dite_eq_right hnot_hp, dite_eq_left hi2,
        ite_eq_left hpeq, zero_add]
      have hlt_l :
          splitGlueCast hij α β ⟨p.val - 1, by omega⟩ <
            splitGlueCast hij α β ⟨p.val, by omega⟩ ↔
          α ⟨i - 2, by omega⟩ < α ⟨i - 1, by omega⟩ := by
        rw [splitGlueCast_lt_left hij α β (by omega) (by omega)]
        have ha : (⟨p.val - 1, by omega⟩ : Fin i) = ⟨i - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hb : (⟨p.val, by omega⟩ : Fin i) = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ha, hb]
      have hlt_r :
          splitGlueCast hij α β ⟨p.val + 1, by omega⟩ <
            splitGlueCast hij α β ⟨p.val, by omega⟩ := by
        have hv1 : (splitGlueCast hij α β ⟨p.val + 1, by omega⟩).val = 0 :=
          val_splitGlueCast_eq hij α β (by dsimp; omega)
        have hv2 : (splitGlueCast hij α β ⟨p.val, by omega⟩).val =
            (α ⟨p.val, by omega⟩).val + j + 1 :=
          val_splitGlueCast_lt hij α β (by dsimp; omega)
        rw [Fin.lt_def, hv1, hv2]
        omega
      exact if_congr ⟨fun h ↦ hlt_l.mp h.1, fun h ↦ ⟨hlt_l.mpr h, hlt_r⟩⟩ rfl rfl

private lemma peakAt_splitGlueCast_right_term {n i j : ℕ} (hij : i + j = n)
    (α : Perm (Fin i)) (β : Perm (Fin j)) (q : Fin j) :
    peakAt (splitGlueCast hij α β) (i + 1 + q.val) =
      peakAt β q.val +
        if hj : 2 ≤ j then
          if q.val = 0 then
            if β ⟨1, by omega⟩ < β ⟨0, by omega⟩ then 1 else 0
          else 0
        else 0 := by
  by_cases hqj : q.val + 1 = j
  · have h1 : ¬ (0 < i + 1 + q.val ∧ i + 1 + q.val + 1 < n + 1) := by omega
    have h2 : ¬ (0 < q.val ∧ q.val + 1 < j) := by omega
    rw [peakAt, dite_eq_right h1, peakAt, dite_eq_right h2, zero_add]
    by_cases hj : 2 ≤ j
    · simp only [hj, show q.val ≠ 0 by omega, ↓reduceDIte, ↓reduceIte]
    · simp only [hj, ↓reduceDIte]
  · have hq_lt : q.val + 1 < j := by omega
    by_cases hq0 : q.val = 0
    · have hj2 : 2 ≤ j := by omega
      have ht : 0 < i + 1 + q.val ∧ i + 1 + q.val + 1 < n + 1 := by omega
      have hnot_hq : ¬ (0 < q.val ∧ q.val + 1 < j) := by omega
      rw [peakAt, dite_eq_left ht, peakAt, dite_eq_right hnot_hq, dite_eq_left hj2,
        ite_eq_left hq0, zero_add]
      have hlt_l :
          splitGlueCast hij α β ⟨i + 1 + q.val - 1, by omega⟩ <
            splitGlueCast hij α β ⟨i + 1 + q.val, by omega⟩ := by
        have hv1 : (splitGlueCast hij α β ⟨i + 1 + q.val - 1, by omega⟩).val = 0 :=
          val_splitGlueCast_eq hij α β (by dsimp; omega)
        have hv2 : (splitGlueCast hij α β ⟨i + 1 + q.val, by omega⟩).val =
            (β ⟨0, by omega⟩).val + 1 := by
          rw [val_splitGlueCast_gt hij α β (by dsimp; omega)]
          exact congrArg (fun t ↦ (β t).val + 1) (Fin.ext (by dsimp; omega))
        rw [Fin.lt_def, hv1, hv2]
        omega
      have hlt_r :
          splitGlueCast hij α β ⟨i + 1 + q.val + 1, by omega⟩ <
            splitGlueCast hij α β ⟨i + 1 + q.val, by omega⟩ ↔
          β ⟨1, by omega⟩ < β ⟨0, by omega⟩ := by
        have ha : (⟨i + 1 + q.val + 1, by omega⟩ : Fin (n + 1)) = ⟨i + 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hb : (⟨i + 1 + q.val, by omega⟩ : Fin (n + 1)) = ⟨i + 1 + 0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ha, hb, splitGlueCast_lt_right hij α β (by omega) (by omega)]
      exact if_congr ⟨fun h ↦ hlt_r.mp h.2, fun h ↦ ⟨hlt_l, hlt_r.mpr h⟩⟩ rfl rfl
    · have ht : 0 < i + 1 + q.val ∧ i + 1 + q.val + 1 < n + 1 := by omega
      have hq : 0 < q.val ∧ q.val + 1 < j := by omega
      have hsub : (⟨i + 1 + q.val - 1, by omega⟩ : Fin (n + 1)) =
          ⟨i + 1 + (q.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hadd : (⟨i + 1 + q.val + 1, by omega⟩ : Fin (n + 1)) =
          ⟨i + 1 + (q.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hcond :
          (splitGlueCast hij α β ⟨i + 1 + q.val - 1, by omega⟩ <
              splitGlueCast hij α β ⟨i + 1 + q.val, by omega⟩ ∧
            splitGlueCast hij α β ⟨i + 1 + q.val + 1, by omega⟩ <
              splitGlueCast hij α β ⟨i + 1 + q.val, by omega⟩) ↔
          (β ⟨q.val - 1, by omega⟩ < β ⟨q.val, by omega⟩ ∧
            β ⟨q.val + 1, by omega⟩ < β ⟨q.val, by omega⟩) := by
        rw [hsub, hadd, splitGlueCast_lt_right hij α β (by omega) (by omega),
          splitGlueCast_lt_right hij α β (by omega) (by omega)]
      have htail :
          (if hj : 2 ≤ j then
            if q.val = 0 then
              if β ⟨1, by omega⟩ < β ⟨0, by omega⟩ then 1 else 0
            else 0 else 0) = 0 := by
        by_cases hj : 2 ≤ j
        · simp only [hj, hq0, ↓reduceDIte, ↓reduceIte]
        · simp only [hj, ↓reduceDIte]
      rw [peakAt, dite_eq_left ht, peakAt, dite_eq_left hq, htail, add_zero]
      exact if_congr hcond rfl rfl

private lemma peakAt_splitGlueCast_left_sum {n i j : ℕ} (hij : i + j = n)
    (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (∑ p : Fin i, peakAt (splitGlueCast hij α β) p.val) =
      deg1IntColCount α +
        if hi : 2 ≤ i then
          if α ⟨i - 2, by omega⟩ < α ⟨i - 1, by omega⟩ then 1 else 0
        else 0 := by
  simp_rw [peakAt_splitGlueCast_left_term, Finset.sum_add_distrib, ← deg1IntColCount_eq_sum_peakAt]
  congr 1
  by_cases hi : 2 ≤ i
  · simp only [hi, ↓reduceDIte, sum_fin_val_eq_ite (show i - 1 < i by omega)]
  · simp only [hi, ↓reduceDIte, Finset.sum_const_zero]

private lemma peakAt_splitGlueCast_right_sum {n i j : ℕ} (hij : i + j = n)
    (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (∑ q : Fin j, peakAt (splitGlueCast hij α β) (i + 1 + q.val)) =
      deg1IntColCount β +
        if hj : 2 ≤ j then
          if β ⟨1, by omega⟩ < β ⟨0, by omega⟩ then 1 else 0
        else 0 := by
  simp_rw [peakAt_splitGlueCast_right_term, Finset.sum_add_distrib, ← deg1IntColCount_eq_sum_peakAt]
  congr 1
  by_cases hj : 2 ≤ j
  · simp only [hj, ↓reduceDIte, sum_fin_val_eq_ite (show 0 < j by omega)]
  · simp only [hj, ↓reduceDIte, Finset.sum_const_zero]

/-- Block-gluing identity for `deg1IntColCount` under `splitGlueCast`: internal peaks of
`splitGlueCast hij α β` decompose into internal peaks of `α`, internal peaks of `β`, a possible
left boundary peak at `i - 1` when `2 ≤ i` (`α` ending with an ascent), and a possible right
boundary peak at `i + 1` when `2 ≤ j` (`β` beginning with a descent). -/
theorem deg1IntColCount_splitGlueCast {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) :
    deg1IntColCount (splitGlueCast hij α β) =
      deg1IntColCount α + deg1IntColCount β +
        (if hi : 2 ≤ i then
          if α ⟨i - 2, by omega⟩ < α ⟨i - 1, by omega⟩ then 1 else 0
        else 0) +
        (if hj : 2 ≤ j then
          if β ⟨1, by omega⟩ < β ⟨0, by omega⟩ then 1 else 0
        else 0) := by
  rw [deg1IntColCount_eq_sum_peakAt, sum_fin_split_at hij (peakAt (splitGlueCast hij α β)),
    peakAt_splitGlueCast_mid hij α β, add_zero, peakAt_splitGlueCast_left_sum hij α β,
    peakAt_splitGlueCast_right_sum hij α β]
  ring

/-- Total number of degree-`1` vertices in internal columns summed over all `213`-avoiding
permutations of length `n` (`P_n := Q_1^{\mathrm{int}}(n)`). -/
def totalDeg1Int (n : ℕ) : ℕ :=
  ∑ π ∈ avoidsFinset n PatternPerm.perm213, deg1IntColCount π

/-- Definitional unfolding of `Papers.arxiv_2601_18173.totalDeg1Int`. -/
lemma totalDeg1Int_def (n : ℕ) :
    totalDeg1Int n = ∑ π ∈ avoidsFinset n PatternPerm.perm213, deg1IntColCount π := rfl

private lemma totalDeg1Int_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) : totalDeg1Int n = 0 := by
  rw [totalDeg1Int_def]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  rw [deg1IntColCount_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ dite_eq_right (by omega)

/-- Total internal degree-`1` vertex count over `Av_0(213)` is `0`. -/
@[simp] theorem totalDeg1Int_zero : totalDeg1Int 0 = 0 := totalDeg1Int_eq_zero_of_le_two (by decide)

/-- Total internal degree-`1` vertex count over `Av_1(213)` is `0`. -/
@[simp] theorem totalDeg1Int_one : totalDeg1Int 1 = 0 := totalDeg1Int_eq_zero_of_le_two (by decide)

/-- Total internal degree-`1` vertex count over `Av_2(213)` is `0`. -/
@[simp] theorem totalDeg1Int_two : totalDeg1Int 2 = 0 := totalDeg1Int_eq_zero_of_le_two (by decide)

private lemma catalan_pred_le (m : ℕ) : catalan (m - 1) ≤ catalan m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, catalan_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, catalan_zero, one_mul]
    exact Nat.le_add_right _ _

private lemma totalDeg1Int_repaired_rec_inner (m : ℕ) (k : Fin (m + 1)) :
    (∑ α ∈ avoidsFinset k.val PatternPerm.perm213,
      ∑ β ∈ avoidsFinset (m - k.val) PatternPerm.perm213,
        (deg1IntColCount α + deg1IntColCount β +
          (if hi : 2 ≤ k.val then
            if α ⟨k.val - 2, by omega⟩ < α ⟨k.val - 1, by omega⟩ then 1 else 0
          else 0) +
          (if hj : 2 ≤ m - k.val then
            if β ⟨1, by omega⟩ < β ⟨0, by omega⟩ then 1 else 0
          else 0))) =
    catalan (m - k.val) * totalDeg1Int k.val + catalan k.val * totalDeg1Int (m - k.val) +
      (if 2 ≤ k.val then catalan (k.val - 1) * catalan (m - k.val) else 0) +
      (if 2 ≤ m - k.val then catalan k.val * catalan (m - k.val - 1) else 0) := by
  simp_rw [Finset.sum_add_distrib]
  have h1 :
      (∑ α ∈ avoidsFinset k.val PatternPerm.perm213,
        ∑ _ ∈ avoidsFinset (m - k.val) PatternPerm.perm213, deg1IntColCount α) =
      catalan (m - k.val) * totalDeg1Int k.val := by
    simp_rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, card_avoidsFinset_perm213,
      ← totalDeg1Int_def]
  have h2 :
      (∑ _ ∈ avoidsFinset k.val PatternPerm.perm213,
        ∑ β ∈ avoidsFinset (m - k.val) PatternPerm.perm213, deg1IntColCount β) =
      catalan k.val * totalDeg1Int (m - k.val) := by
    rw [Finset.sum_const, smul_eq_mul, card_avoidsFinset_perm213, ← totalDeg1Int_def]
  have h3 :
      (∑ α ∈ avoidsFinset k.val PatternPerm.perm213,
        ∑ _ ∈ avoidsFinset (m - k.val) PatternPerm.perm213,
          if hi : 2 ≤ k.val then
            if α ⟨k.val - 2, by omega⟩ < α ⟨k.val - 1, by omega⟩ then 1 else 0
          else 0) =
      if 2 ≤ k.val then catalan (k.val - 1) * catalan (m - k.val) else 0 := by
    by_cases hk2 : 2 ≤ k.val
    · simp only [hk2, ↓reduceDIte, ↓reduceIte, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
        ← finalAscCount_eq_sum hk2, finalAscCount_eq hk2, card_avoidsFinset_perm213, mul_comm]
    · simp only [hk2, ↓reduceDIte, ↓reduceIte, Finset.sum_const_zero]
  have h4 :
      (∑ _ ∈ avoidsFinset k.val PatternPerm.perm213,
        ∑ β ∈ avoidsFinset (m - k.val) PatternPerm.perm213,
          if hj : 2 ≤ m - k.val then
            if β ⟨1, by omega⟩ < β ⟨0, by omega⟩ then 1 else 0
          else 0) =
      if 2 ≤ m - k.val then catalan k.val * catalan (m - k.val - 1) else 0 := by
    by_cases hmk2 : 2 ≤ m - k.val
    · simp only [hmk2, ↓reduceDIte, ↓reduceIte]
      rw [Finset.sum_const, smul_eq_mul, card_avoidsFinset_perm213, ← initDescCount_eq_sum hmk2,
        initDescCount_eq hmk2]
    · simp only [hmk2, ↓reduceDIte, ↓reduceIte, Finset.sum_const_zero]
  rw [h1, h2, h3, h4]

private lemma catalan_bnd_left_sum {m : ℕ} (hm2 : 2 ≤ m) :
    (∑ k : Fin (m + 1), if 2 ≤ k.val then catalan (k.val - 1) * catalan (m - k.val) else 0) =
      catalan m - catalan (m - 1) := by
  rw [Fin.sum_univ_succ]
  have h0 : (if 2 ≤ (0 : Fin (m + 1)).val then
      catalan ((0 : Fin (m + 1)).val - 1) * catalan (m - (0 : Fin (m + 1)).val) else 0) = 0 := by
    simp
  rw [h0, zero_add]
  simp only [Fin.val_succ]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm2
  have hcat : catalan (d + 2) =
      catalan (d + 1) +
        ∑ p : Fin (d + 2),
          if 2 ≤ p.val + 1 then catalan (p.val + 1 - 1) * catalan (d + 2 - (p.val + 1)) else 0 := by
    rw [catalan_succ (d + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, catalan_zero, one_mul, Fin.val_succ]
    congr 1
    symm
    rw [Fin.sum_univ_succ]
    have h1 : (if 2 ≤ (0 : Fin (d + 2)).val + 1 then
        catalan ((0 : Fin (d + 2)).val + 1 - 1) *
          catalan (d + 2 - ((0 : Fin (d + 2)).val + 1)) else 0) = 0 := by
      simp
    rw [h1, zero_add]
    simp only [Fin.val_succ]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq : 2 ≤ q.val + 1 + 1 := by omega
    rw [ite_eq_left hq]
    symm
    congr 2; omega
  have hsub_eq : d + 2 - 1 = d + 1 := by omega
  rw [hsub_eq]
  omega

/-- Repaired recurrence for `totalDeg1Int n` (`3 ≤ n`): the boundary contribution with `i ≥ 2`
and `j ≥ 2` yields `2 * (catalan (n - 1) - catalan (n - 2))`. -/
theorem totalDeg1Int_repaired_rec {n : ℕ} (hn : 3 ≤ n) :
    totalDeg1Int n =
      2 * ∑ k : Fin n, catalan (n - 1 - k.val) * totalDeg1Int k.val +
        2 * (catalan (n - 1) - catalan (n - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm2 : 2 ≤ m := by omega
  rw [totalDeg1Int_def, sum_avoidsFinset_perm213_succ m]
  simp_rw [deg1IntColCount_splitGlueCast, totalDeg1Int_repaired_rec_inner m, Finset.sum_add_distrib]
  have hconv_rev :
      (∑ k : Fin (m + 1), catalan k.val * totalDeg1Int (m - k.val)) =
      ∑ k : Fin (m + 1), catalan (m - k.val) * totalDeg1Int k.val := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
    have hkv : (Fin.revPerm k).val = m - k.val := by simp [Fin.val_rev]
    have hmk : m - (Fin.revPerm k).val = k.val := by omega
    rw [hmk, hkv]
  have hbnd_right :
      (∑ k : Fin (m + 1),
        if 2 ≤ m - k.val then catalan k.val * catalan (m - k.val - 1) else 0) =
      catalan m - catalan (m - 1) := by
    rw [← catalan_bnd_left_sum hm2]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
    have hkv : (Fin.revPerm k).val = m - k.val := by simp [Fin.val_rev]
    have hmk : m - (Fin.revPerm k).val = k.val := by omega
    rw [hmk, hkv, mul_comm]
  rw [hconv_rev, catalan_bnd_left_sum hm2, hbnd_right]
  simp only [Nat.add_sub_cancel]
  have hsub2 : m + 1 - 2 = m - 1 := by omega
  rw [hsub2]
  ring

open scoped PowerSeries

/-- Ordinary generating function `P(X) = ∑_{n ≥ 0} Q_1^{\mathrm{int}}(n) X^n` over `ℚ`. -/
def deg1IntSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (totalDeg1Int n : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.deg1IntSeries`. -/
lemma deg1IntSeries_def :
    deg1IntSeries = PowerSeries.mk fun n ↦ (totalDeg1Int n : ℚ) := rfl

/-- Coefficient extraction for `Papers.arxiv_2601_18173.deg1IntSeries`. -/
@[simp, grind =] theorem coeff_deg1IntSeries (n : ℕ) :
    PowerSeries.coeff n deg1IntSeries = (totalDeg1Int n : ℚ) := by
  rw [deg1IntSeries_def, PowerSeries.coeff_mk]

/-- Repaired algebraic functional equation for `deg1IntSeries`:
`(1 - 2 * X * C) * deg1IntSeries = 2 * X * ((1 - X) * C - 1)`, where
`C = PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)`. -/
theorem deg1IntSeries_repaired_functional_eq :
    (1 - 2 * PowerSeries.X * (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ))) *
        deg1IntSeries =
      2 * PowerSeries.X *
        ((1 - PowerSeries.X) * (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) - 1) := by
  let C : ℚ⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)
  change (1 - 2 * PowerSeries.X * C) * deg1IntSeries =
    2 * PowerSeries.X * ((1 - PowerSeries.X) * C - 1)
  have hC : ∀ m : ℕ, PowerSeries.coeff m C = (catalan m : ℚ) := fun m ↦ by
    simp [C]
  ext n
  have h2 : (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) := (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm
  have hleft :
      PowerSeries.coeff n ((1 - 2 * PowerSeries.X * C) * deg1IntSeries) =
        PowerSeries.coeff n deg1IntSeries -
          2 * PowerSeries.coeff n (PowerSeries.X * (C * deg1IntSeries)) := by
    rw [sub_mul, one_mul, map_sub, mul_assoc, mul_assoc, h2, PowerSeries.coeff_C_mul]
  rw [hleft]
  rcases n with _ | _ | _ | k
  · simp [PowerSeries.coeff_zero_X_mul]
  · rw [coeff_deg1IntSeries, totalDeg1Int_one, Nat.cast_zero, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_one, Nat.sub_zero, hC, coeff_deg1IntSeries, totalDeg1Int_zero,
      Nat.cast_zero, mul_zero, mul_zero, sub_zero]
    rw [mul_assoc, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sub, sub_mul,
      one_mul, map_sub, PowerSeries.coeff_zero_X_mul, hC, catalan_zero,
      PowerSeries.coeff_one, ite_eq_left rfl]
    norm_num
  · rw [coeff_deg1IntSeries, totalDeg1Int_two, Nat.cast_zero, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, hC, hC,
      coeff_deg1IntSeries, coeff_deg1IntSeries, totalDeg1Int_zero, totalDeg1Int_one,
      Nat.cast_zero, mul_zero, mul_zero, add_zero, mul_zero, sub_zero]
    rw [mul_assoc, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sub, sub_mul,
      one_mul, map_sub, PowerSeries.coeff_succ_X_mul, hC, hC, catalan_one, catalan_zero,
      PowerSeries.coeff_one, ite_eq_right (by decide)]
    norm_num
  · have hn3 : 3 ≤ k + 3 := by omega
    have hrec := congrArg (Nat.cast (R := ℚ)) (totalDeg1Int_repaired_rec hn3)
    have hle : catalan (k + 1) ≤ catalan (k + 2) := catalan_pred_le (k + 2)
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at hrec
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sub hle] at hrec
    have hmul_sum :
        PowerSeries.coeff (k + 2) (C * deg1IntSeries) =
          ∑ t : Fin (k + 3), (catalan (k + 2 - t.val) : ℚ) * (totalDeg1Int t.val : ℚ) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Fin.sum_univ_eq_sum_range]
      refine (Fintype.sum_equiv Fin.revPerm _ _ fun t ↦ ?_).symm
      have htv : (Fin.revPerm t).val = k + 2 - t.val := by simp [Fin.val_rev]
      dsimp only
      rw [htv, show k + 2 - (k + 2 - t.val) = t.val by omega, hC, coeff_deg1IntSeries]
    rw [PowerSeries.coeff_succ_X_mul, coeff_deg1IntSeries, hmul_sum, hrec]
    have hrhs :
        PowerSeries.coeff (k + 3) (2 * PowerSeries.X * ((1 - PowerSeries.X) * C - 1)) =
          2 * ((catalan (k + 2) : ℚ) - (catalan (k + 1) : ℚ)) := by
      rw [mul_assoc, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, sub_mul, one_mul,
        map_sub, map_sub, PowerSeries.coeff_succ_X_mul, hC, hC, PowerSeries.coeff_one,
        ite_eq_right (by omega), sub_zero]
    rw [hrhs]
    have hcongr : (∑ x : Fin (k + 3), (catalan (k + 2 - x.val) : ℚ) * (totalDeg1Int x.val : ℚ)) =
        ∑ t : Fin (k + 3), (catalan (k + 2 - t.val) : ℚ) * (totalDeg1Int t.val : ℚ) := rfl
    ring

/-- Explicit closed form for `deg1IntSeries` in terms of `C = catalanSeries.map (Nat.castRingHom ℚ)`
and its derivative: `deg1IntSeries = X * (X * C' - C + 1)`. -/
theorem deg1IntSeries_eq :
    deg1IntSeries =
      PowerSeries.X *
        (PowerSeries.X *
          PowerSeries.derivative (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) -
          PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) + 1) := by
  let C : ℚ⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)
  change deg1IntSeries = PowerSeries.X * (PowerSeries.X * PowerSeries.derivative C - C + 1)
  have hcat : C ^ 2 * PowerSeries.X + 1 = C := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa [C] using h
  have hderiv_raw := congrArg PowerSeries.derivative hcat
  simp only [map_add, Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_X,
    PowerSeries.derivative_one, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    mul_one, add_zero] at hderiv_raw
  have hderiv : (1 - 2 * PowerSeries.X * C) * PowerSeries.derivative C = C ^ 2 := by
    linear_combination -hderiv_raw
  have hrhs_eq :
      (1 - 2 * PowerSeries.X * C) *
          (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative C - C + 1)) =
        2 * PowerSeries.X * ((1 - PowerSeries.X) * C - 1) := by
    linear_combination PowerSeries.X ^ 2 * hderiv + 3 * PowerSeries.X * hcat
  have hmul_eq :
      (1 - 2 * PowerSeries.X * C) * deg1IntSeries =
        (1 - 2 * PowerSeries.X * C) *
          (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative C - C + 1)) :=
    deg1IntSeries_repaired_functional_eq.trans hrhs_eq.symm
  have hunit : IsUnit (1 - 2 * PowerSeries.X * C) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  exact hunit.mul_left_cancel hmul_eq

/-- For `3 ≤ n`, the total number of internal degree-`1` vertices over `Av_n(213)` equals
`(n - 2) * catalan (n - 1)`. -/
theorem totalDeg1Int_eq {n : ℕ} (hn : 3 ≤ n) :
    totalDeg1Int n = (n - 2) * catalan (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcoeff := congrArg (PowerSeries.coeff (k + 3)) deg1IntSeries_eq
  rw [coeff_deg1IntSeries, PowerSeries.coeff_succ_X_mul] at hcoeff
  let C : ℚ⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)
  change (totalDeg1Int (k + 3) : ℚ) =
    PowerSeries.coeff (k + 2) (PowerSeries.X * PowerSeries.derivative C - C + 1) at hcoeff
  have hC : ∀ m : ℕ, PowerSeries.coeff m C = (catalan m : ℚ) := fun m ↦ by simp [C]
  rw [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    hC, PowerSeries.coeff_one, ite_eq_right (by omega), add_zero] at hcoeff
  have hnat : ((totalDeg1Int (k + 3) : ℕ) : ℚ) = (((k + 1) * catalan (k + 2) : ℕ) : ℚ) := by
    rw [hcoeff]
    push_cast
    ring
  have heq : totalDeg1Int (k + 3) = (k + 1) * catalan (k + 2) := Nat.cast_injective hnat
  simpa [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega] using heq

/-- At `n = 3`, `totalDeg1Int 3 = 2` is distinct from the unguarded convolution sum
`2 * (∑ k : Fin 3, catalan (2 - k.val) * totalDeg1Int k.val) + 2 * catalan 2 = 4`. -/
theorem errata_lem_Q1int_recurrence_n3 :
    totalDeg1Int 3 ≠
      2 * (∑ k : Fin 3, catalan (2 - k.val) * totalDeg1Int k.val) + 2 * catalan 2 := by
  rw [totalDeg1Int_eq (by decide), Fin.sum_univ_three]
  simp [catalan_two]

/-- At the `[X^3]` coefficient, `2 * X * (C - 1 - X)` has coefficient `4`, whereas
`(1 - 2 * X * C) * (X * (X * C' - C + 1))` has coefficient `2`, where
`C = PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)`. -/
theorem errata_lem_Q1int_ogf_coeff3 :
    PowerSeries.coeff 3
        (2 * PowerSeries.X *
          (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) - 1 - PowerSeries.X)) ≠
      PowerSeries.coeff 3
        ((1 - 2 * PowerSeries.X * (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ))) *
          (PowerSeries.X *
            (PowerSeries.X *
              PowerSeries.derivative (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) -
              PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) + 1))) := by
  let C : ℚ⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)
  change PowerSeries.coeff 3 (2 * PowerSeries.X * (C - 1 - PowerSeries.X)) ≠
    PowerSeries.coeff 3
      ((1 - 2 * PowerSeries.X * C) *
        (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative C - C + 1)))
  rw [← deg1IntSeries_eq, deg1IntSeries_repaired_functional_eq]
  have hC : ∀ m : ℕ, PowerSeries.coeff m C = (catalan m : ℚ) := fun m ↦ by simp [C]
  have h2 : (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) := (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm
  have hlhs : PowerSeries.coeff 3 (2 * PowerSeries.X * (C - 1 - PowerSeries.X)) = 4 := by
    rw [mul_assoc, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sub, map_sub,
      hC, PowerSeries.coeff_one, ite_eq_right (by decide), PowerSeries.coeff_X,
      ite_eq_right (by decide), catalan_two]
    norm_num
  have hrhs : PowerSeries.coeff 3 (2 * PowerSeries.X * ((1 - PowerSeries.X) * C - 1)) = 2 := by
    rw [mul_assoc, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sub, sub_mul,
      one_mul, map_sub, PowerSeries.coeff_succ_X_mul, hC, hC, PowerSeries.coeff_one,
      ite_eq_right (by decide), catalan_two, catalan_one]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end InternalColumns

section TotalDegreeOne

/-- For `2 ≤ n`, the number of degree-`1` vertices in `gridGraph π` decomposes into first-column,
last-column, and internal-column contributions. -/
theorem degCount_one_eq {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    degCount 1 π = deg1ColZero π + deg1ColLast π + deg1IntColCount π := by
  rw [degCount_def, deg1ColZero_def, deg1ColLast_def, deg1IntColCount_def]
  let S0 : Finset (gridVertexFinset π) :=
    Finset.univ.filter fun v ↦ v.1.1 = 1 ∧ (gridGraph π).degree v = 1
  let SL : Finset (gridVertexFinset π) :=
    Finset.univ.filter fun v ↦ v.1.1 = (n : ℤ) ∧ (gridGraph π).degree v = 1
  let SI : Finset (gridVertexFinset π) :=
    Finset.univ.filter fun v ↦ 1 < v.1.1 ∧ v.1.1 < (n : ℤ) ∧ (gridGraph π).degree v = 1
  have hS : Finset.univ.filter (fun v : gridVertexFinset π ↦ (gridGraph π).degree v = 1) =
      S0 ∪ SL ∪ SI := by
    ext v
    simp only [S0, SL, SI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdeg
      obtain ⟨i, hi1, _⟩ := mem_gridVertexFinset.mp v.2
      have hi_lt : i.val < n := i.isLt
      by_cases h1 : v.1.1 = 1
      · exact Or.inl (Or.inl ⟨h1, hdeg⟩)
      · by_cases hn' : v.1.1 = (n : ℤ)
        · exact Or.inl (Or.inr ⟨hn', hdeg⟩)
        · exact Or.inr ⟨by omega, by omega, hdeg⟩
    · rintro ((⟨_, hdeg⟩ | ⟨_, hdeg⟩) | ⟨_, _, hdeg⟩) <;> exact hdeg
  have hd0L : _root_.Disjoint S0 SL := Finset.disjoint_left.mpr fun v hv0 hvL ↦ by
    have h1 := (Finset.mem_filter.mp hv0).2.1
    have h2 := (Finset.mem_filter.mp hvL).2.1
    omega
  have hd0LI : _root_.Disjoint (S0 ∪ SL) SI := Finset.disjoint_left.mpr fun v hv0L hvI ↦ by
    have hI := (Finset.mem_filter.mp hvI).2
    rcases Finset.mem_union.mp hv0L with hv0 | hvL
    · have h1 := (Finset.mem_filter.mp hv0).2.1; omega
    · have h2 := (Finset.mem_filter.mp hvL).2.1; omega
  rw [hS, Finset.card_union_of_disjoint hd0LI, Finset.card_union_of_disjoint hd0L]

/-- For `2 ≤ n`, the total number of degree-`1` vertices over `Av_n(213)` equals
`(n + 2) * catalan (n - 1)`. -/
theorem totalDegCount_one_eq {n : ℕ} (hn : 2 ≤ n) :
    totalDegCount 1 n = (n + 2) * catalan (n - 1) := by
  rw [totalDegCount_def]
  have hsum :
      (∑ π ∈ avoidsFinset n PatternPerm.perm213, degCount 1 π) =
        totalDeg1Ext n + totalDeg1Int n := by
    rw [totalDeg1Ext_def, totalDeg1Int_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ ↦ degCount_one_eq hn π
  rw [hsum, totalDeg1Ext_eq hn]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [totalDeg1Int_two, add_zero]
  · rw [totalDeg1Int_eq hn3, ← Nat.add_mul]
    congr 1; omega

/-- Rational central-binomial form of `totalDegCount_one_eq` for `2 ≤ n`:
`Q_1(n) = (n + 2) / (2 * (2 * n - 1)) * Nat.centralBinom n`. -/
theorem totalDegCount_one_eq_rat {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 1 n : ℚ) = (n + 2 : ℚ) / (2 * (2 * n - 1)) * n.centralBinom := by
  rw [totalDegCount_one_eq hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [Nat.add_sub_cancel]
  have hcat := congrArg (Nat.cast (R := ℚ)) (succ_mul_catalan_eq_centralBinom m)
  have hcb := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ m)
  push_cast at hcat hcb ⊢
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hden : 2 * (2 * ((m : ℚ) + 1) - 1) ≠ 0 := by linarith
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  apply mul_left_cancel₀ hm1
  linear_combination ((m : ℚ) + 3) * (2 * (2 * (m : ℚ) + 1) * hcat - hcb)

/-- Concrete witness `Q_1(2) = 4`. -/
theorem totalDegCount_one_two : totalDegCount 1 2 = 4 := by decide

/-- Concrete witness `Q_1(3) = 10`. -/
theorem totalDegCount_one_three : totalDegCount 1 3 = 10 := by decide

end TotalDegreeOne

end Papers.arxiv_2601_18173
