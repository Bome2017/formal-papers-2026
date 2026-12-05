module

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2601_18173.GridGraph

/-!
# Degree-4 Vertices in Grid Graphs of 213-Avoiding Permutations

Formalization of Section 7 (Degree-$4$ vertices) of N. B. Huamaní,
*Vertex degrees in grid graphs associated with 213-avoiding permutations*
(`arXiv:2601.18173v1`): uniform height-shift behavior for internal column triples,
the internal-minimum count `J_m`, the Catalan gluing identity for `degCount 4`, the
functional equation and closed algebraic ordinary generating function for the degree-$4$
vertex total over `Av_n(213)`, its partial-fraction decomposition, and the explicit closed
formula in terms of central binomial coefficients and powers of `4`.

## Main declarations

- `deg4TripleCount_shift`: uniform shift increment for `deg4TripleCount`.
- `degCount_four_eq_sum`: expression of `degCount 4 π` as a sum of `deg4TripleCount` over
  internal columns.
- `internalOneCount`, `internalOneCount_def`, `two_mul_catalan_le_catalan`,
  `internalOneCount_eq`: count `J_m` of permutations in `Av_m(213)` whose minimum `0` sits in an
  internal column, and its exact Catalan formula `catalan m - 2 * catalan (m - 1)` for `m ≥ 2`.
- `degCount_four_splitGlue`, `degCount_four_splitGlueCast`: gluing identities for `degCount 4`
  under `splitGlue` and `splitGlueCast`.
- `deg4Series`, `deg4ExcessSeries`, `internalOneSeries`, `deg4ExcessSeries_eq`,
  `internalOneSeries_eq`: ordinary generating functions `Q_4(x)`, `A(x)`, and `J(x)` and their
  Catalan-derivative identities.
- `deg4Series_functional_eq`, `deg4Series_closed_mul`, `deg4Series_partial_fractions`: functional
  equation, cleared-denominator closed form, and partial-fraction decomposition for `Q_4(x)`.
- `sum_degCount_four_eq_rat`, `sum_degCount_four_small`: closed formula for `Q_4(n)` when `n ≥ 2`
  and concrete small-`n` witnesses (`n = 2, 3, 4`).

## Source correspondence

Section 7 of `sample-dmtcs-episciences.tex`:
- `\label{lem:shift}`: `deg4TripleCount_shift`, `degCount_four_eq_sum`.
- `J_m`: `internalOneCount`, `internalOneCount_def`, `two_mul_catalan_le_catalan`,
  `internalOneCount_eq`.
- `\label{eq:Q4glue}`: `degCount_four_splitGlue`, `degCount_four_splitGlueCast`.
- `\label{eq:Q4FE213}`: `deg4Series`, `deg4ExcessSeries`, `internalOneSeries`,
  `deg4ExcessSeries_eq`, `internalOneSeries_eq`, `deg4Series_functional_eq`.
- `\label{eq:Q4xClosed}` & `\label{thm:Q4}`: `deg4Series_closed_mul`,
  `deg4Series_partial_fractions`, `sum_degCount_four_eq_rat`,
  `sum_degCount_four_small`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_18173

open Equiv (Perm)
open Equiv.Perm

section UniformShift

private lemma deg4TripleCount_one_left (b c : ℕ) : deg4TripleCount 1 b c = 0 := by
  rw [deg4TripleCount_def]
  omega

private lemma deg4TripleCount_one_mid (a c : ℕ) : deg4TripleCount a 1 c = 0 := by
  rw [deg4TripleCount_def]
  omega

private lemma deg4TripleCount_one_right (a b : ℕ) : deg4TripleCount a b 1 = 0 := by
  rw [deg4TripleCount_def]
  omega

/-- Uniform height-shift formula for `deg4TripleCount`: adding `t ≥ 1` to every height in an
internal triple `(a, b, c)` increases the number of degree-`4` vertices in the middle column by
`t` if `2 ≤ b` and by `t - 1` if `b = 1`. -/
theorem deg4TripleCount_shift {a b c t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ht : 1 ≤ t) :
    deg4TripleCount (a + t) (b + t) (c + t) =
      deg4TripleCount a b c + if 2 ≤ b then t else t - 1 := by
  rw [deg4TripleCount_def, deg4TripleCount_def]
  split_ifs <;> omega

private lemma degCount_four_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (π : Perm (Fin n)) :
    degCount 4 π = 0 := by
  rw [degCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  have hlt : (gridGraph π).degree v < Fintype.card (gridVertexFinset π) :=
    (gridGraph π).degree_lt_card_verts v
  have hcard : Fintype.card (gridVertexFinset π) = n * (n + 1) / 2 := by
    rw [Fintype.card_coe, card_gridVertexFinset_eq_mul_div]
  have hn_le : n * (n + 1) / 2 ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> decide
  omega

private lemma card_col_deg4_zero_eq_zero {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    (Finset.univ.filter fun v : gridVertexFinset π ↦
      v.1.1 = 1 ∧ (gridGraph π).degree v = 4).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ ⟨hv1, hvdeg⟩
  obtain ⟨i, hi1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
  have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
  have hv2b' : v.1.2.toNat ≤ (π ⟨0, by omega⟩).val + 1 := by
    rw [← hi0]
    omega
  have hv_eq : v = gridVertex π ⟨0, by omega⟩ v.1.2.toNat (by omega) hv2b' := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [gridVertex_coe] using hv1
    · simp only [gridVertex_coe]
      omega
  rw [hv_eq, degree_gridVertex_zero hn π] at hvdeg
  split_ifs at hvdeg <;> omega

private lemma card_col_deg4_last_eq_zero {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    (Finset.univ.filter fun v : gridVertexFinset π ↦
      v.1.1 = ((n - 1 : ℕ) : ℤ) + 1 ∧ (gridGraph π).degree v = 4).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ ⟨hv1, hvdeg⟩
  obtain ⟨i, hi1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
  have hilast : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hv2b' : v.1.2.toNat ≤ (π ⟨n - 1, by omega⟩).val + 1 := by
    rw [← hilast]
    omega
  have hv_eq : v = gridVertex π ⟨n - 1, by omega⟩ v.1.2.toNat (by omega) hv2b' := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [gridVertex_coe] using hv1
    · simp only [gridVertex_coe]
      omega
  rw [hv_eq, degree_gridVertex_last hn π] at hvdeg
  split_ifs at hvdeg <;> omega

/-- Total number of degree-`4` vertices of `Papers.arxiv_2601_18173.gridGraph` expressed as the
sum of `Papers.arxiv_2601_18173.deg4TripleCount` over all internal columns `i`
(`0 < i.val` and `i.val + 1 < n`). -/
theorem degCount_four_eq_sum {n : ℕ} (π : Perm (Fin n)) :
    degCount 4 π =
      ∑ i : Fin n,
        if h : 0 < i.val ∧ i.val + 1 < n then
          deg4TripleCount
            ((π ⟨i.val - 1, by omega⟩).val + 1)
            ((π i).val + 1)
            ((π ⟨i.val + 1, by omega⟩).val + 1)
        else 0 := by
  by_cases hn : n ≤ 1
  · rw [degCount_four_eq_zero_of_le_one hn π]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [dite_eq_right (by omega)]
  · have hn2 : 2 ≤ n := by omega
    let col : gridVertexFinset π → Fin n := fun v ↦
      ⟨(v.1.1 - 1).toNat, by
        obtain ⟨j, hj, _⟩ := mem_gridVertexFinset.mp v.2
        have hj_lt : j.val < n := j.isLt
        omega⟩
    have hcol_iff : ∀ (v : gridVertexFinset π) (i : Fin n),
        col v = i ↔ v.1.1 = (i.val : ℤ) + 1 := by
      intro v i
      obtain ⟨j, hj, _⟩ := mem_gridVertexFinset.mp v.2
      constructor
      · intro h
        have hval := congrArg Fin.val h
        dsimp [col] at hval
        omega
      · intro h
        exact Fin.ext (by dsimp [col]; omega)
    rw [degCount_def]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun v : gridVertexFinset π ↦ (gridGraph π).degree v = 4)
      (t := (Finset.univ : Finset (Fin n))) (f := col) fun _ _ ↦ Finset.mem_univ _
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt :
        (Finset.univ.filter fun v : gridVertexFinset π ↦ (gridGraph π).degree v = 4).filter
            (fun v ↦ col v = i) =
          Finset.univ.filter fun v : gridVertexFinset π ↦
            v.1.1 = (i.val : ℤ) + 1 ∧ (gridGraph π).degree v = 4 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_iff]
      tauto
    rw [hfilt]
    split_ifs with hi
    · exact card_col_deg4_eq π i hi.1 hi.2
    · have hbd : i.val = 0 ∨ i.val = n - 1 := by omega
      rcases hbd with h0 | hlast
      · have heq : (i.val : ℤ) + 1 = 1 := by omega
        simp_rw [heq]
        exact card_col_deg4_zero_eq_zero hn2 π
      · have heq : (i.val : ℤ) + 1 = ((n - 1 : ℕ) : ℤ) + 1 := by omega
        simp_rw [heq]
        exact card_col_deg4_last_eq_zero hn2 π

end UniformShift

section InternalOneCount

/-- Number of `213`-avoiding permutations of `Fin m` whose minimum entry `0` sits in an
internal position `k` (`0 < k` and `k + 1 < m`). -/
def internalOneCount (m : ℕ) : ℕ :=
  if hm : 1 ≤ m then
    ((avoidsFinset m PatternPerm.perm213).filter fun γ ↦
      0 < (γ.symm ⟨0, hm⟩).val ∧ (γ.symm ⟨0, hm⟩).val + 1 < m).card
  else 0

/-- Definitional unfolding of `Papers.arxiv_2601_18173.internalOneCount`. -/
theorem internalOneCount_def (m : ℕ) :
    internalOneCount m =
      if hm : 1 ≤ m then
        ((avoidsFinset m PatternPerm.perm213).filter fun γ ↦
          0 < (γ.symm ⟨0, hm⟩).val ∧ (γ.symm ⟨0, hm⟩).val + 1 < m).card
      else 0 := rfl

/-- For `m ≥ 2`, `2 * catalan (m - 1) ≤ catalan m`. -/
theorem two_mul_catalan_le_catalan {m : ℕ} (hm : 2 ≤ m) :
    2 * catalan (m - 1) ≤ catalan m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  rw [Nat.add_sub_cancel]
  have h0n : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hle :
      ∑ i ∈ ({⟨0, Nat.succ_pos n⟩, ⟨n, Nat.lt_succ_self n⟩} : Finset (Fin (n + 1))),
          catalan i.val * catalan (n - i.val) ≤
        ∑ i : Fin (n + 1), catalan i.val * catalan (n - i.val) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair h0n, ← catalan_succ] at hle
  simp only [Nat.sub_zero, catalan_zero, one_mul, Nat.sub_self, mul_one] at hle
  omega

/-- Closed Catalan expression for `Papers.arxiv_2601_18173.internalOneCount`:
`internalOneCount m = catalan m - 2 * catalan (m - 1)` for `m ≥ 2`, and `0` otherwise. -/
theorem internalOneCount_eq {m : ℕ} :
    internalOneCount m = if 2 ≤ m then catalan m - 2 * catalan (m - 1) else 0 := by
  rw [internalOneCount_def]
  rcases m with _ | _ | k
  · simp
  · rw [dite_eq_left (le_refl 1), ite_eq_right (by omega), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro γ _ h
    have hlt := (γ.symm ⟨0, le_refl 1⟩).isLt
    omega
  · rw [dite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
    have hfilter :
        ((avoidsFinset (k + 2) PatternPerm.perm213).filter fun γ ↦
            0 < (γ.symm ⟨0, by omega⟩).val ∧ (γ.symm ⟨0, by omega⟩).val + 1 < k + 2).card =
          ∑ γ ∈ avoidsFinset (k + 2) PatternPerm.perm213,
            if 0 < (γ.symm ⟨0, by omega⟩).val ∧ (γ.symm ⟨0, by omega⟩).val + 1 < k + 2
            then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hfilter, sum_avoidsFinset_perm213_succ (k + 1)]
    have hterm : ∀ p : Fin (k + 2),
        (∑ α ∈ avoidsFinset p.val PatternPerm.perm213,
          ∑ β ∈ avoidsFinset (k + 1 - p.val) PatternPerm.perm213,
            if 0 < ((splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) α β).symm
                ⟨0, by omega⟩).val ∧
              ((splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) α β).symm
                ⟨0, by omega⟩).val + 1 < k + 2
            then 1 else 0) =
          if 0 < p.val ∧ p.val < k + 1 then catalan p.val * catalan (k + 1 - p.val) else 0 := by
      intro p
      have hsum_inner : ∀ α : Perm (Fin p.val),
          (∑ β ∈ avoidsFinset (k + 1 - p.val) PatternPerm.perm213,
            if 0 < ((splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) α β).symm
                ⟨0, by omega⟩).val ∧
              ((splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) α β).symm
                ⟨0, by omega⟩).val + 1 < k + 2
            then 1 else 0) =
          if 0 < p.val ∧ p.val < k + 1 then catalan (k + 1 - p.val) else 0 := by
        intro α
        have hcong :
            (∑ β ∈ avoidsFinset (k + 1 - p.val) PatternPerm.perm213,
              if 0 < ((splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) α β).symm
                  ⟨0, by omega⟩).val ∧
                ((splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) α β).symm
                  ⟨0, by omega⟩).val + 1 < k + 2
              then 1 else 0) =
              ∑ _β ∈ avoidsFinset (k + 1 - p.val) PatternPerm.perm213,
                if 0 < p.val ∧ p.val < k + 1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          have hzero : (⟨0, by omega⟩ : Fin (k + 1 + 1)) = 0 := rfl
          rw [hzero, splitGlueCast_symm_zero]
          dsimp only
          have hiff : (0 < p.val ∧ p.val + 1 < k + 2) ↔ (0 < p.val ∧ p.val < k + 1) := by omega
          simp only [hiff]
        rw [hcong, Finset.sum_const, smul_eq_mul, card_avoidsFinset_perm213]
        split_ifs <;> omega
      simp_rw [hsum_inner]
      rw [Finset.sum_const, smul_eq_mul, card_avoidsFinset_perm213]
      split_ifs <;> omega
    simp_rw [hterm]
    have hsplit :
        (∑ p : Fin (k + 2),
            if 0 < p.val ∧ p.val < k + 1 then catalan p.val * catalan (k + 1 - p.val) else 0) +
          2 * catalan (k + 1) =
        ∑ p : Fin (k + 2), catalan p.val * catalan (k + 1 - p.val) := by
      have h0n : (⟨0, Nat.succ_pos (k + 1)⟩ : Fin (k + 2)) ≠
          ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      have hcompl :
          ∑ p : Fin (k + 2),
              (if ¬ (0 < p.val ∧ p.val < k + 1)
                then catalan p.val * catalan (k + 1 - p.val) else 0) =
            2 * catalan (k + 1) := by
        have hsub :
            (Finset.univ.filter fun p : Fin (k + 2) ↦ ¬ (0 < p.val ∧ p.val < k + 1)) =
              {⟨0, Nat.succ_pos (k + 1)⟩, ⟨k + 1, Nat.lt_succ_self (k + 1)⟩} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          have hp := p.isLt
          omega
        rw [← Finset.sum_filter (p := fun p : Fin (k + 2) ↦ ¬ (0 < p.val ∧ p.val < k + 1)),
          hsub, Finset.sum_pair h0n]
        simp only [Nat.sub_zero, catalan_zero, one_mul, Nat.sub_self, mul_one]
        omega
      have hpair : ∀ p : Fin (k + 2),
          (if 0 < p.val ∧ p.val < k + 1 then catalan p.val * catalan (k + 1 - p.val) else 0) +
            (if ¬ (0 < p.val ∧ p.val < k + 1)
              then catalan p.val * catalan (k + 1 - p.val) else 0) =
          catalan p.val * catalan (k + 1 - p.val) := fun p ↦ by
        split_ifs <;> omega
      calc
        (∑ p : Fin (k + 2),
              if 0 < p.val ∧ p.val < k + 1 then catalan p.val * catalan (k + 1 - p.val) else 0) +
            2 * catalan (k + 1)
            = ∑ p : Fin (k + 2),
                ((if 0 < p.val ∧ p.val < k + 1
                  then catalan p.val * catalan (k + 1 - p.val) else 0) +
                (if ¬ (0 < p.val ∧ p.val < k + 1)
                  then catalan p.val * catalan (k + 1 - p.val) else 0)) := by
              rw [← hcompl, ← Finset.sum_add_distrib]
        _ = ∑ p : Fin (k + 2), catalan p.val * catalan (k + 1 - p.val) :=
              Finset.sum_congr rfl fun p _ ↦ hpair p
    rw [← catalan_succ (k + 1)] at hsplit
    exact Nat.eq_sub_of_add_eq hsplit

end InternalOneCount

section GluingIdentity

private lemma card_internal_cols (i : ℕ) :
    (Finset.univ.filter fun x : Fin i ↦ 0 < x.val ∧ x.val + 1 < i).card = i - 2 := by
  rcases i with _ | _ | k
  · simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    have hx := x.isLt
    omega
  · rw [show k + 1 + 1 - 2 = k from rfl]
    calc
      (Finset.univ.filter fun x : Fin (k + 2) ↦ 0 < x.val ∧ x.val + 1 < k + 2).card
          = (Finset.univ : Finset (Fin k)).card := by
            refine Finset.card_bij
              (fun x hx ↦ (⟨x.val - 1, by
                have := (Finset.mem_filter.mp hx).2
                omega⟩ : Fin k))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
              (fun t _ ↦ ⟨⟨t.val + 1, by have := t.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := t.isLt; dsimp; omega⟩,
                rfl⟩)
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            have hv := congrArg Fin.val h
            dsimp at hv
            exact Fin.ext (by omega)
      _ = k := by simp

private lemma sum_internal_zero_indicator (i : ℕ) (π : Perm (Fin i)) :
    (∑ x : Fin i,
      if 0 < x.val ∧ x.val + 1 < i then (if (π x).val = 0 then (1 : ℤ) else 0) else 0) =
      if hi : 1 ≤ i then
        if 0 < (π.symm ⟨0, hi⟩).val ∧ (π.symm ⟨0, hi⟩).val + 1 < i then 1 else 0
      else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp
  · have hi : 1 ≤ i := hi_pos
    rw [dite_eq_left hi, Fintype.sum_eq_single (π.symm ⟨0, hi⟩) fun x hx ↦ ?_]
    · simp
    · have hne : (π x).val ≠ 0 := by
        intro h0
        apply hx
        exact (π.eq_symm_apply).mpr (Fin.ext h0)
      simp [hne]

private lemma degCount_permCongr_finCongr {m n : ℕ} (h : m = n) (r : ℕ) (π : Perm (Fin m)) :
    degCount r (Equiv.permCongr (finCongr h) π) = degCount r π := by
  subst h
  have heq : Equiv.permCongr (finCongr rfl) π = π := by ext x; rfl
  rw [heq]

private noncomputable def splitGlueDeg4Col (i j : ℕ) (α : Perm (Fin i)) (β : Perm (Fin j))
    (x : Fin (i + 1 + j)) : ℤ :=
  if h : 0 < x.val ∧ x.val + 1 < i + 1 + j then
    (deg4TripleCount
      ((splitGlue α β ⟨x.val - 1, by omega⟩).val + 1)
      ((splitGlue α β x).val + 1)
      ((splitGlue α β ⟨x.val + 1, by omega⟩).val + 1) : ℤ)
  else 0

private lemma splitGlueDeg4Col_mid {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    splitGlueDeg4Col i j α β (Fin.castAdd j (Fin.last i)) = 0 := by
  dsimp only [splitGlueDeg4Col]
  split_ifs with h
  · have hval : (splitGlue α β (Fin.castAdd j (Fin.last i))).val = 0 :=
      val_splitGlue_eq α β rfl
    rw [hval, zero_add, deg4TripleCount_one_mid, Int.ofNat_zero]
  · rfl

private lemma splitGlueDeg4Col_left_term {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j))
    (x : Fin i) :
    splitGlueDeg4Col i j α β (Fin.castAdd j x.castSucc) =
      (if h : 0 < x.val ∧ x.val + 1 < i then
        (deg4TripleCount
          ((α ⟨x.val - 1, by omega⟩).val + 1)
          ((α x).val + 1)
          ((α ⟨x.val + 1, by omega⟩).val + 1) : ℤ) +
        ((j : ℤ) + 1) - (if (α x).val = 0 then (1 : ℤ) else 0)
      else 0) := by
  dsimp only [splitGlueDeg4Col]
  have hvalx : (Fin.castAdd j x.castSucc).val = x.val := rfl
  by_cases hx0 : x.val = 0
  · have hneg1 : ¬ (0 < (Fin.castAdd j x.castSucc).val ∧
        (Fin.castAdd j x.castSucc).val + 1 < i + 1 + j) := by omega
    have hneg2 : ¬ (0 < x.val ∧ x.val + 1 < i) := by omega
    rw [dite_eq_right hneg1, dite_eq_right hneg2]
  · by_cases hxi : x.val + 1 = i
    · have hneg2 : ¬ (0 < x.val ∧ x.val + 1 < i) := by omega
      rw [dite_eq_right hneg2]
      split_ifs with h1
      · have hright : (splitGlue α β ⟨(Fin.castAdd j x.castSucc).val + 1, by omega⟩).val = 0 :=
          val_splitGlue_eq α β (by dsimp; omega)
        rw [hright, zero_add, deg4TripleCount_one_right, Int.ofNat_zero]
      · rfl
    · have h1 : 0 < (Fin.castAdd j x.castSucc).val ∧
          (Fin.castAdd j x.castSucc).val + 1 < i + 1 + j := by
        have := x.isLt; omega
      have h2 : 0 < x.val ∧ x.val + 1 < i := by
        have := x.isLt; omega
      rw [dite_eq_left h1, dite_eq_left h2]
      have hl : (splitGlue α β ⟨(Fin.castAdd j x.castSucc).val - 1, by omega⟩).val =
          (α ⟨x.val - 1, by omega⟩).val + j + 1 :=
        val_splitGlue_lt α β (by dsimp; omega)
      have hm : (splitGlue α β (Fin.castAdd j x.castSucc)).val = (α x).val + j + 1 := by
        rw [val_splitGlue_lt α β (by dsimp; exact x.isLt)]
        rfl
      have hr : (splitGlue α β ⟨(Fin.castAdd j x.castSucc).val + 1, by omega⟩).val =
          (α ⟨x.val + 1, by omega⟩).val + j + 1 :=
        val_splitGlue_lt α β (by dsimp; omega)
      rw [hl, hm, hr]
      have hsh := deg4TripleCount_shift
        (a := (α ⟨x.val - 1, by omega⟩).val + 1)
        (b := (α x).val + 1)
        (c := (α ⟨x.val + 1, by omega⟩).val + 1)
        (t := j + 1) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
      have ha_eq : (α ⟨x.val - 1, by omega⟩).val + j + 1 + 1 =
          (α ⟨x.val - 1, by omega⟩).val + 1 + (j + 1) := by omega
      have hb_eq : (α x).val + j + 1 + 1 = (α x).val + 1 + (j + 1) := by omega
      have hc_eq : (α ⟨x.val + 1, by omega⟩).val + j + 1 + 1 =
          (α ⟨x.val + 1, by omega⟩).val + 1 + (j + 1) := by omega
      rw [ha_eq, hb_eq, hc_eq, hsh]
      split_ifs <;> omega

private lemma splitGlueDeg4Col_right_term {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j))
    (y : Fin j) :
    splitGlueDeg4Col i j α β (Fin.natAdd (i + 1) y) =
      (if h : 0 < y.val ∧ y.val + 1 < j then
        (deg4TripleCount
          ((β ⟨y.val - 1, by omega⟩).val + 1)
          ((β y).val + 1)
          ((β ⟨y.val + 1, by omega⟩).val + 1) : ℤ) +
        1 - (if (β y).val = 0 then (1 : ℤ) else 0)
      else 0) := by
  dsimp only [splitGlueDeg4Col]
  have hvaly : (Fin.natAdd (i + 1) y).val = i + 1 + y.val := Fin.val_natAdd (i + 1) y
  by_cases hy0 : y.val = 0
  · have hneg2 : ¬ (0 < y.val ∧ y.val + 1 < j) := by omega
    rw [dite_eq_right hneg2]
    split_ifs with h1
    · have hleft : (splitGlue α β ⟨(Fin.natAdd (i + 1) y).val - 1, by omega⟩).val = 0 :=
        val_splitGlue_eq α β (by dsimp; omega)
      rw [hleft, zero_add, deg4TripleCount_one_left, Int.ofNat_zero]
    · rfl
  · by_cases hyj : y.val + 1 = j
    · have hneg1 : ¬ (0 < (Fin.natAdd (i + 1) y).val ∧
          (Fin.natAdd (i + 1) y).val + 1 < i + 1 + j) := by dsimp; omega
      have hneg2 : ¬ (0 < y.val ∧ y.val + 1 < j) := by omega
      rw [dite_eq_right hneg1, dite_eq_right hneg2]
    · have h1 : 0 < (Fin.natAdd (i + 1) y).val ∧
          (Fin.natAdd (i + 1) y).val + 1 < i + 1 + j := by
        have := y.isLt; dsimp; omega
      have h2 : 0 < y.val ∧ y.val + 1 < j := by
        have := y.isLt; omega
      rw [dite_eq_left h1, dite_eq_left h2]
      have hl : (splitGlue α β ⟨(Fin.natAdd (i + 1) y).val - 1, by omega⟩).val =
          (β ⟨y.val - 1, by omega⟩).val + 1 := by
        rw [val_splitGlue_gt α β (by dsimp; omega)]
        exact congrArg (fun t ↦ (β t).val + 1) (Fin.ext (by simp only [Fin.val_natAdd]; omega))
      have hm : (splitGlue α β (Fin.natAdd (i + 1) y)).val = (β y).val + 1 := by
        rw [val_splitGlue_gt α β (by dsimp; omega)]
        exact congrArg (fun t ↦ (β t).val + 1) (Fin.ext (by simp only [Fin.val_natAdd]; omega))
      have hr : (splitGlue α β ⟨(Fin.natAdd (i + 1) y).val + 1, by omega⟩).val =
          (β ⟨y.val + 1, by omega⟩).val + 1 := by
        rw [val_splitGlue_gt α β (by dsimp; omega)]
        exact congrArg (fun t ↦ (β t).val + 1) (Fin.ext (by simp only [Fin.val_natAdd]; omega))
      rw [hl, hm, hr]
      have hsh := deg4TripleCount_shift
        (a := (β ⟨y.val - 1, by omega⟩).val + 1)
        (b := (β y).val + 1)
        (c := (β ⟨y.val + 1, by omega⟩).val + 1)
        (t := 1) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) le_rfl
      rw [hsh]
      split_ifs <;> omega

private lemma sum_splitGlueDeg4Col_left {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (∑ x : Fin i, splitGlueDeg4Col i j α β (Fin.castAdd j x.castSucc)) =
      (degCount 4 α : ℤ) + ((j : ℤ) + 1) * ((i - 2 : ℕ) : ℤ) -
        (if hi : 1 ≤ i then
          if 0 < (α.symm ⟨0, hi⟩).val ∧ (α.symm ⟨0, hi⟩).val + 1 < i then 1 else 0
        else 0) := by
  simp_rw [splitGlueDeg4Col_left_term]
  have hsplit : ∀ x : Fin i,
      (if h : 0 < x.val ∧ x.val + 1 < i then
        (deg4TripleCount
          ((α ⟨x.val - 1, by omega⟩).val + 1)
          ((α x).val + 1)
          ((α ⟨x.val + 1, by omega⟩).val + 1) : ℤ) +
        ((j : ℤ) + 1) - (if (α x).val = 0 then (1 : ℤ) else 0)
      else 0) =
      (if h : 0 < x.val ∧ x.val + 1 < i then
        (deg4TripleCount
          ((α ⟨x.val - 1, by omega⟩).val + 1)
          ((α x).val + 1)
          ((α ⟨x.val + 1, by omega⟩).val + 1) : ℤ)
      else 0) +
      (if 0 < x.val ∧ x.val + 1 < i then ((j : ℤ) + 1) else 0) -
      (if 0 < x.val ∧ x.val + 1 < i then (if (α x).val = 0 then (1 : ℤ) else 0) else 0) := by
    intro x
    split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hα_deg :
      (∑ x : Fin i,
        if h : 0 < x.val ∧ x.val + 1 < i then
          (deg4TripleCount
            ((α ⟨x.val - 1, by omega⟩).val + 1)
            ((α x).val + 1)
            ((α ⟨x.val + 1, by omega⟩).val + 1) : ℤ)
        else 0) = (degCount 4 α : ℤ) := by
    rw [degCount_four_eq_sum α]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hα_cnt :
      (∑ x : Fin i, if 0 < x.val ∧ x.val + 1 < i then ((j : ℤ) + 1) else 0) =
        ((j : ℤ) + 1) * ((i - 2 : ℕ) : ℤ) := by
    rw [← Finset.sum_filter (p := fun x : Fin i ↦ 0 < x.val ∧ x.val + 1 < i),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    exact_mod_cast card_internal_cols i
  rw [hα_deg, hα_cnt, sum_internal_zero_indicator]

private lemma sum_splitGlueDeg4Col_right {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (∑ y : Fin j, splitGlueDeg4Col i j α β (Fin.natAdd (i + 1) y)) =
      (degCount 4 β : ℤ) + ((j - 2 : ℕ) : ℤ) -
        (if hj : 1 ≤ j then
          if 0 < (β.symm ⟨0, hj⟩).val ∧ (β.symm ⟨0, hj⟩).val + 1 < j then 1 else 0
        else 0) := by
  simp_rw [splitGlueDeg4Col_right_term]
  have hsplit : ∀ y : Fin j,
      (if h : 0 < y.val ∧ y.val + 1 < j then
        (deg4TripleCount
          ((β ⟨y.val - 1, by omega⟩).val + 1)
          ((β y).val + 1)
          ((β ⟨y.val + 1, by omega⟩).val + 1) : ℤ) +
        1 - (if (β y).val = 0 then (1 : ℤ) else 0)
      else 0) =
      (if h : 0 < y.val ∧ y.val + 1 < j then
        (deg4TripleCount
          ((β ⟨y.val - 1, by omega⟩).val + 1)
          ((β y).val + 1)
          ((β ⟨y.val + 1, by omega⟩).val + 1) : ℤ)
      else 0) +
      (if 0 < y.val ∧ y.val + 1 < j then (1 : ℤ) else 0) -
      (if 0 < y.val ∧ y.val + 1 < j then (if (β y).val = 0 then (1 : ℤ) else 0) else 0) := by
    intro y
    split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hβ_deg :
      (∑ y : Fin j,
        if h : 0 < y.val ∧ y.val + 1 < j then
          (deg4TripleCount
            ((β ⟨y.val - 1, by omega⟩).val + 1)
            ((β y).val + 1)
            ((β ⟨y.val + 1, by omega⟩).val + 1) : ℤ)
        else 0) = (degCount 4 β : ℤ) := by
    rw [degCount_four_eq_sum β]
    push_cast
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  have hβ_cnt :
      (∑ y : Fin j, if 0 < y.val ∧ y.val + 1 < j then (1 : ℤ) else 0) = ((j - 2 : ℕ) : ℤ) := by
    rw [← Finset.sum_filter (p := fun y : Fin j ↦ 0 < y.val ∧ y.val + 1 < j),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_internal_cols j
  rw [hβ_deg, hβ_cnt, sum_internal_zero_indicator]

/-- Gluing identity for degree-`4` vertex counts under `Equiv.Perm.splitGlue`. -/
theorem degCount_four_splitGlue {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (degCount 4 (splitGlue α β) : ℤ) =
      (degCount 4 α : ℤ) + (degCount 4 β : ℤ) + ((j : ℤ) + 1) * ((i - 2 : ℕ) : ℤ) +
        ((j - 2 : ℕ) : ℤ) -
        (if hi : 1 ≤ i then
          if 0 < (α.symm ⟨0, hi⟩).val ∧ (α.symm ⟨0, hi⟩).val + 1 < i then 1 else 0
        else 0) -
        (if hj : 1 ≤ j then
          if 0 < (β.symm ⟨0, hj⟩).val ∧ (β.symm ⟨0, hj⟩).val + 1 < j then 1 else 0
        else 0) := by
  rw [degCount_four_eq_sum (splitGlue α β)]
  have hcast :
      ((∑ x : Fin (i + 1 + j),
          if h : 0 < x.val ∧ x.val + 1 < i + 1 + j then
            deg4TripleCount
              ((splitGlue α β ⟨x.val - 1, by omega⟩).val + 1)
              ((splitGlue α β x).val + 1)
              ((splitGlue α β ⟨x.val + 1, by omega⟩).val + 1)
          else 0 : ℕ) : ℤ) =
        ∑ x : Fin (i + 1 + j), splitGlueDeg4Col i j α β x := by
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [splitGlueDeg4Col]
    split_ifs <;> rfl
  rw [hcast, Fin.sum_univ_add (a := i + 1) (b := j), Fin.sum_univ_castSucc,
    sum_splitGlueDeg4Col_left, splitGlueDeg4Col_mid, sum_splitGlueDeg4Col_right]
  ring

/-- Gluing identity for degree-`4` vertex counts under `Equiv.Perm.splitGlueCast`. -/
theorem degCount_four_splitGlueCast {n i j : ℕ} (hij : i + j = n)
    (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (degCount 4 (splitGlueCast hij α β) : ℤ) =
      (degCount 4 α : ℤ) + (degCount 4 β : ℤ) + ((j : ℤ) + 1) * ((i - 2 : ℕ) : ℤ) +
        ((j - 2 : ℕ) : ℤ) -
        (if hi : 1 ≤ i then
          if 0 < (α.symm ⟨0, hi⟩).val ∧ (α.symm ⟨0, hi⟩).val + 1 < i then 1 else 0
        else 0) -
        (if hj : 1 ≤ j then
          if 0 < (β.symm ⟨0, hj⟩).val ∧ (β.symm ⟨0, hj⟩).val + 1 < j then 1 else 0
        else 0) := by
  rw [splitGlueCast_def, degCount_permCongr_finCongr, degCount_four_splitGlue]

end GluingIdentity

section GeneratingFunctions

open scoped PowerSeries
open PowerSeries (X)

/-- Ordinary generating function `∑_{n ≥ 0} Q_4(n) x^n` of the total number of degree-`4`
vertices over `213`-avoiding permutations. -/
noncomputable def deg4Series : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (∑ π ∈ avoidsFinset n PatternPerm.perm213, degCount 4 π : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.deg4Series`. -/
theorem deg4Series_def :
    deg4Series =
      PowerSeries.mk fun n ↦ (∑ π ∈ avoidsFinset n PatternPerm.perm213, degCount 4 π : ℚ) := rfl

/-- Coefficient extraction for `Papers.arxiv_2601_18173.deg4Series`. -/
@[simp] theorem coeff_deg4Series (n : ℕ) :
    PowerSeries.coeff n deg4Series =
      (∑ π ∈ avoidsFinset n PatternPerm.perm213, degCount 4 π : ℚ) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `A(x) = ∑_{m ≥ 0} (m - 2)_+ C_m x^m`. -/
noncomputable def deg4ExcessSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ ((m - 2 : ℕ) : ℚ) * catalan m

/-- Definitional unfolding of `Papers.arxiv_2601_18173.deg4ExcessSeries`. -/
theorem deg4ExcessSeries_def :
    deg4ExcessSeries = PowerSeries.mk fun m ↦ ((m - 2 : ℕ) : ℚ) * catalan m := rfl

/-- Coefficient extraction for `Papers.arxiv_2601_18173.deg4ExcessSeries`. -/
@[simp] theorem coeff_deg4ExcessSeries (m : ℕ) :
    PowerSeries.coeff m deg4ExcessSeries = ((m - 2 : ℕ) : ℚ) * catalan m :=
  PowerSeries.coeff_mk m _

/-- Ordinary generating function `J(x) = ∑_{m ≥ 0} J_m x^m` of the internal-minimum count over
`213`-avoiding permutations. -/
noncomputable def internalOneSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ (internalOneCount m : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.internalOneSeries`. -/
theorem internalOneSeries_def :
    internalOneSeries = PowerSeries.mk fun m ↦ (internalOneCount m : ℚ) := rfl

/-- Coefficient extraction for `Papers.arxiv_2601_18173.internalOneSeries`. -/
@[simp] theorem coeff_internalOneSeries (m : ℕ) :
    PowerSeries.coeff m internalOneSeries = (internalOneCount m : ℚ) :=
  PowerSeries.coeff_mk m _

private noncomputable def catalanSeriesQ : ℚ⟦X⟧ :=
  PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)

private noncomputable def sqrtOneSubFourX : ℚ⟦X⟧ :=
  PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧)

private lemma coeff_catalanSeriesQ (m : ℕ) :
    PowerSeries.coeff m catalanSeriesQ = (catalan m : ℚ) := by
  simp [catalanSeriesQ]

private lemma constantCoeff_catalanSeriesQ :
    PowerSeries.constantCoeff catalanSeriesQ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_catalanSeriesQ, catalan_zero,
    Nat.cast_one]

private lemma sqrtOneSubFourX_sq : sqrtOneSubFourX ^ 2 = 1 - 4 * X :=
  PowerSeries.posSqrt_sq (by simp)

private lemma sqrtOneSubFourX_eq : sqrtOneSubFourX = 1 - 2 * X * catalanSeriesQ :=
  PowerSeries.posSqrt_one_sub_four_mul_X

private lemma two_mul_X_mul_catalanSeriesQ : 2 * X * catalanSeriesQ = 1 - sqrtOneSubFourX := by
  rw [sqrtOneSubFourX_eq]
  ring

private lemma constantCoeff_sqrtOneSubFourX : PowerSeries.constantCoeff sqrtOneSubFourX = 1 :=
  PowerSeries.constantCoeff_posSqrt _

private lemma sqrtOneSubFourX_mul_inv : sqrtOneSubFourX * sqrtOneSubFourX⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel sqrtOneSubFourX (by simp [constantCoeff_sqrtOneSubFourX])

private lemma derivative_one_sub_four_X :
    PowerSeries.derivative (1 - 4 * X : ℚ⟦X⟧) = -4 := by
  rw [map_sub, PowerSeries.derivative_one, show (4 : ℚ⟦X⟧) = PowerSeries.C 4 from rfl,
    Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul,
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_sub]

private lemma derivative_X_mul_catalanSeriesQ :
    PowerSeries.derivative (X * catalanSeriesQ) = sqrtOneSubFourX⁻¹ := by
  have h1 : 2 * PowerSeries.derivative (X * catalanSeriesQ) =
      -PowerSeries.derivative sqrtOneSubFourX := by
    have h := congrArg PowerSeries.derivative two_mul_X_mul_catalanSeriesQ
    have h2 : PowerSeries.derivative (2 * X * catalanSeriesQ) =
        2 * PowerSeries.derivative (X * catalanSeriesQ) := by
      rw [mul_assoc, show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, Derivation.leibniz,
        PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [h2, map_sub, PowerSeries.derivative_one, zero_sub] at h
    exact h
  have h2 : 2 * sqrtOneSubFourX * PowerSeries.derivative sqrtOneSubFourX = -4 := by
    rw [show sqrtOneSubFourX = PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧) from rfl,
      PowerSeries.derivative_posSqrt (by simp), derivative_one_sub_four_X]
  have h4 : 4 * (sqrtOneSubFourX * PowerSeries.derivative (X * catalanSeriesQ)) = 4 := by
    calc
      4 * (sqrtOneSubFourX * PowerSeries.derivative (X * catalanSeriesQ))
          = 2 * sqrtOneSubFourX * (2 * PowerSeries.derivative (X * catalanSeriesQ)) := by ring
      _ = 2 * sqrtOneSubFourX * (-PowerSeries.derivative sqrtOneSubFourX) := by rw [h1]
      _ = -(2 * sqrtOneSubFourX * PowerSeries.derivative sqrtOneSubFourX) := by ring
      _ = 4 := by rw [h2]; ring
  have h4ne : (4 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat] at hc
    norm_num at hc
  have hunit : PowerSeries.derivative (X * catalanSeriesQ) * sqrtOneSubFourX = 1 := by
    rw [mul_comm]
    exact mul_left_cancel₀ h4ne (by rw [h4, mul_one])
  exact ((PowerSeries.inv_eq_iff_mul_eq_one
    (by simp [constantCoeff_sqrtOneSubFourX])).mpr hunit).symm

/-- Catalan-derivative representation `A(x) = x C'(x) - 2 C(x) + 2 + x` for
`Papers.arxiv_2601_18173.deg4ExcessSeries`. -/
theorem deg4ExcessSeries_eq :
    deg4ExcessSeries =
      X * PowerSeries.derivative (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) -
        2 * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) + 2 + X := by
  change deg4ExcessSeries = X * PowerSeries.derivative catalanSeriesQ - 2 * catalanSeriesQ + 2 + X
  ext m
  rcases m with _ | _ | k
  · simp [constantCoeff_catalanSeriesQ]
  · have h2 : PowerSeries.coeff 1 (2 : ℚ⟦X⟧) = 0 := by
      rw [show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) from rfl,
        PowerSeries.coeff_C_of_ne_zero (by omega)]
    simp [PowerSeries.coeff_derivative, coeff_catalanSeriesQ, h2]
    norm_num
  · simp only [coeff_deg4ExcessSeries, map_add, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_ofNat_mul, coeff_catalanSeriesQ]
    have h2 : PowerSeries.coeff (k + 2) (2 : ℚ⟦X⟧) = 0 := by
      rw [show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) from rfl,
        PowerSeries.coeff_C_of_ne_zero (by omega)]
    have hX : PowerSeries.coeff (k + 2) (X : ℚ⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
    rw [h2, hX]
    push_cast
    ring

/-- Catalan representation `J(x) = (1 - 2x) C(x) + x - 1` for
`Papers.arxiv_2601_18173.internalOneSeries`. -/
theorem internalOneSeries_eq :
    internalOneSeries =
      (1 - 2 * X) * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) + X - 1 := by
  change internalOneSeries = (1 - 2 * X) * catalanSeriesQ + X - 1
  ext m
  rw [coeff_internalOneSeries, internalOneCount_eq]
  rcases m with _ | _ | k
  · simp [constantCoeff_catalanSeriesQ]
  · simp [sub_mul, PowerSeries.coeff_one, coeff_catalanSeriesQ, mul_assoc]
    norm_num
  · rw [ite_eq_left (by omega)]
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub, Nat.cast_sub (by simpa using two_mul_catalan_le_catalan (by omega : 2 ≤ k + 2))]
    simp only [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_X, PowerSeries.coeff_one,
      coeff_catalanSeriesQ]
    rw [mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
      coeff_catalanSeriesQ, ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast
    ring

private lemma coeff_deg4Series_zero : PowerSeries.coeff 0 deg4Series = 0 := by
  rw [coeff_deg4Series, avoidsFinset_zero, Finset.sum_singleton, degCount_four_eq_sum]
  simp

private lemma coeff_succ_derivative_X_mul_catalanSeriesQ (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.derivative (X * catalanSeriesQ)) =
      ((j : ℚ) + 1) * (catalan j : ℚ) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, coeff_catalanSeriesQ]
  ring

private lemma sum_internalOne_indicator_rat (i : ℕ) :
    (∑ α ∈ avoidsFinset i PatternPerm.perm213,
      (if hi : 1 ≤ i then
        if 0 < (α.symm ⟨0, hi⟩).val ∧ (α.symm ⟨0, hi⟩).val + 1 < i then (1 : ℚ) else 0
      else 0)) = (internalOneCount i : ℚ) := by
  rw [internalOneCount_def]
  split_ifs with hi
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs <;> simp
  · simp

private lemma sum_degCount_four_splitGlueCast_eq (n : ℕ) (k : Fin (n + 1)) :
    (∑ α ∈ avoidsFinset k.val PatternPerm.perm213,
      ∑ β ∈ avoidsFinset (n - k.val) PatternPerm.perm213,
        ((degCount 4
          (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β) : ℤ) : ℚ)) =
      (catalan (n - k.val) : ℚ) * PowerSeries.coeff k.val deg4Series +
        (catalan k.val : ℚ) * PowerSeries.coeff (n - k.val) deg4Series +
        PowerSeries.coeff k.val deg4ExcessSeries *
          PowerSeries.coeff (n - k.val) (PowerSeries.derivative (X * catalanSeriesQ)) +
        (catalan k.val : ℚ) * PowerSeries.coeff (n - k.val) deg4ExcessSeries -
        (catalan (n - k.val) : ℚ) * PowerSeries.coeff k.val internalOneSeries -
        (catalan k.val : ℚ) * PowerSeries.coeff (n - k.val) internalOneSeries := by
  have hglue : ∀ (α : Perm (Fin k.val)) (β : Perm (Fin (n - k.val))),
      ((degCount 4
        (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β) : ℤ) : ℚ) =
        (degCount 4 α : ℚ) + (degCount 4 β : ℚ) +
          (((n - k.val : ℕ) : ℚ) + 1) * (((k.val - 2 : ℕ) : ℚ)) +
          (((n - k.val - 2 : ℕ) : ℚ)) -
          (if hk : 1 ≤ k.val then
            if 0 < (α.symm ⟨0, hk⟩).val ∧ (α.symm ⟨0, hk⟩).val + 1 < k.val then 1 else 0
          else 0) -
          (if hj : 1 ≤ n - k.val then
            if 0 < (β.symm ⟨0, hj⟩).val ∧ (β.symm ⟨0, hj⟩).val + 1 < n - k.val
            then 1 else 0
          else 0) := by
    intro α β
    rw [degCount_four_splitGlueCast]
    push_cast
    have h1 :
        ((if hk : 1 ≤ k.val then
            if 0 < (α.symm ⟨0, hk⟩).val ∧ (α.symm ⟨0, hk⟩).val + 1 < k.val
            then (1 : ℤ) else 0
          else 0 : ℤ) : ℚ) =
          if hk : 1 ≤ k.val then
            if 0 < (α.symm ⟨0, hk⟩).val ∧ (α.symm ⟨0, hk⟩).val + 1 < k.val then 1 else 0
          else 0 := by split_ifs <;> norm_num
    have h2 :
        ((if hj : 1 ≤ n - k.val then
            if 0 < (β.symm ⟨0, hj⟩).val ∧ (β.symm ⟨0, hj⟩).val + 1 < n - k.val
            then (1 : ℤ) else 0
          else 0 : ℤ) : ℚ) =
          if hj : 1 ≤ n - k.val then
            if 0 < (β.symm ⟨0, hj⟩).val ∧ (β.symm ⟨0, hj⟩).val + 1 < n - k.val then 1 else 0
          else 0 := by split_ifs <;> norm_num
    rw [h1, h2]
  simp_rw [hglue, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, card_avoidsFinset_perm213]
  simp_rw [← Finset.mul_sum, sum_internalOne_indicator_rat]
  rw [← coeff_deg4Series k.val, ← coeff_deg4Series (n - k.val),
    ← coeff_internalOneSeries k.val, ← coeff_internalOneSeries (n - k.val),
    coeff_deg4ExcessSeries, coeff_deg4ExcessSeries,
    coeff_succ_derivative_X_mul_catalanSeriesQ]
  ring

/-- Functional equation satisfied by `Papers.arxiv_2601_18173.deg4Series`:
`(1 - 2x C(x)) Q_4(x) = x A(x) (C(x) + (x C(x))') - 2x C(x) J(x)`. -/
theorem deg4Series_functional_eq :
    (1 - 2 * X * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) * deg4Series =
      X * deg4ExcessSeries *
          (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) +
            PowerSeries.derivative (X * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ))) -
        2 * X * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) * internalOneSeries := by
  change (1 - 2 * X * catalanSeriesQ) * deg4Series =
    X * deg4ExcessSeries * (catalanSeriesQ + PowerSeries.derivative (X * catalanSeriesQ)) -
      2 * X * catalanSeriesQ * internalOneSeries
  ext n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, map_one, map_ofNat,
      PowerSeries.constantCoeff_X, mul_zero, zero_mul, sub_zero, one_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_deg4Series_zero]
  | succ n =>
    have hsplit_lhs :
        PowerSeries.coeff (n + 1) ((1 - 2 * X * catalanSeriesQ) * deg4Series) =
          PowerSeries.coeff (n + 1) deg4Series -
            2 * PowerSeries.coeff n (catalanSeriesQ * deg4Series) := by
      rw [sub_mul, one_mul, map_sub, mul_assoc (2 * X), mul_assoc 2, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_succ_X_mul]
    have hsplit_rhs :
        PowerSeries.coeff (n + 1)
            (X * deg4ExcessSeries * (catalanSeriesQ + PowerSeries.derivative (X * catalanSeriesQ)) -
              2 * X * catalanSeriesQ * internalOneSeries) =
          PowerSeries.coeff n
              (deg4ExcessSeries * (catalanSeriesQ + PowerSeries.derivative (X * catalanSeriesQ))) -
            2 * PowerSeries.coeff n (catalanSeriesQ * internalOneSeries) := by
      rw [map_sub, mul_assoc X, PowerSeries.coeff_succ_X_mul, mul_assoc (2 * X), mul_assoc 2,
        PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul]
    rw [hsplit_lhs, hsplit_rhs]
    have hdecomp :
        PowerSeries.coeff (n + 1) deg4Series =
          ∑ k : Fin (n + 1),
            ∑ α ∈ avoidsFinset k.val PatternPerm.perm213,
              ∑ β ∈ avoidsFinset (n - k.val) PatternPerm.perm213,
                ((degCount 4
                  (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β) : ℤ) : ℚ) := by
      rw [coeff_deg4Series, sum_avoidsFinset_perm213_succ n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [Int.cast_natCast]
    rw [hdecomp]
    simp_rw [sum_degCount_four_splitGlueCast_eq]
    have hanti : ∀ (f : ℕ → ℕ → ℚ),
        (∑ k : Fin (n + 1), f k.val (n - k.val)) =
          ∑ ij ∈ Finset.antidiagonal n, f ij.1 ij.2 := by
      intro f
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Fin.sum_univ_eq_sum_range (fun k ↦ f k (n - k))]
    have hswap : ∀ (f g : ℚ⟦X⟧),
        (∑ ij ∈ Finset.antidiagonal n,
          PowerSeries.coeff ij.2 f * PowerSeries.coeff ij.1 g) =
          PowerSeries.coeff n (f * g) := by
      intro f g
      rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
      rfl
    have hdirect : ∀ (f g : ℚ⟦X⟧),
        (∑ ij ∈ Finset.antidiagonal n,
          PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g) =
          PowerSeries.coeff n (f * g) := fun f g ↦ (PowerSeries.coeff_mul n f g).symm
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 :
        (∑ k : Fin (n + 1),
          (catalan (n - k.val) : ℚ) * PowerSeries.coeff k.val deg4Series) =
          PowerSeries.coeff n (catalanSeriesQ * deg4Series) := by
      rw [hanti (fun i j ↦ (catalan j : ℚ) * PowerSeries.coeff i deg4Series)]
      simp_rw [← coeff_catalanSeriesQ]
      exact hswap catalanSeriesQ deg4Series
    have hs2 :
        (∑ k : Fin (n + 1),
          (catalan k.val : ℚ) * PowerSeries.coeff (n - k.val) deg4Series) =
          PowerSeries.coeff n (catalanSeriesQ * deg4Series) := by
      rw [hanti (fun i j ↦ (catalan i : ℚ) * PowerSeries.coeff j deg4Series)]
      simp_rw [← coeff_catalanSeriesQ]
      exact hdirect catalanSeriesQ deg4Series
    have hs3 :
        (∑ k : Fin (n + 1),
          PowerSeries.coeff k.val deg4ExcessSeries *
            PowerSeries.coeff (n - k.val) (PowerSeries.derivative (X * catalanSeriesQ))) =
          PowerSeries.coeff n (deg4ExcessSeries * PowerSeries.derivative (X * catalanSeriesQ)) := by
      rw [hanti (fun i j ↦ PowerSeries.coeff i deg4ExcessSeries *
        PowerSeries.coeff j (PowerSeries.derivative (X * catalanSeriesQ)))]
      exact hdirect _ _
    have hs3b :
        (∑ k : Fin (n + 1),
          (catalan k.val : ℚ) * PowerSeries.coeff (n - k.val) deg4ExcessSeries) =
          PowerSeries.coeff n (deg4ExcessSeries * catalanSeriesQ) := by
      rw [hanti (fun i j ↦ (catalan i : ℚ) * PowerSeries.coeff j deg4ExcessSeries)]
      simp_rw [← coeff_catalanSeriesQ]
      rw [hdirect catalanSeriesQ deg4ExcessSeries, mul_comm]
    have hs4 :
        (∑ k : Fin (n + 1),
          (catalan (n - k.val) : ℚ) * PowerSeries.coeff k.val internalOneSeries) =
          PowerSeries.coeff n (catalanSeriesQ * internalOneSeries) := by
      rw [hanti (fun i j ↦ (catalan j : ℚ) * PowerSeries.coeff i internalOneSeries)]
      simp_rw [← coeff_catalanSeriesQ]
      exact hswap catalanSeriesQ internalOneSeries
    have hs5 :
        (∑ k : Fin (n + 1),
          (catalan k.val : ℚ) * PowerSeries.coeff (n - k.val) internalOneSeries) =
          PowerSeries.coeff n (catalanSeriesQ * internalOneSeries) := by
      rw [hanti (fun i j ↦ (catalan i : ℚ) * PowerSeries.coeff j internalOneSeries)]
      simp_rw [← coeff_catalanSeriesQ]
      exact hdirect catalanSeriesQ internalOneSeries
    rw [hs1, hs2, hs3, hs3b, hs4, hs5, mul_add, map_add]
    ring

/-- Cleared-denominator closed algebraic relation for `Papers.arxiv_2601_18173.deg4Series`:
`2x (1 - 4x)^2 Q_4(x) = (8x^4 - 150x^3 + 157x^2 - 50x + 5) +`
`(36x^3 - 87x^2 + 40x - 5) √(1 - 4x)`. -/
theorem deg4Series_closed_mul :
    2 * X * (1 - 4 * X) ^ 2 * deg4Series =
      (8 * X ^ 4 - 150 * X ^ 3 + 157 * X ^ 2 - 50 * X + 5) +
        (36 * X ^ 3 - 87 * X ^ 2 + 40 * X - 5) * PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧) := by
  have hfe := deg4Series_functional_eq
  change (1 - 2 * X * catalanSeriesQ) * deg4Series =
    X * deg4ExcessSeries * (catalanSeriesQ + PowerSeries.derivative (X * catalanSeriesQ)) -
      2 * X * catalanSeriesQ * internalOneSeries at hfe
  rw [← sqrtOneSubFourX_eq] at hfe
  have hS2 : sqrtOneSubFourX ^ 2 = 1 - 4 * X := sqrtOneSubFourX_sq
  have hC : 2 * X * catalanSeriesQ = 1 - sqrtOneSubFourX := two_mul_X_mul_catalanSeriesQ
  have hdXC : sqrtOneSubFourX * PowerSeries.derivative (X * catalanSeriesQ) = 1 := by
    rw [derivative_X_mul_catalanSeriesQ, sqrtOneSubFourX_mul_inv]
  have hd_rel : X * PowerSeries.derivative catalanSeriesQ =
      PowerSeries.derivative (X * catalanSeriesQ) - catalanSeriesQ := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
    ring
  have hA : deg4ExcessSeries =
      X * PowerSeries.derivative catalanSeriesQ - 2 * catalanSeriesQ + 2 + X :=
    deg4ExcessSeries_eq
  have hJ : internalOneSeries = (1 - 2 * X) * catalanSeriesQ + X - 1 := internalOneSeries_eq
  have h2XA : 2 * X * sqrtOneSubFourX * deg4ExcessSeries =
      (3 - 10 * X) + (2 * X ^ 2 + 4 * X - 3) * sqrtOneSubFourX := by
    linear_combination
      2 * X * sqrtOneSubFourX * (hA + hd_rel) + 2 * X * hdXC -
        3 * sqrtOneSubFourX * hC + 3 * hS2
  have h2Xsum : 2 * X * sqrtOneSubFourX *
      (catalanSeriesQ + PowerSeries.derivative (X * catalanSeriesQ)) =
      (6 * X - 1) + sqrtOneSubFourX := by
    linear_combination sqrtOneSubFourX * hC + 2 * X * hdXC - hS2
  have h2XJ : 2 * X * internalOneSeries =
      (1 - 4 * X + 2 * X ^ 2) - (1 - 2 * X) * sqrtOneSubFourX := by
    linear_combination 2 * X * hJ + (1 - 2 * X) * hC
  have hS3 : sqrtOneSubFourX ^ 3 = sqrtOneSubFourX * (1 - 4 * X) := by
    rw [pow_succ', hS2]
  have hS4 : sqrtOneSubFourX ^ 4 = (1 - 4 * X) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hS2]
  have hS5 : sqrtOneSubFourX ^ 5 = sqrtOneSubFourX * (1 - 4 * X) ^ 2 := by
    rw [pow_succ', hS4]
  have h4 :
      4 * X * (1 - 4 * X) ^ 2 * deg4Series =
        2 * ((8 * X ^ 4 - 150 * X ^ 3 + 157 * X ^ 2 - 50 * X + 5) +
          (36 * X ^ 3 - 87 * X ^ 2 + 40 * X - 5) * sqrtOneSubFourX) := by
    have hmul : 4 * X * sqrtOneSubFourX ^ 3 * (sqrtOneSubFourX * deg4Series) =
        sqrtOneSubFourX * (2 * X * sqrtOneSubFourX * deg4ExcessSeries) *
          (2 * X * sqrtOneSubFourX *
            (catalanSeriesQ + PowerSeries.derivative (X * catalanSeriesQ))) -
          2 * sqrtOneSubFourX ^ 3 * (2 * X * catalanSeriesQ) * (2 * X * internalOneSeries) := by
      linear_combination 4 * X * sqrtOneSubFourX ^ 3 * hfe
    rw [h2XA, h2Xsum, h2XJ, hC] at hmul
    calc
      4 * X * (1 - 4 * X) ^ 2 * deg4Series
          = 4 * X * sqrtOneSubFourX ^ 3 * (sqrtOneSubFourX * deg4Series) := by
            rw [← hS4]
            ring
      _ = sqrtOneSubFourX * (3 - 10 * X + (2 * X ^ 2 + 4 * X - 3) * sqrtOneSubFourX) *
            (6 * X - 1 + sqrtOneSubFourX) -
          2 * sqrtOneSubFourX ^ 3 * (1 - sqrtOneSubFourX) *
            (1 - 4 * X + 2 * X ^ 2 - (1 - 2 * X) * sqrtOneSubFourX) := hmul
      _ = 2 * ((8 * X ^ 4 - 150 * X ^ 3 + 157 * X ^ 2 - 50 * X + 5) +
            (36 * X ^ 3 - 87 * X ^ 2 + 40 * X - 5) * sqrtOneSubFourX) := by
          ring_nf
          simp only [hS5, hS4, hS3, hS2]
          ring
  have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat] at hc
    norm_num at hc
  apply mul_left_cancel₀ h2ne
  calc
    2 * (2 * X * (1 - 4 * X) ^ 2 * deg4Series) = 4 * X * (1 - 4 * X) ^ 2 * deg4Series := by ring
    _ = 2 * ((8 * X ^ 4 - 150 * X ^ 3 + 157 * X ^ 2 - 50 * X + 5) +
          (36 * X ^ 3 - 87 * X ^ 2 + 40 * X - 5) * sqrtOneSubFourX) := h4

/-- Partial-fraction decomposition of `Papers.arxiv_2601_18173.deg4Series` in terms of `C(x)`,
`x`, and negative powers of `S(x) = √(1 - 4x)`. -/
theorem deg4Series_partial_fractions :
    deg4Series =
      X * (PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧))⁻¹ ^ 3 -
        (9 / 8 : ℚ) • (PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧))⁻¹ +
        5 • PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) -
        (9 / 4 : ℚ) • (X * PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)) -
        (7 / 16 : ℚ) • (PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧))⁻¹ ^ 2 -
        PowerSeries.C (55 / 16 : ℚ) +
        (1 / 4 : ℚ) • X := by
  let R : ℚ⟦X⟧ :=
    X * sqrtOneSubFourX⁻¹ ^ 3 - (9 / 8 : ℚ) • sqrtOneSubFourX⁻¹ + 5 • catalanSeriesQ -
      (9 / 4 : ℚ) • (X * catalanSeriesQ) - (7 / 16 : ℚ) • sqrtOneSubFourX⁻¹ ^ 2 -
      PowerSeries.C (55 / 16 : ℚ) + (1 / 4 : ℚ) • X
  change deg4Series = R
  have hS2 : sqrtOneSubFourX ^ 2 = 1 - 4 * X := sqrtOneSubFourX_sq
  have hSinv : sqrtOneSubFourX * sqrtOneSubFourX⁻¹ = 1 := sqrtOneSubFourX_mul_inv
  have hC : 2 * X * catalanSeriesQ = 1 - sqrtOneSubFourX := two_mul_X_mul_catalanSeriesQ
  have h16_98 : (16 : ℚ⟦X⟧) * PowerSeries.C (9 / 8 : ℚ) = 18 := by
    rw [show (16 : ℚ⟦X⟧) = PowerSeries.C (16 : ℚ) from rfl, ← map_mul]
    norm_num
    rfl
  have h16_94 : (16 : ℚ⟦X⟧) * PowerSeries.C (9 / 4 : ℚ) = 36 := by
    rw [show (16 : ℚ⟦X⟧) = PowerSeries.C (16 : ℚ) from rfl, ← map_mul]
    norm_num
    rfl
  have h16_716 : (16 : ℚ⟦X⟧) * PowerSeries.C (7 / 16 : ℚ) = 7 := by
    rw [show (16 : ℚ⟦X⟧) = PowerSeries.C (16 : ℚ) from rfl, ← map_mul]
    norm_num
    rfl
  have h16_5516 : (16 : ℚ⟦X⟧) * PowerSeries.C (55 / 16 : ℚ) = 55 := by
    rw [show (16 : ℚ⟦X⟧) = PowerSeries.C (16 : ℚ) from rfl, ← map_mul]
    norm_num
    rfl
  have h16_14 : (16 : ℚ⟦X⟧) * PowerSeries.C (1 / 4 : ℚ) = 4 := by
    rw [show (16 : ℚ⟦X⟧) = PowerSeries.C (16 : ℚ) from rfl, ← map_mul]
    norm_num
    rfl
  have h16R :
      (16 : ℚ⟦X⟧) * R =
        16 * X * sqrtOneSubFourX⁻¹ ^ 3 - 18 * sqrtOneSubFourX⁻¹ + 80 * catalanSeriesQ -
          36 * (X * catalanSeriesQ) - 7 * sqrtOneSubFourX⁻¹ ^ 2 - 55 + 4 * X := by
    dsimp only [R]
    simp only [PowerSeries.smul_eq_C_mul]
    linear_combination
      -sqrtOneSubFourX⁻¹ * h16_98 - (X * catalanSeriesQ) * h16_94 -
        sqrtOneSubFourX⁻¹ ^ 2 * h16_716 - h16_5516 + X * h16_14
  have hS3 : sqrtOneSubFourX ^ 3 = sqrtOneSubFourX * (1 - 4 * X) := by
    rw [pow_succ', hS2]
  have hS4 : sqrtOneSubFourX ^ 4 = (1 - 4 * X) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hS2]
  have hS5 : sqrtOneSubFourX ^ 5 = sqrtOneSubFourX * (1 - 4 * X) ^ 2 := by
    rw [pow_succ', hS4]
  have hSinv2 : sqrtOneSubFourX ^ 2 * sqrtOneSubFourX⁻¹ ^ 2 = 1 := by
    calc
      sqrtOneSubFourX ^ 2 * sqrtOneSubFourX⁻¹ ^ 2
          = (sqrtOneSubFourX * sqrtOneSubFourX⁻¹) ^ 2 := by ring
      _ = 1 := by rw [hSinv, one_pow]
  have hSinv3 : sqrtOneSubFourX ^ 3 * sqrtOneSubFourX⁻¹ ^ 3 = 1 := by
    calc
      sqrtOneSubFourX ^ 3 * sqrtOneSubFourX⁻¹ ^ 3
          = (sqrtOneSubFourX * sqrtOneSubFourX⁻¹) ^ 3 := by ring
      _ = 1 := by rw [hSinv, one_pow]
  have h16R_mul :
      (16 : ℚ⟦X⟧) * (2 * X * (1 - 4 * X) ^ 2 * R) =
        16 * ((8 * X ^ 4 - 150 * X ^ 3 + 157 * X ^ 2 - 50 * X + 5) +
          (36 * X ^ 3 - 87 * X ^ 2 + 40 * X - 5) * sqrtOneSubFourX) := by
    calc
      (16 : ℚ⟦X⟧) * (2 * X * (1 - 4 * X) ^ 2 * R)
          = 2 * X * (1 - 4 * X) ^ 2 * (16 * R) := by ring
      _ = 2 * X * (1 - 4 * X) ^ 2 *
            (16 * X * sqrtOneSubFourX⁻¹ ^ 3 - 18 * sqrtOneSubFourX⁻¹ + 80 * catalanSeriesQ -
              36 * (X * catalanSeriesQ) - 7 * sqrtOneSubFourX⁻¹ ^ 2 - 55 + 4 * X) := by
            rw [h16R]
      _ = 32 * X ^ 2 * sqrtOneSubFourX * (sqrtOneSubFourX ^ 3 * sqrtOneSubFourX⁻¹ ^ 3) -
            36 * X * sqrtOneSubFourX ^ 3 * (sqrtOneSubFourX * sqrtOneSubFourX⁻¹) +
            (80 - 36 * X) * (1 - 4 * X) ^ 2 * (2 * X * catalanSeriesQ) -
            14 * X * sqrtOneSubFourX ^ 2 * (sqrtOneSubFourX ^ 2 * sqrtOneSubFourX⁻¹ ^ 2) +
            (8 * X ^ 2 - 110 * X) * (1 - 4 * X) ^ 2 := by
            rw [← hS4]
            ring
      _ = 32 * X ^ 2 * sqrtOneSubFourX - 36 * X * sqrtOneSubFourX ^ 3 +
            (80 - 36 * X) * (1 - 4 * X) ^ 2 * (1 - sqrtOneSubFourX) -
            14 * X * sqrtOneSubFourX ^ 2 + (8 * X ^ 2 - 110 * X) * (1 - 4 * X) ^ 2 := by
            rw [hSinv3, hSinv, hSinv2, hC]
            ring
      _ = 16 * ((8 * X ^ 4 - 150 * X ^ 3 + 157 * X ^ 2 - 50 * X + 5) +
            (36 * X ^ 3 - 87 * X ^ 2 + 40 * X - 5) * sqrtOneSubFourX) := by
            rw [hS3, hS2]
            ring
  have h16ne : (16 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat] at hc
    norm_num at hc
  have hR_mul :
      2 * X * (1 - 4 * X) ^ 2 * R =
        (8 * X ^ 4 - 150 * X ^ 3 + 157 * X ^ 2 - 50 * X + 5) +
          (36 * X ^ 3 - 87 * X ^ 2 + 40 * X - 5) * sqrtOneSubFourX :=
    mul_left_cancel₀ h16ne h16R_mul
  have hne : 2 * X * (1 - 4 * X) ^ 2 ≠ (0 : ℚ⟦X⟧) := by
    have h2 : (2 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg PowerSeries.constantCoeff h
      rw [map_ofNat] at hc
      norm_num at hc
    have hX : (X : ℚ⟦X⟧) ≠ 0 := by
      intro h; have hc := congrArg (PowerSeries.coeff 1) h; norm_num at hc
    have h14 : (1 - 4 * X : ℚ⟦X⟧) ≠ 0 := by
      intro h; have hc := congrArg PowerSeries.constantCoeff h; norm_num at hc
    exact mul_ne_zero (mul_ne_zero h2 hX) (pow_ne_zero 2 h14)
  exact mul_left_cancel₀ hne (deg4Series_closed_mul.trans hR_mul.symm)

private lemma coeff_inv_sqrtOneSubFourX (m : ℕ) :
    PowerSeries.coeff m sqrtOneSubFourX⁻¹ = (m.centralBinom : ℚ) := by
  rw [← derivative_X_mul_catalanSeriesQ, PowerSeries.coeff_derivative,
    PowerSeries.coeff_succ_X_mul, coeff_catalanSeriesQ, mul_comm]
  exact_mod_cast succ_mul_catalan_eq_centralBinom m

private lemma coeff_inv_sqrtOneSubFourX_sq (m : ℕ) :
    PowerSeries.coeff m (sqrtOneSubFourX⁻¹ ^ 2) = (4 : ℚ) ^ m := by
  have hmul : (1 - 4 * X) * sqrtOneSubFourX⁻¹ ^ 2 = 1 := by
    calc
      (1 - 4 * X) * sqrtOneSubFourX⁻¹ ^ 2
          = sqrtOneSubFourX ^ 2 * sqrtOneSubFourX⁻¹ ^ 2 := by rw [sqrtOneSubFourX_sq]
      _ = (sqrtOneSubFourX * sqrtOneSubFourX⁻¹) ^ 2 := by ring
      _ = 1 := by rw [sqrtOneSubFourX_mul_inv, one_pow]
  induction m with
  | zero =>
    have h0 := congrArg PowerSeries.constantCoeff hmul
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  | succ m ih =>
    have hm := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      ih] at hm
    linear_combination hm

private lemma coeff_inv_sqrtOneSubFourX_cube (m : ℕ) :
    PowerSeries.coeff m (sqrtOneSubFourX⁻¹ ^ 3) = (2 * (m : ℚ) + 1) * (m.centralBinom : ℚ) := by
  have hder : PowerSeries.derivative sqrtOneSubFourX⁻¹ = 2 * sqrtOneSubFourX⁻¹ ^ 3 := by
    have hd1 : PowerSeries.derivative (sqrtOneSubFourX * sqrtOneSubFourX⁻¹) = 0 := by
      rw [sqrtOneSubFourX_mul_inv, PowerSeries.derivative_one]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd1
    have hd2 : 2 * sqrtOneSubFourX * PowerSeries.derivative sqrtOneSubFourX = -4 := by
      rw [show sqrtOneSubFourX = PowerSeries.posSqrt (1 - 4 * X : ℚ⟦X⟧) from rfl,
        PowerSeries.derivative_posSqrt (by simp), derivative_one_sub_four_X]
    have hmul2 : 2 * (sqrtOneSubFourX ^ 2 * PowerSeries.derivative sqrtOneSubFourX⁻¹) =
        4 * sqrtOneSubFourX⁻¹ := by
      linear_combination 2 * sqrtOneSubFourX * hd1 - sqrtOneSubFourX⁻¹ * hd2
    have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg PowerSeries.constantCoeff h
      rw [map_ofNat] at hc
      norm_num at hc
    have hmul : sqrtOneSubFourX ^ 2 * PowerSeries.derivative sqrtOneSubFourX⁻¹ =
        2 * sqrtOneSubFourX⁻¹ :=
      mul_left_cancel₀ h2ne (by rw [hmul2]; ring)
    calc
      PowerSeries.derivative sqrtOneSubFourX⁻¹
          = (sqrtOneSubFourX * sqrtOneSubFourX⁻¹) ^ 2 *
              PowerSeries.derivative sqrtOneSubFourX⁻¹ := by
            rw [sqrtOneSubFourX_mul_inv, one_pow, one_mul]
      _ = sqrtOneSubFourX⁻¹ ^ 2 *
              (sqrtOneSubFourX ^ 2 * PowerSeries.derivative sqrtOneSubFourX⁻¹) := by ring
      _ = sqrtOneSubFourX⁻¹ ^ 2 * (2 * sqrtOneSubFourX⁻¹) := by rw [hmul]
      _ = 2 * sqrtOneSubFourX⁻¹ ^ 3 := by ring
  have hcoeff := congrArg (PowerSeries.coeff m) hder
  rw [PowerSeries.coeff_derivative, coeff_inv_sqrtOneSubFourX,
    PowerSeries.coeff_ofNat_mul] at hcoeff
  have hcb : ((m + 1 : ℕ) : ℚ) * ((m + 1).centralBinom : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (m.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  push_cast at hcb hcoeff
  linarith

/-- Closed formula for the global total of degree-`4` vertices over `Av_n(213)` for `n ≥ 2`:
`Q_4(n) = (4 n^3 - 7 n^2 + 29 n - 20) / (4 (n + 1) (2 n - 1)) * C(2n, n) - 7 * 4^(n - 2)`. -/
theorem sum_degCount_four_eq_rat {n : ℕ} (hn : 2 ≤ n) :
    ((∑ π ∈ avoidsFinset n PatternPerm.perm213, degCount 4 π : ℕ) : ℚ) =
      (4 * (n : ℚ) ^ 3 - 7 * (n : ℚ) ^ 2 + 29 * (n : ℚ) - 20) /
          (4 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) * (n.centralBinom : ℚ) -
        7 * (4 : ℚ) ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hpf := congrArg (PowerSeries.coeff (m + 2)) deg4Series_partial_fractions
  change PowerSeries.coeff (m + 2) deg4Series =
      PowerSeries.coeff (m + 2)
        (X * sqrtOneSubFourX⁻¹ ^ 3 - (9 / 8 : ℚ) • sqrtOneSubFourX⁻¹ + 5 • catalanSeriesQ -
          (9 / 4 : ℚ) • (X * catalanSeriesQ) - (7 / 16 : ℚ) • sqrtOneSubFourX⁻¹ ^ 2 -
          PowerSeries.C (55 / 16 : ℚ) + (1 / 4 : ℚ) • X) at hpf
  rw [coeff_deg4Series] at hpf
  simp only [map_add, map_sub, LinearMap.map_smul, PowerSeries.coeff_succ_X_mul,
    coeff_inv_sqrtOneSubFourX_cube, coeff_inv_sqrtOneSubFourX, coeff_catalanSeriesQ,
    coeff_inv_sqrtOneSubFourX_sq, PowerSeries.coeff_C_of_ne_zero (by omega : m + 2 ≠ 0),
    PowerSeries.coeff_X, ite_eq_right (by omega : m + 2 ≠ 1), smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, PowerSeries.coeff_ofNat_mul] at hpf
  have hcb : ((m + 2 : ℕ) : ℚ) * ((m + 2).centralBinom : ℚ) =
      2 * (2 * ((m + 1 : ℕ) : ℚ) + 1) * ((m + 1).centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (m + 1)
  have hcat2 : ((m + 3 : ℕ) : ℚ) * (catalan (m + 2) : ℚ) = ((m + 2).centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (m + 2)
  have hcat1 : ((m + 2 : ℕ) : ℚ) * (catalan (m + 1) : ℚ) = ((m + 1).centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (m + 1)
  push_cast at hcb hcat2 hcat1
  have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
  have hm3 : (m : ℚ) + 3 ≠ 0 := by positivity
  have h2m3 : 2 * (m : ℚ) + 3 ≠ 0 := by positivity
  have hcb_eq : ((m + 1).centralBinom : ℚ) =
      ((m : ℚ) + 2) / (2 * (2 * (m : ℚ) + 3)) * ((m + 2).centralBinom : ℚ) := by
    field_simp
    linarith
  have hcat2_eq : (catalan (m + 2) : ℚ) = ((m + 2).centralBinom : ℚ) / ((m : ℚ) + 3) := by
    field_simp
    linarith
  have hcat1_eq : (catalan (m + 1) : ℚ) =
      1 / (2 * (2 * (m : ℚ) + 3)) * ((m + 2).centralBinom : ℚ) := by
    apply mul_left_cancel₀ hm2
    rw [hcat1, hcb_eq]
    field_simp
  have hpow : (7 / 16 : ℚ) * (4 : ℚ) ^ (m + 2) = 7 * (4 : ℚ) ^ m := by
    rw [pow_add]
    norm_num
    ring
  rw [Nat.cast_sum, hpf, hcb_eq, hcat2_eq, hcat1_eq, hpow]
  push_cast
  have hsub : 2 * ((m : ℚ) + 2) - 1 = 2 * (m : ℚ) + 3 := by ring
  have hadd : (m : ℚ) + 2 + 1 = (m : ℚ) + 3 := by ring
  rw [hsub, hadd]
  field_simp
  ring

/-- Small-`n` concrete degree-`4` vertex count witnesses: `Q_4(2) = 0`, `Q_4(3) = 0`, and
`Q_4(4) = 8`, together with `degCount 4 (Fin.revPerm : Perm (Fin 4)) = 1`. -/
theorem sum_degCount_four_small :
    (∑ π ∈ avoidsFinset 2 PatternPerm.perm213, degCount 4 π) = 0 ∧
      (∑ π ∈ avoidsFinset 3 PatternPerm.perm213, degCount 4 π) = 0 ∧
      (∑ π ∈ avoidsFinset 4 PatternPerm.perm213, degCount 4 π) = 8 ∧
      degCount 4 (Fin.revPerm : Perm (Fin 4)) = 1 := by
  have h2 : ((∑ π ∈ avoidsFinset 2 PatternPerm.perm213, degCount 4 π : ℕ) : ℚ) = 0 := by
    rw [sum_degCount_four_eq_rat (by decide)]
    have hc2 : Nat.centralBinom 2 = 6 := by decide
    rw [hc2]
    norm_num
  have h3 : ((∑ π ∈ avoidsFinset 3 PatternPerm.perm213, degCount 4 π : ℕ) : ℚ) = 0 := by
    rw [sum_degCount_four_eq_rat (by decide)]
    have hc3 : Nat.centralBinom 3 = 20 := by decide
    rw [hc3]
    norm_num
  have h4 : ((∑ π ∈ avoidsFinset 4 PatternPerm.perm213, degCount 4 π : ℕ) : ℚ) = 8 := by
    rw [sum_degCount_four_eq_rat (by decide)]
    have hc4 : Nat.centralBinom 4 = 70 := by decide
    rw [hc4]
    norm_num
  have hrev : degCount 4 (Fin.revPerm : Perm (Fin 4)) = 1 := by
    rw [degCount_four_eq_sum]
    decide
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4, hrev⟩

end GeneratingFunctions

end Papers.arxiv_2601_18173
