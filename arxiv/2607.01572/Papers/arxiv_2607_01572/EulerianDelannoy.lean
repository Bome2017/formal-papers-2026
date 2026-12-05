module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, Lijie Wang, "The Narayana
   transformation", arXiv:2607.01572, https://arxiv.org/abs/2607.01572v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.Interlacing.PochhammerTransform
public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.Delannoy

/-!
# The Eulerian and Delannoy Triangles and Basis Transformation Counterexample

Formalizes the first part of Section 4 of Jianxi Mao and Lijie Wang, *The Narayana transformation*
(`arXiv:2607.01572`): the Eulerian triangle $A$ and its permutation-descent interpretation, entry
recurrence, and row generating polynomials, together with the Delannoy triangle $D$, its
lattice-path interpretation, three-term Pascal-type entry recurrence, row generating polynomials,
and the explicit cubic counterexample $(X + 3)^3 \mapsto X^3 + 14 X^2 + 59 X + 64$ showing that the
Delannoy basis transformation does not preserve real-rootedness.

## Main declarations

- `eulerianTriangle`, `isLowerTriangular_eulerianTriangle`,
  `eulerianTriangle_eq_card_filter_descentCount`, `eulerianTriangle_recurrence`,
  `rowGenPoly_eulerianTriangle_eq`, `rowGenPoly_eulerianTriangle_initial`.
- `delannoyTriangle`, `isLowerTriangular_delannoyTriangle`,
  `delannoyTriangle_eq_card_delannoyPaths`, `rowGenPoly_delannoyTriangle`,
  `delannoyTriangle_recurrence`, `not_splits_delannoyTransform_counterexample`.

## Source correspondence

- `MW-Narayana.tex` (`arXiv:2607.01572`, Section 4):
  - `L696-710`: `eulerianTriangle`, `eulerianTriangle_eq_card_filter_descentCount`,
    `eulerianTriangle_recurrence`, `rowGenPoly_eulerianTriangle_eq`,
    `rowGenPoly_eulerianTriangle_initial`.
  - `L716-731`: `delannoyTriangle`, `delannoyTriangle_eq_card_delannoyPaths`,
    `rowGenPoly_delannoyTriangle`, `delannoyTriangle_recurrence`.
  - `L732-748`: `not_splits_delannoyTransform_counterexample`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial Matrix PaperLib PaperLib.Polynomial

namespace Papers.arxiv_2607_01572

/-! ### The Eulerian triangle -/

section EulerianTriangle

/-- The Eulerian triangle `A = [A(n, k)]_{n,k ≥ 0}`, where `A(0, 0) = 1`, `A(n, 0) = 0` for
`n ≥ 1`, and `A(n, k + 1)` counts `n`-permutations with `k` descents (`n.eulerianNumber k`)
for `n ≥ 1`. -/
def eulerianTriangle : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n k ↦
    match n, k with
    | 0, 0 => 1
    | 0, _ + 1 => 0
    | _ + 1, 0 => 0
    | n + 1, k + 1 => ((n + 1).eulerianNumber k : ℝ)

lemma eulerianTriangle_def (n k : ℕ) :
    eulerianTriangle n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 => ((n + 1).eulerianNumber k : ℝ) := by rfl

@[simp] lemma eulerianTriangle_zero_zero : eulerianTriangle 0 0 = 1 := by rfl

@[simp] lemma eulerianTriangle_zero_succ (k : ℕ) : eulerianTriangle 0 (k + 1) = 0 := by rfl

@[simp] lemma eulerianTriangle_succ_zero (n : ℕ) : eulerianTriangle (n + 1) 0 = 0 := by rfl

@[simp] lemma eulerianTriangle_succ_succ (n k : ℕ) :
    eulerianTriangle (n + 1) (k + 1) = ((n + 1).eulerianNumber k : ℝ) := by rfl

/-- The Eulerian triangle is lower triangular. -/
lemma isLowerTriangular_eulerianTriangle : eulerianTriangle.IsLowerTriangular := by
  intro n k hnk
  have hlt : n < k := OrderDual.toDual_lt_toDual.mp hnk
  rcases n with _ | n <;> rcases k with _ | k
  · omega
  · exact eulerianTriangle_zero_succ k
  · omega
  · rw [eulerianTriangle_succ_succ,
      Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos n) (by omega), Nat.cast_zero]

/-- Combinatorial interpretation: for `n ≥ 1` and `k ≥ 1`, `A(n, k)` counts permutations of `Fin n`
with `k - 1` descents. -/
theorem eulerianTriangle_eq_card_filter_descentCount {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    eulerianTriangle n k =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.descentCount = k - 1).card : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, eulerianTriangle_succ_succ,
    Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]

/-- Entry recurrence for the Eulerian triangle:
`A(n + 1, k) = (n + 2 - k) A(n, k - 1) + k A(n, k)`. -/
theorem eulerianTriangle_recurrence (n k : ℕ) :
    eulerianTriangle (n + 1) k =
      (if k = 0 then 0 else (((n : ℝ) + 1) - (k : ℝ) + 1) * eulerianTriangle n (k - 1)) +
        (k : ℝ) * eulerianTriangle n k := by
  rcases k with _ | k
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, eulerianTriangle_succ_succ]
    rcases n with _ | m
    · rcases k with _ | j
      · simp
      · rw [Nat.eulerianNumber_eq_zero_of_le le_rfl (Nat.succ_pos j), eulerianTriangle_zero_succ]
        rcases j with _ | j <;> simp
    · rcases k with _ | j
      · simp
      · rw [eulerianTriangle_succ_succ m j, eulerianTriangle_succ_succ m (j + 1),
          Nat.eulerianNumber_succ_succ (m + 1) j]
        rcases le_or_gt j (m + 1) with hjm | hjm
        · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjm]
          push_cast
          ring
        · rw [Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos m) hjm.le]
          push_cast
          ring

/-- Row generating polynomials of the Eulerian triangle: row `0` is `1`, and row `n ≥ 1` is
`X * hirzebruchEulerianPoly ℝ n`. -/
theorem rowGenPoly_eulerianTriangle_eq (n : ℕ) :
    rowGenPoly eulerianTriangle n =
      if n = 0 then 1 else X * Polynomial.hirzebruchEulerianPoly ℝ n := by
  ext k
  rw [coeff_rowGenPoly_of_isLowerTriangular isLowerTriangular_eulerianTriangle]
  rcases n with _ | n
  · simp only [↓reduceIte, coeff_one]
    rcases k with _ | k <;> simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases k with _ | k
    · simp
    · rw [eulerianTriangle_succ_succ, coeff_X_mul,
        coeff_hirzebruchEulerianPoly_of_pos ℝ (Nat.succ_pos n)]

/-- Explicit first four rows of the Eulerian triangle (`n = 0, 1, 2, 3`). -/
theorem rowGenPoly_eulerianTriangle_initial :
    rowGenPoly eulerianTriangle 0 = 1 ∧
      rowGenPoly eulerianTriangle 1 = X ∧
      rowGenPoly eulerianTriangle 2 = X ^ 2 + X ∧
      rowGenPoly eulerianTriangle 3 = X ^ 3 + C 4 * X ^ 2 + X := by
  refine ⟨by simp [rowGenPoly_eulerianTriangle_eq],
    by simp [rowGenPoly_eulerianTriangle_eq],
    by rw [rowGenPoly_eulerianTriangle_eq, ite_eq_right (by omega),
          hirzebruchEulerianPoly_two]; ring,
    by rw [rowGenPoly_eulerianTriangle_eq, ite_eq_right (by omega),
          hirzebruchEulerianPoly_three]
       simp only [map_ofNat]; ring⟩

end EulerianTriangle

/-! ### The Delannoy triangle and transformation counterexample -/

section DelannoyTriangle

/-- The Delannoy triangle `D = [D(n, k)]_{n,k ≥ 0}`, where `D(n, k)` for `k ≤ n` counts lattice
paths from `(0, 0)` to `(n - k, k)` with steps `(1, 0)`, `(0, 1)`, `(1, 1)`. -/
def delannoyTriangle : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n k ↦ if k ≤ n then (Nat.delannoyNumber (n - k) k : ℝ) else 0

lemma delannoyTriangle_def (n k : ℕ) :
    delannoyTriangle n k = if k ≤ n then (Nat.delannoyNumber (n - k) k : ℝ) else 0 := by rfl

/-- The Delannoy triangle is lower triangular. -/
lemma isLowerTriangular_delannoyTriangle : delannoyTriangle.IsLowerTriangular := by
  intro n k hnk
  have hlt : n < k := OrderDual.toDual_lt_toDual.mp hnk
  rw [delannoyTriangle_def, ite_eq_right (not_le.mpr hlt)]

@[simp] lemma delannoyTriangle_zero_left (n : ℕ) : delannoyTriangle n 0 = 1 := by
  simp [delannoyTriangle_def]

@[simp] lemma delannoyTriangle_diag (n : ℕ) : delannoyTriangle n n = 1 := by
  simp [delannoyTriangle_def]

/-- Combinatorial path-counting formula for `D(n, k)` (`k ≤ n`). -/
theorem delannoyTriangle_eq_card_delannoyPaths {n k : ℕ} (hkn : k ≤ n) :
    delannoyTriangle n k = ((Combinatorics.delannoyPaths k (n - k)).card : ℝ) := by
  rw [delannoyTriangle_def, ite_eq_left hkn, Combinatorics.card_delannoyPaths_eq_delannoyNumber,
    Nat.delannoyNumber_comm]

/-- Row generating polynomials of the Delannoy triangle match `Polynomial.delannoyPoly ℝ n`. -/
theorem rowGenPoly_delannoyTriangle (n : ℕ) :
    rowGenPoly delannoyTriangle n = Polynomial.delannoyPoly ℝ n := by
  ext k
  rw [coeff_rowGenPoly, coeff_delannoyPoly]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, ite_eq_left hkn, delannoyTriangle_def, ite_eq_left hkn]
  · rw [ite_eq_right hkn, ite_eq_right hkn]

/-- Three-term Pascal-type entry recurrence for the Delannoy triangle:
`D(n + 2, k + 1) = D(n, k) + D(n + 1, k) + D(n + 1, k + 1)`. -/
theorem delannoyTriangle_recurrence (n k : ℕ) :
    delannoyTriangle (n + 2) (k + 1) =
      delannoyTriangle n k + delannoyTriangle (n + 1) k + delannoyTriangle (n + 1) (k + 1) := by
  rcases lt_trichotomy (k + 1) (n + 1) with hlt | heq | hgt
  · have h1 : k + 1 ≤ n + 2 := by omega
    have h2 : k ≤ n := by omega
    have h3 : k ≤ n + 1 := by omega
    have h4 : k + 1 ≤ n + 1 := hlt.le
    rw [delannoyTriangle_def, ite_eq_left h1, delannoyTriangle_def, ite_eq_left h2,
      delannoyTriangle_def, ite_eq_left h3, delannoyTriangle_def, ite_eq_left h4,
      show n + 2 - (k + 1) = (n - k) + 1 by omega,
      show n + 1 - k = (n - k) + 1 by omega,
      show n + 1 - (k + 1) = n - k by omega, Nat.delannoyNumber_succ_succ]
    push_cast; ring
  · have hk : k = n := by omega
    subst k
    rw [delannoyTriangle_def (n + 2) (n + 1), ite_eq_left (Nat.le_succ (n + 1)),
      delannoyTriangle_diag, delannoyTriangle_diag,
      delannoyTriangle_def (n + 1) n, ite_eq_left (Nat.le_succ n)]
    have h2 : n + 2 - (n + 1) = 1 := by omega
    have h1 : n + 1 - n = 1 := by omega
    rw [h2, h1, Nat.delannoyNumber_one_left, Nat.delannoyNumber_one_left]
    push_cast; ring
  · rw [delannoyTriangle_def (n + 1) (k + 1), ite_eq_right (not_le.mpr hgt), add_zero]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq2 | hgt2
    · have hk : k = n + 1 := by omega
      subst hk
      rw [delannoyTriangle_diag, delannoyTriangle_diag,
        delannoyTriangle_def n (n + 1), ite_eq_right (Nat.not_succ_le_self n), zero_add]
    · have h1 : ¬ k + 1 ≤ n + 2 := by omega
      have h2 : ¬ k ≤ n := by omega
      have h3 : ¬ k ≤ n + 1 := by omega
      rw [delannoyTriangle_def (n + 2) (k + 1), ite_eq_right h1,
        delannoyTriangle_def n k, ite_eq_right h2,
        delannoyTriangle_def (n + 1) k, ite_eq_right h3, add_zero]

private lemma eval_delannoyCounterexample_neg_of_le_neg_two {r : ℝ} (hr : r ≤ -2) :
    (X ^ 3 + C 14 * X ^ 2 + C 59 * X + C 64 : ℝ[X]).eval r < 0 := by
  set s : ℝ := -2 - r
  have hs : 0 ≤ s := by linarith
  have hpoly : (X ^ 3 + C 14 * X ^ 2 + C 59 * X + C 64 : ℝ[X]).eval r =
      -(s * (s - 3) * (s - 5) + 6) := by
    have hreq : r = -2 - s := by dsimp only [s]; ring
    rw [hreq]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring
  rw [hpoly, neg_lt_zero]
  rcases le_or_gt s 3 with hs3 | hs3
  · nlinarith [mul_nonneg (mul_nonneg hs (show 0 ≤ (3 - s) by linarith))
      (show 0 ≤ (5 - s) by linarith)]
  · rcases le_or_gt s 5 with hs5 | hs5
    · set u : ℝ := s - 4
      have hu2 : s * (s - 3) * (s - 5) + 6 = (4 + u) * u ^ 2 - u + 2 := by
        have hsu : s = 4 + u := by dsimp only [u]; ring
        rw [hsu]; ring
      rw [hu2]
      have h3u : 3 * u ^ 2 ≤ (4 + u) * u ^ 2 := by
        have hge3 : (3 : ℝ) ≤ 4 + u := by dsimp only [u]; linarith
        nlinarith [sq_nonneg u]
      nlinarith [sq_nonneg (u - 1 / 6)]
    · nlinarith [mul_nonneg (mul_nonneg hs (show 0 ≤ s - 3 by linarith))
        (show 0 ≤ s - 5 by linarith)]

/-- Counterexample for the Delannoy basis transformation: `(X + 3)^3` is nonpositive real-rooted,
yet its image `D_3 + 9 D_2 + 27 D_1 + 27 D_0 = X^3 + 14 X^2 + 59 X + 64` does not split over `ℝ`.
-/
theorem not_splits_delannoyTransform_counterexample :
    ((X + C 3 : ℝ[X]) ^ 3).IsNonposRealRooted ∧
      basisTransform (rowGenPoly delannoyTriangle) ((X + C 3 : ℝ[X]) ^ 3) =
        X ^ 3 + C 14 * X ^ 2 + C 59 * X + C 64 ∧
      ¬ (basisTransform (rowGenPoly delannoyTriangle) ((X + C 3 : ℝ[X]) ^ 3)).Splits := by
  have hnonpos : ((X + C 3 : ℝ[X]) ^ 3).IsNonposRealRooted := by
    have hx3 := isNonposRealRooted_X_add_C_of_nonneg (c := (3 : ℝ)) (by norm_num)
    rw [show (X + C 3 : ℝ[X]) ^ 3 = (X + C 3) * ((X + C 3) * (X + C 3)) by ring]
    exact isNonposRealRooted_mul hx3 (isNonposRealRooted_mul hx3 hx3)
  have hD0 : rowGenPoly delannoyTriangle 0 = 1 := by
    rw [rowGenPoly_delannoyTriangle, delannoyPoly_zero]
  have hD1 : rowGenPoly delannoyTriangle 1 = X + 1 := by
    rw [rowGenPoly_delannoyTriangle, delannoyPoly_one]
  have hD2 : rowGenPoly delannoyTriangle 2 = X ^ 2 + C 3 * X + 1 := by
    rw [rowGenPoly_delannoyTriangle, delannoyPoly_two]; simp only [map_ofNat]
  have hD3 : rowGenPoly delannoyTriangle 3 = X ^ 3 + C 5 * X ^ 2 + C 5 * X + 1 := by
    rw [rowGenPoly_delannoyTriangle, delannoyPoly_def, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hd21 : Nat.delannoyNumber 2 1 = 5 := by rw [Nat.delannoyNumber_one_right]
    have hd12 : Nat.delannoyNumber 1 2 = 5 := Nat.delannoyNumber_one_two
    simp only [Nat.sub_zero, Nat.delannoyNumber_zero_right, Nat.cast_one, map_one, pow_zero,
      mul_one, show (3 - 1 : ℕ) = 2 by rfl, hd21, Nat.cast_ofNat, pow_one,
      show (3 - 2 : ℕ) = 1 by rfl, hd12, Nat.sub_self, Nat.delannoyNumber_zero_left, one_mul,
      map_ofNat]
    ring
  have hp_exp : (X + C 3 : ℝ[X]) ^ 3 = X ^ 3 + C 9 * X ^ 2 + C 27 * X ^ 1 + C 27 * X ^ 0 := by
    simp only [pow_one, pow_zero, mul_one, map_ofNat]; ring
  have himg : basisTransform (rowGenPoly delannoyTriangle) ((X + C 3 : ℝ[X]) ^ 3) =
      X ^ 3 + C 14 * X ^ 2 + C 59 * X + C 64 := by
    rw [hp_exp, map_add, map_add, map_add, basisTransform_X_pow, basisTransform_C_mul_X_pow,
      basisTransform_C_mul_X_pow, basisTransform_C_mul_X_pow, hD3, hD2, hD1, hD0]
    simp only [map_ofNat]; ring
  set q : ℝ[X] := X ^ 3 + C 14 * X ^ 2 + C 59 * X + C 64
  have hq_monic : q.Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one 3
      (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) (by simp [q, coeff_X_pow])
    simp only [q, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring
  have hq_deg : q.natDegree = 3 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (le_natDegree_of_ne_zero (by simp [q, coeff_X_pow]))
    simp only [q, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring
  have hnot : ¬ q.Splits := fun hs ↦ by
    have hcard : q.roots.card = 3 := by rw [← hs.natDegree_eq_card_roots, hq_deg]
    obtain ⟨r₁, hr₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < q.roots.card)
    obtain ⟨t₁, hq1⟩ := Multiset.exists_cons_of_mem hr₁
    have hcard1 : t₁.card = 2 := by rw [hq1, Multiset.card_cons] at hcard; omega
    obtain ⟨r₂, hr₂⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t₁.card)
    obtain ⟨t₂, hq2⟩ := Multiset.exists_cons_of_mem hr₂
    have hcard2 : t₂.card = 1 := by rw [hq2, Multiset.card_cons] at hcard1; omega
    obtain ⟨r₃, hr₃⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t₂.card)
    obtain ⟨t₃, hq3⟩ := Multiset.exists_cons_of_mem hr₃
    have ht3 : t₃ = 0 := Multiset.card_eq_zero.mp (by rw [hq3, Multiset.card_cons] at hcard2; omega)
    have hroots : q.roots = r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ 0 := by rw [hq1, hq2, hq3, ht3]
    have hprod : q = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
      conv_lhs => rw [hs.eq_prod_roots, hq_monic.leadingCoeff, map_one, one_mul, hroots]
      simp [Multiset.map_cons, Multiset.prod_cons]; ring
    have hc2 : q.coeff 2 = 14 := by simp [q, coeff_X_pow]
    have hvieta : q.coeff 2 = -(r₁ + r₂ + r₃) := by
      rw [hprod]
      have hexp : (X - C r₁) * (X - C r₂) * (X - C r₃) =
          X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X -
            C (r₁ * r₂ * r₃) := by
        simp only [map_add, map_mul]; ring
      rw [hexp]
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have hgt : ∀ r ∈ q.roots, -2 < r := fun r hr ↦ by
      by_contra hle; push Not at hle
      have h0 := ((mem_roots hq_monic.ne_zero).mp hr).eq_zero
      linarith [eval_delannoyCounterexample_neg_of_le_neg_two hle]
    have hr1_gt := hgt r₁ (by rw [hroots]; simp)
    have hr2_gt := hgt r₂ (by rw [hroots]; simp)
    have hr3_gt := hgt r₃ (by rw [hroots]; simp)
    linarith
  exact ⟨hnonpos, himg, by rwa [himg]⟩

end DelannoyTriangle

end Papers.arxiv_2607_01572
