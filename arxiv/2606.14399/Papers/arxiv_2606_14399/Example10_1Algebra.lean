module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.MainTheorem

/-!
# Algebraic Telescoping Identities for Example 10.1 (`(r₁, r₂, h) = (8, 3, 7)`)

This module proves the skew-polynomial decomposition and Frobenius telescoping identities used in
`Example10_1` (`DDC.tex:1742-1784`) to establish the joint congruence
$(\Delta_{2,2} + \Delta_{3,0})^\vee \equiv -\xi_{2,2}^{(-1)} \sum_{j=1}^3
\delta_{\psi_2,\theta}^{(b_j^{(1)}\tau^{j+1})} \pmod{\mathrm{Der}_{\mathrm{in}}(\psi_2,\psi_1)}$
for any monic $\psi_1$ of rank $r_1 \ge 4$ and monic $\psi_2$ of rank $r_2 = 3$.

## Main declarations

* `Papers.arxiv_2606_14399.example_10_1_tail_coeffs`

## Source correspondence

* `DDC.tex:1742-1784`: scalar coefficient telescoping identities for Example 10.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

section Example10_1Algebra

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma fsp_ext {R : Type w} [CommRing R] [Algebra F R] {p q : FrobeniusSkewPoly F R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := TauCeti.OreExtension.ext h

private lemma evalLinearHom_X_pow (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (k : ℕ) (x : L) :
    evalLinearHom F K L (X ^ k) x = frobPow F L k x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, evalLinearHom_X, ih, frobPow_apply,
      frobPow_apply, ← pow_mul, pow_succ]

private lemma evalLinearHom_C_mul_X_pow (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (a : K) (k : ℕ) (x : L) :
    evalLinearHom F K L (C a * X ^ k) x = frobPow F L k x * (Algebra.algHom F K L) a := by
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C, evalLinearHom_X_pow, mul_comm]; rfl

private lemma algHom_frobPow (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (k : ℕ) (a : K) :
    Algebra.algHom F K L (frobPow F K k a) = frobPow F L k (Algebra.algHom F K L a) := by
  rw [frobPow_apply, frobPow_apply, map_pow]

private lemma frobPow_frobPow_of_add {L : Type w} [Field L] [Algebra F L] {m n p : ℕ}
    (h : m + n = p) (x : L) : frobPow F L m (frobPow F L n x) = frobPow F L p x := by
  rw [← h, ← frobPow_add]

private lemma C_mul_X_pow_mul_C_mul_X_pow {L : Type w} [Field L] [Algebra F L] (a b : L)
    (k m : ℕ) : (C a * (X : FrobeniusSkewPoly F L) ^ k) * (C b * X ^ m) =
      C (a * frobPow F L k b) * X ^ (k + m) := by
  rw [mul_assoc, ← mul_assoc (X ^ k), tau_pow_mul_C, mul_assoc (C _), ← pow_add, ← mul_assoc,
    ← C_mul]

private lemma C_mul_X_pow_mul_C {L : Type w} [Field L] [Algebra F L] (a b : L) (k : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k) * C b = C (a * frobPow F L k b) * X ^ k := by
  simpa using C_mul_X_pow_mul_C_mul_X_pow (F := F) a b k 0

private lemma C_mul_X_pow_mul_C_mul_X {L : Type w} [Field L] [Algebra F L] (a b : L) (k : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k) * (C b * X) =
      C (a * frobPow F L k b) * X ^ (k + 1) := by
  simpa using C_mul_X_pow_mul_C_mul_X_pow (F := F) a b k 1

private lemma C_sub {L : Type w} [Field L] [Algebra F L] (a b : L) :
    (C (a - b) : FrobeniusSkewPoly F L) = C a - C b :=
  C.map_sub a b

private lemma sum_Icc_succ_bot {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) : (∑ x ∈ Finset.Icc a b, f x) = f a + ∑ x ∈ Finset.Icc (a + 1) b, f x := by
  have h1 : Finset.Ico a (b + 1) = Finset.Icc a b := by ext x; simp
  have h2 : Finset.Ico (a + 1) (b + 1) = Finset.Icc (a + 1) b := by ext x; simp
  rw [← h1, ← h2, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

private lemma coeff_C_mul_X_pow {L : Type w} [Field L] [Algebra F L] (a : L) (k n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).coeff n = if n = k then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp only [eq_comm]

private lemma drinfeld_atT_sum_Icc {θ : K} (ψ : DrinfeldModule F K θ) :
    ψ.atT = C θ + ∑ i ∈ Finset.Icc 1 ψ.rank, C (ψ.atT.coeff i) * X ^ i := by
  refine fsp_ext fun n ↦ ?_
  rw [coeff_add, coeff_C, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow, eq_comm (a := n)]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [← diffConstAlgHom_eq_coeff_zero, ψ.diffConst_eq]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hn0), zero_add]; split_ifs with hn
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (show ψ.atT.natDegree < n by rw [← ψ.rank_def]; omega)

private lemma coeff_rank_of_isMonic {θ : K} {ψ : DrinfeldModule F K θ} (hψ : ψ.IsMonic) :
    ψ.atT.coeff ψ.rank = 1 := by
  rw [DrinfeldModule.rank_def, ← leadingCoeff_def, (DrinfeldModule.isMonic_iff ψ).mp hψ]

private lemma telescoping_frobDiff_sum {L : Type w} [Field L] [Algebra F L] (y : L) (n j : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
      if k < j then frobPow F L (j - k) y - frobPow F L (j - k - 1) y else 0) =
      if j = 0 then 0 else if n < j then frobPow F L (j - 1) y - frobPow F L (j - 1 - n) y
      else frobPow F L (j - 1) y - y := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty, Nat.sub_zero, sub_self]
    split_ifs <;> first | rfl | omega
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases lt_trichotomy (n + 1) j with hlt | rfl | _
      · simp only [hj0, ↓reduceIte, show n < j by omega, hlt,
          show j - 1 - n = j - (n + 1) by omega,
          show j - (n + 1) - 1 = j - 1 - (n + 1) by omega]; abel
      · simp [show n < n + 1 by omega, frobPow_zero]
      · simp [hj0, show ¬ n < j by omega, show ¬ n + 1 < j by omega]

private lemma telescoping_double_sum {L : Type w} [Field L] [Algebra F L]
    (r₁ : ℕ) (hr₁ : 2 ≤ r₁) (g : ℕ → L) (y : L) :
    (∑ k ∈ Finset.Icc 1 (r₁ - 2), ∑ j ∈ Finset.Icc (k + 1) r₁,
        g j * (frobPow F L (j - k) y - frobPow F L (j - k - 1) y)) +
      g r₁ * (frobPow F L 1 y - y) =
      ∑ i ∈ Finset.Icc 1 r₁, g i * (frobPow F L (i - 1) y - y) := by
  have h1 (k : ℕ) (hk : k ∈ Finset.Icc 1 (r₁ - 2)) :
      (∑ j ∈ Finset.Icc (k + 1) r₁,
        g j * (frobPow F L (j - k) y - frobPow F L (j - k - 1) y)) =
      ∑ j ∈ Finset.Icc 1 r₁,
        if k < j then g j * (frobPow F L (j - k) y - frobPow F L (j - k - 1) y) else 0 := by
    have := Finset.mem_Icc.mp hk
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp; omega) fun _ _ ↦ rfl
  have hpull (j k : ℕ) : (if k < j then g j * (frobPow F L (j - k) y -
      frobPow F L (j - k - 1) y) else 0) = g j * (if k < j then
        frobPow F L (j - k) y - frobPow F L (j - k - 1) y else 0) := by split_ifs <;> simp
  have hsplit (f : ℕ → L) :
      ∑ j ∈ Finset.Icc 1 r₁, f j = (∑ j ∈ Finset.Icc 1 (r₁ - 1), f j) + f r₁ := by
    have h := Finset.sum_Icc_succ_top (f := f) (by omega : 1 ≤ (r₁ - 1) + 1)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hinner (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r₁ - 1) :
      (∑ k ∈ Finset.Icc 1 (r₁ - 2), if k < j then
        g j * (frobPow F L (j - k) y - frobPow F L (j - k - 1) y) else 0) =
      g j * (frobPow F L (j - 1) y - y) := by
    simp_rw [hpull, ← Finset.mul_sum, telescoping_frobDiff_sum y (r₁ - 2) j]
    by_cases hlt : r₁ - 2 < j
    · simp [show j ≠ 0 by omega, hlt, show j - 1 - (r₁ - 2) = 0 by omega, frobPow_zero]
    · simp [show j ≠ 0 by omega, hlt]
  have htop : (∑ k ∈ Finset.Icc 1 (r₁ - 2), if k < r₁ then
      g r₁ * (frobPow F L (r₁ - k) y - frobPow F L (r₁ - k - 1) y) else 0) =
      g r₁ * (frobPow F L (r₁ - 1) y - frobPow F L 1 y) := by
    simp_rw [hpull, ← Finset.mul_sum, telescoping_frobDiff_sum y (r₁ - 2) r₁]
    simp [show r₁ ≠ 0 by omega, show r₁ - 2 < r₁ by omega, show r₁ - 1 - (r₁ - 2) = 1 by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, hsplit, hsplit,
    Finset.sum_congr rfl fun j hj ↦ hinner j (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2, htop]; ring

private lemma resU4_sum_closed {L : Type w} [Field L] [Algebra F L]
    (y μ₄ : L) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m,
      frobPow F L (m - k) (-(frobPow F L 2 y - y) * frobPow F L (k - 1) μ₄)) =
      if m = 0 then 0
      else -(frobPow F L (m + 1) y + frobPow F L m y - frobPow F L 1 y - y) *
        frobPow F L (m - 1) μ₄ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.sub_self, frobPow_zero]
    have hsplit : (∑ k ∈ Finset.Icc 1 m,
        frobPow F L (m + 1 - k) (-(frobPow F L 2 y - y) * frobPow F L (k - 1) μ₄)) =
        frobPow F L 1 (∑ k ∈ Finset.Icc 1 m,
          frobPow F L (m - k) (-(frobPow F L 2 y - y) * frobPow F L (k - 1) μ₄)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_Icc.mp hk
      exact (frobPow_frobPow_of_add (by omega : 1 + (m - k) = m + 1 - k) _).symm
    rw [hsplit, ih]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte, map_zero, zero_add, show (1 : ℕ) ≠ 0 by omega]
      ring
    · simp only [hm0, ↓reduceIte, show m + 1 ≠ 0 by omega, Nat.add_sub_cancel, map_mul, map_neg,
        map_sub, map_add, frobPow_frobPow_of_add (by omega : 1 + (m - 1) = m),
        frobPow_frobPow_of_add (rfl : 1 + 1 = 2),
        frobPow_frobPow_of_add (by omega : 1 + m = m + 1),
        frobPow_frobPow_of_add (by omega : 1 + (m + 1) = m + 2)]
      ring

private lemma triple_theta_telescoping {L : Type w} [Field L] [Algebra F L]
    (y : L) {n : ℕ} (hn : 2 ≤ n) :
    (∑ l ∈ Finset.Icc 2 n,
      (frobPow F L (n - l + 1) y - frobPow F L (n - l) y) *
        (frobPow F L n y + frobPow F L (n - 1) y - frobPow F L (n - l + 1) y -
          frobPow F L (n - l) y)) =
      (frobPow F L n y - y) * (frobPow F L (n - 1) y - y) := by
  let p : ℕ → L := fun k ↦ frobPow F L k y
  have hbij : (∑ l ∈ Finset.Icc 2 n,
      (p (n - l + 1) - p (n - l)) * (p n + p (n - 1) - p (n - l + 1) - p (n - l))) =
      ∑ k ∈ Finset.range (n - 1), (p (k + 1) - p k) * (p n + p (n - 1) - p (k + 1) - p k) :=
    Finset.sum_bij (fun l _ ↦ n - l)
      (fun l hl ↦ by have := Finset.mem_Icc.mp hl; exact Finset.mem_range.mpr (by omega))
      (fun a ha b hb h ↦ by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun k hk ↦ ⟨n - k,
        Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩,
        by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [show (∑ l ∈ Finset.Icc 2 n, _) = _ from hbij]
  have hterm (k : ℕ) :
      (p (k + 1) - p k) * (p n + p (n - 1) - p (k + 1) - p k) =
        (p n + p (n - 1)) * (p (k + 1) - p k) - (p (k + 1) ^ 2 - p k ^ 2) := by ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ p k) (n - 1),
    Finset.sum_range_sub (fun k ↦ p k ^ 2) (n - 1)]
  dsimp [p]; rw [frobPow_zero]; ring

/-- Key scalar telescoping identities at the tail coordinate $m = r_1 - 2$ for Example 10.1
(`DDC.tex:1742-1784`). -/
theorem example_10_1_tail_coeffs {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₁ : 4 ≤ ψ₁.rank) (hr₂ : ψ₂.rank = 3) (d : K)
    {L : Type w} [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L) :
    let f := Algebra.algHom F K L
    let b₁ := ψ₂.atT.coeff 1
    let b₂ := ψ₂.atT.coeff 2
    let ξr₂ : K := -d
    let V22 : FrobeniusSkewPoly F K :=
      C ξr₂ * ∑ j ∈ Finset.Icc 1 3, C (frobPow F K 1 (ψ₂.atT.coeff j)) * X ^ (j + 1)
    let T₁ : FrobeniusSkewPoly F K :=
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i * frobPow F K i ξr₂) * X ^ (i + 1)
    let T₂ : FrobeniusSkewPoly F K :=
      -∑ i ∈ Finset.Icc 2 ψ₁.rank,
        C (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ) * frobPow F K i ξr₂) * X ^ (i - 2)
    let T₃ : FrobeniusSkewPoly F K :=
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K i (ψ₁.atT.coeff j) * frobPow F K (i + j) ξr₂) *
          X ^ (i + j - 2)
    let U : FrobeniusSkewPoly F K := V22 + T₁ + T₂ + T₃
    let P : FrobeniusSkewPoly F K := -(V22 * ψ₂.atT - C θ * V22) + (U * ψ₂.atT - ψ₁.atT * U)
    let μ₄ : L := -(frobPow F L 1 c * f (frobPow F K 3 ξr₂))
    let ν₄ : ℕ → L := fun k ↦ -(f (frobPow F K 2 θ - θ) * frobPow F L (k - 1) μ₄)
    let resU4 : ℕ → L := fun m ↦
      ∑ k ∈ Finset.Icc 1 m, f (frobPow F K 1 θ - θ) * frobPow F L (m - k) (ν₄ k)
    let B₀ : L := frobPow F L 1 c * f (frobPow F K 2 ξr₂ * b₁) +
      frobPow F L 2 c * f (frobPow F K 2 ξr₂ * b₂)
    let μ₃ : L := B₀ + ∑ j ∈ Finset.Icc 1 ψ₁.rank,
      f (frobPow F K 2 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ₄
    let ν₃ : ℕ → L := fun l ↦ -(f (frobPow F K 1 θ - θ) * frobPow F L (l - 1) μ₃) - resU4 (l - 1)
    let μ₂ : L := frobPow F L 2 c * f (frobPow F K 1 ξr₂ * (frobPow F K 2 θ - θ)) +
      (∑ i ∈ Finset.Icc 1 ψ₁.rank, f (frobPow F K 1 (ψ₁.atT.coeff i)) *
        (frobPow F L (i - 1) B₀ -
          ∑ j ∈ Finset.Icc 1 ψ₁.rank,
            f (frobPow F K (i + 1) (ψ₁.atT.coeff j) * frobPow F K (i + j + 1) ξr₂) *
              frobPow F L (j + i - 1) c)) +
      ∑ i ∈ Finset.Icc 2 ψ₁.rank,
        f (frobPow F K 1 (ψ₁.atT.coeff i) * (frobPow F K i θ + frobPow F K (i - 1) θ -
          frobPow F K 1 θ - θ) * frobPow F K (i + 1) ξr₂) * frobPow F L (i - 1) c
    (f (frobPow F K 2 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₄ -
        (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - l - 1) (ν₄ l)) -
        (∑ j ∈ Finset.Icc 1 ψ₁.rank,
          f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ₃) + μ₂ =
        frobPow F L 2 c * f (frobPow F K 1 ξr₂ * (frobPow F K 2 θ - θ))) ∧
    (evalLinearHom F K L P c =
        -(f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₃ + resU4 (ψ₁.rank - 2) -
          (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
            f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (ν₃ l)) -
          ∑ p ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff p) * frobPow F L (p - 1) μ₂)) := by
  intro f b₁ b₂ ξr₂ V22 T₁ T₂ T₃ U P μ₄ ν₄ resU4 B₀ μ₃ ν₃ μ₂
  have hr1_ge : 2 ≤ ψ₁.rank := by omega
  have hcr₂ : ψ₂.atT.coeff 3 = 1 := hr₂ ▸ coeff_rank_of_isMonic hψ₂
  have htel_x2 : f (frobPow F K 2 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₄ -
      ∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
        f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - l - 1) (ν₄ l) =
      -(∑ i ∈ Finset.Icc 2 ψ₁.rank,
        f (frobPow F K 1 (ψ₁.atT.coeff i) * (frobPow F K i θ + frobPow F K (i - 1) θ -
          frobPow F K 1 θ - θ) * frobPow F K (i + 1) ξr₂) * frobPow F L (i - 1) c) := by
    let g : ℕ → L := fun j ↦ f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - 2) μ₄
    have hcongr : (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
        f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - l - 1) (ν₄ l)) =
        -(∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          g j * (frobPow F L (j - l) (frobPow F L 1 (f θ)) -
            frobPow F L (j - l - 1) (frobPow F L 1 (f θ)))) -
        ∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          g j * (frobPow F L (j - l) (f θ) - frobPow F L (j - l - 1) (f θ)) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_Icc.mp hl; have := Finset.mem_Icc.mp hj
      dsimp [ν₄, g, f]
      simp only [map_neg, mul_neg, map_mul, map_sub, algHom_frobPow]
      rw [frobPow_frobPow_of_add (by omega : j - l - 1 + (l - 1) = j - 2),
        frobPow_frobPow_of_add (by omega : j - l - 1 + 2 = j - l + 1),
        frobPow_frobPow_of_add (by omega : j - l - 1 + 1 = j - l),
        frobPow_frobPow_of_add (rfl : (j - l) + 1 = j - l + 1)]
      ring
    have htop : f (frobPow F K 2 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₄ =
        g ψ₁.rank * (frobPow F L 1 (frobPow F L 1 (f θ)) - frobPow F L 1 (f θ)) +
        g ψ₁.rank * (frobPow F L 1 (f θ) - f θ) := by
      dsimp [g]; rw [coeff_rank_of_isMonic hψ₁, frobPow_one, one_pow, map_one, one_mul,
        map_sub, algHom_frobPow, frobPow_frobPow_of_add (rfl : 1 + 1 = 2)]; ring
    rw [hcongr, htop, show ∀ a b c' d' : L, (a + b) - (-c' - d') = (c' + a) + (d' + b) from
        fun _ _ _ _ ↦ by abel,
      telescoping_double_sum ψ₁.rank hr1_ge g (frobPow F L 1 (f θ)),
      telescoping_double_sum ψ₁.rank hr1_ge g (f θ), ← Finset.sum_add_distrib,
      sum_Icc_succ_bot _ (by omega : 1 ≤ ψ₁.rank)]
    have hz1 : g 1 * (frobPow F L (1 - 1) (frobPow F L 1 (f θ)) - frobPow F L 1 (f θ)) +
        g 1 * (frobPow F L (1 - 1) (f θ) - f θ) = 0 := by simp [frobPow_zero]
    rw [hz1, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 := (Finset.mem_Icc.mp hj).1; dsimp [g, μ₄, f]
    simp only [map_neg, mul_neg, map_mul, map_sub, map_add, algHom_frobPow]
    rw [frobPow_frobPow_of_add (by omega : j - 2 + 1 = j - 1),
      frobPow_frobPow_of_add (by omega : j - 2 + 3 = j + 1),
      frobPow_frobPow_of_add (by omega : j - 1 + 1 = j)]
    ring
  have hX2_eq : f (frobPow F K 2 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₄ -
      (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
        f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - l - 1) (ν₄ l)) -
      (∑ j ∈ Finset.Icc 1 ψ₁.rank,
        f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ₃) + μ₂ =
      frobPow F L 2 c * f (frobPow F K 1 ξr₂ * (frobPow F K 2 θ - θ)) := by
    rw [htel_x2]
    have hμ3_sub : (∑ i ∈ Finset.Icc 1 ψ₁.rank,
        f (frobPow F K 1 (ψ₁.atT.coeff i)) * frobPow F L (i - 1) μ₃) =
        ∑ i ∈ Finset.Icc 1 ψ₁.rank, f (frobPow F K 1 (ψ₁.atT.coeff i)) *
          (frobPow F L (i - 1) B₀ - ∑ j ∈ Finset.Icc 1 ψ₁.rank,
            f (frobPow F K (i + 1) (ψ₁.atT.coeff j) * frobPow F K (i + j + 1) ξr₂) *
              frobPow F L (j + i - 1) c) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi1 := (Finset.mem_Icc.mp hi).1
      congr 1; dsimp only [μ₃]; rw [map_add, map_sum, sub_eq_add_neg]; congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj1 := (Finset.mem_Icc.mp hj).1
      dsimp only [μ₄, f]
      simp only [map_mul, map_neg, mul_neg, algHom_frobPow]
      simp_rw [frobPow_frobPow_of_add (by omega : i - 1 + 2 = i + 1),
        frobPow_frobPow_of_add (by omega : i - 1 + (j - 1) = j + i - 2),
        frobPow_frobPow_of_add (by omega : j + i - 2 + 1 = j + i - 1),
        frobPow_frobPow_of_add (by omega : j + i - 2 + 3 = i + j + 1)]
      ring
    rw [hμ3_sub]; dsimp only [μ₂]; ring
  have hν3_tel : f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₃ +
      resU4 (ψ₁.rank - 2) -
      (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
        f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (ν₃ l)) =
      (∑ i ∈ Finset.Icc 2 ψ₁.rank,
        f (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ)) * frobPow F L (i - 2) μ₃) -
      ∑ j ∈ Finset.Icc 3 ψ₁.rank,
        f (ψ₁.atT.coeff j * (frobPow F K (j - 1) θ - θ) * (frobPow F K (j - 2) θ - θ)) *
          frobPow F L (j - 3) μ₄ := by
    have hν3_split : (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
        f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (ν₃ l)) =
        -(∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          (f (ψ₁.atT.coeff j) * frobPow F L (j - 2) μ₃) *
            (frobPow F L (j - l) (f θ) - frobPow F L (j - l - 1) (f θ))) -
        ∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1)) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_Icc.mp hl; have := Finset.mem_Icc.mp hj
      dsimp [ν₃, f]
      simp only [map_sub, mul_sub, map_neg, mul_neg, map_mul, algHom_frobPow]
      rw [frobPow_frobPow_of_add (by omega : j - l - 1 + (l - 1) = j - 2),
        frobPow_frobPow_of_add (by omega : j - l - 1 + 1 = j - l)]
      ring
    have hμ3_tel : f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₃ +
        (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          (f (ψ₁.atT.coeff j) * frobPow F L (j - 2) μ₃) *
            (frobPow F L (j - l) (f θ) - frobPow F L (j - l - 1) (f θ))) =
        ∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ)) * frobPow F L (i - 2) μ₃ := by
      let g₃ : ℕ → L := fun j ↦ f (ψ₁.atT.coeff j) * frobPow F L (j - 2) μ₃
      have htop₃ : f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₃ =
          g₃ ψ₁.rank * (frobPow F L 1 (f θ) - f θ) := by
        dsimp [g₃]
        rw [coeff_rank_of_isMonic hψ₁, map_one, one_mul, map_sub, algHom_frobPow]; ring
      rw [htop₃, add_comm, telescoping_double_sum ψ₁.rank hr1_ge g₃ (f θ),
        sum_Icc_succ_bot _ (by omega : 1 ≤ ψ₁.rank)]
      simp only [Nat.sub_self, frobPow_zero, sub_self, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [g₃]; rw [map_mul, map_sub, algHom_frobPow]; ring
    have hres_tel : resU4 (ψ₁.rank - 2) +
        (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1))) =
        -(∑ j ∈ Finset.Icc 3 ψ₁.rank,
          f (ψ₁.atT.coeff j * (frobPow F K (j - 1) θ - θ) * (frobPow F K (j - 2) θ - θ)) *
            frobPow F L (j - 3) μ₄) := by
      have hres_eq : ∀ m : ℕ, resU4 m =
          if m = 0 then 0 else -(f (frobPow F K 1 θ - θ) *
            (frobPow F L (m + 1) (f θ) + frobPow F L m (f θ) - frobPow F L 1 (f θ) - f θ) *
            frobPow F L (m - 1) μ₄) := fun m ↦ by
        dsimp only [resU4]; simp_rw [← Finset.mul_sum]; dsimp only [ν₄]
        have hc := resU4_sum_closed (F := F) (L := L) (f θ) μ₄ m
        have hsub : frobPow F L 2 (f θ) - f θ = f (frobPow F K 2 θ - θ) := by
          rw [map_sub, algHom_frobPow]
        simp_rw [neg_mul] at hc; rw [hsub] at hc; rw [hc]; split_ifs <;> ring
      have h1 (l : ℕ) (hl : l ∈ Finset.Icc 2 (ψ₁.rank - 2)) :
          (∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
            f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1))) =
          ∑ j ∈ Finset.Icc 3 ψ₁.rank,
            if l < j then f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1))
            else 0 := by
        have hl' := Finset.mem_Icc.mp hl
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
      have hsum_comm : (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1))) =
          ∑ j ∈ Finset.Icc 3 ψ₁.rank, ∑ l ∈ Finset.Icc 2 (min (j - 1) (ψ₁.rank - 2)),
            f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1)) := by
        rw [sum_Icc_succ_bot _ (by omega : 1 ≤ ψ₁.rank - 2),
          show resU4 (1 - 1) = 0 from (hres_eq 0).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h),
          Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add,
          Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have := Finset.mem_Icc.mp hj
        rw [← Finset.sum_filter, show (Finset.Icc 2 (ψ₁.rank - 2)).filter (· < j) =
          Finset.Icc 2 (min (j - 1) (ψ₁.rank - 2)) from by ext l; simp; omega]
      rw [hsum_comm]
      have htop_j : resU4 (ψ₁.rank - 2) + ∑ j ∈ Finset.Icc 3 ψ₁.rank,
          ∑ l ∈ Finset.Icc 2 (min (j - 1) (ψ₁.rank - 2)),
            f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1)) =
          ∑ j ∈ Finset.Icc 3 ψ₁.rank, ∑ l ∈ Finset.Icc 2 (j - 1),
            f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1)) := by
        have hsp : ∀ F' : ℕ → L, (∑ j ∈ Finset.Icc 3 ψ₁.rank, F' j) =
            (∑ j ∈ Finset.Icc 3 (ψ₁.rank - 1), F' j) + F' ψ₁.rank := fun F' ↦ by
          have h := Finset.sum_Icc_succ_top (f := F') (by omega : 3 ≤ (ψ₁.rank - 1) + 1)
          rwa [Nat.sub_add_cancel (by omega)] at h
        rw [hsp, hsp]
        have hlt_j : ∀ j ∈ Finset.Icc 3 (ψ₁.rank - 1), min (j - 1) (ψ₁.rank - 2) = j - 1 :=
          fun j hj ↦ min_eq_left (by have := Finset.mem_Icc.mp hj; omega)
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [hlt_j j hj]]
        have htop_min : min (ψ₁.rank - 1) (ψ₁.rank - 2) = ψ₁.rank - 2 := min_eq_right (by omega)
        rw [htop_min, show Finset.Icc 2 (ψ₁.rank - 1) =
            Finset.Icc 2 (ψ₁.rank - 2) ∪ {ψ₁.rank - 1} from by
              ext l; simp; omega,
          Finset.sum_union (by simp; omega), Finset.sum_singleton, coeff_rank_of_isMonic hψ₁,
          map_one, one_mul, show ψ₁.rank - (ψ₁.rank - 1) - 1 = 0 by omega, frobPow_zero,
          show ψ₁.rank - 1 - 1 = ψ₁.rank - 2 by omega]; abel
      rw [htop_j, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj3 := (Finset.mem_Icc.mp hj).1
      have hterm_l : ∀ l ∈ Finset.Icc 2 (j - 1),
          f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (resU4 (l - 1)) =
          -(f (ψ₁.atT.coeff j) * frobPow F L (j - 3) μ₄ *
            ((frobPow F L (j - 1 - l + 1) (f θ) - frobPow F L (j - 1 - l) (f θ)) *
             (frobPow F L (j - 1) (f θ) + frobPow F L (j - 1 - 1) (f θ) -
              frobPow F L (j - 1 - l + 1) (f θ) - frobPow F L (j - 1 - l) (f θ)))) := by
        intro l hl; have hl' := Finset.mem_Icc.mp hl
        rw [hres_eq (l - 1), ite_eq_right_iff.mpr (fun h ↦ by omega)]
        dsimp only [f]
        simp only [map_neg, mul_neg, map_mul, map_sub, map_add, algHom_frobPow]
        rw [frobPow_frobPow_of_add (by omega : j - l - 1 + (l - 1 - 1) = j - 3),
          frobPow_frobPow_of_add (by omega : j - l - 1 + 1 = j - 1 - l + 1),
          frobPow_frobPow_of_add (by omega : j - l - 1 + (l - 1 + 1) = j - 1),
          frobPow_frobPow_of_add (by omega : j - l - 1 + (l - 1) = j - 1 - 1),
          show j - l - 1 = j - 1 - l by omega]
        ring
      rw [Finset.sum_congr rfl hterm_l, Finset.sum_neg_distrib, ← Finset.mul_sum,
        triple_theta_telescoping (f θ) (by omega : 2 ≤ j - 1)]
      dsimp only [f]
      simp only [show j - 1 - 1 = j - 2 by omega, map_mul, map_sub, algHom_frobPow]; ring
    rw [hν3_split]; rw [show ∀ a b c' d' : L, a + b - (-c' - d') = (a + c') + (b + d') from
      fun _ _ _ _ ↦ by abel, hμ3_tel, hres_tel]; ring
  have hP_decomp : P =
      (∑ i ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * (frobPow F K (i + 1) θ - frobPow F K (i - 1) θ) *
          frobPow F K i ξr₂) * X ^ (i + 1)) +
      (∑ i ∈ Finset.Icc 2 ψ₁.rank,
        C (-(ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ) * (frobPow F K (i - 2) θ - θ) *
          frobPow F K i ξr₂)) * X ^ (i - 2)) +
      (-∑ i ∈ Finset.Icc 2 ψ₁.rank,
        C (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ) * frobPow F K i ξr₂) * X ^ (i - 2) *
          (C b₁ * X + C b₂ * X ^ 2)) +
      (∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K i (ψ₁.atT.coeff j) * frobPow F K (i + j) ξr₂) *
          X ^ (i + j - 2) * (C θ + C b₁ * X + C b₂ * X ^ 2)) -
      (∑ i ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i) * X ^ i) * T₂ -
      ψ₁.atT * T₃ := by
    let ψ₁s := ∑ i ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i) * (X : FrobeniusSkewPoly F K) ^ i
    let ψ₂m : FrobeniusSkewPoly F K := C b₁ * X + C b₂ * X ^ 2
    have hψ1_sp : ψ₁.atT = C θ + ψ₁s := drinfeld_atT_sum_Icc ψ₁
    have hψ2_sp : ψ₂.atT = C θ + ψ₂m + X ^ 3 := by
      rw [drinfeld_atT_sum_Icc ψ₂, hr₂, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hcr₂, C_one, one_mul, pow_one]; dsimp [ψ₂m, b₁, b₂]; abel
    have hT1_mid : T₁ * (ψ₂m + X ^ 3) = ψ₁s * V22 := by
      have hV22_exp : V22 = C ξr₂ * (C (frobPow F K 1 b₁) * X ^ 2 +
          C (frobPow F K 1 b₂) * X ^ 3 + X ^ 4) := by
        dsimp [V22]; rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          hcr₂, map_one, C_one, one_mul]; simp only [b₁, b₂, Nat.reduceAdd]; abel
      dsimp [T₁, ψ₁s]; rw [hV22_exp, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ψ₂m, mul_add]
      simp_rw [show ∀ (x y : K) (p : FrobeniusSkewPoly F K), C x * (C y * p) = C (x * y) * p from
          fun x y p ↦ by rw [← mul_assoc, C_mul],
        C_mul_X_pow_mul_C_mul_X_pow, C_mul_X_pow_mul_C_mul_X]
      rw [show C (ψ₁.atT.coeff i * frobPow F K i ξr₂) * (X : FrobeniusSkewPoly F K) ^ (i + 1) *
          X ^ 3 = C (ψ₁.atT.coeff i * frobPow F K i ξr₂) * X ^ (i + 4) by
          rw [mul_assoc, ← pow_add]]
      simp only [map_mul, frobPow_frobPow_of_add (rfl : i + 1 = i + 1), mul_assoc,
        show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega]
    have hT3_x3 : T₃ * (X : FrobeniusSkewPoly F K) ^ 3 = ψ₁s * T₁ := by
      dsimp [T₃, T₁, ψ₁s]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 := (Finset.mem_Icc.mp hi).1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [mul_assoc (C _), ← pow_add, C_mul_X_pow_mul_C_mul_X_pow, map_mul (frobPow F K i),
        ← frobPow_frobPow_of_add (rfl : i + j = i + j) ξr₂,
        mul_assoc, show i + j - 2 + 3 = i + (j + 1) by omega]
    have hGrp1 : (T₁ * C θ - C θ * T₁) + T₂ * (X : FrobeniusSkewPoly F K) ^ 3 =
        ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          C (ψ₁.atT.coeff i * (frobPow F K (i + 1) θ - frobPow F K (i - 1) θ) *
            frobPow F K i ξr₂) * X ^ (i + 1) := by
      dsimp [T₁, T₂]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, neg_mul, Finset.sum_mul,
        ← sub_eq_add_neg, sum_Icc_succ_bot _ (by omega : 1 ≤ ψ₁.rank), add_sub_assoc]
      have hbot : (C (ψ₁.atT.coeff 1 * frobPow F K 1 ξr₂) * X ^ (1 + 1) * C θ -
          C θ * (C (ψ₁.atT.coeff 1 * frobPow F K 1 ξr₂) * X ^ (1 + 1)) :
            FrobeniusSkewPoly F K) =
          C (ψ₁.atT.coeff 1 * (frobPow F K (1 + 1) θ - frobPow F K (1 - 1) θ) *
            frobPow F K 1 ξr₂) * X ^ (1 + 1) := by
        rw [mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul, ← mul_assoc (C θ), ← C_mul,
          ← sub_mul, ← C_sub, frobPow_zero]; congr 2; ring
      rw [sum_Icc_succ_bot _ (by omega : 1 ≤ ψ₁.rank), hbot]
      congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 := (Finset.mem_Icc.mp hi).1
      rw [mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul, ← mul_assoc (C θ), ← C_mul,
        mul_assoc (C _), ← pow_add, show i - 2 + 3 = i + 1 by omega, ← sub_mul, ← sub_mul,
        ← C_sub, ← C_sub]; congr 2; ring
    have hGrp4 : T₂ * C θ - C θ * T₂ = ∑ i ∈ Finset.Icc 2 ψ₁.rank,
        C (-(ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ) * (frobPow F K (i - 2) θ - θ) *
          frobPow F K i ξr₂)) * X ^ (i - 2) := by
      dsimp [T₂]; rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, sub_neg_eq_add,
        add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc (C θ), ← C_mul, mul_assoc (C _), tau_pow_mul_C, ← mul_assoc (C _),
        ← C_mul, ← sub_mul, ← C_sub]; congr 2; ring
    have hP_alg : P = (T₁ * C θ - C θ * T₁ + T₂ * X ^ 3) + (T₂ * C θ - C θ * T₂) +
        T₂ * ψ₂m + T₃ * (C θ + ψ₂m) - ψ₁s * T₂ - ψ₁.atT * T₃ := by
      dsimp only [P, U]; rw [hψ2_sp]; conv_lhs => rw [hψ1_sp]
      have h1 : -(V22 * (C θ + ψ₂m + X ^ 3) - C θ * V22) +
          ((V22 + T₁ + T₂ + T₃) * (C θ + ψ₂m + X ^ 3) -
            (C θ + ψ₁s) * (V22 + T₁ + T₂ + T₃)) =
          T₁ * C θ - C θ * T₁ + (T₁ * (ψ₂m + X ^ 3) - ψ₁s * V22) + (T₂ * C θ - C θ * T₂) +
          T₂ * ψ₂m + T₂ * X ^ 3 + T₃ * (C θ + ψ₂m) + (T₃ * X ^ 3 - ψ₁s * T₁) -
          ψ₁s * T₂ - (C θ + ψ₁s) * T₃ := by
        simp only [add_mul, mul_add]; abel
      rw [h1, hT1_mid, hT3_x3, sub_self, sub_self, add_zero, add_zero, ← hψ1_sp]; abel
    rw [hP_alg, hGrp1, hGrp4]
    dsimp only [T₂, ψ₂m, T₃, ψ₁s]
    rw [neg_mul, Finset.sum_mul]
    congr 1; congr 1; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by rw [← add_assoc]
  have hX1_scalar : evalLinearHom F K L P c =
      -(f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₃ + resU4 (ψ₁.rank - 2) -
        (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
          f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (ν₃ l)) -
        ∑ p ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff p) * frobPow F L (p - 1) μ₂) := by
    rw [show -(f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₃ + resU4 (ψ₁.rank - 2) -
          (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), ∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
            f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (ν₃ l)) -
          ∑ p ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff p) * frobPow F L (p - 1) μ₂) =
        -((∑ i ∈ Finset.Icc 2 ψ₁.rank,
            f (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ)) * frobPow F L (i - 2) μ₃) -
          ∑ j ∈ Finset.Icc 3 ψ₁.rank,
            f (ψ₁.atT.coeff j * (frobPow F K (j - 1) θ - θ) * (frobPow F K (j - 2) θ - θ)) *
              frobPow F L (j - 3) μ₄) +
        ∑ p ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff p) * frobPow F L (p - 1) μ₂ by
      rw [← hν3_tel]; ring]
    have hμ2_expand : (∑ p ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff p) * frobPow F L (p - 1) μ₂) =
        (∑ p ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * (frobPow F K (p + 1) θ - frobPow F K (p - 1) θ) *
            frobPow F K p ξr₂) * frobPow F L (p + 1) c) +
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i)) *
            frobPow F L (p + i - 2) B₀) -
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            frobPow F K (p + i) (ψ₁.atT.coeff j) * frobPow F K (p + i + j) ξr₂) *
            frobPow F L (p + i + j - 2) c) +
        ∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 1) θ + frobPow F K (p + i - 2) θ -
              frobPow F K p θ - frobPow F K (p - 1) θ) *
            frobPow F K (p + i) ξr₂) * frobPow F L (p + i - 2) c := by
      have hstep (p : ℕ) (hp : p ∈ Finset.Icc 1 ψ₁.rank) :
          f (ψ₁.atT.coeff p) * frobPow F L (p - 1) μ₂ =
            f (ψ₁.atT.coeff p * (frobPow F K (p + 1) θ - frobPow F K (p - 1) θ) *
              frobPow F K p ξr₂) * frobPow F L (p + 1) c +
            ((∑ i ∈ Finset.Icc 1 ψ₁.rank,
              f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i)) *
                frobPow F L (p + i - 2) B₀) -
             ∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
              f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
                frobPow F K (p + i) (ψ₁.atT.coeff j) * frobPow F K (p + i + j) ξr₂) *
                frobPow F L (p + i + j - 2) c) +
            ∑ i ∈ Finset.Icc 2 ψ₁.rank,
              f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
                (frobPow F K (p + i - 1) θ + frobPow F K (p + i - 2) θ -
                  frobPow F K p θ - frobPow F K (p - 1) θ) *
                frobPow F K (p + i) ξr₂) * frobPow F L (p + i - 2) c := by
        have hp1 := (Finset.mem_Icc.mp hp).1
        dsimp only [μ₂, f]
        simp only [map_add, map_sub, map_sum, map_mul, mul_add, mul_sub, Finset.mul_sum,
          algHom_frobPow]
        congr 1
        · congr 1
          · simp_rw [frobPow_frobPow_of_add (by omega : p - 1 + 2 = p + 1),
              frobPow_frobPow_of_add (by omega : p - 1 + 1 = p)]
            ring
          · rw [Finset.sum_sub_distrib]; congr 1
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi1 := (Finset.mem_Icc.mp hi).1
              simp_rw [frobPow_frobPow_of_add (by omega : p - 1 + 1 = p),
                frobPow_frobPow_of_add (by omega : p - 1 + (i - 1) = p + i - 2)]
              ring
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi1 := (Finset.mem_Icc.mp hi).1
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj1 := (Finset.mem_Icc.mp hj).1
              simp_rw [frobPow_frobPow_of_add (by omega : p - 1 + 1 = p),
                frobPow_frobPow_of_add (by omega : p - 1 + (i + 1) = p + i),
                frobPow_frobPow_of_add (by omega : p - 1 + (i + j + 1) = p + i + j),
                frobPow_frobPow_of_add (by omega : p - 1 + (j + i - 1) = p + i + j - 2)]
              ring
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi2 := (Finset.mem_Icc.mp hi).1
          simp_rw [frobPow_frobPow_of_add (by omega : p - 1 + 1 = p),
            frobPow_frobPow_of_add (by omega : p - 1 + i = p + i - 1),
            frobPow_frobPow_of_add (by omega : p - 1 + (i - 1) = p + i - 2),
            frobPow_frobPow_of_add (by omega : p - 1 + (i + 1) = p + i)]
          ring
      rw [Finset.sum_congr rfl hstep]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel
    have hμ3_expand : (∑ i ∈ Finset.Icc 2 ψ₁.rank,
        f (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ)) * frobPow F L (i - 2) μ₃) =
        (∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ)) * frobPow F L (i - 2) B₀) -
        ∑ p ∈ Finset.Icc 2 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff j) *
            (frobPow F K (p - 1) θ - θ) * frobPow F K (p + j) ξr₂) *
            frobPow F L (p + j - 2) c := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 := (Finset.mem_Icc.mp hi).1
      dsimp only [μ₃]; rw [map_add, mul_add]; congr 1
      rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1; dsimp only [μ₄, f]
      simp only [map_mul, map_neg, mul_neg, map_sub, algHom_frobPow]
      simp_rw [frobPow_frobPow_of_add (by omega : i - 2 + 2 = i),
        frobPow_frobPow_of_add (by omega : i - 2 + (j - 1) = i + j - 3),
        frobPow_frobPow_of_add (by omega : i + j - 3 + 1 = i + j - 2),
        frobPow_frobPow_of_add (by omega : i + j - 3 + 3 = i + j)]
      ring
    rw [hP_decomp]
    simp only [map_sub (evalLinearHom F K L), map_add (evalLinearHom F K L),
      LinearMap.sub_apply, LinearMap.add_apply, map_sum (evalLinearHom F K L),
      LinearMap.sum_apply, map_neg (evalLinearHom F K L), LinearMap.neg_apply]
    have ev1 : (∑ i ∈ Finset.Icc 1 ψ₁.rank, evalLinearHom F K L
        (C (ψ₁.atT.coeff i * (frobPow F K (i + 1) θ - frobPow F K (i - 1) θ) *
          frobPow F K i ξr₂) * X ^ (i + 1)) c) =
        ∑ p ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * (frobPow F K (p + 1) θ - frobPow F K (p - 1) θ) *
            frobPow F K p ξr₂) * frobPow F L (p + 1) c :=
      Finset.sum_congr rfl fun i _ ↦ by rw [evalLinearHom_C_mul_X_pow]; dsimp [f]; ring
    have ev2 : (∑ i ∈ Finset.Icc 2 ψ₁.rank, evalLinearHom F K L
        (C (-(ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ) * (frobPow F K (i - 2) θ - θ) *
          frobPow F K i ξr₂)) * X ^ (i - 2)) c) =
        ∑ j ∈ Finset.Icc 3 ψ₁.rank,
          f (ψ₁.atT.coeff j * (frobPow F K (j - 1) θ - θ) * (frobPow F K (j - 2) θ - θ)) *
            frobPow F L (j - 3) μ₄ := by
      rw [sum_Icc_succ_bot _ (by omega : 2 ≤ ψ₁.rank)]
      have hbot2 : evalLinearHom F K L
          (C (-(ψ₁.atT.coeff 2 * (frobPow F K (2 - 1) θ - θ) * (frobPow F K (2 - 2) θ - θ) *
            frobPow F K 2 ξr₂)) * X ^ (2 - 2)) c = 0 := by simp [frobPow_zero]
      rw [hbot2, zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj3 := (Finset.mem_Icc.mp hj).1; dsimp only [μ₄, f]
      rw [evalLinearHom_C_mul_X_pow]
      simp only [map_neg, mul_neg, map_mul, map_sub, algHom_frobPow]
      rw [frobPow_frobPow_of_add (by omega : j - 3 + 1 = j - 2),
        frobPow_frobPow_of_add (by omega : j - 3 + 3 = j)]
      ring
    have ev3 : -(∑ i ∈ Finset.Icc 2 ψ₁.rank, evalLinearHom F K L
        (C (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ) * frobPow F K i ξr₂) * X ^ (i - 2) *
          (C b₁ * X + C b₂ * X ^ 2)) c) =
        -(∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ)) * frobPow F L (i - 2) B₀) := by
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 := (Finset.mem_Icc.mp hi).1
      rw [mul_add, C_mul_X_pow_mul_C_mul_X, C_mul_X_pow_mul_C_mul_X_pow, map_add,
        LinearMap.add_apply, evalLinearHom_C_mul_X_pow, evalLinearHom_C_mul_X_pow]
      dsimp only [B₀, f]
      simp only [map_add, map_mul, map_sub, algHom_frobPow]
      simp_rw [frobPow_frobPow_of_add (by omega : i - 2 + 1 = i - 1),
        frobPow_frobPow_of_add (by omega : i - 2 + 2 = i)]
      simp_rw [show i - 2 + 1 = i - 1 by omega]
      simp_rw [show i - 2 + 2 = i by omega]
      ring
    have ev4 : (∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank, evalLinearHom F K L
        (C (ψ₁.atT.coeff i * frobPow F K i (ψ₁.atT.coeff j) * frobPow F K (i + j) ξr₂) *
          X ^ (i + j - 2) * (C θ + C b₁ * X + C b₂ * X ^ 2)) c) =
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 2) θ) * frobPow F K (p + i) ξr₂) *
            frobPow F L (p + i - 2) c) +
        ∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i)) *
            frobPow F L (p + i - 2) B₀ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 := (Finset.mem_Icc.mp hp).1
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 := (Finset.mem_Icc.mp hi).1
      rw [mul_add, mul_add, C_mul_X_pow_mul_C, C_mul_X_pow_mul_C_mul_X,
        C_mul_X_pow_mul_C_mul_X_pow, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        evalLinearHom_C_mul_X_pow, evalLinearHom_C_mul_X_pow, evalLinearHom_C_mul_X_pow]
      dsimp only [B₀, f]
      simp only [map_add, map_mul, algHom_frobPow]
      simp_rw [frobPow_frobPow_of_add (by omega : p + i - 2 + 1 = p + i - 1),
        frobPow_frobPow_of_add (by omega : p + i - 2 + 2 = p + i)]
      simp_rw [show p + i - 2 + 1 = p + i - 1 by omega]
      simp_rw [show p + i - 2 + 2 = p + i by omega]
      ring
    have ev5 : evalLinearHom F K L
        ((∑ i ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i) * X ^ i) * T₂) c =
        -(∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 1) θ - frobPow F K p θ) *
            frobPow F K (p + i) ξr₂) * frobPow F L (p + i - 2) c) := by
      dsimp only [T₂]
      rw [mul_neg, map_neg (evalLinearHom F K L), LinearMap.neg_apply, Finset.sum_mul, map_sum,
        LinearMap.sum_apply]
      congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 := (Finset.mem_Icc.mp hp).1
      rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 := (Finset.mem_Icc.mp hi).1
      rw [C_mul_X_pow_mul_C_mul_X_pow, evalLinearHom_C_mul_X_pow,
        show p + (i - 2) = p + i - 2 by omega]
      dsimp only [f]; simp only [map_mul, map_sub, algHom_frobPow]
      rw [frobPow_frobPow_of_add (by omega : p + (i - 1) = p + i - 1),
        frobPow_frobPow_of_add (rfl : p + i = p + i)]
      ring
    have ev6 : evalLinearHom F K L (ψ₁.atT * T₃) c =
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) * θ *
            frobPow F K (p + i) ξr₂) * frobPow F L (p + i - 2) c) +
        ∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            frobPow F K (p + i) (ψ₁.atT.coeff j) * frobPow F K (p + i + j) ξr₂) *
            frobPow F L (p + i + j - 2) c := by
      conv_lhs => rw [drinfeld_atT_sum_Icc ψ₁]
      rw [add_mul, map_add, LinearMap.add_apply]; congr 1
      · dsimp only [T₃]
        rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc (C θ), ← C_mul, evalLinearHom_C_mul_X_pow]
        dsimp only [f]; simp only [map_mul, algHom_frobPow]; ring
      · dsimp only [T₃]
        rw [Finset.sum_mul, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 := (Finset.mem_Icc.mp hp).1
        rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 := (Finset.mem_Icc.mp hi).1
        rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        rw [C_mul_X_pow_mul_C_mul_X_pow, evalLinearHom_C_mul_X_pow,
          show p + (i + j - 2) = p + i + j - 2 by omega]
        dsimp only [f]; simp only [map_mul, algHom_frobPow]
        rw [frobPow_frobPow_of_add (rfl : p + i = p + i),
          frobPow_frobPow_of_add (by omega : p + (i + j) = p + i + j)]
        ring
    have hrem5_pair :
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 2) θ - θ) * frobPow F K (p + i) ξr₂) *
            frobPow F L (p + i - 2) c) +
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 1) θ - frobPow F K p θ) * frobPow F K (p + i) ξr₂) *
            frobPow F L (p + i - 2) c) =
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 1) θ + frobPow F K (p + i - 2) θ -
              frobPow F K p θ - frobPow F K (p - 1) θ) * frobPow F K (p + i) ξr₂) *
            frobPow F L (p + i - 2) c) +
        ∑ p ∈ Finset.Icc 2 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff j) *
            (frobPow F K (p - 1) θ - θ) * frobPow F K (p + j) ξr₂) *
            frobPow F L (p + j - 2) c := by
      have hpad1 : ∀ F' : ℕ → ℕ → L, (∀ p, F' p 1 = 0) →
          (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 2 ψ₁.rank, F' p i) =
            ∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank, F' p i := fun F' h0 ↦
        Finset.sum_congr rfl fun p _ ↦ by
          rw [sum_Icc_succ_bot _ (by omega : 1 ≤ ψ₁.rank), h0 p, zero_add]
      have hpad2 : ∀ F' : ℕ → ℕ → L, (∀ j, F' 1 j = 0) →
          (∑ p ∈ Finset.Icc 2 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank, F' p j) =
            ∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank, F' p j := fun F' h0 ↦ by
        rw [sum_Icc_succ_bot _ (by omega : 1 ≤ ψ₁.rank), Finset.sum_eq_zero fun j _ ↦ h0 j,
          zero_add]
      rw [hpad1 _ (fun p ↦ by simp [show p + 1 - 1 = p by omega]),
        hpad1 _ (fun p ↦ by simp [show p + 1 - 1 = p by omega, show p + 1 - 2 = p - 1 by omega]),
        hpad2 _ (fun j ↦ by simp),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, map_sub, map_add]; ring
    have hth_sub : (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
        f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
          frobPow F K (p + i - 2) θ * frobPow F K (p + i) ξr₂) *
          frobPow F L (p + i - 2) c) -
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) * θ *
            frobPow F K (p + i) ξr₂) * frobPow F L (p + i - 2) c) =
        ∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 2) θ - θ) * frobPow F K (p + i) ξr₂) *
            frobPow F L (p + i - 2) c := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, map_sub]; ring
    have hcomb : (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
        f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
          frobPow F K (p + i - 2) θ * frobPow F K (p + i) ξr₂) *
          frobPow F L (p + i - 2) c) +
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 1) θ - frobPow F K p θ) * frobPow F K (p + i) ξr₂) *
            frobPow F L (p + i - 2) c) -
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) * θ *
            frobPow F K (p + i) ξr₂) * frobPow F L (p + i - 2) c) =
        (∑ p ∈ Finset.Icc 1 ψ₁.rank, ∑ i ∈ Finset.Icc 2 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff i) *
            (frobPow F K (p + i - 1) θ + frobPow F K (p + i - 2) θ -
              frobPow F K p θ - frobPow F K (p - 1) θ) * frobPow F K (p + i) ξr₂) *
            frobPow F L (p + i - 2) c) +
        ∑ p ∈ Finset.Icc 2 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
          f (ψ₁.atT.coeff p * frobPow F K p (ψ₁.atT.coeff j) *
            (frobPow F K (p - 1) θ - θ) * frobPow F K (p + j) ξr₂) *
            frobPow F L (p + j - 2) c := by
      rw [show ∀ a b c' : L, a + b - c' = (a - c') + b from fun _ _ _ ↦ by abel,
        hth_sub, hrem5_pair]
    rw [ev1, ev2, ev3, ev4, ev5, ev6, hμ2_expand, hμ3_expand]
    rw [show ∀ a b c' d e f' g h : L, a + b + -c' + (d + e) - -f' - (g + h) =
        (a + b - c' + e - h) + (d + f' - g) from fun _ _ _ _ _ _ _ _ ↦ by abel, hcomb]
    abel
  exact ⟨hX2_eq, hX1_scalar⟩

end Example10_1Algebra

end Papers.arxiv_2606_14399

end
