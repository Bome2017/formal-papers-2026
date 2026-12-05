module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, "Generalized Frobenius
   Partitions Modulo Powers of $2$", arXiv:2609.11813, https://arxiv.org/abs/2609.11813. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11813/README.md.
-/

public import Papers.arxiv_2609_11813.EighteenColors

/-!
# Sharpness Witness for $c\phi_{18}(6 n + 1) \pmod{16}$ at $n = 3$ ($6 n + 1 = 19$)

This module formalizes the sharpness computation in Section 1 / Section 4
(`frobenius.tex:229-235`) of Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of
$2$* (`arXiv:2609.11813`), proving that the modulus $16$ in Theorem `thm:strong` is best possible
on the progression $6 n + 1$.

## Main declarations

* `Papers.arxiv_2609_11813.cphi_18_19_eq`: exact evaluation
  $c\phi_{18}(19) = 1201156217053086096$.
* `Papers.arxiv_2609_11813.cphi_18_19_mod_32`: $c\phi_{18}(19) \equiv 16 \pmod{32}$.
* `Papers.arxiv_2609_11813.coeff_three_four_unsignedPentagonalSeries`:
  $[q^3]\bigl(4 \sum_{r \in \mathbb{Z}} q^{r(3r-1)/2}\bigr) = 0$.
* `Papers.arxiv_2609_11813.dissect_six_one_cphi_18_ne_zmod_32`:
  Theorem `thm:strong` fails modulo $32$.

## Source correspondence

* `frobenius.tex:229-235`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11813

open PowerSeries Combinatorics _root_.PaperLib.PowerSeries

/-! ### Pure `List ℤ` Truncated Series Arithmetic -/

section TruncatedListArithmetic

private def lget : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => lget xs n

private def ladd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: ladd xs ys

private def lscale (c : ℤ) (xs : List ℤ) : List ℤ :=
  xs.map (c * ·)

private def lmulAux : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, x :: xs, ys =>
    if x = 0 then 0 :: lmulAux n xs ys
    else ladd (lscale x (ys.take (n + 1))) (0 :: lmulAux n xs ys)

private def ldot : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + ldot xs ys

private noncomputable def toPoly (xs : List ℤ) : ℤ⟦X⟧ :=
  mk (lget xs)

private lemma lget_eq_getElem : ∀ (xs : List ℤ) {n : ℕ} (hn : n < xs.length), lget xs n = xs[n]
  | _ :: _, 0, _ => rfl
  | _ :: xs, _ + 1, hn => lget_eq_getElem xs (Nat.lt_of_succ_lt_succ hn)

private lemma lget_map_range (g : ℕ → ℤ) (m n : ℕ) (hn : n < m) :
    lget ((List.range m).map g) n = g n := by
  rw [lget_eq_getElem _ (by simp [hn]), List.getElem_map, List.getElem_range]

private lemma lget_ladd (xs ys : List ℤ) (n : ℕ) :
    lget (ladd xs ys) n = lget xs n + lget ys n := by
  induction xs generalizing ys n with
  | nil => simp [ladd, lget]
  | cons x xs ih =>
    cases ys with
    | nil => simp [ladd, lget]
    | cons y ys =>
      cases n with
      | zero => rfl
      | succ n => exact ih ys n

private lemma lget_lscale (c : ℤ) (xs : List ℤ) (n : ℕ) :
    lget (lscale c xs) n = c * lget xs n := by
  induction xs generalizing n with
  | nil => simp [lscale, lget]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

private lemma toPoly_cons_zero (xs : List ℤ) : toPoly (0 :: xs) = X * toPoly xs := by
  ext n; cases n with
  | zero => simp [toPoly, lget]
  | succ n => simp [toPoly, lget, coeff_succ_X_mul]

private lemma toPoly_cons (x : ℤ) (xs : List ℤ) :
    toPoly (x :: xs) = C x + X * toPoly xs := by
  ext n; cases n with
  | zero => simp [toPoly, lget]
  | succ n =>
    rw [toPoly, coeff_mk, lget, map_add, coeff_C,
      ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul]
    rw [toPoly, coeff_mk]

private lemma toPoly_ladd (xs ys : List ℤ) : toPoly (ladd xs ys) = toPoly xs + toPoly ys := by
  ext n; simp [toPoly, lget_ladd]

private lemma toPoly_lscale (c : ℤ) (xs : List ℤ) : toPoly (lscale c xs) = C c * toPoly xs := by
  ext n; simp [toPoly, lget_lscale]

private lemma lget_take (xs : List ℤ) (m n : ℕ) (hn : n < m) :
    lget (xs.take m) n = lget xs n := by
  induction xs generalizing m n with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => rfl
      | succ n => exact ih m n (Nat.lt_of_succ_lt_succ hn)

private lemma x_pow_dvd_sub_take (N : ℕ) (xs : List ℤ) :
    (X : ℤ⟦X⟧) ^ N ∣ toPoly xs - toPoly (xs.take N) := by
  rw [X_pow_dvd_iff]; intro n hn
  simp [toPoly, lget_take xs N n hn]

private lemma x_pow_dvd_lmulAux (N : ℕ) (xs ys : List ℤ) :
    (X : ℤ⟦X⟧) ^ N ∣ toPoly xs * toPoly ys - toPoly (lmulAux N xs ys) := by
  induction N generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil =>
      have h0 : toPoly [] = 0 := by ext k; simp [toPoly, lget]
      simp [lmulAux, h0]
    | cons x xs =>
      have ih' : (X : ℤ⟦X⟧) ^ (n + 1) ∣
          X * toPoly xs * toPoly ys - toPoly (0 :: lmulAux n xs ys) := by
        rw [toPoly_cons_zero, pow_succ', mul_assoc, ← mul_sub]
        exact mul_dvd_mul_left X (ih xs)
      rw [toPoly_cons, add_mul]
      dsimp only [lmulAux]
      split_ifs with hx
      · subst hx; simp only [map_zero, zero_mul, zero_add]; exact ih'
      · simp only [toPoly_ladd, toPoly_lscale]
        have hd1 : (X : ℤ⟦X⟧) ^ (n + 1) ∣ C x * toPoly ys - C x * toPoly (ys.take (n + 1)) := by
          rw [← mul_sub]
          exact dvd_mul_of_dvd_right (x_pow_dvd_sub_take (n + 1) ys) _
        rw [show (C x * toPoly ys + X * toPoly xs * toPoly ys) -
            (C x * toPoly (ys.take (n + 1)) + toPoly (0 :: lmulAux n xs ys)) =
            (C x * toPoly ys - C x * toPoly (ys.take (n + 1))) +
              (X * toPoly xs * toPoly ys - toPoly (0 :: lmulAux n xs ys)) by ring]
        exact dvd_add hd1 ih'

private lemma x_pow_dvd_mul_of_dvd {A : Type*} [CommRing A] {N : ℕ} {a a' b b' : A⟦X⟧}
    (ha : (X : A⟦X⟧) ^ N ∣ a - a') (hb : (X : A⟦X⟧) ^ N ∣ b - b') :
    (X : A⟦X⟧) ^ N ∣ a * b - a' * b' := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private lemma x_pow_dvd_lmul_chain {N : ℕ} {f g : ℤ⟦X⟧} {xs ys : List ℤ}
    (hf : (X : ℤ⟦X⟧) ^ N ∣ f - toPoly xs) (hg : (X : ℤ⟦X⟧) ^ N ∣ g - toPoly ys) :
    (X : ℤ⟦X⟧) ^ N ∣ f * g - toPoly (lmulAux N xs ys) := by
  rw [show f * g - toPoly (lmulAux N xs ys) =
      (f * g - toPoly xs * toPoly ys) + (toPoly xs * toPoly ys - toPoly (lmulAux N xs ys)) by
        ring]
  exact dvd_add (x_pow_dvd_mul_of_dvd hf hg) (x_pow_dvd_lmulAux N xs ys)

end TruncatedListArithmetic

/-! ### Truncated Laurent Series Arithmetic for $\Theta(z, q)^9$ -/

section TruncatedLaurentArithmetic

private noncomputable def rowToLaurent (zOff : ℤ) : List ℤ → LaurentPolynomial ℤ
  | [] => 0
  | c :: cs => LaurentPolynomial.C c * LaurentPolynomial.T zOff + rowToLaurent (zOff + 1) cs

private def mget : List (List ℤ) → ℕ → List ℤ
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => mget rs n

private noncomputable def toMatSeries (zOff : ℤ) (rows : List (List ℤ)) :
    (LaurentPolynomial ℤ)⟦X⟧ :=
  mk fun n ↦ rowToLaurent zOff (mget rows n)

private def madd : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], rs => rs
  | rs, [] => rs
  | r1 :: rs1, r2 :: rs2 => ladd r1 r2 :: madd rs1 rs2

private def shiftTerm (dq a : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  (List.replicate dq [] ++ rows.map fun r ↦ List.replicate a 0 ++ r).take 20

private lemma rowToLaurent_ladd (zOff : ℤ) (r1 r2 : List ℤ) :
    rowToLaurent zOff (ladd r1 r2) = rowToLaurent zOff r1 + rowToLaurent zOff r2 := by
  induction r1 generalizing r2 zOff with
  | nil => simp [ladd, rowToLaurent]
  | cons a r1 ih =>
    cases r2 with
    | nil => simp [ladd, rowToLaurent]
    | cons b r2 => simp only [ladd, rowToLaurent, map_add, add_mul, ih]; ring

private lemma rowToLaurent_append (zOff : ℤ) (r1 r2 : List ℤ) :
    rowToLaurent zOff (r1 ++ r2) =
      rowToLaurent zOff r1 + rowToLaurent (zOff + r1.length) r2 := by
  induction r1 generalizing zOff with
  | nil => simp [rowToLaurent]
  | cons a r1 ih =>
    simp only [List.cons_append, rowToLaurent, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring_nf

private lemma rowToLaurent_replicate_zero (zOff : ℤ) (k : ℕ) :
    rowToLaurent zOff (List.replicate k 0) = 0 := by
  induction k generalizing zOff with
  | zero => simp [rowToLaurent]
  | succ k ih => simp [List.replicate_succ, rowToLaurent, ih]

private lemma rowToLaurent_replicate_append (zOff : ℤ) (a : ℕ) (r : List ℤ) :
    rowToLaurent zOff (List.replicate a 0 ++ r) = rowToLaurent (zOff + a) r := by
  rw [rowToLaurent_append, rowToLaurent_replicate_zero, zero_add, List.length_replicate]

private lemma rowToLaurent_append_replicate (zOff : ℤ) (r : List ℤ) (b : ℕ) :
    rowToLaurent zOff (r ++ List.replicate b 0) = rowToLaurent zOff r := by
  rw [rowToLaurent_append, rowToLaurent_replicate_zero, add_zero]

private lemma T_mul_rowToLaurent (d zOff : ℤ) (r : List ℤ) :
    LaurentPolynomial.T d * rowToLaurent zOff r = rowToLaurent (zOff + d) r := by
  induction r generalizing zOff with
  | nil => simp [rowToLaurent]
  | cons c cs ih =>
    simp only [rowToLaurent, mul_add, ih]
    rw [show LaurentPolynomial.T d * (LaurentPolynomial.C c * LaurentPolynomial.T zOff) =
        LaurentPolynomial.C c * (LaurentPolynomial.T d * LaurentPolynomial.T zOff) by ring,
      ← LaurentPolynomial.T_add, add_comm d zOff, add_assoc zOff 1 d, add_comm 1 d,
      ← add_assoc zOff d 1]

private lemma laurent_coeff_C_mul (c : ℤ) (f : LaurentPolynomial ℤ) (m : ℤ) :
    (LaurentPolynomial.C c * f).coeff m = c * f.coeff m := by
  rw [← LaurentPolynomial.smul_eq_C_mul]; rfl

private lemma rowToLaurent_coeff_eq_zero_of_lt {zOff m : ℤ} (hm : m < zOff) (r : List ℤ) :
    (rowToLaurent zOff r).coeff m = 0 := by
  induction r generalizing zOff with
  | nil => simp [rowToLaurent]
  | cons c cs ih =>
    simp only [rowToLaurent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      laurent_coeff_C_mul, LaurentPolynomial.T_apply,
      ite_eq_right (by omega : zOff ≠ m), mul_zero, zero_add]
    exact ih (by omega)

private lemma rowToLaurent_coeff_eq_zero_of_ge {zOff m : ℤ} (r : List ℤ)
    (hm : zOff + r.length ≤ m) :
    (rowToLaurent zOff r).coeff m = 0 := by
  induction r generalizing zOff with
  | nil => simp [rowToLaurent]
  | cons c cs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hm
    simp only [rowToLaurent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      laurent_coeff_C_mul, LaurentPolynomial.T_apply,
      ite_eq_right (by omega : zOff ≠ m), mul_zero, zero_add]
    exact ih (by omega)

private lemma coeff_zero_rowToLaurent_mul :
    ∀ (r1 r2 : List ℤ) (z1 z2 : ℤ),
      r1.length = r2.length → z1 + z2 + r1.length - 1 = 0 →
      (rowToLaurent z1 r1 * rowToLaurent z2 r2).coeff 0 = ldot r1 r2.reverse
  | [], r2, _, _, hlen, _ => by
    cases r2 with
    | nil => simp [rowToLaurent, ldot]
    | cons _ _ => simp at hlen
  | x :: xs, r2, z1, z2, hlen, hz => by
    induction r2 using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton ys y =>
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen hz
      have hlen' : xs.length = ys.length := by omega
      have hrev : (ys ++ [y]).reverse = y :: ys.reverse := by simp
      have hz2 : z2 + ys.length = -z1 := by omega
      have hrow1 : rowToLaurent z1 (x :: xs) =
          LaurentPolynomial.C x * LaurentPolynomial.T z1 + rowToLaurent (z1 + 1) xs := rfl
      have hrow2 : rowToLaurent z2 (ys ++ [y]) =
          rowToLaurent z2 ys + LaurentPolynomial.C y * LaurentPolynomial.T (-z1) := by
        rw [rowToLaurent_append, hz2]; simp [rowToLaurent]
      rw [hrow1, hrow2, hrev, ldot]
      have hexp :
          (LaurentPolynomial.C x * LaurentPolynomial.T z1 + rowToLaurent (z1 + 1) xs) *
            (rowToLaurent z2 ys + LaurentPolynomial.C y * LaurentPolynomial.T (-z1)) =
          LaurentPolynomial.C x * (LaurentPolynomial.T z1 * rowToLaurent z2 ys) +
          LaurentPolynomial.C (x * y) * (LaurentPolynomial.T z1 * LaurentPolynomial.T (-z1)) +
          rowToLaurent (z1 + 1) xs * rowToLaurent z2 ys +
          LaurentPolynomial.C y * (LaurentPolynomial.T (-z1) * rowToLaurent (z1 + 1) xs) := by
        rw [map_mul]; ring
      rw [hexp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
      have h1 : (LaurentPolynomial.C x * (LaurentPolynomial.T z1 * rowToLaurent z2 ys)).coeff 0 =
          0 := by
        rw [T_mul_rowToLaurent, laurent_coeff_C_mul,
          rowToLaurent_coeff_eq_zero_of_ge ys (by omega), mul_zero]
      have h2 : (LaurentPolynomial.C (x * y) *
          (LaurentPolynomial.T z1 * LaurentPolynomial.T (-z1))).coeff 0 = x * y := by
        rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one,
          LaurentPolynomial.C_apply]; simp
      have h3 : (rowToLaurent (z1 + 1) xs * rowToLaurent z2 ys).coeff 0 =
          ldot xs ys.reverse :=
        coeff_zero_rowToLaurent_mul xs ys (z1 + 1) z2 hlen' (by omega)
      have h4 : (LaurentPolynomial.C y *
          (LaurentPolynomial.T (-z1) * rowToLaurent (z1 + 1) xs)).coeff 0 = 0 := by
        rw [T_mul_rowToLaurent, laurent_coeff_C_mul,
          rowToLaurent_coeff_eq_zero_of_lt (by omega) xs, mul_zero]
      rw [h1, h2, h3, h4]; ring

private lemma mget_madd (rs1 rs2 : List (List ℤ)) (n : ℕ) :
    mget (madd rs1 rs2) n = ladd (mget rs1 n) (mget rs2 n) := by
  induction rs1 generalizing rs2 n with
  | nil => simp [madd, mget, ladd]
  | cons r1 rs1 ih =>
    cases rs2 with
    | nil =>
      simp only [madd, mget]
      cases mget (r1 :: rs1) n <;> simp [ladd]
    | cons r2 rs2 =>
      cases n with
      | zero => rfl
      | succ n => exact ih rs2 n

private lemma mget_replicate_append (dq : ℕ) (rs : List (List ℤ)) (n : ℕ) :
    mget (List.replicate dq [] ++ rs) n = if n < dq then [] else mget rs (n - dq) := by
  induction dq generalizing n with
  | zero => simp
  | succ dq ih =>
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ, mget, ih]

private lemma rowToLaurent_mget_map_replicate (zOff : ℤ) (a : ℕ) (rs : List (List ℤ))
    (n : ℕ) :
    rowToLaurent (zOff - 6) (mget (rs.map fun r ↦ List.replicate a 0 ++ r) n) =
      LaurentPolynomial.T ((a : ℤ) - 6) * rowToLaurent zOff (mget rs n) := by
  induction rs generalizing n with
  | nil => simp [mget, rowToLaurent]
  | cons r rs ih =>
    cases n with
    | zero =>
      simp only [List.map_cons, mget, rowToLaurent_replicate_append, T_mul_rowToLaurent]
      congr 1; ring
    | succ n => exact ih n

private lemma mget_take (rs : List (List ℤ)) (m n : ℕ) (hn : n < m) :
    mget (rs.take m) n = mget rs n := by
  induction rs generalizing m n with
  | nil => simp
  | cons r rs ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => rfl
      | succ n => exact ih m n (Nat.lt_of_succ_lt_succ hn)

private lemma toMatSeries_madd (zOff : ℤ) (rs1 rs2 : List (List ℤ)) :
    toMatSeries zOff (madd rs1 rs2) = toMatSeries zOff rs1 + toMatSeries zOff rs2 := by
  ext n : 1
  simp [toMatSeries, mget_madd, rowToLaurent_ladd]

private lemma x_pow_dvd_toMatSeries_sub_take (zOff : ℤ) (N : ℕ) (rs : List (List ℤ)) :
    (X : (LaurentPolynomial ℤ)⟦X⟧) ^ N ∣ toMatSeries zOff rs - toMatSeries zOff (rs.take N) := by
  rw [X_pow_dvd_iff]; intro n hn
  simp [toMatSeries, mget_take rs N n hn]

private lemma toMatSeries_shift_eq (zOff : ℤ) (dq a : ℕ) (rs : List (List ℤ)) :
    toMatSeries (zOff - 6)
        (List.replicate dq [] ++ rs.map fun r ↦ List.replicate a 0 ++ r) =
      C (LaurentPolynomial.T ((a : ℤ) - 6)) * X ^ dq * toMatSeries zOff rs := by
  ext n : 1
  rw [toMatSeries, coeff_mk, mget_replicate_append, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hn : n < dq
  · simp [hn, show ¬ dq ≤ n by omega, rowToLaurent]
  · simp only [hn, ↓reduceIte, show dq ≤ n by omega, rowToLaurent_mget_map_replicate]
    rw [toMatSeries, coeff_mk]

private def thetaTerms : List (ℕ × ℕ) :=
  [(0, 6), (0, 5), (1, 7), (1, 4), (3, 8), (3, 3),
   (6, 9), (6, 2), (10, 10), (10, 1), (15, 11), (15, 0)]

private noncomputable def thetaTrunc : (LaurentPolynomial ℤ)⟦X⟧ :=
  (thetaTerms.map fun p ↦ C (LaurentPolynomial.T ((p.2 : ℤ) - 6)) * X ^ p.1).sum

private def thetaStep (rows : List (List ℤ)) : List (List ℤ) :=
  thetaTerms.foldl (fun acc p ↦ madd acc (shiftTerm p.1 p.2 rows)) []

private lemma x_pow_dvd_foldl_shift (zOff : ℤ) (rs : List (List ℤ))
    (ts : List (ℕ × ℕ)) (init : List (List ℤ)) :
    (X : (LaurentPolynomial ℤ)⟦X⟧) ^ 20 ∣
      toMatSeries (zOff - 6) (ts.foldl (fun acc p ↦ madd acc (shiftTerm p.1 p.2 rs)) init) -
        (toMatSeries (zOff - 6) init +
          (ts.map fun p ↦
            C (LaurentPolynomial.T ((p.2 : ℤ) - 6)) * X ^ p.1).sum * toMatSeries zOff rs) := by
  induction ts generalizing init with
  | nil => simp
  | cons p ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, add_mul]
    have hd := ih (madd init (shiftTerm p.1 p.2 rs))
    have hsh : (X : (LaurentPolynomial ℤ)⟦X⟧) ^ 20 ∣
        toMatSeries (zOff - 6) (shiftTerm p.1 p.2 rs) -
          C (LaurentPolynomial.T ((p.2 : ℤ) - 6)) * X ^ p.1 * toMatSeries zOff rs := by
      rw [← toMatSeries_shift_eq zOff p.1 p.2 rs]
      simpa [shiftTerm] using dvd_neg.mpr (x_pow_dvd_toMatSeries_sub_take (zOff - 6) 20
        (List.replicate p.1 [] ++ rs.map fun r ↦ List.replicate p.2 0 ++ r))
    rw [toMatSeries_madd] at hd
    have hdiff : toMatSeries (zOff - 6) (ts.foldl
        (fun acc p ↦ madd acc (shiftTerm p.1 p.2 rs)) (madd init (shiftTerm p.1 p.2 rs))) -
        (toMatSeries (zOff - 6) init +
          (C (LaurentPolynomial.T ((p.2 : ℤ) - 6)) * X ^ p.1 * toMatSeries zOff rs +
            (ts.map fun p ↦ C (LaurentPolynomial.T ((p.2 : ℤ) - 6)) * X ^ p.1).sum *
              toMatSeries zOff rs)) =
      (toMatSeries (zOff - 6) (ts.foldl
          (fun acc p ↦ madd acc (shiftTerm p.1 p.2 rs)) (madd init (shiftTerm p.1 p.2 rs))) -
        (toMatSeries (zOff - 6) init + toMatSeries (zOff - 6) (shiftTerm p.1 p.2 rs) +
          (ts.map fun p ↦ C (LaurentPolynomial.T ((p.2 : ℤ) - 6)) * X ^ p.1).sum *
            toMatSeries zOff rs)) +
      (toMatSeries (zOff - 6) (shiftTerm p.1 p.2 rs) -
        C (LaurentPolynomial.T ((p.2 : ℤ) - 6)) * X ^ p.1 * toMatSeries zOff rs) := by ring
    rw [hdiff]
    exact dvd_add hd hsh

private lemma tri_lt_twenty_cases {n : ℕ} (hn : n < 20) :
    (∃ k ≤ 5, k * (k + 1) / 2 = n) ∨ (∀ k : ℕ, k * (k + 1) / 2 ≠ n) := by
  by_cases h : ∃ k : ℕ, k ≤ 5 ∧ k * (k + 1) / 2 = n
  · exact Or.inl h
  · right; intro k hk
    by_cases hk5 : k ≤ 5
    · exact h ⟨k, hk5, hk⟩
    · have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      nlinarith

private lemma x_pow_dvd_thetaZ_sub_thetaTrunc :
    (X : (LaurentPolynomial ℤ)⟦X⟧) ^ 20 ∣ thetaZ ℤ - thetaTrunc := by
  rw [X_pow_dvd_iff]; intro n hn
  rw [map_sub, sub_eq_zero]
  rcases tri_lt_twenty_cases hn with ⟨k, hk5, rfl⟩ | hntri
  · interval_cases k
    · rw [coeff_thetaZ_eq_add_of_tri]
      simp [thetaTrunc, thetaTerms]
    · rw [coeff_thetaZ_eq_add_of_tri]
      simp [thetaTrunc, thetaTerms, coeff_X_pow]
    · rw [coeff_thetaZ_eq_add_of_tri]
      simp [thetaTrunc, thetaTerms, coeff_X_pow]
    · rw [coeff_thetaZ_eq_add_of_tri]
      simp [thetaTrunc, thetaTerms, coeff_X_pow]
    · rw [coeff_thetaZ_eq_add_of_tri]
      simp [thetaTrunc, thetaTerms, coeff_X_pow]
    · rw [coeff_thetaZ_eq_add_of_tri]
      simp [thetaTrunc, thetaTerms, coeff_X_pow]
  · rw [coeff_thetaZ_eq_zero_of_not_tri hntri]
    have h0 : n ≠ 0 := fun h ↦ hntri 0 (by omega)
    have h1 : n ≠ 1 := fun h ↦ hntri 1 (by omega)
    have h3 : n ≠ 3 := fun h ↦ hntri 2 (by omega)
    have h6 : n ≠ 6 := fun h ↦ hntri 3 (by omega)
    have h10 : n ≠ 10 := fun h ↦ hntri 4 (by omega)
    have h15 : n ≠ 15 := fun h ↦ hntri 5 (by omega)
    simp [thetaTrunc, thetaTerms, coeff_C, coeff_X, coeff_X_pow, h0, h1, h3, h6, h10, h15]

private lemma x_pow_dvd_thetaZ_pow_iterate (k : ℕ) :
    (X : (LaurentPolynomial ℤ)⟦X⟧) ^ 20 ∣
      thetaZ ℤ ^ k - toMatSeries (-6 * (k : ℤ)) (Nat.iterate thetaStep k [[1]]) := by
  induction k with
  | zero =>
    have h1 : toMatSeries 0 [[1]] = 1 := by
      ext n : 1; cases n with
      | zero => simp [toMatSeries, mget, rowToLaurent]
      | succ n => simp [toMatSeries, mget, rowToLaurent]
    simp [h1]
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show thetaZ ℤ ^ (k + 1) = thetaZ ℤ * thetaZ ℤ ^ k by ring]
    have hstep := x_pow_dvd_foldl_shift (-6 * (k : ℤ)) (Nat.iterate thetaStep k [[1]])
      thetaTerms []
    have hnil : toMatSeries (-6 * (k : ℤ) - 6) [] = 0 := by
      ext n : 1; simp [toMatSeries, mget, rowToLaurent]
    rw [hnil, zero_add] at hstep
    have hmul := x_pow_dvd_mul_of_dvd x_pow_dvd_thetaZ_sub_thetaTrunc ih
    have hpow : (-6 * ((k + 1 : ℕ) : ℤ)) = -6 * (k : ℤ) - 6 := by push_cast; ring
    rw [hpow]
    have hdiff : thetaZ ℤ * thetaZ ℤ ^ k - toMatSeries (-6 * (k : ℤ) - 6)
        (thetaStep (Nat.iterate thetaStep k [[1]])) =
      (thetaZ ℤ * thetaZ ℤ ^ k - thetaTrunc * toMatSeries (-6 * (k : ℤ))
        (Nat.iterate thetaStep k [[1]])) +
      -(toMatSeries (-6 * (k : ℤ) - 6) (thetaStep (Nat.iterate thetaStep k [[1]])) -
        thetaTrunc * toMatSeries (-6 * (k : ℤ)) (Nat.iterate thetaStep k [[1]])) := by ring
    rw [hdiff, thetaStep]
    exact dvd_add hmul (dvd_neg.mpr hstep)

private def theta3Val : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 3, 3, 6, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 6, 6, 0, 3, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 6, 0, 0, 6, 6, 3, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 6, 6, 6, 6, 0, 6, 6],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 0, 3, 3, 0, 6, 0, 0, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 6, 3, 0, 6, 6, 0, 3, 6, 6, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 6, 3, 6, 12, 0, 0, 12, 6, 3, 6, 6, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 0, 0, 3, 3, 0, 0, 6, 0, 0, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 6, 0, 0, 3, 6, 6, 6, 6, 3, 0, 0, 6, 6, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 12, 3, 6, 0, 6, 6, 0, 6, 3, 12, 3, 0, 6],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 6, 6, 0, 0, 0, 0, 6, 6, 0, 6, 6],
  [0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 3, 0, 6, 6, 0, 6, 6, 6, 6, 0, 6, 6, 0, 3, 6, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 6, 3, 0, 0, 6, 12, 0, 0, 12, 6, 0, 0, 3, 6, 6, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 6, 0, 0, 6, 6, 0, 0, 6, 0, 6, 0, 0, 6],
  [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 6, 6, 0, 6, 0, 0, 0, 0, 6, 0, 6, 6, 3, 0, 0, 3],
  [0, 0, 0, 0, 0, 0, 0, 3, 6, 12, 6, 0, 12, 6, 0, 6, 9, 9, 6, 0, 6, 12, 0, 6, 12, 6, 3],
  [0, 0, 0, 0, 0, 0, 0, 6, 3, 0, 6, 6, 0, 0, 9, 0, 6, 6, 0, 9, 0, 0, 6, 6, 0, 3, 6],
  [0, 0, 0, 0, 0, 0, 1, 0, 6, 6, 0, 0, 0, 9, 6, 0, 0, 0, 0, 6, 9, 0, 0, 0, 6, 6, 0, 1],
  [0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 6, 6, 6, 6, 0, 12, 0, 0, 12, 0, 6, 6, 6, 6, 0, 0, 6, 6]]

private def theta6Val : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6,
   15, 20, 15, 6, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 30,
   60, 66, 60, 66, 60, 30, 6],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 60, 90,
   90, 135, 180, 135, 90, 90, 60, 15],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 66, 90,
   140, 240, 210, 132, 210, 240, 140, 90, 66, 20],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 60, 135, 240,
   270, 210, 300, 420, 300, 210, 270, 240, 135, 60, 15],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 66, 180, 210, 210,
   360, 480, 420, 360, 420, 480, 360, 210, 210, 180, 66, 6],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 60, 135, 132, 300,
   480, 330, 360, 546, 560, 546, 360, 330, 480, 300, 132, 135, 60, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 90, 210, 420, 420,
   360, 660, 780, 600, 540, 600, 780, 660, 360, 420, 420, 210, 90, 30],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 90, 240, 300, 360, 546,
   780, 810, 570, 750, 1080, 750, 570, 810, 780, 546, 360, 300, 240, 90, 6],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 140, 210, 420, 560,
   600, 570, 570, 1080, 990, 480, 990, 1080, 570, 570, 600, 560, 420, 210, 140, 60],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 90, 270, 480, 546, 540,
   750, 1080, 1020, 756, 1095, 1500, 1095, 756, 1020, 1080, 750, 540, 546, 480, 270, 90, 15],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 240, 360, 360, 600, 1080,
   990, 756, 1260, 1440, 1140, 1080, 1140, 1440, 1260, 756, 990, 1080, 600, 360, 360, 240, 66],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 135, 210, 330, 780, 750, 480,
   1095, 1440, 1100, 1050, 1230, 1320, 1230, 1050, 1100, 1440, 1095, 480, 750, 780, 330, 210, 135,
   20],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 210, 480, 660, 570, 990,
   1500, 1140, 1050, 1560, 1920, 1680, 1320, 1680, 1920, 1560, 1050, 1140, 1500, 990, 570, 660,
   480, 210, 60],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 180, 300, 360, 810, 1080, 1095,
   1080, 1230, 1920, 1620, 1170, 1890, 2340, 1890, 1170, 1620, 1920, 1230, 1080, 1095, 1080, 810,
   360, 300, 180, 15],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 132, 420, 780, 570, 756, 1140,
   1320, 1680, 1170, 1452, 2280, 1680, 1140, 1680, 2280, 1452, 1170, 1680, 1320, 1140, 756, 570,
   780, 420, 132, 66],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 135, 420, 546, 570, 1020, 1440,
   1230, 1320, 1890, 2280, 2190, 1470, 1965, 2940, 1965, 1470, 2190, 2280, 1890, 1320, 1230, 1440,
   1020, 570, 546, 420, 135, 6],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 210, 360, 600, 1080, 1260, 1050,
   1680, 2340, 1680, 1470, 2340, 2820, 2310, 1800, 2310, 2820, 2340, 1470, 1680, 2340, 1680, 1050,
   1260, 1080, 600, 360, 210, 60],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 90, 300, 560, 750, 756, 1100, 1920,
   1890, 1140, 1965, 2820, 1710, 1920, 2700, 2420, 2700, 1920, 1710, 2820, 1965, 1140, 1890, 1920,
   1100, 756, 750, 560, 300, 90, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 240, 420, 540, 990, 1440, 1560, 1170,
   1680, 2940, 2310, 1920, 2940, 3180, 2550, 2100, 2550, 3180, 2940, 1920, 2310, 2940, 1680, 1170,
   1560, 1440, 990, 540, 420, 240, 30]]

private def theta9Val : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 36, 84, 126, 126, 84, 36, 9, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 72, 252, 513, 702, 756, 756, 702, 513, 252, 72, 9],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 252, 756, 1332, 1764, 2268, 2808, 2808, 2268, 1764, 1332,
   756, 252, 36],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 513, 1332, 2184, 3276, 4914, 5889, 5616, 5616, 5889, 4914,
   3276, 2184, 1332, 513, 84],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 702, 1764, 3276, 5742, 8190, 8892, 9828, 12168, 12168, 9828,
   8892, 8190, 5742, 3276, 1764, 702, 126],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 126, 756, 2268, 4914, 8190, 10584, 13104, 17766, 20412, 18648, 18648,
   20412, 17766, 13104, 10584, 8190, 4914, 2268, 756, 126],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 84, 756, 2808, 5889, 8892, 13104, 19656, 24390, 25200, 27924, 33345, 33345,
   27924, 25200, 24390, 19656, 13104, 8892, 5889, 2808, 756, 84],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 36, 702, 2808, 5616, 9828, 17766, 24390, 26712, 33516, 43344, 45630, 43092,
   43092, 45630, 43344, 33516, 26712, 24390, 17766, 9828, 5616, 2808, 702, 36],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 9, 513, 2268, 5616, 12168, 20412, 25200, 33516, 49140, 55692, 54684, 61236,
   68922, 68922, 61236, 54684, 55692, 49140, 33516, 25200, 20412, 12168, 5616, 2268, 513, 9],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 1, 252, 1764, 5889, 12168, 18648, 27924, 43344, 55692, 59208, 68796, 86580, 91854,
   84168, 84168, 91854, 86580, 68796, 59208, 55692, 43344, 27924, 18648, 12168, 5889, 1764, 252, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 72, 1332, 4914, 9828, 18648, 33345, 45630, 54684, 68796, 88452, 103824, 101556,
   103896, 127647, 127647, 103896, 101556, 103824, 88452, 68796, 54684, 45630, 33345, 18648, 9828,
   4914, 1332, 72],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 9, 756, 3276, 8892, 20412, 33345, 43092, 61236, 86580, 103824, 111888, 121212, 148878,
   165564, 143964, 143964, 165564, 148878, 121212, 111888, 103824, 86580, 61236, 43092, 33345,
   20412, 8892, 3276, 756, 9],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 252, 2184, 8190, 17766, 27924, 43092, 68922, 91854, 101556, 121212, 159432, 178776,
   170352, 177828, 205380, 205380, 177828, 170352, 178776, 159432, 121212, 101556, 91854, 68922,
   43092, 27924, 17766, 8190, 2184, 252],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 36, 1332, 5742, 13104, 25200, 45630, 68922, 84168, 103896, 148878, 178776, 171864, 197136,
   241920, 241488, 227556, 227556, 241488, 241920, 197136, 171864, 178776, 148878, 103896, 84168,
   68922, 45630, 25200, 13104, 5742, 1332, 36],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 513, 3276, 10584, 24390, 43344, 61236, 84168, 127647, 165564, 170352, 197136, 260064,
   276948, 262080, 285768, 319410, 319410, 285768, 262080, 276948, 260064, 197136, 170352, 165564,
   127647, 84168, 61236, 43344, 24390, 10584, 3276, 513],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 84, 1764, 8190, 19656, 33516, 54684, 91854, 127647, 143964, 177828, 241920, 276948, 275184,
   298116, 357912, 379353, 341460, 341460, 379353, 357912, 298116, 275184, 276948, 241920, 177828,
   143964, 127647, 91854, 54684, 33516, 19656, 8190, 1764, 84],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 702, 4914, 13104, 26712, 55692, 86580, 103896, 143964, 205380, 241488, 262080, 298116,
   364734, 410958, 382356, 383292, 458208, 458208, 383292, 382356, 410958, 364734, 298116, 262080,
   241488, 205380, 143964, 103896, 86580, 55692, 26712, 13104, 4914, 702],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   126, 2268, 8892, 24390, 49140, 68796, 101556, 165564, 205380, 227556, 285768, 357912, 410958,
   412776, 430416, 524286, 551124, 481572, 481572, 551124, 524286, 430416, 412776, 410958, 357912,
   285768, 227556, 205380, 165564, 101556, 68796, 49140, 24390, 8892, 2268, 126],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   756, 5889, 17766, 33516, 59208, 103824, 148878, 177828, 227556, 319410, 379353, 382356, 430416,
   532872, 571788, 536256, 555828, 644436, 644436, 555828, 536256, 571788, 532872, 430416, 382356,
   379353, 319410, 227556, 177828, 148878, 103824, 59208, 33516, 17766, 5889, 756],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   126, 2808, 9828, 25200, 55692, 88452, 121212, 170352, 241488, 319410, 341460, 383292, 524286,
   571788, 534744, 602316, 704970, 717444, 658476, 658476, 717444, 704970, 602316, 534744, 571788,
   524286, 383292, 341460, 319410, 241488, 170352, 121212, 88452, 55692, 25200, 9828, 2808, 126]]

private lemma thetaNine_eq : Nat.iterate thetaStep 9 [[1]] = theta9Val := by
  have h1 : Nat.iterate thetaStep 3 [[1]] = theta3Val := by decide
  have h2 : Nat.iterate thetaStep 3 theta3Val = theta6Val := by decide
  have h3 : Nat.iterate thetaStep 3 theta6Val = theta9Val := by decide
  rw [show (9 : ℕ) = 3 + 3 + 3 by rfl, Function.iterate_add_apply,
    Function.iterate_add_apply, h1, h2, h3]

private def thetaNinePad : List (List ℤ) :=
  theta9Val.map fun r ↦ r ++ List.replicate (109 - r.length) 0

private lemma theta9_len_le : ∀ r ∈ theta9Val, r.length ≤ 109 := by decide

private lemma mget_mem : ∀ (rs : List (List ℤ)) {i : ℕ}, i < rs.length → mget rs i ∈ rs
  | _ :: _, 0, _ => by simp [mget]
  | _ :: rs, _ + 1, hi => List.mem_cons_of_mem _ (mget_mem rs (Nat.lt_of_succ_lt_succ hi))

private lemma mget_map_pad (rs : List (List ℤ)) (f : List ℤ → List ℤ) {i : ℕ}
    (hi : i < rs.length) : mget (rs.map f) i = f (mget rs i) := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

private lemma ldot_replicate_left (k : ℕ) (ys : List ℤ) :
    ldot (List.replicate k 0) ys = 0 := by
  induction k generalizing ys with
  | zero => simp [ldot]
  | succ k ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [List.replicate_succ, ldot, ih]

private lemma ldot_append_replicate_zero (xs ys : List ℤ) (k : ℕ) :
    ldot (xs ++ List.replicate k 0) ys = ldot xs ys := by
  induction xs generalizing ys with
  | nil => simp [ldot_replicate_left, ldot]
  | cons x xs ih =>
    cases ys with
    | nil => simp [ldot]
    | cons y ys => simp [ldot, ih]

private lemma ldot_drop_replicate_zero (xs ys : List ℤ) (k : ℕ) :
    ldot xs (List.replicate k 0 ++ ys) = ldot (xs.drop k) ys := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp [ldot]
    | cons x xs => simp [List.replicate_succ, ldot, ih]

private lemma mget_thetaNinePad_len {i : ℕ} (hi : i < 20) :
    (mget thetaNinePad i).length = 109 := by
  have hlt : i < theta9Val.length := by simpa [show theta9Val.length = 20 from rfl] using hi
  rw [thetaNinePad, mget_map_pad _ _ hlt, List.length_append, List.length_replicate]
  have hle := theta9_len_le (mget theta9Val i) (mget_mem theta9Val hlt)
  omega

private def ct18List : List ℤ :=
  (List.range 20).map fun n ↦
    (List.range (n + 1)).foldl
      (fun s i ↦ s +
        ldot ((mget theta9Val i).drop (109 - (mget theta9Val (n - i)).length))
          (mget theta9Val (n - i)).reverse) 0

private def ct18Val : List ℤ := [1, 306, 18360, 376176, 3406086, 17783496, 70085016, 222878160,
  606828294, 1467198158, 3232761480, 6610437216, 12689365284, 23141407896, 40339237032,
  67639875264, 109818485334, 173032004196, 265536985560, 398488725216]

private lemma ct18_eq : ct18List = ct18Val := by decide

private lemma sum_range_eq_foldl (f : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range k, f i = (List.range k).foldl (fun s i ↦ s + f i) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih]

private lemma laurent_coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial ℤ) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma x_pow_dvd_constantTermZ_thetaZ_18 :
    (X : ℤ⟦X⟧) ^ 20 ∣ constantTermZ (thetaZ ℤ ^ 18) - toPoly ct18Val := by
  have hpad : toMatSeries (-54) thetaNinePad = toMatSeries (-54) theta9Val := by
    ext n : 1; rw [toMatSeries, toMatSeries, coeff_mk, coeff_mk]
    have h : ∀ rs : List (List ℤ),
        rowToLaurent (-54) (mget (rs.map fun r ↦ r ++ List.replicate (109 - r.length) 0) n) =
          rowToLaurent (-54) (mget rs n) := by
      intro rs; induction rs generalizing n with
      | nil => simp [mget, rowToLaurent]
      | cons r rs ih =>
        cases n with
        | zero => exact rowToLaurent_append_replicate (-54) r _
        | succ n => exact ih n
    exact h theta9Val
  have h9 : (X : (LaurentPolynomial ℤ)⟦X⟧) ^ 20 ∣
      thetaZ ℤ ^ 9 - toMatSeries (-54) thetaNinePad := by
    have h9iter := x_pow_dvd_thetaZ_pow_iterate 9
    rw [thetaNine_eq, show (-6 * ((9 : ℕ) : ℤ)) = -54 by norm_num] at h9iter
    rw [hpad]
    exact h9iter
  have h18 : (X : (LaurentPolynomial ℤ)⟦X⟧) ^ 20 ∣
      thetaZ ℤ ^ 18 - toMatSeries (-54) thetaNinePad * toMatSeries (-54) thetaNinePad := by
    rw [show thetaZ ℤ ^ 18 = thetaZ ℤ ^ 9 * thetaZ ℤ ^ 9 by ring]
    exact x_pow_dvd_mul_of_dvd h9 h9
  rw [← ct18_eq, X_pow_dvd_iff]
  rw [X_pow_dvd_iff] at h18
  intro n hn
  have h18n := h18 n hn
  rw [map_sub, sub_eq_zero] at h18n
  have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 0) h18n
  rw [map_sub, coeff_coeffZ, sub_eq_zero, hc, toPoly, coeff_mk, ct18List,
    lget_map_range _ 20 n hn]
  rw [toMatSeries, coeff_mul, laurent_coeff_finset_sum]
  simp_rw [coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (rowToLaurent (-54) (mget thetaNinePad i) *
      rowToLaurent (-54) (mget thetaNinePad j)).coeff 0)]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (sum_range_eq_foldl _ _)
  rw [Finset.mem_range] at hi
  have hi20 : i < theta9Val.length := by
    simpa [show theta9Val.length = 20 from rfl] using (by omega : i < 20)
  have hj20 : n - i < theta9Val.length := by
    simpa [show theta9Val.length = 20 from rfl] using (by omega : n - i < 20)
  have hli := mget_thetaNinePad_len (by omega : i < 20)
  have hlj := mget_thetaNinePad_len (by omega : n - i < 20)
  rw [coeff_zero_rowToLaurent_mul _ _ (-54) (-54) (hli.trans hlj.symm) (by rw [hli]; ring)]
  rw [thetaNinePad, mget_map_pad _ _ hi20, mget_map_pad _ _ hj20, List.reverse_append,
    List.reverse_replicate, ldot_append_replicate_zero, ldot_drop_replicate_zero]

end TruncatedLaurentArithmetic

/-! ### Exact Evaluation of $c\phi_{18}(19)$ and Sharpness Mod $32$ -/

section EighteenSharpnessMain

private def f1List : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0]

private def pList : List ℤ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490]

private def p2Val : List ℤ := [1, 2, 5, 10, 20, 36, 65, 110, 185, 300, 481, 752, 1165, 1770, 2665,
  3956, 5822, 8470, 12230, 17490]
private def p4Val : List ℤ := [1, 4, 14, 40, 105, 252, 574, 1240, 2580, 5180, 10108, 19208, 35693,
  64960, 116090, 203984, 353017, 602348, 1014580, 1688400]
private def p8Val : List ℤ := [1, 8, 44, 192, 726, 2464, 7704, 22528, 62337, 164560, 417140,
  1020416, 2418710, 5573568, 12520744, 27484160, 59068372, 124505880, 257770964, 524871424]
private def p16Val : List ℤ := [1, 16, 152, 1088, 6460, 33440, 155584, 663936, 2636326, 9845040,
  34861152, 117809728, 381946360, 1193074144, 3603543040, 10556065152, 30068145905, 83466484112,
  226236086512, 599785472000]
private def p18Val : List ℤ := [1, 18, 189, 1482, 9576, 53676, 269325, 1235286, 5256711, 20985272,
  79260723, 285139764, 982349361, 3255488082, 10416507579, 32281134120, 97154549289, 284625019800,
  813310723925, 2270826800172]
private def cphi18Val : List ℤ := [1, 324, 24057, 765972, 14110362, 180383760, 1783940571,
  14564710116, 102356208009, 637122894232, 3585362379723, 18521892149256, 88877030673051,
  399830922118404, 1698996676033107, 6861185258161176, 26467330859798787, 97946990477931744,
  349004973817912851, 1201156217053086096]

private lemma p2_eq : lmulAux 20 pList pList = p2Val := by decide
private lemma p4_eq : lmulAux 20 p2Val p2Val = p4Val := by decide
private lemma p8_eq : lmulAux 20 p4Val p4Val = p8Val := by decide
private lemma p16_eq : lmulAux 20 p8Val p8Val = p16Val := by decide
private lemma p18_eq : lmulAux 20 p16Val p2Val = p18Val := by decide
private lemma cphi18_eq : lmulAux 20 p18Val ct18Val = cphi18Val := by decide

private lemma x_pow_dvd_pentagonalSeries_sub_f1List :
    (X : ℤ⟦X⟧) ^ 20 ∣ pentagonalSeries ℤ - toPoly f1List := by
  rw [X_pow_dvd_iff]; intro n hn
  rw [map_sub, sub_eq_zero, toPoly, coeff_mk]
  by_cases hmem : n ∈ Set.range pentagonal
  · obtain ⟨k, hk⟩ := hmem
    have h2 : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := two_mul_natCast_pentagonal k
    have hlt : (pentagonal k : ℤ) < 20 := by omega
    have hk1 : -3 ≤ k := by nlinarith
    have hk2 : k ≤ 3 := by nlinarith
    interval_cases k
    · have hp : pentagonal (-3) = 15 := by simp [pentagonal_def]
      rw [← hk, coeff_pentagonalSeries_pentagonal, hp]; decide
    · have hp : pentagonal (-2) = 7 := by simp [pentagonal_def]
      rw [← hk, coeff_pentagonalSeries_pentagonal, hp]; decide
    · have hp : pentagonal (-1) = 2 := by simp [pentagonal_def]
      rw [← hk, coeff_pentagonalSeries_pentagonal, hp]; decide
    · have hp : pentagonal 0 = 0 := by simp [pentagonal_def]
      rw [← hk, coeff_pentagonalSeries_pentagonal, hp]; decide
    · have hp : pentagonal 1 = 1 := by simp [pentagonal_def]
      rw [← hk, coeff_pentagonalSeries_pentagonal, hp]; decide
    · have hp : pentagonal 2 = 5 := by simp [pentagonal_def]
      rw [← hk, coeff_pentagonalSeries_pentagonal, hp]; decide
    · have hp : pentagonal 3 = 12 := by simp [pentagonal_def]
      rw [← hk, coeff_pentagonalSeries_pentagonal, hp]; decide
  · rw [coeff_pentagonalSeries_eq_zero ℤ hmem]
    have hnot : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5 ∧ n ≠ 7 ∧ n ≠ 12 ∧ n ≠ 15 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro rfl; exact hmem ⟨0, by simp [pentagonal_def]⟩
      · rintro rfl; exact hmem ⟨1, by simp [pentagonal_def]⟩
      · rintro rfl; exact hmem ⟨-1, by simp [pentagonal_def]⟩
      · rintro rfl; exact hmem ⟨2, by simp [pentagonal_def]⟩
      · rintro rfl; exact hmem ⟨-2, by simp [pentagonal_def]⟩
      · rintro rfl; exact hmem ⟨3, by simp [pentagonal_def]⟩
      · rintro rfl; exact hmem ⟨-3, by simp [pentagonal_def]⟩
    interval_cases n <;> simp_all [f1List, lget]

private lemma lget_replicate_zero (k n : ℕ) : lget (List.replicate k 0) n = 0 := by
  induction k generalizing n with
  | zero => simp [lget]
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

private lemma x_pow_dvd_invEtaFactor_sub_pList :
    (X : ℤ⟦X⟧) ^ 20 ∣ invEtaFactor ℤ 1 - toPoly pList := by
  have hmul : lmulAux 20 f1List pList = 1 :: List.replicate 19 0 := by decide
  have hone : toPoly (1 :: List.replicate 19 0) = 1 := by
    ext n; cases n with
    | zero => simp [toPoly, lget]
    | succ n =>
      rw [toPoly, coeff_mk, lget, lget_replicate_zero, coeff_one]
      simp
  have hf1 : (X : ℤ⟦X⟧) ^ 20 ∣ pentagonalSeries ℤ * toPoly pList - 1 := by
    have h1 := x_pow_dvd_lmul_chain x_pow_dvd_pentagonalSeries_sub_f1List
      (by rw [sub_self]; exact dvd_zero _ : (X : ℤ⟦X⟧) ^ 20 ∣ toPoly pList - toPoly pList)
    rwa [hmul, hone] at h1
  have hinv : invEtaFactor ℤ 1 - toPoly pList =
      -(invEtaFactor ℤ 1 * (pentagonalSeries ℤ * toPoly pList - 1)) := by
    calc invEtaFactor ℤ 1 - toPoly pList
        = invEtaFactor ℤ 1 - (invEtaFactor ℤ 1 * etaFactor ℤ 1) * toPoly pList := by
          rw [invEtaFactor_mul_etaFactor, one_mul]
      _ = -(invEtaFactor ℤ 1 * (pentagonalSeries ℤ * toPoly pList - 1)) := by
          rw [etaFactor_one]; ring
  rw [hinv]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right hf1 _)

private lemma x_pow_dvd_invEtaFactor_18 :
    (X : ℤ⟦X⟧) ^ 20 ∣ invEtaFactor ℤ 1 ^ 18 - toPoly p18Val := by
  have hp2 : (X : ℤ⟦X⟧) ^ 20 ∣ invEtaFactor ℤ 1 ^ 2 - toPoly p2Val := by
    rw [sq, ← p2_eq]; exact x_pow_dvd_lmul_chain x_pow_dvd_invEtaFactor_sub_pList
      x_pow_dvd_invEtaFactor_sub_pList
  have hp4 : (X : ℤ⟦X⟧) ^ 20 ∣ invEtaFactor ℤ 1 ^ 4 - toPoly p4Val := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, ← p4_eq]; exact x_pow_dvd_lmul_chain hp2 hp2
  have hp8 : (X : ℤ⟦X⟧) ^ 20 ∣ invEtaFactor ℤ 1 ^ 8 - toPoly p8Val := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, ← p8_eq]; exact x_pow_dvd_lmul_chain hp4 hp4
  have hp16 : (X : ℤ⟦X⟧) ^ 20 ∣ invEtaFactor ℤ 1 ^ 16 - toPoly p16Val := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, ← p16_eq]; exact x_pow_dvd_lmul_chain hp8 hp8
  rw [show (18 : ℕ) = 16 + 2 by rfl, pow_add, ← p18_eq]
  exact x_pow_dvd_lmul_chain hp16 hp2

private lemma cphi18Val_19_eval : lget cphi18Val 19 = 1201156217053086096 := rfl

private lemma three_not_mem_range_pentagonal : (3 : ℕ) ∉ Set.range pentagonal := by
  rintro ⟨k, hk⟩
  have h2 := two_mul_natCast_pentagonal k
  have hval : (pentagonal k : ℤ) = 3 := by omega
  have hk1 : -2 ≤ k := by nlinarith
  have hk2 : k ≤ 2 := by nlinarith
  interval_cases k <;> simp only [pentagonal_def] at hk <;> omega

/-- Exact evaluation (`frobenius.tex:232`):
$c\phi_{18}(19) = 1201156217053086096$. -/
theorem cphi_18_19_eq : cphi 18 19 = 1201156217053086096 := by
  have hcphi : CPhi ℤ 18 = invEtaFactor ℤ 1 ^ 18 * constantTermZ (thetaZ ℤ ^ 18) := by
    rw [CPhi_eq_constantTermZ_jSeries_pow, jSeries_def, mul_pow, ← map_pow]
    exact coeffZ_map_C_mul 0 _ _
  have h20 : (X : ℤ⟦X⟧) ^ 20 ∣ CPhi ℤ 18 - toPoly cphi18Val := by
    rw [hcphi, ← cphi18_eq]
    exact x_pow_dvd_lmul_chain x_pow_dvd_invEtaFactor_18 x_pow_dvd_constantTermZ_thetaZ_18
  have h19 := X_pow_dvd_iff.mp h20 19 (by decide)
  rw [map_sub, sub_eq_zero, coeff_CPhi, toPoly, coeff_mk, cphi18Val_19_eval] at h19
  exact Nat.cast_inj (R := ℤ) |>.mp h19

/-- Sharpness witness congruence (`frobenius.tex:232`):
$c\phi_{18}(19) \equiv 16 \pmod{32}$. -/
theorem cphi_18_19_mod_32 : (cphi 18 19 : ℤ) ≡ 16 [ZMOD 32] := by
  rw [cphi_18_19_eq]
  decide

/-- Vanishing of the $q^3$ coefficient in Theorem `thm:strong` (`frobenius.tex:234-235`):
$[q^3]\bigl(4 \sum_{r \in \mathbb{Z}} q^{r(3r-1)/2}\bigr) = 0$. -/
theorem coeff_three_four_unsignedPentagonalSeries :
    coeff 3 (4 * unsignedPentagonalSeries ℤ) = 0 := by
  rw [show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul,
    coeff_unsignedPentagonalSeries_eq_zero ℤ three_not_mem_range_pentagonal, mul_zero]

/-- Non-extension of Theorem `thm:strong` modulo $32$ (`frobenius.tex:229-235`):
the $6 n + 1$ dissection of $\mathrm{C}\Phi_{18}(q)$ does not coincide with
$4 \sum_{r \in \mathbb{Z}} q^{r(3r-1)/2}$ in $(\mathbb{Z}/32\mathbb{Z})[\![q]\!]$. -/
theorem dissect_six_one_cphi_18_ne_zmod_32 :
    dissect 6 1 (CPhi (ZMod 32) 18) ≠ 4 * unsignedPentagonalSeries (ZMod 32) := by
  intro h
  have hc := congrArg (coeff 3) h
  rw [coeff_dissect, coeff_CPhi, show (4 : (ZMod 32)⟦X⟧) = C 4 from rfl, coeff_C_mul] at hc
  have hl : (cphi 18 (6 * 3 + 1) : ZMod 32) = 16 := by
    rw [show 6 * 3 + 1 = 19 by decide, cphi_18_19_eq]
    decide
  rw [hl, coeff_unsignedPentagonalSeries_eq_zero (ZMod 32) three_not_mem_range_pentagonal,
    mul_zero] at hc
  exact absurd hc (by decide)

end EighteenSharpnessMain

end Papers.arxiv_2609_11813
