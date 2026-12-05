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

public import Papers.arxiv_2606_23887.TypeDPairings

/-!
# Type-$D_{2n}$ Orbit Pairings and Values for $\Lambda_2$ ($2\mathbf{v}_2$)

This module computes the exact complex pairings and Weyl-orbit values of `typeDLambda2`
(corresponding to $2\mathbf{v}_2$) across all $4n - 2$ orbit representatives
($\alpha_1, \dots, \alpha_{2n-1}, \beta, \eta_i, \nu_i$) of Lemma `\ref{orbit-lemma}` in $D_{2n}$
($n \ge 2$) for an arbitrary `B : (typeDRootSystem n hn).InvariantForm`.

In particular, while the $2n$ orbits $\alpha_n, \beta, \eta_i, \nu_i$ all carry Weyl-orbit value `1`
(matching `JPA-Toda-mathematics-revised.tex:560-576`), the remaining $2n - 2$ simple-root orbits
carry the $n - 1$ values $2\sin(k\pi / (2n))$ ($1 \le k \le n - 1$) and $n - 1$ zeroes
(`Errata.lean`).

## Main declarations

* `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda2_simple_lt`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda2_simple_n_sub_one`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda2_beta`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda2_simple_gt`: exact Weyl-orbit values of
  `typeDLambda2` on the $2n$ Carter roots $\alpha_1, \dots, \alpha_{2n-1}, \beta$.
* `Papers.arxiv_2606_23887.typeDLambda2_pairing_eta`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda2_eta`: exact pairing formula
  `B.form (typeDLambda2 n hn B) (root \eta_i) = t^{...} / i` and constant orbit value `1`.
* `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda2_nu_zero`,
  `Papers.arxiv_2606_23887.weylOrbitValue_typeDLambda2_nu`: constant orbit value `1` on
  $\nu_0$ and $\nu_i$ ($2 \le i \le n - 1$).

## Source correspondence

* `JPA-Toda-mathematics-revised.tex:560-576`: explicit pairings and Weyl-orbit values for
  $\Lambda_2$ ($2\mathbf{v}_2$) on $\eta_i$, $\nu_i$, $\nu_0$, and Carter roots.

## Formalization Notes

* At `JPA-Toda-mathematics-revised.tex:87,560-576`, $\textrm{D}_{2n}(a_{n-1})_{\mathbf{II}}$ is
  claimed to have Weyl-orbit value $1$ on all $4n - 2$ orbits; in fact the $2n - 2$ simple roots
  $\alpha_1, \dots, \alpha_{n-1}$ and $\alpha_{n+1}, \dots, \alpha_{2n-1}$ yield
  $2\sin(k\pi / (2n))$ and $0$ (formalized here and analyzed in `Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex RootPairing TauCeti TauCeti.DynkinType

section Lambda2Pairings

theorem typeDLambda2_pairing_simple_lt (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {k : ℕ} (hk : k < n - 1) :
    B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨k, by omega⟩)) =
      2 * B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨k, by omega⟩)) := by
  have hidx := typeDCarterIdx_lt n hn (show k < n by omega)
  rw [← hidx, typeDLambda2_pairing_carter, typeDLambda1_pairing_carter,
    typeDV2_lt n hk, typeDV1_lt n hk]
  ring

theorem weylOrbitValue_typeDLambda2_simple_lt (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {k : ℕ} (hk : k < n - 1) :
    weylOrbitValue B (typeDLambda2 n hn B) (typeDSimpleIdx n hn ⟨k, by omega⟩) =
      2 * Real.sin ((k + 1 : ℝ) * Real.pi / (2 * n)) := by
  rw [weylOrbitValue_def, typeDLambda2_pairing_simple_lt n hn B hk, Complex.norm_mul,
    Complex.norm_ofNat, ← weylOrbitValue_def, weylOrbitValue_typeDLambda1_simple_lt n hn B hk]

theorem typeDLambda2_pairing_simple_n_sub_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n - 1, by omega⟩)) =
      B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n - 1, by omega⟩)) := by
  have hidx := typeDCarterIdx_lt n hn (show n - 1 < n by omega)
  rw [← hidx, typeDLambda2_pairing_carter, typeDLambda1_pairing_carter,
    typeDV2_n_sub_one n hn, typeDV1_n_sub_one n hn]
  norm_num

theorem weylOrbitValue_typeDLambda2_simple_n_sub_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    weylOrbitValue B (typeDLambda2 n hn B) (typeDSimpleIdx n hn ⟨n - 1, by omega⟩) = 1 := by
  rw [weylOrbitValue_def, typeDLambda2_pairing_simple_n_sub_one, ← weylOrbitValue_def,
    weylOrbitValue_typeDLambda1_simple_n_sub_one]

theorem weylOrbitValue_typeDLambda2_beta (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    weylOrbitValue B (typeDLambda2 n hn B) (typeDBeta n hn) = 1 := by
  have hidx := typeDCarterIdx_n n hn
  rw [weylOrbitValue_def, ← hidx, typeDLambda2_pairing_carter, Complex.norm_mul,
    norm_exp_neg_carterSign, one_mul, typeDV2_n n hn]
  norm_num

theorem typeDLambda2_pairing_simple_gt (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {k : ℕ} (hk1 : n ≤ k) (hk2 : k < 2 * n - 1) :
    B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨k, by omega⟩)) = 0 := by
  have hidx : typeDCarterIdx n hn ⟨k + 1, by omega⟩ = typeDSimpleIdx n hn ⟨k, by omega⟩ := by
    simpa using typeDCarterIdx_gt n hn (by omega : n < k + 1) (by omega : k + 1 < 2 * n)
  rw [← hidx, typeDLambda2_pairing_carter,
    typeDV2_gt n (by omega : n < k + 1) (by omega : k + 1 < 2 * n), mul_zero, mul_zero]

theorem weylOrbitValue_typeDLambda2_simple_gt (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {k : ℕ} (hk1 : n ≤ k) (hk2 : k < 2 * n - 1) :
    weylOrbitValue B (typeDLambda2 n hn B) (typeDSimpleIdx n hn ⟨k, by omega⟩) = 0 := by
  rw [weylOrbitValue_def, typeDLambda2_pairing_simple_gt n hn B hk1 hk2, norm_zero]

theorem typeDLambda2_pairing_eta (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDEta n hn i hi1 hi2)) =
      tpow n (altSign (n - 1 - i) * (2 * ((n - i : ℕ) : ℤ)) - altSign (n - 1 - i)) /
        Complex.I := by
  have hsplit_sum :
      B.form (typeDLambda2 n hn B)
          ((typeDRootSystem n hn).root (typeDEta n hn i hi1 hi2)) =
        2 * B.form (typeDLambda1 n hn B)
            ((typeDRootSystem n hn).root (typeDEta n hn i hi1 hi2)) -
          B.form (typeDLambda1 n hn B)
            ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n - 1, by omega⟩)) := by
    rw [typeDEta_root_eq_sum n hn i hi1 hi2, map_sum, map_sum]
    have hIcc : Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩ =
        insert ⟨n - 1, by omega⟩
          (Finset.Ico (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico, Fin.le_def, Fin.lt_def,
        Fin.ext_iff]
      omega
    have hnotmem : (⟨n - 1, by omega⟩ : Fin (2 * n)) ∉
        Finset.Ico (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩ := by
      simp [Finset.mem_Ico]
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
      typeDLambda2_pairing_simple_n_sub_one n hn B]
    have hIco :
        (∑ x ∈ Finset.Ico (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩,
          B.form (typeDLambda2 n hn B)
            ((typeDRootSystem n hn).root (typeDSimpleIdx n hn x))) =
        2 * ∑ x ∈ Finset.Ico (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩,
          B.form (typeDLambda1 n hn B)
            ((typeDRootSystem n hn).root (typeDSimpleIdx n hn x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_Ico, Fin.lt_def] at hx
      exact typeDLambda2_pairing_simple_lt n hn B hx.2
    rw [hIco]
    ring
  rw [hsplit_sum, typeDLambda1_pairing_eta n hn B i hi1 hi2,
    typeDLambda1_pairing_simple_lt n hn B (by omega)]
  have hcast : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hsgn : altSign (n - 1) = -altSign n := by
    have := altSign_succ (n - 1)
    rw [show n - 1 + 1 = n by omega] at this
    linarith
  rw [hcast, hsgn]
  have h1 : tpow n (-altSign n * (2 * (n : ℤ)) - (-altSign n)) =
      -tpow n (altSign n * (2 * (n : ℤ) + 1)) := by
    rcases altSign_eq_one_or_neg_one n with hs | hs
    · rw [hs]
      have ha : ((-1 : ℤ) * (2 * (n : ℤ)) - -1 : ℤ) = -(2 * (n : ℤ)) + 1 := by ring
      have hb : ((1 : ℤ) * (2 * (n : ℤ) + 1) : ℤ) = 2 * (n : ℤ) + 1 := by ring
      rw [ha, hb, tpow_add, tpow_add, tpow_neg_two_mul_n n hn, tpow_two_mul_n n hn]
      ring
    · rw [hs]
      have ha : (-(-1 : ℤ) * (2 * (n : ℤ)) - -(-1) : ℤ) = 2 * (n : ℤ) - 1 := by ring
      have hb : ((-1 : ℤ) * (2 * (n : ℤ) + 1) : ℤ) = -(2 * (n : ℤ)) - 1 := by ring
      rw [ha, hb, sub_eq_add_neg, sub_eq_add_neg, tpow_add, tpow_add,
        tpow_two_mul_n n hn, tpow_neg_two_mul_n n hn]
      ring
  have h2 : (- -altSign n * (2 * (n : ℤ)) - (-altSign n)) = altSign n * (2 * (n : ℤ) + 1) := by
    ring
  rw [h1, h2]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
  field_simp [hI]
  ring

theorem weylOrbitValue_typeDLambda2_eta (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    weylOrbitValue B (typeDLambda2 n hn B) (typeDEta n hn i hi1 hi2) = 1 := by
  rw [weylOrbitValue_def, typeDLambda2_pairing_eta n hn B i hi1 hi2, norm_div, norm_tpow,
    Complex.norm_I, div_one]

theorem weylOrbitValue_typeDLambda2_nu_zero (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    weylOrbitValue B (typeDLambda2 n hn B) (typeDNu n hn 0 (Or.inl rfl)) = 1 := by
  have hp : B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDNu n hn 0 (Or.inl rfl))) =
      B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n - 1, by omega⟩)) := by
    rw [typeDNu_root_eq_sum]
    have hIcc0 : Finset.Icc (⟨n - 1 - 0, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩ =
        {⟨n - 1, by omega⟩} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    rw [hIcc0, Finset.sum_singleton, map_add,
      typeDLambda2_pairing_simple_gt n hn B le_rfl (by omega), add_zero]
  rw [weylOrbitValue_def, hp, ← weylOrbitValue_def,
    weylOrbitValue_typeDLambda2_simple_n_sub_one]

theorem weylOrbitValue_typeDLambda2_nu (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i ≤ n - 1) :
    weylOrbitValue B (typeDLambda2 n hn B) (typeDNu n hn i (Or.inr ⟨hi1, hi2⟩)) = 1 := by
  have hp : B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDNu n hn i (Or.inr ⟨hi1, hi2⟩))) =
      B.form (typeDLambda2 n hn B)
        ((typeDRootSystem n hn).root (typeDEta n hn i (by omega) hi2)) := by
    rw [typeDNu_root_eq_sum, ← typeDEta_root_eq_sum n hn i (by omega) hi2, map_add,
      typeDLambda2_pairing_simple_gt n hn B le_rfl (by omega), add_zero]
  rw [weylOrbitValue_def, hp, ← weylOrbitValue_def,
    weylOrbitValue_typeDLambda2_eta n hn B i (by omega) hi2]

end Lambda2Pairings

end Papers.arxiv_2606_23887
