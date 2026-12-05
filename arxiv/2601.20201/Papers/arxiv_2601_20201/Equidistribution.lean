module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.DenBijection
public import Papers.arxiv_2601_20201.UniformMaj

/-!
# Main Equidistribution Theorems, Corollaries, and Non-Vacuity Witnesses

Establishes all main equidistribution theorems, resolved conjectures, permutation and
multipermutation corollaries, and intended-domain non-vacuity witnesses for `arXiv:2601.20201v1` in
Lean with standard Lean axioms:

1. **Mahonianity of $g\mathrm{den}_h$ (Theorem 2.3)**:
   `sum_pow_gDen_eq_sum_pow_inv`, `sum_pow_gDen_eq_qMultinom`, `isMahonian_gDen`,
   `uniGenPoly_gDen_eq_inv`, `isMahonian_den`, `isMahonian_rDen`, and `isMahonian_denLevel`,
   proved by induction on the alphabet size $n$ via $\Phi^{\mathrm{den}}_{g, h}$ and MacMahon's
   $q$-multinomial formula (generalized to all $h : \mathbb{N}$).
2. **Joint equidistribution of $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ and
   $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ (Theorem 1.7)**:
   `bivGenPoly_gDes_gMaj_eq_gExc_gDen` and `sum_pow_gDes_gMaj_eq_gExc_gDen` (generalized to all
   $0 \le h \le g + \ell$).
3. **Resolution of Conjecture 1.6 and multipermutation corollaries**:
   `bivGenPoly_desLevel_majLevel_eq_excLevel_denLevel` and
   `sum_pow_desLevel_majLevel_eq_excLevel_denLevel` confirming Conjecture 1.6;
   `isREulerMahonian_rExc_rDen` and `sum_pow_rDes_rMaj_eq_rExc_rDen` recovering the Huang--Lin--Yan
   $r$-gap identity; `bivGenPoly_des_maj_eq_exc_den`, `isREulerMahonian_one_exc_den`, and
   `sum_pow_des_maj_eq_exc_den` recovering Han's multipermutation identity; and
   `isMahonian_gMaj`, `isMahonian_rMaj`, `isMahonian_maj`, `sum_pow_inv_eq_sum_pow_maj`, and
   `sum_pow_maj_eq_qMultinom` recovering MacMahon's and Rawlings' Mahonian identities.
4. **Uniform-multiset $r$-Euler--Mahonianity (Theorem 1.8) and permutation specializations
   (Theorem 1.5, Remark 1.4, and Equations `(1.4)`, `(1.7)`--`(1.10)`, `(1.12)`)**:
   `isREulerMahonian_gExc_gDen_const`, `bivGenPoly_rDes_rMaj_eq_gExc_gDen_const`,
   `sum_pow_rDes_rMaj_eq_gExc_gDen_const` (generalized to all $c : \mathbb{N}$), `gDen_permToWord`,
   `isREulerMahonian_gExc_gDen_permWords`, `sum_pow_rDes_rMaj_eq_gExc_gDen_perm`,
   `sum_pow_gDes_gMaj_eq_gExc_gDen_perm`, `sum_pow_rDes_rMaj_eq_rExc_rDen_perm`,
   `sum_pow_rDes_rMaj_eq_excLevel_denLevel_perm`,
   `sum_pow_rDes_rMaj_eq_gExc_gDen_self_and_add_perm`,
   `sum_pow_desLevel_majLevel_eq_excLevel_denLevel_perm`, and
   `sum_pow_exc_den_eq_des_maj_perm`.
5. **Intended-domain joint non-vacuity verification**:
   `nonuniform_witness_1_7` on $M = \{1^3, 2^3, 3^2, 4^2, 5^4\}$ and `uniform_witness_1_8` on
   $M = \{1^2, 2^2, 3^2, 4^2\}$ with $g = 2$, $\ell = 2$, $h = 3$, certifying strict parameter
   bounds, positive statistics, and strict diagonal transitions $0 < t - s < k_n$.

## Main declarations

- `Papers.arxiv_2601_20201.sum_pow_gDen_eq_sum_pow_inv`,
  `Papers.arxiv_2601_20201.sum_pow_gDen_eq_qMultinom`,
  `Papers.arxiv_2601_20201.isMahonian_gDen`,
  `Papers.arxiv_2601_20201.isMahonian_den`,
  `Papers.arxiv_2601_20201.isMahonian_rDen`,
  `Papers.arxiv_2601_20201.isMahonian_denLevel`: Mahonianity of $g\mathrm{den}_h$ and its
  specializations.
- `Papers.arxiv_2601_20201.bivGenPoly_gDes_gMaj_eq_gExc_gDen`,
  `Papers.arxiv_2601_20201.sum_pow_gDes_gMaj_eq_gExc_gDen`: main multipermutation bivariate
  equidistribution theorem.
- `Papers.arxiv_2601_20201.bivGenPoly_desLevel_majLevel_eq_excLevel_denLevel`,
  `Papers.arxiv_2601_20201.sum_pow_desLevel_majLevel_eq_excLevel_denLevel`: resolution of the
  Huang--Lin--Yan $(\mathrm{des}_r, \mathrm{maj}_r)$--$(\mathrm{exc}_r, \mathrm{den}_r)$
  multipermutation conjecture.
- `Papers.arxiv_2601_20201.isREulerMahonian_rExc_rDen`,
  `Papers.arxiv_2601_20201.isREulerMahonian_one_exc_den`,
  `Papers.arxiv_2601_20201.isMahonian_gMaj`, `Papers.arxiv_2601_20201.isMahonian_rMaj`,
  `Papers.arxiv_2601_20201.isMahonian_maj`: multipermutation specialization corollaries.
- `Papers.arxiv_2601_20201.isREulerMahonian_gExc_gDen_const`,
  `Papers.arxiv_2601_20201.sum_pow_rDes_rMaj_eq_gExc_gDen_const`,
  `Papers.arxiv_2601_20201.sum_pow_rDes_rMaj_eq_gExc_gDen_perm`,
  `Papers.arxiv_2601_20201.sum_pow_exc_den_eq_des_maj_perm`: uniform-multiset and symmetric-group
  equidistribution results.
- `Papers.arxiv_2601_20201.nonuniform_witness_1_7`,
  `Papers.arxiv_2601_20201.uniform_witness_1_8`: concrete non-vacuity witnesses.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Section 1 (lines
221--460, 523--530) and Section 2 (lines 604--694):
- Section 2, lines 609--636 (Theorem 2.3):
  `sum_pow_gDen_eq_sum_pow_inv`, `sum_pow_gDen_eq_qMultinom`, `isMahonian_gDen`,
  `uniGenPoly_gDen_eq_inv`, `isMahonian_den`, `isMahonian_rDen`, `isMahonian_denLevel`.
- Section 1, lines 440--446 and Section 2, lines 638--665 (Theorem 1.7):
  `bivGenPoly_gDes_gMaj_eq_gExc_gDen`, `sum_pow_gDes_gMaj_eq_gExc_gDen`.
- Section 1, lines 426--432 and 460 (Conjecture 1.6):
  `bivGenPoly_desLevel_majLevel_eq_excLevel_denLevel`,
  `sum_pow_desLevel_majLevel_eq_excLevel_denLevel`.
- Section 1, lines 419--423:
  `isREulerMahonian_rExc_rDen`, `sum_pow_rDes_rMaj_eq_rExc_rDen`.
- Section 1, lines 310--313 and 460:
  `bivGenPoly_des_maj_eq_exc_den`, `isREulerMahonian_one_exc_den`, `sum_pow_des_maj_eq_exc_den`.
- Section 1, lines 221--224 and 252 and Section 2, lines 605--607: `isMahonian_gMaj`,
  `isMahonian_rMaj`, `isMahonian_maj`,
  `sum_pow_inv_eq_sum_pow_maj`, `sum_pow_maj_eq_qMultinom`.
- Section 1, lines 523--530 and Section 2, lines 667--694 (Theorem 1.8):
  `isREulerMahonian_gExc_gDen_const`,
  `bivGenPoly_rDes_rMaj_eq_gExc_gDen_const`, `sum_pow_rDes_rMaj_eq_gExc_gDen_const`.
- Section 1, lines 305--307, 368--417 (Remark 1.4, Theorem 1.5 `\label{th-Liu3}`):
  `gDen_permToWord`,
  `isREulerMahonian_gExc_gDen_permWords`, `sum_pow_rDes_rMaj_eq_gExc_gDen_perm`,
  `sum_pow_gDes_gMaj_eq_gExc_gDen_perm`, `sum_pow_rDes_rMaj_eq_rExc_rDen_perm`,
  `sum_pow_rDes_rMaj_eq_excLevel_denLevel_perm`,
  `sum_pow_rDes_rMaj_eq_gExc_gDen_self_and_add_perm`,
  `sum_pow_desLevel_majLevel_eq_excLevel_denLevel_perm`, `sum_pow_exc_den_eq_des_maj_perm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Mahonianity of `g\mathrm{den}_h` -/

section MahonianGDen

private lemma perm_ofFn_snoc_local {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    (List.ofFn (Fin.snoc k' a)).Perm (a :: List.ofFn k') := by
  have hsnoc : List.ofFn (Fin.snoc k' a) = List.ofFn k' ++ [a] := by
    rw [List.ofFn_succ']
    simp
  rw [hsnoc]
  exact List.perm_append_singleton a (List.ofFn k')

private lemma perm_ofFn_cons_last_init {n₀ : ℕ} (k : Fin (n₀ + 1) → ℕ) :
    (lastMult k :: List.ofFn (initMults k)).Perm (List.ofFn k) := by
  have hsnoc : Fin.snoc (initMults k) (lastMult k) = k := by
    rw [← Fin.snoc_init_self k, initMults_snoc, lastMult_snoc]
  conv_rhs => rw [← hsnoc]
  exact (perm_ofFn_snoc_local (initMults k) (lastMult k)).symm

/-- Univariate generating-sum identity equating $g\mathrm{den}_h$ and $\mathrm{inv}$ over
`multiPerms k` in any commutative semiring `R` for all `1 ≤ g` and `h : ℕ`. -/
theorem sum_pow_gDen_eq_sum_pow_inv {R : Type*} [CommSemiring R] (q : R) {n g : ℕ} (h : ℕ)
    (k : Fin n → ℕ) (hg : 1 ≤ g) :
    (∑ w ∈ multiPerms k, q ^ gDen g h w) = ∑ w ∈ multiPerms k, q ^ inv w := by
  induction n with
  | zero =>
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [gDen_eq_inv_of_lt hw (by omega)]
  | succ n₀ ih =>
    by_cases hlt : n₀ + 1 < max h (g + 1)
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [gDen_eq_inv_of_lt hw hlt]
    · have hn : max (g + 1) h ≤ n₀ + 1 := by omega
      calc
        (∑ w ∈ multiPerms k, q ^ gDen g h w)
          = QAnalogue.qBinom q (lastMult k + multSum (initMults k)) (lastMult k) *
              ∑ w' ∈ multiPerms (initMults k), q ^ gDen g h w' :=
            sum_pow_gDen_eq_mul_qBinom q k hg hn
        _ = QAnalogue.qBinom q (lastMult k + multSum (initMults k)) (lastMult k) *
              ∑ w' ∈ multiPerms (initMults k), q ^ inv w' := by
            rw [ih (initMults k)]
        _ = QAnalogue.qBinom q (lastMult k + (List.ofFn (initMults k)).sum) (lastMult k) *
              QAnalogue.qMultinom q (List.ofFn (initMults k)) := by
            rw [sum_pow_inv_eq_qMultinom q (initMults k), sum_ofFn_eq_multSum]
        _ = QAnalogue.qMultinom q (lastMult k :: List.ofFn (initMults k)) := by
            rw [← QAnalogue.qMultinom_cons]
        _ = QAnalogue.qMultinom q (List.ofFn k) :=
            QAnalogue.qMultinom_perm q (perm_ofFn_cons_last_init k)
        _ = ∑ w ∈ multiPerms k, q ^ inv w :=
            (sum_pow_inv_eq_qMultinom q k).symm

/-- Closed $q$-multinomial formula $\sum_{w \in \mathfrak{S}_M} q^{g\mathrm{den}_h(w)} =
\binom{m}{k_1, \dots, k_n}_q$ over any commutative semiring `R` for all `1 ≤ g` and `h : ℕ`. -/
theorem sum_pow_gDen_eq_qMultinom {R : Type*} [CommSemiring R] (q : R) {n g : ℕ} (h : ℕ)
    (k : Fin n → ℕ) (hg : 1 ≤ g) :
    (∑ w ∈ multiPerms k, q ^ gDen g h w) = QAnalogue.qMultinom q (List.ofFn k) := by
  rw [sum_pow_gDen_eq_sum_pow_inv q h k hg, sum_pow_inv_eq_qMultinom q k]

/-- For `1 ≤ g` and `h : ℕ`, the statistic $g\mathrm{den}_h$ is Mahonian over `multiPerms k`. -/
theorem isMahonian_gDen {n g : ℕ} (h : ℕ) (k : Fin n → ℕ) (hg : 1 ≤ g) :
    IsMahonian k (gDen g h) :=
  isMahonian_of_forall_sum_pow fun q ↦ sum_pow_gDen_eq_sum_pow_inv q h k hg

/-- Equality of univariate generating polynomials `uniGenPoly k (gDen g h) = uniGenPoly k inv`
for `1 ≤ g` and `h : ℕ`. -/
theorem uniGenPoly_gDen_eq_inv {n g : ℕ} (h : ℕ) (k : Fin n → ℕ) (hg : 1 ≤ g) :
    uniGenPoly k (gDen g h) = uniGenPoly k inv :=
  isMahonian_gDen h k hg

/-- Han's Denert statistic `den` is Mahonian over `multiPerms k`. -/
theorem isMahonian_den {n : ℕ} (k : Fin n → ℕ) : IsMahonian k den := by
  rw [isMahonian_def, uniGenPoly_def]
  have heq : (∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ den w) =
      ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ gDen 1 1 w :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [gDen_one_one fun x hx ↦ (mem_of_mem_multiPerms hw hx).1]
  rw [heq, ← uniGenPoly_def]
  exact isMahonian_gDen 1 k le_rfl

/-- For `1 ≤ r`, the $r$-gap Denert statistic `rDen r` is Mahonian over `multiPerms k`. -/
theorem isMahonian_rDen {n r : ℕ} (k : Fin n → ℕ) (hr : 1 ≤ r) : IsMahonian k (rDen r) := by
  rw [isMahonian_def, uniGenPoly_def]
  have heq : (∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ rDen r w) =
      ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ gDen r 1 w :=
    Finset.sum_congr rfl fun w _ ↦ by rw [rDen_def]
  rw [heq, ← uniGenPoly_def]
  exact isMahonian_gDen 1 k hr

/-- For all `r : ℕ`, the $r$-level Denert statistic `denLevel r` is Mahonian over `multiPerms k`.
-/
theorem isMahonian_denLevel {n : ℕ} (r : ℕ) (k : Fin n → ℕ) : IsMahonian k (denLevel r) := by
  rw [isMahonian_def, uniGenPoly_def]
  have heq : (∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ denLevel r w) =
      ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ gDen 1 r w :=
    Finset.sum_congr rfl fun w _ ↦ by rw [denLevel_def]
  rw [heq, ← uniGenPoly_def]
  exact isMahonian_gDen r k le_rfl

end MahonianGDen

/-! ### 2. Joint Equidistribution of `(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)` and
`(g\mathrm{exc}_\ell, g\mathrm{den}_h)` -/

section JointEquidistribution

/-- Bivariate generating-polynomial equidistribution of $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$
and $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ over `multiPerms k` for all `1 ≤ g`, `1 ≤ l`, and
`h ≤ g + l` (generalizing `1 ≤ h ≤ g + l` to `h : ℕ`). -/
theorem bivGenPoly_gDes_gMaj_eq_gExc_gDen {n g l h : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hl : 1 ≤ l) (hh : h ≤ g + l) :
    bivGenPoly k (gDes g l) (gMaj g l) = bivGenPoly k (gExc g l) (gDen g h) := by
  induction n with
  | zero =>
    rw [bivGenPoly_def, bivGenPoly_def]
    have h1 : (∑ w ∈ multiPerms k,
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ gDes g l w) * Polynomial.X ^ gMaj g l w) =
        ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ inv w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [gDes_eq_zero_of_lt hw (by omega), pow_zero, map_one, one_mul,
        gMaj_eq_inv_of_lt hw (by omega)]
    have h2 : (∑ w ∈ multiPerms k,
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ gExc g l w) * Polynomial.X ^ gDen g h w) =
        ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ inv w := by
      calc
        (∑ w ∈ multiPerms k,
            Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ gExc g l w) *
              Polynomial.X ^ gDen g h w)
          = ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ gDen g h w := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              rw [gExc_eq_zero_of_lt hw (by omega), pow_zero, map_one, one_mul]
        _ = ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ inv w :=
              sum_pow_gDen_eq_sum_pow_inv (Polynomial.X : Polynomial (Polynomial ℤ)) h k hg
    exact h1.trans h2.symm
  | succ n₀ ih =>
    by_cases hlt : n₀ + 1 < g + l
    · rw [bivGenPoly_def, bivGenPoly_def]
      have h1 : (∑ w ∈ multiPerms k,
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ gDes g l w) *
            Polynomial.X ^ gMaj g l w) =
          ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ inv w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [gDes_eq_zero_of_lt hw hlt, pow_zero, map_one, one_mul, gMaj_eq_inv_of_lt hw hlt]
      have h2 : (∑ w ∈ multiPerms k,
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ gExc g l w) *
            Polynomial.X ^ gDen g h w) =
          ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ inv w := by
        calc
          (∑ w ∈ multiPerms k,
              Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ gExc g l w) *
                Polynomial.X ^ gDen g h w)
            = ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ gDen g h w := by
                refine Finset.sum_congr rfl fun w hw ↦ ?_
                rw [gExc_eq_zero_of_lt hw hlt, pow_zero, map_one, one_mul]
          _ = ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ inv w :=
                sum_pow_gDen_eq_sum_pow_inv (Polynomial.X : Polynomial (Polynomial ℤ)) h k hg
      exact h1.trans h2.symm
    · have hgl : g + l ≤ n₀ + 1 := Nat.le_of_not_lt hlt
      rw [bivGenPoly_eq_iff_fiber_poly_eq]
      intro t
      rw [sum_pow_gMaj_filter_gDes_eq (Polynomial.X : Polynomial ℤ) k hg hgl t,
        sum_pow_gDen_filter_gExc_eq (Polynomial.X : Polynomial ℤ) k hg hl hh hgl t]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [fiber_poly_eq_of_bivGenPoly_eq (ih (initMults k)) s]

/-- Universal commutative-semiring bivariate generating-sum identity equating
$(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ and $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ over
`multiPerms k` for all `1 ≤ g`, `1 ≤ l`, and `h ≤ g + l`. -/
theorem sum_pow_gDes_gMaj_eq_gExc_gDen {R : Type*} [CommSemiring R] (t q : R) {n g l h : ℕ}
    (k : Fin n → ℕ) (hg : 1 ≤ g) (hl : 1 ≤ l) (hh : h ≤ g + l) :
    (∑ w ∈ multiPerms k, t ^ gDes g l w * q ^ gMaj g l w) =
      ∑ w ∈ multiPerms k, t ^ gExc g l w * q ^ gDen g h w :=
  sum_pow_mul_pow_eq_of_bivGenPoly_eq (bivGenPoly_gDes_gMaj_eq_gExc_gDen k hg hl hh) t q

end JointEquidistribution

/-! ### 3. Conjecture 1.6 and Multipermutation Corollaries -/

section MultipermutationCorollaries

/-- Bivariate generating-polynomial identity equating $(\mathrm{des}_r, \mathrm{maj}_r)$ and
$(\mathrm{exc}_r, \mathrm{den}_r)$ over `multiPerms k` for all `1 ≤ r`. -/
theorem bivGenPoly_desLevel_majLevel_eq_excLevel_denLevel {n r : ℕ} (k : Fin n → ℕ)
    (hr : 1 ≤ r) :
    bivGenPoly k (desLevel r) (majLevel r) = bivGenPoly k (excLevel r) (denLevel r) := by
  have h := bivGenPoly_gDes_gMaj_eq_gExc_gDen k (g := 1) (l := r) (h := r) le_rfl hr (by omega)
  simpa only [bivGenPoly_def, desLevel_def, majLevel_def, excLevel_def, denLevel_def] using h

/-- Universal commutative-semiring bivariate generating-sum identity equating
$(\mathrm{des}_r, \mathrm{maj}_r)$ and $(\mathrm{exc}_r, \mathrm{den}_r)$ over `multiPerms k`
for all `1 ≤ r`. -/
theorem sum_pow_desLevel_majLevel_eq_excLevel_denLevel {R : Type*} [CommSemiring R] (t q : R)
    {n r : ℕ} (k : Fin n → ℕ) (hr : 1 ≤ r) :
    (∑ w ∈ multiPerms k, t ^ desLevel r w * q ^ majLevel r w) =
      ∑ w ∈ multiPerms k, t ^ excLevel r w * q ^ denLevel r w :=
  sum_pow_mul_pow_eq_of_bivGenPoly_eq (bivGenPoly_desLevel_majLevel_eq_excLevel_denLevel k hr) t q

/-- For `1 ≤ r`, the pair $(r\mathrm{exc}, r\mathrm{den})$ is $r$-Euler--Mahonian over
`multiPerms k`. -/
theorem isREulerMahonian_rExc_rDen {n r : ℕ} (k : Fin n → ℕ) (hr : 1 ≤ r) :
    IsREulerMahonian r k (rExc r) (rDen r) := by
  have h := bivGenPoly_gDes_gMaj_eq_gExc_gDen k (g := r) (l := 1) (h := 1) hr le_rfl (by omega)
  rw [isREulerMahonian_def]
  simpa only [bivGenPoly_def, rExc_def, rDen_def, rDes_def, rMaj_def] using h.symm

/-- Universal commutative-semiring bivariate generating-sum identity equating
$(r\mathrm{des}, r\mathrm{maj})$ and $(r\mathrm{exc}, r\mathrm{den})$ over `multiPerms k` for all
`1 ≤ r`. -/
theorem sum_pow_rDes_rMaj_eq_rExc_rDen {R : Type*} [CommSemiring R] (t q : R) {n r : ℕ}
    (k : Fin n → ℕ) (hr : 1 ≤ r) :
    (∑ w ∈ multiPerms k, t ^ rDes r w * q ^ rMaj r w) =
      ∑ w ∈ multiPerms k, t ^ rExc r w * q ^ rDen r w :=
  (isREulerMahonian_rExc_rDen k hr).sum_pow_mul_pow_eq t q |>.symm

/-- Bivariate generating-polynomial equidistribution of $(\mathrm{des}, \mathrm{maj})$ and
$(\mathrm{exc}, \mathrm{den})$ over `multiPerms k`. -/
theorem bivGenPoly_des_maj_eq_exc_den {n : ℕ} (k : Fin n → ℕ) :
    bivGenPoly k des maj = bivGenPoly k exc den := by
  have h := bivGenPoly_gDes_gMaj_eq_gExc_gDen k (g := 1) (l := 1) (h := 1) le_rfl le_rfl (by omega)
  rw [bivGenPoly_def, bivGenPoly_def] at h ⊢
  calc
    (∑ w ∈ multiPerms k,
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ des w) * Polynomial.X ^ maj w)
      = ∑ w ∈ multiPerms k,
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ gDes 1 1 w) *
            Polynomial.X ^ gMaj 1 1 w := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hpos : ∀ x ∈ w, 1 ≤ x := fun x hx ↦ (mem_of_mem_multiPerms hw hx).1
          rw [gDes_one_one hpos, gMaj_one_one hpos]
    _ = ∑ w ∈ multiPerms k,
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ gExc 1 1 w) *
            Polynomial.X ^ gDen 1 1 w := h
    _ = ∑ w ∈ multiPerms k,
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ exc w) * Polynomial.X ^ den w := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hpos : ∀ x ∈ w, 1 ≤ x := fun x hx ↦ (mem_of_mem_multiPerms hw hx).1
          rw [gExc_one_one hpos, gDen_one_one hpos]

/-- The pair $(\mathrm{exc}, \mathrm{den})$ is $1$-Euler--Mahonian over `multiPerms k`. -/
theorem isREulerMahonian_one_exc_den {n : ℕ} (k : Fin n → ℕ) :
    IsREulerMahonian 1 k exc den := by
  rw [isREulerMahonian_def, ← bivGenPoly_des_maj_eq_exc_den k, bivGenPoly_def, bivGenPoly_def]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hpos : ∀ x ∈ w, 1 ≤ x := fun x hx ↦ (mem_of_mem_multiPerms hw hx).1
  rw [rDes_def, rMaj_def, gDes_one_one hpos, gMaj_one_one hpos]

/-- Universal commutative-semiring bivariate generating-sum identity equating
$(\mathrm{des}, \mathrm{maj})$ and $(\mathrm{exc}, \mathrm{den})$ over `multiPerms k`. -/
theorem sum_pow_des_maj_eq_exc_den {R : Type*} [CommSemiring R] (t q : R) {n : ℕ}
    (k : Fin n → ℕ) :
    (∑ w ∈ multiPerms k, t ^ des w * q ^ maj w) =
      ∑ w ∈ multiPerms k, t ^ exc w * q ^ den w :=
  sum_pow_mul_pow_eq_of_bivGenPoly_eq (bivGenPoly_des_maj_eq_exc_den k) t q

/-- For `1 ≤ g` and `1 ≤ l`, the statistic $g\mathrm{maj}_\ell$ is Mahonian over `multiPerms k`.
-/
theorem isMahonian_gMaj {n g l : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g) (hl : 1 ≤ l) :
    IsMahonian k (gMaj g l) := by
  refine isMahonian_of_forall_sum_pow fun q ↦ ?_
  have h := sum_pow_gDes_gMaj_eq_gExc_gDen (1 : _) q k hg hl (by omega : 1 ≤ g + l)
  simp only [one_pow, one_mul] at h
  exact h.trans (sum_pow_gDen_eq_sum_pow_inv q 1 k hg)

/-- For `1 ≤ r`, Rawlings' $r$-major index `rMaj r` is Mahonian over `multiPerms k`. -/
theorem isMahonian_rMaj {n r : ℕ} (k : Fin n → ℕ) (hr : 1 ≤ r) : IsMahonian k (rMaj r) := by
  rw [isMahonian_def, uniGenPoly_def]
  have heq : (∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ rMaj r w) =
      ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ gMaj r 1 w :=
    Finset.sum_congr rfl fun w _ ↦ by rw [rMaj_def]
  rw [heq, ← uniGenPoly_def]
  exact isMahonian_gMaj k hr le_rfl

/-- The major index `maj` is Mahonian over `multiPerms k`. -/
theorem isMahonian_maj {n : ℕ} (k : Fin n → ℕ) : IsMahonian k maj := by
  rw [isMahonian_def, uniGenPoly_def]
  have heq : (∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ maj w) =
      ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ gMaj 1 1 w :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [gMaj_one_one fun x hx ↦ (mem_of_mem_multiPerms hw hx).1]
  rw [heq, ← uniGenPoly_def]
  exact isMahonian_gMaj k le_rfl le_rfl

/-- MacMahon's equidistribution identity $\sum_{w \in \mathfrak{S}_M} q^{\mathrm{inv}(w)} =
\sum_{w \in \mathfrak{S}_M} q^{\mathrm{maj}(w)}$ over any commutative semiring `R`. -/
theorem sum_pow_inv_eq_sum_pow_maj {R : Type*} [CommSemiring R] (q : R) {n : ℕ}
    (k : Fin n → ℕ) :
    (∑ w ∈ multiPerms k, q ^ inv w) = ∑ w ∈ multiPerms k, q ^ maj w :=
  ((isMahonian_maj k).sum_pow_eq q).symm

/-- Closed $q$-multinomial identity $\sum_{w \in \mathfrak{S}_M} q^{\mathrm{maj}(w)} =
\binom{m}{k_1, \dots, k_n}_q$ over any commutative semiring `R`. -/
theorem sum_pow_maj_eq_qMultinom {R : Type*} [CommSemiring R] (q : R) {n : ℕ} (k : Fin n → ℕ) :
    (∑ w ∈ multiPerms k, q ^ maj w) = QAnalogue.qMultinom q (List.ofFn k) :=
  ((isMahonian_maj k).sum_pow_eq q).trans (sum_pow_inv_eq_qMultinom q k)

end MultipermutationCorollaries

/-! ### 4. Uniform-Multiset Equidistribution and Symmetric-Group Specializations -/

section UniformAndPermutationSpecializations

private lemma sum_perm_eq_sum_multiPerms_const_one {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : List ℕ → R) :
    (∑ π : Equiv.Perm (Fin n), f (permToWord π)) =
      ∑ w ∈ multiPerms (fun _ : Fin n ↦ 1), f w := by
  have hcoe : (∑ π : Equiv.Perm (Fin n), f (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n), f (permEquivPermWords n π : List ℕ) :=
    Finset.sum_congr rfl fun π _ ↦ by rw [permEquivPermWords_apply_coe]
  rw [hcoe, Equiv.sum_comp (permEquivPermWords n) (fun w : permWords n ↦ f w.1),
    Finset.sum_coe_sort (permWords n), permWords_def]

/-- Over any uniform multiset $M = \{1^c, \dots, n^c\}$ (`c : ℕ`, generalizing `1 ≤ c`), the pair
$(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ is $(g + \ell - 1)$-Euler--Mahonian for all `1 ≤ g`,
`1 ≤ l`, and `h ≤ g + l`. -/
theorem isREulerMahonian_gExc_gDen_const {n : ℕ} (c : ℕ) {g l h : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hh : h ≤ g + l) :
    IsREulerMahonian (g + l - 1) (fun _ : Fin n ↦ c) (gExc g l) (gDen g h) := by
  rw [isREulerMahonian_def,
    ← bivGenPoly_gDes_gMaj_eq_gExc_gDen (fun _ : Fin n ↦ c) hg hl hh]
  exact bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj c hg hl

/-- Equality of bivariate generating polynomials for $(r\mathrm{des}, r\mathrm{maj})$ and
$(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ ($r = g + \ell - 1$) over any uniform multiset
$M = \{1^c, \dots, n^c\}$. -/
theorem bivGenPoly_rDes_rMaj_eq_gExc_gDen_const {n : ℕ} (c : ℕ) {g l h : ℕ} (hg : 1 ≤ g)
    (hl : 1 ≤ l) (hh : h ≤ g + l) :
    bivGenPoly (fun _ : Fin n ↦ c) (rDes (g + l - 1)) (rMaj (g + l - 1)) =
      bivGenPoly (fun _ : Fin n ↦ c) (gExc g l) (gDen g h) :=
  (isREulerMahonian_gExc_gDen_const c hg hl hh).symm

/-- Universal commutative-semiring bivariate generating-sum identity equating
$(r\mathrm{des}, r\mathrm{maj})$ ($r = g + \ell - 1$) and $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$
over any uniform multiset $M = \{1^c, \dots, n^c\}$. -/
theorem sum_pow_rDes_rMaj_eq_gExc_gDen_const {R : Type*} [CommSemiring R] (t q : R) {n : ℕ}
    (c : ℕ) {g l h : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) (hh : h ≤ g + l) :
    (∑ w ∈ multiPerms (fun _ : Fin n ↦ c),
        t ^ rDes (g + l - 1) w * q ^ rMaj (g + l - 1) w) =
      ∑ w ∈ multiPerms (fun _ : Fin n ↦ c), t ^ gExc g l w * q ^ gDen g h w :=
  sum_pow_mul_pow_eq_of_bivGenPoly_eq (bivGenPoly_rDes_rMaj_eq_gExc_gDen_const c hg hl hh) t q

/-- Explicit formula for $g\mathrm{den}_\ell(\pi)$ on `permToWord π` for `1 ≤ g`. -/
theorem gDen_permToWord {n g l : ℕ} (hg : 1 ≤ g) (π : Equiv.Perm (Fin n)) :
    gDen g l (permToWord π) =
      (∑ i ∈ gExcpSet g l (permToWord π), (i + g - 1)) +
        inv (gExcWord g l (permToWord π)) + inv (gNexcWord g l (permToWord π)) :=
  gDen_eq_of_mem_permWords (permToWord_mem_permWords π) hg

/-- Over `permWords n`, $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ is
$(g + \ell - 1)$-Euler--Mahonian for all `1 ≤ g`, `1 ≤ l`, and `h ≤ g + l`. -/
theorem isREulerMahonian_gExc_gDen_permWords {n g l h : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hh : h ≤ g + l) :
    IsREulerMahonian (g + l - 1) (fun _ : Fin n ↦ 1) (gExc g l) (gDen g h) :=
  isREulerMahonian_gExc_gDen_const 1 hg hl hh

/-- Permutation bivariate generating-sum identity over `Equiv.Perm (Fin n)` equating
$(r\mathrm{des}, r\mathrm{maj})$ ($r = g + \ell - 1$) and $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$
for `1 ≤ g`, `1 ≤ l`, and `h ≤ g + l`. -/
theorem sum_pow_rDes_rMaj_eq_gExc_gDen_perm {R : Type*} [CommSemiring R] (t q : R) (n : ℕ)
    {g l h : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) (hh : h ≤ g + l) :
    (∑ π : Equiv.Perm (Fin n),
        t ^ rDes (g + l - 1) (permToWord π) * q ^ rMaj (g + l - 1) (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n), t ^ gExc g l (permToWord π) * q ^ gDen g h (permToWord π) := by
  rw [sum_perm_eq_sum_multiPerms_const_one n
      (fun w ↦ t ^ rDes (g + l - 1) w * q ^ rMaj (g + l - 1) w),
    sum_perm_eq_sum_multiPerms_const_one n (fun w ↦ t ^ gExc g l w * q ^ gDen g h w)]
  exact sum_pow_rDes_rMaj_eq_gExc_gDen_const t q 1 hg hl hh

/-- Permutation bivariate generating-sum identity over `Equiv.Perm (Fin n)` equating
$(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ and $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ for
`1 ≤ g`, `1 ≤ l`, and `h ≤ g + l`. -/
theorem sum_pow_gDes_gMaj_eq_gExc_gDen_perm {R : Type*} [CommSemiring R] (t q : R) (n : ℕ)
    {g l h : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) (hh : h ≤ g + l) :
    (∑ π : Equiv.Perm (Fin n), t ^ gDes g l (permToWord π) * q ^ gMaj g l (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n), t ^ gExc g l (permToWord π) * q ^ gDen g h (permToWord π) :=
  (sum_pow_gDes_gMaj_perm_eq t q n hg hl).trans (sum_pow_rDes_rMaj_eq_gExc_gDen_perm t q n hg hl hh)

/-- Permutation specialization equating $(r\mathrm{des}, r\mathrm{maj})$ and
$(r\mathrm{exc}, r\mathrm{den})$ over `Equiv.Perm (Fin n)` for `1 ≤ r`. -/
theorem sum_pow_rDes_rMaj_eq_rExc_rDen_perm {R : Type*} [CommSemiring R] (t q : R) (n : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    (∑ π : Equiv.Perm (Fin n), t ^ rDes r (permToWord π) * q ^ rMaj r (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n), t ^ rExc r (permToWord π) * q ^ rDen r (permToWord π) := by
  rw [sum_perm_eq_sum_multiPerms_const_one n (fun w ↦ t ^ rDes r w * q ^ rMaj r w),
    sum_perm_eq_sum_multiPerms_const_one n (fun w ↦ t ^ rExc r w * q ^ rDen r w)]
  exact sum_pow_rDes_rMaj_eq_rExc_rDen t q (fun _ : Fin n ↦ 1) hr

/-- Permutation specialization equating $(r\mathrm{des}, r\mathrm{maj})$ and
$(\mathrm{exc}_r, \mathrm{den}_r)$ over `Equiv.Perm (Fin n)` for `1 ≤ r`. -/
theorem sum_pow_rDes_rMaj_eq_excLevel_denLevel_perm {R : Type*} [CommSemiring R] (t q : R)
    (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ π : Equiv.Perm (Fin n), t ^ rDes r (permToWord π) * q ^ rMaj r (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n),
        t ^ excLevel r (permToWord π) * q ^ denLevel r (permToWord π) := by
  have h := sum_pow_rDes_rMaj_eq_gExc_gDen_perm t q n (g := 1) (l := r) (h := r)
    le_rfl hr (by omega)
  simpa only [Nat.add_comm 1 r, Nat.add_sub_cancel, excLevel_def, denLevel_def] using h

/-- Permutation specialization equating $(r\mathrm{des}, r\mathrm{maj})$ ($r = g + \ell - 1$)
with both $(g\mathrm{exc}_\ell, g\mathrm{den}_\ell)$ and
$(g\mathrm{exc}_\ell, g\mathrm{den}_{g + \ell})$ over `Equiv.Perm (Fin n)` for `1 ≤ g` and
`1 ≤ l`. -/
theorem sum_pow_rDes_rMaj_eq_gExc_gDen_self_and_add_perm {R : Type*} [CommSemiring R] (t q : R)
    (n : ℕ) {g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) :
    (∑ π : Equiv.Perm (Fin n),
        t ^ rDes (g + l - 1) (permToWord π) * q ^ rMaj (g + l - 1) (permToWord π)) =
      (∑ π : Equiv.Perm (Fin n),
        t ^ gExc g l (permToWord π) * q ^ gDen g l (permToWord π)) ∧
    (∑ π : Equiv.Perm (Fin n),
        t ^ rDes (g + l - 1) (permToWord π) * q ^ rMaj (g + l - 1) (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n),
        t ^ gExc g l (permToWord π) * q ^ gDen g (g + l) (permToWord π) :=
  ⟨sum_pow_rDes_rMaj_eq_gExc_gDen_perm t q n hg hl (Nat.le_add_left l g),
   sum_pow_rDes_rMaj_eq_gExc_gDen_perm t q n hg hl le_rfl⟩

/-- Permutation specialization equating $(\mathrm{des}_r, \mathrm{maj}_r)$ and
$(\mathrm{exc}_r, \mathrm{den}_r)$ over `Equiv.Perm (Fin n)` for `1 ≤ r`. -/
theorem sum_pow_desLevel_majLevel_eq_excLevel_denLevel_perm {R : Type*} [CommSemiring R]
    (t q : R) (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ π : Equiv.Perm (Fin n), t ^ desLevel r (permToWord π) * q ^ majLevel r (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n),
        t ^ excLevel r (permToWord π) * q ^ denLevel r (permToWord π) := by
  rw [sum_perm_eq_sum_multiPerms_const_one n (fun w ↦ t ^ desLevel r w * q ^ majLevel r w),
    sum_perm_eq_sum_multiPerms_const_one n (fun w ↦ t ^ excLevel r w * q ^ denLevel r w)]
  exact sum_pow_desLevel_majLevel_eq_excLevel_denLevel t q (fun _ : Fin n ↦ 1) hr

/-- Classical permutation equidistribution of $(\mathrm{exc}, \mathrm{den})$ and
$(\mathrm{des}, \mathrm{maj})$ over `Equiv.Perm (Fin n)`, expressed via
`Equiv.Perm.excedanceCount`, `den (permToWord π)`, `Equiv.Perm.descentCount`, and
`Equiv.Perm.majorIndex`. -/
theorem sum_pow_exc_den_eq_des_maj_perm {R : Type*} [CommSemiring R] (t q : R) (n : ℕ) :
    (∑ π : Equiv.Perm (Fin n), t ^ π.excedanceCount * q ^ den (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n), t ^ π.descentCount * q ^ π.majorIndex := by
  simp_rw [← exc_permToWord, ← des_permToWord, ← maj_permToWord]
  rw [sum_perm_eq_sum_multiPerms_const_one n (fun w ↦ t ^ exc w * q ^ den w),
    sum_perm_eq_sum_multiPerms_const_one n (fun w ↦ t ^ des w * q ^ maj w)]
  exact (sum_pow_des_maj_eq_exc_den t q (fun _ : Fin n ↦ 1)).symm

end UniformAndPermutationSpecializations

/-! ### 5. Intended-Domain Joint Non-Vacuity Verification -/

section NonVacuityWitnesses

private lemma gExc_eq_count_list {g l : ℕ} {w s : List ℕ} (hs : w.lexNormalForm = s)
    (hlen : w.length = s.length) :
    gExc g l w =
      ((List.finRange w.length).filter fun idx : Fin w.length ↦
        decide (s[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧
          l ≤ s[idx.1]'(hlen ▸ idx.2))).length := by
  rw [gExc_def]
  let L := (List.finRange w.length).filter fun idx : Fin w.length ↦
    decide (s[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ l ≤ s[idx.1]'(hlen ▸ idx.2))
  have hto : L.toFinset = Finset.univ.filter fun idx : Fin w.length ↦
      w.lexNormalForm[idx.1]'(by simp) + g ≤ w[idx.1] ∧
        l ≤ w.lexNormalForm[idx.1]'(by simp) := by
    ext idx
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    rw [List.getElem_of_eq hs]
  rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange w.length).filter _)]

private lemma gDesSet_eq_toFinset_list (g l : ℕ) (w : List ℕ) :
    gDesSet g l w =
      (((List.finRange (w.length - 1)).filter fun idx : Fin (w.length - 1) ↦
        decide (w[idx.1 + 1]'(by have := idx.2; omega) + g ≤
            w[idx.1]'(by have := idx.2; omega) ∧
          l ≤ w[idx.1 + 1]'(by have := idx.2; omega))).map
        fun idx : Fin (w.length - 1) ↦ (idx : ℕ) + 1).toFinset := by
  ext x; simp [gDesSet_def]

private lemma gDen_pos_of_pos_idx {g h : ℕ} {w s : List ℕ} (hs : w.lexNormalForm = s)
    (hlen : w.length = s.length) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ w.length)
    (hgap : s[i - 1]'(by omega) + g ≤ w[i - 1]'(by omega))
    (hh : h ≤ w[i - 1]'(by omega)) : 0 < gDen g h w := by
  have hi : i ∈ gExcpSet g h w := by
    rw [mem_gExcpSet_iff]; refine ⟨hi1, hi2, ?_, hh⟩; rwa [List.getElem_of_eq hs]
  have hsum : i ≤ ∑ j ∈ gExcpSet g h w, (j + denGapCount g w j) :=
    le_trans (Nat.le_add_right i _)
      (Finset.single_le_sum (f := fun j ↦ j + denGapCount g w j) (fun _ _ ↦ Nat.zero_le _) hi)
  rw [gDen_def]; omega

private lemma pos_gMaj_of_mem_gDesSet {g l : ℕ} {w : List ℕ} {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ∈ gDesSet g l w) : 0 < gMaj g l w := by
  have hle : i ≤ ∑ j ∈ gDesSet g l w, j :=
    Finset.single_le_sum (f := fun j ↦ j) (fun _ _ ↦ Nat.zero_le _) hi
  rw [gMaj_def]; omega

private lemma phiDen_witness_props {n g h l : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n)
    {w : List ℕ} (hw : w ∈ multiPerms (initMults k)) {lam : Fin (lastMult k) → ℕ}
    (hlam : lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))) :
    let u := phiDen (initMults k) g h w lam
    u ∈ multiPerms k ∧ gDen g h u = gDen g h w + partWeight lam ∧
      PartDiagCond lam (gExc g l u - gExc g l w)
        (gExc g l u + deltaSum k l + gammaSum k g) := by
  have heq : (phiDenEquiv k hg hn (⟨w, hw⟩, ⟨lam, hlam⟩) : List ℕ) =
      phiDen (initMults k) g h w lam := phiDenEquiv_apply_coe k hg hn _
  refine ⟨heq ▸ (phiDenEquiv k hg hn (⟨w, hw⟩, ⟨lam, hlam⟩)).2, ?_, ?_⟩
  · simpa only [heq] using gDen_phiDenEquiv k hg hn (⟨w, hw⟩, ⟨lam, hlam⟩)
  · simpa only [heq] using
      partDiagCond_phiDenEquiv k hg hn hl hgl_ge hgl_le (⟨w, hw⟩, ⟨lam, hlam⟩)

private lemma gExc_phiDen_eq_of_bounds {n g h l : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n)
    {w : List ℕ} (hw : w ∈ multiPerms (initMults k)) {lam : Fin (lastMult k) → ℕ}
    (hlam : lam ∈ boundedPartitions (lastMult k) (multSum (initMults k)))
    {t : ℕ} (hst : gExc g l w ≤ t) (hle_a : t - gExc g l w ≤ lastMult k)
    (hlo : ∀ h1 : 1 ≤ t - gExc g l w,
      t + (deltaSum k l + gammaSum k g) ≤ lam ⟨t - gExc g l w - 1, by omega⟩)
    (hhi : ∀ h2 : t - gExc g l w < lastMult k,
      lam ⟨t - gExc g l w, h2⟩ ≤ t + (deltaSum k l + gammaSum k g)) :
    gExc g l (phiDen (initMults k) g h w lam) = t := by
  have heq : (phiDenEquiv k hg hn (⟨w, hw⟩, ⟨lam, hlam⟩) : List ℕ) =
      phiDen (initMults k) g h w lam := phiDenEquiv_apply_coe k hg hn _
  rw [← heq, gExc_phiDenEquiv_eq_iff k hg hn hl hgl_ge hgl_le _ t]
  exact ⟨hst, ⟨hle_a, hlo, hhi⟩⟩

private lemma phiMaj_witness_props {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n) {w : List ℕ} (hw : w ∈ multiPerms (initMults k))
    {lam : Fin (lastMult k) → ℕ}
    (hlam : lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))) :
    let u := phiMaj n (multSum (initMults k)) g l w lam
    u ∈ multiPerms k ∧ gMaj g l u = gMaj g l w + partWeight lam ∧
      PartDiagCond lam (gDes g l u - gDes g l w)
        (gDes g l u + deltaSum k l + gammaSum k g) := by
  have heq : (phiMajEquiv k hn hg hgl (⟨w, hw⟩, ⟨lam, hlam⟩) : List ℕ) =
      phiMaj n (multSum (initMults k)) g l w lam := phiMajEquiv_apply_coe k hn hg hgl _
  refine ⟨heq ▸ (phiMajEquiv k hn hg hgl (⟨w, hw⟩, ⟨lam, hlam⟩)).2, ?_, ?_⟩
  · simpa only [heq] using gMaj_phiMajEquiv k hn hg hgl (⟨w, hw⟩, ⟨lam, hlam⟩)
  · simpa only [heq] using partDiagCond_phiMajEquiv k hn hg hgl (⟨w, hw⟩, ⟨lam, hlam⟩)

private lemma gDes_phiMaj_eq_of_bounds {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n) {w : List ℕ} (hw : w ∈ multiPerms (initMults k))
    {lam : Fin (lastMult k) → ℕ}
    (hlam : lam ∈ boundedPartitions (lastMult k) (multSum (initMults k)))
    {t : ℕ} (hst : gDes g l w ≤ t) (hle_a : t - gDes g l w ≤ lastMult k)
    (hlo : ∀ h1 : 1 ≤ t - gDes g l w,
      t + (deltaSum k l + gammaSum k g) ≤ lam ⟨t - gDes g l w - 1, by omega⟩)
    (hhi : ∀ h2 : t - gDes g l w < lastMult k,
      lam ⟨t - gDes g l w, h2⟩ ≤ t + (deltaSum k l + gammaSum k g)) :
    gDes g l (phiMaj n (multSum (initMults k)) g l w lam) = t := by
  have heq : (phiMajEquiv k hn hg hgl (⟨w, hw⟩, ⟨lam, hlam⟩) : List ℕ) =
      phiMaj n (multSum (initMults k)) g l w lam := phiMajEquiv_apply_coe k hn hg hgl _
  rw [← heq, gDes_phiMajEquiv_eq_iff k hn hg hgl _ t]
  exact ⟨hst, ⟨hle_a, hlo, hhi⟩⟩

private lemma nonuniform_witness_1_7_den_eval :
    ([3, 2, 2, 4, 1, 4, 3, 1, 2, 1] : List ℕ).lexNormalForm =
      [1, 1, 1, 2, 2, 2, 3, 3, 4, 4] ∧
    ([3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1] : List ℕ).lexNormalForm =
      [1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5] ∧
    ((List.finRange 10).filter fun idx : Fin 10 ↦
      decide (([1, 1, 1, 2, 2, 2, 3, 3, 4, 4] : List ℕ)[idx.1] + 2 ≤
        ([3, 2, 2, 4, 1, 4, 3, 1, 2, 1] : List ℕ)[idx.1] ∧
        2 ≤ ([1, 1, 1, 2, 2, 2, 3, 3, 4, 4] : List ℕ)[idx.1])).length = 2 ∧
    ((List.finRange 14).filter fun idx : Fin 14 ↦
      decide (([1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5] : List ℕ)[idx.1] + 2 ≤
        ([3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1] : List ℕ)[idx.1] ∧
        2 ≤ ([1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5] : List ℕ)[idx.1])).length = 4 := by
  have hw : ([3, 2, 2, 4, 1, 4, 3, 1, 2, 1] : List ℕ) ∈
      multiPerms (![3, 3, 2, 2] : Fin 4 → ℕ) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hu : ([3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1] : List ℕ) ∈
      multiPerms (![3, 3, 2, 2, 4] : Fin 5 → ℕ) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  refine ⟨?_, ?_, by decide, by decide⟩
  · rw [lexNormalForm_of_mem_multiPerms hw, sortedWord_def]; decide
  · rw [lexNormalForm_of_mem_multiPerms hu, sortedWord_def]; decide

private lemma gDesSet_w_maj_1_7 :
    gDesSet 2 2 [4, 2, 4, 2, 3, 3, 1, 1, 2, 1] = {1, 3} := by
  rw [gDesSet_eq_toFinset_list]; decide

private lemma nonuniform_witness_1_7_maj_init :
    ([4, 2, 4, 2, 3, 3, 1, 1, 2, 1] : List ℕ) ∈
      multiPerms (![3, 3, 2, 2] : Fin 4 → ℕ) ∧
    Antitone (![9, 9, 5, 4] : Fin 4 → ℕ) ∧
    (∀ i : Fin 4, (![9, 9, 5, 4] : Fin 4 → ℕ) i ≤ 10) := by
  refine ⟨mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩,
    ?_, by decide⟩
  change ∀ i j : Fin 4, i ≤ j →
    (![9, 9, 5, 4] : Fin 4 → ℕ) j ≤ (![9, 9, 5, 4] : Fin 4 → ℕ) i
  decide

private lemma example_phiDen_final :
    ([3, 2, 2, 4, 1, 4, 3, 1, 2, 1] : List ℕ) ∈
      multiPerms (![3, 3, 2, 2] : Fin 4 → ℕ) ∧
    phiDen (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3
      [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] ![9, 9, 5, 4] =
      [3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1] :=
  ⟨example_phiDen_3224143121.1,
    example_phiDen_3224143121.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma mem_boundedPartitions_lastMult_aux :
    let k : Fin 5 → ℕ := ![3, 3, 2, 2, 4]
    let lam : Fin 4 → ℕ := ![9, 9, 5, 4]
    lam ∈ boundedPartitions (lastMult k) (multSum (initMults k)) := by
  intro k lam
  have hk_init : initMults k = ![3, 3, 2, 2] := by ext i; fin_cases i <;> rfl
  have hm_sum : multSum (initMults k) = 10 := by
    rw [hk_init, multSum_def, Fin.sum_univ_four]; rfl
  rw [hm_sum]
  have h : ∀ (b : ℕ) (hb : b = 4) (f : Fin 4 → ℕ),
      Antitone f → (∀ i : Fin 4, f i ≤ 10) →
      @Membership.mem (Fin 4 → ℕ) (Finset (Fin b → ℕ))
        (by subst hb; exact SetLike.instMembership) (boundedPartitions b 10) f := by
    rintro b rfl f hf1 hf2
    exact mem_boundedPartitions_iff.mpr ⟨hf1, hf2⟩
  exact h (lastMult k) rfl lam
    nonuniform_witness_1_7_maj_init.2.1 nonuniform_witness_1_7_maj_init.2.2

private lemma nonuniform_witness_1_7_den :
    let k : Fin 5 → ℕ := ![3, 3, 2, 2, 4]
    let w_den : List ℕ := [3, 2, 2, 4, 1, 4, 3, 1, 2, 1]
    let u_den : List ℕ := [3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1]
    let lam : Fin 4 → ℕ := ![9, 9, 5, 4]
    u_den = phiDen (initMults k) 2 3 w_den lam ∧
      w_den ∈ multiPerms (initMults k) ∧ u_den ∈ multiPerms k ∧
      0 < gExc 2 2 w_den ∧ 0 < gExc 2 2 u_den ∧
      0 < gExc 2 2 u_den - gExc 2 2 w_den ∧ gExc 2 2 u_den - gExc 2 2 w_den < lastMult k ∧
      0 < gDen 2 3 w_den ∧ 0 < gDen 2 3 u_den ∧
      PartDiagCond lam (gExc 2 2 u_den - gExc 2 2 w_den)
        (gExc 2 2 u_den + deltaSum k 2 + gammaSum k 2) := by
  intro k w_den u_den lam
  have hk_init : initMults k = ![3, 3, 2, 2] := by ext i; fin_cases i <;> rfl
  have hk_last : lastMult k = 4 := rfl
  have hsnoc_k : Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 4 = k := by
    ext i; fin_cases i <;> rfl
  have hm10 : multSum (![3, 3, 2, 2] : Fin 4 → ℕ) = 10 := by
    rw [multSum_def, Fin.sum_univ_four]; rfl
  have hw_ex' : ([3, 2, 2, 4, 1, 4, 3, 1, 2, 1] : List ℕ) ∈
      multiPerms (![3, 3, 2, 2] : Fin 4 → ℕ) := example_phiDen_final.1
  have hu_ex : phiDen (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3
      [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] ![9, 9, 5, 4] =
      [3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1] := example_phiDen_final.2
  have hlam_ex' : (![9, 9, 5, 4] : Fin 4 → ℕ) ∈
      boundedPartitions 4 (multSum (![3, 3, 2, 2] : Fin 4 → ℕ)) := by
    rw [hm10, mem_boundedPartitions_iff]
    exact ⟨nonuniform_witness_1_7_maj_init.2.1, nonuniform_witness_1_7_maj_init.2.2⟩
  have hw_den_init : w_den ∈ multiPerms (initMults k) := hk_init ▸ hw_ex'
  have hu_den_eq : phiDen (initMults k) 2 3 w_den lam = u_den := by
    rw [hk_init]; exact hu_ex
  have hu_den_mem : u_den ∈ multiPerms k := by
    dsimp only [u_den]
    rw [← hsnoc_k, ← hu_ex]
    exact phiDen_mem_multiPerms (by omega) hw_ex' hlam_ex'
  have hgden_eq : gDen 2 3 u_den = gDen 2 3 w_den + partWeight lam := by
    dsimp only [u_den]
    rw [← hu_ex]
    exact gDen_phiDen_snoc (by omega) (by omega) hw_ex' hlam_ex'
  have hdiag_den : PartDiagCond lam (gExc 2 2 u_den - gExc 2 2 w_den)
      (gExc 2 2 u_den + deltaSum k 2 + gammaSum k 2) := by
    have h := partDiagCond_phiDen_snoc (k' := ![3, 3, 2, 2]) (a := 4) (g := 2) (h := 3) (l := 2)
      (by omega) (by omega) (by omega) (by omega) hw_ex' hlam_ex'
    dsimp only [u_den, w_den, lam]
    rw [hsnoc_k, hu_ex] at h
    exact h
  have hexc_w_den : gExc 2 2 w_den = 2 := by
    rw [gExc_eq_count_list nonuniform_witness_1_7_den_eval.1 rfl]
    exact nonuniform_witness_1_7_den_eval.2.2.1
  have hexc_u_den : gExc 2 2 u_den = 4 := by
    rw [gExc_eq_count_list nonuniform_witness_1_7_den_eval.2.1 rfl]
    exact nonuniform_witness_1_7_den_eval.2.2.2
  have hden_w_pos : 0 < gDen 2 3 w_den := by
    dsimp only [w_den]
    exact gDen_pos_of_pos_idx nonuniform_witness_1_7_den_eval.1 rfl (i := 1)
      (by decide) (by decide) (by decide) (by decide)
  have hden_u_pos : 0 < gDen 2 3 u_den := by
    rw [hgden_eq]; exact Nat.lt_of_lt_of_le hden_w_pos (Nat.le_add_right _ _)
  exact ⟨hu_den_eq.symm, hw_den_init, hu_den_mem,
    by rw [hexc_w_den]; omega, by rw [hexc_u_den]; omega,
    by rw [hexc_w_den, hexc_u_den]; omega,
    by rw [hexc_w_den, hexc_u_den, hk_last]; omega,
    hden_w_pos, hden_u_pos, hdiag_den⟩

private lemma nonuniform_witness_1_7_maj
    (u_maj : List ℕ)
    (hu_maj : u_maj = phiMaj 5
      (multSum (initMults (![3, 3, 2, 2, 4] : Fin 5 → ℕ))) 2 2
      [4, 2, 4, 2, 3, 3, 1, 1, 2, 1] ![9, 9, 5, 4]) :
    let k : Fin 5 → ℕ := ![3, 3, 2, 2, 4]
    let w_maj : List ℕ := [4, 2, 4, 2, 3, 3, 1, 1, 2, 1]
    let lam : Fin 4 → ℕ := ![9, 9, 5, 4]
    w_maj ∈ multiPerms (initMults k) ∧ u_maj ∈ multiPerms k ∧
      0 < gDes 2 2 w_maj ∧ 0 < gDes 2 2 u_maj ∧
      0 < gDes 2 2 u_maj - gDes 2 2 w_maj ∧ gDes 2 2 u_maj - gDes 2 2 w_maj < lastMult k ∧
      0 < gMaj 2 2 w_maj ∧ 0 < gMaj 2 2 u_maj ∧
      PartDiagCond lam (gDes 2 2 u_maj - gDes 2 2 w_maj)
        (gDes 2 2 u_maj + deltaSum k 2 + gammaSum k 2) := by
  intro k w_maj lam
  have hk_init : initMults k = ![3, 3, 2, 2] := by ext i; fin_cases i <;> rfl
  have hk_last : lastMult k = 4 := rfl
  have hsnoc_k : Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 4 = k := by
    ext i; fin_cases i <;> rfl
  have hm10 : multSum (![3, 3, 2, 2] : Fin 4 → ℕ) = 10 := by
    rw [multSum_def, Fin.sum_univ_four]; rfl
  have hkap : deltaSum k 2 + gammaSum k 2 = 5 := by
    rw [deltaSum_def, gammaSum_def, Finset.sum_filter, Finset.sum_filter]
    simp [k, Fin.sum_univ_five]
  have hw_maj_4 : ([4, 2, 4, 2, 3, 3, 1, 1, 2, 1] : List ℕ) ∈
      multiPerms (![3, 3, 2, 2] : Fin 4 → ℕ) :=
    nonuniform_witness_1_7_maj_init.1
  have hlam_4 : (![9, 9, 5, 4] : Fin 4 → ℕ) ∈
      boundedPartitions 4 (multSum (![3, 3, 2, 2] : Fin 4 → ℕ)) := by
    rw [hm10, mem_boundedPartitions_iff]
    exact ⟨nonuniform_witness_1_7_maj_init.2.1, nonuniform_witness_1_7_maj_init.2.2⟩
  have hw_maj_init : w_maj ∈ multiPerms (initMults k) := hk_init ▸ hw_maj_4
  have hu_maj_snoc : u_maj = phiMaj (4 + 1) (multSum (![3, 3, 2, 2] : Fin 4 → ℕ)) 2 2
      [4, 2, 4, 2, 3, 3, 1, 1, 2, 1] ![9, 9, 5, 4] := by
    rw [hu_maj, hk_init]
  have hu_maj_mem : u_maj ∈ multiPerms k := by
    rw [hu_maj_snoc, ← hsnoc_k]
    exact phiMaj_mem_multiPerms hw_maj_4 hlam_4
  have hgmaj_eq : gMaj 2 2 u_maj = gMaj 2 2 w_maj + partWeight lam := by
    rw [hu_maj_snoc]
    exact gMaj_phiMaj_snoc (by omega) (by omega) hw_maj_4 hlam_4
  have hdiag_maj : PartDiagCond lam (gDes 2 2 u_maj - gDes 2 2 w_maj)
      (gDes 2 2 u_maj + deltaSum k 2 + gammaSum k 2) := by
    have h := partDiagCond_phiMaj_snoc (k' := ![3, 3, 2, 2]) (a := 4) (g := 2) (l := 2)
      (by omega) (by omega) hw_maj_4 hlam_4
    rw [hsnoc_k, ← hu_maj_snoc] at h
    exact h
  have hgdes_set_w_maj : gDesSet 2 2 w_maj = {1, 3} := gDesSet_w_maj_1_7
  have hdes_w_maj : gDes 2 2 w_maj = 2 := by rw [gDes_def, hgdes_set_w_maj]; decide
  have hdes_u_maj : gDes 2 2 u_maj = 4 := by
    have hs_le : 2 ≤ gDes 2 2 u_maj := by
      rw [← hdes_w_maj, hu_maj_snoc]
      exact gDes_le_gDes_phiMaj_snoc (by omega) (by omega) hw_maj_4 hlam_4
    have hdiag_t : PartDiagCond lam (gDes 2 2 u_maj - 2) (gDes 2 2 u_maj + 5) := by
      simpa only [hdes_w_maj, Nat.add_assoc, hkap] using hdiag_maj
    have hdiag_4 : PartDiagCond lam (4 - 2) (4 + 5) := by
      dsimp only [lam]
      exact ⟨by decide, fun _ ↦ by decide +revert, fun _ ↦ by decide +revert⟩
    exact partDiagCond_unique nonuniform_witness_1_7_maj_init.2.1 hs_le (by omega)
      hdiag_t hdiag_4
  have hmaj_w_pos : 0 < gMaj 2 2 w_maj :=
    pos_gMaj_of_mem_gDesSet le_rfl (hgdes_set_w_maj ▸ Finset.mem_insert_self 1 {3})
  have hmaj_u_pos : 0 < gMaj 2 2 u_maj := by
    rw [hgmaj_eq]; exact Nat.lt_of_lt_of_le hmaj_w_pos (Nat.le_add_right _ _)
  exact ⟨hw_maj_init, hu_maj_mem,
    by rw [hdes_w_maj]; omega, by rw [hdes_u_maj]; omega,
    by rw [hdes_w_maj, hdes_u_maj]; omega,
    by rw [hdes_w_maj, hdes_u_maj, hk_last]; omega,
    hmaj_w_pos, hmaj_u_pos, hdiag_maj⟩

/-- Non-degenerate joint witness on $M = \{1^3, 2^3, 3^2, 4^2, 5^4\}$ with $n = 5 \ge 4$,
$k_i \ge 2$, $g = 2$, $\ell = 2$, $h = 3$ ($1 < h < g + \ell = 4$, $g + \ell \le n$), simultaneously
inhabiting the hypotheses, strict intermediate transitions $0 < t - s < k_n$, and strictly
positive statistics for $\Phi^{\mathrm{den}}_{2, 3}$, $\Phi^{\mathrm{maj}}_{2, 2}$,
and Theorem 1.7. -/
theorem nonuniform_witness_1_7 :
    let k : Fin 5 → ℕ := ![3, 3, 2, 2, 4]
    let w_den : List ℕ := [3, 2, 2, 4, 1, 4, 3, 1, 2, 1]
    let w_maj : List ℕ := [4, 2, 4, 2, 3, 3, 1, 1, 2, 1]
    let lam : Fin 4 → ℕ := ![9, 9, 5, 4]
    ∃ u_den u_maj : List ℕ,
      u_den = phiDen (initMults k) 2 3 w_den lam ∧
      u_maj = phiMaj 5 (multSum (initMults k)) 2 2 w_maj lam ∧
      (∀ i : Fin 5, 2 ≤ k i) ∧
      w_den ∈ multiPerms (initMults k) ∧ u_den ∈ multiPerms k ∧
      w_maj ∈ multiPerms (initMults k) ∧ u_maj ∈ multiPerms k ∧
      lam ∈ boundedPartitions (lastMult k) (multSum (initMults k)) ∧
      0 < gExc 2 2 w_den ∧ 0 < gExc 2 2 u_den ∧
      0 < gExc 2 2 u_den - gExc 2 2 w_den ∧ gExc 2 2 u_den - gExc 2 2 w_den < lastMult k ∧
      0 < gDen 2 3 w_den ∧ 0 < gDen 2 3 u_den ∧
      PartDiagCond lam (gExc 2 2 u_den - gExc 2 2 w_den)
        (gExc 2 2 u_den + deltaSum k 2 + gammaSum k 2) ∧
      0 < gDes 2 2 w_maj ∧ 0 < gDes 2 2 u_maj ∧
      0 < gDes 2 2 u_maj - gDes 2 2 w_maj ∧ gDes 2 2 u_maj - gDes 2 2 w_maj < lastMult k ∧
      0 < gMaj 2 2 w_maj ∧ 0 < gMaj 2 2 u_maj ∧
      PartDiagCond lam (gDes 2 2 u_maj - gDes 2 2 w_maj)
        (gDes 2 2 u_maj + deltaSum k 2 + gammaSum k 2) ∧
      bivGenPoly k (gDes 2 2) (gMaj 2 2) = bivGenPoly k (gExc 2 2) (gDen 2 3) := by
  dsimp only
  let u_maj := phiMaj 5
    (multSum (initMults (![3, 3, 2, 2, 4] : Fin 5 → ℕ))) 2 2
    [4, 2, 4, 2, 3, 3, 1, 1, 2, 1] ![9, 9, 5, 4]
  obtain ⟨hu_den_eq, hwd, hud, hew, heu, hed1, hed2, hdw, hdu, hdiag_d⟩ :=
    nonuniform_witness_1_7_den
  obtain ⟨hwm, hum, hsw, hsu, hsd1, hsd2, hmw, hmu, hdiag_m⟩ :=
    nonuniform_witness_1_7_maj u_maj rfl
  have hpoly := bivGenPoly_gDes_gMaj_eq_gExc_gDen (g := 2) (l := 2) (h := 3)
    (![3, 3, 2, 2, 4] : Fin 5 → ℕ) (by omega) (by omega) (by omega)
  refine ⟨[3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1], u_maj,
    hu_den_eq, rfl, fun i ↦ by fin_cases i <;> decide,
    hwd, hud, hwm, hum, mem_boundedPartitions_lastMult_aux,
    hew, heu, hed1, hed2, hdw, hdu, hdiag_d,
    hsw, hsu, hsd1, hsd2, hmw, hmu, hdiag_m, hpoly⟩

/-- Non-degenerate joint witness on the uniform multiset $M = \{1^2, 2^2, 3^2, 4^2\}$ with
$n = 4 \ge 4$, $c = 2 \ge 2$, $g = 2$, $\ell = 2$, $h = 3$ ($1 < h < g + \ell = 4$,
$g + \ell \le n$), certifying strict diagonal transitions $0 < t - s < c$ under
$\Phi^{\mathrm{den}}_{2, 3}$ and $\Phi^{\mathrm{maj}}_{2, 2}$, simultaneous strict positivity on
$M$, and Theorem 1.8. -/
theorem uniform_witness_1_8 :
    let k : Fin 4 → ℕ := fun _ ↦ 2
    let w₀ : List ℕ := [3, 2, 1, 3, 2, 1]
    let lam : Fin 2 → ℕ := ![6, 3]
    let w_pos : List ℕ := [4, 2, 4, 1, 3, 2, 3, 1]
    ∃ u_den u_maj : List ℕ,
      u_den = phiDen (initMults k) 2 3 w₀ lam ∧
      u_maj = phiMaj 4 (multSum (initMults k)) 2 2 w₀ lam ∧
      w₀ ∈ multiPerms (initMults k) ∧ u_den ∈ multiPerms k ∧ u_maj ∈ multiPerms k ∧
      lam ∈ boundedPartitions (lastMult k) (multSum (initMults k)) ∧
      0 < gExc 2 2 u_den - gExc 2 2 w₀ ∧ gExc 2 2 u_den - gExc 2 2 w₀ < lastMult k ∧
      0 < gExc 2 2 u_den ∧ 0 < gDen 2 3 w₀ ∧ 0 < gDen 2 3 u_den ∧
      PartDiagCond lam (gExc 2 2 u_den - gExc 2 2 w₀)
        (gExc 2 2 u_den + deltaSum k 2 + gammaSum k 2) ∧
      0 < gDes 2 2 u_maj - gDes 2 2 w₀ ∧ gDes 2 2 u_maj - gDes 2 2 w₀ < lastMult k ∧
      0 < gDes 2 2 u_maj ∧ 0 < gMaj 2 2 w₀ ∧ 0 < gMaj 2 2 u_maj ∧
      PartDiagCond lam (gDes 2 2 u_maj - gDes 2 2 w₀)
        (gDes 2 2 u_maj + deltaSum k 2 + gammaSum k 2) ∧
      w_pos ∈ multiPerms k ∧
      0 < gExc 2 2 w_pos ∧ 0 < gDen 2 3 w_pos ∧
      0 < gDes 2 2 w_pos ∧ 0 < gMaj 2 2 w_pos ∧
      0 < rDes 3 w_pos ∧ 0 < rMaj 3 w_pos ∧
      IsREulerMahonian 3 k (gExc 2 2) (gDen 2 3) := by
  intro k w₀ lam w_pos
  let u_den := phiDen (initMults k) 2 3 w₀ lam
  let u_maj := phiMaj 4 (multSum (initMults k)) 2 2 w₀ lam
  refine ⟨u_den, u_maj, rfl, rfl, ?_⟩
  have hk_init : initMults k = (fun _ : Fin 3 ↦ 2) := by ext i; rfl
  have hk_last : lastMult k = 2 := rfl
  have hm_sum : multSum (fun _ : Fin 3 ↦ 2) = 6 := by rw [multSum_def, Fin.sum_univ_three]
  have hkap : deltaSum k 2 + gammaSum k 2 = 4 :=
    deltaSum_add_gammaSum_const 2 (by decide) (by decide) (by decide)
  have hw₀_k' : w₀ ∈ multiPerms (fun _ : Fin 3 ↦ 2) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hw₀_init : w₀ ∈ multiPerms (initMults k) := hk_init ▸ hw₀_k'
  have hlam_init : lam ∈ boundedPartitions (lastMult k) (multSum (initMults k)) := by
    change lam ∈ boundedPartitions 2 (multSum (initMults k))
    rw [hk_init, hm_sum, mem_boundedPartitions_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> decide⟩
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hden_props :=
    phiDen_witness_props k (g := 2) (h := 3) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) hw₀_init hlam_init
  have hu_den_mem : u_den ∈ multiPerms k := hden_props.1
  have hgden_eq : gDen 2 3 u_den = gDen 2 3 w₀ + partWeight lam := hden_props.2.1
  have hdiag_den : PartDiagCond lam (gExc 2 2 u_den - gExc 2 2 w₀)
      (gExc 2 2 u_den + deltaSum k 2 + gammaSum k 2) := hden_props.2.2
  have hexc_w₀ : gExc 2 2 w₀ = 0 := gExc_eq_zero_of_lt hw₀_k' (by decide)
  have hexc_u_den : gExc 2 2 u_den = 1 := by
    have hlo : ∀ _ : 1 ≤ 1 - gExc 2 2 w₀,
        1 + (deltaSum k 2 + gammaSum k 2) ≤
          lam ⟨1 - gExc 2 2 w₀ - 1, by
            have := hk_last; change 1 - gExc 2 2 w₀ - 1 < lastMult k; omega⟩ := by
      intro _; have h1 : (⟨1 - gExc 2 2 w₀ - 1, by
        have := hk_last; change 1 - gExc 2 2 w₀ - 1 < lastMult k; omega⟩ : Fin 2) = 0 :=
        Fin.ext (by dsimp; omega)
      rw [h1, hkap]; decide
    have hhi : ∀ h2 : 1 - gExc 2 2 w₀ < lastMult k,
        lam ⟨1 - gExc 2 2 w₀, h2⟩ ≤ 1 + (deltaSum k 2 + gammaSum k 2) := by
      intro h2; have h1 : (⟨1 - gExc 2 2 w₀, h2⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
      rw [h1, hkap]; decide
    exact gExc_phiDen_eq_of_bounds k (by decide) (by decide) (by decide) (by decide) (by decide)
      hw₀_init hlam_init (t := 1) (by omega) (by rw [hexc_w₀, hk_last]; decide) hlo hhi
  have hden_w₀_pos : 0 < gDen 2 3 w₀ := by
    have hlex : w₀.lexNormalForm = [1, 1, 2, 2, 3, 3] := by
      rw [lexNormalForm_of_mem_multiPerms hw₀_k', sortedWord_def]; decide
    exact gDen_pos_of_pos_idx hlex rfl (i := 1) (by decide) (by decide) (by decide) (by decide)
  have hden_u_pos : 0 < gDen 2 3 u_den := by omega
  have hmaj_props :=
    phiMaj_witness_props k (g := 2) (l := 2) (by decide) (by decide) (by decide) hw₀_init hlam_init
  have hu_maj_mem : u_maj ∈ multiPerms k := hmaj_props.1
  have hgmaj_eq : gMaj 2 2 u_maj = gMaj 2 2 w₀ + partWeight lam := hmaj_props.2.1
  have hdiag_maj : PartDiagCond lam (gDes 2 2 u_maj - gDes 2 2 w₀)
      (gDes 2 2 u_maj + deltaSum k 2 + gammaSum k 2) := hmaj_props.2.2
  have hdes_w₀ : gDes 2 2 w₀ = 0 := gDes_eq_zero_of_lt hw₀_k' (by decide)
  have hdes_u_maj : gDes 2 2 u_maj = 1 := by
    have hlo : ∀ _ : 1 ≤ 1 - gDes 2 2 w₀,
        1 + (deltaSum k 2 + gammaSum k 2) ≤
          lam ⟨1 - gDes 2 2 w₀ - 1, by
            have := hk_last; change 1 - gDes 2 2 w₀ - 1 < lastMult k; omega⟩ := by
      intro _; have h1 : (⟨1 - gDes 2 2 w₀ - 1, by
        have := hk_last; change 1 - gDes 2 2 w₀ - 1 < lastMult k; omega⟩ : Fin 2) = 0 :=
        Fin.ext (by dsimp; omega)
      rw [h1, hkap]; decide
    have hhi : ∀ h2 : 1 - gDes 2 2 w₀ < lastMult k,
        lam ⟨1 - gDes 2 2 w₀, h2⟩ ≤ 1 + (deltaSum k 2 + gammaSum k 2) := by
      intro h2; have h1 : (⟨1 - gDes 2 2 w₀, h2⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
      rw [h1, hkap]; decide
    exact gDes_phiMaj_eq_of_bounds k (by decide) (by decide) (by decide) hw₀_init hlam_init (t := 1)
      (by omega) (by rw [hdes_w₀, hk_last]; decide) hlo hhi
  have hmaj_w₀_pos : 0 < gMaj 2 2 w₀ := by
    rw [gMaj_eq_inv_of_lt hw₀_k' (by decide)]; simp [w₀, inv_cons]
  have hmaj_u_pos : 0 < gMaj 2 2 u_maj := by omega
  have hw_pos_mem : w_pos ∈ multiPerms k :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hlex_pos : w_pos.lexNormalForm = [1, 1, 2, 2, 3, 3, 4, 4] := by
    rw [lexNormalForm_of_mem_multiPerms hw_pos_mem, sortedWord_def]; decide
  have hexc_pos : 0 < gExc 2 2 w_pos := by rw [gExc_eq_count_list hlex_pos rfl]; decide
  have hden_pos : 0 < gDen 2 3 w_pos :=
    gDen_pos_of_pos_idx hlex_pos rfl (i := 3) (by decide) (by decide) (by decide) (by decide)
  have hdes_pos_mem : 1 ∈ gDesSet 2 2 w_pos :=
    mem_gDesSet_iff.mpr ⟨le_rfl, by decide, by decide, by decide⟩
  have hdes_pos : 0 < gDes 2 2 w_pos := by
    rw [gDes_def, Finset.card_pos]; exact ⟨1, hdes_pos_mem⟩
  have hmaj_pos : 0 < gMaj 2 2 w_pos := pos_gMaj_of_mem_gDesSet le_rfl hdes_pos_mem
  have hrdes_pos_mem : 3 ∈ gDesSet 3 1 w_pos :=
    mem_gDesSet_iff.mpr ⟨by decide, by decide, by decide, by decide⟩
  have hrdes_pos : 0 < rDes 3 w_pos := by
    rw [rDes_def, gDes_def, Finset.card_pos]; exact ⟨3, hrdes_pos_mem⟩
  have hrmaj_pos : 0 < rMaj 3 w_pos := by
    rw [rMaj_def]; exact pos_gMaj_of_mem_gDesSet (by decide) hrdes_pos_mem
  exact ⟨hw₀_init, hu_den_mem, hu_maj_mem, hlam_init,
    by rw [hexc_w₀, hexc_u_den]; decide, by rw [hexc_w₀, hexc_u_den, hk_last]; decide,
    by rw [hexc_u_den]; decide, hden_w₀_pos, hden_u_pos, hdiag_den,
    by rw [hdes_w₀, hdes_u_maj]; decide, by rw [hdes_w₀, hdes_u_maj, hk_last]; decide,
    by rw [hdes_u_maj]; decide, hmaj_w₀_pos, hmaj_u_pos, hdiag_maj,
    hw_pos_mem, hexc_pos, hden_pos, hdes_pos, hmaj_pos, hrdes_pos, hrmaj_pos,
    isREulerMahonian_gExc_gDen_const 2 (by decide) (by decide) (by decide)⟩

end NonVacuityWitnesses

end Papers.arxiv_2601_20201
