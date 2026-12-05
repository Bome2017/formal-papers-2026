module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2608_24081.DualityMapScalar

/-!
# Normalized $L_p$ Duality Map and Hölder Stability Estimate

This module formalizes the finite-dimensional $\ell_p$ norm, the normalized duality map
$J_p : \mathbb{R}^m \setminus \{0\} \to \partial B_q^m$, and its sharp Hölder continuity estimate
from Section 3.1 (`lem:mazur-map-section`) and Appendix A (`app:duality-map`) of
*Volume and Projection Inequalities II: Determinants and $L_p$-Sums* (`arXiv:2608.24081`):

1. **Finite-dimensional $\ell_p$ norm (`lpNorm`)**: definition
   $\|u\|_p = \left(\sum_{i=0}^{m-1} |u_i|^p\right)^{1/p}$, nonnegativity (`lpNorm_nonneg`),
   definiteness (`lpNorm_eq_zero_iff`), power identity (`lpNorm_rpow_self`), negation invariance
   (`lpNorm_neg`), and positive homogeneity (`lpNorm_smul_of_nonneg`).
2. **Normalized duality map (`dualityMap`)**: definition
   $J_p(u)_i = \phi_p(u_i) / \|u\|_p^{p-1}$ for $u \neq 0$ (and $0$ at $u = 0$), unit-sphere
   normalization `lpNorm_dualityMap_eq_one` ($\|J_p(u)\|_q = 1$), duality pairing
   `sum_dualityMap_mul_eq_lpNorm` ($\langle J_p(u), u \rangle = \|u\|_p$), oddness
   (`dualityMap_neg`), and positive scale invariance (`dualityMap_smul_of_pos`).
3. **Sharp Hölder estimate (`dualityMap_holder_bound`)**: for $1 < p \le 2$, Hölder conjugate $q$,
   and nonzero $u, v \in \mathbb{R}^m$,
   $\|J_p(u) - J_p(v)\|_q \le 2 \left(\frac{\|u - v\|_p}{\|u\|_p + \|v\|_p}\right)^{p - 1}$.

## Main declarations

- `Papers.arxiv_2608_24081.lpNorm`
- `Papers.arxiv_2608_24081.dualityMap`
- `Papers.arxiv_2608_24081.lpNorm_dualityMap_eq_one`
- `Papers.arxiv_2608_24081.sum_dualityMap_mul_eq_lpNorm`
- `Papers.arxiv_2608_24081.dualityMap_holder_bound`

## Source correspondence

- Section 3.1 (, L733–750) and Appendix A (L2047–2074):
  `lpNorm`, `dualityMap`, `lpNorm_dualityMap_eq_one`, `sum_dualityMap_mul_eq_lpNorm`,
  `dualityMap_holder_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2608_24081

section LpNorm

/-- The $\ell_p$ norm $\|u\|_p = \left(\sum_{i=0}^{m-1} |u_i|^p\right)^{1/p}$ on `Fin m → ℝ`. -/
def lpNorm {m : ℕ} (p : ℝ) (u : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, |u i| ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def {m : ℕ} (p : ℝ) (u : Fin m → ℝ) :
    lpNorm p u = (∑ i : Fin m, |u i| ^ p) ^ (1 / p) := by rfl

/-- Nonnegativity of `lpNorm`. -/
theorem lpNorm_nonneg {m : ℕ} (p : ℝ) (u : Fin m → ℝ) : 0 ≤ lpNorm p u := by
  rw [lpNorm_def]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p) _

/-- The $\ell_p$ norm of the zero vector vanishes for `0 < p`. -/
@[simp]
theorem lpNorm_zero {m : ℕ} {p : ℝ} (hp : 0 < p) : lpNorm p (0 : Fin m → ℝ) = 0 := by
  rw [lpNorm_def]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Raising `lpNorm p u` to the power `p` recovers $\sum_{i=0}^{m-1} |u_i|^p$ for `0 < p`. -/
theorem lpNorm_rpow_self {m : ℕ} {p : ℝ} (hp : 0 < p) (u : Fin m → ℝ) :
    (lpNorm p u) ^ p = ∑ i : Fin m, |u i| ^ p := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, |u i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p
  rw [lpNorm_def, ← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For `0 < p`, `lpNorm p u = 0` if and only if `u = 0`. -/
theorem lpNorm_eq_zero_iff {m : ℕ} {p : ℝ} (hp : 0 < p) (u : Fin m → ℝ) :
    lpNorm p u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact lpNorm_zero hp⟩
  have hsum : ∑ i : Fin m, |u i| ^ p = 0 := by
    rw [← lpNorm_rpow_self hp u, h, Real.zero_rpow hp.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p)] at hsum
  ext i
  have hi := hsum i (Finset.mem_univ i)
  rw [Real.rpow_eq_zero (abs_nonneg (u i)) hp.ne', abs_eq_zero] at hi
  exact hi

/-- For `0 < p` and `u ≠ 0`, `lpNorm p u` is strictly positive. -/
theorem lpNorm_pos_of_ne_zero {m : ℕ} {p : ℝ} (hp : 0 < p) {u : Fin m → ℝ} (hu : u ≠ 0) :
    0 < lpNorm p u :=
  lt_of_le_of_ne (lpNorm_nonneg p u) (Ne.symm ((lpNorm_eq_zero_iff hp u).not.mpr hu))

/-- Negating a vector preserves its `lpNorm`. -/
@[simp]
theorem lpNorm_neg {m : ℕ} (p : ℝ) (u : Fin m → ℝ) : lpNorm p (-u) = lpNorm p u := by
  simp [lpNorm_def]

/-- Positive homogeneity of `lpNorm` under nonnegative scalar multiplication. -/
theorem lpNorm_smul_of_nonneg {m : ℕ} {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (u : Fin m → ℝ) :
    lpNorm p (c • u) = c * lpNorm p u := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, |u i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p
  have hsum : ∑ i : Fin m, |(c • u) i| ^ p = c ^ p * ∑ i : Fin m, |u i| ^ p := by
    simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
      Real.mul_rpow hc (abs_nonneg _), ← Finset.mul_sum]
  rw [lpNorm_def, lpNorm_def, hsum, Real.mul_rpow (Real.rpow_nonneg hc p) hsum_nonneg,
    ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

end LpNorm

section DualityMap

/-- The normalized duality map $J_p(u) = (|u_i|^{p-2} u_i / \|u\|_p^{p-1})_{i=0}^{m-1}$ for
`u ≠ 0` and `0` for `u = 0`. -/
def dualityMap {m : ℕ} (p : ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if u = 0 then 0 else signedPower p (u i) / (lpNorm p u) ^ (p - 1)

/-- Definitional unfolding of `dualityMap`. -/
theorem dualityMap_def {m : ℕ} (p : ℝ) (u : Fin m → ℝ) :
    dualityMap p u =
      fun i ↦ if u = 0 then 0 else signedPower p (u i) / (lpNorm p u) ^ (p - 1) := by rfl

/-- Evaluating `dualityMap` at `0` yields `0`. -/
@[simp]
theorem dualityMap_zero {m : ℕ} (p : ℝ) : dualityMap p (0 : Fin m → ℝ) = 0 := by
  ext i
  simp [dualityMap_def]

/-- Coordinate formula for `dualityMap p u` when `u ≠ 0`. -/
theorem dualityMap_apply_of_ne_zero {m : ℕ} (p : ℝ) {u : Fin m → ℝ} (hu : u ≠ 0) (i : Fin m) :
    dualityMap p u i = signedPower p (u i) / (lpNorm p u) ^ (p - 1) := by
  rw [dualityMap_def]
  simp only [hu, ↓reduceIte]

/-- Coordinate formula `dualityMap p u i = signedPower p (u i / lpNorm p u)` for `1 < p` and
`u ≠ 0`. -/
theorem dualityMap_apply_eq_signedPower_div {m : ℕ} {p : ℝ} (hp : 1 < p) {u : Fin m → ℝ}
    (hu : u ≠ 0) (i : Fin m) :
    dualityMap p u i = signedPower p (u i / lpNorm p u) := by
  have hu_pos : 0 < lpNorm p u := lpNorm_pos_of_ne_zero (zero_lt_one.trans hp) hu
  rw [dualityMap_apply_of_ne_zero p hu i, signedPower_div_of_pos p (u i) hu_pos]

/-- `dualityMap` is odd: `dualityMap p (-u) = -dualityMap p u`. -/
@[simp]
theorem dualityMap_neg {m : ℕ} (p : ℝ) (u : Fin m → ℝ) :
    dualityMap p (-u) = -dualityMap p u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
    ext i
    rw [Pi.neg_apply, dualityMap_apply_of_ne_zero p hnu i, dualityMap_apply_of_ne_zero p hu i,
      Pi.neg_apply, signedPower_neg, lpNorm_neg, neg_div]

/-- Positive scale invariance of `dualityMap`: `dualityMap p (c • u) = dualityMap p u` for
`1 < p` and `0 < c`. -/
theorem dualityMap_smul_of_pos {m : ℕ} {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 < c)
    (u : Fin m → ℝ) :
    dualityMap p (c • u) = dualityMap p u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hcu : c • u ≠ 0 := smul_ne_zero hc.ne' hu
    have hp_pos : 0 < p := zero_lt_one.trans hp
    ext i
    rw [dualityMap_apply_eq_signedPower_div hp hcu i, dualityMap_apply_eq_signedPower_div hp hu i,
      Pi.smul_apply, smul_eq_mul, lpNorm_smul_of_nonneg hp_pos hc.le u,
      mul_div_mul_left _ _ hc.ne']

/-- For `1 < p`, Hölder conjugate `q`, and `u ≠ 0`, `dualityMap p u` lies on the unit $\ell_q$
sphere: `lpNorm q (dualityMap p u) = 1`. -/
theorem lpNorm_dualityMap_eq_one {m : ℕ} {p q : ℝ} (hp : 1 < p)
    (hpq : Real.HolderConjugate p q) {u : Fin m → ℝ} (hu : u ≠ 0) :
    lpNorm q (dualityMap p u) = 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hu_pos : 0 < lpNorm p u := lpNorm_pos_of_ne_zero hp_pos hu
  have hup_ne : (lpNorm p u) ^ p ≠ 0 := (Real.rpow_pos_of_pos hu_pos p).ne'
  have hsum : ∑ i : Fin m, |dualityMap p u i| ^ q = 1 := by
    have hterm : ∀ i : Fin m, |dualityMap p u i| ^ q = |u i| ^ p / (lpNorm p u) ^ p := fun i ↦ by
      rw [dualityMap_apply_of_ne_zero p hu i, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hu_pos _),
        Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hu_pos.le _),
        abs_signedPower_rpow_conj hpq (u i), ← Real.rpow_mul hu_pos.le,
        hpq.sub_one_mul_conj]
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
      ← lpNorm_rpow_self hp_pos u, div_self hup_ne]
  rw [lpNorm_def, hsum, Real.one_rpow]

/-- Euclidean duality pairing identity: for `1 < p` and `u ≠ 0`,
$\sum_{i=0}^{m-1} J_p(u)_i u_i = \|u\|_p$. -/
theorem sum_dualityMap_mul_eq_lpNorm {m : ℕ} {p : ℝ} (hp : 1 < p) {u : Fin m → ℝ} (hu : u ≠ 0) :
    ∑ i : Fin m, dualityMap p u i * u i = lpNorm p u := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hu_pos : 0 < lpNorm p u := lpNorm_pos_of_ne_zero hp_pos hu
  have hterm : ∀ i : Fin m, dualityMap p u i * u i = |u i| ^ p / (lpNorm p u) ^ (p - 1) :=
    fun i ↦ by
      rw [dualityMap_apply_of_ne_zero p hu i, div_mul_eq_mul_div, signedPower_mul_self hp (u i)]
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
    ← lpNorm_rpow_self hp_pos u]
  have hsplit : (lpNorm p u) ^ p = (lpNorm p u) ^ (p - 1) * lpNorm p u := by
    conv_lhs => arg 2; rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add hu_pos, Real.rpow_one]
  rw [hsplit, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hu_pos _).ne']

/-- Sharp Hölder bound for the normalized duality map (`lem:mazur-map-section`): for `1 < p ≤ 2`,
Hölder conjugate `q`, and nonzero `u, v : Fin m → ℝ`,
`lpNorm q (dualityMap p u - dualityMap p v) ≤
2 * (lpNorm p (u - v) / (lpNorm p u + lpNorm p v)) ^ (p - 1)`. -/
theorem dualityMap_holder_bound {m : ℕ} {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) {u v : Fin m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    lpNorm q (dualityMap p u - dualityMap p v) ≤
      2 * (lpNorm p (u - v) / (lpNorm p u + lpNorm p v)) ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have ha : 0 < lpNorm p u := lpNorm_pos_of_ne_zero hp_pos hu
  have hb : 0 < lpNorm p v := lpNorm_pos_of_ne_zero hp_pos hv
  have hab : 0 < lpNorm p u + lpNorm p v := add_pos ha hb
  set lam : ℝ := lpNorm p u / (lpNorm p u + lpNorm p v)
  set mu : ℝ := lpNorm p v / (lpNorm p u + lpNorm p v)
  have hlam : 0 ≤ lam := by positivity
  have hmu : 0 ≤ mu := by positivity
  have hsum : lam + mu = 1 := by
    dsimp only [lam, mu]
    rw [← add_div, div_self hab.ne']
  have hcoord : ∀ i : Fin m,
      |(dualityMap p u - dualityMap p v) i| ^ q ≤
        2 ^ q * (|u i - v i| ^ p / (lpNorm p u + lpNorm p v) ^ p) +
          2 ^ (q - 1) * ((lpNorm p v - lpNorm p u) / (lpNorm p u + lpNorm p v)) *
            (|u i| ^ p / (lpNorm p u) ^ p - |v i| ^ p / (lpNorm p v) ^ p) := by
    intro i
    rw [Pi.sub_apply, dualityMap_apply_eq_signedPower_div hp hu i,
      dualityMap_apply_eq_signedPower_div hp hv i]
    have hsc := scalar_mazur_ineq hp hp2 hpq hlam hmu hsum
      (s := u i / lpNorm p u) (t := v i / lpNorm p v)
    have hdiff : lam * (u i / lpNorm p u) - mu * (v i / lpNorm p v) =
        (u i - v i) / (lpNorm p u + lpNorm p v) := by
      dsimp only [lam, mu]
      field_simp [ha.ne', hb.ne', hab.ne']
    have hmu_sub : mu - lam = (lpNorm p v - lpNorm p u) / (lpNorm p u + lpNorm p v) := by
      dsimp only [lam, mu]
      rw [sub_div]
    have hsu : |u i / lpNorm p u| ^ p = |u i| ^ p / (lpNorm p u) ^ p := by
      rw [abs_div, abs_of_pos ha, Real.div_rpow (abs_nonneg _) ha.le]
    have htv : |v i / lpNorm p v| ^ p = |v i| ^ p / (lpNorm p v) ^ p := by
      rw [abs_div, abs_of_pos hb, Real.div_rpow (abs_nonneg _) hb.le]
    rw [hdiff, abs_div, abs_of_pos hab, Real.div_rpow (abs_nonneg _) hab.le,
      hmu_sub, hsu, htv] at hsc
    exact hsc
  have hsum_ineq :
      ∑ i : Fin m, |(dualityMap p u - dualityMap p v) i| ^ q ≤
        2 ^ q * ((lpNorm p (u - v)) ^ p / (lpNorm p u + lpNorm p v) ^ p) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at h1
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv, ← Pi.sub_apply] at h1
    rw [← lpNorm_rpow_self hp_pos (u - v), ← lpNorm_rpow_self hp_pos u,
      ← lpNorm_rpow_self hp_pos v,
      div_self (Real.rpow_pos_of_pos ha p).ne', div_self (Real.rpow_pos_of_pos hb p).ne',
      sub_self, mul_zero, add_zero] at h1
    exact h1
  have hq_pos : 0 < q := hpq.symm.pos
  have hnorm_q : lpNorm q (dualityMap p u - dualityMap p v) =
      (∑ i : Fin m, |(dualityMap p u - dualityMap p v) i| ^ q) ^ (1 / q) :=
    lpNorm_def q _
  rw [hnorm_q]
  have hrhs_nonneg : 0 ≤ 2 ^ q * ((lpNorm p (u - v)) ^ p / (lpNorm p u + lpNorm p v) ^ p) := by
    have := lpNorm_nonneg p (u - v)
    positivity
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
    hsum_ineq (one_div_nonneg.mpr hq_pos.le)
  have hrhs_simp : (2 ^ q * ((lpNorm p (u - v)) ^ p / (lpNorm p u + lpNorm p v) ^ p)) ^ (1 / q) =
      2 * (lpNorm p (u - v) / (lpNorm p u + lpNorm p v)) ^ (p - 1) := by
    rw [← Real.div_rpow (lpNorm_nonneg p (u - v)) hab.le,
      Real.mul_rpow (Real.rpow_nonneg zero_le_two q)
        (Real.rpow_nonneg (div_nonneg (lpNorm_nonneg p (u - v)) hab.le) p),
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (div_nonneg (lpNorm_nonneg p (u - v)) hab.le),
      mul_one_div, hpq.div_conj_eq_sub_one]
  rwa [hrhs_simp] at hrpow

/-- Non-vacuity witness: `dualityMap_holder_bound` applies to the orthogonal basis vectors
`![1, 0]` and `![0, 1]` in `Fin 2 → ℝ` for `p = 2` and `q = 2`. -/
theorem dualityMap_holder_bound_finTwo_witness :
    lpNorm (2 : ℝ) (dualityMap (2 : ℝ) (![1, 0] : Fin 2 → ℝ) - dualityMap (2 : ℝ) ![0, 1]) ≤
      2 * (lpNorm (2 : ℝ) ((![1, 0] : Fin 2 → ℝ) - ![0, 1]) /
        (lpNorm (2 : ℝ) (![1, 0] : Fin 2 → ℝ) + lpNorm (2 : ℝ) ![0, 1])) ^ ((2 : ℝ) - 1) := by
  refine dualityMap_holder_bound (by norm_num) le_rfl Real.HolderConjugate.two_two ?_ ?_
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro h
    have h1 := congrFun h 1
    simp at h1

end DualityMap

end Papers.arxiv_2608_24081
