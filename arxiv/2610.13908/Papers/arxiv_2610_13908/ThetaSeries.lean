module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Counting with Hiccup
   Sequences", arXiv:2610.13908, https://arxiv.org/abs/2610.13908v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2610_13908.GeneratingFunctions

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Indicator Series and Ramanujan Theta Identities for Hiccup Sequences

This module formalizes Subsection 3.2
of Benoît Cloitre, *Counting with Hiccup Sequences* (`arXiv:2610.13908v1`).

For $q \ge 1$, let $a_q$ be the $(0, q + 2, 1, 2)$-hiccup sequence, let $c_q(1) < c_q(2) < \cdots$
enumerate its missing positive integers, and let $C_q(n)$ count its missing positive integers up to
$n$. We formalize:

1. **Missing-value indicator and counting generating functions**: the indicator series
   $H_q(X) = \sum_{j \ge 1} X^{c_q(j)}$ (`HiccupSequence.hiccupMissingIndicatorSeries`), its
   block-sum expansion $\sum_{m \ge 0} \sum_{r = 0}^{q - 1} X^{1 + q m(m + 1)/2 + r(m + 1)}$, the
   ordinary generating functions of $C_q$ (`HiccupSequence.hiccupComplCountSeries`) and $a_q$
   (`HiccupSequence.stdHiccupSeries`), their formal rational identities over commutative rings, and
   analytic convergence on $\{z \in \mathbb{C} : \lVert z \rVert < 1\}$.
2. **Ramanujan theta identities**: the bilateral specialization $f(X^r, X^{q - r})$
   (`HiccupSequence.ramanujanSubTheta`), the identity $\psi(X) = \tfrac{1}{2} f(1, X)$, the theta
   identity $2 H_q(X) = X \sum_{r = 0}^{q - 1} f(X^r, X^{q - r}) - (q - 1) X$ (formally over any
   commutative ring, over $\mathbb{Q}[\![X]\!]$, and analytically for $\lVert z \rVert < 1$ in
   $\mathbb{C}$), the explicit specializations $H_1$ and $H_2$ in terms of Ramanujan's $\psi$ and
   $\varphi$, and the Jacobi triple product factorization of $f(X^r, X^{q - r})$.

## Main declarations

* `HiccupSequence.hiccupMissingIndicatorSeries`, `HiccupSequence.hiccupComplCountSeries`,
  `HiccupSequence.stdHiccupSeries`, `HiccupSequence.ramanujanSubTheta`.
* `HiccupSequence.hasSum_hiccupMissingIndicatorSeries`,
  `HiccupSequence.hasSum_hiccupMissingIndicatorSeries_blocks`,
  `HiccupSequence.hasSum_pow_hiccupCompl_blocks`,
  `HiccupSequence.one_sub_X_mul_hiccupComplCountSeries`,
  `HiccupSequence.hiccupComplCountSeries_eq_inverse`,
  `HiccupSequence.one_sub_X_sq_mul_stdHiccupSeries`,
  `HiccupSequence.stdHiccupSeries_eq_inverse`,
  `HiccupSequence.hasSum_hiccupComplCount_mul_pow`, `HiccupSequence.hasSum_stdHiccupSeq_mul_pow`.
* `HiccupSequence.hasSum_ramanujanSubTheta`, `HiccupSequence.ramanujanSubTheta_one_zero`,
  `HiccupSequence.two_smul_hiccupMissingIndicatorSeries_eq_sum_ramanujanSubTheta`,
  `HiccupSequence.hiccupMissingIndicatorSeries_rat_eq_sum_ramanujanSubTheta`,
  `HiccupSequence.tsum_pow_hiccupCompl_eq_sum_subTheta`,
  `HiccupSequence.hiccupMissingIndicatorSeries_one`,
  `HiccupSequence.two_smul_hiccupMissingIndicatorSeries_two`,
  `HiccupSequence.hiccupMissingIndicatorSeries_rat_two`,
  `HiccupSequence.ramanujanSubTheta_eq_tprod`.

## Source correspondence

* Subsection 3.2, Indicator series, Equation `(3.4)`, and Equation `(3.5)`:
  `HiccupSequence.hiccupMissingIndicatorSeries`,
  `HiccupSequence.hasSum_hiccupMissingIndicatorSeries`,
  `HiccupSequence.hasSum_hiccupMissingIndicatorSeries_blocks`,
  `HiccupSequence.hasSum_pow_hiccupCompl_blocks`,
  `HiccupSequence.hiccupComplCountSeries`, `HiccupSequence.stdHiccupSeries`,
  `HiccupSequence.one_sub_X_mul_hiccupComplCountSeries`,
  `HiccupSequence.hiccupComplCountSeries_eq_inverse`,
  `HiccupSequence.one_sub_X_sq_mul_stdHiccupSeries`,
  `HiccupSequence.stdHiccupSeries_eq_inverse`,
  `HiccupSequence.hasSum_hiccupComplCount_mul_pow`, `HiccupSequence.hasSum_stdHiccupSeq_mul_pow`.
* Subsection 3.2, Proposition 3.1, examples $H_1$ and $H_2$, and Jacobi triple
  product factorization:
  `HiccupSequence.ramanujanSubTheta`, `HiccupSequence.ramanujanSubTheta_exp_nonneg`,
  `HiccupSequence.hasSum_ramanujanSubTheta`, `HiccupSequence.ramanujanSubTheta_one_zero`,
  `HiccupSequence.two_smul_hiccupMissingIndicatorSeries_eq_sum_ramanujanSubTheta`,
  `HiccupSequence.hiccupMissingIndicatorSeries_rat_eq_sum_ramanujanSubTheta`,
  `HiccupSequence.tsum_pow_hiccupCompl_eq_sum_subTheta`,
  `HiccupSequence.hiccupMissingIndicatorSeries_one`,
  `HiccupSequence.two_smul_hiccupMissingIndicatorSeries_two`,
  `HiccupSequence.hiccupMissingIndicatorSeries_rat_two`,
  `HiccupSequence.ramanujanSubTheta_eq_tprod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HiccupSequence

section ThetaFunctions

open scoped PowerSeries.WithPiTopology

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma tri_succ_eq (M : ℕ) : (M + 1) * (M + 2) / 2 = M * (M + 1) / 2 + (M + 1) := by
  have h1 := two_mul_tri_nat M
  have h2 := two_mul_tri_nat (M + 1)
  have h3 : (M + 1) * (M + 2) = M * (M + 1) + 2 * (M + 1) := by ring
  omega

private lemma coeff_one_sub_X_pow_mul {R : Type*} [CommRing R] (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ k) * f) =
      PowerSeries.coeff n f - if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

private lemma hasSum_one_sub_pow_mul_complex {a : ℕ → ℂ} {z S : ℂ} (k : ℕ)
    (hf : HasSum (fun n ↦ a n * z ^ n) S) :
    HasSum (fun n ↦ (a n - if k ≤ n then a (n - k) else 0) * z ^ n) ((1 - z ^ k) * S) := by
  let b : ℕ → ℂ := fun n ↦ (if k ≤ n then a (n - k) else 0) * z ^ n
  have hb_shift : HasSum (fun n ↦ b (n + k)) (z ^ k * S) := by
    refine (hf.mul_left (z ^ k)).congr_fun fun n ↦ ?_
    simp only [b, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  have hb_range : ∑ i ∈ Finset.range k, b i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [b, not_le.mpr (Finset.mem_range.mp hi)]
  have hb : HasSum b (z ^ k * S) := by
    rw [← hasSum_nat_add_iff' k, hb_range, sub_zero]
    exact hb_shift
  have hsub := hf.sub hb
  have heq : S - z ^ k * S = (1 - z ^ k) * S := by ring
  rw [heq] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  simp only [b]; ring

private lemma summable_of_nat_quad_bound {u : ℕ → ℕ} {C : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (hbound : ∀ n, u n ≤ C + C * n ^ 2) :
    Summable fun n : ℕ ↦ (u n : ℂ) * z ^ n := by
  have hg0 : Summable fun n : ℕ ↦ (C : ℝ) * ‖z ^ n‖ :=
    (summable_norm_geometric_of_norm_lt_one hz).mul_left (C : ℝ)
  have hg2 : Summable fun n : ℕ ↦ (C : ℝ) * ‖(n : ℂ) ^ 2 * z ^ n‖ :=
    (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hz).mul_left (C : ℝ)
  refine Summable.of_norm_bounded (hg0.add hg2) fun n ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_pow, Complex.norm_pow,
    Complex.norm_natCast]
  have hb : (u n : ℝ) ≤ (C : ℝ) + (C : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hbound n
  have hz_nonneg : 0 ≤ ‖z‖ ^ n := pow_nonneg (norm_nonneg z) n
  nlinarith

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [hz1, norm_one] at hz
  exact lt_irrefl 1 hz

/-- Missing-value indicator series $H_q(X) = \sum_{j \ge 1} X^{c_q(j)}$: coefficient at $n$ is
$1$ if $n \in \mathbb{N}_{\ge 1} \setminus \mathrm{im}(a_q)$ and $0$ otherwise. -/
noncomputable def hiccupMissingIndicatorSeries (R : Type*) [Semiring R] (q : ℕ) :
    PowerSeries R := by
  classical
  exact PowerSeries.mk fun n ↦ if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then 1 else 0

theorem hiccupMissingIndicatorSeries_def (R : Type*) [Semiring R] (q : ℕ)
    [DecidablePred (· ∈ hiccupMissingSet 0 (q + 2) 1 2)] :
    hiccupMissingIndicatorSeries R q =
      PowerSeries.mk fun n ↦ if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then 1 else 0 := by
  classical
  ext n
  simp [hiccupMissingIndicatorSeries]

@[simp, grind =]
theorem coeff_hiccupMissingIndicatorSeries (R : Type*) [Semiring R] (q n : ℕ)
    [Decidable (n ∈ hiccupMissingSet 0 (q + 2) 1 2)] :
    PowerSeries.coeff n (hiccupMissingIndicatorSeries R q) =
      if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then 1 else 0 := by
  classical
  simp [hiccupMissingIndicatorSeries]

@[simp, grind =]
theorem constantCoeff_hiccupMissingIndicatorSeries (R : Type*) [Semiring R] (q : ℕ) :
    PowerSeries.constantCoeff (hiccupMissingIndicatorSeries R q) = 0 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hiccupMissingIndicatorSeries,
    ite_eq_right]
  rw [mem_hiccupMissingSet_iff]
  omega

/-- Coefficientwise convergence $H_q(X) = \sum_{j \ge 0} X^{c_q(j + 1)}$ in
`PowerSeries.WithPiTopology` ($q \ge 1$). -/
theorem hasSum_hiccupMissingIndicatorSeries (R : Type*) [Semiring R] [TopologicalSpace R]
    {q : ℕ} (hq : 1 ≤ q) :
    HasSum (fun j : ℕ ↦ (PowerSeries.X : PowerSeries R) ^ hiccupCompl q (j + 1))
      (hiccupMissingIndicatorSeries R q) := by
  classical
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [coeff_hiccupMissingIndicatorSeries]
  by_cases hn : n ∈ hiccupMissingSet 0 (q + 2) 1 2
  · rw [ite_eq_left hn]
    have himg : n ∈ hiccupCompl q '' Set.Ici 1 := by rwa [image_hiccupCompl_Ici_one hq]
    rcases himg with ⟨j, hj, rfl⟩
    have hj0 : ∃ m : ℕ, m + 1 = j := ⟨j - 1, Nat.sub_add_cancel hj |>.symm ▸ rfl⟩
    rcases hj0 with ⟨m, rfl⟩
    refine (hasSum_ite_eq m (1 : R)).congr_fun fun k ↦ ?_
    rw [PowerSeries.coeff_X_pow]
    have hinj : hiccupCompl q (m + 1) = hiccupCompl q (k + 1) ↔ k = m := by
      constructor
      · intro h; have := (strictMono_hiccupCompl hq).injective h; omega
      · rintro rfl; rfl
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hinj.mp h1) h2
    · exact absurd (hinj.mpr h2) h1
    · rfl
  · rw [ite_eq_right hn]
    have h0 : ∀ k : ℕ,
        PowerSeries.coeff n ((PowerSeries.X : PowerSeries R) ^ hiccupCompl q (k + 1)) = 0 := by
      intro k
      rw [PowerSeries.coeff_X_pow, ite_eq_right]
      intro heq
      apply hn
      exact heq ▸ hiccupCompl_mem_missingSet hq (by omega)
    simpa only [h0] using hasSum_zero

private def blockQuotRemEquiv (q : ℕ) (hq : 1 ≤ q) : ℕ ≃ ℕ × Fin q where
  toFun j := (j / q, ⟨j % q, Nat.mod_lt j hq⟩)
  invFun p := q * p.1 + p.2.1
  left_inv j := by dsimp only; rw [Nat.div_add_mod]
  right_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]

/-- Block-sum convergence of $H_q(X)$ in `PowerSeries.WithPiTopology` ($q \ge 1$):
$H_q(X) = \sum_{m \ge 0} \sum_{r = 0}^{q - 1} X^{1 + q m (m + 1) / 2 + r (m + 1)}$. -/
theorem hasSum_hiccupMissingIndicatorSeries_blocks (R : Type*) [Semiring R] [TopologicalSpace R]
    {q : ℕ} (hq : 1 ≤ q) :
    HasSum
      (fun m : ℕ ↦ ∑ r ∈ Finset.range q,
        (PowerSeries.X : PowerSeries R) ^ (1 + q * (m * (m + 1) / 2) + r * (m + 1)))
      (hiccupMissingIndicatorSeries R q) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hbase := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff
    (f := fun j : ℕ ↦ (PowerSeries.X : PowerSeries R) ^ hiccupCompl q (j + 1))
    (g := hiccupMissingIndicatorSeries R q)).mp (hasSum_hiccupMissingIndicatorSeries R hq) d
  have h1 := (blockQuotRemEquiv q hq).symm.hasSum_iff.mpr hbase
  have h2 : HasSum
      (fun p : ℕ × Fin q ↦ PowerSeries.coeff d
        ((PowerSeries.X : PowerSeries R) ^ (1 + q * (p.1 * (p.1 + 1) / 2) + p.2.1 * (p.1 + 1))))
      (PowerSeries.coeff d (hiccupMissingIndicatorSeries R q)) := by
    refine h1.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def, blockQuotRemEquiv, Equiv.symm_apply_apply]
    congr 2
    exact (hiccupCompl_eq_closed hq (j := q * p.1 + p.2.1 + 1) (m := p.1) (r := p.2.1)
      (by omega) (by omega) p.2.2).symm
  have hfin_supp : ∀ m : ℕ, d < m →
      (∑ r ∈ Finset.range q, PowerSeries.coeff d
        ((PowerSeries.X : PowerSeries R) ^ (1 + q * (m * (m + 1) / 2) + r * (m + 1)))) = 0 := by
    intro m hm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [PowerSeries.coeff_X_pow, ite_eq_right]
    have htri : m ≤ m * (m + 1) / 2 + 1 := by
      rcases m with _ | k
      · simp
      · have := two_mul_tri_nat (k + 1)
        nlinarith
    have hqm : m * (m + 1) / 2 ≤ q * (m * (m + 1) / 2) := Nat.le_mul_of_pos_left _ hq
    omega
  have hfin_p : ∀ p : ℕ × Fin q, p ∉ Finset.Iic d ×ˢ (Finset.univ : Finset (Fin q)) →
      PowerSeries.coeff d
        ((PowerSeries.X : PowerSeries R) ^ (1 + q * (p.1 * (p.1 + 1) / 2) + p.2.1 * (p.1 + 1))) =
      0 := by
    intro p hp
    rw [Finset.mem_product, not_and_or, Finset.mem_Iic, not_le] at hp
    rcases hp with hlt | hmem
    · rw [PowerSeries.coeff_X_pow, ite_eq_right]
      have htri : p.1 ≤ p.1 * (p.1 + 1) / 2 + 1 := by
        rcases p.1 with _ | k
        · simp
        · have := two_mul_tri_nat (k + 1)
          nlinarith
      have hqm : p.1 * (p.1 + 1) / 2 ≤ q * (p.1 * (p.1 + 1) / 2) := Nat.le_mul_of_pos_left _ hq
      omega
    · exact absurd (Finset.mem_univ p.2) hmem
  have hval : (∑ m ∈ Finset.Iic d, PowerSeries.coeff d (∑ r ∈ Finset.range q,
        (PowerSeries.X : PowerSeries R) ^ (1 + q * (m * (m + 1) / 2) + r * (m + 1)))) =
      PowerSeries.coeff d (hiccupMissingIndicatorSeries R q) := by
    let : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    have hsum_fin : HasSum
        (fun p : ℕ × Fin q ↦ PowerSeries.coeff d
          ((PowerSeries.X : PowerSeries R) ^ (1 + q * (p.1 * (p.1 + 1) / 2) + p.2.1 * (p.1 + 1))))
        (∑ p ∈ Finset.Iic d ×ˢ (Finset.univ : Finset (Fin q)),
          PowerSeries.coeff d ((PowerSeries.X : PowerSeries R) ^
            (1 + q * (p.1 * (p.1 + 1) / 2) + p.2.1 * (p.1 + 1)))) :=
      hasSum_sum_of_ne_finset_zero hfin_p
    have h2' : HasSum
        (fun p : ℕ × Fin q ↦ PowerSeries.coeff d
          ((PowerSeries.X : PowerSeries R) ^ (1 + q * (p.1 * (p.1 + 1) / 2) + p.2.1 * (p.1 + 1))))
        (PowerSeries.coeff d (hiccupMissingIndicatorSeries R q)) := by
      have hb' := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff
        (f := fun j : ℕ ↦ (PowerSeries.X : PowerSeries R) ^ hiccupCompl q (j + 1))
        (g := hiccupMissingIndicatorSeries R q)).mp (hasSum_hiccupMissingIndicatorSeries R hq) d
      have h1' := (blockQuotRemEquiv q hq).symm.hasSum_iff.mpr hb'
      refine h1'.congr_fun fun p ↦ ?_
      dsimp only [Function.comp_def, blockQuotRemEquiv, Equiv.symm_apply_apply]
      congr 2
      exact (hiccupCompl_eq_closed hq (j := q * p.1 + p.2.1 + 1) (m := p.1) (r := p.2.1)
        (by omega) (by omega) p.2.2).symm
    have hsum_eq := h2'.unique hsum_fin
    rw [hsum_eq, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  rw [← hval]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [map_sum]
  exact hfin_supp m (by rw [Finset.mem_Iic, not_le] at hm; exact hm)

/-- Summability of the analytic missing-value indicator series $\sum_{j \ge 0} z^{c_q(j + 1)}$ on
$\lVert z \rVert < 1$ ($q \ge 1$). -/
theorem summable_pow_hiccupCompl {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    Summable fun j : ℕ ↦ z ^ hiccupCompl q (j + 1) := by
  have hgeom : Summable fun j : ℕ ↦ ‖z ^ (j + 1)‖ := by
    have hs := (summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective Nat.succ_injective
    simpa only [Function.comp_def, norm_pow] using hs
  refine Summable.of_norm_bounded hgeom fun j ↦ ?_
  rw [norm_pow, norm_pow]
  have hle : j + 1 ≤ hiccupCompl q (j + 1) := (strictMono_hiccupCompl hq).id_le (j + 1)
  exact pow_le_pow_of_le_one (norm_nonneg z) hz.le hle

/-- Analytic block-sum identity on $\lVert z \rVert < 1$ ($q \ge 1$):
$\sum_{m = 0}^\infty \sum_{r = 0}^{q - 1} z^{1 + q m (m + 1) / 2 + r (m + 1)} =
\sum_{j = 0}^\infty z^{c_q(j + 1)}$. -/
theorem hasSum_pow_hiccupCompl_blocks {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    HasSum
      (fun m : ℕ ↦ ∑ r ∈ Finset.range q, z ^ (1 + q * (m * (m + 1) / 2) + r * (m + 1)))
      (∑' j : ℕ, z ^ hiccupCompl q (j + 1)) := by
  have hsum := (summable_pow_hiccupCompl hq hz).hasSum
  have h1 := (blockQuotRemEquiv q hq).symm.hasSum_iff.mpr hsum
  have h2 : HasSum
      (fun p : ℕ × Fin q ↦ z ^ (1 + q * (p.1 * (p.1 + 1) / 2) + p.2.1 * (p.1 + 1)))
      (∑' j : ℕ, z ^ hiccupCompl q (j + 1)) := by
    refine h1.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def, blockQuotRemEquiv, Equiv.symm_apply_apply]
    congr 1
    exact (hiccupCompl_eq_closed hq (j := q * p.1 + p.2.1 + 1) (m := p.1) (r := p.2.1)
      (by omega) (by omega) p.2.2).symm
  have h3 := h2.prod_fiberwise fun m : ℕ ↦
    hasSum_fintype fun r : Fin q ↦ z ^ (1 + q * (m * (m + 1) / 2) + r.1 * (m + 1))
  refine h3.congr_fun fun m ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]

/-- Ordinary generating function $\sum_{n \ge 1} C_q(n) X^n$ of the complement counting function
$C_q$. -/
noncomputable def hiccupComplCountSeries (R : Type*) [Semiring R] (q : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (hiccupComplCount q n : R)

theorem hiccupComplCountSeries_def (R : Type*) [Semiring R] (q : ℕ) :
    hiccupComplCountSeries R q = PowerSeries.mk fun n ↦ (hiccupComplCount q n : R) := rfl

@[simp, grind =]
theorem coeff_hiccupComplCountSeries (R : Type*) [Semiring R] (q n : ℕ) :
    PowerSeries.coeff n (hiccupComplCountSeries R q) = (hiccupComplCount q n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_hiccupComplCountSeries (R : Type*) [Semiring R] (q : ℕ) :
    PowerSeries.constantCoeff (hiccupComplCountSeries R q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hiccupComplCountSeries,
    hiccupComplCount_zero, Nat.cast_zero]

/-- Ordinary generating function $\sum_{n \ge 1} a_q(n) X^n$ of the standard $(0, q + 2, 1, 2)$-
hiccup sequence $a_q$. -/
noncomputable def stdHiccupSeries (R : Type*) [Semiring R] (q : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (stdHiccupSeq q n : R)

theorem stdHiccupSeries_def (R : Type*) [Semiring R] (q : ℕ) :
    stdHiccupSeries R q = PowerSeries.mk fun n ↦ (stdHiccupSeq q n : R) := rfl

@[simp, grind =]
theorem coeff_stdHiccupSeries (R : Type*) [Semiring R] (q n : ℕ) :
    PowerSeries.coeff n (stdHiccupSeries R q) = (stdHiccupSeq q n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_stdHiccupSeries (R : Type*) [Semiring R] (q : ℕ) :
    PowerSeries.constantCoeff (stdHiccupSeries R q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stdHiccupSeries, stdHiccupSeq_zero,
    Nat.cast_zero]

/-- Generating function identity $(1 - X) \sum_{n \ge 1} C_q(n) X^n = H_q(X)$ over any commutative
ring `R` ($q \ge 1$). -/
theorem one_sub_X_mul_hiccupComplCountSeries (R : Type*) [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    (1 - PowerSeries.X) * hiccupComplCountSeries R q = hiccupMissingIndicatorSeries R q := by
  classical
  ext n
  rw [← pow_one (PowerSeries.X : PowerSeries R), coeff_one_sub_X_pow_mul,
    coeff_hiccupMissingIndicatorSeries]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [show 0 ∉ hiccupMissingSet 0 (q + 2) 1 2 by rw [mem_hiccupMissingSet_iff]; omega]
  · have hn1 : 1 ≤ n := by omega
    simp only [hn1, ↓reduceIte, coeff_hiccupComplCountSeries]
    rw [show n = (n - 1) + 1 by omega, hiccupComplCount_eq_missingCount hq,
      hiccupComplCount_eq_missingCount hq, hiccupMissingCount_succ]
    simp

/-- Rational expression $\sum_{n \ge 1} C_q(n) X^n = H_q(X) (1 - X)^{-1}$ over any commutative
ring `R` ($q \ge 1$). -/
theorem hiccupComplCountSeries_eq_inverse (R : Type*) [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    hiccupComplCountSeries R q =
      hiccupMissingIndicatorSeries R q * Ring.inverse (1 - PowerSeries.X) := by
  have hu : IsUnit (1 - (PowerSeries.X : PowerSeries R)) := isUnit_one_sub_X R
  refine hu.mul_left_cancel ?_
  rw [one_sub_X_mul_hiccupComplCountSeries R hq, mul_left_comm, Ring.mul_inverse_cancel _ hu,
    mul_one]

/-- Cleared-denominator generating function identity for $a_q$ over any commutative ring `R`
($q \ge 1$): $(1 - X)^2 \sum_{n \ge 1} a_q(n) X^n = X + (1 - X)(q X + H_q(X))$. -/
theorem one_sub_X_sq_mul_stdHiccupSeries (R : Type*) [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    (1 - PowerSeries.X) ^ 2 * stdHiccupSeries R q =
      PowerSeries.X +
        (1 - PowerSeries.X) * ((q : R) • PowerSeries.X + hiccupMissingIndicatorSeries R q) := by
  have hrel : stdHiccupSeries R q =
      PowerSeries.mk (fun n : ℕ ↦ (n : R)) +
        ((q : R) • PowerSeries.mk (fun n : ℕ ↦ if n = 0 then (0 : R) else 1)) +
        hiccupComplCountSeries R q := by
    ext n
    simp only [map_add, map_smul, coeff_stdHiccupSeries, PowerSeries.coeff_mk,
      coeff_hiccupComplCountSeries, smul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ite_eq_right hn0, mul_one, stdHiccupSeq_eq_add_hiccupComplCount hq (by omega),
        Nat.cast_add, Nat.cast_add]
  have h1 : (1 - PowerSeries.X) ^ 2 * PowerSeries.mk (fun n : ℕ ↦ (n : R)) = PowerSeries.X := by
    have hstep : (1 - PowerSeries.X) * PowerSeries.mk (fun n : ℕ ↦ (n : R)) =
        PowerSeries.mk fun n : ℕ ↦ if n = 0 then (0 : R) else 1 := by
      ext n
      rw [← pow_one (PowerSeries.X : PowerSeries R), coeff_one_sub_X_pow_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : 1 ≤ n := by omega
        rw [ite_eq_left hn1]
        have heq1 : (PowerSeries.coeff n)
            (PowerSeries.mk fun n ↦ if n = 0 then (0 : R) else 1) = 1 := by
          rw [PowerSeries.coeff_mk, ite_eq_right hn0]
        rw [heq1, Nat.cast_sub hn1, Nat.cast_one]
        ring
    rw [sq, mul_assoc, hstep]
    ext n
    rw [← pow_one (PowerSeries.X : PowerSeries R), coeff_one_sub_X_pow_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_mk]
    rcases n with _ | _ | k <;> simp [PowerSeries.coeff_mk]
  have h2 : (1 - PowerSeries.X) * PowerSeries.mk (fun n : ℕ ↦ if n = 0 then (0 : R) else 1) =
      PowerSeries.X := by
    ext n
    rw [← pow_one (PowerSeries.X : PowerSeries R), coeff_one_sub_X_pow_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_mk]
    rcases n with _ | _ | k <;> simp [PowerSeries.coeff_mk]
  have hqterm : (1 - PowerSeries.X) ^ 2 *
        ((q : R) • PowerSeries.mk fun n ↦ if n = 0 then (0 : R) else 1) =
      (1 - PowerSeries.X) * ((q : R) • PowerSeries.X) := by
    rw [sq, mul_assoc, mul_smul_comm (q : R) (1 - PowerSeries.X), h2]
  have hCterm : (1 - PowerSeries.X) ^ 2 * hiccupComplCountSeries R q =
      (1 - PowerSeries.X) * hiccupMissingIndicatorSeries R q := by
    rw [sq, mul_assoc, one_sub_X_mul_hiccupComplCountSeries R hq]
  have hdist : (1 - PowerSeries.X) ^ 2 * stdHiccupSeries R q =
      (1 - PowerSeries.X) ^ 2 * PowerSeries.mk (fun n : ℕ ↦ (n : R)) +
        (1 - PowerSeries.X) ^ 2 *
          ((q : R) • PowerSeries.mk fun n ↦ if n = 0 then (0 : R) else 1) +
        (1 - PowerSeries.X) ^ 2 * hiccupComplCountSeries R q := by
    rw [hrel, mul_add, mul_add]
  rw [hdist, h1, hqterm, hCterm, add_assoc, ← mul_add]

/-- Rational generating function of $a_q$ over any commutative ring `R` ($q \ge 1$):
$\sum_{n \ge 1} a_q(n) X^n = X (1 - X)^{-2} + (q X + H_q(X)) (1 - X)^{-1}$. -/
theorem stdHiccupSeries_eq_inverse (R : Type*) [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    stdHiccupSeries R q =
      PowerSeries.X * Ring.inverse ((1 - PowerSeries.X) ^ 2) +
        ((q : R) • PowerSeries.X + hiccupMissingIndicatorSeries R q) *
          Ring.inverse (1 - PowerSeries.X) := by
  have hu : IsUnit (1 - (PowerSeries.X : PowerSeries R)) := isUnit_one_sub_X R
  have hu2 : IsUnit ((1 - (PowerSeries.X : PowerSeries R)) ^ 2) := hu.pow 2
  refine hu2.mul_left_cancel ?_
  set u : PowerSeries R := 1 - PowerSeries.X
  set y : PowerSeries R := (q : R) • PowerSeries.X + hiccupMissingIndicatorSeries R q
  calc
    u ^ 2 * stdHiccupSeries R q
      = PowerSeries.X + u * y := one_sub_X_sq_mul_stdHiccupSeries R hq
    _ = u ^ 2 * (PowerSeries.X * Ring.inverse (u ^ 2)) + u * y := by
          rw [mul_left_comm, Ring.mul_inverse_cancel _ hu2, mul_one]
    _ = u ^ 2 * (PowerSeries.X * Ring.inverse (u ^ 2)) +
          u ^ 2 * (y * Ring.inverse u) := by
          congr 1
          calc
            u * y = u * ((u * Ring.inverse u) * y) := by rw [Ring.mul_inverse_cancel u hu, one_mul]
            _ = u ^ 2 * (y * Ring.inverse u) := by rw [sq, mul_comm y]; ring
    _ = u ^ 2 * (PowerSeries.X * Ring.inverse (u ^ 2) + y * Ring.inverse u) := by rw [mul_add]

/-- Summability of the analytic counting series $\sum_{n \ge 1} C_q(n) z^n$ for
$\lVert z \rVert < 1$. -/
theorem summable_hiccupComplCount_mul_pow (q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (hiccupComplCount q n : ℂ) * z ^ n :=
  summable_of_nat_quad_bound (C := 1) hz fun n ↦ by
    have hle := hiccupComplCount_le_self q n
    have hn2 : n ≤ n ^ 2 + 1 := by rcases n with _ | n <;> [simp; nlinarith]
    omega

/-- Summability of the analytic hiccup series $\sum_{n \ge 1} a_q(n) z^n$ for
$\lVert z \rVert < 1$. -/
theorem summable_stdHiccupSeq_mul_pow (q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (stdHiccupSeq q n : ℂ) * z ^ n :=
  summable_of_nat_quad_bound (C := q + 4) hz fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hle : stdHiccupSeq q n ≤ (q + 2) + (n - 1) * 2 := by
        simpa [stdHiccupSeq_def] using
          hiccupSeq_le (j := 0) (x := q + 2) (y := 1) (z := 2) (by omega)
      have hn2 : n ≤ n ^ 2 + 1 := by rcases n with _ | n <;> [omega; nlinarith]
      calc
        stdHiccupSeq q n ≤ q + 2 + (n - 1) * 2 := hle
        _ ≤ q + 2 + 2 * n := by omega
        _ ≤ q + 2 + 2 * (n ^ 2 + 1) := by omega
        _ ≤ (q + 4) + (q + 4) * n ^ 2 := by nlinarith

/-- Analytic generating function of $C_q$ on $\lVert z \rVert < 1$ ($q \ge 1$):
$\sum_{n = 0}^\infty C_q(n) z^n = (\sum_{j = 0}^\infty z^{c_q(j + 1)}) / (1 - z)$. -/
theorem hasSum_hiccupComplCount_mul_pow {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (hiccupComplCount q n : ℂ) * z ^ n)
      ((∑' j : ℕ, z ^ hiccupCompl q (j + 1)) / (1 - z)) := by
  classical
  have h1 := hasSum_one_sub_pow_mul_complex 1 (summable_hiccupComplCount_mul_pow q hz).hasSum
  rw [pow_one] at h1
  have hind : HasSum
      (fun n : ℕ ↦ (if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then (1 : ℂ) else 0) * z ^ n)
      ((1 - z) * ∑' n : ℕ, (hiccupComplCount q n : ℂ) * z ^ n) := by
    refine h1.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [show 0 ∉ hiccupMissingSet 0 (q + 2) 1 2 by rw [mem_hiccupMissingSet_iff]; omega]
    · have hn1 : 1 ≤ n := by omega
      rw [ite_eq_left hn1, show n = (n - 1) + 1 by omega, hiccupComplCount_eq_missingCount hq,
        hiccupComplCount_eq_missingCount hq, hiccupMissingCount_succ]
      simp
  have hH_eq : HasSum
      (fun n : ℕ ↦ (if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then (1 : ℂ) else 0) * z ^ n)
      (∑' j : ℕ, z ^ hiccupCompl q (j + 1)) := by
    have hinj : Function.Injective (fun j : ℕ ↦ hiccupCompl q (j + 1)) := fun a b h ↦ by
      have := (strictMono_hiccupCompl hq).injective h; omega
    have hzero : ∀ n ∉ Set.range (fun j : ℕ ↦ hiccupCompl q (j + 1)),
        (if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then (1 : ℂ) else 0) * z ^ n = 0 := by
      intro n hnr
      rw [ite_eq_right, zero_mul]
      intro hnmem
      apply hnr
      have himg : n ∈ hiccupCompl q '' Set.Ici 1 := by rwa [image_hiccupCompl_Ici_one hq]
      rcases himg with ⟨j, hj, rfl⟩
      exact ⟨j - 1, by dsimp only; rw [Nat.sub_add_cancel hj]⟩
    have hsum' : HasSum
        ((fun n : ℕ ↦ (if n ∈ hiccupMissingSet 0 (q + 2) 1 2 then (1 : ℂ) else 0) * z ^ n) ∘
          fun j : ℕ ↦ hiccupCompl q (j + 1))
        (∑' j : ℕ, z ^ hiccupCompl q (j + 1)) := by
      refine (summable_pow_hiccupCompl hq hz).hasSum.congr_fun fun j ↦ ?_
      dsimp only [Function.comp_def]
      rw [ite_eq_left (hiccupCompl_mem_missingSet hq (by omega)), one_mul]
    exact (hinj.hasSum_iff hzero).mp hsum'
  have heq := hind.unique hH_eq
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
  have hval : (∑' n : ℕ, (hiccupComplCount q n : ℂ) * z ^ n) =
      (∑' j : ℕ, z ^ hiccupCompl q (j + 1)) / (1 - z) := by
    rw [eq_div_iff h1z, mul_comm]
    exact heq
  rw [← hval]
  exact (summable_hiccupComplCount_mul_pow q hz).hasSum

/-- Analytic generating function of $a_q$ on $\lVert z \rVert < 1$ ($q \ge 1$):
$\sum_{n = 0}^\infty a_q(n) z^n = z/(1-z)^2 + (q z + \sum_{j = 0}^\infty z^{c_q(j + 1)})/(1-z)$. -/
theorem hasSum_stdHiccupSeq_mul_pow {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (stdHiccupSeq q n : ℂ) * z ^ n)
      (z / (1 - z) ^ 2 + (q * z + ∑' j : ℕ, z ^ hiccupCompl q (j + 1)) / (1 - z)) := by
  have hgeom : HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz
  have hqgeom : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (q : ℂ) * z ^ n)
      ((q * z) / (1 - z)) := by
    have hmul := (hgeom.mul_left z).mul_left (q : ℂ)
    have hshift : HasSum (fun n : ℕ ↦ (if n + 1 = 0 then (0 : ℂ) else (q : ℂ) * z ^ (n + 1)))
        ((q * z) / (1 - z)) := by
      rw [show (q : ℂ) * z / (1 - z) = (q : ℂ) * (z * (1 - z)⁻¹) by rw [div_eq_mul_inv, mul_assoc]]
      refine hmul.congr_fun fun n ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ]
      ring
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simpa [div_eq_mul_inv] using hshift
  have hlin : HasSum (fun n : ℕ ↦ (n : ℂ) * z ^ n) (z / (1 - z) ^ 2) := by
    have hdesc := hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hz
    rw [Nat.factorial_one, pow_one, Nat.cast_one, one_mul, one_add_one_eq_two] at hdesc
    refine hdesc.congr_fun fun n ↦ ?_
    simp
  have htot := (hlin.add hqgeom).add (hasSum_hiccupComplCount_mul_pow hq hz)
  have halg : z / (1 - z) ^ 2 + (q * z) / (1 - z) +
      (∑' j : ℕ, z ^ hiccupCompl q (j + 1)) / (1 - z) =
      z / (1 - z) ^ 2 + (q * z + ∑' j : ℕ, z ^ hiccupCompl q (j + 1)) / (1 - z) := by
    rw [add_assoc, add_div]
  rw [halg] at htot
  refine htot.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hstep := stdHiccupSeq_eq_add_hiccupComplCount hq (n := n) (by omega)
    rw [ite_eq_right hn0, hstep, Nat.cast_add, Nat.cast_add]
    ring

/-- The bilateral exponent $r \nu (\nu + 1) / 2 + (q - r) \nu (\nu - 1) / 2$ is nonnegative for
all $\nu \in \mathbb{Z}$ whenever $r \le q$. -/
theorem ramanujanSubTheta_exp_nonneg {q r : ℕ} (hrq : r ≤ q) (ν : ℤ) :
    0 ≤ (r : ℤ) * (ν * (ν + 1) / 2) + ((q : ℤ) - r) * (ν * (ν - 1) / 2) := by
  have h1 : 0 ≤ ν * (ν + 1) / 2 := by
    rcases le_or_gt 0 ν with h | h
    · exact Int.ediv_nonneg (mul_nonneg h (by omega)) (by omega)
    · exact Int.ediv_nonneg (mul_nonneg_of_nonpos_of_nonpos h.le (by omega)) (by omega)
  have h2 : 0 ≤ ν * (ν - 1) / 2 := by
    rcases le_or_gt 1 ν with h | h
    · exact Int.ediv_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    · exact Int.ediv_nonneg (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by omega)
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg r) h1)
    (mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hrq)) h2)

private lemma intCast_tri_div_two (n : ℕ) :
    ((n : ℤ) * ((n : ℤ) + 1)) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  have ht := two_mul_tri_nat n
  have h : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast ht
  omega

private lemma ramanujanSubTheta_exp_nat {q r : ℕ} (hrq : r ≤ q) (n : ℕ) :
    Int.toNat ((r : ℤ) * ((n : ℤ) * ((n : ℤ) + 1) / 2) +
        ((q - r : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2)) =
      q * (n * (n - 1) / 2) + r * n := by
  have htri1 := intCast_tri_div_two n
  have htri2 : (n : ℤ) * ((n : ℤ) - 1) / 2 = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
    rcases n with _ | k
    · simp
    · rw [Nat.add_sub_cancel, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
        mul_comm ((k + 1 : ℕ) : ℤ) (k : ℤ), Nat.mul_comm (k + 1) k]
      exact intCast_tri_div_two k
  rw [htri1, htri2]
  norm_cast
  rw [Int.toNat_natCast]
  have hsplit : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    rcases n with _ | k
    · simp
    · rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, tri_succ_eq]
  rw [hsplit, Nat.mul_add, add_assoc, add_comm (r * n), ← add_assoc, ← Nat.add_mul,
    Nat.add_sub_of_le hrq]

private lemma ramanujanSubTheta_exp_negSucc {q r : ℕ} (hrq : r ≤ q) (n : ℕ) :
    Int.toNat ((r : ℤ) * (Int.negSucc n * (Int.negSucc n + 1) / 2) +
        ((q - r : ℕ) : ℤ) * (Int.negSucc n * (Int.negSucc n - 1) / 2)) =
      q * (n * (n + 1) / 2) + (q - r) * (n + 1) := by
  have htri1 : Int.negSucc n * (Int.negSucc n + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.negSucc_eq, show (-(n + 1 : ℤ)) * (-(n + 1 : ℤ) + 1) = (n : ℤ) * ((n : ℤ) + 1) by ring]
    exact intCast_tri_div_two n
  have htri2 : Int.negSucc n * (Int.negSucc n - 1) / 2 = (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) := by
    rw [Int.negSucc_eq, show (-(n + 1 : ℤ)) * (-(n + 1 : ℤ) - 1) =
      ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring]
    exact intCast_tri_div_two (n + 1)
  rw [htri1, htri2]
  norm_cast
  rw [Int.toNat_natCast, tri_succ_eq]
  calc
    r * (n * (n + 1) / 2) + (q - r) * (n * (n + 1) / 2 + (n + 1))
      = (r + (q - r)) * (n * (n + 1) / 2) + (q - r) * (n + 1) := by ring
    _ = q * (n * (n + 1) / 2) + (q - r) * (n + 1) := by rw [Nat.add_sub_of_le hrq]

private lemma jacobiTerm_X_pow_subTheta {R : Type*} [CommRing R] {q r : ℕ} (hrq : r ≤ q) (ν : ℤ) :
    QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
        ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν =
      (PowerSeries.X : PowerSeries R) ^
        Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)) := by
  cases ν with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add,
      ramanujanSubTheta_exp_nat hrq]
    congr 1
    have hsplit : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
      rcases n with _ | k
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, tri_succ_eq]
    rw [hsplit, Nat.mul_add, add_assoc, add_comm (r * n), ← add_assoc, ← Nat.add_mul,
      Nat.add_sub_of_le hrq]
  | negSucc n =>
    simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add,
      ramanujanSubTheta_exp_negSucc hrq]
    congr 1
    rw [tri_succ_eq]
    calc
      r * (n * (n + 1) / 2) + (q - r) * (n * (n + 1) / 2 + (n + 1))
        = (r + (q - r)) * (n * (n + 1) / 2) + (q - r) * (n + 1) := by ring
      _ = q * (n * (n + 1) / 2) + (q - r) * (n + 1) := by
            rw [Nat.add_sub_of_le hrq]

/-- Bilateral Ramanujan theta specialization
$f(X^r, X^{q - r}) = \sum_{\nu \in \mathbb{Z}}
X^{r \nu(\nu + 1)/2 + (q - r) \nu(\nu - 1)/2}$
for $0 \le r \le q$ in `R⟦X⟧`. -/
noncomputable def ramanujanSubTheta (R : Type*) [CommRing R] (q r : ℕ) : PowerSeries R :=
  let : TopologicalSpace R := ⊥
  ∑' ν : ℤ, QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
    ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν

theorem ramanujanSubTheta_def (R : Type*) [CommRing R] (q r : ℕ) :
    ramanujanSubTheta R q r =
      let : TopologicalSpace R := ⊥
      ∑' ν : ℤ, QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
        ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν := rfl

private lemma nat_le_tri_div_two (k : ℕ) : k ≤ k * (k + 1) / 2 + 1 := by
  rcases k with _ | k
  · simp
  · have ht := two_mul_tri_nat (k + 1)
    nlinarith

private lemma nat_add_one_le_tri_div_two (k : ℕ) : k + 1 ≤ (k + 1) * (k + 2) / 2 := by
  have ht := two_mul_tri_nat (k + 1)
  have h1 : 2 * (k + 1) ≤ (k + 1) * (k + 2) := by nlinarith
  omega

private lemma ramanujanSubTheta_exp_mem_Icc {q r d : ℕ} {ν : ℤ} (hq : 1 ≤ q) (hrq : r ≤ q)
    (heq : d = Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) +
      ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2))) :
    ν ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1) := by
  rw [Finset.mem_Icc]
  cases ν with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, ramanujanSubTheta_exp_nat hrq] at heq
    have hn_le : n ≤ d + 1 := by
      rcases n with _ | k
      · omega
      · rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k] at heq
        have h2 : q * (k * (k + 1) / 2) ≤ d := by omega
        rcases k with _ | k'
        · omega
        · have htri' := nat_add_one_le_tri_div_two k'
          have hqm' : (k' + 1) * (k' + 2) / 2 ≤ q * ((k' + 1) * (k' + 2) / 2) :=
            Nat.le_mul_of_pos_left _ hq
          have hmul_comm : (k' + 1) * (k' + 1 + 1) = (k' + 1) * (k' + 2) := rfl
          rw [hmul_comm] at h2
          omega
    rw [Int.ofNat_eq_natCast]
    exact ⟨by omega, Int.ofNat_le.mpr hn_le⟩
  | negSucc n =>
    rw [ramanujanSubTheta_exp_negSucc hrq] at heq
    have hqr_pos : n + 1 ≤ d + 1 := by
      rcases eq_or_ne r q with rfl | hrlt
      · have hsub : r - r = 0 := Nat.sub_self r
        rw [hsub, zero_mul, add_zero] at heq
        have htri : n ≤ n * (n + 1) / 2 + 1 := nat_le_tri_div_two n
        have hqn : n * (n + 1) / 2 ≤ r * (n * (n + 1) / 2) := Nat.le_mul_of_pos_left _ hq
        have hd : r * (n * (n + 1) / 2) ≤ d := by omega
        have hd2 : n * (n + 1) / 2 ≤ d := le_trans hqn hd
        have hn1 : n + 1 ≤ n * (n + 1) / 2 + 2 := Nat.add_le_add_right htri 1
        have hle : n + 1 ≤ d + 2 := le_trans hn1 (Nat.add_le_add_right hd2 2)
        rcases n with _ | k'
        · omega
        · have htri' := nat_add_one_le_tri_div_two k'
          have hqn' : (k' + 1) * (k' + 2) / 2 ≤ r * ((k' + 1) * (k' + 2) / 2) :=
            Nat.le_mul_of_pos_left _ hq
          have hd' : (k' + 1) * (k' + 2) / 2 ≤ d := le_trans hqn' hd
          omega
      · have h1 : n + 1 ≤ (q - r) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    rw [Int.negSucc_eq]
    omega

private lemma summable_ramanujanSubTheta_terms (R : Type*) [CommRing R] [TopologicalSpace R]
    {q r : ℕ} (hq : 1 ≤ q) (hrq : r ≤ q) :
    Summable fun ν : ℤ ↦ (PowerSeries.X : PowerSeries R) ^
      Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  refine summable_of_hasFiniteSupport ?_
  refine (Finset.Icc (-(d + 1 : ℤ)) (d + 1)).finite_toSet.subset ?_
  intro ν hν
  rw [Function.mem_support, PowerSeries.coeff_X_pow] at hν
  have heq : d = Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) +
      ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)) := by
    by_contra hne
    rw [ite_eq_right hne] at hν
    exact hν rfl
  exact ramanujanSubTheta_exp_mem_Icc hq hrq heq

/-- Coefficientwise convergence of `ramanujanSubTheta R q r` ($q \ge 1$, $r \le q$) in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_ramanujanSubTheta (R : Type*) [CommRing R] [TopologicalSpace R]
    {q r : ℕ} (hq : 1 ≤ q) (hrq : r ≤ q) :
    HasSum (fun ν : ℤ ↦ (PowerSeries.X : PowerSeries R) ^
        Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)))
      (ramanujanSubTheta R q r) := by
  have hcoeff : ∀ d : ℕ, PowerSeries.coeff d (ramanujanSubTheta R q r) =
      ∑ ν ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
        if d = Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2))
        then (1 : R) else 0 := by
    intro d
    let : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    have hs_jac : Summable fun ν : ℤ ↦ QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
        ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν :=
      (summable_ramanujanSubTheta_terms R hq hrq).congr fun ν ↦
        (jacobiTerm_X_pow_subTheta hrq ν).symm
    have hcoeff_sum := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff
      (f := fun ν : ℤ ↦ QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
        ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν)
      (g := ∑' ν : ℤ, QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
        ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν)).mp hs_jac.hasSum d
    change PowerSeries.coeff d
        (∑' ν : ℤ, QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
          ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν) = _
    rw [← hcoeff_sum.tsum_eq, tsum_eq_sum (s := Finset.Icc (-(d + 1 : ℤ)) (d + 1))]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [jacobiTerm_X_pow_subTheta hrq ν, PowerSeries.coeff_X_pow]
    · intro ν hν
      rw [jacobiTerm_X_pow_subTheta hrq ν, PowerSeries.coeff_X_pow, ite_eq_right]
      intro heq
      exact hν (ramanujanSubTheta_exp_mem_Icc hq hrq heq)
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [hcoeff d]
  have hsum_fin : HasSum
      (fun ν : ℤ ↦ PowerSeries.coeff d ((PowerSeries.X : PowerSeries R) ^
        Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2))))
      (∑ ν ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
        PowerSeries.coeff d ((PowerSeries.X : PowerSeries R) ^
          Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)))) :=
    hasSum_sum_of_ne_finset_zero fun ν hν ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right]
      intro heq
      exact hν (ramanujanSubTheta_exp_mem_Icc hq hrq heq)
  have hlim : (∑ ν ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
        PowerSeries.coeff d ((PowerSeries.X : PowerSeries R) ^
          Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)))) =
      ∑ ν ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
        if d = Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2))
        then (1 : R) else 0 :=
    Finset.sum_congr rfl fun ν _ ↦ PowerSeries.coeff_X_pow _ _
  rw [← hlim]
  exact hsum_fin

private lemma ramanujanSubTheta_coeff_splitting (R : Type*) [CommRing R]
    {q r : ℕ} (hq : 1 ≤ q) (hrq : r ≤ q) :
    let : TopologicalSpace R := ⊥
    let S : ℕ → PowerSeries R := fun r' ↦
      ∑' m : ℕ, (PowerSeries.X : PowerSeries R) ^ (q * (m * (m + 1) / 2) + r' * (m + 1))
    (∀ r', HasSum
      (fun m : ℕ ↦ (PowerSeries.X : PowerSeries R) ^ (q * (m * (m + 1) / 2) + r' * (m + 1)))
      (S r')) ∧
    (ramanujanSubTheta R q r = if r = 0 then (2 : ℕ) • S 0 else 1 + S r + S (q - r)) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let S : ℕ → PowerSeries R := fun r' ↦
    ∑' m : ℕ, (PowerSeries.X : PowerSeries R) ^ (q * (m * (m + 1) / 2) + r' * (m + 1))
  have hS : ∀ r',
      HasSum (fun m : ℕ ↦ (PowerSeries.X : PowerSeries R) ^ (q * (m * (m + 1) / 2) + r' * (m + 1)))
        (S r') := by
    intro r'
    refine Summable.hasSum ?_
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    intro d
    refine summable_of_hasFiniteSupport ?_
    refine (Finset.Iic (d + 1)).finite_toSet.subset ?_
    intro m hm
    rw [Function.mem_support, PowerSeries.coeff_X_pow] at hm
    by_contra hlt
    rw [Finset.mem_coe, Finset.mem_Iic, not_le] at hlt
    have htri : m ≤ m * (m + 1) / 2 + 1 := by
      simpa [Nat.mul_comm] using nat_le_tri_div_two m
    have hqm : m * (m + 1) / 2 ≤ q * (m * (m + 1) / 2) := Nat.le_mul_of_pos_left _ hq
    have hne : d ≠ q * (m * (m + 1) / 2) + r' * (m + 1) := by omega
    rw [ite_eq_right hne] at hm
    exact hm rfl
  refine ⟨hS, ?_⟩
  have hsum := hasSum_ramanujanSubTheta R hq hrq
  have hnat : HasSum
      (fun n : ℕ ↦ (PowerSeries.X : PowerSeries R) ^
        Int.toNat ((r : ℤ) * ((n : ℤ) * ((n : ℤ) + 1) / 2) +
          ((q - r : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2)))
      (1 + S r) := by
    have hshift : HasSum
        (fun m : ℕ ↦ (PowerSeries.X : PowerSeries R) ^
          Int.toNat ((r : ℤ) * (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) / 2) +
            ((q - r : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2)))
        (S r) := by
      refine (hS r).congr_fun fun m ↦ ?_
      congr 1
      rw [ramanujanSubTheta_exp_nat hrq, Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simpa [ramanujanSubTheta_exp_nat hrq, add_sub_cancel_left] using hshift
  have hneg : HasSum
      (fun n : ℕ ↦ (PowerSeries.X : PowerSeries R) ^
        Int.toNat ((r : ℤ) * (Int.negSucc n * (Int.negSucc n + 1) / 2) +
          ((q - r : ℕ) : ℤ) * (Int.negSucc n * (Int.negSucc n - 1) / 2)))
      (S (q - r)) := by
    refine (hS (q - r)).congr_fun fun m ↦ ?_
    congr 1
    rw [ramanujanSubTheta_exp_negSucc hrq]
  have hfull := HasSum.of_nat_of_neg_add_one
    (f := fun ν : ℤ ↦ (PowerSeries.X : PowerSeries R) ^
      Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) + ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)))
    hnat (by simpa [Int.negSucc_eq] using hneg)
  rw [hsum.unique hfull]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [↓reduceIte, Nat.sub_zero, two_smul]
    have hSq : S q = S 0 - 1 := by
      have h0 := hS 0
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h0
      have hq_sum : HasSum (fun m : ℕ ↦ (PowerSeries.X : PowerSeries R) ^
          (q * (m * (m + 1) / 2) + q * (m + 1))) (S 0 - 1) := by
        refine h0.congr_fun fun m ↦ ?_
        congr 1
        rw [tri_succ_eq, Nat.mul_add]
        ring
      exact (hS q).unique hq_sum
    rw [hSq]
    ring
  · rw [ite_eq_right hr0]

/-- Splitting of `ramanujanSubTheta R q 0` into twice `expand q (ramanujanPsi R)` ($q \ge 1$):
$f(1, X^q) = 2 \psi(X^q)$. -/
theorem ramanujanSubTheta_zero_eq_two_smul_expand (R : Type*) [CommRing R]
    {q : ℕ} (hq : 1 ≤ q) :
    ramanujanSubTheta R q 0 =
      (2 : ℕ) • PowerSeries.expand q (by omega) (PowerSeries.ramanujanPsi R) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  obtain ⟨hS, heq⟩ := ramanujanSubTheta_coeff_splitting R hq (Nat.zero_le q)
  simp only [↓reduceIte] at heq
  rw [heq]
  congr 1
  have hpsi := (PowerSeries.hasSum_expand (PowerSeries.hasSum_ramanujanPsi (R := R)) q
    (by omega)).congr_fun fun m ↦ by
      rw [map_pow, PowerSeries.expand_X, ← pow_mul]
  exact (hS 0).unique (by simpa using hpsi)

/-- Identity $\psi(X) = \tfrac{1}{2} f(1, X)$ in the cleared-denominator form
$f(1, X) = 2 \cdot \psi(X)$ over any commutative ring `R`. -/
theorem ramanujanSubTheta_one_zero (R : Type*) [CommRing R] :
    ramanujanSubTheta R 1 0 = (2 : ℕ) • PowerSeries.ramanujanPsi R := by
  simpa [PowerSeries.expand_one] using ramanujanSubTheta_zero_eq_two_smul_expand R (q := 1) le_rfl

/-- Cleared-denominator theta identity for $H_q(X)$ over any commutative ring `R` ($q \ge 1$):
$2 H_q(X) = X \sum_{r = 0}^{q - 1} f(X^r, X^{q - r}) - (q - 1) X$. -/
theorem two_smul_hiccupMissingIndicatorSeries_eq_sum_ramanujanSubTheta (R : Type*) [CommRing R]
    {q : ℕ} (hq : 1 ≤ q) :
    (2 : ℕ) • hiccupMissingIndicatorSeries R q =
      PowerSeries.X * (∑ r ∈ Finset.range q, ramanujanSubTheta R q r) -
        ((q - 1 : ℕ) : R) • PowerSeries.X := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let S : ℕ → PowerSeries R := fun r ↦
    ∑' m : ℕ, (PowerSeries.X : PowerSeries R) ^ (q * (m * (m + 1) / 2) + r * (m + 1))
  have hS : ∀ r : ℕ,
      HasSum (fun m : ℕ ↦ (PowerSeries.X : PowerSeries R) ^ (q * (m * (m + 1) / 2) + r * (m + 1)))
        (S r) := (ramanujanSubTheta_coeff_splitting R hq (Nat.zero_le q)).1
  have hH_sum_S : hiccupMissingIndicatorSeries R q =
      PowerSeries.X * ∑ r ∈ Finset.range q, S r := by
    have hH_blocks := hasSum_hiccupMissingIndicatorSeries_blocks R hq
    have hsum_X := (hasSum_sum fun r (_ : r ∈ Finset.range q) ↦ hS r).mul_left
      (PowerSeries.X : PowerSeries R)
    have hblocks' : HasSum
        (fun m : ℕ ↦ (PowerSeries.X : PowerSeries R) *
          ∑ r ∈ Finset.range q,
            (PowerSeries.X : PowerSeries R) ^ (q * (m * (m + 1) / 2) + r * (m + 1)))
        (hiccupMissingIndicatorSeries R q) := by
      refine hH_blocks.congr_fun fun m ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← pow_succ', show q * (m * (m + 1) / 2) + r * (m + 1) + 1 =
        1 + q * (m * (m + 1) / 2) + r * (m + 1) by omega]
    exact hblocks'.unique (hsum_X.congr_fun fun m ↦ by rw [Finset.mul_sum])
  have htheta : ∀ r < q,
      ramanujanSubTheta R q r = if r = 0 then (2 : ℕ) • S 0 else 1 + S r + S (q - r) :=
    fun r hr ↦ (ramanujanSubTheta_coeff_splitting R hq (Nat.le_of_lt hr)).2
  have hsum_theta : ∑ r ∈ Finset.range q, ramanujanSubTheta R q r =
      (2 : ℕ) • (∑ r ∈ Finset.range q, S r) + ((q - 1 : ℕ) : PowerSeries R) := by
    rw [Finset.sum_congr rfl fun r hr ↦ htheta r (Finset.mem_range.mp hr),
      ← Finset.sum_range_add_sum_Ico _ hq, Finset.range_one, Finset.sum_singleton]
    simp only [↓reduceIte]
    have hico : ∑ r ∈ Finset.Ico 1 q, (if r = 0 then (2 : ℕ) • S 0 else 1 + S r + S (q - r)) =
        ∑ r ∈ Finset.Ico 1 q, (1 + S r + S (q - r)) :=
      Finset.sum_congr rfl fun r hr ↦ ite_eq_right (by rw [Finset.mem_Ico] at hr; omega)
    rw [hico, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_one]
    have hrev : ∑ r ∈ Finset.Ico 1 q, S (q - r) = ∑ r ∈ Finset.Ico 1 q, S r :=
      Finset.sum_nbij' (fun r ↦ q - r) (fun r ↦ q - r)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr; omega)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr; omega) (fun _ _ ↦ rfl)
    rw [hrev]
    have hsumS : ∑ r ∈ Finset.range q, S r = S 0 + ∑ r ∈ Finset.Ico 1 q, S r := by
      rw [← Finset.sum_range_add_sum_Ico _ hq, Finset.range_one, Finset.sum_singleton]
    rw [hsumS, two_smul, two_smul]
    abel
  rw [hsum_theta, mul_add, hH_sum_S, two_smul, two_smul]
  have hmul2 : PowerSeries.X * (∑ r ∈ Finset.range q, S r + ∑ r ∈ Finset.range q, S r) =
      PowerSeries.X * ∑ r ∈ Finset.range q, S r + PowerSeries.X * ∑ r ∈ Finset.range q, S r := by
    rw [mul_add]
  have hsmul : PowerSeries.X * ((q - 1 : ℕ) : PowerSeries R) =
      ((q - 1 : ℕ) : R) • PowerSeries.X := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, map_natCast, mul_comm]
  rw [hmul2, hsmul, add_sub_cancel_right]

/-- Rational formal power series theta identity ($q \ge 1$) in `ℚ⟦X⟧`:
$H_q(X) = (\tfrac{1}{2} X) \sum_{r = 0}^{q - 1} f(X^r, X^{q - r}) - \tfrac{q - 1}{2} X$. -/
theorem hiccupMissingIndicatorSeries_rat_eq_sum_ramanujanSubTheta {q : ℕ} (hq : 1 ≤ q) :
    hiccupMissingIndicatorSeries ℚ q =
      ((1 / 2 : ℚ) • PowerSeries.X) * (∑ r ∈ Finset.range q, ramanujanSubTheta ℚ q r) -
        (((q - 1 : ℚ) / 2) • PowerSeries.X) := by
  have h := two_smul_hiccupMissingIndicatorSeries_eq_sum_ramanujanSubTheta ℚ hq
  have h2L : (2 : ℕ) • hiccupMissingIndicatorSeries ℚ q =
      (2 : ℚ) • hiccupMissingIndicatorSeries ℚ q := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul]
  rw [h2L] at h
  have hcast : (((q - 1 : ℕ) : ℚ) • (PowerSeries.X : PowerSeries ℚ)) =
      ((q : ℚ) - 1) • (PowerSeries.X : PowerSeries ℚ) := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  rw [hcast] at h
  have hmul := congrArg (fun f : PowerSeries ℚ ↦ (1 / 2 : ℚ) • f) h
  rw [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul, smul_sub, ← smul_mul_assoc,
    smul_smul, show (1 / 2 : ℚ) * ((q : ℚ) - 1) = (q - 1 : ℚ) / 2 by ring] at hmul
  exact hmul

/-- Summability of the bilateral analytic theta series
$\sum_{\nu \in \mathbb{Z}} z^{r \nu(\nu + 1)/2 + (q - r)\nu(\nu - 1)/2}$ on $\lVert z \rVert < 1$
($q \ge 1$, $r \le q$). -/
theorem summable_pow_ramanujanSubTheta {q r : ℕ} {z : ℂ} (hq : 1 ≤ q) (hrq : r ≤ q)
    (hz : ‖z‖ < 1) :
    Summable fun ν : ℤ ↦ z ^ Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) +
        ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have hgeom : Summable fun n : ℕ ↦ ‖z ^ (n - 1)‖ := by
      have h0 : Summable fun n : ℕ ↦ ‖z‖ ^ n := summable_geometric_of_lt_one (norm_nonneg z) hz
      have h1 : Summable fun n : ℕ ↦ ‖z ^ (n + 1 - 1)‖ := by simpa [norm_pow] using h0
      exact (summable_nat_add_iff 1).mp h1
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [ramanujanSubTheta_exp_nat hrq, norm_pow, norm_pow]
    have hle : n - 1 ≤ q * (n * (n - 1) / 2) + r * n := by
      rcases n with _ | k
      · simp
      · rcases k with _ | k'
        · simp
        · have htri' := nat_add_one_le_tri_div_two k'
          have hq1 : (k' + 1) * (k' + 2) / 2 ≤ q * ((k' + 1) * (k' + 2) / 2) :=
            Nat.le_mul_of_pos_left _ hq
          have hsub1 : k' + 1 + 1 - 1 = k' + 1 := rfl
          have hsub2 : (k' + 1 + 1) * (k' + 1 + 1 - 1) / 2 = (k' + 1) * (k' + 2) / 2 := by
            rw [Nat.add_sub_cancel, Nat.mul_comm (k' + 2) (k' + 1)]
          change k' + 1 ≤ q * ((k' + 2) * (k' + 1) / 2) + r * (k' + 2)
          rw [Nat.mul_comm (k' + 2) (k' + 1)]
          omega
    exact pow_le_pow_of_le_one (norm_nonneg z) hz.le hle
  · have hgeom : Summable fun n : ℕ ↦ ‖z ^ (n - 1)‖ := by
      have h0 : Summable fun n : ℕ ↦ ‖z‖ ^ n := summable_geometric_of_lt_one (norm_nonneg z) hz
      have h1 : Summable fun n : ℕ ↦ ‖z ^ (n + 1 - 1)‖ := by simpa [norm_pow] using h0
      exact (summable_nat_add_iff 1).mp h1
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rcases n with _ | n
    · simp
    · change ‖z ^ Int.toNat ((r : ℤ) * (Int.negSucc n * (Int.negSucc n + 1) / 2) +
          ((q - r : ℕ) : ℤ) * (Int.negSucc n * (Int.negSucc n - 1) / 2))‖ ≤ ‖z ^ (n + 1 - 1)‖
      rw [ramanujanSubTheta_exp_negSucc hrq, norm_pow, norm_pow, Nat.add_sub_cancel]
      have hle : n ≤ q * (n * (n + 1) / 2) + (q - r) * (n + 1) := by
        rcases n with _ | k
        · simp
        · have htri' := nat_add_one_le_tri_div_two k
          have hq1 : (k + 1) * (k + 2) / 2 ≤ q * ((k + 1) * (k + 2) / 2) :=
            Nat.le_mul_of_pos_left _ hq
          rw [show k + 1 + 1 = k + 2 from rfl]
          omega
      exact pow_le_pow_of_le_one (norm_nonneg z) hz.le hle

private lemma summable_analytic_S {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) (r : ℕ) :
    Summable fun m : ℕ ↦ z ^ (q * (m * (m + 1) / 2) + r * (m + 1)) := by
  have hgeom : Summable fun m : ℕ ↦ ‖z ^ m‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [norm_pow, norm_pow]
  have htri : m ≤ m * (m + 1) / 2 := by
    rcases m with _ | k
    · simp
    · have := two_mul_tri_nat (k + 1)
      nlinarith
  have hqm : m * (m + 1) / 2 ≤ q * (m * (m + 1) / 2) := Nat.le_mul_of_pos_left _ hq
  exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)

/-- Analytic Ramanujan theta identity on the open unit disk $\lVert z \rVert < 1$ ($q \ge 1$):
$\sum_{j = 0}^\infty z^{c_q(j + 1)} = \frac{z}{2} \sum_{r = 0}^{q - 1} \sum_{\nu \in \mathbb{Z}}
z^{r \nu(\nu + 1)/2 + (q - r)\nu(\nu - 1)/2} - \frac{(q - 1) z}{2}$. -/
theorem tsum_pow_hiccupCompl_eq_sum_subTheta {q : ℕ} {z : ℂ} (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    (∑' j : ℕ, z ^ hiccupCompl q (j + 1)) =
      (z / 2) * (∑ r ∈ Finset.range q,
        ∑' ν : ℤ, z ^ Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) +
          ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2))) -
        ((q - 1 : ℂ) * z) / 2 := by
  let S : ℕ → ℂ := fun r ↦ ∑' m : ℕ, z ^ (q * (m * (m + 1) / 2) + r * (m + 1))
  have hS : ∀ r, HasSum (fun m : ℕ ↦ z ^ (q * (m * (m + 1) / 2) + r * (m + 1))) (S r) :=
    fun r ↦ (summable_analytic_S hq hz r).hasSum
  have hsum_z : HasSum
      (fun m : ℕ ↦ ∑ r ∈ Finset.range q, z ^ (1 + q * (m * (m + 1) / 2) + r * (m + 1)))
      (z * ∑ r ∈ Finset.range q, S r) := by
    refine ((hasSum_sum fun r (_ : r ∈ Finset.range q) ↦ hS r).mul_left z).congr_fun fun m ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show 1 + q * (m * (m + 1) / 2) + r * (m + 1) =
      (q * (m * (m + 1) / 2) + r * (m + 1)) + 1 by omega, pow_succ']
  have hH_eq : ∑' j : ℕ, z ^ hiccupCompl q (j + 1) = z * ∑ r ∈ Finset.range q, S r :=
    (hasSum_pow_hiccupCompl_blocks hq hz).unique hsum_z
  have htheta : ∀ r < q,
      (∑' ν : ℤ, z ^ Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) +
        ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2))) =
      if r = 0 then 2 * S 0 else 1 + S r + S (q - r) := by
    intro r hrq
    have hrle : r ≤ q := Nat.le_of_lt hrq
    have hs := summable_pow_ramanujanSubTheta hq hrle hz
    have hpos : HasSum
        (fun n : ℕ ↦ z ^ Int.toNat ((r : ℤ) * ((n : ℤ) * ((n : ℤ) + 1) / 2) +
          ((q - r : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2)))
        (1 + S r) := by
      have hshift : HasSum
          (fun m : ℕ ↦ z ^ Int.toNat ((r : ℤ) * (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) / 2) +
            ((q - r : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2)))
          (S r) := by
        refine (hS r).congr_fun fun m ↦ ?_
        congr 1
        rw [ramanujanSubTheta_exp_nat hrle, Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      simpa [ramanujanSubTheta_exp_nat hrle, add_sub_cancel_left] using hshift
    have hneg : HasSum
        (fun n : ℕ ↦ z ^ Int.toNat ((r : ℤ) * (Int.negSucc n * (Int.negSucc n + 1) / 2) +
          ((q - r : ℕ) : ℤ) * (Int.negSucc n * (Int.negSucc n - 1) / 2)))
        (S (q - r)) := by
      refine (hS (q - r)).congr_fun fun m ↦ ?_
      congr 1
      rw [ramanujanSubTheta_exp_negSucc hrle]
    have hfull := HasSum.of_nat_of_neg_add_one
      (f := fun ν : ℤ ↦ z ^ Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) +
        ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2)))
      hpos (by simpa [Int.negSucc_eq] using hneg)
    rw [hs.hasSum.unique hfull]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [↓reduceIte, Nat.sub_zero]
      have hS0 : S q = S 0 - 1 := by
        have hS0' := hS 0
        rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hS0'
        have hS0'' : HasSum (fun m : ℕ ↦ z ^ (q * (m * (m + 1) / 2) + q * (m + 1))) (S 0 - 1) := by
          refine hS0'.congr_fun fun m ↦ ?_
          congr 1
          rw [tri_succ_eq, Nat.mul_add]
          ring
        exact (hS q).unique hS0''
      rw [hS0]
      ring
    · rw [ite_eq_right hr0]
  have hsum_theta : (∑ r ∈ Finset.range q,
      ∑' ν : ℤ, z ^ Int.toNat ((r : ℤ) * (ν * (ν + 1) / 2) +
        ((q - r : ℕ) : ℤ) * (ν * (ν - 1) / 2))) =
      2 * (∑ r ∈ Finset.range q, S r) + (q - 1 : ℂ) := by
    rw [Finset.sum_congr rfl fun r hr ↦ htheta r (Finset.mem_range.mp hr),
      ← Finset.sum_range_add_sum_Ico _ hq, Finset.range_one, Finset.sum_singleton]
    simp only [↓reduceIte]
    have hico : ∑ r ∈ Finset.Ico 1 q, (if r = 0 then 2 * S 0 else 1 + S r + S (q - r)) =
        ∑ r ∈ Finset.Ico 1 q, (1 + S r + S (q - r)) :=
      Finset.sum_congr rfl fun r hr ↦ ite_eq_right (by rw [Finset.mem_Ico] at hr; omega)
    rw [hico, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
    have hrev : ∑ r ∈ Finset.Ico 1 q, S (q - r) = ∑ r ∈ Finset.Ico 1 q, S r :=
      Finset.sum_nbij' (fun r ↦ q - r) (fun r ↦ q - r)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr; omega)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr; omega) (fun _ _ ↦ rfl)
    rw [hrev]
    have hsumS : ∑ r ∈ Finset.range q, S r = S 0 + ∑ r ∈ Finset.Ico 1 q, S r := by
      rw [← Finset.sum_range_add_sum_Ico _ hq, Finset.range_one, Finset.sum_singleton]
    rw [hsumS, Nat.cast_sub hq, Nat.cast_one]
    ring
  rw [hsum_theta, hH_eq]
  ring

/-- Example $H_1(X) = X \psi(X)$ over any commutative ring `R`. -/
theorem hiccupMissingIndicatorSeries_one (R : Type*) [CommRing R] :
    hiccupMissingIndicatorSeries R 1 = PowerSeries.X * PowerSeries.ramanujanPsi R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hblocks := hasSum_hiccupMissingIndicatorSeries_blocks R (q := 1) le_rfl
  have hpsi := (PowerSeries.hasSum_ramanujanPsi (R := R)).mul_left (PowerSeries.X : PowerSeries R)
  have hpsi' : HasSum
      (fun m : ℕ ↦ ∑ r ∈ Finset.range 1,
        (PowerSeries.X : PowerSeries R) ^ (1 + 1 * (m * (m + 1) / 2) + r * (m + 1)))
      (PowerSeries.X * PowerSeries.ramanujanPsi R) := by
    refine hpsi.congr_fun fun m ↦ ?_
    simp only [Finset.range_one, Finset.sum_singleton, one_mul, zero_mul, add_zero, ← pow_succ']
    ring_nf
  exact hblocks.unique hpsi'

/-- Cleared-denominator example $2 H_2(X) = 2 X \psi(X^2) + X (f(X, X) - 1)$ over any commutative
ring `R` (matching $f(X, X) = \varphi(X)$). -/
theorem two_smul_hiccupMissingIndicatorSeries_two (R : Type*) [CommRing R] :
    (2 : ℕ) • hiccupMissingIndicatorSeries R 2 =
      (2 : ℕ) • (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi R)) +
        PowerSeries.X * (PowerSeries.ramanujanPhi R - 1) := by
  have h2 := two_smul_hiccupMissingIndicatorSeries_eq_sum_ramanujanSubTheta R (q := 2) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  have h0 : ramanujanSubTheta R 2 0 =
      (2 : ℕ) • PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi R) :=
    ramanujanSubTheta_zero_eq_two_smul_expand R (q := 2) (by decide)
  have h1 : ramanujanSubTheta R 2 1 = PowerSeries.ramanujanPhi R := by
    let : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    have hphi := PowerSeries.hasSum_ramanujanPhi (R := R)
    have hsub := hasSum_ramanujanSubTheta R (q := 2) (r := 1) (by decide) (by decide)
    have hsub' : HasSum (fun ν : ℤ ↦ (PowerSeries.X : PowerSeries R) ^ ν.natAbs ^ 2)
        (ramanujanSubTheta R 2 1) := by
      refine hsub.congr_fun fun ν ↦ ?_
      congr 1
      cases ν with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, ramanujanSubTheta_exp_nat (by decide), Int.natAbs_natCast]
        rcases n with _ | k
        · simp
        · have ht := two_mul_tri_nat k
          rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]
          nlinarith
      | negSucc n =>
        rw [ramanujanSubTheta_exp_negSucc (q := 2) (r := 1) (by decide), Int.natAbs_negSucc]
        have ht := two_mul_tri_nat n
        nlinarith
    exact hsub'.unique hphi
  rw [h0, h1] at h2
  rw [h2]
  simp only [two_smul, Nat.sub_one, Nat.pred_succ, Nat.cast_one, one_smul]
  ring

/-- Rational example $H_2(X) = X \psi(X^2) + \tfrac{X}{2} (\varphi(X) - 1)$ in `ℚ⟦X⟧`. -/
theorem hiccupMissingIndicatorSeries_rat_two :
    hiccupMissingIndicatorSeries ℚ 2 =
      PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℚ) +
        ((1 / 2 : ℚ) • PowerSeries.X) * (PowerSeries.ramanujanPhi ℚ - 1) := by
  have h := two_smul_hiccupMissingIndicatorSeries_two ℚ
  have h2L : (2 : ℕ) • hiccupMissingIndicatorSeries ℚ 2 =
      (2 : ℚ) • hiccupMissingIndicatorSeries ℚ 2 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul]
  have h2R : (2 : ℕ) • (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
      (PowerSeries.ramanujanPsi ℚ)) =
      (2 : ℚ) • (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.ramanujanPsi ℚ)) := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul]
  rw [h2L, h2R] at h
  have hmul := congrArg (fun f : PowerSeries ℚ ↦ (1 / 2 : ℚ) • f) h
  rw [smul_smul, smul_add, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num,
    one_smul, one_smul, ← smul_mul_assoc] at hmul
  exact hmul

/-- Jacobi triple product factorization of $f(X^r, X^{q - r})$ in `R⟦X⟧` ($1 \le q$, $r < q$):
$f(X^r, X^{q - r}) = (-X^r; X^q)_\infty (-X^{q - r}; X^q)_\infty (X^q; X^q)_\infty$. -/
theorem ramanujanSubTheta_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {q r : ℕ} (hq : 1 ≤ q) (hrq : r < q) :
    ramanujanSubTheta R q r =
      (∏' m : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ r *
          ((PowerSeries.X : PowerSeries R) ^ q) ^ m)) *
        (∏' m : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (q - r) *
          ((PowerSeries.X : PowerSeries R) ^ q) ^ m)) *
        (∏' m : ℕ, (1 - ((PowerSeries.X : PowerSeries R) ^ q) ^ (m + 1))) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have hcc : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries R) ^ q) = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    have h1 : (∏' m : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ 0 *
        ((PowerSeries.X : PowerSeries R) ^ q) ^ m)) =
        2 * ∏' m : ℕ, (1 + ((PowerSeries.X : PowerSeries R) ^ q) ^ (m + 1)) := by
      have hp_orig := PowerSeries.hasProd_one_add_mul_pow (1 : PowerSeries R) hcc
      have hp0 : HasProd
          (fun m : ℕ ↦ 1 + (PowerSeries.X : PowerSeries R) ^ 0 *
            ((PowerSeries.X : PowerSeries R) ^ q) ^ m)
          (PowerSeries.mk fun n ↦ PowerSeries.coeff n
            (∏ i ∈ Finset.range (n + 1),
              (1 + (1 : PowerSeries R) * ((PowerSeries.X : PowerSeries R) ^ q) ^ i))) :=
        hp_orig.congr_fun fun m ↦ by rw [pow_zero]
      have hp1 : HasProd (fun m : ℕ ↦ 1 + ((PowerSeries.X : PowerSeries R) ^ q) ^ (m + 1))
          (PowerSeries.mk fun n ↦ PowerSeries.coeff n
            (∏ i ∈ Finset.range (n + 1),
              (1 + (PowerSeries.X : PowerSeries R) ^ q *
                ((PowerSeries.X : PowerSeries R) ^ q) ^ i))) :=
        (PowerSeries.hasProd_one_add_mul_pow ((PowerSeries.X : PowerSeries R) ^ q) hcc).congr_fun
          fun m ↦ by rw [← pow_succ']
      rw [hp0.tprod_eq, hp1.tprod_eq]
      ext n
      have h2C : (2 : PowerSeries R) = PowerSeries.C 2 := by rw [map_ofNat]
      rw [PowerSeries.coeff_mk, h2C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      have hterm0 : (1 + (1 : PowerSeries R) * ((PowerSeries.X : PowerSeries R) ^ q) ^ 0) =
          PowerSeries.C 2 := by
        rw [pow_zero, mul_one, one_add_one_eq_two, h2C]
      have hprod_eq :
          (∏ i ∈ Finset.range (n + 1),
            (1 + (1 : PowerSeries R) * ((PowerSeries.X : PowerSeries R) ^ q) ^ i)) =
          (PowerSeries.C (2 : R)) *
            ∏ i ∈ Finset.range n,
              (1 + (PowerSeries.X : PowerSeries R) ^ q *
                ((PowerSeries.X : PowerSeries R) ^ q) ^ i) := by
        rw [Finset.prod_range_succ' _ n, hterm0, mul_comm _ (PowerSeries.C (2 : R))]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [one_mul, ← pow_succ']
      rw [hprod_eq, PowerSeries.coeff_C_mul]
      congr 1
      have hdvd_last : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
          (∏ i ∈ Finset.range (n + 1),
              (1 + (PowerSeries.X : PowerSeries R) ^ q *
                ((PowerSeries.X : PowerSeries R) ^ q) ^ i)) -
            ∏ i ∈ Finset.range n,
              (1 + (PowerSeries.X : PowerSeries R) ^ q *
                ((PowerSeries.X : PowerSeries R) ^ q) ^ i) := by
        rw [Finset.prod_range_succ, mul_one_add, add_sub_cancel_left]
        refine dvd_mul_of_dvd_right ?_ _
        have hX_pow : (PowerSeries.X : PowerSeries R) ∣ (PowerSeries.X : PowerSeries R) ^ q :=
          dvd_pow_self _ (by omega)
        have hX_n : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
            ((PowerSeries.X : PowerSeries R) ^ q) ^ (n + 1) := pow_dvd_pow_of_dvd hX_pow _
        simpa [← pow_succ'] using hX_n
      have h0 : PowerSeries.coeff n
          ((∏ i ∈ Finset.range (n + 1),
              (1 + (PowerSeries.X : PowerSeries R) ^ q *
                ((PowerSeries.X : PowerSeries R) ^ q) ^ i)) -
            ∏ i ∈ Finset.range n,
              (1 + (PowerSeries.X : PowerSeries R) ^ q *
                ((PowerSeries.X : PowerSeries R) ^ q) ^ i)) = 0 :=
        PowerSeries.X_pow_dvd_iff.mp hdvd_last n (Nat.lt_succ_self n)
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    have hpsi : PowerSeries.ramanujanPsi R =
        (∏' m : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (m + 1))) *
          (∏' m : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (m + 1))) *
          (∏' m : ℕ, (1 - (PowerSeries.X : PowerSeries R) ^ (m + 1))) := by
      have h := PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := R)
      have hp : (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
          PowerSeries.pentagonalSeries R =
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) := by
        simpa [pow_succ'] using PowerSeries.tprod_one_add_succ_mul_pentagonalSeries (R := R)
      have hsq : PowerSeries.pentagonalSeries R * PowerSeries.ramanujanPsi R =
          PowerSeries.pentagonalSeries R *
            ((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
              (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
              (∏' n : ℕ, (1 - (PowerSeries.X : PowerSeries R) ^ (n + 1)))) := by
        calc
          PowerSeries.pentagonalSeries R * PowerSeries.ramanujanPsi R
            = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
                PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) := by
                  rw [h, sq]
          _ = ((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
                PowerSeries.pentagonalSeries R) *
                ((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
                  PowerSeries.pentagonalSeries R) := by rw [hp]
          _ = PowerSeries.pentagonalSeries R *
                ((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
                  (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
                  PowerSeries.pentagonalSeries R) := by ring
          _ = PowerSeries.pentagonalSeries R *
                ((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
                  (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (n + 1))) *
                  (∏' n : ℕ, (1 - (PowerSeries.X : PowerSeries R) ^ (n + 1)))) := by
                  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow R]
      exact (PowerSeries.isUnit_pentagonalSeries R).mul_left_cancel hsq
    have hexp_psi : PowerSeries.expand q (by omega) (PowerSeries.ramanujanPsi R) =
        (∏' m : ℕ, (1 + ((PowerSeries.X : PowerSeries R) ^ q) ^ (m + 1))) *
          (∏' m : ℕ, (1 + ((PowerSeries.X : PowerSeries R) ^ q) ^ (m + 1))) *
          (∏' m : ℕ, (1 - ((PowerSeries.X : PowerSeries R) ^ q) ^ (m + 1))) := by
      rw [hpsi, map_mul, map_mul]
      have hm1 : Multipliable fun m : ℕ ↦ 1 + (PowerSeries.X : PowerSeries R) ^ (m + 1) := by
        have hp0 := PowerSeries.hasProd_one_add_mul_pow (PowerSeries.X : PowerSeries R)
          (PowerSeries.constantCoeff_X (R := R))
        exact ⟨_, hp0.congr_fun fun m ↦ by rw [← pow_succ']⟩
      have hm2 : Multipliable fun m : ℕ ↦ 1 - (PowerSeries.X : PowerSeries R) ^ (m + 1) :=
        PowerSeries.WithPiTopology.multipliable_one_sub_X_pow R
      rw [PowerSeries.expand_tprod hm1 q (by omega), PowerSeries.expand_tprod hm2 q (by omega)]
      congr 1
      · congr 1 <;>
        · refine tprod_congr fun m ↦ ?_
          rw [map_add, map_one, map_pow, PowerSeries.expand_X]
      · refine tprod_congr fun m ↦ ?_
        rw [map_sub, map_one, map_pow, PowerSeries.expand_X]
    have h2' : (∏' m : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (q - 0) *
        ((PowerSeries.X : PowerSeries R) ^ q) ^ m)) =
        ∏' m : ℕ, (1 + ((PowerSeries.X : PowerSeries R) ^ q) ^ (m + 1)) :=
      tprod_congr fun m ↦ by rw [Nat.sub_zero, ← pow_succ']
    rw [ramanujanSubTheta_zero_eq_two_smul_expand R hq, two_smul, ← two_mul, hexp_psi, h1, h2']
    ring
  · have ha : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries R) ^ r) = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    have hb : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries R) ^ (q - r)) = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    have hjtp := PowerSeries.jacobi_triple_product ha hb
    have hprod_q : (PowerSeries.X : PowerSeries R) ^ r *
        (PowerSeries.X : PowerSeries R) ^ (q - r) = (PowerSeries.X : PowerSeries R) ^ q := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hrq)]
    rw [hprod_q] at hjtp
    have hsub : ramanujanSubTheta R q r =
        ∑' ν : ℤ, QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
          ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν := by
      have h1 : HasSum (fun ν : ℤ ↦ QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
          ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν) (ramanujanSubTheta R q r) :=
        (hasSum_ramanujanSubTheta R hq (Nat.le_of_lt hrq)).congr_fun fun ν ↦
          jacobiTerm_X_pow_subTheta (Nat.le_of_lt hrq) ν
      exact h1.tsum_eq.symm
    rw [hsub]
    calc
      ∑' ν : ℤ, QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries R) ^ r)
          ((PowerSeries.X : PowerSeries R) ^ (q - r)) ν
        = (∏' n : ℕ, (1 - ((PowerSeries.X : PowerSeries R) ^ q) ^ (n + 1))) *
            (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ r *
              ((PowerSeries.X : PowerSeries R) ^ q) ^ n)) *
            (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries R) ^ (q - r) *
              ((PowerSeries.X : PowerSeries R) ^ q) ^ n)) := hjtp.symm
      _ = _ := by ring

end ThetaFunctions

end HiccupSequence
