module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2607_16890.SubfieldCore
import Mathlib.RingTheory.AdjoinRoot

/-!
# Concrete Binary-Field Examples for Subspace Reduction ($\mathbb{F}_8$ and $\mathbb{F}_{16}$)

Formalization of characteristic-$2$ polynomial irreducibility helpers, the $\mathbb{F}_8$
non-support-invariance counterexample for subspace reduction, and the $\mathbb{F}_{16}$
$2$-reduction recovery of the $\mathbb{F}_4$-core from Ermes Franch, Chunlei Li, and Angelica
Piccirillo, *"Decoding Desarguesian spread codes beyond half minimum distance"*
(`arXiv:2607.16890v1`).

## Main declarations

* `two_eq_zero_of_algebra_zmod2`, `zmod2_eq_zero_or_one`, `zmod2_eq_add_of_add_add_eq_zero`,
  `linearIndependent_pow_of_irreducible_aeval_eq_zero`, `irreducible_X6_add_X_add_one`,
  `exists_root_in_galoisField`: characteristic-$2$ binary-field helpers.
* `f8_non_support_invariance`, `galoisField_2_3_non_support_invariance`: non-support-invariance
  of subspace reduction in $\mathbb{F}_8$.
* `f16_reduction_eq_subfieldCore`, `galoisField_2_4_reduction_eq_subfieldCore`: recovery of the
  $\mathbb{F}_4$-core by a $2$-element reduction in $\mathbb{F}_{16}$.

## Source correspondence

* `Decoding.tex`:
  * $\mathbb{F}_8$ non-support-invariance example (lines 157–162):
    `f8_non_support_invariance`, `galoisField_2_3_non_support_invariance`.
  * Example 1 (lines 196–202): `f16_reduction_eq_subfieldCore`,
    `galoisField_2_4_reduction_eq_subfieldCore`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Characteristic-2 polynomial irreducibility helpers and $\mathbb{F}_8$ example -/

section BinaryFieldHelpers

open Polynomial

/-- In any $\mathbb{F}_2$-algebra, the scalar $2$ vanishes. -/
lemma two_eq_zero_of_algebra_zmod2 {E : Type*} [Ring E] [Algebra (ZMod 2) E] :
    (2 : E) = 0 := by
  rw [← one_add_one_eq_two, ← map_one (algebraMap (ZMod 2) E), ← map_add,
    show (1 + 1 : ZMod 2) = 0 from by decide, map_zero]

private lemma zmod2_poly_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  change Polynomial.C (2 : ZMod 2) = 0
  rw [show (2 : ZMod 2) = 0 from by decide, Polynomial.C_0]

/-- Every element of $\mathbb{F}_2$ equals $0$ or $1$. -/
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  revert x; decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

/-- In $\mathbb{F}_2$, $a + b + c = 0$ implies $a = b + c$. -/
lemma zmod2_eq_add_of_add_add_eq_zero {a b c : ZMod 2} (h : a + b + c = 0) :
    a = b + c := by
  revert a b c h; decide

private lemma zmod2_pair_eq_of_sum {a b : ZMod 2} (h : 1 + a + b + 1 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  revert a b h; decide

private lemma zmod2_eq_of_add_three {a b c d : ZMod 2} (h1 : a + c = 0)
    (h2 : b + c + d = 0) (h3 : d = 0) : a = b := by
  revert a b c d h1 h2 h3; decide

/-- Powers $1, \alpha, \ldots, \alpha^{\deg p - 1}$ of a root $\alpha$ of an irreducible
polynomial $p \in \mathbb{F}_2[X]$ are $\mathbb{F}_2$-linearly independent. -/
lemma linearIndependent_pow_of_irreducible_aeval_eq_zero {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {p : Polynomial (ZMod 2)} (hp : Irreducible p) {α : E}
    (hα : Polynomial.aeval α p = 0) :
    LinearIndependent (ZMod 2) (fun i : Fin p.natDegree ↦ α ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let q : Polynomial (ZMod 2) := ∑ i : Fin p.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hq0 : Polynomial.aeval α q = 0 := by
    simpa [q, map_sum, Algebra.smul_def] using hc
  have hq_coeff : ∀ i : Fin p.natDegree, q.coeff (i : ℕ) = c i := by
    intro i
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
  have hq_deg : q ≠ 0 → q.natDegree < p.natDegree := by
    intro hne
    refine (Polynomial.natDegree_lt_iff_degree_lt hne).mpr ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast i.2
  have hq_zero : q = 0 := by
    by_contra hne
    have hdvd : EuclideanDomain.gcd p q ∣ p := EuclideanDomain.gcd_dvd_left p q
    rcases hp.dvd_iff.mp hdvd with hu | hasso
    · have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
      have hunit : Polynomial.aeval α (EuclideanDomain.gcd p q) ≠ 0 := by
        obtain ⟨u, hu'⟩ := hu
        have hu1 : Polynomial.aeval α (u : Polynomial (ZMod 2)) *
            Polynomial.aeval α ((u⁻¹ : (Polynomial (ZMod 2))ˣ) : Polynomial (ZMod 2)) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [hu'] at hu1
        exact left_ne_zero_of_mul_eq_one hu1
      have hzero : Polynomial.aeval α (EuclideanDomain.gcd p q) = 0 := by
        rw [hbez, map_add, map_mul, map_mul, hα, hq0, zero_mul, zero_mul, add_zero]
      exact hunit hzero
    · have hpq : p ∣ q := hasso.dvd.trans (EuclideanDomain.gcd_dvd_right p q)
      have hle : p.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hpq hne
      exact absurd (hq_deg hne) (not_lt.mpr hle)
  intro i
  rw [← hq_coeff i, hq_zero, Polynomial.coeff_zero]

private lemma zmod2_poly_eq_of_natDegree_le_three {q : Polynomial (ZMod 2)}
    (hq : Irreducible q) (hdeg : q.natDegree ≤ 3) (h0 : q.eval 0 ≠ 0) (h1 : q.eval 1 ≠ 0) :
    q = X ^ 2 + X + 1 ∨ q = X ^ 3 + X + 1 ∨ q = X ^ 3 + X ^ 2 + 1 := by
  have hne : q ≠ 0 := hq.ne_zero
  have hpos : 1 ≤ q.natDegree := by
    by_contra h
    have hd0 : q.natDegree = 0 := by omega
    have hq1 : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hne (by rw [hq1, hc, map_zero])
    exact hq.not_isUnit (by rw [hq1]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hcoef_top : q.coeff q.natDegree = 1 := by
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff] at hlc
    exact (zmod2_ne_zero_iff _).mp hlc
  have hq_exp : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * X +
      Polynomial.C (q.coeff 2) * X ^ 2 + Polynomial.C (q.coeff 3) * X ^ 3 := by
    ext n
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp [Polynomial.coeff_X_pow]
    · have hgt : q.natDegree < n := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
  have hq0_eq : q.coeff 0 = 1 := by
    have hev : q.eval 0 = q.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero q).symm
    rw [hev] at h0
    exact (zmod2_ne_zero_iff _).mp h0
  have hq1_sum : q.coeff 0 + q.coeff 1 + q.coeff 2 + q.coeff 3 = 1 := by
    have hev : q.eval 1 = q.coeff 0 + q.coeff 1 + q.coeff 2 + q.coeff 3 := by
      conv_lhs => rw [hq_exp]
      simp
    rw [hev] at h1
    exact (zmod2_ne_zero_iff _).mp h1
  have hd_cases : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 := by omega
  rcases hd_cases with hd | hd | hd
  · have hc2 : q.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc3 : q.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd] at hcoef_top
    rw [hq0_eq, hcoef_top, hc2, hc3] at hq1_sum
    exact absurd hq1_sum (by decide)
  · have hc3 : q.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd] at hcoef_top
    have hc1 : q.coeff 1 = 1 := by
      rw [hq0_eq, hcoef_top, hc3] at hq1_sum
      rcases zmod2_eq_zero_or_one (q.coeff 1) with hc1 | hc1
      · rw [hc1] at hq1_sum; exact absurd hq1_sum (by decide)
      · exact hc1
    left
    rw [hq_exp, hq0_eq, hc1, hcoef_top, hc3]
    simp [add_assoc, add_comm]
  · rw [hd] at hcoef_top
    rw [hq0_eq, hcoef_top] at hq1_sum
    rcases zmod2_pair_eq_of_sum hq1_sum with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · right; left
      rw [hq_exp, hq0_eq, hc1, hc2, hcoef_top]
      simp [add_assoc, add_comm]
    · right; right
      rw [hq_exp, hq0_eq, hc1, hc2, hcoef_top]
      simp [add_assoc, add_comm]

private lemma zmod2_irreducible_of_no_small_factor {p : Polynomial (ZMod 2)}
    (hdeg : 1 ≤ p.natDegree) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0)
    (hfac : ∀ q : Polynomial (ZMod 2), Irreducible q → q.natDegree ≤ p.natDegree / 2 →
      q.eval 0 ≠ 0 → q.eval 1 ≠ 0 → ¬ q ∣ p) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hnu : ¬ IsUnit p := by
    intro hu
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  have ha0 : a ≠ 0 := fun h ↦ hp0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hp0 (by rw [hab, h, mul_zero])
  have hdeg_add : p.natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  have hsmall : (∃ c : Polynomial (ZMod 2), c ∣ p ∧ ¬ IsUnit c ∧ c ≠ 0 ∧
      c.natDegree ≤ p.natDegree / 2) := by
    rcases le_or_gt a.natDegree b.natDegree with hle | hgt
    · exact ⟨a, ⟨b, hab⟩, hboth.1, ha0, by omega⟩
    · exact ⟨b, ⟨a, by rw [mul_comm, ← hab]⟩, hboth.2, hb0, by omega⟩
  rcases hsmall with ⟨c, hcp, hcu, hc0, hcdeg⟩
  obtain ⟨q, hq, hqc⟩ := WfDvdMonoid.exists_irreducible_factor hcu hc0
  have hqp : q ∣ p := hqc.trans hcp
  have hqdeg : q.natDegree ≤ p.natDegree / 2 :=
    (Polynomial.natDegree_le_of_dvd hqc hc0).trans hcdeg
  have hq0 : q.eval 0 ≠ 0 := fun h ↦ h0 (by rcases hqp with ⟨r, rfl⟩; simp [h])
  have hq1 : q.eval 1 ≠ 0 := fun h ↦ h1 (by rcases hqp with ⟨r, rfl⟩; simp [h])
  exact hfac q hq hqdeg hq0 hq1 hqp

private lemma irreducible_X3_add_X_add_one :
    Irreducible (X ^ 3 + X + 1 : Polynomial (ZMod 2)) := by
  have hdeg3 : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
  refine zmod2_irreducible_of_no_small_factor
    (by omega) (by simp) (by simp only [eval_add, eval_pow, eval_X, eval_one]; decide)
    fun q hq hqdeg hq0 hq1 _ ↦ ?_
  rw [hdeg3] at hqdeg
  rcases zmod2_poly_eq_of_natDegree_le_three hq (by omega) hq0 hq1 with rfl | rfl | rfl
  · have hd : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by compute_degree!
    omega
  · rw [hdeg3] at hqdeg; omega
  · have hd : (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
    omega

private lemma irreducible_X4_add_X_add_one :
    Irreducible (X ^ 4 + X + 1 : Polynomial (ZMod 2)) := by
  have hdeg4 : (X ^ 4 + X + 1 : Polynomial (ZMod 2)).natDegree = 4 := by compute_degree!
  refine zmod2_irreducible_of_no_small_factor
    (by omega) (by simp) (by simp only [eval_add, eval_pow, eval_X, eval_one]; decide)
    fun q hq hqdeg hq0 hq1 hqp ↦ ?_
  rw [hdeg4] at hqdeg
  rcases zmod2_poly_eq_of_natDegree_le_three hq (by omega) hq0 hq1 with rfl | rfl | rfl
  · have h2 : (2 : Polynomial (ZMod 2)) = 0 := zmod2_poly_two_eq_zero
    have hrem : (X ^ 4 + X + 1 : Polynomial (ZMod 2)) =
        (X ^ 2 + X + 1) * (X ^ 2 + X) + 1 := by
      linear_combination -(X ^ 3 + X ^ 2) * h2
    have hd1 : (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∣ 1 := by
      rw [hrem] at hqp
      exact (dvd_add_right (dvd_mul_right _ _)).mp hqp
    exact hq.not_isUnit (isUnit_of_dvd_one hd1)
  · have hd : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
    omega
  · have hd : (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
    omega

/-- The polynomial $X^6 + X + 1$ is irreducible over $\mathbb{F}_2$. -/
lemma irreducible_X6_add_X_add_one :
    Irreducible (X ^ 6 + X + 1 : Polynomial (ZMod 2)) := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := zmod2_poly_two_eq_zero
  have hdeg6 : (X ^ 6 + X + 1 : Polynomial (ZMod 2)).natDegree = 6 := by compute_degree!
  refine zmod2_irreducible_of_no_small_factor
    (by omega) (by simp) (by simp only [eval_add, eval_pow, eval_X, eval_one]; decide)
    fun q hq hqdeg hq0 hq1 hqp ↦ ?_
  rw [hdeg6] at hqdeg
  rcases zmod2_poly_eq_of_natDegree_le_three hq (by omega) hq0 hq1 with rfl | rfl | rfl
  · have hrem : (X ^ 6 + X + 1 : Polynomial (ZMod 2)) =
        (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X + 1) + X := by
      linear_combination -(X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * h2
    have hdx : (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∣ X := by
      rw [hrem] at hqp
      exact (dvd_add_right (dvd_mul_right _ _)).mp hqp
    have hle := Polynomial.natDegree_le_of_dvd hdx Polynomial.X_ne_zero
    have d1 : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by compute_degree!
    have d2 : (X : Polynomial (ZMod 2)).natDegree = 1 := by compute_degree!
    omega
  · have hrem : (X ^ 6 + X + 1 : Polynomial (ZMod 2)) =
        (X ^ 3 + X + 1) * (X ^ 3 + X + 1) + (X ^ 2 + X) := by
      linear_combination -(X ^ 4 + X ^ 3 + X ^ 2 + X) * h2
    have hdx : (X ^ 3 + X + 1 : Polynomial (ZMod 2)) ∣ X ^ 2 + X := by
      rw [hrem] at hqp
      exact (dvd_add_right (dvd_mul_right _ _)).mp hqp
    have d1 : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
    have d2 : (X ^ 2 + X : Polynomial (ZMod 2)).natDegree = 2 := by compute_degree!
    have hne : (X ^ 2 + X : Polynomial (ZMod 2)) ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at d2; omega
    have hle := Polynomial.natDegree_le_of_dvd hdx hne
    omega
  · have hrem : (X ^ 6 + X + 1 : Polynomial (ZMod 2)) =
        (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X) + (X ^ 2 + 1) := by
      linear_combination -(X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) * h2
    have hdx : (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)) ∣ X ^ 2 + 1 := by
      rw [hrem] at hqp
      exact (dvd_add_right (dvd_mul_right _ _)).mp hqp
    have d1 : (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
    have d2 : (X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 2 := by compute_degree!
    have hne : (X ^ 2 + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at d2; omega
    have hle := Polynomial.natDegree_le_of_dvd hdx hne
    omega

/-- Any irreducible polynomial $p \in \mathbb{F}_2[X]$ of nonzero degree $d$ has a root in
$\mathrm{GaloisField}\,2\,d$. -/
lemma exists_root_in_galoisField {p : Polynomial (ZMod 2)} (hp : Irreducible p)
    {d : ℕ} (hd : p.natDegree = d) (hd0 : d ≠ 0) :
    ∃ α : GaloisField 2 d, Polynomial.aeval α p = 0 := by
  have : Fact (Irreducible p) := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin_adjoin : Module.finrank (ZMod 2) (AdjoinRoot p) = d := by
    rw [← hd, (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hfin_gf : Module.finrank (ZMod 2) (GaloisField 2 d) = d := GaloisField.finrank 2 hd0
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod 2) (K := AdjoinRoot p) (L := GaloisField 2 d) (by rw [hfin_adjoin, hfin_gf])
  refine ⟨φ (AdjoinRoot.root p), ?_⟩
  rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- Non-support-invariance of subspace reduction: over any extension $E / \mathbb{F}_2$
containing a root $\alpha$ of $X^3 + X + 1$, the subspace $V = \mathrm{span}_{\mathbb{F}_2}
\{1, \alpha\}$ coincides with the spans of $(1, \alpha, 1 + \alpha)$, $(1, \alpha)$, and
$(1, 1 + \alpha)$, while the corresponding reductions are $\bot$, $\mathrm{span}_{\mathbb{F}_2}
\{\alpha\} \neq \bot$, and $\mathrm{span}_{\mathbb{F}_2}\{1 + \alpha\} \neq \bot$. -/
theorem f8_non_support_invariance {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : α ^ 3 + α + 1 = 0) :
    let V : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {1, α}
    Submodule.span (ZMod 2) (Set.range ![1, α, 1 + α]) = V ∧
      Submodule.span (ZMod 2) (Set.range ![1, α]) = V ∧
      Submodule.span (ZMod 2) (Set.range ![1, 1 + α]) = V ∧
      reduceSubspace (ZMod 2) V ![1, α, 1 + α] = ⊥ ∧
      reduceSubspace (ZMod 2) V ![1, α] = Submodule.span (ZMod 2) {α} ∧
      reduceSubspace (ZMod 2) V ![1, α] ≠ ⊥ ∧
      reduceSubspace (ZMod 2) V ![1, 1 + α] = Submodule.span (ZMod 2) {1 + α} ∧
      reduceSubspace (ZMod 2) V ![1, 1 + α] ≠ ⊥ := by
  intro V
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod2
  have haeval : Polynomial.aeval α (X ^ 3 + X + 1 : Polynomial (ZMod 2)) = 0 := by
    simpa [map_add, map_pow] using hα
  have hli := linearIndependent_pow_of_irreducible_aeval_eq_zero irreducible_X3_add_X_add_one haeval
  have hdeg : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
  have hlin : ∀ c0 c1 c2 : ZMod 2,
      c0 • (1 : E) + c1 • α + c2 • α ^ 2 = 0 → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
    intro c0 c1 c2 h
    let g : Fin 3 → ZMod 2 := ![c0, c1, c2]
    let f : Fin (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree → ZMod 2 := g ∘ finCongr hdeg
    have hsum : ∑ i, f i • α ^ (i : ℕ) = 0 := by
      have h0 : ∑ i : Fin 3, g i • α ^ (i : ℕ) = 0 := by
        simpa [g, Fin.sum_univ_three, add_assoc] using h
      rw [← h0]
      exact Fintype.sum_equiv (finCongr hdeg) _ _ fun i ↦ rfl
    have hall := Fintype.linearIndependent_iff.mp hli f hsum
    exact ⟨by simpa [f, g] using hall ((finCongr hdeg).symm 0),
      by simpa [f, g] using hall ((finCongr hdeg).symm 1),
      by simpa [f, g] using hall ((finCongr hdeg).symm 2)⟩
  have hα0 : α ≠ 0 := fun h ↦ by have := (hlin 0 1 0 (by simp [h])).2.1; exact one_ne_zero this
  have h1α0 : 1 + α ≠ 0 := fun h ↦ by
    have := (hlin 1 1 0 (by simp [h])).1; exact one_ne_zero this
  have hmemV : ∀ z : E, z ∈ V ↔ ∃ a b : ZMod 2, a • (1 : E) + b • α = z := by
    intro z
    rw [show V = Submodule.span (ZMod 2) {1, α} from rfl, Submodule.mem_span_pair]
  have hsp1 : Submodule.span (ZMod 2) (Set.range ![1, α, 1 + α]) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact V.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rintro x (hx | hx)
      · rw [hx]; exact Submodule.subset_span ⟨0, rfl⟩
      · rw [hx]; exact Submodule.subset_span ⟨1, rfl⟩
  have hsp2 : Submodule.span (ZMod 2) (Set.range ![1, α]) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact Submodule.subset_span (by simp)
    · rintro x (hx | hx)
      · rw [hx]; exact Submodule.subset_span ⟨0, rfl⟩
      · rw [hx]; exact Submodule.subset_span ⟨1, rfl⟩
  have hsp3 : Submodule.span (ZMod 2) (Set.range ![1, 1 + α]) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (by simp)
      · exact V.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rintro x (hx | hx)
      · rw [hx]; exact Submodule.subset_span ⟨0, rfl⟩
      · have h1 : (1 : E) ∈ Submodule.span (ZMod 2) (Set.range ![1, 1 + α]) :=
          Submodule.subset_span ⟨0, rfl⟩
        have h1a : 1 + α ∈ Submodule.span (ZMod 2) (Set.range ![1, 1 + α]) :=
          Submodule.subset_span ⟨1, rfl⟩
        have hsum : (1 : E) + (1 + α) = α := by linear_combination h2
        have hα_mem : (1 : E) + (1 + α) ∈ Submodule.span (ZMod 2) (Set.range ![1, 1 + α]) :=
          Submodule.add_mem _ h1 h1a
        rw [hsum] at hα_mem
        rwa [Set.mem_singleton_iff.mp hx]
  have hred_a : reduceSubspace (ZMod 2) V ![1, α] = Submodule.span (ZMod 2) {α} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · intro z hz
      rw [mem_reduceSubspace_iff] at hz
      have hz0 : z ∈ V := by simpa using hz 0
      have hz1 : z ∈ scaledSubspace (ZMod 2) α V := by simpa using hz 1
      rcases (hmemV z).mp hz0 with ⟨a, b, rfl⟩
      rcases mem_scaledSubspace_iff.mp hz1 with ⟨w, hw, hzw⟩
      rcases (hmemV w).mp hw with ⟨c, d, rfl⟩
      have heq : a • (1 : E) + (b + c) • α + d • α ^ 2 = 0 := by
        have hsmul : ∀ x : ZMod 2, ∀ y : E, x • y = algebraMap (ZMod 2) E x * y := fun _ _ ↦
          Algebra.smul_def _ _
        simp only [hsmul, map_add] at hzw ⊢
        linear_combination -hzw + (algebraMap (ZMod 2) E c * α + algebraMap (ZMod 2) E d * α ^ 2) *
          h2
      obtain ⟨ha0, _, _⟩ := hlin a (b + c) d heq
      subst ha0
      rw [zero_smul, zero_add]
      exact Submodule.mem_span_singleton.mpr ⟨b, rfl⟩
    · rw [SetLike.mem_coe, mem_reduceSubspace_iff]
      intro i
      fin_cases i
      · simpa using (Submodule.subset_span (by simp) : α ∈ V)
      · exact mem_scaledSubspace_iff.mpr ⟨1, Submodule.subset_span (by simp), mul_one α⟩
  have hred_1a : reduceSubspace (ZMod 2) V ![1, 1 + α] = Submodule.span (ZMod 2) {1 + α} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · intro z hz
      rw [mem_reduceSubspace_iff] at hz
      have hz0 : z ∈ V := by simpa using hz 0
      have hz1 : z ∈ scaledSubspace (ZMod 2) (1 + α) V := by simpa using hz 1
      rcases (hmemV z).mp hz0 with ⟨a, b, rfl⟩
      rcases mem_scaledSubspace_iff.mp hz1 with ⟨w, hw, hzw⟩
      rcases (hmemV w).mp hw with ⟨c, d, rfl⟩
      have heq : (a + c) • (1 : E) + (b + c + d) • α + d • α ^ 2 = 0 := by
        have hsmul : ∀ x : ZMod 2, ∀ y : E, x • y = algebraMap (ZMod 2) E x * y := fun _ _ ↦
          Algebra.smul_def _ _
        simp only [hsmul, map_add] at hzw ⊢
        linear_combination -hzw +
          (algebraMap (ZMod 2) E c + (algebraMap (ZMod 2) E c + algebraMap (ZMod 2) E d) * α +
            algebraMap (ZMod 2) E d * α ^ 2) * h2
      obtain ⟨hac, hbcd, hd0⟩ := hlin (a + c) (b + c + d) d heq
      have hab : a = b := zmod2_eq_of_add_three hac hbcd hd0
      subst hab
      rw [← smul_add]
      exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
    · rw [SetLike.mem_coe, mem_reduceSubspace_iff]
      intro i
      fin_cases i
      · simpa using V.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      · exact mem_scaledSubspace_iff.mpr ⟨1, Submodule.subset_span (by simp), mul_one (1 + α)⟩
  have hred_all : reduceSubspace (ZMod 2) V ![1, α, 1 + α] = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    have h01 : ![1, α, 1 + α] ∘ ![0, 1] = ![1, α] := by
      ext i; fin_cases i <;> rfl
    have h02 : ![1, α, 1 + α] ∘ ![0, 2] = ![1, 1 + α] := by
      ext i; fin_cases i <;> rfl
    have hza : z ∈ reduceSubspace (ZMod 2) V ![1, α] := by
      rw [← h01]; exact reduceSubspace_le_comp V ![1, α, 1 + α] ![0, 1] hz
    have hz1a : z ∈ reduceSubspace (ZMod 2) V ![1, 1 + α] := by
      rw [← h02]; exact reduceSubspace_le_comp V ![1, α, 1 + α] ![0, 2] hz
    rw [hred_a, Submodule.mem_span_singleton] at hza
    rw [hred_1a, Submodule.mem_span_singleton] at hz1a
    rcases hza with ⟨c, rfl⟩
    rcases hz1a with ⟨d, hd⟩
    have heq : d • (1 : E) + (c + d) • α + (0 : ZMod 2) • α ^ 2 = 0 := by
      have hsmul : ∀ x : ZMod 2, ∀ y : E, x • y = algebraMap (ZMod 2) E x * y := fun _ _ ↦
        Algebra.smul_def _ _
      simp only [hsmul, map_add, map_zero, zero_mul, add_zero] at hd ⊢
      linear_combination hd + algebraMap (ZMod 2) E c * α * h2
    obtain ⟨hd0, hcd0, _⟩ := hlin d (c + d) 0 heq
    have hc0 : c = 0 := by rw [hd0, add_zero] at hcd0; exact hcd0
    simp [hc0]
  have hne_a : Submodule.span (ZMod 2) {α} ≠ ⊥ := fun h ↦
    hα0 ((Submodule.mem_bot (ZMod 2)).mp (by
      rw [← h]; exact Submodule.subset_span (Set.mem_singleton α)))
  have hne_1a : Submodule.span (ZMod 2) {1 + α} ≠ ⊥ := fun h ↦
    h1α0 ((Submodule.mem_bot (ZMod 2)).mp (by
      rw [← h]; exact Submodule.subset_span (Set.mem_singleton (1 + α))))
  exact ⟨hsp1, hsp2, hsp3, hred_all, hred_a, by rwa [hred_a], hred_1a, by rwa [hred_1a]⟩

/-- Concrete instantiation in $\mathbb{F}_8 = \mathrm{GaloisField}\,2\,3$ showing that subspace
reduction is not determined by the span of the multiplier tuple. -/
theorem galoisField_2_3_non_support_invariance :
    ∃ (V : Submodule (ZMod 2) (GaloisField 2 3)) (y₁ : Fin 3 → GaloisField 2 3)
      (y₂ y₃ : Fin 2 → GaloisField 2 3),
      Submodule.span (ZMod 2) (Set.range y₁) = V ∧
      Submodule.span (ZMod 2) (Set.range y₂) = V ∧
      Submodule.span (ZMod 2) (Set.range y₃) = V ∧
      reduceSubspace (ZMod 2) V y₁ = ⊥ ∧
      reduceSubspace (ZMod 2) V y₂ ≠ ⊥ ∧
      reduceSubspace (ZMod 2) V y₃ ≠ ⊥ := by
  have hd3 : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!
  obtain ⟨α, hα⟩ := exists_root_in_galoisField irreducible_X3_add_X_add_one hd3 (by decide)
  have hα' : α ^ 3 + α + 1 = 0 := by simpa [map_add, map_pow] using hα
  obtain ⟨h1, h2, h3, h4, _, h6, _, h8⟩ := f8_non_support_invariance hα'
  exact ⟨Submodule.span (ZMod 2) {1, α}, ![1, α, 1 + α], ![1, α], ![1, 1 + α],
    h1, h2, h3, h4, h6, h8⟩

end BinaryFieldHelpers

/-! ### 2. $\mathbb{F}_{16}$ reduction example -/

section F16Example

open Polynomial

/-- Over any extension $E / \mathbb{F}_2$ containing a root $\alpha$ of $X^4 + X + 1$, the
element $u = \alpha + \alpha^2$ generates an intermediate field $K = \mathbb{F}_2(u)$ of
degree $2$ with $K = \mathrm{span}_{\mathbb{F}_2}\{1, u\}$, and for
$V = \mathrm{span}_{\mathbb{F}_2}\{\alpha, \alpha^2, \alpha^3\}$ we have
$V \cap u V = \alpha K = \mathrm{Core}_K(V)$. -/
theorem f16_reduction_eq_subfieldCore {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : α ^ 4 + α + 1 = 0) :
    let u : E := α + α ^ 2
    let K : IntermediateField (ZMod 2) E := IntermediateField.adjoin (ZMod 2) {u}
    let V : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {α, α ^ 2, α ^ 3}
    u ^ 2 = u + 1 ∧
      K.toSubmodule = Submodule.span (ZMod 2) {1, u} ∧
      Module.finrank (ZMod 2) K = 2 ∧
      V ⊓ scaledSubspace (ZMod 2) u V = scaledSubspace (ZMod 2) α K.toSubmodule ∧
      V ⊓ scaledSubspace (ZMod 2) u V = subfieldCore K V := by
  intro u K V
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod2
  have haeval : Polynomial.aeval α (X ^ 4 + X + 1 : Polynomial (ZMod 2)) = 0 := by
    simpa [map_add, map_pow] using hα
  have hli := linearIndependent_pow_of_irreducible_aeval_eq_zero irreducible_X4_add_X_add_one haeval
  have hdeg : (X ^ 4 + X + 1 : Polynomial (ZMod 2)).natDegree = 4 := by compute_degree!
  have hlin : ∀ c0 c1 c2 c3 : ZMod 2,
      c0 • (1 : E) + c1 • α + c2 • α ^ 2 + c3 • α ^ 3 = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 h
    let g : Fin 4 → ZMod 2 := ![c0, c1, c2, c3]
    let f : Fin (X ^ 4 + X + 1 : Polynomial (ZMod 2)).natDegree → ZMod 2 := g ∘ finCongr hdeg
    have hsum : ∑ i, f i • α ^ (i : ℕ) = 0 := by
      have h0 : ∑ i : Fin 4, g i • α ^ (i : ℕ) = 0 := by
        simpa [g, Fin.sum_univ_four, add_assoc] using h
      rw [← h0]
      exact Fintype.sum_equiv (finCongr hdeg) _ _ fun i ↦ rfl
    have hall := Fintype.linearIndependent_iff.mp hli f hsum
    exact ⟨by simpa [f, g] using hall ((finCongr hdeg).symm 0),
      by simpa [f, g] using hall ((finCongr hdeg).symm 1),
      by simpa [f, g] using hall ((finCongr hdeg).symm 2),
      by simpa [f, g] using hall ((finCongr hdeg).symm 3)⟩
  have hu2 : u ^ 2 = u + 1 := by
    dsimp only [u]; linear_combination hα + (α ^ 3 - α - 1) * h2
  have hu0 : u ≠ 0 := fun h ↦ by
    have := (hlin 0 1 1 0 (by simpa [u] using h)).2.1; exact one_ne_zero this
  have hu_inv : u⁻¹ = 1 + u := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hu2 + u * h2
  have h1u_inv : (1 + u)⁻¹ = u := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hu2 + u * h2
  let K0 : IntermediateField (ZMod 2) E :=
    { carrier := Submodule.span (ZMod 2) {1, u}
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      one_mem' := Submodule.subset_span (by simp)
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
      mul_mem' := fun {x y} hx hy ↦ by
        rw [SetLike.mem_coe, Submodule.mem_span_pair] at hx hy ⊢
        rcases hx with ⟨a, b, rfl⟩
        rcases hy with ⟨c, d, rfl⟩
        refine ⟨a * c + b * d, a * d + b * c + b * d, ?_⟩
        simp only [Algebra.smul_def, map_add, map_mul]
        linear_combination -(algebraMap (ZMod 2) E b * algebraMap (ZMod 2) E d) * hu2
      inv_mem' := fun {x} hx ↦ by
        rw [SetLike.mem_coe, Submodule.mem_span_pair] at hx ⊢
        rcases hx with ⟨a, b, rfl⟩
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl
        · exact ⟨0, 0, by simp⟩
        · exact ⟨1, 1, by simp [hu_inv]⟩
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp [h1u_inv]⟩ }
  have hK_eq : K = K0 := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_
    · rintro _ rfl
      exact Submodule.subset_span (by simp)
    · intro x hx
      have hx' : x ∈ Submodule.span (ZMod 2) {1, u} := hx
      rw [Submodule.mem_span_pair] at hx'
      rcases hx' with ⟨a, b, rfl⟩
      have huK : u ∈ K := IntermediateField.subset_adjoin (ZMod 2) {u} rfl
      exact K.add_mem (K.toSubmodule.smul_mem a K.one_mem) (K.toSubmodule.smul_mem b huK)
  have hK_sub : K.toSubmodule = Submodule.span (ZMod 2) {1, u} := by
    rw [hK_eq]; rfl
  have hli_u : LinearIndependent (ZMod 2) ![1, u] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • (1 : E) + c 1 • α + c 1 • α ^ 2 + (0 : ZMod 2) • α ^ 3 = 0 := by
      simpa [Fin.sum_univ_two, u, smul_add, add_assoc] using hc
    obtain ⟨h0', h1', _, _⟩ := hlin (c 0) (c 1) (c 1) 0 h0
    intro i; fin_cases i <;> assumption
  have hK_dim : Module.finrank (ZMod 2) K = 2 := by
    have h1 : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) K.toSubmodule := rfl
    have hrange : ({1, u} : Set E) = Set.range ![1, u] := by
      ext x; simp; tauto
    rw [h1, hK_sub, hrange, finrank_span_eq_card hli_u, Fintype.card_fin]
  have hαK_le_V : scaledSubspace (ZMod 2) α K.toSubmodule ≤ V := by
    intro _ hk'
    rcases mem_scaledSubspace_iff.mp hk' with ⟨k, hk, rfl⟩
    rw [hK_sub, Submodule.mem_span_pair] at hk
    rcases hk with ⟨a, b, rfl⟩
    have h1 : α ∈ V := Submodule.subset_span (by simp)
    have h2' : α ^ 2 ∈ V := Submodule.subset_span (by simp)
    have h3 : α ^ 3 ∈ V := Submodule.subset_span (by simp)
    have heq : α * (a • (1 : E) + b • u) = a • α + b • α ^ 2 + b • α ^ 3 := by
      simp only [Algebra.smul_def, u]; ring
    rw [heq]
    exact V.add_mem (V.add_mem (V.smul_mem a h1) (V.smul_mem b h2')) (V.smul_mem b h3)
  have hαK_le_core : scaledSubspace (ZMod 2) α K.toSubmodule ≤ subfieldCore K V := by
    rw [scaledSubspace_toSubmodule_eq_span, le_subfieldCore_iff,
      ← scaledSubspace_toSubmodule_eq_span]
    exact hαK_le_V
  have hcore_le_inf : subfieldCore K V ≤ V ⊓ scaledSubspace (ZMod 2) u V := by
    have huK : u ∈ K := IntermediateField.subset_adjoin (ZMod 2) {u} rfl
    refine le_inf (subfieldCore_le K V) ?_
    intro x hx
    exact mem_subfieldCore_iff.mp hx u hu0 huK
  have hinf_le_αK : V ⊓ scaledSubspace (ZMod 2) u V ≤ scaledSubspace (ZMod 2) α K.toSubmodule := by
    intro z ⟨hzV, hzuV⟩
    have hmemV : ∀ x ∈ V, ∃ c1 c2 c3 : ZMod 2, c1 • α + c2 • α ^ 2 + c3 • α ^ 3 = x := by
      intro x hx
      have hset : ({α, α ^ 2, α ^ 3} : Set E) = Set.range ![α, α ^ 2, α ^ 3] := by
        ext y; simp; tauto
      rw [show V = Submodule.span (ZMod 2) {α, α ^ 2, α ^ 3} from rfl, hset,
        Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨f, rfl⟩
      exact ⟨f 0, f 1, f 2, by simp [Fin.sum_univ_three, add_assoc]⟩
    rcases hmemV z hzV with ⟨c1, c2, c3, rfl⟩
    have huzV : u⁻¹ * (c1 • α + c2 • α ^ 2 + c3 • α ^ 3) ∈ V :=
      (mem_scaledSubspace_iff_inv_mul hu0).mp hzuV
    rcases hmemV _ huzV with ⟨d1, d2, d3, hd⟩
    have hα4 : α ^ 4 = α + 1 := by linear_combination hα - (α + 1) * h2
    have hα5 : α ^ 5 = α ^ 2 + α := by rw [pow_succ, hα4]; ring
    let C1 := algebraMap (ZMod 2) E c1
    let C2 := algebraMap (ZMod 2) E c2
    let C3 := algebraMap (ZMod 2) E c3
    let D1 := algebraMap (ZMod 2) E d1
    let D2 := algebraMap (ZMod 2) E d2
    let D3 := algebraMap (ZMod 2) E d3
    have heq : (c2 + c3) • (1 : E) + (c1 + c2 + d1) • α + (c1 + c2 + c3 + d2) • α ^ 2 +
        (c1 + c2 + c3 + d3) • α ^ 3 = 0 := by
      have hsmul : ∀ x : ZMod 2, ∀ y : E, x • y = algebraMap (ZMod 2) E x * y := fun _ _ ↦
        Algebra.smul_def _ _
      simp only [hsmul, map_add, hu_inv, u] at hd ⊢
      change (C2 + C3) * 1 + (C1 + C2 + D1) * α + (C1 + C2 + C3 + D2) * α ^ 2 +
        (C1 + C2 + C3 + D3) * α ^ 3 = 0
      have hd' : C1 * (α + α ^ 2 + α ^ 3) + C2 * (α ^ 2 + α ^ 3 + α ^ 4) +
          C3 * (α ^ 3 + α ^ 4 + α ^ 5) = D1 * α + D2 * α ^ 2 + D3 * α ^ 3 := by
        change D1 * α + D2 * α ^ 2 + D3 * α ^ 3 =
          (1 + (α + α ^ 2)) * (C1 * α + C2 * α ^ 2 + C3 * α ^ 3) at hd
        linear_combination -hd
      rw [hα4, hα5] at hd'
      linear_combination hd' + (D1 * α + D2 * α ^ 2 + D3 * α ^ 3 - C3 * α) * h2
    obtain ⟨hc23, _, _, _⟩ := hlin _ _ _ _ heq
    have hc2_eq : c2 = c3 := zmod2_eq_of_add_eq_zero hc23
    subst hc2_eq
    refine mem_scaledSubspace_iff.mpr ⟨c1 • (1 : E) + c2 • u, ?_, ?_⟩
    · rw [hK_sub]
      exact Submodule.add_mem _ (Submodule.smul_mem _ c1 (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ c2 (Submodule.subset_span (by simp)))
    · simp only [Algebra.smul_def, u]; ring
  exact ⟨hu2, hK_sub, hK_dim, le_antisymm hinf_le_αK (hαK_le_core.trans hcore_le_inf),
    le_antisymm (hinf_le_αK.trans hαK_le_core) hcore_le_inf⟩

/-- Concrete instantiation in $\mathbb{F}_{16} = \mathrm{GaloisField}\,2\,4$ exhibiting an
intermediate field $K \cong \mathbb{F}_4$ and a $3$-dimensional subspace $V$ whose $2$-reduction
recovers $\mathrm{Core}_K(V) = \alpha K$. -/
theorem galoisField_2_4_reduction_eq_subfieldCore :
    ∃ (α : GaloisField 2 4) (K : IntermediateField (ZMod 2) (GaloisField 2 4))
      (V : Submodule (ZMod 2) (GaloisField 2 4)),
      Module.finrank (ZMod 2) K = 2 ∧
      V ⊓ scaledSubspace (ZMod 2) (α + α ^ 2) V = scaledSubspace (ZMod 2) α K.toSubmodule ∧
      V ⊓ scaledSubspace (ZMod 2) (α + α ^ 2) V = subfieldCore K V := by
  have hd4 : (X ^ 4 + X + 1 : Polynomial (ZMod 2)).natDegree = 4 := by compute_degree!
  obtain ⟨α, hα⟩ := exists_root_in_galoisField irreducible_X4_add_X_add_one hd4 (by decide)
  have hα' : α ^ 4 + α + 1 = 0 := by simpa [map_add, map_pow] using hα
  obtain ⟨_, _, hdim, h1, h2⟩ := f16_reduction_eq_subfieldCore hα'
  exact ⟨α, IntermediateField.adjoin (ZMod 2) {α + α ^ 2},
    Submodule.span (ZMod 2) {α, α ^ 2, α ^ 3}, hdim, h1, h2⟩

end F16Example

end Papers.arxiv_2607_16890
