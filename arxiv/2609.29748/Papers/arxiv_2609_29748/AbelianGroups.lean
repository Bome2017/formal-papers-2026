module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.PrimeCounting
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2609_29748.AbelianGroupClass

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.ZetaValues

/-!
# Arithmetic Semigroup of Finite Abelian Groups: Axiom A and Zeta Product (Section 5, Example 1)

This module formalizes the analytic properties of the arithmetic semigroup $G_{\mathrm{ab}}$ of
isomorphism classes of finite abelian groups from Section 5, Example 1 (`sec:app`) of
Giovanna De Lauri, Dan Fretwell, and Jack Ye, *"On smooth elements in arithmetic semigroups"*
(`arXiv:2609.29748`), under standard Lean axioms.

## Main declarations

- `abelianGroupConstant`, `abelianGroupConstant_pos`: the Erdős–Szekeres / Knopfmacher product
  constant $A_{G_{\mathrm{ab}}} = \prod_{r=2}^\infty \zeta(r) > 0$
- `abelianGroup_satisfiesAxiomA`: Erdős–Szekeres / Knopfmacher Axiom A estimate
  $N_{G_{\mathrm{ab}}}(x) = A_{G_{\mathrm{ab}}} x + O(x^{1/2})$
- `semigroupZeta_abelianGroup_eq_tprod_riemannZeta`: double Euler product identity
  $\zeta_{G_{\mathrm{ab}}}(s) = \prod_{r \ge 1} \zeta(rs)$ for $\mathrm{Re}(s) > 1$

## Source correspondence

Corresponds to `arXiv:2609.29748` (Section 5, Example 1):
- Constant $A_{G_{\mathrm{ab}}}$: `abelianGroupConstant`, `abelianGroupConstant_pos`
- Element-counting asymptotic (`N_{G_{ab}}(x) = A x + O(x^{1/2})`): `abelianGroup_satisfiesAxiomA`
- Double Euler product: `semigroupZeta_abelianGroup_eq_tprod_riemannZeta`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29748

open Filter Finset
open scoped Asymptotics Topology

/-! ### Section 5, Example 1 (`sec:app`): Infinite Product Constant
$A_{G_{\mathrm{ab}}} = \prod_{r=2}^\infty \zeta(r)$ -/

section AbelianGroupConstant

/-- The Erdős–Szekeres / Knopfmacher constant
$A_{G_{\mathrm{ab}}} = \prod_{r=2}^\infty \zeta(r) \approx 2.29485\dots$ -/
noncomputable def abelianGroupConstant : ℝ :=
  ∏' r : {r : ℕ // 2 ≤ r}, (riemannZeta (r : ℂ)).re

/-- Unfolding characterization of `abelianGroupConstant`. -/
theorem abelianGroupConstant_def :
    abelianGroupConstant = ∏' r : {r : ℕ // 2 ≤ r}, (riemannZeta (r : ℂ)).re := by
  rw [abelianGroupConstant]

private lemma re_riemannZeta_nat_eq_tsum {r : ℕ} (hr : 2 ≤ r) :
    (riemannZeta (r : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ r := by
  have hr1 : 1 < r := by omega
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ r) :=
    (Complex.summable_ofReal.mpr (Real.summable_one_div_nat_pow.mpr hr1)).congr fun n ↦ by simp
  rw [zeta_nat_eq_tsum_of_gt_one hr1, Complex.re_tsum hsum]
  exact tsum_congr fun n ↦ by
    have hcast : (1 / (n : ℂ) ^ r) = (((1 / (n : ℝ) ^ r : ℝ)) : ℂ) := by simp
    rw [hcast, Complex.ofReal_re]

private lemma re_riemannZeta_nat_eq_one_add_tsum {r : ℕ} (hr : 2 ≤ r) :
    (riemannZeta (r : ℂ)).re = 1 + ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ r := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ r) := Real.summable_one_div_nat_pow.mpr (by omega)
  rw [re_riemannZeta_nat_eq_tsum hr, hsum.tsum_eq_zero_add,
    (summable_nat_add_iff 1).mpr hsum |>.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow (by omega : r ≠ 0), div_zero, zero_add, Nat.cast_one,
    one_pow, div_one, add_assoc]

private lemma one_lt_re_riemannZeta_nat {r : ℕ} (hr : 2 ≤ r) : 1 < (riemannZeta (r : ℂ)).re := by
  rw [re_riemannZeta_nat_eq_one_add_tsum hr]
  have hsum : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ r) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  linarith [hsum.tsum_pos (fun k ↦ by positivity) 0 (by positivity)]

private lemma re_riemannZeta_nat_sub_one_le {r : ℕ} (hr : 2 ≤ r) :
    (riemannZeta (r : ℂ)).re - 1 ≤ (1 / 2 : ℝ) ^ (r - 2) * ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
  rw [re_riemannZeta_nat_eq_one_add_tsum hr, add_sub_cancel_left]
  have hsum_r : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ r) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  have hsum_2 : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  rw [← tsum_mul_left]
  refine hsum_r.tsum_le_tsum (fun k ↦ ?_) (hsum_2.mul_left _)
  have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  have hpow : (2 : ℝ) ^ (r - 2) * ((k + 2 : ℕ) : ℝ) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) ^ r := by
    calc (2 : ℝ) ^ (r - 2) * ((k + 2 : ℕ) : ℝ) ^ 2
        ≤ ((k + 2 : ℕ) : ℝ) ^ (r - 2) * ((k + 2 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hk2 _) (sq_nonneg _)
      _ = ((k + 2 : ℕ) : ℝ) ^ (r - 2 + 2) := (pow_add _ _ _).symm
      _ = ((k + 2 : ℕ) : ℝ) ^ r := by congr 1; omega
  calc 1 / ((k + 2 : ℕ) : ℝ) ^ r
      ≤ 1 / ((2 : ℝ) ^ (r - 2) * ((k + 2 : ℕ) : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hpow
    _ = (1 / 2 : ℝ) ^ (r - 2) * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by rw [one_div_pow]; ring

private lemma summable_re_riemannZeta_sub_one :
    Summable fun r : {r : ℕ // 2 ≤ r} ↦ (riemannZeta (r : ℂ)).re - 1 := by
  let C : ℝ := ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ 2
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * C) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C
  let emb : {r : ℕ // 2 ≤ r} ↪ ℕ := ⟨fun r ↦ (r : ℕ) - 2, fun a b hab ↦ by
    dsimp only at hab; have ha := a.2; have hb := b.2; ext; omega⟩
  exact (hgeom.comp_injective emb.injective).of_nonneg_of_le
    (fun r ↦ by linarith [one_lt_re_riemannZeta_nat r.2])
    (fun r ↦ re_riemannZeta_nat_sub_one_le r.2)

/-- The infinite product defining `abelianGroupConstant` converges (`Multipliable`). -/
theorem multipliable_re_riemannZeta_ge_two :
    Multipliable fun r : {r : ℕ // 2 ≤ r} ↦ (riemannZeta (r : ℂ)).re := by
  have h1 : (fun r : {r : ℕ // 2 ≤ r} ↦ (riemannZeta (r : ℂ)).re) =
      fun r : {r : ℕ // 2 ≤ r} ↦ 1 + ((riemannZeta (r : ℂ)).re - 1) := by ext r; ring
  rw [h1]; exact Real.multipliable_one_add_of_summable summable_re_riemannZeta_sub_one

private lemma summable_log_re_riemannZeta_ge_two :
    Summable fun r : {r : ℕ // 2 ≤ r} ↦ Real.log (riemannZeta (r : ℂ)).re :=
  summable_re_riemannZeta_sub_one.of_nonneg_of_le
    (fun r ↦ Real.log_nonneg (one_lt_re_riemannZeta_nat r.2).le)
    (fun r ↦ Real.log_le_sub_one_of_pos (zero_lt_one.trans (one_lt_re_riemannZeta_nat r.2)))

/-- Positivity $A_{G_{\mathrm{ab}}} > 0$ of the infinite product constant. -/
theorem abelianGroupConstant_pos : 0 < abelianGroupConstant := by
  rw [abelianGroupConstant_def, ← Real.rexp_tsum_eq_tprod
    (fun r ↦ zero_lt_one.trans (one_lt_re_riemannZeta_nat r.2)) summable_log_re_riemannZeta_ge_two]
  exact Real.exp_pos _

end AbelianGroupConstant

/-! ### Erdős–Szekeres / Knopfmacher Axiom A for $G_{\mathrm{ab}}$ -/

section AxiomAProof

private abbrev TailPrimePower := Nat.Primes × {r : ℕ // 3 ≤ r}

private def tailNorm (f : TailPrimePower →₀ ℕ) : ℕ :=
  f.prod fun pr k ↦ ((pr.1 : ℕ) ^ (pr.2 : ℕ)) ^ k

private lemma one_le_tailNorm (f : TailPrimePower →₀ ℕ) : 1 ≤ tailNorm f := by
  rw [tailNorm, Finsupp.prod]
  exact Finset.one_le_prod fun pr _ ↦ Nat.one_le_pow _ _ (Nat.one_le_pow _ _ pr.1.2.pos)

private def primeFinsuppNat (f : Nat.Primes →₀ ℕ) : ℕ :=
  f.prod fun p k ↦ p.1 ^ k

private def primeFinsuppToPNat (f : Nat.Primes →₀ ℕ) : ℕ+ :=
  ⟨primeFinsuppNat f, by
    rw [primeFinsuppNat, Finsupp.prod]
    exact Finset.prod_pos fun p _ ↦ pow_pos p.2.pos _⟩

private lemma primeFinsuppToPNat_bijective : Function.Bijective primeFinsuppToPNat := by
  classical
  have hfac : ∀ (f : Nat.Primes →₀ ℕ) (p : Nat.Primes),
      (primeFinsuppNat f).factorization p.1 = f p := by
    intro f p
    induction f using Finsupp.induction with
    | zero =>
      have h1 : primeFinsuppNat 0 = 1 := by simp [primeFinsuppNat]
      simp [h1]
    | single_add a b g _ _ ih =>
      have hmul : primeFinsuppNat (Finsupp.single a b + g) = a.1 ^ b * primeFinsuppNat g := by
        simp only [primeFinsuppNat]
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun (q : Nat.Primes) (k : ℕ) ↦ (q : ℕ) ^ k)
            (pow_zero _)]
      have hne_g : primeFinsuppNat g ≠ 0 := Nat.ne_of_gt (primeFinsuppToPNat g).2
      rw [hmul, Nat.factorization_mul (pow_ne_zero b a.2.ne_zero) hne_g,
        Nat.factorization_pow, a.2.factorization, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply, Finsupp.add_apply, Finsupp.single_apply, ih]
      by_cases hpa : p = a
      · subst hpa; simp
      · have hne_val : p.1 ≠ a.1 := fun h ↦ hpa (Subtype.ext h)
        simp [Ne.symm hpa, Ne.symm hne_val]
  refine ⟨fun f₁ f₂ heq ↦ ?_, fun n ↦ ?_⟩
  · ext p
    have hval : primeFinsuppNat f₁ = primeFinsuppNat f₂ := congrArg PNat.val heq
    rw [← hfac f₁ p, ← hfac f₂ p, hval]
  · let supp : Finset Nat.Primes :=
      (n : ℕ).primeFactors.attach.image fun q ↦ ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
    let f : Nat.Primes →₀ ℕ :=
      Finsupp.onFinset supp (fun p ↦ (n : ℕ).factorization p.1) fun p hp ↦ by
        simp only [supp]
        refine Finset.mem_image.mpr ⟨⟨p.1, Nat.mem_primeFactors.mpr
          ⟨p.2, ?_, Nat.ne_of_gt n.2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
        exact (p.2.dvd_iff_one_le_factorization (Nat.ne_of_gt n.2)).mpr
          (Nat.one_le_iff_ne_zero.mpr hp)
    refine ⟨f, Subtype.ext ?_⟩
    change primeFinsuppNat f = (n : ℕ)
    rw [primeFinsuppNat, Finsupp.prod]
    have hprod : (∏ p ∈ f.support, p.1 ^ f p) =
        ∏ q ∈ (n : ℕ).primeFactors, q ^ (n : ℕ).factorization q := by
      refine Finset.prod_bij (fun p _ ↦ p.1) ?_ ?_ ?_ fun p _ ↦ ?_
      · intro p hp
        have hne : (n : ℕ).factorization p.1 ≠ 0 := by
          simpa [f] using Finsupp.mem_support_iff.mp hp
        exact Nat.mem_primeFactors.mpr
          ⟨p.2, (p.2.dvd_iff_one_le_factorization (Nat.ne_of_gt n.2)).mpr
            (Nat.one_le_iff_ne_zero.mpr hne), Nat.ne_of_gt n.2⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext h
      · intro q hq
        let q' : Nat.Primes := ⟨q, Nat.prime_of_mem_primeFactors hq⟩
        have hq_ne : (n : ℕ).factorization q ≠ 0 :=
          Nat.ne_of_gt ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
            (Nat.ne_of_gt n.2) (Nat.dvd_of_mem_primeFactors hq))
        refine ⟨q', Finsupp.mem_support_iff.mpr ?_, rfl⟩
        simpa [f] using hq_ne
      · simp [f]
    rw [hprod]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt n.2)

private def tailPair (pr : TailPrimePower) : Nat.Primes × ℕ+ :=
  (pr.1, ⟨pr.2.1, by have := pr.2.2; omega⟩)

private lemma tailPair_injective : Function.Injective tailPair := by
  intro a b h
  exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (congrArg PNat.val (Prod.mk.inj h).2))

private lemma pairOne_injective : Function.Injective (fun p : Nat.Primes ↦ (p, (1 : ℕ+))) :=
  fun _ _ h ↦ (Prod.mk.inj h).1

private lemma pairTwo_injective : Function.Injective (fun p : Nat.Primes ↦ (p, (2 : ℕ+))) :=
  fun _ _ h ↦ (Prod.mk.inj h).1

private lemma mapDomain_apply_injective {α β : Type*} {g : α → β}
    (hg : Function.Injective g) (f : α →₀ ℕ) (a : α) :
    (f.mapDomain g) (g a) = f a := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hg.ne hba]
  · intro _; simp

private lemma mapDomain_apply_eq_zero_of_not_mem_range {α β : Type*} (g : α → β)
    (f : α →₀ ℕ) (b : β) (hb : ∀ a, g a ≠ b) :
    (f.mapDomain g) b = 0 := by
  classical
  by_contra hne
  obtain ⟨a, _, hab⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
  exact hb a hab

private noncomputable def splitAbelianEquiv :
    FiniteAbelianGroupClass ≃ ℕ+ × ℕ+ × (TailPrimePower →₀ ℕ) where
  toFun F :=
    (primeFinsuppToPNat (F.exponents.comapDomain (fun p : Nat.Primes ↦ (p, (1 : ℕ+)))
        pairOne_injective.injOn),
     primeFinsuppToPNat (F.exponents.comapDomain (fun p : Nat.Primes ↦ (p, (2 : ℕ+)))
        pairTwo_injective.injOn),
     F.exponents.comapDomain tailPair tailPair_injective.injOn)
  invFun triple :=
    let f₁ := (Equiv.ofBijective primeFinsuppToPNat primeFinsuppToPNat_bijective).symm triple.1
    let f₂ := (Equiv.ofBijective primeFinsuppToPNat primeFinsuppToPNat_bijective).symm triple.2.1
    FiniteAbelianGroupClass.mk
      (f₁.mapDomain (fun p ↦ (p, (1 : ℕ+))) +
       f₂.mapDomain (fun p ↦ (p, (2 : ℕ+))) +
       triple.2.2.mapDomain tailPair)
  left_inv F := by
    classical
    ext ⟨p, r⟩
    simp only [Finsupp.add_apply, Equiv.ofBijective_symm_apply_apply]
    have h1 : (F.exponents.comapDomain (fun q : Nat.Primes ↦ (q, (1 : ℕ+)))
        pairOne_injective.injOn).mapDomain (fun q ↦ (q, (1 : ℕ+))) (p, r) =
        if (r : ℕ) = 1 then F.exponents (p, r) else 0 := by
      by_cases hr1 : (r : ℕ) = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h)]
        have hr_eq : r = 1 := PNat.eq hr1
        subst hr_eq
        rw [mapDomain_apply_injective pairOne_injective _ p, Finsupp.comapDomain_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr1)]
        exact mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun q hq ↦
          hr1 (congrArg PNat.val (Prod.mk.inj hq).2).symm
    have h2 : (F.exponents.comapDomain (fun q : Nat.Primes ↦ (q, (2 : ℕ+)))
        pairTwo_injective.injOn).mapDomain (fun q ↦ (q, (2 : ℕ+))) (p, r) =
        if (r : ℕ) = 2 then F.exponents (p, r) else 0 := by
      by_cases hr2 : (r : ℕ) = 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h)]
        have hr_eq : r = 2 := PNat.eq hr2
        subst hr_eq
        rw [mapDomain_apply_injective pairTwo_injective _ p, Finsupp.comapDomain_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr2)]
        exact mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun q hq ↦
          hr2 (congrArg PNat.val (Prod.mk.inj hq).2).symm
    have h3 : (F.exponents.comapDomain tailPair tailPair_injective.injOn).mapDomain
        tailPair (p, r) = if 3 ≤ (r : ℕ) then F.exponents (p, r) else 0 := by
      by_cases hr3 : 3 ≤ (r : ℕ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr3 h)]
        let q : TailPrimePower := (p, ⟨(r : ℕ), hr3⟩)
        have heq_pair : (p, r) = tailPair q := Prod.ext rfl (Subtype.ext rfl)
        rw [heq_pair, mapDomain_apply_injective tailPair_injective _ q, Finsupp.comapDomain_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr3)]
        exact mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun pr hpr ↦ by
          have hval : pr.2.1 = r.1 := congrArg PNat.val (Prod.mk.inj hpr).2
          have hge : 3 ≤ r.1 := hval ▸ pr.2.2
          exact hr3 hge
    rw [h1, h2, h3]
    rcases r with ⟨_ | _ | _ | r, hr⟩
    · exact absurd hr (Nat.lt_irrefl 0)
    · simp
    · simp
    · simp only [PNat.mk_coe]
      have h2' : r + 3 ≠ 2 := by omega
      have h3' : 3 ≤ r + 3 := by omega
      simp [h2', h3']
  right_inv triple := by
    classical
    rcases triple with ⟨u, v, f₃⟩
    set e := Equiv.ofBijective primeFinsuppToPNat primeFinsuppToPNat_bijective
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply e.symm.injective
      change e.symm (e _) = e.symm u
      rw [e.symm_apply_apply]
      ext p
      rw [Finsupp.comapDomain_apply, Finsupp.add_apply, Finsupp.add_apply,
        mapDomain_apply_injective pairOne_injective _ p]
      have hz2 : ((e.symm v).mapDomain (fun q : Nat.Primes ↦ (q, (2 : ℕ+)))) (p, (1 : ℕ+)) = 0 :=
        mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun q hq ↦ by simp at hq
      have hz3 : (f₃.mapDomain tailPair) (p, (1 : ℕ+)) = 0 :=
        mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun pr hpr ↦ by
          have hval : pr.2.1 = 1 := congrArg PNat.val (Prod.mk.inj hpr).2
          have := pr.2.2; omega
      rw [hz2, hz3, add_zero, add_zero]
    · apply e.symm.injective
      change e.symm (e _) = e.symm v
      rw [e.symm_apply_apply]
      ext p
      rw [Finsupp.comapDomain_apply, Finsupp.add_apply, Finsupp.add_apply,
        mapDomain_apply_injective pairTwo_injective _ p]
      have hz1 : ((e.symm u).mapDomain (fun q : Nat.Primes ↦ (q, (1 : ℕ+)))) (p, (2 : ℕ+)) = 0 :=
        mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun q hq ↦ by simp at hq
      have hz3 : (f₃.mapDomain tailPair) (p, (2 : ℕ+)) = 0 :=
        mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun pr hpr ↦ by
          have hval : pr.2.1 = 2 := congrArg PNat.val (Prod.mk.inj hpr).2
          have := pr.2.2; omega
      rw [hz1, hz3, zero_add, add_zero]
    · ext pr
      change (Finsupp.mapDomain (fun q ↦ (q, (1 : ℕ+))) (e.symm u) +
          Finsupp.mapDomain (fun q ↦ (q, (2 : ℕ+))) (e.symm v) +
          Finsupp.mapDomain tailPair f₃) (tailPair pr) = f₃ pr
      rw [Finsupp.add_apply, Finsupp.add_apply, mapDomain_apply_injective tailPair_injective _ pr]
      have hz1 : ((e.symm u).mapDomain (fun q : Nat.Primes ↦ (q, (1 : ℕ+)))) (tailPair pr) = 0 :=
        mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun q hq ↦ by
          have hval : (1 : ℕ) = pr.2.1 := congrArg PNat.val (Prod.mk.inj hq).2
          have := pr.2.2; omega
      have hz2 : ((e.symm v).mapDomain (fun q : Nat.Primes ↦ (q, (2 : ℕ+)))) (tailPair pr) = 0 :=
        mapDomain_apply_eq_zero_of_not_mem_range _ _ _ fun q hq ↦ by
          have hval : (2 : ℕ) = pr.2.1 := congrArg PNat.val (Prod.mk.inj hq).2
          have := pr.2.2; omega
      rw [hz1, hz2, zero_add, zero_add]

private lemma splitAbelianEquiv_natNorm (F : FiniteAbelianGroupClass) :
    F.natNorm =
      ((splitAbelianEquiv F).1 : ℕ) * ((splitAbelianEquiv F).2.1 : ℕ) ^ 2 *
        tailNorm (splitAbelianEquiv F).2.2 := by
  classical
  have hF : F = splitAbelianEquiv.symm (splitAbelianEquiv F) :=
    (splitAbelianEquiv.symm_apply_apply F).symm
  set u := (splitAbelianEquiv F).1
  set v := (splitAbelianEquiv F).2.1
  set f₃ := (splitAbelianEquiv F).2.2
  set e := Equiv.ofBijective primeFinsuppToPNat primeFinsuppToPNat_bijective
  have hnorm_map1 : (⟨(e.symm u).mapDomain (fun p : Nat.Primes ↦ (p, (1 : ℕ+)))⟩ :
      FiniteAbelianGroupClass).natNorm = (u : ℕ) := by
    rw [FiniteAbelianGroupClass.natNorm_def, Finsupp.prod_mapDomain_index_inj pairOne_injective]
    have hu : (e (e.symm u) : ℕ) = (u : ℕ) := congrArg PNat.val (e.apply_symm_apply u)
    rw [← hu]
    dsimp only [e, Equiv.ofBijective_apply, primeFinsuppToPNat, primeFinsuppNat]
    refine Finset.prod_congr rfl fun p _ ↦ by simp
  have hnorm_map2 : (⟨(e.symm v).mapDomain (fun p : Nat.Primes ↦ (p, (2 : ℕ+)))⟩ :
      FiniteAbelianGroupClass).natNorm = (v : ℕ) ^ 2 := by
    rw [FiniteAbelianGroupClass.natNorm_def, Finsupp.prod_mapDomain_index_inj pairTwo_injective]
    have hv : (e (e.symm v) : ℕ) = (v : ℕ) := congrArg PNat.val (e.apply_symm_apply v)
    rw [← hv]
    dsimp only [e, Equiv.ofBijective_apply, primeFinsuppToPNat, primeFinsuppNat, Finsupp.prod]
    have hsq : ∀ s : Finset Nat.Primes,
        ∏ p ∈ s, (p.1 ^ 2) ^ (e.symm v) p = (∏ p ∈ s, p.1 ^ (e.symm v) p) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_pow]; ring
    exact hsq (e.symm v).support
  have hnorm_map3 : (⟨f₃.mapDomain tailPair⟩ : FiniteAbelianGroupClass).natNorm = tailNorm f₃ := by
    rw [FiniteAbelianGroupClass.natNorm_def, tailNorm,
      Finsupp.prod_mapDomain_index_inj tailPair_injective]
    rfl
  have hnorm_sum :
      (FiniteAbelianGroupClass.mk
        ((e.symm u).mapDomain (fun p : Nat.Primes ↦ (p, (1 : ℕ+))) +
         (e.symm v).mapDomain (fun p : Nat.Primes ↦ (p, (2 : ℕ+))) +
         f₃.mapDomain tailPair)).natNorm =
        (⟨(e.symm u).mapDomain (fun p : Nat.Primes ↦ (p, (1 : ℕ+)))⟩ :
          FiniteAbelianGroupClass).natNorm *
        (⟨(e.symm v).mapDomain (fun p : Nat.Primes ↦ (p, (2 : ℕ+)))⟩ :
          FiniteAbelianGroupClass).natNorm *
        (⟨f₃.mapDomain tailPair⟩ : FiniteAbelianGroupClass).natNorm := by
    simp only [FiniteAbelianGroupClass.natNorm_def]
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  conv_lhs => rw [hF]
  exact hnorm_sum.trans (by rw [hnorm_map1, hnorm_map2, hnorm_map3])

/-- Counting function $S_2(y) = \#\{(u, v) \in \mathbb{N}_+^2 : u v^2 \le y\} =
$\sum_{1 \le v \le \sqrt{y}} \lfloor y / v^2 \rfloor$. -/
private noncomputable def sqFreeConvCount (y : ℝ) : ℕ :=
  ∑ v ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, ⌊y / ((v : ℝ) ^ 2)⌋₊

private lemma sqFreeConvCount_eq_zero_of_lt_one {y : ℝ} (hy : y < 1) :
    sqFreeConvCount y = 0 := by
  by_cases hy0 : y < 0
  · have hsqrt : Real.sqrt y = 0 := Real.sqrt_eq_zero_of_nonpos hy0.le
    simp [sqFreeConvCount, hsqrt]
  · push Not at hy0
    have hsqrt_lt : Real.sqrt y < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    have hfl : ⌊Real.sqrt y⌋₊ = 0 := Nat.floor_eq_zero.mpr hsqrt_lt
    simp [sqFreeConvCount, hfl]

private lemma inv_sq_step_le {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    1 / ((k + (M + 1) : ℕ) : ℝ) ^ 2 ≤
      1 / ((M + k : ℕ) : ℝ) - 1 / ((M + (k + 1) : ℕ) : ℝ) := by
  have hpos1 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq1 : ((k + (M + 1) : ℕ) : ℝ) = ((M + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have heq2 : ((M + (k + 1) : ℕ) : ℝ) = ((M + k : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [heq1, heq2, div_sub_div _ _ hpos1.ne' (by linarith), one_mul, mul_one,
    add_sub_cancel_left]
  exact one_div_le_one_div_of_le (mul_pos hpos1 (by linarith)) (by nlinarith)

private lemma abs_sqFreeConvCount_sub_zeta_two_mul_le {y : ℝ} (hy : 0 ≤ y) :
    |(sqFreeConvCount y : ℝ) - (riemannZeta (2 : ℂ)).re * y| ≤ 3 * Real.sqrt y := by
  have hzeta2 : (riemannZeta (2 : ℂ)).re = ∑' v : ℕ, 1 / (v : ℝ) ^ 2 :=
    re_riemannZeta_nat_eq_tsum le_rfl
  by_cases hy1 : y < 1
  · rw [sqFreeConvCount_eq_zero_of_lt_one hy1, Nat.cast_zero, zero_sub, abs_neg]
    have hzeta_le : (riemannZeta (2 : ℂ)).re ≤ 2 := by
      rw [hzeta2]
      have hsplit := (Real.summable_one_div_nat_pow.mpr one_lt_two).sum_add_tsum_nat_add 2
      have hfin : ∑ v ∈ Finset.range 2, 1 / (v : ℝ) ^ 2 = 1 := by simp [Finset.sum_range_succ]
      have htail2 : (∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 1 := by
        refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
        calc ∑ k ∈ Finset.range K, 1 / ((k + 2 : ℕ) : ℝ) ^ 2
            ≤ ∑ k ∈ Finset.range K,
                (1 / ((1 + k : ℕ) : ℝ) - 1 / ((1 + (k + 1) : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun k _ ↦ inv_sq_step_le le_rfl k
          _ = 1 / ((1 + 0 : ℕ) : ℝ) - 1 / ((1 + K : ℕ) : ℝ) :=
              Finset.sum_range_sub' (fun k ↦ 1 / ((1 + k : ℕ) : ℝ)) K
          _ ≤ 1 := by
              have h0 : (0 : ℝ) ≤ 1 / ((1 + K : ℕ) : ℝ) := by positivity
              norm_num; linarith
      linarith
    have hy_le_sqrt : y ≤ Real.sqrt y := by
      nlinarith [Real.mul_self_sqrt hy, Real.sqrt_le_one.mpr hy1.le, Real.sqrt_nonneg y]
    have hprod_nonneg : 0 ≤ (riemannZeta (2 : ℂ)).re * y :=
      mul_nonneg (zero_lt_one.trans (one_lt_re_riemannZeta_nat le_rfl)).le hy
    rw [abs_of_nonneg hprod_nonneg]
    nlinarith [Real.sqrt_nonneg y]
  · push Not at hy1
    set M : ℕ := ⌊Real.sqrt y⌋₊
    have hsqrt1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy1
    have hM1 : 1 ≤ M := Nat.floor_pos.mpr hsqrt1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hsqrt_le : Real.sqrt y ≤ 2 * (M : ℝ) := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
      linarith [Nat.lt_floor_add_one (Real.sqrt y)]
    set S_fin : ℝ := ∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ) ^ 2
    have herr1 : |(sqFreeConvCount y : ℝ) - y * S_fin| ≤ Real.sqrt y := by
      have hdiff : y * S_fin - (sqFreeConvCount y : ℝ) =
          ∑ v ∈ Finset.Icc 1 M, (y / (v : ℝ) ^ 2 - (⌊y / (v : ℝ) ^ 2⌋₊ : ℝ)) := by
        simp only [sqFreeConvCount, S_fin, M, Nat.cast_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      have hnonneg : 0 ≤ y * S_fin - (sqFreeConvCount y : ℝ) := by
        rw [hdiff]
        exact Finset.sum_nonneg fun v _ ↦ by
          linarith [Nat.floor_le (div_nonneg hy (sq_nonneg (v : ℝ)))]
      have hle_M : y * S_fin - (sqFreeConvCount y : ℝ) ≤ (M : ℝ) := by
        rw [hdiff]
        calc ∑ v ∈ Finset.Icc 1 M, (y / (v : ℝ) ^ 2 - (⌊y / (v : ℝ) ^ 2⌋₊ : ℝ))
            ≤ ∑ _v ∈ Finset.Icc 1 M, (1 : ℝ) :=
              Finset.sum_le_sum fun v _ ↦ by linarith [Nat.lt_floor_add_one (y / (v : ℝ) ^ 2)]
          _ = (M : ℝ) := by simp
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      exact hle_M.trans (Nat.floor_le (Real.sqrt_nonneg y))
    have htail : 0 ≤ (riemannZeta (2 : ℂ)).re - S_fin ∧
        (riemannZeta (2 : ℂ)).re - S_fin ≤ 1 / (M : ℝ) := by
      have hsplit := (Real.summable_one_div_nat_pow.mpr one_lt_two).sum_add_tsum_nat_add (M + 1)
      rw [← hzeta2] at hsplit
      have hrange : ∑ v ∈ Finset.range (M + 1), 1 / (v : ℝ) ^ 2 = S_fin := by
        rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le M),
          Finset.sum_insert (by simp)]
        simp [S_fin]
      have heq_tail : (riemannZeta (2 : ℂ)).re - S_fin =
          ∑' k : ℕ, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by linarith [hsplit, hrange]
      rw [heq_tail]
      refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
      refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
      calc ∑ k ∈ Finset.range K, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.range K,
              (1 / ((M + k : ℕ) : ℝ) - 1 / ((M + (k + 1) : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ inv_sq_step_le hM1 k
        _ = 1 / ((M + 0 : ℕ) : ℝ) - 1 / ((M + K : ℕ) : ℝ) :=
            Finset.sum_range_sub' (fun k ↦ 1 / ((M + k : ℕ) : ℝ)) K
        _ ≤ 1 / (M : ℝ) := by
            have hpos : (0 : ℝ) ≤ 1 / ((M + K : ℕ) : ℝ) := by positivity
            simp only [Nat.add_zero]; linarith
    have herr2 : |y * S_fin - (riemannZeta (2 : ℂ)).re * y| ≤ 2 * Real.sqrt y := by
      have hrew : y * S_fin - (riemannZeta (2 : ℂ)).re * y =
          -(y * ((riemannZeta (2 : ℂ)).re - S_fin)) := by ring
      rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg hy htail.1)]
      calc y * ((riemannZeta (2 : ℂ)).re - S_fin)
          ≤ y * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left htail.2 hy
        _ = y / (M : ℝ) := by ring
        _ ≤ 2 * Real.sqrt y := by
            rw [div_le_iff₀ hM_pos]
            have hsq : y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy).symm
            nlinarith [Real.sqrt_nonneg y]
    have hsplit : (sqFreeConvCount y : ℝ) - (riemannZeta (2 : ℂ)).re * y =
        ((sqFreeConvCount y : ℝ) - y * S_fin) + (y * S_fin - (riemannZeta (2 : ℂ)).re * y) := by
      ring
    rw [hsplit]
    have habs := abs_add_le ((sqFreeConvCount y : ℝ) - y * S_fin)
      (y * S_fin - (riemannZeta (2 : ℂ)).re * y)
    linarith

private noncomputable def tailFinset (x : ℝ) : Finset (TailPrimePower →₀ ℕ) :=
  (abelianGroupArithmeticSemigroup.elemFinset x).image fun F ↦ (splitAbelianEquiv F).2.2

private lemma mem_tailFinset {x : ℝ} {f₃ : TailPrimePower →₀ ℕ} :
    f₃ ∈ tailFinset x ↔ (tailNorm f₃ : ℝ) ≤ x := by
  simp only [tailFinset, Finset.mem_image, abelianGroupArithmeticSemigroup.mem_elemFinset,
    abelianGroupArithmeticSemigroup_norm]
  refine ⟨?_, fun hf₃ ↦ ?_⟩
  · rintro ⟨F, hFx, rfl⟩
    have hdiv : tailNorm (splitAbelianEquiv F).2.2 ≤ F.natNorm := by
      rw [splitAbelianEquiv_natNorm F]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (splitAbelianEquiv F).1.2
        (pow_pos (splitAbelianEquiv F).2.1.2 2))
    exact (Nat.cast_le.mpr hdiv).trans hFx
  · refine ⟨splitAbelianEquiv.symm (1, 1, f₃), ?_, ?_⟩
    · have hnorm : (splitAbelianEquiv.symm (1, 1, f₃)).natNorm = tailNorm f₃ := by
        have h := splitAbelianEquiv_natNorm (splitAbelianEquiv.symm (1, 1, f₃))
        simpa using h
      rwa [hnorm]
    · simp

private lemma elemCount_abelianGroup_eq_sum_sqFreeConvCount {x : ℝ} (hx : 0 ≤ x) :
    abelianGroupArithmeticSemigroup.elemCount x =
      ∑ f₃ ∈ tailFinset x, sqFreeConvCount (x / (tailNorm f₃ : ℝ)) := by
  classical
  rw [abelianGroupArithmeticSemigroup.elemCount_def,
    ← Finset.card_image_of_injective _ splitAbelianEquiv.injective]
  have hcard_fiber : ∀ f₃ ∈ tailFinset x,
      ((abelianGroupArithmeticSemigroup.elemFinset x).image splitAbelianEquiv |>.filter
        fun triple ↦ triple.2.2 = f₃).card = sqFreeConvCount (x / (tailNorm f₃ : ℝ)) := by
    intro f₃ hf₃
    have hk_pos : (0 : ℝ) < (tailNorm f₃ : ℝ) := Nat.cast_pos.mpr (one_le_tailNorm f₃)
    rw [sqFreeConvCount, Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := fun triple : ℕ+ × ℕ+ × (TailPrimePower →₀ ℕ) ↦
        (triple.2.1 : ℕ)) (t := Finset.Icc 1 ⌊Real.sqrt (x / (tailNorm f₃ : ℝ))⌋₊)]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hcard_rhs : (Finset.Icc 1 ⌊x / (tailNorm f₃ : ℝ) / (v : ℝ) ^ 2⌋₊).card =
          ⌊x / (tailNorm f₃ : ℝ) / (v : ℝ) ^ 2⌋₊ := by
        simp
      rw [← Finset.card_eq_sum_ones, ← hcard_rhs]
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      let v' : ℕ+ := ⟨v, hv1⟩
      refine Finset.card_bij (fun triple _ ↦ (triple.1 : ℕ)) ?_ ?_ ?_
      · intro triple hmem
        simp only [Finset.mem_filter, Finset.mem_image,
          abelianGroupArithmeticSemigroup.mem_elemFinset,
          abelianGroupArithmeticSemigroup_norm] at hmem
        obtain ⟨⟨⟨F, hFx, hFeq⟩, hf₃_eq⟩, hv_eq⟩ := hmem
        rw [splitAbelianEquiv_natNorm F, hFeq, hf₃_eq, hv_eq] at hFx
        push_cast at hFx
        refine Finset.mem_Icc.mpr ⟨triple.1.2, ?_⟩
        rw [Nat.le_floor_iff (div_nonneg (div_nonneg hx hk_pos.le) (sq_nonneg _)),
          le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hv1)), le_div_iff₀ hk_pos]
        exact hFx
      · intro t₁ hmem₁ t₂ hmem₂ hu_eq
        simp only [Finset.mem_filter] at hmem₁ hmem₂
        obtain ⟨⟨_, hf₃_1⟩, hv_1⟩ := hmem₁
        obtain ⟨⟨_, hf₃_2⟩, hv_2⟩ := hmem₂
        exact Prod.ext (PNat.eq hu_eq)
          (Prod.ext (PNat.eq (hv_1.trans hv_2.symm)) (hf₃_1.trans hf₃_2.symm))
      · intro u hu
        have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
        let u' : ℕ+ := ⟨u, hu1⟩
        refine ⟨(u', v', f₃), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_image,
          abelianGroupArithmeticSemigroup.mem_elemFinset,
          abelianGroupArithmeticSemigroup_norm, and_true]
        have hnorm : ((splitAbelianEquiv.symm (u', v', f₃)).natNorm : ℝ) ≤ x := by
          have hn := splitAbelianEquiv_natNorm (splitAbelianEquiv.symm (u', v', f₃))
          simp only [splitAbelianEquiv.apply_symm_apply] at hn
          have hu' : (u' : ℕ) = u := rfl
          have hv' : (v' : ℕ) = v := rfl
          rw [hu', hv'] at hn
          rw [hn]; push_cast
          have hle := (Nat.le_floor_iff (div_nonneg (div_nonneg hx hk_pos.le)
            (sq_nonneg _))).mp (Finset.mem_Icc.mp hu).2
          rw [le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hv1)), le_div_iff₀ hk_pos] at hle
          linarith
        refine ⟨⟨splitAbelianEquiv.symm (u', v', f₃), hnorm,
          splitAbelianEquiv.apply_symm_apply _⟩, rfl⟩
    · intro triple hmem
      simp only [Finset.mem_filter, Finset.mem_image,
        abelianGroupArithmeticSemigroup.mem_elemFinset,
        abelianGroupArithmeticSemigroup_norm] at hmem
      obtain ⟨⟨F, hFx, hFeq⟩, hf₃_eq⟩ := hmem
      rw [splitAbelianEquiv_natNorm F, hFeq, hf₃_eq] at hFx
      push_cast at hFx
      refine Finset.mem_Icc.mpr ⟨triple.2.1.2, Nat.le_floor ?_⟩
      rw [Real.le_sqrt (Nat.cast_nonneg _) (div_nonneg hx hk_pos.le), le_div_iff₀ hk_pos]
      have hu1 : (1 : ℝ) ≤ (triple.1 : ℕ) := Nat.one_le_cast.mpr triple.1.2
      nlinarith [sq_nonneg ((triple.2.1 : ℕ) : ℝ)]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun triple : ℕ+ × ℕ+ × (TailPrimePower →₀ ℕ) ↦ triple.2.2)
    (s := (abelianGroupArithmeticSemigroup.elemFinset x).image splitAbelianEquiv)
    (t := tailFinset x) (fun triple hmem ↦ by
      obtain ⟨F, hFx, rfl⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image_of_mem _ hFx)
  rw [hpart]
  exact Finset.sum_congr rfl hcard_fiber

private lemma finsupp_geom_hasSum_of_finset {ι : Type*} (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i < 1) (s : Finset ι) :
    HasSum (fun f : {f : ι →₀ ℕ // f.support ⊆ s} ↦ f.1.prod fun i k ↦ w i ^ k)
      (∏ i ∈ s, (1 - w i)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← Finsupp.prod_zero_index (h := fun i k ↦ w i ^ k)]
    refine hasSum_single (⟨0, by simp⟩ : {f : ι →₀ ℕ // f.support ⊆ ∅})
      fun f hf ↦ False.elim (hf ?_)
    exact Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp f.2))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    let e : (ℕ × {f : ι →₀ ℕ // f.support ⊆ s}) ≃ {f : ι →₀ ℕ // f.support ⊆ insert a s} :=
      { toFun := fun ⟨k, f⟩ ↦ ⟨Finsupp.single a k + f.1, fun i hi ↦ by
          rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
          · rw [Finset.eq_of_mem_singleton (Finsupp.support_single_subset h1)]
            exact Finset.mem_insert_self a s
          · exact Finset.mem_insert_of_mem (f.2 h2)⟩
        invFun := fun f ↦ (f.1 a, ⟨f.1.erase a, fun i hi ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hi
          split_ifs at hi with hia
          · exact absurd rfl hi
          · exact Finset.mem_of_mem_insert_of_ne (f.2 (Finsupp.mem_support_iff.mpr hi)) hia⟩)
        left_inv := fun ⟨k, f⟩ ↦ Prod.ext (by
          have hfa : f.1 a = 0 := Finsupp.notMem_support_iff.mp fun h ↦ ha (f.2 h)
          simp [hfa]) (Subtype.ext (by
          ext i; by_cases hia : i = a
          · subst hia; simp [Finsupp.notMem_support_iff.mp fun h ↦ ha (f.2 h)]
          · simp [hia]))
        right_inv := fun f ↦ by
          ext i; by_cases hia : i = a
          · subst hia; simp
          · simp [hia] }
    rw [← e.hasSum_iff]
    have hgeom : HasSum (fun k : ℕ ↦ w a ^ k) (1 - w a)⁻¹ :=
      hasSum_geometric_of_lt_one (hw0 a) (hw1 a)
    have hprod_fn : ∀ p : ℕ × {f : ι →₀ ℕ // f.support ⊆ s},
        (e p).1.prod (fun i k ↦ w i ^ k) = (w a ^ p.1) * (p.2.1.prod fun i k ↦ w i ^ k) := by
      rintro ⟨k, f⟩
      change (Finsupp.single a k + f.1).prod (fun i m ↦ w i ^ m) = _
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; simp
    simp_rw [Function.comp_def, hprod_fn]
    exact hgeom.mul ih (Summable.mul_of_nonneg hgeom.summable ih.summable
      (fun _ ↦ pow_nonneg (hw0 a) _) (fun _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _))

private lemma summable_and_tsum_finsupp_prod {ι : Type*} (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) {q : ℝ} (hq : q < 1) (hwq : ∀ i, w i ≤ q) (hw_sum : Summable w) :
    Summable (fun f : ι →₀ ℕ ↦ f.prod fun i k ↦ w i ^ k) ∧
      (∑' f : ι →₀ ℕ, f.prod fun i k ↦ w i ^ k) = ∏' i : ι, (1 - w i)⁻¹ := by
  classical
  have hw1 : ∀ i, w i < 1 := fun i ↦ (hwq i).trans_lt hq
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hinv_ge1 : ∀ i, 1 ≤ (1 - w i)⁻¹ := fun i ↦
    (one_le_inv₀ (sub_pos.mpr (hw1 i))).mpr (sub_le_self 1 (hw0 i))
  have hinv_le_exp : ∀ i, (1 - w i)⁻¹ ≤ Real.exp (w i / (1 - q)) := fun i ↦ by
    have hwi1 : 0 < 1 - w i := sub_pos.mpr (hw1 i)
    calc (1 - w i)⁻¹ = 1 + w i / (1 - w i) := by field_simp [hwi1.ne']; ring
      _ ≤ 1 + w i / (1 - q) :=
          add_le_add_right (div_le_div_of_nonneg_left (hw0 i) h1q (sub_le_sub_left (hwq i) 1)) 1
      _ ≤ Real.exp (w i / (1 - q)) := by linarith [Real.add_one_le_exp (w i / (1 - q))]
  have hprod_le : ∀ s : Finset ι,
      ∏ i ∈ s, (1 - w i)⁻¹ ≤ ∏ i ∈ s, Real.exp (w i / (1 - q)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hinv_le_exp a) ih
        (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (hinv_ge1 i)) (Real.exp_nonneg _)
  have hfin_bound : ∀ s : Finset ι,
      ∏ i ∈ s, (1 - w i)⁻¹ ≤ Real.exp ((∑' i, w i) / (1 - q)) := fun s ↦ by
    calc ∏ i ∈ s, (1 - w i)⁻¹ ≤ ∏ i ∈ s, Real.exp (w i / (1 - q)) := hprod_le s
      _ = Real.exp (∑ i ∈ s, w i / (1 - q)) := (Real.exp_sum s _).symm
      _ ≤ Real.exp ((∑' i, w i) / (1 - q)) := by
          apply Real.exp_le_exp.mpr; rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right (hw_sum.sum_le_tsum s fun i _ ↦ hw0 i) h1q.le
  have hfin_set_bound : ∀ T : Finset (ι →₀ ℕ),
      (∑ f ∈ T, f.prod (fun i k ↦ w i ^ k)) ≤
        ∏ i ∈ T.biUnion Finsupp.support, (1 - w i)⁻¹ := fun T ↦ by
    let s : Finset ι := T.biUnion Finsupp.support
    let embT : {f : ι →₀ ℕ // f ∈ T} ↪ {f : ι →₀ ℕ // f.support ⊆ s} :=
      ⟨fun f ↦ ⟨f.1, Finset.subset_biUnion_of_mem Finsupp.support f.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let T' : Finset {f : ι →₀ ℕ // f.support ⊆ s} := T.attach.map embT
    have hsum_eq :
        ∑ f ∈ T, f.prod (fun i k ↦ w i ^ k) = ∑ f ∈ T', f.1.prod (fun i k ↦ w i ^ k) := by
      rw [Finset.sum_map]; exact (Finset.sum_attach T (fun f ↦ f.prod (fun i k ↦ w i ^ k))).symm
    rw [hsum_eq]
    have hhs := finsupp_geom_hasSum_of_finset w hw0 hw1 s
    exact hhs.tsum_eq ▸ hhs.summable.sum_le_tsum T' fun f _ ↦
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _
  have hsum_f : Summable (fun f : ι →₀ ℕ ↦ f.prod fun i k ↦ w i ^ k) :=
    summable_of_sum_le (c := Real.exp ((∑' i, w i) / (1 - q)))
      (fun f ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _)
      fun T ↦ (hfin_set_bound T).trans (hfin_bound _)
  have hlog_sum : Summable (fun i : ι ↦ Real.log (1 - w i)⁻¹) := by
    refine (hw_sum.div_const (1 - q)).of_nonneg_of_le
      (fun i ↦ Real.log_nonneg (hinv_ge1 i)) (fun i ↦ ?_)
    have hwi1 : 0 < 1 - w i := sub_pos.mpr (hw1 i)
    have hle := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hinv_ge1 i))
    have hsub : (1 - w i)⁻¹ - 1 ≤ w i / (1 - q) := by
      have : (1 - w i)⁻¹ - 1 = w i / (1 - w i) := by field_simp [hwi1.ne']; ring
      rw [this]; exact div_le_div_of_nonneg_left (hw0 i) h1q (sub_le_sub_left (hwq i) 1)
    linarith
  have hmult : Multipliable (fun i : ι ↦ (1 - w i)⁻¹) :=
    Real.multipliable_of_summable_log (fun i ↦ zero_lt_one.trans_le (hinv_ge1 i)) hlog_sum
  refine ⟨hsum_f, le_antisymm ?_ ?_⟩
  · refine Real.tsum_le_of_sum_le (fun f ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _)
      fun T ↦ ?_
    let s : Finset ι := T.biUnion Finsupp.support
    calc ∑ f ∈ T, f.prod (fun i k ↦ w i ^ k) ≤ ∏ i ∈ s, (1 - w i)⁻¹ := hfin_set_bound T
      _ ≤ ∏' i : ι, (1 - w i)⁻¹ := by
          rw [← Real.rexp_tsum_eq_tprod (fun i ↦ zero_lt_one.trans_le (hinv_ge1 i)) hlog_sum,
            ← Real.exp_log (Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (hinv_ge1 i)),
            Real.log_prod (fun i _ ↦ (zero_lt_one.trans_le (hinv_ge1 i)).ne')]
          exact Real.exp_le_exp.mpr
            (hlog_sum.sum_le_tsum s fun i _ ↦ Real.log_nonneg (hinv_ge1 i))
  · refine le_of_tendsto' hmult.hasProd fun s ↦ ?_
    have hhs := finsupp_geom_hasSum_of_finset w hw0 hw1 s
    rw [← hhs.tsum_eq]
    let emb : {f : ι →₀ ℕ // f.support ⊆ s} ↪ (ι →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
    exact hhs.summable.tsum_le_tsum_of_inj emb Subtype.val_injective
      (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw0 i) _) (fun _ ↦ le_rfl) hsum_f

private lemma summable_tailWeight {s : ℝ} (hs : 1 / 2 ≤ s) :
    Summable fun pr : TailPrimePower ↦ 1 / (pr.1.1 : ℝ) ^ (pr.2.1 * s) := by
  have hs_pos : 0 < s := by linarith
  let c : ℝ := 1 / Real.sqrt 2
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr hsqrt2_gt1
  have h1 : ∀ pr : TailPrimePower,
      1 / (pr.1.1 : ℝ) ^ (pr.2.1 * s) ≤ c ^ (pr.2.1 - 3) * (1 / (pr.1.1 : ℝ) ^ (3 / 2 : ℝ)) := by
    rintro ⟨p, ⟨r, hr⟩⟩
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by linarith
    have hrs : (3 / 2 : ℝ) + ((r - 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ (r : ℝ) * s := by
      have hr3 : (3 : ℝ) + ((r - 3 : ℕ) : ℝ) = (r : ℝ) := by
        exact_mod_cast (show 3 + (r - 3) = r by omega)
      have hterm1 : (3 / 2 : ℝ) ≤ 3 * s := by linarith
      have hterm2 : ((r - 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((r - 3 : ℕ) : ℝ) * s :=
        mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      calc (3 / 2 : ℝ) + ((r - 3 : ℕ) : ℝ) * (1 / 2 : ℝ)
          ≤ 3 * s + ((r - 3 : ℕ) : ℝ) * s := add_le_add hterm1 hterm2
        _ = (3 + ((r - 3 : ℕ) : ℝ)) * s := by ring
        _ = (r : ℝ) * s := by rw [hr3]
    have hsqrt2_pow : (Real.sqrt 2) ^ (r - 3) ≤ (p.1 : ℝ) ^ (((r - 3 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow 2, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        mul_comm (1 / 2 : ℝ)]
      exact Real.rpow_le_rpow zero_le_two hp2 (by positivity)
    have hpow : (Real.sqrt 2) ^ (r - 3) * (p.1 : ℝ) ^ (3 / 2 : ℝ) ≤ (p.1 : ℝ) ^ ((r : ℝ) * s) := by
      calc (Real.sqrt 2) ^ (r - 3) * (p.1 : ℝ) ^ (3 / 2 : ℝ)
          ≤ (p.1 : ℝ) ^ (((r - 3 : ℕ) : ℝ) * (1 / 2 : ℝ)) * (p.1 : ℝ) ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt2_pow (Real.rpow_nonneg hp_pos.le _)
        _ = (p.1 : ℝ) ^ ((3 / 2 : ℝ) + ((r - 3 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hp_pos, add_comm]
        _ ≤ (p.1 : ℝ) ^ ((r : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le (by linarith) hrs
    calc 1 / (p.1 : ℝ) ^ ((r : ℝ) * s)
        ≤ 1 / ((Real.sqrt 2) ^ (r - 3) * (p.1 : ℝ) ^ (3 / 2 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hpow
      _ = c ^ (r - 3) * (1 / (p.1 : ℝ) ^ (3 / 2 : ℝ)) := by
          dsimp only [c]; rw [one_div_pow]; ring
  have hsum_p : Summable (fun p : Nat.Primes ↦ 1 / (p.1 : ℝ) ^ (3 / 2 : ℝ)) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      Subtype.val_injective
  have hsum_r : Summable (fun r : {r : ℕ // 3 ≤ r} ↦ c ^ (r.1 - 3)) := by
    let emb : {r : ℕ // 3 ≤ r} ↪ ℕ := ⟨fun r ↦ (r : ℕ) - 3, fun a b hab ↦ by
      dsimp only at hab; have ha := a.2; have hb := b.2; ext; omega⟩
    exact (summable_geometric_of_lt_one hc0 hc1).comp_injective emb.injective
  have hprod_comm : Summable (fun rp : {r : ℕ // 3 ≤ r} × Nat.Primes ↦
      c ^ (rp.1.1 - 3) * (1 / (rp.2.1 : ℝ) ^ (3 / 2 : ℝ))) :=
    hsum_r.mul_of_nonneg hsum_p (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hprod : Summable (fun pr : TailPrimePower ↦
      c ^ (pr.2.1 - 3) * (1 / (pr.1.1 : ℝ) ^ (3 / 2 : ℝ))) :=
    ((Equiv.prodComm Nat.Primes {r : ℕ // 3 ≤ r}).summable_iff).mpr hprod_comm
  exact hprod.of_nonneg_of_le (fun _ ↦ by positivity) h1

private lemma real_finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Real.mul_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.prod_insert ha]

private lemma real_finset_prod_inv {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, mul_inv, ih, Finset.prod_insert ha]

private lemma real_one_div_pow_mul_rpow (a b c : ℕ) (s : ℝ) :
    1 / (((a ^ b) ^ c : ℕ) : ℝ) ^ s = (1 / (a : ℝ) ^ ((b : ℝ) * s)) ^ c := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  rw [Nat.cast_pow, Nat.cast_pow, one_div, one_div,
    ← Real.rpow_natCast ((a : ℝ) ^ ((b : ℝ) * s))⁻¹ c,
    ← Real.rpow_natCast, ← Real.rpow_natCast,
    Real.inv_rpow (Real.rpow_nonneg ha _),
    ← Real.rpow_mul ha, ← Real.rpow_mul ha, ← Real.rpow_mul ha]
  congr 2; ring

private lemma tailNorm_rpow_prod_eq {s : ℝ} (f : TailPrimePower →₀ ℕ) :
    1 / (tailNorm f : ℝ) ^ s = f.prod fun pr k ↦ (1 / (pr.1.1 : ℝ) ^ (pr.2.1 * s)) ^ k := by
  rw [tailNorm, Finsupp.prod, Nat.cast_prod,
    real_finset_prod_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), one_div, real_finset_prod_inv]
  refine Finset.prod_congr rfl fun pr _ ↦ ?_
  rw [← one_div]; exact real_one_div_pow_mul_rpow pr.1.1 pr.2.1 (f pr) s

private lemma summable_tailNorm_inv_rpow {s : ℝ} (hs : 1 / 2 ≤ s) :
    Summable (fun f : TailPrimePower →₀ ℕ ↦ 1 / (tailNorm f : ℝ) ^ s) ∧
      (∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ) ^ s) =
        ∏' pr : TailPrimePower, (1 - 1 / (pr.1.1 : ℝ) ^ (pr.2.1 * s))⁻¹ := by
  let w : TailPrimePower → ℝ := fun pr ↦ 1 / (pr.1.1 : ℝ) ^ (pr.2.1 * s)
  have hwq : ∀ pr : TailPrimePower, w pr ≤ 1 / 2 := fun ⟨p, ⟨r, hr⟩⟩ ↦ by
    dsimp only [w]
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    have hrs' : (1 : ℝ) ≤ (r : ℝ) * s := by
      have hmul3 : (3 : ℝ) * (1 / 2 : ℝ) ≤ (r : ℝ) * s :=
        mul_le_mul hr3 hs (by norm_num) (by linarith)
      linarith
    have hpow : (2 : ℝ) ≤ (p.1 : ℝ) ^ ((r : ℝ) * s) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (p.1 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow zero_le_two hp2 zero_le_one
        _ ≤ (p.1 : ℝ) ^ ((r : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le (by linarith) hrs'
    exact one_div_le_one_div_of_le zero_lt_two hpow
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_finsupp_prod w (fun _ ↦ by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1) hwq (summable_tailWeight hs)
  rw [show (fun f : TailPrimePower →₀ ℕ ↦ 1 / (tailNorm f : ℝ) ^ s) =
      fun f ↦ f.prod fun pr k ↦ (w pr) ^ k from funext tailNorm_rpow_prod_eq]
  exact ⟨hsum, htsum⟩

private lemma re_riemannZeta_nat_eulerProduct_hasProd {r : ℕ} (hr : 2 ≤ r) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p.1 : ℝ) ^ r)⁻¹) (riemannZeta (r : ℂ)).re := by
  have hr_re : 1 < ((r : ℂ)).re := by rw [Complex.natCast_re]; exact Nat.one_lt_cast.mpr (by omega)
  have heuler := riemannZeta_eulerProduct_hasProd hr_re
  generalize riemannZeta (r : ℂ) = ζc at heuler ⊢
  have hterm : ∀ p : Nat.Primes,
      (1 - (p.1 : ℂ) ^ (-(r : ℂ)))⁻¹ = (((1 - 1 / (p.1 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) := fun p ↦ by
    rw [Complex.cpow_neg, Complex.cpow_natCast, one_div]; simp
  change Tendsto _ _ _
  have hcomp := Complex.continuous_re.continuousAt.tendsto.comp heuler
  have hfn : (Complex.re ∘ fun s : Finset Nat.Primes ↦
      ∏ p ∈ s, (1 - (p.1 : ℂ) ^ (-(r : ℂ)))⁻¹) =
      fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - 1 / (p.1 : ℝ) ^ r)⁻¹ := by
    ext s; simp only [Function.comp_def, hterm, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hfn] at hcomp; exact hcomp

private lemma two_le_tailPrimePower_pow (pr : TailPrimePower) :
    (2 : ℝ) ≤ (pr.1.1 : ℝ) ^ pr.2.1 :=
  (by exact_mod_cast pr.1.2.two_le : (2 : ℝ) ≤ (pr.1.1 : ℝ)).trans
    (le_self_pow₀ (by exact_mod_cast pr.1.2.one_lt.le) (by have := pr.2.2; omega))

private lemma tailEulerFactor_pos (pr : TailPrimePower) :
    0 < (1 - 1 / (pr.1.1 : ℝ) ^ pr.2.1)⁻¹ :=
  inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith [two_le_tailPrimePower_pow pr])).mpr
    (by linarith [two_le_tailPrimePower_pow pr])))

private lemma summable_log_tailEulerFactor :
    Summable fun pr : TailPrimePower ↦ Real.log ((1 - 1 / (pr.1.1 : ℝ) ^ pr.2.1)⁻¹) := by
  have hw_sum : Summable fun pr : TailPrimePower ↦ 1 / (pr.1.1 : ℝ) ^ pr.2.1 := by
    simpa using summable_tailWeight (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine (hw_sum.mul_left 2).of_nonneg_of_le (fun pr ↦ ?_) (fun pr ↦ ?_)
  · set x : ℝ := (pr.1.1 : ℝ) ^ pr.2.1; have hx2 : 2 ≤ x := two_le_tailPrimePower_pow pr
    have hden : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    exact Real.log_nonneg ((one_le_inv₀ hden).mpr (sub_le_self 1 (by positivity)))
  · set x : ℝ := (pr.1.1 : ℝ) ^ pr.2.1; have hx2 : 2 ≤ x := two_le_tailPrimePower_pow pr
    have hden : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
    have heq_sub : (1 - 1 / x)⁻¹ - 1 = (x - 1)⁻¹ := by
      field_simp [hden.ne', (show x ≠ 0 by linarith), (show x - 1 ≠ 0 by linarith)]; ring
    have hinv_le : (x - 1)⁻¹ ≤ (x / 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    change Real.log ((1 - 1 / x)⁻¹) ≤ 2 * (1 / x)
    linarith [show (x / 2)⁻¹ = 2 * (1 / x) by ring]

private lemma hasProd_exp_tailEulerPrime (r : {r : ℕ // 3 ≤ r}) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p.1 : ℝ) ^ r.1)⁻¹)
      (Real.exp (∑' p : Nat.Primes, Real.log ((1 - 1 / (p.1 : ℝ) ^ r.1)⁻¹))) := by
  have hlog_p : Summable fun p : Nat.Primes ↦ Real.log ((1 - 1 / (p.1 : ℝ) ^ r.1)⁻¹) :=
    summable_log_tailEulerFactor.comp_injective
      (i := fun p : Nat.Primes ↦ (p, r)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hlog_p.hasSum
  have hfn : (Real.exp ∘ fun s : Finset Nat.Primes ↦
      ∑ p ∈ s, Real.log ((1 - 1 / (p.1 : ℝ) ^ r.1)⁻¹)) =
      fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - 1 / (p.1 : ℝ) ^ r.1)⁻¹ := by
    ext s; simp only [Function.comp_def, Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ ↦ Real.exp_log (tailEulerFactor_pos (p, r))
  rw [hfn] at hcomp; exact hcomp

private lemma tsum_log_eulerPrime_eq (r : {r : ℕ // 3 ≤ r}) :
    (∑' p : Nat.Primes, Real.log ((1 - 1 / (p.1 : ℝ) ^ r.1)⁻¹)) =
      Real.log (riemannZeta (r : ℂ)).re :=
  (Real.log_exp _).symm.trans (congrArg Real.log (tendsto_nhds_unique
    (hasProd_exp_tailEulerPrime r)
    (re_riemannZeta_nat_eulerProduct_hasProd (by have := r.2; omega))))

private lemma tsum_log_tailEulerFactor_eq :
    (∑' pr : TailPrimePower, Real.log ((1 - 1 / (pr.1.1 : ℝ) ^ pr.2.1)⁻¹)) =
      ∑' r : {r : ℕ // 3 ≤ r}, Real.log (riemannZeta (r : ℂ)).re :=
  ((Equiv.prodComm {r : ℕ // 3 ≤ r} Nat.Primes).tsum_eq
    (fun pr : TailPrimePower ↦ Real.log ((1 - 1 / (pr.1.1 : ℝ) ^ pr.2.1)⁻¹))).symm.trans
    ((((Equiv.prodComm {r : ℕ // 3 ≤ r} Nat.Primes).summable_iff).mpr
      summable_log_tailEulerFactor).tsum_prod.trans (tsum_congr tsum_log_eulerPrime_eq))

private lemma tsum_tailNorm_inv_eq_prod_zeta_ge_three :
    (∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ)) =
      ∏' r : {r : ℕ // 3 ≤ r}, (riemannZeta (r : ℂ)).re := by
  obtain ⟨_, htsum1⟩ := summable_tailNorm_inv_rpow (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have htsum1' : (∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ)) =
      ∏' pr : TailPrimePower, (1 - 1 / (pr.1.1 : ℝ) ^ pr.2.1)⁻¹ := by
    convert htsum1 using 2
    · ext f; rw [Real.rpow_one]
    · ext pr; simp
  have hlog_r : Summable fun r : {r : ℕ // 3 ≤ r} ↦ Real.log (riemannZeta (r : ℂ)).re :=
    summable_log_re_riemannZeta_ge_two.comp_injective
      (i := fun r : {r : ℕ // 3 ≤ r} ↦ (⟨r.1, by have := r.2; omega⟩ : {r : ℕ // 2 ≤ r}))
      fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : {r : ℕ // 2 ≤ r} → ℕ) hab)
  have hp1 : (∏' pr : TailPrimePower, (1 - 1 / (pr.1.1 : ℝ) ^ pr.2.1)⁻¹) =
      Real.exp (∑' pr : TailPrimePower, Real.log ((1 - 1 / (pr.1.1 : ℝ) ^ pr.2.1)⁻¹)) :=
    (Real.rexp_tsum_eq_tprod tailEulerFactor_pos summable_log_tailEulerFactor).symm
  have hp2 : Real.exp (∑' r : {r : ℕ // 3 ≤ r}, Real.log (riemannZeta (r : ℂ)).re) =
      ∏' r : {r : ℕ // 3 ≤ r}, (riemannZeta (r : ℂ)).re :=
    Real.rexp_tsum_eq_tprod
      (fun r ↦ zero_lt_one.trans (one_lt_re_riemannZeta_nat (by have := r.2; omega))) hlog_r
  exact htsum1'.trans (hp1.trans ((congrArg Real.exp tsum_log_tailEulerFactor_eq).trans hp2))

private lemma abelianGroupConstant_eq_mul_tail :
    abelianGroupConstant =
      (riemannZeta (2 : ℂ)).re * ∏' r : {r : ℕ // 3 ≤ r}, (riemannZeta (r : ℂ)).re := by
  let e2 : ℕ ≃ {r : ℕ // 2 ≤ r} :=
    { toFun := fun k ↦ ⟨k + 2, by omega⟩
      invFun := fun r ↦ r.1 - 2
      left_inv := fun k ↦ Nat.add_sub_cancel k 2
      right_inv := fun ⟨r, hr⟩ ↦ Subtype.ext (Nat.sub_add_cancel hr) }
  let e3 : ℕ ≃ {r : ℕ // 3 ≤ r} :=
    { toFun := fun k ↦ ⟨k + 3, by omega⟩
      invFun := fun r ↦ r.1 - 3
      left_inv := fun k ↦ Nat.add_sub_cancel k 3
      right_inv := fun ⟨r, hr⟩ ↦ Subtype.ext (Nat.sub_add_cancel hr) }
  let f : ℕ → ℝ := fun k ↦ Real.log (riemannZeta ((k + 2 : ℕ) : ℂ)).re
  have hlog_nat : Summable f := (e2.summable_iff).mpr summable_log_re_riemannZeta_ge_two
  have hlog3 : Summable fun r : {r : ℕ // 3 ≤ r} ↦ Real.log (riemannZeta (r : ℂ)).re :=
    summable_log_re_riemannZeta_ge_two.comp_injective
      (i := fun r : {r : ℕ // 3 ≤ r} ↦ (⟨r.1, by have := r.2; omega⟩ : {r : ℕ // 2 ≤ r}))
      fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : {r : ℕ // 2 ≤ r} → ℕ) hab)
  have hshift : (∑' k : ℕ, f (k + 1)) = (∑' k : ℕ, f k) - f 0 := by
    have hhs : HasSum f (((∑' k : ℕ, f k) - f 0) + ∑ i ∈ Finset.range 1, f i) := by
      rw [Finset.sum_range_one, sub_add_cancel]; exact hlog_nat.hasSum
    exact ((hasSum_nat_add_iff 1).mpr hhs).tsum_eq
  have htail_eq : (∑' k : ℕ, f (k + 1)) =
      ∑' r : {r : ℕ // 3 ≤ r}, Real.log (riemannZeta (r : ℂ)).re := by
    rw [← e3.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [f, e3, Equiv.coe_fn_mk]
  have htsum_split : (∑' r : {r : ℕ // 2 ≤ r}, Real.log (riemannZeta (r : ℂ)).re) =
      Real.log (riemannZeta (2 : ℂ)).re +
        ∑' r : {r : ℕ // 3 ≤ r}, Real.log (riemannZeta (r : ℂ)).re := by
    rw [← e2.tsum_eq, ← htail_eq, hshift]
    simp only [f, e2, Equiv.coe_fn_mk, zero_add, Nat.cast_ofNat]
    ring
  have hp2 : (∏' r : {r : ℕ // 2 ≤ r}, (riemannZeta (r : ℂ)).re) =
      Real.exp (∑' r : {r : ℕ // 2 ≤ r}, Real.log (riemannZeta (r : ℂ)).re) :=
    (Real.rexp_tsum_eq_tprod
      (fun r ↦ zero_lt_one.trans (one_lt_re_riemannZeta_nat r.2))
      summable_log_re_riemannZeta_ge_two).symm
  have hp3 : Real.exp (∑' r : {r : ℕ // 3 ≤ r}, Real.log (riemannZeta (r : ℂ)).re) =
      ∏' r : {r : ℕ // 3 ≤ r}, (riemannZeta (r : ℂ)).re :=
    Real.rexp_tsum_eq_tprod
      (fun r ↦ zero_lt_one.trans (one_lt_re_riemannZeta_nat (by have := r.2; omega))) hlog3
  have hz2 : 0 < (riemannZeta (2 : ℂ)).re := by
    simpa using zero_lt_one.trans (one_lt_re_riemannZeta_nat le_rfl)
  have hmid : Real.exp (∑' r : {r : ℕ // 2 ≤ r}, Real.log (riemannZeta (r : ℂ)).re) =
      (riemannZeta (2 : ℂ)).re *
        Real.exp (∑' r : {r : ℕ // 3 ≤ r}, Real.log (riemannZeta (r : ℂ)).re) := by
    rw [htsum_split, Real.exp_add, Real.exp_log hz2]
  exact abelianGroupConstant_def.trans
    (hp2.trans (hmid.trans (congrArg ((riemannZeta (2 : ℂ)).re * ·) hp3)))

/-- **Erdős–Szekeres (1934) / Knopfmacher (1970, Corollary 1.3)**: the arithmetic semigroup
$G_{\mathrm{ab}}$ of isomorphism classes of finite abelian groups satisfies Knopfmacher's Axiom A
with $A = \prod_{r=2}^\infty \zeta(r)$, $\delta = 1$, and $\eta = 1/2$, i.e.,
$$N_{G_{\mathrm{ab}}}(x) = \Bigl(\prod_{r=2}^\infty \zeta(r)\Bigr) x + O(x^{1/2}).$$ -/
theorem abelianGroup_satisfiesAxiomA :
    abelianGroupArithmeticSemigroup.SatisfiesAxiomA abelianGroupConstant 1 (1 / 2) := by
  refine ⟨abelianGroupConstant_pos, zero_lt_one, by norm_num, by norm_num, ?_⟩
  obtain ⟨hsum_half, _⟩ := summable_tailNorm_inv_rpow le_rfl
  obtain ⟨hsum_one, htsum_one⟩ := summable_tailNorm_inv_rpow (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp only [Real.rpow_one] at hsum_one htsum_one
  set C_half : ℝ := ∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ) ^ (1 / 2 : ℝ)
  have hC_half_nonneg : 0 ≤ C_half := tsum_nonneg fun _ ↦ by positivity
  set z₂ : ℝ := (riemannZeta (2 : ℂ)).re
  have hz₂_pos : 0 < z₂ := zero_lt_one.trans (one_lt_re_riemannZeta_nat le_rfl)
  refine Asymptotics.IsBigO.of_bound ((3 + z₂) * C_half) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hx_half_pos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) _
  have hsqrt_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_of_nonneg hx_half_pos.le,
    elemCount_abelianGroup_eq_sum_sqFreeConvCount hx0, abelianGroupConstant_eq_mul_tail,
    ← tsum_tailNorm_inv_eq_prod_zeta_ge_three]
  let S_tail : ℝ := ∑ f ∈ tailFinset x, 1 / (tailNorm f : ℝ)
  let errF : (TailPrimePower →₀ ℕ) → ℝ :=
    fun f ↦ (sqFreeConvCount (x / (tailNorm f : ℝ)) : ℝ) - z₂ * (x / (tailNorm f : ℝ))
  have hmain_split :
      ((∑ f ∈ tailFinset x, sqFreeConvCount (x / (tailNorm f : ℝ)) : ℕ) : ℝ) -
        (z₂ * ∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ)) * x =
      (∑ f ∈ tailFinset x, errF f) -
        z₂ * x * ((∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ)) - S_tail) := by
    have hS : z₂ * x * S_tail = ∑ f ∈ tailFinset x, z₂ * (x / (tailNorm f : ℝ)) := by
      rw [show S_tail = ∑ f ∈ tailFinset x, 1 / (tailNorm f : ℝ) from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by ring
    rw [Nat.cast_sum, show (∑ f ∈ tailFinset x, errF f) =
      (∑ f ∈ tailFinset x, (sqFreeConvCount (x / (tailNorm f : ℝ)) : ℝ)) -
        ∑ f ∈ tailFinset x, z₂ * (x / (tailNorm f : ℝ)) from Finset.sum_sub_distrib _ _, ← hS]
    ring
  have herr_trunc : |∑ f ∈ tailFinset x, errF f| ≤ 3 * C_half * x ^ (1 / 2 : ℝ) := by
    calc |∑ f ∈ tailFinset x, errF f| ≤ ∑ f ∈ tailFinset x, |errF f| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f ∈ tailFinset x, 3 * Real.sqrt (x / (tailNorm f : ℝ)) :=
          Finset.sum_le_sum fun f _ ↦
            abs_sqFreeConvCount_sub_zeta_two_mul_le (div_nonneg hx0 (Nat.cast_nonneg _))
      _ = 3 * x ^ (1 / 2 : ℝ) * ∑ f ∈ tailFinset x, 1 / (tailNorm f : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Real.sqrt_div hx0, hsqrt_eq, Real.sqrt_eq_rpow]; ring
      _ ≤ 3 * C_half * x ^ (1 / 2 : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left
            (hsum_half.sum_le_tsum (tailFinset x) fun _ _ ↦ by positivity)
            (by positivity : (0 : ℝ) ≤ 3 * x ^ (1 / 2 : ℝ))]
  have herr_tail :
      |z₂ * x * ((∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ)) - S_tail)| ≤
        z₂ * C_half * x ^ (1 / 2 : ℝ) := by
    have hdiff_eq : (∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ)) - S_tail =
        ∑' f : {f : TailPrimePower →₀ ℕ // f ∉ tailFinset x}, 1 / (tailNorm f.1 : ℝ) := by
      have hsub := hsum_one.sum_add_tsum_subtype_compl (tailFinset x)
      change S_tail + _ = _ at hsub; linarith
    have hdiff_nonneg : 0 ≤ (∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ)) - S_tail := by
      rw [hdiff_eq]; exact tsum_nonneg fun _ ↦ by positivity
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hz₂_pos.le hx0) hdiff_nonneg), hdiff_eq,
      mul_assoc, ← tsum_mul_left]
    have hsub_le_C : (∑' f : {f : TailPrimePower →₀ ℕ // f ∉ tailFinset x},
          1 / (tailNorm f.1 : ℝ) ^ (1 / 2 : ℝ)) ≤ C_half := by
      have hsub := hsum_half.sum_add_tsum_subtype_compl (tailFinset x)
      have hfin_nonneg : 0 ≤ ∑ f ∈ tailFinset x, 1 / (tailNorm f : ℝ) ^ (1 / 2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      change _ + _ = C_half at hsub; linarith
    have htsum_bound :
        (∑' f : {f : TailPrimePower →₀ ℕ // f ∉ tailFinset x}, x * (1 / (tailNorm f.1 : ℝ))) ≤
          x ^ (1 / 2 : ℝ) * C_half := by
      calc (∑' f : {f : TailPrimePower →₀ ℕ // f ∉ tailFinset x}, x * (1 / (tailNorm f.1 : ℝ)))
          ≤ ∑' f : {f : TailPrimePower →₀ ℕ // f ∉ tailFinset x},
              x ^ (1 / 2 : ℝ) * (1 / (tailNorm f.1 : ℝ) ^ (1 / 2 : ℝ)) := by
            refine ((hsum_one.subtype _).mul_left x).tsum_le_tsum (fun f ↦ ?_)
              ((hsum_half.subtype _).mul_left (x ^ (1 / 2 : ℝ)))
            have hnot : ¬((tailNorm f.1 : ℝ) ≤ x) := fun hle ↦ f.2 (mem_tailFinset.mpr hle)
            push Not at hnot
            set k : ℝ := (tailNorm f.1 : ℝ)
            have hk_pos : 0 < k := Nat.cast_pos.mpr (one_le_tailNorm f.1)
            have hhalf_le : x ^ (1 / 2 : ℝ) ≤ k ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hx0 hnot.le (by norm_num)
            have hne : k ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
            rw [mul_one_div, div_le_iff₀ hk_pos]
            calc x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_add (zero_lt_one.trans_le hx1)]; norm_num
              _ ≤ x ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left hhalf_le hx_half_pos.le
              _ = x ^ (1 / 2 : ℝ) * (1 / k ^ (1 / 2 : ℝ)) *
                    (k ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ)) := by field_simp [hne]
              _ = x ^ (1 / 2 : ℝ) * (1 / k ^ (1 / 2 : ℝ)) * k := by
                  rw [← Real.rpow_add hk_pos]; norm_num
        _ = x ^ (1 / 2 : ℝ) * ∑' f : {f : TailPrimePower →₀ ℕ // f ∉ tailFinset x},
              1 / (tailNorm f.1 : ℝ) ^ (1 / 2 : ℝ) := tsum_mul_left
        _ ≤ x ^ (1 / 2 : ℝ) * C_half := mul_le_mul_of_nonneg_left hsub_le_C hx_half_pos.le
    linarith [mul_le_mul_of_nonneg_left htsum_bound hz₂_pos.le]
  rw [hmain_split]
  linarith [abs_sub (∑ f ∈ tailFinset x, errF f)
    (z₂ * x * ((∑' f : TailPrimePower →₀ ℕ, 1 / (tailNorm f : ℝ)) - S_tail))]

end AxiomAProof

/-! ### Double Euler Product $\zeta_{G_{\mathrm{ab}}}(s) = \prod_{r \ge 1} \zeta(rs)$ -/

section ZetaEulerProduct

/-- **Dirichlet series / double Euler product for $G_{\mathrm{ab}}$** (Section 5, Example 1,
`main.tex` lines 892–893; Knopfmacher, *Abstract Analytic Number Theory*, Example 2.5):
for $\mathrm{Re}(s) > 1$,
$$\zeta_{G_{\mathrm{ab}}}(s) = \prod_{r \ge 1} \prod_p (1 - p^{-rs})^{-1} =
\prod_{r \ge 1} \zeta(rs).$$ -/
theorem semigroupZeta_abelianGroup_eq_tprod_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    NumberTheory.semigroupZeta abelianGroupArithmeticSemigroup s =
      ∏' r : ℕ+, riemannZeta ((r : ℂ) * s) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hsum_primes : Summable fun p : abelianGroupArithmeticSemigroup.primes ↦
      (abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s) :=
    (abelianGroup_satisfiesAxiomA.summable_norm_cpow_neg hs).comp_injective Subtype.val_injective
  have hnorm_lt : ∀ p : abelianGroupArithmeticSemigroup.primes,
      ‖(abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s)‖ < 1 := fun p ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (abelianGroupArithmeticSemigroup.norm_pos p.1),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (abelianGroupArithmeticSemigroup.one_lt_norm_prime p.2) (by linarith)
  have hre_pos : ∀ p : abelianGroupArithmeticSemigroup.primes,
      0 < (1 - (abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s)).re := fun p ↦ by
    have hle : ((abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s)).re ≤
        ‖(abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.one_re]
    linarith [hnorm_lt p]
  have hne_zero : ∀ p : abelianGroupArithmeticSemigroup.primes,
      (1 - (abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s))⁻¹ ≠ 0 := fun p ↦ by
    refine inv_ne_zero fun h0 ↦ ?_
    have hpos := hre_pos p
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hlog_eq : ∀ p : abelianGroupArithmeticSemigroup.primes,
      Complex.log ((1 - (abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s))⁻¹) =
        -Complex.log (1 - (abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s)) := fun p ↦ by
    refine Complex.log_inv _ fun harg ↦ ?_
    have hneg := (Complex.arg_eq_pi_iff.mp harg).1
    linarith [hre_pos p]
  have hlog_inv_sum : Summable fun p : abelianGroupArithmeticSemigroup.primes ↦
      Complex.log ((1 - (abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s))⁻¹) :=
    (hsum_primes.clog_one_sub.neg).congr fun p ↦ (hlog_eq p).symm
  have hzeta_tprod :
      NumberTheory.semigroupZeta abelianGroupArithmeticSemigroup s =
        ∏' p : abelianGroupArithmeticSemigroup.primes,
          (1 - (abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s))⁻¹ := by
    rw [← abelianGroup_satisfiesAxiomA.exp_tsum_neg_log_one_sub_eq_semigroupZeta hs]
    simp_rw [← hlog_eq]
    exact Complex.cexp_tsum_eq_tprod hne_zero hlog_inv_sum
  have hmult_primes : Multipliable fun p : abelianGroupArithmeticSemigroup.primes ↦
      (1 - (abelianGroupArithmeticSemigroup.norm p.1 : ℂ) ^ (-s))⁻¹ :=
    Complex.multipliable_of_summable_log hlog_inv_sum
  let f_pair : Nat.Primes × ℕ+ → abelianGroupArithmeticSemigroup.primes := fun pr ↦
    ⟨FiniteAbelianGroupClass.cyclicPrimePower pr.1 pr.2, by
      rw [abelianGroupArithmeticSemigroup_primes, mem_abelianGroupPrimes]
      exact ⟨pr.1, pr.2, rfl⟩⟩
  have hf_bij : Function.Bijective f_pair := by
    refine ⟨fun a b h ↦ ?_, fun q ↦ ?_⟩
    · exact FiniteAbelianGroupClass.cyclicPrimePower_injective (congrArg Subtype.val h)
    · have hmem : q.1 ∈ abelianGroupPrimes := by
        rw [← abelianGroupArithmeticSemigroup_primes]
        exact q.2
      obtain ⟨p, r, hpr⟩ := mem_abelianGroupPrimes.mp hmem
      exact ⟨(p, r), Subtype.ext hpr.symm⟩
  let e : (Nat.Primes × ℕ+) ≃ abelianGroupArithmeticSemigroup.primes :=
    Equiv.ofBijective f_pair hf_bij
  have hnorm_pair : ∀ pr : Nat.Primes × ℕ+,
      (abelianGroupArithmeticSemigroup.norm (e pr).1 : ℂ) ^ (-s) =
        (pr.1.1 : ℂ) ^ (-((pr.2 : ℂ) * s)) := fun ⟨p, r⟩ ↦ by
    have hval : (e (p, r)).1 = FiniteAbelianGroupClass.cyclicPrimePower p r := rfl
    rw [hval, abelianGroupArithmeticSemigroup_norm,
      FiniteAbelianGroupClass.natNorm_cyclicPrimePower, Nat.cast_pow]
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
    have hp_ne : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    have hpow_ne : ((p.1 : ℂ) ^ (r : ℕ)) ≠ 0 := pow_ne_zero _ hp_ne
    simp only [Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [Complex.cpow_def_of_ne_zero hpow_ne, Complex.cpow_def_of_ne_zero hp_ne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_log (pow_pos hp_pos _).le, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    ring_nf
  have hmult_pair : Multipliable fun pr : Nat.Primes × ℕ+ ↦
      (1 - (pr.1.1 : ℂ) ^ (-((pr.2 : ℂ) * s)))⁻¹ := by
    refine ((e.multipliable_iff).mpr hmult_primes).congr fun pr ↦ ?_
    dsimp only [Function.comp_def]
    rw [hnorm_pair]
  have hmult_swap : Multipliable fun rp : ℕ+ × Nat.Primes ↦
      (1 - (rp.2.1 : ℂ) ^ (-((rp.1 : ℂ) * s)))⁻¹ :=
    ((Equiv.prodComm ℕ+ Nat.Primes).multipliable_iff).mpr hmult_pair
  have hrs : ∀ r : ℕ+, 1 < ((r : ℂ) * s).re := fun r ↦ by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast r.2
    have hre : ((r : ℂ) * s).re = (r : ℝ) * s.re := by
      have hcast : (r : ℂ) = ((r : ℝ) : ℂ) := by simp
      rw [hcast, Complex.re_ofReal_mul]
    rw [hre]
    nlinarith
  have hmult_row : ∀ r : ℕ+, Multipliable fun p : Nat.Primes ↦
      (1 - (p.1 : ℂ) ^ (-((r : ℂ) * s)))⁻¹ := fun r ↦
    (riemannZeta_eulerProduct_hasProd (hrs r)).multipliable
  have heq_swap :
      (∏' pr : Nat.Primes × ℕ+, (1 - (pr.1.1 : ℂ) ^ (-((pr.2 : ℂ) * s)))⁻¹) =
        ∏' rp : ℕ+ × Nat.Primes, (1 - (rp.2.1 : ℂ) ^ (-((rp.1 : ℂ) * s)))⁻¹ :=
    ((Equiv.prodComm ℕ+ Nat.Primes).tprod_eq
      (fun pr : Nat.Primes × ℕ+ ↦ (1 - (pr.1.1 : ℂ) ^ (-((pr.2 : ℂ) * s)))⁻¹)).symm
  rw [hzeta_tprod, ← e.tprod_eq]
  simp_rw [hnorm_pair]
  rw [heq_swap, hmult_swap.tprod_prod' hmult_row]
  congr 1
  ext r
  exact riemannZeta_eulerProduct_tprod (hrs r)

end ZetaEulerProduct

end Papers.arxiv_2609_29748
