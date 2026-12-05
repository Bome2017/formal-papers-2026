module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenlu Wang, "Refined sum formulas for
   finite multiple zeta values of level two", arXiv:2609.23562,
   https://arxiv.org/abs/2609.23562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23562.Defs
public import PaperLib.NumberTheory.MultipleZeta.FiniteLevelTwo
public import PaperLib.RingTheory.MvPowerSeries.ExpLog

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Ohno--Zagier Type Relation for Level-Two Finite Multiple Zeta Values

This module proves the primewise product formula (Lemma 3.1) and the Ohno--Zagier type generating
series relation (Theorem 1.2) from Zhenlu Wang's *"Refined sum formulas for finite multiple zeta
values of level two"* (`arXiv:2609.23562`), together with reusable $p$-integral exponential
transfer and quadratic formal logarithm lemmas over arbitrary commutative $\mathbb{Q}$-algebras.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `not_dvd_den_truncatedMultipleHarmonicSum_rat`, `ratCast_truncatedMultipleHarmonicSum_zmod`:
  $p$-integrality and $\mathbb{Z}/p\mathbb{Z}$-reduction of rational truncated multiple harmonic
  sums $H_M^{(\mathbb{Q})}(k)$ for $M < p$.
- `mvPowerSeries_formalExp_transfer_kanekoZagier`: general primewise $p$-integral transfer
  principle lifting rational formal exponential identities to `KanekoZagierRing`.
- `twoVarPowerSum_mul_pow`, `formalLog_one_sub_add_sq_powerSeries`, `coeff_formalLog_one_sub_add`:
  universal scaling and formal logarithm formulas for quadratic factors $1 - e_1 + e_2$ in terms of
  `twoVarPowerSum`.
- `ozSeriesPrime_eq_prod`, `ozSeriesPrime_mul_prod_eq_alpha_beta`,
  `ozSeriesPrime_eq_prod_alpha_beta`: primewise product formula for $F_p(x, y, u)$ (Lemma 3.1).
- `ozLogExponentRat`, `formalLog_ozSeriesRat`, `ozSeriesRat_eq_formalExp`: rational truncated
  Ohno--Zagier exponential identity.
- `ozSeries_eq_formalExp`, `formalLog_ozSeries`, `map_ozPolyTerm_eq_sub_pow_sub_pow`:
  Ohno--Zagier type generating series relation in $\mathcal{A}[[x, y, u]]$ (Theorem 1.2 and its
  symmetric-function remark).

## Source correspondence

Corresponds to `Sum_FMZVLevTwo.tex` (`arXiv:2609.23562`):
- Theorem 1.2:
  `ozSeries_eq_formalExp`, `formalLog_ozSeries`, `map_ozPolyTerm_eq_sub_pow_sub_pow`.
- Lemma 3.1:
  `ozSeriesPrime_eq_prod`, `ozSeriesPrime_mul_prod_eq_alpha_beta`,
  `ozSeriesPrime_eq_prod_alpha_beta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23562

open MultipleZeta MvPowerSeries

/-! ### 1. Primewise $p$-Integral Reduction and Exponential Transfer -/

section PIntegralTransfer

private def pIntegralSubring (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb hd := (hp.out.dvd_mul.mp (dvd_trans hd (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simpa using hp.out.not_dvd_one
  add_mem' {a b} ha hb hd := (hp.out.dvd_mul.mp (dvd_trans hd (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by simpa using hp.out.not_dvd_one
  neg_mem' {a} ha := by simpa using ha

private lemma not_dvd_den_and_ratCast_zmod_of_eq_div {p : ℕ} [Fact p.Prime] {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ p ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    ¬ p ∣ q.den ∧ (q : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero p)
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulZ : q.num * (b : ℤ) = (q.den : ℤ) * a := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den, hq]
    have h2 : (q.num : ℚ) * (b : ℚ) = (q.den : ℚ) * (a : ℚ) := by
      field_simp [hdenQ, hbQ] at h1; exact h1
    exact_mod_cast h2
  have hdvd : q.den ∣ q.num.natAbs * b := by
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp (⟨a, hmulZ⟩ : (q.den : ℤ) ∣ q.num * (b : ℤ))
  have hndvd : ¬ p ∣ q.den := fun h ↦ hb (dvd_trans h (q.reduced.symm.dvd_of_dvd_mul_left hdvd))
  refine ⟨hndvd, ?_⟩
  have hmulP : (q.num : ZMod p) * (b : ZMod p) = (q.den : ZMod p) * (a : ZMod p) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod p) hmulZ
  have hbP : (b : ZMod p) ≠ 0 := fun h ↦ hb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hdenP : (q.den : ZMod p) ≠ 0 := fun h ↦ hndvd ((ZMod.natCast_eq_zero_iff q.den p).mp h)
  rw [Rat.cast_def]; field_simp [hdenP, hbP]; exact hmulP

private def pIntegralToZModHom (p : ℕ) [hp : Fact p.Prime] :
    pIntegralSubring p →+* ZMod p where
  toFun x := (x.1 : ZMod p)
  map_one' := by simp
  map_mul' x y := by
    have hxy : ¬ p ∣ x.1.den * y.1.den := fun h ↦ (hp.out.dvd_mul.mp h).elim x.2 y.2
    have hx : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
    have hy : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
    have heq : x.1 * y.1 = ((x.1.num * y.1.num : ℤ) : ℚ) / ((x.1.den * y.1.den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      push_cast; field_simp [hx, hy]
    change ((x.1 * y.1 : ℚ) : ZMod p) = (x.1 : ZMod p) * (y.1 : ZMod p)
    have hxP : (x.1.den : ZMod p) ≠ 0 := fun h ↦ x.2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hyP : (y.1.den : ZMod p) ≠ 0 := fun h ↦ y.2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    rw [(not_dvd_den_and_ratCast_zmod_of_eq_div hxy heq).2, Rat.cast_def x.1, Rat.cast_def y.1]
    push_cast; field_simp [hxP, hyP]
  map_zero' := by simp
  map_add' x y := by
    have hxy : ¬ p ∣ x.1.den * y.1.den := fun h ↦ (hp.out.dvd_mul.mp h).elim x.2 y.2
    have hx : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
    have hy : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
    have heq : x.1 + y.1 =
        ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
          ((x.1.den * y.1.den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      push_cast; field_simp [hx, hy]
    change ((x.1 + y.1 : ℚ) : ZMod p) = (x.1 : ZMod p) + (y.1 : ZMod p)
    have hxP : (x.1.den : ZMod p) ≠ 0 := fun h ↦ x.2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hyP : (y.1.den : ZMod p) ≠ 0 := fun h ↦ y.2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    rw [(not_dvd_den_and_ratCast_zmod_of_eq_div hxy heq).2, Rat.cast_def x.1, Rat.cast_def y.1]
    push_cast; field_simp [hxP, hyP]

private lemma inv_natCast_pow_mem_pIntegral {p m e : ℕ} [hp : Fact p.Prime] (hm : ¬ p ∣ m) :
    ((m : ℚ) ^ e)⁻¹ ∈ pIntegralSubring p :=
  (not_dvd_den_and_ratCast_zmod_of_eq_div (fun h ↦ hm (hp.out.dvd_of_dvd_pow h)) (a := 1)
    (by push_cast; rw [one_div])).1

private lemma ratCast_inv_natCast_pow_zmod {p m e : ℕ} [hp : Fact p.Prime] (hm : ¬ p ∣ m) :
    ((((m : ℚ) ^ e)⁻¹ : ℚ) : ZMod p) = ((m : ZMod p) ^ e)⁻¹ := by
  rw [(not_dvd_den_and_ratCast_zmod_of_eq_div (fun h ↦ hm (hp.out.dvd_of_dvd_pow h)) (a := 1)
    (by push_cast; rw [one_div])).2]
  simp [one_div]

private lemma inv_natCast_mem_pIntegral {p m : ℕ} [Fact p.Prime] (hm : ¬ p ∣ m) :
    (m : ℚ)⁻¹ ∈ pIntegralSubring p := by
  simpa only [pow_one] using inv_natCast_pow_mem_pIntegral (p := p) (e := 1) hm

private lemma ratCast_inv_natCast_zmod {p m : ℕ} [Fact p.Prime] (hm : ¬ p ∣ m) :
    (((m : ℚ)⁻¹ : ℚ) : ZMod p) = (m : ZMod p)⁻¹ := by
  simpa only [pow_one] using ratCast_inv_natCast_pow_zmod (p := p) (e := 1) hm

private lemma intCast_mem_pIntegral {p : ℕ} [hp : Fact p.Prime] (z : ℤ) :
    (z : ℚ) ∈ pIntegralSubring p := by
  change ¬ p ∣ (z : ℚ).den; simpa using hp.out.not_dvd_one

private lemma not_dvd_of_pos_of_lt {p m : ℕ} (hm0 : 0 < m) (hmp : m < p) : ¬ p ∣ m :=
  fun h ↦ absurd (Nat.le_of_dvd hm0 h) (not_le_of_gt hmp)

private lemma not_dvd_factorial_of_lt {p j : ℕ} (hp : p.Prime) (hjp : j < p) :
    ¬ p ∣ j.factorial := by
  induction j with
  | zero => simpa using hp.not_dvd_one
  | succ j ih =>
    intro h
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact not_dvd_of_pos_of_lt (Nat.succ_pos j) hjp h1
    · exact ih (Nat.lt_of_succ_lt hjp) h2

/-- Every rational truncated multiple harmonic sum $H_M^{(\mathbb{Q})}(k)$ with $M < p$ is
$p$-integral (its reduced denominator is not divisible by $p$). -/
theorem not_dvd_den_truncatedMultipleHarmonicSum_rat {p M r : ℕ} [Fact p.Prime]
    (hMp : M < p) (k : Fin r → ℕ) :
    ¬ p ∣ (truncatedMultipleHarmonicSum ℚ M k).den := by
  change truncatedMultipleHarmonicSum ℚ M k ∈ pIntegralSubring p
  rw [truncatedMultipleHarmonicSum_def]
  refine Subring.sum_mem _ fun s _ ↦ Subring.prod_mem _ fun j _ ↦ ?_
  have hmem := (Finset.mem_powersetCard.mp s.2).1
    (Finset.orderEmbOfFin_mem s.1 (Finset.mem_powersetCard.mp s.2).2 j)
  rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
  exact inv_natCast_pow_mem_pIntegral (not_dvd_of_pos_of_lt (by omega) (by omega))

/-- For every prime $p$ and $M < p$, reducing the rational truncated multiple harmonic sum
$H_M^{(\mathbb{Q})}(k)$ modulo $p$ recovers $H_M^{(\mathbb{Z}/p\mathbb{Z})}(k)$. -/
theorem ratCast_truncatedMultipleHarmonicSum_zmod {p M r : ℕ} [Fact p.Prime]
    (hMp : M < p) (k : Fin r → ℕ) :
    (truncatedMultipleHarmonicSum ℚ M k : ZMod p) =
      truncatedMultipleHarmonicSum (ZMod p) M k := by
  let term : {s : Finset ℕ // s ∈ Finset.powersetCard r (Finset.Icc 1 M)} →
      Fin r → pIntegralSubring p := fun s j ↦
    ⟨(((s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 j : ℕ) : ℚ) ^ k j)⁻¹, by
      have hmem := (Finset.mem_powersetCard.mp s.2).1
        (Finset.orderEmbOfFin_mem s.1 (Finset.mem_powersetCard.mp s.2).2 j)
      rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
      exact inv_natCast_pow_mem_pIntegral (not_dvd_of_pos_of_lt (by omega) (by omega))⟩
  let val : pIntegralSubring p :=
    ∑ s ∈ (Finset.powersetCard r (Finset.Icc 1 M)).attach, ∏ j : Fin r, term s j
  have hval : (val : ℚ) = truncatedMultipleHarmonicSum ℚ M k := by
    simp [val, term, truncatedMultipleHarmonicSum_def]
  rw [← hval]
  change pIntegralToZModHom p val = _
  rw [truncatedMultipleHarmonicSum_def]
  simp only [val, map_sum, map_prod]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hmem := (Finset.mem_powersetCard.mp s.2).1
    (Finset.orderEmbOfFin_mem s.1 (Finset.mem_powersetCard.mp s.2).2 j)
  rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
  exact ratCast_inv_natCast_pow_zmod (not_dvd_of_pos_of_lt (by omega) (by omega))

/-- **Primewise $p$-integral exponential transfer to `KanekoZagierRing`**: if rational formal power
series $F_{\mathbb{Q}}(N) = \exp(L_{\mathbb{Q}}(N))$ specialize at $N = (p - 1) / 2$ to represent
$F_{\mathcal{A}}, L_{\mathcal{A}} \in \mathcal{A}[[\sigma]]$ coefficientwise, with every
coefficient of $L_{\mathbb{Q}}((p - 1) / 2)$ eventually $p$-integral, then
$F_{\mathcal{A}} = \exp(L_{\mathcal{A}})$ in $\mathcal{A}[[\sigma]]$. -/
theorem mvPowerSeries_formalExp_transfer_kanekoZagier {σ : Type*}
    (F_Q L_Q : ℕ → MvPowerSeries σ ℚ) (F_A L_A : MvPowerSeries σ KanekoZagierRing)
    (hL_Q : ∀ N, constantCoeff (L_Q N) = 0)
    (hL_A : constantCoeff L_A = 0)
    (hExp : ∀ N, F_Q N = formalExp (L_Q N))
    (hF_eq : ∀ d : σ →₀ ℕ, coeff d F_A =
      mkKanekoZagier fun p ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        ((coeff d (F_Q ((p.1 - 1) / 2)) : ℚ) : ZMod p.1))
    (hL_rep : ∀ d : σ →₀ ℕ, ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
      ¬ p ∣ (coeff d (L_Q ((p - 1) / 2))).den)
    (hL_eq : ∀ d : σ →₀ ℕ, coeff d L_A =
      mkKanekoZagier fun p ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        ((coeff d (L_Q ((p.1 - 1) / 2)) : ℚ) : ZMod p.1)) :
    F_A = formalExp L_A := by
  classical
  ext d
  rw [hF_eq d, formalExp_def, PowerSeries.coeff_subst_eq_sum_range_degree hL_A]
  have hRHS_mk :
      (∑ j ∈ Finset.range (d.degree + 1),
        PowerSeries.coeff j (PowerSeries.exp KanekoZagierRing) • coeff d (L_A ^ j)) =
      mkKanekoZagier fun p ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        ∑ j ∈ Finset.range (d.degree + 1),
          ((j.factorial : ZMod p.1)⁻¹) *
            ∑ l ∈ Finset.finsuppAntidiag (Finset.range j) d,
              ∏ i ∈ Finset.range j,
                ((coeff (l i) (L_Q ((p.1 - 1) / 2)) : ℚ) : ZMod p.1) := by
    have hfun :
        (fun p : Nat.Primes ↦
          let : Fact p.1.Prime := ⟨p.2⟩
          ∑ j ∈ Finset.range (d.degree + 1),
            ((j.factorial : ZMod p.1)⁻¹) *
              ∑ l ∈ Finset.finsuppAntidiag (Finset.range j) d,
                ∏ i ∈ Finset.range j,
                  ((coeff (l i) (L_Q ((p.1 - 1) / 2)) : ℚ) : ZMod p.1)) =
        ∑ j ∈ Finset.range (d.degree + 1),
          (fun p : Nat.Primes ↦ ((j.factorial : ZMod p.1)⁻¹)) *
            ∑ l ∈ Finset.finsuppAntidiag (Finset.range j) d,
              ∏ i ∈ Finset.range j, fun p : Nat.Primes ↦
                let : Fact p.1.Prime := ⟨p.2⟩
                ((coeff (l i) (L_Q ((p.1 - 1) / 2)) : ℚ) : ZMod p.1) := by
      ext p; simp [Finset.sum_apply, Finset.prod_apply]
    rw [hfun, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_exp, one_div, smul_eq_mul, coeff_pow, map_mul, map_sum,
      algebraMap_rat_inv_natCast_kanekoZagierRing (Nat.factorial_ne_zero j)]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ hL_eq (l i)
  rw [hRHS_mk]
  let S : Finset (σ →₀ ℕ) :=
    (Finset.range (d.degree + 1)).biUnion fun j ↦
      (Finset.finsuppAntidiag (Finset.range j) d).biUnion fun l ↦
        (Finset.range j).image l
  let B : ℕ := max d.degree (S.sup fun e ↦ Classical.choose (hL_rep e))
  refine mkKanekoZagier_eq_of_forall_gt B fun p hpB ↦ ?_
  let : Fact p.1.Prime := ⟨p.2⟩
  set N : ℕ := (p.1 - 1) / 2
  have hS_int : ∀ j ∈ Finset.range (d.degree + 1),
      ∀ l ∈ Finset.finsuppAntidiag (Finset.range j) d,
      ∀ i ∈ Finset.range j, coeff (l i) (L_Q N) ∈ pIntegralSubring p.1 := by
    intro j hj l hl i hi
    have hmem : l i ∈ S := Finset.mem_biUnion.mpr
      ⟨j, hj, Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image_of_mem l hi⟩⟩
    have hlt : Classical.choose (hL_rep (l i)) < p.1 :=
      lt_of_le_of_lt (le_trans (Finset.le_sup (f := fun e ↦ Classical.choose (hL_rep e)) hmem)
        (le_max_right _ _)) hpB
    exact Classical.choose_spec (hL_rep (l i)) p.1 hlt
  have hfac_ndvd : ∀ j ∈ Finset.range (d.degree + 1), ¬ p.1 ∣ j.factorial := fun j hj ↦
    not_dvd_factorial_of_lt p.2 (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (lt_of_le_of_lt (le_max_left _ _) hpB))
  let rhsSub : pIntegralSubring p.1 :=
    ∑ j ∈ (Finset.range (d.degree + 1)).attach,
      (⟨(j.1.factorial : ℚ)⁻¹, inv_natCast_mem_pIntegral (hfac_ndvd j.1 j.2)⟩ :
          pIntegralSubring p.1) *
        ∑ l ∈ (Finset.finsuppAntidiag (Finset.range j.1) d).attach,
          ∏ i ∈ (Finset.range j.1).attach,
            ⟨coeff (l.1 i.1) (L_Q N), hS_int j.1 j.2 l.1 l.2 i.1 i.2⟩
  have hrhs_val : (rhsSub : ℚ) = coeff d (F_Q N) := by
    rw [hExp N, formalExp_def, PowerSeries.coeff_subst_eq_sum_range_degree (hL_Q N)]
    have hcoe : (pIntegralSubring p.1).subtype rhsSub =
        ∑ j ∈ (Finset.range (d.degree + 1)).attach,
          PowerSeries.coeff j.1 (PowerSeries.exp ℚ) • coeff d (L_Q N ^ j.1) := by
      simp only [rhsSub, map_sum, map_mul, map_prod, Subring.coe_subtype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coeff_exp, one_div, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
        coeff_pow]
      congr 1
      have hinner :
          (∑ l ∈ (Finset.finsuppAntidiag (Finset.range j.1) d).attach,
            ∏ i ∈ (Finset.range j.1).attach, coeff (l.1 i.1) (L_Q N)) =
          ∑ l ∈ (Finset.finsuppAntidiag (Finset.range j.1) d).attach,
            ∏ i ∈ Finset.range j.1, coeff (l.1 i) (L_Q N) :=
        Finset.sum_congr rfl fun l _ ↦
          Finset.prod_attach (Finset.range j.1) (fun i ↦ coeff (l.1 i) (L_Q N))
      exact hinner.trans (Finset.sum_attach (Finset.finsuppAntidiag (Finset.range j.1) d)
        (fun l ↦ ∏ i ∈ Finset.range j.1, coeff (l i) (L_Q N)))
    exact hcoe.trans (Finset.sum_attach (Finset.range (d.degree + 1))
      (fun j ↦ PowerSeries.coeff j (PowerSeries.exp ℚ) • coeff d (L_Q N ^ j)))
  rw [← hrhs_val]
  change pIntegralToZModHom p.1 rhsSub = _
  simp only [rhsSub, map_sum, map_mul, map_prod]
  have hterm :
      (∑ j ∈ (Finset.range (d.degree + 1)).attach,
        pIntegralToZModHom p.1
            ⟨(j.1.factorial : ℚ)⁻¹, inv_natCast_mem_pIntegral (hfac_ndvd j.1 j.2)⟩ *
          ∑ l ∈ (Finset.finsuppAntidiag (Finset.range j.1) d).attach,
            ∏ i ∈ (Finset.range j.1).attach,
              pIntegralToZModHom p.1
                ⟨coeff (l.1 i.1) (L_Q N), hS_int j.1 j.2 l.1 l.2 i.1 i.2⟩) =
      ∑ j ∈ (Finset.range (d.degree + 1)).attach,
        ((j.1.factorial : ZMod p.1)⁻¹) *
          ∑ l ∈ Finset.finsuppAntidiag (Finset.range j.1) d,
            ∏ i ∈ Finset.range j.1, ((coeff (l i) (L_Q N) : ℚ) : ZMod p.1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    · exact ratCast_inv_natCast_zmod (hfac_ndvd j.1 j.2)
    · have hinner :
          (∑ l ∈ (Finset.finsuppAntidiag (Finset.range j.1) d).attach,
            ∏ i ∈ (Finset.range j.1).attach,
              ((coeff (l.1 i.1) (L_Q N) : ℚ) : ZMod p.1)) =
          ∑ l ∈ (Finset.finsuppAntidiag (Finset.range j.1) d).attach,
            ∏ i ∈ Finset.range j.1, ((coeff (l.1 i) (L_Q N) : ℚ) : ZMod p.1) :=
        Finset.sum_congr rfl fun l _ ↦
          Finset.prod_attach (Finset.range j.1) (fun i ↦ ((coeff (l.1 i) (L_Q N) : ℚ) : ZMod p.1))
      exact hinner.trans (Finset.sum_attach (Finset.finsuppAntidiag (Finset.range j.1) d)
        (fun l ↦ ∏ i ∈ Finset.range j.1, ((coeff (l i) (L_Q N) : ℚ) : ZMod p.1)))
  exact hterm.trans (Finset.sum_attach (Finset.range (d.degree + 1))
    (fun j ↦ ((j.factorial : ZMod p.1)⁻¹) *
      ∑ l ∈ Finset.finsuppAntidiag (Finset.range j) d,
        ∏ i ∈ Finset.range j, ((coeff (l i) (L_Q N) : ℚ) : ZMod p.1)))

end PIntegralTransfer

/-! ### 2. Universal Formal Logarithm of Quadratic Factors -/

section QuadraticFormalLog

/-- Scaling law for two-variable Newton power sums:
$p_n(c a, c^2 b) = c^n p_n(a, b)$ in any commutative ring. -/
theorem twoVarPowerSum_mul_pow {R : Type*} [CommRing R] (c a b : R) (n : ℕ) :
    twoVarPowerSum (c * a) (c ^ 2 * b) n = c ^ n * twoVarPowerSum a b n := by
  suffices h : ∀ m : ℕ,
      twoVarPowerSum (c * a) (c ^ 2 * b) m = c ^ m * twoVarPowerSum a b m ∧
        twoVarPowerSum (c * a) (c ^ 2 * b) (m + 1) =
          c ^ (m + 1) * twoVarPowerSum a b (m + 1) from (h n).1
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [twoVarPowerSum_add_two, twoVarPowerSum_add_two, ih.1, ih.2]; ring

/-- Universal univariate formal logarithm of a quadratic factor over any commutative
$\mathbb{Q}$-algebra $A$:
$\log(1 - e_1 X + e_2 X^2) = -\sum_{n \ge 1} \frac{p_n(e_1, e_2)}{n} X^n$. -/
theorem formalLog_one_sub_add_sq_powerSeries {A : Type*} [CommRing A] [Algebra ℚ A] (e₁ e₂ : A) :
    PowerSeries.logOf
        (1 - PowerSeries.C e₁ * PowerSeries.X + PowerSeries.C e₂ * PowerSeries.X ^ 2) =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else -(algebraMap ℚ A (n : ℚ)⁻¹ * twoVarPowerSum e₁ e₂ n) := by
  let P : PowerSeries A :=
    1 - PowerSeries.C e₁ * PowerSeries.X + PowerSeries.C e₂ * PowerSeries.X ^ 2
  let R : PowerSeries A :=
    PowerSeries.mk fun n ↦
      if n = 0 then 0 else -(algebraMap ℚ A (n : ℚ)⁻¹ * twoVarPowerSum e₁ e₂ n)
  have hP0 : PowerSeries.constantCoeff P = 1 := by simp [P]
  have hP1 : PowerSeries.constantCoeff (P - 1) = 0 := by simp [P]
  have hsubst : PowerSeries.HasSubst (P - 1) := PowerSeries.HasSubst.of_constantCoeff_zero' hP1
  have hP_unit : IsUnit P :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hP0]; exact isUnit_one)
  have : HasUniqueDiv A := .of_module_rat A
  refine PowerSeries.derivative.ext ?_ ?_
  · apply hP_unit.mul_left_cancel
    have hLHS : P * PowerSeries.derivative (PowerSeries.logOf P) = PowerSeries.derivative P := by
      rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hsubst]
      have hlog := congrArg (PowerSeries.substAlgHom hsubst)
        (PowerSeries.derivative_log_mul_one_add_X (A := A))
      simp only [map_mul, map_one, PowerSeries.coe_substAlgHom] at hlog
      have hadd : (1 + PowerSeries.X : PowerSeries A).subst (P - 1) = P := by
        rw [PowerSeries.subst_add hsubst, PowerSeries.subst_X hsubst,
          ← PowerSeries.coe_substAlgHom hsubst, map_one, add_sub_cancel]
      rw [hadd] at hlog
      have hdP : PowerSeries.derivative (P - 1) = PowerSeries.derivative P := by
        rw [map_sub, Derivation.map_one_eq_zero, sub_zero]
      rw [hdP]
      calc
        P * ((PowerSeries.derivative (PowerSeries.log A)).subst (P - 1) *
            PowerSeries.derivative P) =
            ((PowerSeries.derivative (PowerSeries.log A)).subst (P - 1) * P) *
              PowerSeries.derivative P := by ring
        _ = PowerSeries.derivative P := by rw [hlog, one_mul]
    have hdR_coeff : ∀ n : ℕ,
        PowerSeries.coeff n (PowerSeries.derivative R) = -twoVarPowerSum e₁ e₂ (n + 1) := by
      intro n
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hcast : ((n : A) + 1) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) := by simp
      rw [hcast, neg_mul, mul_right_comm, ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one, one_mul]
    have hdP_eq : PowerSeries.derivative P =
        -PowerSeries.C e₁ + PowerSeries.C (2 * e₂) * PowerSeries.X := by
      simp only [P, map_add, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
        PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow,
        smul_eq_mul, map_mul, map_ofNat]
      ring
    rw [hLHS, hdP_eq]
    ext n
    have hmul : P * PowerSeries.derivative R =
        PowerSeries.derivative R - PowerSeries.C e₁ * (PowerSeries.X * PowerSeries.derivative R) +
          PowerSeries.C e₂ * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative R)) := by
      dsimp only [P]; ring
    rw [hmul]
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul]
    rcases n with _ | _ | n
    · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, hdR_coeff 0]; simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, hdR_coeff 1, hdR_coeff 0,
        twoVarPowerSum_add_two e₁ e₂ 0, twoVarPowerSum_one, twoVarPowerSum_zero]
      simp only [PowerSeries.coeff_C, PowerSeries.coeff_X, Nat.succ_ne_zero, ↓reduceIte,
        neg_zero, zero_add, mul_one]
      ring
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, hdR_coeff (n + 2), hdR_coeff (n + 1), hdR_coeff n,
        twoVarPowerSum_add_two e₁ e₂ (n + 1), PowerSeries.coeff_C, PowerSeries.coeff_X,
        ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega : n + 1 + 1 ≠ 1)]
      ring
  · rw [PowerSeries.constantCoeff_logOf hP0]; simp

private lemma coeff_mul_eq_zero_of_lt_degree {σ A : Type*} [CommRing A]
    {f g : MvPowerSeries σ A} {k : ℕ} (hf : constantCoeff f = 0)
    (hg : ∀ d : σ →₀ ℕ, d.degree < k → coeff d g = 0) {d : σ →₀ ℕ} (hd : d.degree < k + 1) :
    coeff d (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : p.1 = 0
  · rw [h1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf, zero_mul]
  · have hpos : 0 < p.1.degree :=
      Nat.pos_of_ne_zero (fun h0 ↦ h1 ((Finsupp.degree_eq_zero_iff p.1).mp h0))
    have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
    rw [hg p.2 (by omega), mul_zero]

private lemma coeff_quadPowerSeries_pow_eq_zero {σ A : Type*} [CommRing A]
    {e₁ e₂ : MvPowerSeries σ A} (he₁ : constantCoeff e₁ = 0) (he₂ : constantCoeff e₂ = 0) :
    ∀ k n : ℕ, ∀ d : σ →₀ ℕ, d.degree < k →
      coeff d (PowerSeries.coeff n
        ((-PowerSeries.C e₁ * PowerSeries.X + PowerSeries.C e₂ * PowerSeries.X ^ 2) ^ k)) = 0 := by
  let g : PowerSeries (MvPowerSeries σ A) :=
    -PowerSeries.C e₁ * PowerSeries.X + PowerSeries.C e₂ * PowerSeries.X ^ 2
  intro k
  induction k with
  | zero => intro n d hd; omega
  | succ k ih =>
    intro n d hd
    change coeff d (PowerSeries.coeff n (g ^ (k + 1))) = 0
    have hsplit : g ^ (k + 1) =
        PowerSeries.C (-e₁) * (PowerSeries.X * g ^ k) +
          PowerSeries.C e₂ * (PowerSeries.X * (PowerSeries.X * g ^ k)) := by
      rw [pow_succ]; dsimp only [g]; simp only [map_neg]; ring
    rw [hsplit, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add]
    have hneg : constantCoeff (-e₁) = 0 := by rw [map_neg, he₁, neg_zero]
    rcases n with _ | _ | n
    · simp only [PowerSeries.coeff_zero_X_mul, mul_zero, map_zero, add_zero]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, map_zero, add_zero]
      exact coeff_mul_eq_zero_of_lt_degree hneg (ih 0) hd
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, coeff_mul_eq_zero_of_lt_degree hneg (ih (n + 1)) hd,
        coeff_mul_eq_zero_of_lt_degree he₂ (ih n) hd, add_zero]

/-- Universal coefficient formula for the multivariate formal logarithm of a quadratic factor
$1 - e_1 + e_2$ with vanishing constant coefficients:
$[X^d]\,\log(1 - e_1 + e_2) = -\sum_{n=1}^{2|d|} n^{-1} [X^d]\,p_n(e_1, e_2)$. -/
theorem coeff_formalLog_one_sub_add {σ A : Type*} [CommRing A] [Algebra ℚ A]
    {e₁ e₂ : MvPowerSeries σ A} (he₁ : constantCoeff e₁ = 0) (he₂ : constantCoeff e₂ = 0)
    (d : σ →₀ ℕ) :
    coeff d (formalLog (1 - e₁ + e₂)) =
      -∑ n ∈ Finset.Icc 1 (2 * d.degree),
        algebraMap ℚ A (n : ℚ)⁻¹ * coeff d (twoVarPowerSum e₁ e₂ n) := by
  let gPoly : Polynomial (MvPowerSeries σ A) :=
    Polynomial.C (-e₁) * Polynomial.X + Polynomial.C e₂ * Polynomial.X ^ 2
  let g : PowerSeries (MvPowerSeries σ A) := (gPoly : PowerSeries (MvPowerSeries σ A))
  have hg_eq : g = -PowerSeries.C e₁ * PowerSeries.X + PowerSeries.C e₂ * PowerSeries.X ^ 2 := by
    simp [g, gPoly]
  have hg0 : PowerSeries.constantCoeff g = 0 := by rw [hg_eq]; simp
  have h1g : 1 + g =
      1 - PowerSeries.C e₁ * PowerSeries.X + PowerSeries.C e₂ * PowerSeries.X ^ 2 := by
    rw [hg_eq]; ring
  have halgC : ∀ q : ℚ, algebraMap ℚ (MvPowerSeries σ A) q = C (algebraMap ℚ A q) := fun q ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ A (MvPowerSeries σ A) q, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hlog := formalLog_one_sub_add_sq_powerSeries e₁ e₂
  rw [← h1g] at hlog
  have hsum_eq :
      (∑ n ∈ Finset.range (2 * d.degree + 1),
        coeff d (PowerSeries.coeff n (PowerSeries.logOf (1 + g)))) =
      -∑ n ∈ Finset.Icc 1 (2 * d.degree),
        algebraMap ℚ A (n : ℚ)⁻¹ * coeff d (twoVarPowerSum e₁ e₂ n) := by
    rw [hlog, ← Finset.sum_neg_distrib]
    have hsplit : Finset.range (2 * d.degree + 1) = insert 0 (Finset.Icc 1 (2 * d.degree)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), PowerSeries.coeff_mk]
    simp only [↓reduceIte, map_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [PowerSeries.coeff_mk, ite_eq_right hn0, map_neg, halgC, coeff_C_mul]
  rw [← hsum_eq]
  have hdeg_gPoly : gPoly.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by
        rw [Polynomial.natDegree_C, zero_add]; exact le_trans Polynomial.natDegree_X_le (by decide))
    · exact le_trans Polynomial.natDegree_mul_le (by
        rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le 2)
  have hsum_pow : ∀ k ≤ d.degree,
      (∑ n ∈ Finset.range (2 * d.degree + 1), PowerSeries.coeff n (g ^ k)) = (-e₁ + e₂) ^ k := by
    intro k hk
    have hcoe : g ^ k = ((gPoly ^ k : Polynomial (MvPowerSeries σ A)) :
        PowerSeries (MvPowerSeries σ A)) := by simp [g]
    have hlt : (gPoly ^ k).natDegree < 2 * d.degree + 1 := by
      calc (gPoly ^ k).natDegree ≤ k * gPoly.natDegree := Polynomial.natDegree_pow_le
        _ ≤ k * 2 := Nat.mul_le_mul_left k hdeg_gPoly
        _ < 2 * d.degree + 1 := by omega
    have heval : Polynomial.eval (1 : MvPowerSeries σ A) (gPoly ^ k) = (-e₁ + e₂) ^ k := by
      simp [gPoly]
    rw [← heval, Polynomial.eval_eq_sum_range' hlt]
    refine Finset.sum_congr rfl fun n _ ↦ by rw [hcoe, Polynomial.coeff_coe, one_pow, mul_one]
  have hcoeff_log_C : ∀ k : ℕ,
      PowerSeries.coeff k (PowerSeries.log (MvPowerSeries σ A)) =
        C (PowerSeries.coeff k (PowerSeries.log A)) := fun k ↦ by
    rw [PowerSeries.coeff_log, PowerSeries.coeff_log]; split_ifs
    · simp
    · exact halgC _
  have hLHS_n : ∀ n ∈ Finset.range (2 * d.degree + 1),
      coeff d (PowerSeries.coeff n (PowerSeries.logOf (1 + g))) =
        ∑ k ∈ Finset.range (d.degree + 1),
          PowerSeries.coeff k (PowerSeries.log A) * coeff d (PowerSeries.coeff n (g ^ k)) := by
    intro n _
    rw [PowerSeries.logOf_eq, add_sub_cancel_left,
      PowerSeries.coeff_subst_eq_sum_range (PowerSeries.log (MvPowerSeries σ A)) hg0 n, map_sum]
    have hterm : ∀ k : ℕ,
        coeff d (PowerSeries.coeff k (PowerSeries.log (MvPowerSeries σ A)) •
          PowerSeries.coeff n (g ^ k)) =
        PowerSeries.coeff k (PowerSeries.log A) * coeff d (PowerSeries.coeff n (g ^ k)) :=
      fun k ↦ by rw [smul_eq_mul, hcoeff_log_C k, coeff_C_mul]
    simp_rw [hterm]
    refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (min (n + 1) (d.degree + 1)))
        (Finset.range_mono (min_le_left _ _)) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm.trans
      (Finset.sum_subset_zero_on_sdiff (Finset.range_mono (min_le_right _ _))
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl))
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      rw [hg_eq, coeff_quadPowerSeries_pow_eq_zero he₁ he₂ k n d (by omega), mul_zero]
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      have hord : PowerSeries.coeff n (g ^ k) = 0 :=
        PowerSeries.coeff_of_lt_order n
          ((Nat.cast_lt.mpr (by omega)).trans_le
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hg0))
      rw [hord, map_zero, mul_zero]
  rw [Finset.sum_congr rfl hLHS_n, Finset.sum_comm]
  have h1e : constantCoeff ((1 - e₁ + e₂) - 1 : MvPowerSeries σ A) = 0 := by simp [he₁, he₂]
  have hsub : (1 - e₁ + e₂ : MvPowerSeries σ A) - 1 = -e₁ + e₂ := by ring
  rw [formalLog_def, PowerSeries.coeff_subst_eq_sum_range_degree h1e, hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [smul_eq_mul, ← Finset.mul_sum, ← map_sum,
    hsum_pow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

end QuadraticFormalLog

/-! ### 3. Primewise Product Formula (Lemma 3.1) -/

section ProductFormula

private noncomputable def ozSeriesField (K : Type*) [Field K] (N : ℕ) :
    MvPowerSeries (Fin 3) K :=
  fun d ↦ ∑ v ∈ heightIndexSet (d 0 + d 1) (d 1) (d 2), truncatedMultipleHarmonicSum K N v

private noncomputable def ozGeom (K : Type*) [Field K] (m : ℕ) : MvPowerSeries (Fin 3) K :=
  fun d ↦ if d 1 = 0 ∧ d 2 = 0 then ((m : K) ^ d 0)⁻¹ else 0

private noncomputable def ozFactor (K : Type*) [Field K] (m : ℕ) : MvPowerSeries (Fin 3) K :=
  1 + C (m : K)⁻¹ * X 1 + C ((m : K) ^ 2)⁻¹ * (X 0 * X 1 * X 2) * ozGeom K m

private lemma ozGeom_mul_one_sub (K : Type*) [Field K] (m : ℕ) :
    ozGeom K m * (1 - C (m : K)⁻¹ * X 0) = 1 := by
  ext d
  have hX0 : (X 0 : MvPowerSeries (Fin 3) K) = monomial (Finsupp.single 0 1) 1 := rfl
  have hmul : ozGeom K m * (1 - C (m : K)⁻¹ * X 0) =
      ozGeom K m - C (m : K)⁻¹ * (monomial (Finsupp.single 0 1) 1 * ozGeom K m) := by
    rw [← hX0]; ring
  rw [hmul, map_sub, coeff_C_mul, coeff_monomial_mul, one_mul, coeff_one]
  set d' : Fin 3 →₀ ℕ := d - Finsupp.single 0 1
  change (if d 1 = 0 ∧ d 2 = 0 then ((m : K) ^ d 0)⁻¹ else 0) -
      (m : K)⁻¹ * (if Finsupp.single (0 : Fin 3) 1 ≤ d then
        if d' 1 = 0 ∧ d' 2 = 0 then ((m : K) ^ d' 0)⁻¹ else 0 else 0) =
    if d = 0 then 1 else 0
  have hd'1 : d' 1 = d 1 := by simp [d']
  have hd'2 : d' 2 = d 2 := by simp [d']
  have hd'0 : d' 0 = d 0 - 1 := by simp [d']
  simp only [hd'1, hd'2, hd'0, Finsupp.single_le_iff]
  by_cases h12 : d 1 = 0 ∧ d 2 = 0
  · rcases h12 with ⟨h1, h2⟩
    by_cases h0 : d 0 = 0
    · have hd0 : d = 0 := by ext i; fin_cases i <;> simp [h0, h1, h2]
      simp [hd0]
    · have hd0 : d ≠ 0 := fun h ↦ h0 (by simp [h])
      have hge1 : 1 ≤ d 0 := Nat.pos_of_ne_zero h0
      simp only [h1, h2, and_self, ↓reduceIte, hge1, ite_eq_right hd0]
      have hpow : (m : K) ^ d 0 = (m : K) ^ (d 0 - 1) * (m : K) := by
        rw [← pow_succ, Nat.sub_add_cancel hge1]
      rw [hpow, mul_inv, mul_comm, sub_self]
  · have hd0 : d ≠ 0 := fun h ↦ h12 ⟨by simp [h], by simp [h]⟩
    simp [h12, hd0]

private lemma ozFactor_mul_one_sub (K : Type*) [Field K] (m : ℕ) :
    ozFactor K m * (1 - C (m : K)⁻¹ * X 0) =
      1 - C (m : K)⁻¹ * (X 0 - X 1) - C ((m : K) ^ 2)⁻¹ * (X 0 * X 1 * (1 - X 2)) := by
  have hsq : (C (m : K)⁻¹ * C (m : K)⁻¹ : MvPowerSeries (Fin 3) K) = C ((m : K) ^ 2)⁻¹ := by
    rw [← map_mul, sq, mul_inv]
  calc
    ozFactor K m * (1 - C (m : K)⁻¹ * X 0)
      = (1 + C (m : K)⁻¹ * X 1) * (1 - C (m : K)⁻¹ * X 0) +
          C ((m : K) ^ 2)⁻¹ * (X 0 * X 1 * X 2) *
            (ozGeom K m * (1 - C (m : K)⁻¹ * X 0)) := by dsimp [ozFactor]; ring
    _ = (1 + C (m : K)⁻¹ * X 1) * (1 - C (m : K)⁻¹ * X 0) +
          C ((m : K) ^ 2)⁻¹ * (X 0 * X 1 * X 2) := by rw [ozGeom_mul_one_sub, mul_one]
    _ = 1 - C (m : K)⁻¹ * (X 0 - X 1) - (C (m : K)⁻¹ * C (m : K)⁻¹) * (X 0 * X 1) +
          C ((m : K) ^ 2)⁻¹ * (X 0 * X 1 * X 2) := by ring
    _ = _ := by rw [hsq]; ring

private lemma coeff_mul_ozGeom {K : Type*} [Field K] (g : MvPowerSeries (Fin 3) K) (m : ℕ)
    (d : Fin 3 →₀ ℕ) :
    coeff d (g * ozGeom K m) =
      ∑ a ∈ Finset.range (d 0 + 1), coeff (d - Finsupp.single 0 a) g * ((m : K) ^ a)⁻¹ := by
  rw [MvPowerSeries.coeff_mul]
  let T : Finset ((Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) :=
    (Finset.range (d 0 + 1)).image fun a ↦ (d - Finsupp.single 0 a, Finsupp.single 0 a)
  have hsub : T ⊆ Finset.antidiagonal d := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have ha' : a ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine Finset.mem_antidiagonal.mpr ?_
    ext i; (fin_cases i <;> simp); omega
  rw [← Finset.sum_subset hsub]
  · symm
    refine Finset.sum_bij (fun a _ ↦ (d - Finsupp.single 0 a, Finsupp.single 0 a))
      (fun a ha ↦ Finset.mem_image_of_mem _ ha)
      (fun a₁ _ a₂ _ h ↦ by simpa using DFunLike.congr_fun (congrArg Prod.snd h) 0)
      (fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩)
      (fun a _ ↦ ?_)
    change _ = coeff (d - Finsupp.single 0 a) g *
      (if (Finsupp.single (0 : Fin 3) a) 1 = 0 ∧ (Finsupp.single (0 : Fin 3) a) 2 = 0 then
        ((m : K) ^ (Finsupp.single (0 : Fin 3) a) 0)⁻¹ else 0)
    simp
  · intro p hp hnot
    rw [Finset.mem_antidiagonal] at hp
    have hne : ¬ (p.2 1 = 0 ∧ p.2 2 = 0) := by
      rintro ⟨h1, h2⟩
      set a := p.2 0
      have hp2 : p.2 = Finsupp.single 0 a := by ext i; fin_cases i <;> simp [a, h1, h2]
      have hle : a ≤ d 0 := by
        have := DFunLike.congr_fun hp 0; simp only [Finsupp.add_apply] at this; omega
      have hp1 : p.1 = d - Finsupp.single 0 a := by
        ext i; have hi := DFunLike.congr_fun hp i
        rw [Finsupp.add_apply, hp2] at hi
        fin_cases i <;> simp at hi ⊢ <;> omega
      exact hnot (Finset.mem_image.mpr
        ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), Prod.ext hp1.symm hp2.symm⟩)
    change coeff p.1 g * (if p.2 1 = 0 ∧ p.2 2 = 0 then ((m : K) ^ p.2 0)⁻¹ else 0) = 0
    simp only [hne, ↓reduceIte, mul_zero]

private lemma indexWeight_snoc {r : ℕ} (w : Fin r → ℕ) (j : ℕ) :
    indexWeight (Fin.snoc w j) = indexWeight w + j := by
  simp only [indexWeight_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma indexHeight_snoc {r : ℕ} (w : Fin r → ℕ) (j : ℕ) :
    indexHeight (Fin.snoc w j) = indexHeight w + if 2 ≤ j then 1 else 0 := by
  simp only [indexHeight_def, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]

private lemma snoc_init_eq_of_last {r : ℕ} {v : Fin (r + 1) → ℕ} {j : ℕ}
    (hlast : v (Fin.last r) = j) : Fin.snoc (Fin.init v) j = v := by
  ext i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> simp [Fin.init, hlast]

private lemma sum_heightIndexSet_filter_last {K : Type*} [Field K] {N r k h j h' : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hh : h = h' + if 2 ≤ j then 1 else 0) :
    (∑ v ∈ (heightIndexSet k (r + 1) h).filter (fun v ↦ v (Fin.last r) = j),
        truncatedMultipleHarmonicSum K N (Fin.init v) * (((N + 1 : K) ^ v (Fin.last r))⁻¹)) =
      (∑ w ∈ heightIndexSet (k - j) r h', truncatedMultipleHarmonicSum K N w) *
        (((N + 1 : K) ^ j)⁻¹) := by
  rw [Finset.sum_mul]
  symm
  refine Finset.sum_bij (fun w _ ↦ Fin.snoc w j) ?_ ?_ ?_ ?_
  · intro w hw
    rcases mem_heightIndexSet_iff.mp hw with ⟨hge, hsum, hht⟩
    rw [Finset.mem_filter, mem_heightIndexSet_iff]
    refine ⟨⟨fun i ↦ Fin.lastCases (by simpa using hj) (fun i₀ ↦ by simpa using hge i₀) i,
      ?_, ?_⟩, by simp⟩
    · rw [← indexWeight_def, indexWeight_snoc, indexWeight_def, hsum]; omega
    · rw [indexHeight_snoc, hht, hh]
  · intro w₁ _ w₂ _ heq; ext i; simpa using congrFun heq i.castSucc
  · intro v hv
    rw [Finset.mem_filter, mem_heightIndexSet_iff] at hv
    rcases hv with ⟨⟨hge, hsum, hht⟩, hlast⟩
    refine ⟨Fin.init v, mem_heightIndexSet_iff.mpr ⟨fun i ↦ hge i.castSucc, ?_, ?_⟩,
      snoc_init_eq_of_last hlast⟩
    · rw [Fin.sum_univ_castSucc, hlast] at hsum; simp only [Fin.init]; omega
    · have hsn := indexHeight_snoc (Fin.init v) j
      rw [snoc_init_eq_of_last hlast, hht, hh] at hsn; omega
  · intro w _; rw [Fin.init_snoc, Fin.snoc_last]

private lemma ozSeriesField_zero (K : Type*) [Field K] : ozSeriesField K 0 = 1 := by
  ext d
  change (∑ v ∈ heightIndexSet (d 0 + d 1) (d 1) (d 2), truncatedMultipleHarmonicSum K 0 v) =
    coeff d 1
  rw [MvPowerSeries.coeff_one]
  by_cases hd1 : d 1 = 0
  · by_cases hd2 : d 2 = 0
    · by_cases hd0 : d 0 = 0
      · have hd : d = 0 := by ext i; fin_cases i <;> simp [hd0, hd1, hd2]
        rw [ite_eq_left hd, hd0, hd1, hd2, add_zero, heightIndexSet_zero_eq_singleton,
          Finset.sum_singleton, truncatedMultipleHarmonicSum_depth_zero]
      · have hd : d ≠ 0 := fun h ↦ hd0 (by simp [h])
        rw [ite_eq_right hd, hd1, hd2, add_zero, heightIndexSet_zero_eq_empty_of_ne hd0,
          Finset.sum_empty]
    · have hd : d ≠ 0 := fun h ↦ hd2 (by simp [h])
      rw [ite_eq_right hd, hd1, heightIndexSet_eq_empty_of_gt (by omega), Finset.sum_empty]
  · have hd : d ≠ 0 := fun h ↦ hd1 (by simp [h])
    rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun v _ ↦ truncatedMultipleHarmonicSum_zero_of_pos K (by omega) v

private lemma ozSeriesField_succ (K : Type*) [Field K] (N : ℕ) :
    ozSeriesField K (N + 1) = ozSeriesField K N * ozFactor K (N + 1) := by
  ext d
  have hmul : ozSeriesField K N * ozFactor K (N + 1) =
      ozSeriesField K N +
        C ((N + 1 : ℕ) : K)⁻¹ * (monomial (Finsupp.single 1 1) 1 * ozSeriesField K N) +
        C (((N + 1 : ℕ) : K) ^ 2)⁻¹ *
          ((monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 *
            ozSeriesField K N) * ozGeom K (N + 1)) := by
    have hX1 : (X 1 : MvPowerSeries (Fin 3) K) = monomial (Finsupp.single 1 1) 1 := rfl
    have h012 : (X 0 * X 1 * X 2 : MvPowerSeries (Fin 3) K) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
      simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial]
    dsimp only [ozFactor]; rw [h012, hX1]; ring
  rw [hmul, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_monomial_mul, one_mul,
    coeff_mul_ozGeom]
  simp only [Finsupp.single_le_iff]
  have hmon : ∀ a : ℕ,
      coeff (d - Finsupp.single 0 a)
        (monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 *
          ozSeriesField K N) =
      if a + 1 ≤ d 0 ∧ 1 ≤ d 1 ∧ 1 ≤ d 2 then
        coeff (d - Finsupp.single 0 (a + 1) - Finsupp.single 1 1 - Finsupp.single 2 1)
          (ozSeriesField K N)
      else 0 := fun a ↦ by
    rw [coeff_monomial_mul, one_mul]
    have hle : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1 ≤
        d - Finsupp.single 0 a ↔ a + 1 ≤ d 0 ∧ 1 ≤ d 1 ∧ 1 ≤ d 2 := by
      rw [Finsupp.le_def]
      exact ⟨fun h ↦ ⟨by have := h 0; simp at this; omega, by have := h 1; simp at this; omega,
          by have := h 2; simp at this; omega⟩,
        fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simp <;> omega⟩
    by_cases hcond : a + 1 ≤ d 0 ∧ 1 ≤ d 1 ∧ 1 ≤ d 2
    · rw [ite_eq_left (hle.mpr hcond), ite_eq_left hcond]
      refine congrArg (fun e ↦ coeff e (ozSeriesField K N)) ?_
      ext i; (fin_cases i <;> simp); omega
    · rw [ite_eq_right (mt hle.mp hcond), ite_eq_right hcond]
  simp_rw [hmon]
  change (∑ v ∈ heightIndexSet (d 0 + d 1) (d 1) (d 2),
      truncatedMultipleHarmonicSum K (N + 1) v) = _
  rcases Nat.eq_zero_or_pos (d 1) with hd1 | hd1_pos
  · have hno1 : ¬ 1 ≤ d 1 := by omega
    simp only [hno1, ↓reduceIte, mul_zero, add_zero, false_and, and_false, zero_mul,
      Finset.sum_const_zero]
    change _ = ∑ v ∈ heightIndexSet (d 0 + d 1) (d 1) (d 2), truncatedMultipleHarmonicSum K N v
    generalize hr : d 1 = r at hd1 ⊢; subst hd1
    exact Finset.sum_congr rfl fun v _ ↦ by simp
  · obtain ⟨r, hr⟩ : ∃ r, d 1 = r + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hsplit :
        (∑ v ∈ heightIndexSet (d 0 + (r + 1)) (r + 1) (d 2),
          truncatedMultipleHarmonicSum K (N + 1) v) =
        (∑ v ∈ heightIndexSet (d 0 + (r + 1)) (r + 1) (d 2),
          truncatedMultipleHarmonicSum K N v) +
        ∑ v ∈ heightIndexSet (d 0 + (r + 1)) (r + 1) (d 2),
          truncatedMultipleHarmonicSum K N (Fin.init v) *
            (((N + 1 : K) ^ v (Fin.last r))⁻¹) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [truncatedMultipleHarmonicSum_succ_depth_succ, div_eq_mul_inv]
    have hLHS_r :
        (∑ v ∈ heightIndexSet (d 0 + d 1) (d 1) (d 2),
          truncatedMultipleHarmonicSum K (N + 1) v) =
        ∑ v ∈ heightIndexSet (d 0 + (r + 1)) (r + 1) (d 2),
          truncatedMultipleHarmonicSum K (N + 1) v := by rw [hr]
    have hRHS_base :
        coeff d (ozSeriesField K N) =
          ∑ v ∈ heightIndexSet (d 0 + (r + 1)) (r + 1) (d 2),
            truncatedMultipleHarmonicSum K N v := by
      change (∑ v ∈ heightIndexSet (d 0 + d 1) (d 1) (d 2), _) = _; rw [hr]
    rw [hLHS_r, hsplit, hRHS_base, ite_eq_left (by omega : 1 ≤ d 1), add_assoc]
    congr 1
    have hmaps : ∀ v ∈ heightIndexSet (d 0 + (r + 1)) (r + 1) (d 2),
        v (Fin.last r) ∈ Finset.Icc 1 (d 0 + 1) := by
      intro v hv
      rcases mem_heightIndexSet_iff.mp hv with ⟨hge, hsum, _⟩
      rw [Fin.sum_univ_castSucc] at hsum
      have hinit : r ≤ ∑ i : Fin r, v i.castSucc := calc
        r = ∑ _ : Fin r, 1 := by simp
        _ ≤ ∑ i : Fin r, v i.castSucc := Finset.sum_le_sum fun i _ ↦ hge i.castSucc
      exact Finset.mem_Icc.mpr ⟨hge (Fin.last r), by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hIcc : Finset.Icc 1 (d 0 + 1) = insert 1 (Finset.Icc 2 (d 0 + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hfiber1 :
        (∑ v ∈ (heightIndexSet (d 0 + (r + 1)) (r + 1) (d 2)).filter
            (fun v ↦ v (Fin.last r) = 1),
          truncatedMultipleHarmonicSum K N (Fin.init v) *
            (((N + 1 : K) ^ v (Fin.last r))⁻¹)) =
        ((N + 1 : ℕ) : K)⁻¹ * coeff (d - Finsupp.single 1 1) (ozSeriesField K N) := by
      rw [sum_heightIndexSet_filter_last (h' := d 2) (by omega) (by omega) (by simp)]
      have hcoeff1 :
          coeff (d - Finsupp.single 1 1) (ozSeriesField K N) =
            ∑ w ∈ heightIndexSet (d 0 + (r + 1) - 1) r (d 2),
              truncatedMultipleHarmonicSum K N w := by
        set e : Fin 3 →₀ ℕ := d - Finsupp.single 1 1
        change (∑ w ∈ heightIndexSet (e 0 + e 1) (e 1) (e 2), _) = _
        have h0 : e 0 = d 0 := by simp [e]
        have h1 : e 1 = r := by simp [e, hr]
        have h2 : e 2 = d 2 := by simp [e]
        rw [h0, h1, h2, show d 0 + (r + 1) - 1 = d 0 + r by omega]
      rw [hcoeff1, pow_one, mul_comm, Nat.cast_add, Nat.cast_one]
    rw [hfiber1]
    congr 1
    rcases Nat.eq_zero_or_pos (d 2) with hd2 | hd2_pos
    · have hno2 : ¬ 1 ≤ d 2 := by omega
      simp only [hno2, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun v hv ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [Finset.mem_filter, mem_heightIndexSet_iff] at hv
      have hht0 := indexHeight_eq_zero_iff.mp (hd2 ▸ hv.1.2.2) (Fin.last r)
      omega
    · obtain ⟨h, hh⟩ : ∃ h, d 2 = h + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [Finset.mul_sum, Finset.sum_range_succ,
        ite_eq_right (by omega : ¬ (d 0 + 1 ≤ d 0 ∧ 1 ≤ d 1 ∧ 1 ≤ d 2)), zero_mul, mul_zero,
        add_zero]
      symm
      refine Finset.sum_bij (fun a _ ↦ a + 2)
        (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
        (fun _ _ _ _ heq ↦ by omega)
        (fun j hj ↦ ⟨j - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun a ha ↦ ?_)
      have ha_lt : a < d 0 := Finset.mem_range.mp ha
      rw [ite_eq_left (by omega : a + 1 ≤ d 0 ∧ 1 ≤ d 1 ∧ 1 ≤ d 2),
        sum_heightIndexSet_filter_last (h' := h) (by omega) (by omega) (by simp [hh])]
      have hcoeffA :
          coeff (d - Finsupp.single 0 (a + 1) - Finsupp.single 1 1 - Finsupp.single 2 1)
            (ozSeriesField K N) =
          ∑ w ∈ heightIndexSet (d 0 + (r + 1) - (a + 2)) r h,
            truncatedMultipleHarmonicSum K N w := by
        set e : Fin 3 →₀ ℕ :=
          d - Finsupp.single 0 (a + 1) - Finsupp.single 1 1 - Finsupp.single 2 1
        change (∑ w ∈ heightIndexSet (e 0 + e 1) (e 1) (e 2), _) = _
        have h0 : e 0 = d 0 - (a + 1) := by simp [e]
        have h1 : e 1 = r := by simp [e, hr]
        have h2 : e 2 = h := by simp [e, hh]
        rw [h0, h1, h2, show d 0 + (r + 1) - (a + 2) = d 0 - (a + 1) + r by omega]
      rw [hcoeffA, Nat.cast_add, Nat.cast_one, add_comm a 2, pow_add, mul_inv]
      ring

private lemma ozSeriesField_eq_prod_ozFactor (K : Type*) [Field K] (N : ℕ) :
    ozSeriesField K N = ∏ m ∈ Finset.Icc 1 N, ozFactor K m := by
  induction N with
  | zero => simp [ozSeriesField_zero]
  | succ N ih => rw [ozSeriesField_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos N)]

private lemma ozSeriesField_mul_prod_one_sub (K : Type*) [Field K] (N : ℕ) :
    ozSeriesField K N * ∏ m ∈ Finset.Icc 1 N, (1 - C (m : K)⁻¹ * X 0) =
      ∏ m ∈ Finset.Icc 1 N,
        (1 - C (m : K)⁻¹ * (X 0 - X 1) - C ((m : K) ^ 2)⁻¹ * (X 0 * X 1 * (1 - X 2))) := by
  rw [ozSeriesField_eq_prod_ozFactor, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ ↦ ozFactor_mul_one_sub K m

private lemma ozSeriesField_mul_prod_poly (K : Type*) [Field K] (N : ℕ)
    (hN : ∀ m ∈ Finset.Icc 1 N, (m : K) ≠ 0) :
    ozSeriesField K N * ∏ m ∈ Finset.Icc 1 N, (C (m : K) * (C (m : K) - X 0)) =
      ∏ m ∈ Finset.Icc 1 N,
        (C (m : K) ^ 2 - (X 0 - X 1) * C (m : K) - X 0 * X 1 * (1 - X 2)) := by
  have h1 := congrArg (· * ∏ m ∈ Finset.Icc 1 N, C ((m : K) ^ 2))
    (ozSeriesField_mul_prod_one_sub K N)
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at h1
  refine (congrArg (ozSeriesField K N * ·)
      (Finset.prod_congr rfl fun m hm ↦ ?_)).symm.trans
    (h1.trans (Finset.prod_congr rfl fun m hm ↦ ?_))
  · have hm0 : (m : K) ≠ 0 := hN m hm
    have hinv : (C (m : K)⁻¹ * C ((m : K) ^ 2) : MvPowerSeries (Fin 3) K) = C (m : K) := by
      rw [← map_mul, sq, inv_mul_cancel_left₀ hm0]
    calc
      ((1 : MvPowerSeries (Fin 3) K) - C (m : K)⁻¹ * X 0) * C ((m : K) ^ 2)
        = C ((m : K) ^ 2) - (C (m : K)⁻¹ * C ((m : K) ^ 2)) * X 0 := by ring
      _ = C (m : K) ^ 2 - C (m : K) * X 0 := by rw [hinv, map_pow]
      _ = C (m : K) * (C (m : K) - X 0) := by ring
  · have hm0 : (m : K) ≠ 0 := hN m hm
    have hinv1 : (C (m : K)⁻¹ * C ((m : K) ^ 2) : MvPowerSeries (Fin 3) K) = C (m : K) := by
      rw [← map_mul, sq, inv_mul_cancel_left₀ hm0]
    have hinv2 : (C ((m : K) ^ 2)⁻¹ * C ((m : K) ^ 2) : MvPowerSeries (Fin 3) K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hm0), map_one]
    calc
      ((1 : MvPowerSeries (Fin 3) K) - C (m : K)⁻¹ * (X 0 - X 1) -
          C ((m : K) ^ 2)⁻¹ * (X 0 * X 1 * (1 - X 2))) * C ((m : K) ^ 2)
        = C ((m : K) ^ 2) - (X 0 - X 1) * (C (m : K)⁻¹ * C ((m : K) ^ 2)) -
            X 0 * X 1 * (1 - X 2) * (C ((m : K) ^ 2)⁻¹ * C ((m : K) ^ 2)) := by ring
      _ = C (m : K) ^ 2 - (X 0 - X 1) * C (m : K) - X 0 * X 1 * (1 - X 2) := by
          rw [hinv1, hinv2, map_pow, mul_one]

private lemma ozSeriesPrime_eq_ozSeriesField (p : ℕ) [Fact p.Prime] :
    ozSeriesPrime p = ozSeriesField (ZMod p) ((p - 1) / 2) := by
  ext d; rw [coeff_ozSeriesPrime, heightSumPrime_def]; rfl

private lemma ozSeriesRat_eq_ozSeriesField (N : ℕ) :
    ozSeriesRat N = ozSeriesField ℚ N := by
  ext d; rw [coeff_ozSeriesRat, heightSumRat_def]; rfl

private lemma isUnit_C_mul_C_sub_X {K : Type*} [Field K] {m : ℕ} (hm : (m : K) ≠ 0) :
    IsUnit (C (m : K) * (C (m : K) - X 0) : MvPowerSeries (Fin 3) K) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp [mul_ne_zero hm hm]

private lemma natCast_zmod_ne_zero_of_mem_half {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : m ∈ Finset.Icc 1 ((p - 1) / 2)) : (m : ZMod p) ≠ 0 := by
  intro h0
  rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
  have hlt : m < p := by have := hp.out.two_le; omega
  exact not_dvd_of_pos_of_lt (by omega) hlt ((ZMod.natCast_eq_zero_iff m p).mp h0)

/-- **Primewise product formula for $F_p(x, y, u)$ in $(\mathbb{Z}/p\mathbb{Z})[[x, y, u]]$**:
for every prime $p$,
$F_p(x, y, u) = \prod_{m=1}^{(p-1)/2} \frac{m^2 - (x - y) m - x y (1 - u)}{m (m - x)}$. -/
theorem ozSeriesPrime_eq_prod (p : ℕ) [Fact p.Prime] :
    ozSeriesPrime p =
      ∏ m ∈ Finset.Icc 1 ((p - 1) / 2),
        (C (m : ZMod p) ^ 2 - (X 0 - X 1) * C (m : ZMod p) - X 0 * X 1 * (1 - X 2)) *
          Ring.inverse (C (m : ZMod p) * (C (m : ZMod p) - X 0)) := by
  have hunit : IsUnit (∏ m ∈ Finset.Icc 1 ((p - 1) / 2),
      (C (m : ZMod p) * (C (m : ZMod p) - X 0) : MvPowerSeries (Fin 3) (ZMod p))) :=
    IsUnit.prod_iff.mpr fun m hm ↦ isUnit_C_mul_C_sub_X (natCast_zmod_ne_zero_of_mem_half hm)
  apply hunit.mul_right_cancel
  rw [ozSeriesPrime_eq_ozSeriesField,
    ozSeriesField_mul_prod_poly (ZMod p) ((p - 1) / 2)
      (fun _ hm ↦ natCast_zmod_ne_zero_of_mem_half hm),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  symm
  rw [mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_C_mul_C_sub_X (natCast_zmod_ne_zero_of_mem_half hm)),
    mul_one]

/-- **Factored $(\alpha, \beta)$ cleared-denominator product formula for $F_p(x, y, u)$**:
in any commutative ring $S$ receiving $\varphi : (\mathbb{Z}/p\mathbb{Z})[[x, y, u]] \to S$ with
$\alpha + \beta = \varphi(x - y)$ and $\alpha\beta = \varphi(-xy(1 - u))$,
$\varphi(F_p(x, y, u)) \prod_{m=1}^{(p-1)/2} m(m - \varphi(x))
  = \prod_{m=1}^{(p-1)/2} (m - \alpha)(m - \beta)$. -/
theorem ozSeriesPrime_mul_prod_eq_alpha_beta (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] (φ : MvPowerSeries (Fin 3) (ZMod p) →+* S) {α β : S}
    (hsum : α + β = φ (X 0 - X 1)) (hprod : α * β = φ (-(X 0 * X 1 * (1 - X 2)))) :
    φ (ozSeriesPrime p) *
        ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), φ (C (m : ZMod p) * (C (m : ZMod p) - X 0)) =
      ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), ((m : S) - α) * ((m : S) - β) := by
  rw [← map_prod, ← map_mul, ozSeriesPrime_eq_ozSeriesField,
    ozSeriesField_mul_prod_poly (ZMod p) ((p - 1) / 2)
      (fun _ hm ↦ natCast_zmod_ne_zero_of_mem_half hm),
    map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hCm : φ (C (m : ZMod p)) = (m : S) := by simp
  have hneg : φ (X 0 * X 1 * (1 - X 2)) = -(α * β) := by rw [hprod, map_neg, neg_neg]
  rw [map_sub, map_sub, map_pow, map_mul, hCm, ← hsum, hneg]; ring

/-- **Factored $(\alpha, \beta)$ inverse-product formula for $F_p(x, y, u)$**:
in any commutative ring $S$ receiving $\varphi : (\mathbb{Z}/p\mathbb{Z})[[x, y, u]] \to S$ with
$\alpha + \beta = \varphi(x - y)$ and $\alpha\beta = \varphi(-xy(1 - u))$,
$\varphi(F_p(x, y, u)) =
  \prod_{m=1}^{(p-1)/2} \frac{(m - \alpha)(m - \beta)}{m(m - \varphi(x))}$. -/
theorem ozSeriesPrime_eq_prod_alpha_beta (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] (φ : MvPowerSeries (Fin 3) (ZMod p) →+* S) {α β : S}
    (hsum : α + β = φ (X 0 - X 1)) (hprod : α * β = φ (-(X 0 * X 1 * (1 - X 2)))) :
    φ (ozSeriesPrime p) =
      ∏ m ∈ Finset.Icc 1 ((p - 1) / 2),
        (((m : S) - α) * ((m : S) - β)) * Ring.inverse ((m : S) * ((m : S) - φ (X 0))) := by
  have hCm : ∀ m : ℕ, φ (C (m : ZMod p) * (C (m : ZMod p) - X 0)) =
      (m : S) * ((m : S) - φ (X 0)) := fun m ↦ by simp
  have hunitS : ∀ m ∈ Finset.Icc 1 ((p - 1) / 2),
      IsUnit ((m : S) * ((m : S) - φ (X 0))) := fun m hm ↦ by
    rw [← hCm m]
    exact (isUnit_C_mul_C_sub_X (natCast_zmod_ne_zero_of_mem_half hm)).map φ
  apply (IsUnit.prod_iff.mpr hunitS).mul_right_cancel
  rw [← Finset.prod_mul_distrib]
  have hLHS :
      φ (ozSeriesPrime p) * ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), ((m : S) * ((m : S) - φ (X 0))) =
        ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), ((m : S) - α) * ((m : S) - β) := by
    simpa only [hCm] using ozSeriesPrime_mul_prod_eq_alpha_beta p φ hsum hprod
  rw [hLHS]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  symm; rw [mul_assoc, Ring.inverse_mul_cancel _ (hunitS m hm), mul_one]

end ProductFormula

/-! ### 4. Theorem 1.2: Ohno--Zagier Type Relation -/

section OhnoZagierRelation

noncomputable section

/-- Rational truncated formal logarithm exponent
$\sum_{n \ge 1} \frac{H_N^{(\mathbb{Q})}(n)}{n} (x^n - \alpha^n - \beta^n) \in
\mathbb{Q}[[x, y, u]]$. -/
def ozLogExponentRat (N : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  fun d ↦
    if d 0 + d 1 = 0 then 0
    else ((d 0 + d 1 : ℕ) : ℚ)⁻¹ *
      truncatedMultipleHarmonicSum ℚ N ![d 0 + d 1] *
      coeff d (ozPolyTerm (R := ℚ) (d 0 + d 1))

@[simp] theorem coeff_ozLogExponentRat (N : ℕ) (d : Fin 3 →₀ ℕ) :
    coeff d (ozLogExponentRat N) =
      if d 0 + d 1 = 0 then 0
      else ((d 0 + d 1 : ℕ) : ℚ)⁻¹ *
        truncatedMultipleHarmonicSum ℚ N ![d 0 + d 1] *
        coeff d (ozPolyTerm (R := ℚ) (d 0 + d 1)) := (rfl)

@[simp] theorem constantCoeff_ozLogExponentRat (N : ℕ) :
    constantCoeff (ozLogExponentRat N) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ozLogExponentRat]; simp

private lemma formalLog_prod {σ A ι : Type*} [CommRing A] [Algebra ℚ A] (s : Finset ι)
    (f : ι → MvPowerSeries σ A) (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    formalLog (∏ i ∈ s, f i) = ∑ i ∈ s, formalLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      formalLog_mul (hf a (Finset.mem_insert_self a s))
        (by rw [map_prod]; exact Finset.prod_eq_one fun i hi ↦
          hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Formal logarithm of the rational truncated Ohno--Zagier series `ozSeriesRat N`. -/
theorem formalLog_ozSeriesRat (N : ℕ) :
    formalLog (ozSeriesRat N) = ozLogExponentRat N := by
  have hprod := ozSeriesField_mul_prod_one_sub ℚ N
  rw [← ozSeriesRat_eq_ozSeriesField] at hprod
  have hlog := congrArg formalLog hprod
  have hc1 : ∀ m ∈ Finset.Icc 1 N,
      constantCoeff (1 - C (m : ℚ)⁻¹ * X 0 : MvPowerSeries (Fin 3) ℚ) = 1 := fun _ _ ↦ by simp
  have hc2 : ∀ m ∈ Finset.Icc 1 N,
      constantCoeff (1 - C (m : ℚ)⁻¹ * (X 0 - X 1) -
        C ((m : ℚ) ^ 2)⁻¹ * (X 0 * X 1 * (1 - X 2)) : MvPowerSeries (Fin 3) ℚ) = 1 :=
    fun _ _ ↦ by simp
  have hcprod1 : constantCoeff (∏ m ∈ Finset.Icc 1 N,
      (1 - C (m : ℚ)⁻¹ * X 0 : MvPowerSeries (Fin 3) ℚ)) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one hc1
  rw [formalLog_mul (constantCoeff_ozSeriesRat N) hcprod1, formalLog_prod _ _ hc1,
    formalLog_prod _ _ hc2] at hlog
  have hlog_eq :
      formalLog (ozSeriesRat N) =
        ∑ m ∈ Finset.Icc 1 N,
          (formalLog (1 - C (m : ℚ)⁻¹ * (X 0 - X 1) +
              C ((m : ℚ) ^ 2)⁻¹ * (-(X 0 * X 1 * (1 - X 2)))) -
            formalLog (1 - C (m : ℚ)⁻¹ * X 0 + 0)) := by
    rw [Finset.sum_sub_distrib, eq_sub_iff_add_eq]
    have hA :
        (∑ m ∈ Finset.Icc 1 N, formalLog (1 - C (m : ℚ)⁻¹ * X 0 + 0 : MvPowerSeries (Fin 3) ℚ)) =
          ∑ m ∈ Finset.Icc 1 N, formalLog (1 - C (m : ℚ)⁻¹ * X 0) :=
      Finset.sum_congr rfl fun m _ ↦ congrArg formalLog (add_zero _)
    have hB :
        (∑ m ∈ Finset.Icc 1 N,
          formalLog (1 - C (m : ℚ)⁻¹ * (X 0 - X 1) +
            C ((m : ℚ) ^ 2)⁻¹ * (-(X 0 * X 1 * (1 - X 2))) : MvPowerSeries (Fin 3) ℚ)) =
        ∑ m ∈ Finset.Icc 1 N,
          formalLog (1 - C (m : ℚ)⁻¹ * (X 0 - X 1) -
            C ((m : ℚ) ^ 2)⁻¹ * (X 0 * X 1 * (1 - X 2))) :=
      Finset.sum_congr rfl fun m _ ↦ congrArg formalLog (by ring)
    rw [hA, hB]; exact hlog
  ext d
  rw [hlog_eq, map_sum, coeff_ozLogExponentRat]
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      coeff d (formalLog (1 - C (m : ℚ)⁻¹ * (X 0 - X 1) +
          C ((m : ℚ) ^ 2)⁻¹ * (-(X 0 * X 1 * (1 - X 2)))) -
        formalLog (1 - C (m : ℚ)⁻¹ * X 0 + 0)) =
      ∑ n ∈ Finset.Icc 1 (2 * d.degree),
        (n : ℚ)⁻¹ * ((m : ℚ) ^ n)⁻¹ * coeff d (ozPolyTerm (R := ℚ) n) := by
    intro m _
    rw [map_sub, coeff_formalLog_one_sub_add (by simp) (by simp),
      coeff_formalLog_one_sub_add (by simp) (by simp), sub_neg_eq_add, neg_add_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hpow2 : C ((m : ℚ) ^ 2)⁻¹ = (C (m : ℚ)⁻¹ : MvPowerSeries (Fin 3) ℚ) ^ 2 := by
      rw [← map_pow, inv_pow]
    have hpowN : (C (m : ℚ)⁻¹ : MvPowerSeries (Fin 3) ℚ) ^ n = C (((m : ℚ) ^ n)⁻¹) := by
      rw [← map_pow, inv_pow]
    rw [Algebra.algebraMap_self, RingHom.id_apply, twoVarPowerSum_zero_right _ hn1, mul_pow,
      hpow2, twoVarPowerSum_mul_pow, hpowN, coeff_C_mul, coeff_C_mul, ozPolyTerm_def, map_sub]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hsum_m : ∀ n ∈ Finset.Icc 1 (2 * d.degree),
      (∑ m ∈ Finset.Icc 1 N,
        (n : ℚ)⁻¹ * ((m : ℚ) ^ n)⁻¹ * coeff d (ozPolyTerm (R := ℚ) n)) =
      (n : ℚ)⁻¹ * truncatedMultipleHarmonicSum ℚ N ![n] * coeff d (ozPolyTerm (R := ℚ) n) := by
    intro n _
    rw [truncatedMultipleHarmonicSum_depth_one]
    simp only [Matrix.cons_val_zero, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl hsum_m]
  have hdeg_le : d 0 + d 1 ≤ 2 * d.degree := by
    have hdeg : d.degree = d 0 + d 1 + d 2 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    omega
  split_ifs with h0
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [coeff_ozPolyTerm_eq_zero_of_ne (by omega), mul_zero]
  · rw [Finset.sum_eq_single (d 0 + d 1)]
    · intro n _ hne; rw [coeff_ozPolyTerm_eq_zero_of_ne hne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hdeg_le⟩) hnot

/-- Rational truncated Ohno--Zagier exponential identity:
`ozSeriesRat N = MvPowerSeries.formalExp (ozLogExponentRat N)`. -/
theorem ozSeriesRat_eq_formalExp (N : ℕ) :
    ozSeriesRat N = formalExp (ozLogExponentRat N) := by
  rw [← formalLog_ozSeriesRat N, formalExp_formalLog (constantCoeff_ozSeriesRat N)]

/-- **Ohno--Zagier type generating series relation for level-two finite multiple zeta values**:
$$1 + \sum_{k \ge r \ge 1} \sum_{h = 0}^r S(k, r, h)\, x^{k-r} y^r u^h =
  \exp\!\left(\sum_{n \ge 1} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}
    (x^n - \alpha^n - \beta^n)\right)$$
in $\mathcal{A}[[x, y, u]]$, where $\alpha + \beta = x - y$ and $\alpha\beta = -xy(1 - u)$. -/
theorem ozSeries_eq_formalExp : ozSeries = formalExp ozLogExponent := by
  refine mvPowerSeries_formalExp_transfer_kanekoZagier
    ozSeriesRat ozLogExponentRat ozSeries ozLogExponent
    constantCoeff_ozLogExponentRat constantCoeff_ozLogExponent ozSeriesRat_eq_formalExp
    ?_ ?_ ?_
  · intro d
    rw [coeff_ozSeries_eq_mkKanekoZagier]
    refine congrArg mkKanekoZagier (funext fun p ↦ ?_)
    let : Fact p.1.Prime := ⟨p.2⟩
    rw [coeff_ozSeriesPrime, coeff_ozSeriesRat, heightSumPrime_def, heightSumRat_def]
    have hlt : (p.1 - 1) / 2 < p.1 := by have := p.2.two_le; omega
    let sumSub : pIntegralSubring p.1 :=
      ∑ v ∈ heightIndexSet (d 0 + d 1) (d 1) (d 2),
        ⟨truncatedMultipleHarmonicSum ℚ ((p.1 - 1) / 2) v,
          not_dvd_den_truncatedMultipleHarmonicSum_rat hlt v⟩
    have hval : (sumSub : ℚ) =
        ∑ v ∈ heightIndexSet (d 0 + d 1) (d 1) (d 2),
          truncatedMultipleHarmonicSum ℚ ((p.1 - 1) / 2) v := by simp [sumSub]
    rw [← hval]
    change _ = pIntegralToZModHom p.1 sumSub
    simp only [sumSub, map_sum]
    exact (Finset.sum_congr rfl fun v _ ↦
      ratCast_truncatedMultipleHarmonicSum_zmod hlt v).symm
  · intro d
    refine ⟨d 0 + d 1, fun p _ hp ↦ ?_⟩
    rw [coeff_ozLogExponentRat]
    split_ifs with h0
    · simpa using (Fact.out : p.Prime).not_dvd_one
    · change _ ∈ pIntegralSubring p
      have hlt : (p - 1) / 2 < p := by have := (Fact.out : p.Prime).two_le; omega
      have hpoly : coeff d (ozPolyTerm (R := ℚ) (d 0 + d 1)) =
          ((coeff d (ozPolyTerm (R := ℤ) (d 0 + d 1)) : ℤ) : ℚ) := by
        rw [← map_ozPolyTerm (Int.castRingHom ℚ), coeff_map]; rfl
      refine Subring.mul_mem _ (Subring.mul_mem _ ?_ ?_) ?_
      · exact inv_natCast_mem_pIntegral (not_dvd_of_pos_of_lt (by omega) hp)
      · exact not_dvd_den_truncatedMultipleHarmonicSum_rat hlt ![d 0 + d 1]
      · rw [hpoly]; exact intCast_mem_pIntegral _
  · intro d
    rw [coeff_ozLogExponent]
    split_ifs with h0
    · rw [← map_zero mkKanekoZagier]
      exact congrArg mkKanekoZagier (funext fun p ↦ by simp [h0])
    · set n : ℕ := d 0 + d 1
      have hpolyA : coeff d (ozPolyTerm (R := KanekoZagierRing) n) =
          mkKanekoZagier fun p ↦
            ((coeff d (ozPolyTerm (R := ℤ) n) : ℤ) : ZMod p.1) := by
        rw [← map_ozPolyTerm (Int.castRingHom KanekoZagierRing), coeff_map,
          eq_intCast, intCast_kanekoZagierRing]
      rw [algebraMap_rat_inv_natCast_kanekoZagierRing h0, finiteMultipleZetaLevelTwo_def,
        hpolyA, ← map_mul, ← map_mul]
      refine mkKanekoZagier_eq_of_forall_gt n fun p hp ↦ ?_
      let : Fact p.1.Prime := ⟨p.2⟩
      dsimp only [Pi.mul_apply]
      rw [coeff_ozLogExponentRat, ite_eq_right h0]
      have hlt : (p.1 - 1) / 2 < p.1 := by have := p.2.two_le; omega
      have hpolyQ : coeff d (ozPolyTerm (R := ℚ) n) =
          ((coeff d (ozPolyTerm (R := ℤ) n) : ℤ) : ℚ) := by
        rw [← map_ozPolyTerm (Int.castRingHom ℚ), coeff_map]; rfl
      let f1 : pIntegralSubring p.1 :=
        ⟨(n : ℚ)⁻¹, inv_natCast_mem_pIntegral (not_dvd_of_pos_of_lt (by omega) hp)⟩
      let f2 : pIntegralSubring p.1 :=
        ⟨truncatedMultipleHarmonicSum ℚ ((p.1 - 1) / 2) ![n],
          not_dvd_den_truncatedMultipleHarmonicSum_rat hlt ![n]⟩
      let f3 : pIntegralSubring p.1 :=
        ⟨coeff d (ozPolyTerm (R := ℚ) n), by rw [hpolyQ]; exact intCast_mem_pIntegral _⟩
      change _ = pIntegralToZModHom p.1 (f1 * f2 * f3)
      rw [map_mul, map_mul]
      have h1 : pIntegralToZModHom p.1 f1 = (n : ZMod p.1)⁻¹ :=
        ratCast_inv_natCast_zmod (not_dvd_of_pos_of_lt (by omega) hp)
      have h2 : pIntegralToZModHom p.1 f2 =
          truncatedMultipleHarmonicSum (ZMod p.1) ((p.1 - 1) / 2) ![n] :=
        ratCast_truncatedMultipleHarmonicSum_zmod hlt ![n]
      have h3 : pIntegralToZModHom p.1 f3 =
          ((coeff d (ozPolyTerm (R := ℤ) n) : ℤ) : ZMod p.1) := by
        change ((coeff d (ozPolyTerm (R := ℚ) n) : ℚ) : ZMod p.1) = _
        rw [hpolyQ, Rat.cast_intCast]
      rw [h1, h2, h3]

/-- Logarithmic form of the level-two Ohno--Zagier generating series relation:
$\log F(x, y, u) = \sum_{n \ge 1} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}
  (x^n - \alpha^n - \beta^n)$ in $\mathcal{A}[[x, y, u]]$. -/
theorem formalLog_ozSeries : formalLog ozSeries = ozLogExponent := by
  rw [ozSeries_eq_formalExp, formalLog_formalExp constantCoeff_ozLogExponent]

/-- Symmetric-function evaluation of `ozPolyTerm n`: in any commutative ring $S$ receiving
$\varphi : R[[x, y, u]] \to S$ with $\alpha + \beta = \varphi(x - y)$ and
$\alpha\beta = \varphi(-xy(1 - u))$,
$\varphi(\mathrm{ozPolyTerm}(n)) = \varphi(x)^n - \alpha^n - \beta^n$. -/
theorem map_ozPolyTerm_eq_sub_pow_sub_pow {R S : Type*} [CommRing R] [CommRing S]
    (φ : MvPowerSeries (Fin 3) R →+* S) {α β : S}
    (hsum : α + β = φ (X 0 - X 1)) (hprod : α * β = φ (-(X 0 * X 1 * (1 - X 2)))) (n : ℕ) :
    φ (ozPolyTerm (R := R) n) = (φ (X 0)) ^ n - α ^ n - β ^ n := by
  rw [ozPolyTerm_def, map_sub, map_pow, map_twoVarPowerSum, ← hsum, ← hprod,
    twoVarPowerSum_eq_pow_add_pow, sub_add_eq_sub_sub]

end

end OhnoZagierRelation

end Papers.arxiv_2609_23562
