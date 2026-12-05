module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2606_02324.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Congruence Criteria, Inversion Symmetries, and Cyclotomic Factors

This module formalizes the congruence-based cyclotomic factor criteria, inversion-symmetry
characterizations, and concrete examples from Sections 1 and 2 of `arXiv:2606.02324v1`:

1. **Bracket congruence and vanishing modulo $d$**: `mahlerBracketCong`, its explicit finite-sum
   characterization, equivalence relation, and equivalences with modular vanishing and polynomial
   divisibility by $X^d - 1$.
2. **Rational congruence criteria**: cyclotomic factor detection from $\phi_d(\alpha) = 0$ and from
   congruence $\phi_d(\alpha) = \phi_d(\beta)$ to an annihilator $\beta \in \mathrm{Ann}_R(f)$.
3. **Inversion-symmetry ideals**: explicit coefficient criteria and support-controlled lifting for
   both $\langle [1] + [-1] \rangle$ and $\langle [1] - [-1] \rangle$, pole-symmetry transport
   under $X \mapsto X^{-1}$, and the resulting cyclotomic factor criteria.
4. **Fekete shift and concrete examples**: the modified Fekete shift $f_1 = \frac{X}{1-X} +
   \frac{1}{2}$ and explicit verifications for $M_{15}\!\left(\frac{X}{X^2+2}\right)$,
   $M_{15}\!\left(\frac{X}{1+X^2}\right)$, and the modulo-$6$ lifting example.

## Main declarations

- `Papers.«arxiv-2606.02324».mahlerBracketCong`,
  `Papers.«arxiv-2606.02324».mahlerBracketCong_iff_exists_sum`,
  `Papers.«arxiv-2606.02324».equivalence_mahlerBracketCong`
- `Papers.«arxiv-2606.02324».mahlerModHom_eq_zero_iff_mahlerBracketCong`,
  `Papers.«arxiv-2606.02324».posMahlerModHom_eq_zero_tfae`
- `Papers.«arxiv-2606.02324».isCyclotomicFactor_mahlerAction_of_mod_eq_zero`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_mahlerAction_of_exists_annihilator`
- `Papers.«arxiv-2606.02324».mem_image_mahlerModHom_span_singleton_iff`,
  `Papers.«arxiv-2606.02324».mahlerModHom_mem_span_invSymmetryPlus_iff`,
  `Papers.«arxiv-2606.02324».mahlerModHom_mem_span_invSymmetryMinus_iff`,
  `Papers.«arxiv-2606.02324».exists_lift_invSymmetryPlus`,
  `Papers.«arxiv-2606.02324».exists_lift_invSymmetryMinus`
- `Papers.«arxiv-2606.02324».isCyclotomicFactor_mahlerAction_of_invSymmetryPlus`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_mahlerAction_of_invSymmetryMinus`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Section 2.1 (lines 345–348): `mahlerBracketCong`, `mahlerBracketCong_iff_exists_sum`,
    `equivalence_mahlerBracketCong`.
  - Proposition (`\label{prop:0modm}`, lines 351–400):
    `mahlerModHom_eq_zero_iff_mahlerBracketCong`, `posMahlerModHom_eq_zero_tfae`,
    `posMahlerModHom_eq_zero_iff_mahlerBracketCong`, `posMahlerModHom_eq_zero_iff_forall_dvd`,
    `posMahlerModHom_eq_zero_iff_dvd_X`.
  - Theorems (`\label{intro1}`, `\label{prop:0mod-rational}`, lines 274–276 & 450–460):
    `isCyclotomicFactor_mahlerAction_of_mod_eq_zero`,
    `isCyclotomicFactor_mahlerAction_of_mod_eq_zero_of_one_lt`.
  - Theorems (`\label{thm:mahler-congruence_revised}`, lines 279–283 & 578–586):
    `isCyclotomicFactor_mahlerAction_of_exists_annihilator`.
  - Lemmas (`\label{lem:[-1]+[1]-first}`, `\label{lem:[-1]+[1]-second}`, lines 595–615) and
    `invSymmetryMinus` counterparts: `mem_image_mahlerModHom_span_singleton_iff`,
    `mahlerModHom_mem_span_invSymmetryPlus_iff`, `mahlerModHom_mem_span_invSymmetryMinus_iff`,
    `exists_lift_invSymmetryPlus`, `exists_lift_invSymmetryMinus`.
  - Theorems (`\label{thm:mahler-congruence}`, `\label{thm:mahler-congruence_02}`, lines 624–663):
    `isCyclotomicFactor_mahlerAction_of_invSymmetryPlus`,
    `isCyclotomicFactor_mahlerAction_of_invSymmetryMinus`.
  - Remark & Examples (lines 508–529, 558–573, 616–621, 639–657, 665–671):
    `isCyclotomicFactor_necklaceRatFunc_15_div_sq_add_two`,
    `not_isDefinedAt_div_one_add_sq_zetaComplex_4`, `mahlerModHom_6_mahlerPsi_15`,
    `mahlerModHom_6_mahlerPsi_15_ne_zero`,
    `invSymmetryMinus_mem_mahlerAnnihilator_div_sq_add_one`,
    `mahlerAction_invSymmetryPlus_feketeBase`,
    `invSymmetryPlus_mem_mahlerAnnihilator_shiftedFekete`, `necklaceRatFunc_shiftedFekete_eq`,
    `isCyclotomicFactor_necklaceRatFunc_feketeBase_of_invSymmetryPlus`,
    `example_invSymmetryPlus_lift_mod_6`,
    `isCyclotomicFactor_6_necklaceRatFunc_15_div_one_add_sq`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped nonZeroDivisors


/-! ### Bracket Congruence Modulo $d$ -/

/-- Bracket congruence modulo $d$ in $\mathbb{Z}[\mathbb{Z}^\circ]$: $\alpha \equiv \beta
\pmod{[d]}$ holds when $\alpha - \beta$ lies in the $\mathbb{Z}$-span of all differences
$[a] - [b]$ with $a \equiv b \pmod d$. -/
def mahlerBracketCong (d : ℕ) (α β : MonoidAlgebra ℤ ℤ⁰) : Prop :=
  α - β ∈ Submodule.span ℤ
    {x : MonoidAlgebra ℤ ℤ⁰ | ∃ a b : ℤ⁰,
      ((a : ℤ) : ZMod d) = ((b : ℤ) : ZMod d) ∧
        x = MonoidAlgebra.single a 1 - MonoidAlgebra.single b 1}

theorem mahlerBracketCong_def (d : ℕ) (α β : MonoidAlgebra ℤ ℤ⁰) :
    mahlerBracketCong d α β =
      (α - β ∈ Submodule.span ℤ
        {x : MonoidAlgebra ℤ ℤ⁰ | ∃ a b : ℤ⁰,
          ((a : ℤ) : ZMod d) = ((b : ℤ) : ZMod d) ∧
            x = MonoidAlgebra.single a 1 - MonoidAlgebra.single b 1}) := by rfl

/-- Explicit finite-sum characterization of bracket congruence modulo $d$. -/
theorem mahlerBracketCong_iff_exists_sum {d : ℕ} {α β : MonoidAlgebra ℤ ℤ⁰} :
    mahlerBracketCong d α β ↔
      ∃ (m : ℕ) (n : Fin m → ℤ) (a b : Fin m → ℤ⁰),
        (∀ k, (a k : ℤ) ≡ (b k : ℤ) [ZMOD d]) ∧
          α - β = ∑ k, n k • (MonoidAlgebra.single (a k) 1 - MonoidAlgebra.single (b k) 1) := by
  constructor
  · intro h
    refine Submodule.span_induction
      (p := fun x _ ↦ ∃ (m : ℕ) (n : Fin m → ℤ) (a b : Fin m → ℤ⁰),
        (∀ k, (a k : ℤ) ≡ (b k : ℤ) [ZMOD d]) ∧
          x = ∑ k, n k • (MonoidAlgebra.single (a k) 1 - MonoidAlgebra.single (b k) 1))
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨a, b, hab, rfl⟩
      exact ⟨1, fun _ ↦ 1, fun _ ↦ a, fun _ ↦ b,
        fun _ ↦ (ZMod.intCast_eq_intCast_iff (a : ℤ) (b : ℤ) d).mp hab, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, by simp⟩
    · rintro x y _ _ ⟨m₁, n₁, a₁, b₁, h₁, hx⟩ ⟨m₂, n₂, a₂, b₂, h₂, hy⟩
      refine ⟨m₁ + m₂, Fin.addCases n₁ n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂,
        fun k ↦ Fin.addCases (fun i ↦ by simpa using h₁ i) (fun j ↦ by simpa using h₂ j) k, ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      rw [hx, hy]
    · rintro c x _ ⟨m, n, a, b, h, hx⟩
      refine ⟨m, fun k ↦ c * n k, a, b, h, ?_⟩
      rw [hx, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (mul_smul c (n k) _).symm
  · rintro ⟨m, n, a, b, hmod, hsum⟩
    rw [mahlerBracketCong_def, hsum]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (n k) ?_
    exact Submodule.subset_span
      ⟨a k, b k, (ZMod.intCast_eq_intCast_iff (a k : ℤ) (b k : ℤ) d).mpr (hmod k), rfl⟩

/-- Bracket congruence modulo $d$ is an equivalence relation on $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem equivalence_mahlerBracketCong (d : ℕ) : Equivalence (mahlerBracketCong d) where
  refl α := by rw [mahlerBracketCong_def, sub_self]; exact Submodule.zero_mem _
  symm {α β} h := by rw [mahlerBracketCong_def, ← neg_sub]; exact Submodule.neg_mem _ h
  trans {α β γ} h₁ h₂ := by
    rw [mahlerBracketCong_def, ← sub_add_sub_cancel α β γ]
    exact Submodule.add_mem _ h₁ h₂


/-! ### Modular Vanishing and Polynomial Divisibility -/

private lemma zsmul_single_one {G : Type*} (c : ℤ) (a : G) :
    c • MonoidAlgebra.single a (1 : ℤ) = MonoidAlgebra.single a c := by
  ext b
  change c * (Finsupp.single a (1 : ℤ)) b = (Finsupp.single a c) b
  by_cases h : a = b <;> simp [h]

private def posRep (d : ℕ) (hd : 0 < d) (r : ZMod d) : ℕ+ :=
  if hr : r = 0 then mkPNat d hd
  else mkPNat r.val (Nat.pos_of_ne_zero fun h ↦ hr (by
    have : NeZero d := ⟨hd.ne'⟩
    exact (ZMod.val_eq_zero r).mp h))

private lemma natCast_posRep (d : ℕ) (hd : 0 < d) (r : ZMod d) :
    ((posRep d hd r : ℕ) : ZMod d) = r := by
  have : NeZero d := ⟨hd.ne'⟩
  by_cases hr : r = 0 <;> simp [posRep, hr]

private lemma end_finset_sum_apply {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Finset ι) (L : ι → Module.End R M) (x : M) :
    (∑ i ∈ s, L i) x = ∑ i ∈ s, L i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

private lemma monoidAlgebra_eq_sum_sub_rep {d : ℕ} [NeZero d] {G : Type*}
    (α : MonoidAlgebra ℤ G) (φ : G → ZMod d) (rep : ZMod d → G)
    (hfiber : ∀ r : ZMod d, ∑ a ∈ α.coeff.support.filter (fun a ↦ φ a = r), α.coeff a = 0) :
    α = ∑ a ∈ α.coeff.support,
      α.coeff a • (MonoidAlgebra.single a (1 : ℤ) - MonoidAlgebra.single (rep (φ a)) (1 : ℤ)) := by
  classical
  have hzero_tail : ∑ a ∈ α.coeff.support, α.coeff a • MonoidAlgebra.single (rep (φ a)) (1 : ℤ) =
      0 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := α.coeff.support) (t := (Finset.univ : Finset (ZMod d))) (g := φ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hconst : ∑ a ∈ α.coeff.support.filter (fun a ↦ φ a = r),
        α.coeff a • MonoidAlgebra.single (rep (φ a)) (1 : ℤ) =
        (∑ a ∈ α.coeff.support.filter (fun a ↦ φ a = r), α.coeff a) •
          MonoidAlgebra.single (rep r) (1 : ℤ) := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hconst, hfiber r, zero_smul]
  calc α = ∑ a ∈ α.coeff.support, α.coeff a • MonoidAlgebra.single a (1 : ℤ) := by
        conv_lhs => rw [monoidAlgebra_eq_sum_support α]
        exact Finset.sum_congr rfl fun a _ ↦ (zsmul_single_one (α.coeff a) a).symm
    _ = (∑ a ∈ α.coeff.support, α.coeff a • MonoidAlgebra.single a (1 : ℤ)) -
          ∑ a ∈ α.coeff.support, α.coeff a • MonoidAlgebra.single (rep (φ a)) (1 : ℤ) := by
        rw [hzero_tail, sub_zero]
    _ = ∑ a ∈ α.coeff.support,
          α.coeff a •
            (MonoidAlgebra.single a (1 : ℤ) - MonoidAlgebra.single (rep (φ a)) (1 : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ (smul_sub _ _ _).symm

/-- For $d \ge 1$ and $\alpha \in \mathbb{Z}[\mathbb{Z}^\circ]$, $\phi_d(\alpha) = 0$ if and only
if $\alpha \equiv 0 \pmod{[d]}$. -/
theorem mahlerModHom_eq_zero_iff_mahlerBracketCong {d : ℕ} (hd : 0 < d)
    (α : MonoidAlgebra ℤ ℤ⁰) :
    mahlerModHom d α = 0 ↔ mahlerBracketCong d α 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  constructor
  · intro h0
    classical
    rw [mahlerBracketCong_def, sub_zero]
    rw [monoidAlgebra_eq_sum_sub_rep α (fun a : ℤ⁰ ↦ ((a : ℤ) : ZMod d))
      (fun r ↦ pnatToNonZeroInt (posRep d hd r)) (fun r ↦ by rw [← coeff_mahlerModHom, h0]; rfl)]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (α.coeff a) ?_
    refine Submodule.subset_span ⟨a, pnatToNonZeroInt (posRep d hd ((a : ℤ) : ZMod d)), ?_, rfl⟩
    rw [coe_pnatToNonZeroInt, Int.cast_natCast, natCast_posRep d hd]
  · intro hcong
    obtain ⟨m, n, a, b, hmod, hsum⟩ := mahlerBracketCong_iff_exists_sum.mp hcong
    rw [sub_zero] at hsum
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_zsmul, map_sub, mahlerModHom_single, mahlerModHom_single,
      (ZMod.intCast_eq_intCast_iff (a k : ℤ) (b k : ℤ) d).mpr (hmod k), sub_self, smul_zero]

private lemma X_pow_sub_one_dvd_comp_sub_comp_of_le {d a b : ℕ} (hle : a ≤ b)
    (hmod : (a : ZMod d) = (b : ZMod d)) (f : ℤ[X]) :
    (X ^ d - 1 : ℤ[X]) ∣ f.comp (X ^ b) - f.comp (X ^ a) := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff a b d).mp hmod)
  have hba : b = a + d * k := by omega
  induction f using Polynomial.induction_on' with
  | add g h hg hh =>
    rw [Polynomial.add_comp, Polynomial.add_comp]
    have hEq : g.comp (X ^ b) + h.comp (X ^ b) - (g.comp (X ^ a) + h.comp (X ^ a)) =
        (g.comp (X ^ b) - g.comp (X ^ a)) + (h.comp (X ^ b) - h.comp (X ^ a)) := by ring
    rw [hEq]
    exact dvd_add hg hh
  | monomial n c =>
    rw [Polynomial.monomial_comp, Polynomial.monomial_comp, ← pow_mul, ← pow_mul]
    have hexp : b * n = a * n + d * (k * n) := by rw [hba]; ring
    have hfactor : Polynomial.C c * X ^ (b * n) - Polynomial.C c * X ^ (a * n) =
        (Polynomial.C c * X ^ (a * n)) * ((X ^ d) ^ (k * n) - (1 : ℤ[X]) ^ (k * n)) := by
      rw [hexp, pow_add, pow_mul, one_pow]
      ring
    rw [hfactor]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ d : ℤ[X]) 1 (k * n)) _

private lemma X_pow_sub_one_dvd_comp_sub_comp {d a b : ℕ}
    (hmod : (a : ZMod d) = (b : ZMod d)) (f : ℤ[X]) :
    (X ^ d - 1 : ℤ[X]) ∣ f.comp (X ^ a) - f.comp (X ^ b) := by
  rcases le_total a b with hle | hle
  · simpa [neg_sub] using dvd_neg.mpr (X_pow_sub_one_dvd_comp_sub_comp_of_le hle hmod f)
  · exact X_pow_sub_one_dvd_comp_sub_comp_of_le hle hmod.symm f

private lemma coeff_posMahlerModHom (d : ℕ) (α : MonoidAlgebra ℤ ℕ+) (r : ZMod d) :
    (posMahlerModHom d α).coeff r =
      ∑ a ∈ α.coeff.support.filter (fun a : ℕ+ ↦ ((a : ℕ) : ZMod d) = r), α.coeff a := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_support α]
  rw [map_sum, coeff_finset_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [posMahlerModHom_apply, posToMahler_single, mahlerModHom_single, coe_pnatToNonZeroInt,
    Int.cast_natCast]
  change (Finsupp.single ((a : ℕ) : ZMod d) (α.coeff a)) r = _
  by_cases h : ((a : ℕ) : ZMod d) = r <;> simp [h]

private lemma posMahlerModHom_eq_zero_imp_forall_dvd {d : ℕ} (hd : 0 < d)
    {α : MonoidAlgebra ℤ ℕ+} (h0 : posMahlerModHom d α = 0) (f : ℤ[X]) :
    (X ^ d - 1 : ℤ[X]) ∣ posMahlerPolyAction α f := by
  have : NeZero d := ⟨hd.ne'⟩
  classical
  rw [monoidAlgebra_eq_sum_sub_rep α (fun a : ℕ+ ↦ ((a : ℕ) : ZMod d)) (posRep d hd)
    (fun r ↦ by rw [← coeff_posMahlerModHom, h0]; rfl), map_sum, end_finset_sum_apply]
  refine Finset.dvd_sum fun a _ ↦ ?_
  rw [map_zsmul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    posMahlerPolyAction_single, posMahlerPolyAction_single, one_smul, one_smul, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right
    (X_pow_sub_one_dvd_comp_sub_comp (natCast_posRep d hd ((a : ℕ) : ZMod d)).symm f) _

private lemma dvd_X_imp_posMahlerModHom_eq_zero {d : ℕ} (hd : 0 < d)
    {α : MonoidAlgebra ℤ ℕ+} (hdvd : (X ^ d - 1 : ℤ[X]) ∣ posMahlerPolyAction α X) :
    posMahlerModHom d α = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hα0 : (posMahlerPolyAction α X).coeff 0 = 0 := by
    rw [monoidAlgebra_eq_sum_support α, map_sum, end_finset_sum_apply, poly_coeff_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [posMahlerPolyAction_single, Polynomial.X_comp, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, Polynomial.coeff_X_pow]
    have hne : (0 : ℕ) ≠ (m : ℕ) := m.ne_zero.symm
    simp [hne]
  have hq0 : q.coeff 0 = 0 := by
    have h0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hq
    rw [hα0, Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      AddMonoidAlgebra.coeff_one_zero] at h0
    have hdne : (0 : ℕ) ≠ d := hd.ne
    simpa [hdne] using h0
  let β : MonoidAlgebra ℤ ℕ+ :=
    ∑ k ∈ q.support,
      if hk : 0 < k then
        q.coeff k • (MonoidAlgebra.single (mkPNat (k + d) (by omega)) (1 : ℤ) -
          MonoidAlgebra.single (mkPNat k hk) (1 : ℤ))
      else 0
  have hβX : posMahlerPolyAction β X = (X ^ d - 1 : ℤ[X]) * q := by
    have h1 : posMahlerPolyAction β X = ∑ k ∈ q.support, q.coeff k • (X ^ (k + d) - X ^ k) := by
      rw [map_sum, end_finset_sum_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
        (Polynomial.mem_support_iff.mp hk) (hk0 ▸ hq0)
      rw [dite_eq_left hkpos, map_zsmul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        posMahlerPolyAction_single, posMahlerPolyAction_single, one_smul, one_smul,
        Polynomial.X_comp, Polynomial.X_comp, coe_mkPNat, coe_mkPNat]
    rw [h1]
    conv_rhs => rw [Polynomial.as_sum_support q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul, pow_add]
    ring
  have hαβ : α = β := by
    apply sub_eq_zero.mp
    rw [← posMahlerPolyAction_X_eq_zero_iff, map_sub, LinearMap.sub_apply, hq, hβX, sub_self]
  rw [hαβ, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
    (Polynomial.mem_support_iff.mp hk) (hk0 ▸ hq0)
  rw [dite_eq_left hkpos, map_zsmul, map_sub, posMahlerModHom_apply, posMahlerModHom_apply,
    posToMahler_single, posToMahler_single, mahlerModHom_single, mahlerModHom_single,
    coe_pnatToNonZeroInt, coe_pnatToNonZeroInt, coe_mkPNat, coe_mkPNat]
  have hmod : (((k + d : ℕ) : ℤ) : ZMod d) = (((k : ℕ) : ℤ) : ZMod d) := by push_cast; simp
  rw [hmod, sub_self, smul_zero]

/-- For $d \ge 1$ and $\alpha \in \mathbb{Z}[\mathbb{N}^\circ]$, modular vanishing
$\phi_d(\alpha) = 0$, bracket congruence $\alpha \equiv 0 \pmod{[d]}$, divisibility of
$\alpha f(X)$ by $X^d - 1$ for all $f \in \mathbb{Z}[X]$, and divisibility of $\alpha X$ by
$X^d - 1$ are equivalent. -/
theorem posMahlerModHom_eq_zero_tfae {d : ℕ} (hd : 0 < d) (α : MonoidAlgebra ℤ ℕ+) :
    List.TFAE [
      posMahlerModHom d α = 0,
      mahlerBracketCong d (posToMahler α) 0,
      ∀ f : ℤ[X], (X ^ d - 1 : ℤ[X]) ∣ posMahlerPolyAction α f,
      (X ^ d - 1 : ℤ[X]) ∣ posMahlerPolyAction α X
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [posMahlerModHom_apply]
    exact mahlerModHom_eq_zero_iff_mahlerBracketCong hd (posToMahler α)
  tfae_have 1 → 3 := fun h f ↦ posMahlerModHom_eq_zero_imp_forall_dvd hd h f
  tfae_have 3 → 4 := fun h ↦ h X
  tfae_have 4 → 1 := dvd_X_imp_posMahlerModHom_eq_zero hd
  tfae_finish

/-- For $d \ge 1$ and $\alpha \in \mathbb{Z}[\mathbb{N}^\circ]$, $\phi_d(\alpha) = 0$ if and only
if $\alpha \equiv 0 \pmod{[d]}$. -/
theorem posMahlerModHom_eq_zero_iff_mahlerBracketCong {d : ℕ} (hd : 0 < d)
    (α : MonoidAlgebra ℤ ℕ+) :
    posMahlerModHom d α = 0 ↔ mahlerBracketCong d (posToMahler α) 0 :=
  (posMahlerModHom_eq_zero_tfae hd α).out 1 2

/-- For $d \ge 1$ and $\alpha \in \mathbb{Z}[\mathbb{N}^\circ]$, $\phi_d(\alpha) = 0$ if and only
if $X^d - 1 \mid \alpha f(X)$ for every $f \in \mathbb{Z}[X]$. -/
theorem posMahlerModHom_eq_zero_iff_forall_dvd {d : ℕ} (hd : 0 < d)
    (α : MonoidAlgebra ℤ ℕ+) :
    posMahlerModHom d α = 0 ↔ ∀ f : ℤ[X], (X ^ d - 1 : ℤ[X]) ∣ posMahlerPolyAction α f :=
  (posMahlerModHom_eq_zero_tfae hd α).out 1 3

/-- For $d \ge 1$ and $\alpha \in \mathbb{Z}[\mathbb{N}^\circ]$, $\phi_d(\alpha) = 0$ if and only
if $X^d - 1 \mid \alpha X$. -/
theorem posMahlerModHom_eq_zero_iff_dvd_X {d : ℕ} (hd : 0 < d)
    (α : MonoidAlgebra ℤ ℕ+) :
    posMahlerModHom d α = 0 ↔ (X ^ d - 1 : ℤ[X]) ∣ posMahlerPolyAction α X :=
  (posMahlerModHom_eq_zero_tfae hd α).out 1 4


/-! ### Rational Congruence Criteria for Cyclotomic Factors -/

/-- Periodicity of powers of $\zeta_d = \exp(2\pi i / d)$ modulo $d$. -/
theorem zetaComplex_zpow_eq_of_zmod_eq {d : ℕ} (hd : 0 < d) {a b : ℤ}
    (h : (a : ZMod d) = (b : ZMod d)) :
    zetaComplex d ^ a = zetaComplex d ^ b := by
  have hζ : zetaComplex d ^ d = 1 := (isPrimitiveRoot_zetaComplex hd).pow_eq_one
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a b d).mp h)
  have hba : b = a + (d : ℤ) * k := by omega
  rw [hba, zpow_add₀ (zetaComplex_ne_zero d), zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]

/-- If $d \ge 1$, $\phi_d(\alpha) = 0$, and $f \in \mathbb{Q}(X)$ is defined at $\zeta_d^m$ for
every $m \in \mathrm{Supp}(\alpha)$, then $\Phi_d$ is a factor of $\alpha f$. -/
theorem isCyclotomicFactor_mahlerAction_of_mod_eq_zero {d : ℕ} (hd : 0 < d)
    {α : MonoidAlgebra ℤ ℤ⁰} {f : RatFunc ℚ}
    (hmod : mahlerModHom d α = 0)
    (hf : ∀ m ∈ α.coeff.support, isDefinedAt f (zetaComplex d ^ (m : ℤ))) :
    isCyclotomicFactor d (mahlerAction α f) := by
  have : NeZero d := ⟨hd.ne'⟩
  classical
  rw [isCyclotomicFactor_iff_eval_zetaComplex hd]
  obtain ⟨hdef, heval⟩ :=
    isDefinedAt_mahlerAction_and_evalComplex (fun _ _ _ ↦ zetaComplex_ne_zero d) hf
  refine ⟨hdef, ?_⟩
  rw [heval, ← Finset.sum_fiberwise_of_maps_to
    (s := α.coeff.support) (t := (Finset.univ : Finset (ZMod d)))
    (g := fun m : ℤ⁰ ↦ ((m : ℤ) : ZMod d)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hconst : ∑ m ∈ α.coeff.support.filter (fun m : ℤ⁰ ↦ ((m : ℤ) : ZMod d) = r),
      α.coeff m • evalComplex f (zetaComplex d ^ (m : ℤ)) =
      (∑ m ∈ α.coeff.support.filter (fun m : ℤ⁰ ↦ ((m : ℤ) : ZMod d) = r), α.coeff m) •
        evalComplex f (zetaComplex d ^ (r.val : ℤ)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmr : ((m : ℤ) : ZMod d) = ((r.val : ℤ) : ZMod d) := by
      rw [(Finset.mem_filter.mp hm).2, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [zetaComplex_zpow_eq_of_zmod_eq hd hmr]
  rw [hconst, ← coeff_mahlerModHom, hmod]
  simp

/-- Specialization of `isCyclotomicFactor_mahlerAction_of_mod_eq_zero` to $d > 1$. -/
theorem isCyclotomicFactor_mahlerAction_of_mod_eq_zero_of_one_lt {d : ℕ} (hd : 1 < d)
    {α : MonoidAlgebra ℤ ℤ⁰} {f : RatFunc ℚ}
    (hmod : mahlerModHom d α = 0)
    (hf : ∀ m ∈ α.coeff.support, isDefinedAt f (zetaComplex d ^ (m : ℤ))) :
    isCyclotomicFactor d (mahlerAction α f) :=
  isCyclotomicFactor_mahlerAction_of_mod_eq_zero (lt_trans zero_lt_one hd) hmod hf

/-- General symmetry-congruence criterion: if $d \ge 1$ and there exists
$\beta \in \mathrm{Ann}_R(f)$ with $\phi_d(\alpha) = \phi_d(\beta)$ such that $f$ is defined at
$\zeta_d^a$ for every $a \in \mathrm{Supp}(\alpha) \cup \mathrm{Supp}(\beta)$, then $\Phi_d$ is a
factor of $\alpha f$. -/
theorem isCyclotomicFactor_mahlerAction_of_exists_annihilator {d : ℕ} (hd : 0 < d)
    {f : RatFunc ℚ} {α : MonoidAlgebra ℤ ℤ⁰}
    (h : ∃ β ∈ mahlerAnnihilator f, mahlerModHom d α = mahlerModHom d β ∧
      ∀ a ∈ α.coeff.support ∪ β.coeff.support, isDefinedAt f (zetaComplex d ^ (a : ℤ))) :
    isCyclotomicFactor d (mahlerAction α f) := by
  classical
  obtain ⟨β, hβ_ann, hmod, hdef⟩ := h
  have hact : mahlerAction α f = mahlerAction (α - β) f := by
    rw [map_sub, LinearMap.sub_apply, mem_mahlerAnnihilator_iff.mp hβ_ann, sub_zero]
  rw [hact]
  refine isCyclotomicFactor_mahlerAction_of_mod_eq_zero hd (by rw [map_sub, hmod, sub_self]) ?_
  exact fun a ha ↦ hdef a (Finsupp.support_sub ha)


/-! ### Inversion-Symmetry Ideals and Support-Controlled Lifting -/

/-- For $d \ge 1$, the image of a principal ideal $\langle g \rangle \subseteq
\mathbb{Z}[\mathbb{Z}^\circ]$ under $\phi_d$ equals the principal ideal
$\langle \phi_d(g) \rangle \subseteq \mathbb{Z}[(\mathbb{Z}/d\mathbb{Z})^\circ]$. -/
theorem mem_image_mahlerModHom_span_singleton_iff {d : ℕ} (hd : 0 < d)
    (g : MonoidAlgebra ℤ ℤ⁰) (x : MonoidAlgebra ℤ (ZMod d)) :
    x ∈ mahlerModHom d '' (Ideal.span {g} : Set (MonoidAlgebra ℤ ℤ⁰)) ↔
      x ∈ Ideal.span {mahlerModHom d g} := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact Ideal.mem_span_singleton.mpr ⟨mahlerModHom d c, map_mul (mahlerModHom d) g c⟩
  · intro hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨c, rfl⟩ := mahlerModHom_surjective hd r
    exact ⟨g * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, map_mul (mahlerModHom d) g c⟩

private lemma coeff_mul_single_involution {G : Type*} [CommMonoid G]
    (γ : MonoidAlgebra ℤ G) {u : G} (hu : u * u = 1) (b : G) :
    (γ * MonoidAlgebra.single u 1).coeff b = γ.coeff (u * b) := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_support γ]
  rw [Finset.sum_mul, coeff_finset_sum]
  by_cases hmem : u * b ∈ γ.coeff.support
  · rw [Finset.sum_eq_single (u * b)]
    · rw [MonoidAlgebra.single_mul_single, mul_one, mul_comm (u * b) u, ← mul_assoc, hu, one_mul]
      exact Finsupp.single_eq_same
    · intro a _ hne
      rw [MonoidAlgebra.single_mul_single, mul_one]
      refine Finsupp.single_eq_of_ne fun hEq ↦ hne ?_
      calc a = a * (u * u) := by rw [hu, mul_one]
        _ = (a * u) * u := (mul_assoc a u u).symm
        _ = b * u := by rw [hEq.symm]
        _ = u * b := mul_comm b u
    · intro hnot; exact (hnot hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [MonoidAlgebra.single_mul_single, mul_one]
    refine Finsupp.single_eq_of_ne fun hEq ↦ hmem ?_
    have haEq : u * b = a := by
      calc u * b = u * (a * u) := by rw [hEq]
        _ = (u * u) * a := by rw [mul_comm a u, ← mul_assoc]
        _ = a := by rw [hu, one_mul]
    rwa [haEq]

private lemma coeff_mul_mahlerModHom_invSymmetryPlus (d : ℕ)
    (γ : MonoidAlgebra ℤ (ZMod d)) (r : ZMod d) :
    (γ * mahlerModHom d invSymmetryPlus).coeff r = γ.coeff r + γ.coeff (-r) := by
  rw [invSymmetryPlus_def, map_add, mahlerModHom_single, mahlerModHom_single, mul_add]
  have h1 : MonoidAlgebra.single ((1 : ℤ⁰) : ZMod d) (1 : ℤ) = 1 := by
    simp [MonoidAlgebra.one_def]
  have hneg : (((negOneNonZeroInt : ℤ⁰) : ℤ) : ZMod d) = (-1 : ZMod d) := by simp
  rw [h1, hneg, mul_one]
  change γ.coeff r + (γ * MonoidAlgebra.single (-1 : ZMod d) 1).coeff r = γ.coeff r + γ.coeff (-r)
  rw [coeff_mul_single_involution γ (by ring : (-1 : ZMod d) * (-1) = 1) r, neg_one_mul]

private lemma coeff_mul_mahlerModHom_invSymmetryMinus (d : ℕ)
    (γ : MonoidAlgebra ℤ (ZMod d)) (r : ZMod d) :
    (γ * mahlerModHom d invSymmetryMinus).coeff r = γ.coeff r - γ.coeff (-r) := by
  rw [invSymmetryMinus_def, map_sub, mahlerModHom_single, mahlerModHom_single, mul_sub]
  have h1 : MonoidAlgebra.single ((1 : ℤ⁰) : ZMod d) (1 : ℤ) = 1 := by
    simp [MonoidAlgebra.one_def]
  have hneg : (((negOneNonZeroInt : ℤ⁰) : ℤ) : ZMod d) = (-1 : ZMod d) := by simp
  rw [h1, hneg, mul_one]
  change γ.coeff r - (γ * MonoidAlgebra.single (-1 : ZMod d) 1).coeff r = γ.coeff r - γ.coeff (-r)
  rw [coeff_mul_single_involution γ (by ring : (-1 : ZMod d) * (-1) = 1) r, neg_one_mul]

private lemma coeff_sum_single_zmod {d : ℕ} [NeZero d] (f : ZMod d → ℤ) (r : ZMod d) :
    (∑ s : ZMod d, MonoidAlgebra.single s (f s)).coeff r = f r := by
  rw [coeff_finset_sum, Finset.sum_eq_single r]
  · exact Finsupp.single_eq_same
  · intro s _ hsr; exact Finsupp.single_eq_of_ne hsr.symm
  · intro hnot; exact (hnot (Finset.mem_univ r)).elim

private noncomputable def invSymPlusCoeff {d : ℕ} (x : MonoidAlgebra ℤ (ZMod d))
    (r : ZMod d) : ℤ :=
  by
    classical
    exact if r = -r then x.coeff r / 2 else if r.val < (-r).val then x.coeff r else 0

private lemma sum_invSymPlusCoeff_mul {d : ℕ} [NeZero d] (x : MonoidAlgebra ℤ (ZMod d))
    (hpair : ∀ r : ZMod d, r ≠ -r → x.coeff r = x.coeff (-r))
    (heven : ∀ r : ZMod d, r = -r → Even (x.coeff r)) :
    (∑ s : ZMod d, MonoidAlgebra.single s (invSymPlusCoeff x s)) *
        mahlerModHom d invSymmetryPlus = x := by
  classical
  ext r
  rw [coeff_mul_mahlerModHom_invSymmetryPlus, coeff_sum_single_zmod, coeff_sum_single_zmod]
  by_cases hr : r = -r
  · obtain ⟨k, hk⟩ := heven r hr
    have hfr : invSymPlusCoeff x r = k := by
      unfold invSymPlusCoeff
      rw [ite_eq_left hr]
      omega
    rw [← hr, hfr, hk]
  · have hnr : ¬ -r = -(-r) := by rw [neg_neg]; exact Ne.symm hr
    have hval_ne : r.val ≠ (-r).val := fun hv ↦ hr (ZMod.val_injective d hv)
    unfold invSymPlusCoeff
    rw [ite_eq_right hr, ite_eq_right hnr]
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hnot : ¬ (-r).val < (-(-r)).val := by rw [neg_neg]; omega
      rw [ite_eq_left hlt, ite_eq_right hnot, add_zero]
    · have hnot : ¬ r.val < (-r).val := by omega
      have hlt' : (-r).val < (-(-r)).val := by rw [neg_neg]; exact hgt
      rw [ite_eq_right hnot, ite_eq_left hlt', zero_add, hpair r hr]

private noncomputable def invSymMinusCoeff {d : ℕ} (x : MonoidAlgebra ℤ (ZMod d))
    (r : ZMod d) : ℤ :=
  if r.val < (-r).val then x.coeff r else 0

private lemma sum_invSymMinusCoeff_mul {d : ℕ} [NeZero d] (x : MonoidAlgebra ℤ (ZMod d))
    (hpair : ∀ r : ZMod d, r ≠ -r → x.coeff r = -x.coeff (-r))
    (hself : ∀ r : ZMod d, r = -r → x.coeff r = 0) :
    (∑ s : ZMod d, MonoidAlgebra.single s (invSymMinusCoeff x s)) *
        mahlerModHom d invSymmetryMinus = x := by
  ext r
  rw [coeff_mul_mahlerModHom_invSymmetryMinus, coeff_sum_single_zmod, coeff_sum_single_zmod]
  by_cases hr : r = -r
  · rw [← hr, sub_self, hself r hr]
  · have hval_ne : r.val ≠ (-r).val := fun hv ↦ hr (ZMod.val_injective d hv)
    unfold invSymMinusCoeff
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hnot : ¬ (-r).val < (-(-r)).val := by rw [neg_neg]; omega
      rw [ite_eq_left hlt, ite_eq_right hnot, sub_zero]
    · have hnot : ¬ r.val < (-r).val := by omega
      have hlt' : (-r).val < (-(-r)).val := by rw [neg_neg]; exact hgt
      rw [ite_eq_right hnot, ite_eq_left hlt', zero_sub, hpair r hr]

/-- Coefficient characterization of membership in $\langle \phi_d([1] + [-1]) \rangle$ for
$d \ge 1$. -/
theorem mahlerModHom_mem_span_invSymmetryPlus_iff {d : ℕ} (hd : 0 < d)
    (α : MonoidAlgebra ℤ ℤ⁰) :
    mahlerModHom d α ∈ Ideal.span {mahlerModHom d invSymmetryPlus} ↔
      (∀ r : ZMod d, r ≠ -r →
        (mahlerModHom d α).coeff r = (mahlerModHom d α).coeff (-r)) ∧
      (∀ r : ZMod d, r = -r → Even ((mahlerModHom d α).coeff r)) := by
  have : NeZero d := ⟨hd.ne'⟩
  constructor
  · intro hmem
    obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp hmem
    rw [mul_comm] at hγ
    refine ⟨fun r _ ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hγ, coeff_mul_mahlerModHom_invSymmetryPlus, coeff_mul_mahlerModHom_invSymmetryPlus,
        neg_neg, add_comm]
    · rw [hγ, coeff_mul_mahlerModHom_invSymmetryPlus, ← hr]
      exact ⟨γ.coeff r, rfl⟩
  · rintro ⟨hpair, heven⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨∑ s : ZMod d, MonoidAlgebra.single s (invSymPlusCoeff (mahlerModHom d α) s), ?_⟩
    rw [mul_comm]
    exact (sum_invSymPlusCoeff_mul (mahlerModHom d α) hpair heven).symm

/-- Coefficient characterization of membership in $\langle \phi_d([1] - [-1]) \rangle$ for
$d \ge 1$. -/
theorem mahlerModHom_mem_span_invSymmetryMinus_iff {d : ℕ} (hd : 0 < d)
    (α : MonoidAlgebra ℤ ℤ⁰) :
    mahlerModHom d α ∈ Ideal.span {mahlerModHom d invSymmetryMinus} ↔
      (∀ r : ZMod d, r ≠ -r →
        (mahlerModHom d α).coeff r = -(mahlerModHom d α).coeff (-r)) ∧
      (∀ r : ZMod d, r = -r → (mahlerModHom d α).coeff r = 0) := by
  have : NeZero d := ⟨hd.ne'⟩
  constructor
  · intro hmem
    obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp hmem
    rw [mul_comm] at hγ
    refine ⟨fun r _ ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hγ, coeff_mul_mahlerModHom_invSymmetryMinus, coeff_mul_mahlerModHom_invSymmetryMinus,
        neg_neg, neg_sub]
    · rw [hγ, coeff_mul_mahlerModHom_invSymmetryMinus, ← hr, sub_self]
  · rintro ⟨hpair, hself⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨∑ s : ZMod d, MonoidAlgebra.single s (invSymMinusCoeff (mahlerModHom d α) s), ?_⟩
    rw [mul_comm]
    exact (sum_invSymMinusCoeff_mul (mahlerModHom d α) hpair hself).symm

private lemma exists_lift_of_coeff_zero {d : ℕ} [NeZero d] (α : MonoidAlgebra ℤ ℤ⁰)
    (f : ZMod d → ℤ) (hf0 : ∀ r, (mahlerModHom d α).coeff r = 0 → f r = 0) :
    ∃ γ : MonoidAlgebra ℤ ℤ⁰,
      mahlerModHom d γ = ∑ r : ZMod d, MonoidAlgebra.single r (f r) ∧
        ∀ a ∈ γ.coeff.support, a ∈ α.coeff.support := by
  classical
  have hrep : ∀ r : ZMod d, (mahlerModHom d α).coeff r ≠ 0 →
      ∃ a ∈ α.coeff.support, ((a : ℤ) : ZMod d) = r := by
    intro r hr
    rw [coeff_mahlerModHom] at hr
    obtain ⟨a, ha, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  let term : ZMod d → MonoidAlgebra ℤ ℤ⁰ := fun r ↦
    if h : (mahlerModHom d α).coeff r ≠ 0 then
      MonoidAlgebra.single (Classical.choose (hrep r h)) (f r)
    else 0
  refine ⟨∑ r : ZMod d, term r, ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : (mahlerModHom d α).coeff r ≠ 0
    · simp only [term, dite_eq_left h, mahlerModHom_single]
      rw [(Classical.choose_spec (hrep r h)).2]
    · have hz : (mahlerModHom d α).coeff r = 0 := not_not.mp h
      simp only [term]
      rw [dite_eq_right h, map_zero, hf0 r hz, MonoidAlgebra.single_zero]
  · intro a ha
    rw [Finsupp.mem_support_iff, coeff_finset_sum] at ha
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    dsimp only [term] at hr
    split_ifs at hr with h
    · have haEq : a = Classical.choose (hrep r h) := by
        by_contra hne
        exact hr (Finsupp.single_eq_of_ne hne)
      rw [haEq]
      exact (Classical.choose_spec (hrep r h)).1
    · simp at hr

private lemma support_mul_invSymmetryPlus_subset {γ : MonoidAlgebra ℤ ℤ⁰}
    {S : Finset ℤ⁰} (hγ : ∀ a ∈ γ.coeff.support, a ∈ S)
    {b : ℤ⁰} (hb : b ∈ (γ * invSymmetryPlus).coeff.support) :
    b ∈ S ∨ negOneNonZeroInt * b ∈ S := by
  have hcoeff : (γ * invSymmetryPlus).coeff b =
      γ.coeff b + γ.coeff (negOneNonZeroInt * b) := by
    rw [invSymmetryPlus_def, mul_add]
    have h1 : MonoidAlgebra.single (1 : ℤ⁰) (1 : ℤ) = 1 := MonoidAlgebra.one_def.symm
    rw [h1, mul_one]
    change γ.coeff b + (γ * MonoidAlgebra.single negOneNonZeroInt 1).coeff b = _
    rw [coeff_mul_single_involution γ negOneNonZeroInt_mul_self b]
  rw [Finsupp.mem_support_iff, hcoeff] at hb
  by_cases h1 : γ.coeff b = 0
  · rw [h1, zero_add] at hb
    exact Or.inr (hγ _ (Finsupp.mem_support_iff.mpr hb))
  · exact Or.inl (hγ _ (Finsupp.mem_support_iff.mpr h1))

private lemma support_mul_invSymmetryMinus_subset {γ : MonoidAlgebra ℤ ℤ⁰}
    {S : Finset ℤ⁰} (hγ : ∀ a ∈ γ.coeff.support, a ∈ S)
    {b : ℤ⁰} (hb : b ∈ (γ * invSymmetryMinus).coeff.support) :
    b ∈ S ∨ negOneNonZeroInt * b ∈ S := by
  have hcoeff : (γ * invSymmetryMinus).coeff b =
      γ.coeff b - γ.coeff (negOneNonZeroInt * b) := by
    rw [invSymmetryMinus_def, mul_sub]
    have h1 : MonoidAlgebra.single (1 : ℤ⁰) (1 : ℤ) = 1 := MonoidAlgebra.one_def.symm
    rw [h1, mul_one]
    change γ.coeff b - (γ * MonoidAlgebra.single negOneNonZeroInt 1).coeff b = _
    rw [coeff_mul_single_involution γ negOneNonZeroInt_mul_self b]
  rw [Finsupp.mem_support_iff, hcoeff] at hb
  by_cases h1 : γ.coeff b = 0
  · rw [h1, zero_sub, neg_ne_zero] at hb
    exact Or.inr (hγ _ (Finsupp.mem_support_iff.mpr hb))
  · exact Or.inl (hγ _ (Finsupp.mem_support_iff.mpr h1))

/-- Support-controlled lifting for $\langle [1] + [-1] \rangle$: if $d \ge 1$ and
$\phi_d(\alpha) \in \langle \phi_d([1] + [-1]) \rangle$, then there exists
$\beta \in \langle [1] + [-1] \rangle$ with $\phi_d(\alpha) = \phi_d(\beta)$ and
$\mathrm{Supp}(\beta) \subseteq \mathrm{Supp}(\alpha) \cup (-\mathrm{Supp}(\alpha))$. -/
theorem exists_lift_invSymmetryPlus {d : ℕ} (hd : 0 < d) {α : MonoidAlgebra ℤ ℤ⁰}
    (hα : mahlerModHom d α ∈ Ideal.span {mahlerModHom d invSymmetryPlus}) :
    ∃ β ∈ Ideal.span {invSymmetryPlus},
      mahlerModHom d α = mahlerModHom d β ∧
        ∀ b ∈ β.coeff.support, b ∈ α.coeff.support ∨ negOneNonZeroInt * b ∈ α.coeff.support := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hpair, heven⟩ := (mahlerModHom_mem_span_invSymmetryPlus_iff hd α).mp hα
  obtain ⟨γ, hγ_mod, hγ_supp⟩ := exists_lift_of_coeff_zero α
    (invSymPlusCoeff (mahlerModHom d α))
    (fun r hr ↦ by unfold invSymPlusCoeff; simp [hr])
  refine ⟨γ * invSymmetryPlus, Ideal.mem_span_singleton.mpr ⟨γ, mul_comm _ _⟩, ?_,
    fun b hb ↦ support_mul_invSymmetryPlus_subset hγ_supp hb⟩
  rw [map_mul, hγ_mod, sum_invSymPlusCoeff_mul (mahlerModHom d α) hpair heven]

/-- Support-controlled lifting for $\langle [1] - [-1] \rangle$: if $d \ge 1$ and
$\phi_d(\alpha) \in \langle \phi_d([1] - [-1]) \rangle$, then there exists
$\beta \in \langle [1] - [-1] \rangle$ with $\phi_d(\alpha) = \phi_d(\beta)$ and
$\mathrm{Supp}(\beta) \subseteq \mathrm{Supp}(\alpha) \cup (-\mathrm{Supp}(\alpha))$. -/
theorem exists_lift_invSymmetryMinus {d : ℕ} (hd : 0 < d) {α : MonoidAlgebra ℤ ℤ⁰}
    (hα : mahlerModHom d α ∈ Ideal.span {mahlerModHom d invSymmetryMinus}) :
    ∃ β ∈ Ideal.span {invSymmetryMinus},
      mahlerModHom d α = mahlerModHom d β ∧
        ∀ b ∈ β.coeff.support, b ∈ α.coeff.support ∨ negOneNonZeroInt * b ∈ α.coeff.support := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hpair, hself⟩ := (mahlerModHom_mem_span_invSymmetryMinus_iff hd α).mp hα
  obtain ⟨γ, hγ_mod, hγ_supp⟩ := exists_lift_of_coeff_zero α
    (invSymMinusCoeff (mahlerModHom d α))
    (fun r hr ↦ by unfold invSymMinusCoeff; simp [hr])
  refine ⟨γ * invSymmetryMinus, Ideal.mem_span_singleton.mpr ⟨γ, mul_comm _ _⟩, ?_,
    fun b hb ↦ support_mul_invSymmetryMinus_subset hγ_supp hb⟩
  rw [map_mul, hγ_mod, sum_invSymMinusCoeff_mul (mahlerModHom d α) hpair hself]


/-! ### Cyclotomic Factors from Inversion Symmetries -/

/-- If $([1] + [-1]) f = 0$ and $f$ is defined at $\xi \neq 0$, then $f$ is defined at
$\xi^{-1}$. -/
theorem isDefinedAt_inv_of_invSymmetryPlus {f : RatFunc ℚ} {ξ : ℂ} (hξ : ξ ≠ 0)
    (hsym : invSymmetryPlus ∈ mahlerAnnihilator f) (hf : isDefinedAt f ξ) :
    isDefinedAt f ξ⁻¹ := by
  have hsub : substZPow negOneNonZeroInt f = -f := by
    have h0 := mem_mahlerAnnihilator_iff.mp hsym
    rw [mahlerAction_invSymmetryPlus] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hinv : substZPow negOneNonZeroInt (-f) = f := by
    rw [← hsub, substZPow_substZPow, negOneNonZeroInt_mul_self, substZPow_one, AlgHom.id_apply]
  have hpow : (ξ⁻¹) ^ (negOneNonZeroInt : ℤ) = ξ := by
    rw [coe_negOneNonZeroInt, zpow_neg_one, inv_inv]
  rw [← hinv]
  exact (isDefinedAt_substZPow_and_evalComplex (fun _ ↦ inv_ne_zero hξ)
    (by rw [hpow]; exact isDefinedAt_neg hf)).1

/-- If $([1] - [-1]) f = 0$ and $f$ is defined at $\xi \neq 0$, then $f$ is defined at
$\xi^{-1}$. -/
theorem isDefinedAt_inv_of_invSymmetryMinus {f : RatFunc ℚ} {ξ : ℂ} (hξ : ξ ≠ 0)
    (hsym : invSymmetryMinus ∈ mahlerAnnihilator f) (hf : isDefinedAt f ξ) :
    isDefinedAt f ξ⁻¹ := by
  have hsub : substZPow negOneNonZeroInt f = f := by
    have h0 := mem_mahlerAnnihilator_iff.mp hsym
    rw [mahlerAction_invSymmetryMinus] at h0
    exact (sub_eq_zero.mp h0).symm
  have hpow : (ξ⁻¹) ^ (negOneNonZeroInt : ℤ) = ξ := by
    rw [coe_negOneNonZeroInt, zpow_neg_one, inv_inv]
  rw [← hsub]
  exact (isDefinedAt_substZPow_and_evalComplex (fun _ ↦ inv_ne_zero hξ)
    (by rw [hpow]; exact hf)).1

/-- Cyclotomic factor criterion under anti-inversion symmetry $([1] + [-1]) f = 0$: if $d \ge 1$,
$\phi_d(\alpha) \in \langle \phi_d([1] + [-1]) \rangle$, $[1] + [-1] \in \mathrm{Ann}_R(f)$, and
$f$ is defined at $\zeta_d^a$ for every $a \in \mathrm{Supp}(\alpha)$, then $\Phi_d$ is a factor of
$\alpha f$. -/
theorem isCyclotomicFactor_mahlerAction_of_invSymmetryPlus {d : ℕ} (hd : 0 < d)
    {α : MonoidAlgebra ℤ ℤ⁰} {f : RatFunc ℚ}
    (hα : mahlerModHom d α ∈ Ideal.span {mahlerModHom d invSymmetryPlus})
    (hsym : invSymmetryPlus ∈ mahlerAnnihilator f)
    (hf : ∀ a ∈ α.coeff.support, isDefinedAt f (zetaComplex d ^ (a : ℤ))) :
    isCyclotomicFactor d (mahlerAction α f) := by
  classical
  obtain ⟨β, hβ_span, hmod, hsupp⟩ := exists_lift_invSymmetryPlus hd hα
  refine isCyclotomicFactor_mahlerAction_of_exists_annihilator hd ⟨β, ?_, hmod, ?_⟩
  · exact (Ideal.span_singleton_le_iff_mem (mahlerAnnihilator f)).mpr hsym hβ_span
  · intro a ha
    rcases Finset.mem_union.mp ha with hα_mem | hβ_mem
    · exact hf a hα_mem
    · rcases hsupp a hβ_mem with hα_mem | hneg_mem
      · exact hf a hα_mem
      · have hdef_neg := hf (negOneNonZeroInt * a) hneg_mem
        rw [Submonoid.coe_mul, coe_negOneNonZeroInt, neg_one_mul, zpow_neg] at hdef_neg
        simpa [inv_inv] using isDefinedAt_inv_of_invSymmetryPlus
          (inv_ne_zero (zpow_ne_zero _ (zetaComplex_ne_zero d))) hsym hdef_neg

/-- Cyclotomic factor criterion under inversion symmetry $([1] - [-1]) f = 0$: if $d \ge 1$,
$\phi_d(\alpha) \in \langle \phi_d([1] - [-1]) \rangle$, $[1] - [-1] \in \mathrm{Ann}_R(f)$, and
$f$ is defined at $\zeta_d^a$ for every $a \in \mathrm{Supp}(\alpha)$, then $\Phi_d$ is a factor of
$\alpha f$. -/
theorem isCyclotomicFactor_mahlerAction_of_invSymmetryMinus {d : ℕ} (hd : 0 < d)
    {α : MonoidAlgebra ℤ ℤ⁰} {f : RatFunc ℚ}
    (hα : mahlerModHom d α ∈ Ideal.span {mahlerModHom d invSymmetryMinus})
    (hsym : invSymmetryMinus ∈ mahlerAnnihilator f)
    (hf : ∀ a ∈ α.coeff.support, isDefinedAt f (zetaComplex d ^ (a : ℤ))) :
    isCyclotomicFactor d (mahlerAction α f) := by
  classical
  obtain ⟨β, hβ_span, hmod, hsupp⟩ := exists_lift_invSymmetryMinus hd hα
  refine isCyclotomicFactor_mahlerAction_of_exists_annihilator hd ⟨β, ?_, hmod, ?_⟩
  · exact (Ideal.span_singleton_le_iff_mem (mahlerAnnihilator f)).mpr hsym hβ_span
  · intro a ha
    rcases Finset.mem_union.mp ha with hα_mem | hβ_mem
    · exact hf a hα_mem
    · rcases hsupp a hβ_mem with hα_mem | hneg_mem
      · exact hf a hα_mem
      · have hdef_neg := hf (negOneNonZeroInt * a) hneg_mem
        rw [Submonoid.coe_mul, coe_negOneNonZeroInt, neg_one_mul, zpow_neg] at hdef_neg
        simpa [inv_inv] using isDefinedAt_inv_of_invSymmetryMinus
          (inv_ne_zero (zpow_ne_zero _ (zetaComplex_ne_zero d))) hsym hdef_neg


/-! ### Fekete Shift and Concrete Examples -/

/-- Explicit expansion $\psi_{15} = [1] - [3] - [5] + [15]$ in $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerPsi_15 :
    mahlerPsi 15 =
      MonoidAlgebra.single 1 1 -
        MonoidAlgebra.single ⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ 1 -
        MonoidAlgebra.single ⟨5, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ 1 +
        MonoidAlgebra.single ⟨15, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ 1 := by
  have h15 : mahlerPsi 15 = mahlerPsi 3 * mahlerPsi 5 :=
    mahlerPsi_mul_of_coprime (by decide : Nat.Coprime 3 5)
  rw [h15, mahlerPsi_prime Nat.prime_three, mahlerPsi_prime (by decide : Nat.Prime 5)]
  simp only [Nat.cast_ofNat]
  have hmul :
      MonoidAlgebra.single (⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ : ℤ⁰) (1 : ℤ) *
        MonoidAlgebra.single (⟨5, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ : ℤ⁰) (1 : ℤ) =
        MonoidAlgebra.single (⟨15, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ : ℤ⁰) (1 : ℤ) := by
    rw [MonoidAlgebra.single_mul_single, one_mul]
    congr 1
  have h1 : (1 : MonoidAlgebra ℤ ℤ⁰) = MonoidAlgebra.single 1 1 := MonoidAlgebra.one_def
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hmul, ← h1]
  abel

private lemma norm_zetaComplex (d : ℕ) : ‖zetaComplex d‖ = 1 := by
  rw [zetaComplex_def]
  have hEq : (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) =
      (((2 * Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hEq]
  exact Complex.norm_exp_ofReal_mul_I _

/-- For $f(X) = X / (X^2 + 2)$ and $d \in \{1, 2, 4\}$, $\Phi_d$ is a factor of $M_{15}(f)$. -/
theorem isCyclotomicFactor_necklaceRatFunc_15_div_sq_add_two {d : ℕ}
    (hd : d = 1 ∨ d = 2 ∨ d = 4) :
    isCyclotomicFactor d (necklaceRatFunc 15 (RatFunc.X / (RatFunc.X ^ 2 + 2))) := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl <;> omega
  have hmod : mahlerModHom d (mahlerPsi 15) = 0 := by
    simp only [mahlerPsi_15, map_add, map_sub, mahlerModHom_single, OneMemClass.coe_one,
      Int.cast_one, Int.cast_ofNat]
    rcases hd with rfl | rfl | rfl
    · have h3 : (3 : ZMod 1) = 1 := by decide
      have h5 : (5 : ZMod 1) = 1 := by decide
      have h15 : (15 : ZMod 1) = 1 := by decide
      rw [h3, h5, h15]; abel
    · have h3 : (3 : ZMod 2) = 1 := by decide
      have h5 : (5 : ZMod 2) = 1 := by decide
      have h15 : (15 : ZMod 2) = 1 := by decide
      rw [h3, h5, h15]; abel
    · have h5 : (5 : ZMod 4) = 1 := by decide
      have h15 : (15 : ZMod 4) = 3 := by decide
      rw [h5, h15]; abel
  rw [necklaceRatFunc_def]
  refine isCyclotomicFactor_mahlerAction_of_mod_eq_zero hd_pos hmod fun m _ ↦ ?_
  rw [isDefinedAt_iff_exists_div]
  refine ⟨X, X ^ 2 + 2, by simp only [map_add, map_pow, map_ofNat, RatFunc.algebraMap_X], ?_⟩
  simp only [map_add, map_pow, Polynomial.aeval_X, map_ofNat]
  intro h0
  have hnorm1 : ‖(zetaComplex d ^ (m : ℤ)) ^ 2‖ = 1 := by
    rw [norm_pow, norm_zpow, norm_zetaComplex, one_zpow, one_pow]
  have hsq : (zetaComplex d ^ (m : ℤ)) ^ 2 = -2 := eq_neg_of_add_eq_zero_left h0
  rw [hsq] at hnorm1
  norm_num at hnorm1

/-- The rational function $X / (1 + X^2)$ is not defined at $\zeta_4$. -/
theorem not_isDefinedAt_div_one_add_sq_zetaComplex_4 :
    ¬ isDefinedAt (RatFunc.X / (1 + RatFunc.X ^ 2)) (zetaComplex 4) := by
  have hF : (RatFunc.X / (1 + RatFunc.X ^ 2) : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) (1 + X ^ 2) := by simp
  have hQ0 : (1 + X ^ 2 : ℚ[X]) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h; simp at h0
  have hcop : IsCoprime (X : ℚ[X]) (1 + X ^ 2) := ⟨-X, 1, by ring⟩
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr hF
  have hdvd : (1 + X ^ 2 : ℚ[X]) ∣ (RatFunc.X / (1 + RatFunc.X ^ 2) : RatFunc ℚ).denom :=
    hcop.symm.dvd_of_dvd_mul_left ⟨_, by rw [← hcross, mul_comm]⟩
  have hζ4 : IsPrimitiveRoot (zetaComplex 4) 4 := isPrimitiveRoot_zetaComplex (by decide)
  have hroot : Polynomial.aeval (zetaComplex 4) (1 + X ^ 2 : ℚ[X]) = 0 := by
    simp only [map_add, map_one, map_pow, Polynomial.aeval_X]
    have h2 : zetaComplex 4 ^ 2 ≠ 1 := fun h2 ↦ by
      have hdvd4 := hζ4.dvd_of_pow_eq_one 2 h2; omega
    have hfac : (zetaComplex 4 ^ 2 - 1) * (1 + zetaComplex 4 ^ 2) = 0 := by
      linear_combination hζ4.pow_eq_one
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h2)
  obtain ⟨R, hR⟩ := hdvd
  rw [isDefinedAt_def, hR, map_mul, hroot, zero_mul]
  exact not_not.mpr rfl

/-- Modulo $6$, $\phi_6(\psi_{15}) = \phi_6([1] - [-1])$. -/
theorem mahlerModHom_6_mahlerPsi_15 :
    mahlerModHom 6 (mahlerPsi 15) = mahlerModHom 6 invSymmetryMinus := by
  simp only [mahlerPsi_15, invSymmetryMinus_def, map_add, map_sub, mahlerModHom_single,
    OneMemClass.coe_one, Int.cast_one, coe_negOneNonZeroInt, Int.cast_neg, Int.cast_ofNat]
  have h15 : (15 : ZMod 6) = 3 := by decide
  have h5 : (5 : ZMod 6) = -1 := by decide
  rw [h15, h5]
  abel

/-- Modulo $6$, $\phi_6(\psi_{15}) \neq 0$. -/
theorem mahlerModHom_6_mahlerPsi_15_ne_zero : mahlerModHom 6 (mahlerPsi 15) ≠ 0 := by
  rw [mahlerModHom_6_mahlerPsi_15, invSymmetryMinus_def, map_sub,
    mahlerModHom_single, mahlerModHom_single]
  simp only [OneMemClass.coe_one, Int.cast_one, coe_negOneNonZeroInt, Int.cast_neg]
  intro h0
  have hc := congrArg (fun x : MonoidAlgebra ℤ (ZMod 6) ↦ x.coeff (1 : ZMod 6)) h0
  change (Finsupp.single (1 : ZMod 6) (1 : ℤ)) 1 -
      (Finsupp.single (-1 : ZMod 6) (1 : ℤ)) 1 = 0 at hc
  have hne : (1 : ZMod 6) ≠ (-1 : ZMod 6) := by decide
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hc
  omega

/-- The rational function $X / (X^2 + 1)$ is annihilated by $[1] - [-1]$. -/
theorem invSymmetryMinus_mem_mahlerAnnihilator_div_sq_add_one :
    invSymmetryMinus ∈ mahlerAnnihilator (RatFunc.X / (RatFunc.X ^ 2 + 1)) := by
  rw [mem_mahlerAnnihilator_iff, mahlerAction_invSymmetryMinus, map_div₀, map_add, map_pow,
    map_one, substZPow_X, coe_negOneNonZeroInt, zpow_neg_one]
  have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hsub : (RatFunc.X : RatFunc ℚ)⁻¹ / ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 + 1) =
      RatFunc.X / (RatFunc.X ^ 2 + 1) := by
    rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hX0)]
    have hnum : (RatFunc.X : RatFunc ℚ) ^ 2 * (RatFunc.X : RatFunc ℚ)⁻¹ = RatFunc.X := by
      rw [sq, mul_assoc, mul_inv_cancel₀ hX0, mul_one]
    have hden : (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ)⁻¹ ^ 2 + 1) =
        RatFunc.X ^ 2 + 1 := by
      rw [mul_add, mul_one, ← mul_pow, mul_inv_cancel₀ hX0, one_pow, add_comm]
    rw [hnum, hden]
  rw [hsub, sub_self]

/-- The Fekete rational function $f_0(X) = X / (1 - X)$ satisfies $([1] + [-1]) f_0 = -1$. -/
theorem mahlerAction_invSymmetryPlus_feketeBase :
    mahlerAction invSymmetryPlus (RatFunc.X / (1 - RatFunc.X)) = -1 := by
  rw [mahlerAction_invSymmetryPlus, map_div₀, map_sub, map_one, substZPow_X,
    coe_negOneNonZeroInt, zpow_neg_one]
  have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hden0 : (1 : RatFunc ℚ) - RatFunc.X ≠ 0 := by
    have hpoly : (1 - X : ℚ[X]) ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h; simp at h0
    simpa using RatFunc.algebraMap_ne_zero hpoly
  have hsub : (RatFunc.X : RatFunc ℚ)⁻¹ / (1 - (RatFunc.X : RatFunc ℚ)⁻¹) =
      (-1 : RatFunc ℚ) / (1 - RatFunc.X) := by
    rw [← mul_div_mul_left _ _ hX0, mul_inv_cancel₀ hX0, mul_sub, mul_one, mul_inv_cancel₀ hX0,
      show (RatFunc.X : RatFunc ℚ) - 1 = -(1 - RatFunc.X) by ring, div_neg, neg_div]
  rw [hsub, ← add_div, show (RatFunc.X : RatFunc ℚ) + -1 = -(1 - RatFunc.X) by ring, neg_div,
    div_self hden0]

/-- The shifted Fekete rational function $f_1(X) = X / (1 - X) + 1 / 2$ is annihilated by
$[1] + [-1]$. -/
theorem invSymmetryPlus_mem_mahlerAnnihilator_shiftedFekete :
    invSymmetryPlus ∈
      mahlerAnnihilator (RatFunc.X / (1 - RatFunc.X) + RatFunc.C (1 / 2)) := by
  rw [mem_mahlerAnnihilator_iff, map_add, mahlerAction_invSymmetryPlus_feketeBase,
    mahlerAction_invSymmetryPlus, substZPow_C, ← map_add]
  have h1 : (1 / 2 : ℚ) + (1 / 2 : ℚ) = 1 := by norm_num
  rw [h1, map_one, neg_add_cancel]

/-- For every $n > 1$, the constant shift $1 / 2$ does not change the $n$-th necklace rational
function of $X / (1 - X)$. -/
theorem necklaceRatFunc_shiftedFekete_eq {n : ℕ} (hn : 1 < n) :
    necklaceRatFunc n (RatFunc.X / (1 - RatFunc.X) + RatFunc.C (1 / 2)) =
      necklaceRatFunc n (RatFunc.X / (1 - RatFunc.X)) := by
  rw [necklaceRatFunc_add, necklaceRatFunc_C_of_one_lt hn (1 / 2), add_zero]

/-- Fekete-polynomial specialization via the shifted function $f_1(X) = X / (1 - X) + 1 / 2$: for
$n > 1$ and $d \ge 1$, if $\phi_d(\psi_n) \in \langle \phi_d([1] + [-1]) \rangle$ and
$X / (1 - X)$ is defined at $\zeta_d^a$ for every $a \in \mathrm{Supp}(\psi_n)$, then $\Phi_d$ is a
factor of $M_n(X / (1 - X))$. -/
theorem isCyclotomicFactor_necklaceRatFunc_feketeBase_of_invSymmetryPlus {n d : ℕ}
    (hn : 1 < n) (hd : 0 < d)
    (hψ : mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryPlus})
    (hf : ∀ a ∈ (mahlerPsi n).coeff.support,
      isDefinedAt (RatFunc.X / (1 - RatFunc.X)) (zetaComplex d ^ (a : ℤ))) :
    isCyclotomicFactor d (necklaceRatFunc n (RatFunc.X / (1 - RatFunc.X))) := by
  rw [← necklaceRatFunc_shiftedFekete_eq hn, necklaceRatFunc_def]
  exact isCyclotomicFactor_mahlerAction_of_invSymmetryPlus hd hψ
    invSymmetryPlus_mem_mahlerAnnihilator_shiftedFekete
    fun a ha ↦ isDefinedAt_add (hf a ha) (isDefinedAt_C (1 / 2) _)

/-- Explicit modulo-$6$ lifting example for $\alpha = 3[7] + [-5] + 2[5] + 2[11] + 4[3]$ and
$\beta = 4([7] + [-7]) + 2([3] + [-3]) \in \langle [1] + [-1] \rangle$. -/
theorem example_invSymmetryPlus_lift_mod_6 :
    let a7 : ℤ⁰ := ⟨7, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    let an5 : ℤ⁰ := ⟨-5, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    let a5 : ℤ⁰ := ⟨5, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    let a11 : ℤ⁰ := ⟨11, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    let a3 : ℤ⁰ := ⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    let α : MonoidAlgebra ℤ ℤ⁰ :=
      MonoidAlgebra.single a7 3 + MonoidAlgebra.single an5 1 + MonoidAlgebra.single a5 2 +
        MonoidAlgebra.single a11 2 + MonoidAlgebra.single a3 4
    let β : MonoidAlgebra ℤ ℤ⁰ :=
      (4 : ℤ) • (MonoidAlgebra.single a7 1 + MonoidAlgebra.single (negOneNonZeroInt * a7) 1) +
        (2 : ℤ) • (MonoidAlgebra.single a3 1 + MonoidAlgebra.single (negOneNonZeroInt * a3) 1)
    β ∈ Ideal.span {invSymmetryPlus} ∧
      mahlerModHom 6 α = mahlerModHom 6 β ∧
      ∀ b ∈ β.coeff.support, b ∈ α.coeff.support ∨ negOneNonZeroInt * b ∈ α.coeff.support := by
  intro a7 an5 a5 a11 a3 α β
  have hβ_eq : β = (MonoidAlgebra.single a7 4 + MonoidAlgebra.single a3 2) * invSymmetryPlus := by
    simp only [β, invSymmetryPlus_def, add_mul, mul_add, MonoidAlgebra.single_mul_single,
      mul_one, smul_add, zsmul_single_one]
    rw [mul_comm a7 negOneNonZeroInt, mul_comm a3 negOneNonZeroInt]
    abel
  refine ⟨Ideal.mem_span_singleton.mpr ⟨_, by rw [mul_comm, ← hβ_eq]⟩, ?_, ?_⟩
  · simp only [α, β, map_add, map_zsmul, mahlerModHom_single]
    have hc7 : ((a7 : ℤ) : ZMod 6) = (1 : ZMod 6) := by decide
    have hcn5 : ((an5 : ℤ) : ZMod 6) = (1 : ZMod 6) := by decide
    have hc5 : ((a5 : ℤ) : ZMod 6) = (5 : ZMod 6) := by decide
    have hc11 : ((a11 : ℤ) : ZMod 6) = (5 : ZMod 6) := by decide
    have hc3 : ((a3 : ℤ) : ZMod 6) = (3 : ZMod 6) := by decide
    have hcn7 : (((negOneNonZeroInt * a7 : ℤ⁰) : ℤ) : ZMod 6) = (5 : ZMod 6) := by
      rw [Submonoid.coe_mul, coe_negOneNonZeroInt]; decide
    have hcn3 : (((negOneNonZeroInt * a3 : ℤ⁰) : ℤ) : ZMod 6) = (3 : ZMod 6) := by
      rw [Submonoid.coe_mul, coe_negOneNonZeroInt]; decide
    rw [hc7, hcn5, hc5, hc11, hc3, hcn7, hcn3, smul_add, smul_add,
      zsmul_single_one, zsmul_single_one, zsmul_single_one]
    have h1 : MonoidAlgebra.single (1 : ZMod 6) (3 : ℤ) + MonoidAlgebra.single 1 1 =
        MonoidAlgebra.single 1 4 := by rw [← MonoidAlgebra.single_add]; rfl
    have h5 : MonoidAlgebra.single (5 : ZMod 6) (2 : ℤ) + MonoidAlgebra.single 5 2 =
        MonoidAlgebra.single 5 4 := by rw [← MonoidAlgebra.single_add]; rfl
    have h3 : MonoidAlgebra.single (3 : ZMod 6) (2 : ℤ) + MonoidAlgebra.single 3 2 =
        MonoidAlgebra.single 3 4 := by rw [← MonoidAlgebra.single_add]; rfl
    rw [h1, h3, add_assoc (MonoidAlgebra.single (1 : ZMod 6) (4 : ℤ)), h5]
  · have hα_supp : ∀ x : ℤ⁰, x = a7 ∨ x = a3 → x ∈ α.coeff.support := by
      intro x hx
      rw [Finsupp.mem_support_iff]
      change (Finsupp.single a7 (3 : ℤ) + Finsupp.single an5 (1 : ℤ) + Finsupp.single a5 (2 : ℤ) +
          Finsupp.single a11 (2 : ℤ) + Finsupp.single a3 (4 : ℤ)) x ≠ 0
      rcases hx with rfl | rfl
      · have h1 : a7 ≠ an5 := by decide
        have h2 : a7 ≠ a5 := by decide
        have h3 : a7 ≠ a11 := by decide
        have h4 : a7 ≠ a3 := by decide
        simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
          Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4]
      · have h1 : a3 ≠ a7 := by decide
        have h2 : a3 ≠ an5 := by decide
        have h3 : a3 ≠ a5 := by decide
        have h4 : a3 ≠ a11 := by decide
        simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
          Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4]
    intro b hb
    rw [hβ_eq] at hb
    refine support_mul_invSymmetryPlus_subset (fun a ha ↦ ?_) hb
    rw [Finsupp.mem_support_iff] at ha
    change (Finsupp.single a7 (4 : ℤ) + Finsupp.single a3 (2 : ℤ)) a ≠ 0 at ha
    by_cases h1 : a = a7
    · exact hα_supp a (Or.inl h1)
    · by_cases h2 : a = a3
      · exact hα_supp a (Or.inr h2)
      · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2] at ha

/-- For $f(X) = X / (1 + X^2)$, $\Phi_6$ is a factor of $M_{15}(f)$ via the inversion symmetry
$[1] - [-1] \in \mathrm{Ann}_R(f)$. -/
theorem isCyclotomicFactor_6_necklaceRatFunc_15_div_one_add_sq :
    isCyclotomicFactor 6 (necklaceRatFunc 15 (RatFunc.X / (1 + RatFunc.X ^ 2))) := by
  have hsym : invSymmetryMinus ∈ mahlerAnnihilator (RatFunc.X / (1 + RatFunc.X ^ 2)) := by
    rw [add_comm (1 : RatFunc ℚ) (RatFunc.X ^ 2)]
    exact invSymmetryMinus_mem_mahlerAnnihilator_div_sq_add_one
  have hmem : mahlerModHom 6 (mahlerPsi 15) ∈ Ideal.span {mahlerModHom 6 invSymmetryMinus} := by
    rw [mahlerModHom_6_mahlerPsi_15]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [necklaceRatFunc_def]
  refine isCyclotomicFactor_mahlerAction_of_invSymmetryMinus (by decide : 0 < 6) hmem hsym
    fun a _ ↦ ?_
  rw [isDefinedAt_iff_exists_div]
  refine ⟨X, 1 + X ^ 2, by simp, ?_⟩
  simp only [map_add, map_one, map_pow, Polynomial.aeval_X]
  intro h0
  have hsq : (zetaComplex 6 ^ (a : ℤ)) ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
  have h6 : zetaComplex 6 ^ 6 = 1 := (isPrimitiveRoot_zetaComplex (by decide : 0 < 6)).pow_eq_one
  have hcube : ((zetaComplex 6 ^ (a : ℤ)) ^ 2) ^ 3 = 1 := by
    calc ((zetaComplex 6 ^ (a : ℤ)) ^ 2) ^ 3
        = (zetaComplex 6 ^ (a : ℤ)) ^ (6 : ℕ) := by rw [← pow_mul]
      _ = (zetaComplex 6 ^ (6 : ℕ)) ^ (a : ℤ) := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = 1 := by rw [h6, one_zpow]
  rw [hsq] at hcube
  norm_num at hcube


end Papers.arxiv_2606_02324
