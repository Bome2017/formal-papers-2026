module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Dimmock, "Non-Induced Representations
   in Characteristic Zero", arXiv:2610.33086, https://arxiv.org/abs/2610.33086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Data.Finsupp.Multiset

/-!
# Monomial Quotient Bases, Polarization, and Mod-`p` Group Algebra Presentations

This module develops the commutative-algebraic infrastructure underlying Proposition 8, the
associated-graded dimension calculation (`main.tex:238-271`), Lemma 9, and Theorem 11(2) of Sean
Dimmock, *Non-Induced Representations in Characteristic Zero* (`arXiv:2610.33086`).

## Main declarations

* `Papers.«arxiv-2610.33086».scaledVarsPowIdeal`: the monomial ideal
  `(u_1^{b_1}, ..., u_r^{b_r})^m` in `R[u_1, ..., u_r]`.
* `Papers.«arxiv-2610.33086».quotientScaledVarsPowLinearEquiv` and
  `Papers.«arxiv-2610.33086».finrank_quotient_scaledVarsPowIdeal`: explicit reduced-monomial free
  basis over any commutative ring `R` and closed-form dimension formula
  `(∏_i b_i) * (r + m - 1).choose r`.
* `Papers.«arxiv-2610.33086».piZModPowAlgEquiv`: shifted-generator isomorphism
  `(ZMod p)[u_1, ..., u_r] ⧸ (u_1^{p^{a_1}}, ..., u_r^{p^{a_r}}) ≃ₐ[ZMod p]
    (ZMod p)[∏_i C_{p^{a_i}}]` (`main.tex:211, 288`).
* `Papers.«arxiv-2610.33086».sum_range_pow_eq_sub_one_pow`: identity
  `∑_{k=0}^{p-1} y^k = (y - 1)^{p-1}` in characteristic `p` (`main.tex:215-217`).
* `Papers.«arxiv-2610.33086».monomial_mem_span_linearForm_pow`: polarization of homogeneous
  degree-`(p - 1)` monomials via `(p - 1)`-st powers of linear forms over `ZMod p`
  (`main.tex:229-230`).

-/

public section

open scoped MonoidAlgebra

namespace Papers.arxiv_2610_33086

section ZModAlgEquivHelper

/-- Any ring isomorphism between `ZMod p`-algebras (`p ≠ 0`) is automatically a `ZMod p`-algebra
isomorphism. -/
def algEquivZModOfRingEquiv {p : ℕ} [NeZero p] {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B] (e : A ≃+* B) : A ≃ₐ[ZMod p] B :=
  AlgEquiv.ofRingEquiv (f := e) fun c => by
    rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast]

end ZModAlgEquivHelper

section MonomialQuotientBasis

/-- The monomial ideal `(u_1^{b_1}, ..., u_r^{b_r})^m` in `MvPolynomial (Fin r) R`. -/
noncomputable def scaledVarsPowIdeal (R : Type*) [CommSemiring R] {r : ℕ} (b : Fin r → ℕ)
    (m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  (Ideal.span (Set.range fun i : Fin r => (MvPolynomial.X i) ^ (b i))) ^ m

theorem scaledVarsPowIdeal_def (R : Type*) [CommSemiring R] {r : ℕ} (b : Fin r → ℕ) (m : ℕ) :
    scaledVarsPowIdeal R b m =
      (Ideal.span (Set.range fun i : Fin r => (MvPolynomial.X i) ^ (b i))) ^ m := by
  rfl

theorem scaledVarsPowIdeal_ones (R : Type*) [CommSemiring R] (r m : ℕ) :
    scaledVarsPowIdeal R (fun _ : Fin r => 1) m =
      (MvPolynomial.idealOfVars (Fin r) R) ^ m := by
  simp [scaledVarsPowIdeal, MvPolynomial.idealOfVars]

private theorem sum_div_add_single {r : ℕ} {b : Fin r → ℕ} (hb : ∀ i, 0 < b i)
    (s : Fin r →₀ ℕ) (j : Fin r) :
    (∑ i : Fin r, (s + Finsupp.single j (b j)) i / b i) =
      (∑ i : Fin r, s i / b i) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => s i / b i) (Finset.mem_univ j)]
  have hSame : ∑ i ∈ Finset.univ.erase j, (s + Finsupp.single j (b j)) i / b i =
      ∑ i ∈ Finset.univ.erase j, s i / b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero]
  have hAt : (s + Finsupp.single j (b j)) j / b j = s j / b j + 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_div_right _ (hb j)]
  rw [hSame, hAt]
  ring

theorem scaledVarsPowIdeal_eq_span_monomial (R : Type*) [CommSemiring R] {r : ℕ}
    {b : Fin r → ℕ} (hb : ∀ i, 0 < b i) (m : ℕ) :
    scaledVarsPowIdeal R b m =
      Ideal.span ((fun s => MvPolynomial.monomial s (1 : R)) ''
        { s : Fin r →₀ ℕ | m ≤ ∑ i : Fin r, s i / b i }) := by
  let genIdeal : Ideal (MvPolynomial (Fin r) R) :=
    Ideal.span (Set.range fun i : Fin r => (MvPolynomial.X i) ^ (b i))
  let monIdeal (k : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
    Ideal.span ((fun s => MvPolynomial.monomial s (1 : R)) ''
      { s : Fin r →₀ ℕ | k ≤ ∑ i : Fin r, s i / b i })
  change genIdeal ^ m = monIdeal m
  refine le_antisymm ?_ ?_
  · induction m with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      have h1 : (1 : MvPolynomial (Fin r) R) = MvPolynomial.monomial 0 1 := rfl
      rw [h1]
      exact Ideal.subset_span ⟨0, Nat.zero_le _, rfl⟩
    | succ k ih =>
      rw [pow_succ, Ideal.mul_le]
      intro x hx y hy
      have hx' : x ∈ monIdeal k := ih hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨s, hs, rfl⟩
        induction hy using Submodule.span_induction with
        | mem v hv =>
          rcases hv with ⟨j, rfl⟩
          dsimp only
          have hXj : (MvPolynomial.X j : MvPolynomial (Fin r) R) ^ (b j) =
              MvPolynomial.monomial (Finsupp.single j (b j)) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          rw [hXj, MvPolynomial.monomial_mul_monomial, mul_one]
          refine Ideal.subset_span ⟨s + Finsupp.single j (b j), ?_, rfl⟩
          change k + 1 ≤ ∑ i : Fin r, (s + Finsupp.single j (b j)) i / b i
          rw [sum_div_add_single hb s j]
          exact Nat.add_le_add_right hs 1
        | zero => simp
        | add v₁ v₂ _ _ ih₁ ih₂ =>
          rw [mul_add]
          exact (monIdeal (k + 1)).add_mem ih₁ ih₂
        | smul c v _ ihv =>
          rw [mul_smul_comm]
          exact (monIdeal (k + 1)).smul_mem c ihv
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        rw [add_mul]
        exact (monIdeal (k + 1)).add_mem ih₁ ih₂
      | smul c u _ ihu =>
        rw [smul_mul_assoc]
        exact (monIdeal (k + 1)).smul_mem c ihu
  · rw [Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    revert s
    induction m with
    | zero =>
      intro s _
      rw [pow_zero, Ideal.one_eq_top]
      trivial
    | succ k ih =>
      intro s hs
      change k + 1 ≤ ∑ i : Fin r, s i / b i at hs
      have hPos : 0 < ∑ i : Fin r, s i / b i := by omega
      obtain ⟨j, _, hjPos⟩ : ∃ j ∈ Finset.univ, 0 < s j / b j :=
        Finset.sum_pos_iff.mp hPos |>.imp fun j hj => ⟨hj.1, hj.2⟩
      have hbj_le : b j ≤ s j := by
        by_contra hlt
        simp [Nat.div_eq_of_lt (not_le.mp hlt)] at hjPos
      let s' : Fin r →₀ ℕ := s - Finsupp.single j (b j)
      have hs_eq : s' + Finsupp.single j (b j) = s := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp [s', Nat.sub_add_cancel hbj_le]
        · simp [s', Finsupp.single_eq_of_ne hij]
      have hs'_sum : k ≤ ∑ i : Fin r, s' i / b i := by
        have hsum := sum_div_add_single hb s' j
        rw [hs_eq] at hsum
        omega
      have hFactor : (MvPolynomial.monomial s (1 : R)) =
          MvPolynomial.monomial s' 1 * (MvPolynomial.X j) ^ (b j) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hs_eq]
      rw [pow_succ, hFactor]
      exact Ideal.mul_mem_mul (ih s' hs'_sum) (Ideal.subset_span ⟨j, rfl⟩)

theorem mem_scaledVarsPowIdeal_iff {R : Type*} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    (hb : ∀ i, 0 < b i) {m : ℕ} {f : MvPolynomial (Fin r) R} :
    f ∈ scaledVarsPowIdeal R b m ↔ ∀ s ∈ f.support, m ≤ ∑ i : Fin r, s i / b i := by
  rw [scaledVarsPowIdeal_eq_span_monomial R hb m, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h s hs
    obtain ⟨si, hsi_mem, hsi_le⟩ := h s hs
    exact le_trans hsi_mem (Finset.sum_le_sum fun i _ => Nat.div_le_div_right (hsi_le i))
  · intro h s hs
    exact ⟨s, h s hs, le_rfl⟩

/-- Index type of reduced multi-indices `s : Fin r →₀ ℕ` satisfying `∑_i ⌊s_i / b_i⌋ < m`. -/
abbrev ReducedMonomialIdx {r : ℕ} (b : Fin r → ℕ) (m : ℕ) : Type :=
  { s : Fin r →₀ ℕ // ∑ i : Fin r, s i / b i < m }

private noncomputable def piAntidiagEquivSym (r d : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin r)) d ≃ Sym (Fin r) d :=
  { toFun := fun q =>
      let f : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm q.1
      ⟨Finsupp.toMultiset f, by
        rw [Finsupp.card_toMultiset_eq_degree, Finsupp.degree_eq_sum]
        exact (Finset.mem_piAntidiag.mp q.2).1⟩
    invFun := fun ms =>
      let f : Fin r →₀ ℕ := Multiset.toFinsupp ms.1
      ⟨f, Finset.mem_piAntidiag.mpr ⟨by
        rw [← Finsupp.degree_eq_sum, ← Finsupp.card_toMultiset_eq_degree,
          Multiset.toFinsupp_toMultiset]
        exact ms.2, fun _ _ => Finset.mem_univ _⟩⟩
    left_inv := fun q => by
      ext i
      change Multiset.toFinsupp (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm q.1)) i = q.1 i
      rw [Finsupp.toMultiset_toFinsupp]
      rfl
    right_inv := fun ms => by
      ext1
      change Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm
        (Finsupp.equivFunOnFinite (Multiset.toFinsupp ms.1))) = ms.1
      rw [Equiv.symm_apply_apply, Multiset.toFinsupp_toMultiset] }

private theorem sigmaPiAntidiag_ext {r m : ℕ}
    {x y : Σ d : Fin m, Finset.piAntidiag (Finset.univ : Finset (Fin r)) d.1}
    (hd : x.1 = y.1) (hq : ∀ i, x.2.1 i = y.2.1 i) : x = y := by
  rcases x with ⟨d₁, q₁, hq₁⟩
  rcases y with ⟨d₂, q₂, hq₂⟩
  dsimp only at hd hq
  subst hd
  congr 1
  ext i
  exact hq i

private noncomputable def reducedMonomialIdxEquiv {r : ℕ} {b : Fin r → ℕ}
    (hb : ∀ i, 0 < b i) (m : ℕ) :
    ReducedMonomialIdx b m ≃
      (Σ d : Fin m, Finset.piAntidiag (Finset.univ : Finset (Fin r)) d.1) ×
        (∀ i : Fin r, Fin (b i)) where
  toFun s :=
    (⟨⟨∑ i : Fin r, s.1 i / b i, s.2⟩,
      ⟨fun i => s.1 i / b i, Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ => Finset.mem_univ _⟩⟩⟩,
      fun i => ⟨s.1 i % b i, Nat.mod_lt _ (hb i)⟩)
  invFun p :=
    let q := p.1.2.1
    let rem := p.2
    ⟨Finsupp.equivFunOnFinite.symm (fun i => b i * q i + (rem i).1), by
      have hdiv : ∀ i : Fin r, (b i * q i + (rem i).1) / b i = q i := fun i => by
        rw [Nat.mul_add_div (hb i), Nat.div_eq_of_lt (rem i).2, add_zero]
      have hsum : (∑ i : Fin r, (b i * q i + (rem i).1) / b i) = p.1.1.1 := by
        rw [Finset.sum_congr rfl fun i _ => hdiv i]
        exact (Finset.mem_piAntidiag.mp p.1.2.2).1
      change (∑ i : Fin r, (b i * q i + (rem i).1) / b i) < m
      rw [hsum]
      exact p.1.1.2⟩
  left_inv s := by
    ext1
    ext i
    exact Nat.div_add_mod (s.1 i) (b i)
  right_inv := fun ⟨⟨d, q⟩, rem⟩ => by
    have hdiv : ∀ i : Fin r, (b i * q.1 i + (rem i).1) / b i = q.1 i := fun i => by
      rw [Nat.mul_add_div (hb i), Nat.div_eq_of_lt (rem i).2, add_zero]
    have hmod : ∀ i : Fin r, (b i * q.1 i + (rem i).1) % b i = (rem i).1 := fun i => by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (rem i).2]
    have hd_eq : (∑ i : Fin r, (b i * q.1 i + (rem i).1) / b i) = d.1 := by
      rw [Finset.sum_congr rfl fun i _ => hdiv i]
      exact (Finset.mem_piAntidiag.mp q.2).1
    refine Prod.ext ?_ ?_
    · exact sigmaPiAntidiag_ext (Fin.ext hd_eq) hdiv
    · ext i
      exact hmod i

/-- Hockey-stick identity (`main.tex:268-269`): for `1 ≤ r` and `1 ≤ m`,
`∑_{d=0}^{m-1} (r + d - 1).choose d = (r + m - 1).choose r`. -/
theorem sum_range_choose_eq_choose {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (∑ d ∈ Finset.range m, (r + d - 1).choose d) = (r + m - 1).choose r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k]
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : r + (k + 1) - 1 = (r - 1) + (k + 1) := by omega
    have hSymm : (r + (k + 1) - 1).choose (k + 1) = (r + (k + 1) - 1).choose (r - 1) := by
      rw [h1, Nat.choose_symm_add]
    have hPascal := Nat.choose_succ_succ (r + (k + 1) - 1) (r - 1)
    change ((r + (k + 1) - 1) + 1).choose ((r - 1) + 1) =
      (r + (k + 1) - 1).choose (r - 1) + (r + (k + 1) - 1).choose ((r - 1) + 1) at hPascal
    have hr_succ : (r - 1) + 1 = r := by omega
    have hTop : (r + (k + 1) - 1) + 1 = r + (k + 1 + 1) - 1 := by omega
    rw [hr_succ, hTop] at hPascal
    rw [hSymm, add_comm, ← hPascal]

theorem natCard_reducedMonomialIdx_eq_sum {r : ℕ} {b : Fin r → ℕ} (hb : ∀ i, 0 < b i) (m : ℕ) :
    Nat.card (ReducedMonomialIdx b m) =
      (∑ d ∈ Finset.range m, (r + d - 1).choose d) * ∏ i : Fin r, b i := by
  let eqv := reducedMonomialIdxEquiv hb m
  let : ∀ i : Fin r, NeZero (b i) := fun i => ⟨(hb i).ne'⟩
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_pi]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fintype.card_congr (piAntidiagEquivSym r d.1), Sym.card_sym_eq_choose, Fintype.card_fin]
  · refine Finset.prod_congr rfl fun i _ => Fintype.card_fin (b i)

/-- Explicit `R`-linear equivalence between finitely supported functions on `ReducedMonomialIdx b m`
and the monomial quotient `R[u_1, ..., u_r] ⧸ (u_1^{b_1}, ..., u_r^{b_r})^m` over any commutative
ring `R`. -/
noncomputable def quotientScaledVarsPowLinearEquiv (R : Type*) [CommRing R] {r : ℕ}
    {b : Fin r → ℕ} (hb : ∀ i, 0 < b i) (m : ℕ) :
    (ReducedMonomialIdx b m →₀ R) ≃ₗ[R]
      (MvPolynomial (Fin r) R ⧸ scaledVarsPowIdeal R b m) := by
  classical
  let : Fintype (ReducedMonomialIdx b m) :=
    Fintype.ofEquiv _ (reducedMonomialIdxEquiv hb m).symm
  let I := scaledVarsPowIdeal R b m
  let toQuot : (ReducedMonomialIdx b m →₀ R) →ₗ[R] (MvPolynomial (Fin r) R ⧸ I) :=
    Finsupp.linearCombination R
      (fun s : ReducedMonomialIdx b m => Ideal.Quotient.mk I (MvPolynomial.monomial s.1 1))
  let truncMap : MvPolynomial (Fin r) R →ₗ[R] (ReducedMonomialIdx b m →₀ R) :=
    ∑ s : ReducedMonomialIdx b m, (Finsupp.lsingle s).comp (MvPolynomial.lcoeff R s.1)
  have htrunc (f : MvPolynomial (Fin r) R) :
      truncMap f = ∑ s : ReducedMonomialIdx b m, Finsupp.single s (f.coeff s.1) := by
    simp [truncMap, LinearMap.sum_apply]
  have hKer : I.restrictScalars R ≤ LinearMap.ker truncMap := by
    intro f hf
    rw [LinearMap.mem_ker, htrunc]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hs_not : s.1 ∉ f.support := by
      intro hmem
      have hge := (mem_scaledVarsPowIdeal_iff hb).mp hf s.1 hmem
      exact not_le_of_gt s.2 hge
    rw [MvPolynomial.notMem_support_iff.mp hs_not, Finsupp.single_zero]
  let fromQuot : (MvPolynomial (Fin r) R ⧸ I) →ₗ[R] (ReducedMonomialIdx b m →₀ R) :=
    Submodule.liftQ (I.restrictScalars R) truncMap hKer
  exact
    { toQuot with
      invFun := fromQuot
      left_inv := fun v => by
        change fromQuot (toQuot v) = v
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add u w hu hw =>
          rw [map_add, map_add, hu, hw]
        | single s c =>
          have hto : toQuot (Finsupp.single s c) =
              Ideal.Quotient.mk I (MvPolynomial.monomial s.1 c) := by
            simp only [toQuot, Finsupp.linearCombination_single]
            have hsmul : c • Ideal.Quotient.mk I (MvPolynomial.monomial s.1 1) =
                Ideal.Quotient.mk I (c • MvPolynomial.monomial s.1 1) := rfl
            rw [hsmul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hto]
          change truncMap (MvPolynomial.monomial s.1 c) = Finsupp.single s c
          rw [htrunc, Finset.sum_eq_single s]
          · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
          · intro u _ hus
            have hValNe : s.1 ≠ u.1 := fun hEq => hus (Subtype.ext hEq.symm)
            simp [MvPolynomial.coeff_monomial, hValNe]
          · intro hAbs
            exact False.elim (hAbs (Finset.mem_univ s))
      right_inv := fun q => by
        change toQuot (fromQuot q) = q
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hfrom : fromQuot (Ideal.Quotient.mk I f) = truncMap f := rfl
        rw [hfrom]
        have hto : toQuot (truncMap f) = Ideal.Quotient.mk I
            (∑ s : ReducedMonomialIdx b m, MvPolynomial.monomial s.1 (f.coeff s.1)) := by
          rw [htrunc, map_sum, map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [toQuot, Finsupp.linearCombination_single]
          have hsmul : (f.coeff s.1) • Ideal.Quotient.mk I (MvPolynomial.monomial s.1 1) =
              Ideal.Quotient.mk I ((f.coeff s.1) • MvPolynomial.monomial s.1 1) := rfl
          rw [hsmul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hto, Ideal.Quotient.eq]
        rw [mem_scaledVarsPowIdeal_iff hb]
        intro t ht
        by_contra hlt
        let tIdx : ReducedMonomialIdx b m := ⟨t, not_le.mp hlt⟩
        have hCoeff0 : ((∑ s : ReducedMonomialIdx b m,
            MvPolynomial.monomial s.1 (f.coeff s.1)) - f).coeff t = 0 := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
          have hSumEq : (∑ s : ReducedMonomialIdx b m,
              (MvPolynomial.monomial s.1 (f.coeff s.1)).coeff t) = f.coeff t := by
            rw [Finset.sum_eq_single tIdx]
            · simp [tIdx]
            · intro s _ hsNe
              have hValNe : s.1 ≠ t := fun hEq => hsNe (Subtype.ext hEq)
              simp [MvPolynomial.coeff_monomial, hValNe]
            · intro hAbs
              exact False.elim (hAbs (Finset.mem_univ tIdx))
          rw [hSumEq, sub_self]
        exact (MvPolynomial.mem_support_iff.mp ht) hCoeff0 }

theorem free_quotient_scaledVarsPowIdeal (R : Type*) [CommRing R] {r : ℕ}
    {b : Fin r → ℕ} (hb : ∀ i, 0 < b i) (m : ℕ) :
    Module.Free R (MvPolynomial (Fin r) R ⧸ scaledVarsPowIdeal R b m) :=
  Module.Free.of_equiv (quotientScaledVarsPowLinearEquiv R hb m)

theorem finrank_quotient_scaledVarsPowIdeal_eq_sum (F : Type*) [Field F]
    {r : ℕ} {b : Fin r → ℕ} (hb : ∀ i, 0 < b i) (m : ℕ) :
    Module.finrank F (MvPolynomial (Fin r) F ⧸ scaledVarsPowIdeal F b m) =
      (∑ d ∈ Finset.range m, (r + d - 1).choose d) * ∏ i : Fin r, b i := by
  classical
  let : Fintype (ReducedMonomialIdx b m) :=
    Fintype.ofEquiv _ (reducedMonomialIdxEquiv hb m).symm
  rw [← (quotientScaledVarsPowLinearEquiv F hb m).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, natCard_reducedMonomialIdx_eq_sum hb m]

theorem finrank_quotient_scaledVarsPowIdeal (F : Type*) [Field F]
    {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {b : Fin r → ℕ} (hb : ∀ i, 0 < b i) :
    Module.finrank F (MvPolynomial (Fin r) F ⧸ scaledVarsPowIdeal F b m) =
      (∏ i : Fin r, b i) * (r + m - 1).choose r := by
  rw [finrank_quotient_scaledVarsPowIdeal_eq_sum F hb m, sum_range_choose_eq_choose hr hm, mul_comm]

end MonomialQuotientBasis

section GroupAlgebraShiftedPresentation

/-- Shifted polynomial evaluation `X_i ↦ e_{x_i} - 1` from `(ZMod p)[X_0, ..., X_{r-1}]` into the
mod-`p` group algebra `(ZMod p)[∏_{i : Fin r} Multiplicative (ZMod (p ^ a_i))]`. -/
noncomputable def piZModPowEvalAlgHom (p : ℕ) {r : ℕ} (a : Fin r → ℕ) :
    MvPolynomial (Fin r) (ZMod p) →ₐ[ZMod p]
      MonoidAlgebra (ZMod p) (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) :=
  MvPolynomial.aeval fun i : Fin r =>
    MonoidAlgebra.single (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ a i)))) 1 - 1

theorem piZModPowEvalAlgHom_X (p : ℕ) {r : ℕ} (a : Fin r → ℕ) (i : Fin r) :
    piZModPowEvalAlgHom p a (MvPolynomial.X i) =
      MonoidAlgebra.single (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ a i)))) 1 - 1 :=
  MvPolynomial.aeval_X _ i

/-- Truncated Frobenius ideal `(u_1^{p^{a_1}}, ..., u_r^{p^{a_r}})` in `(ZMod p)[u_1, ..., u_r]`. -/
noncomputable def piZModPowFrobeniusIdeal (p : ℕ) {r : ℕ} (a : Fin r → ℕ) :
    Ideal (MvPolynomial (Fin r) (ZMod p)) :=
  Ideal.span (Set.range fun i : Fin r => (MvPolynomial.X i) ^ (p ^ a i))

theorem piZModPowFrobeniusIdeal_def (p : ℕ) {r : ℕ} (a : Fin r → ℕ) :
    piZModPowFrobeniusIdeal p a =
      Ideal.span (Set.range fun i : Fin r => (MvPolynomial.X i) ^ (p ^ a i)) := by
  rfl

theorem sub_one_pow_char_pow_of_algebra_zmod {p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (y : A) (k : ℕ) :
    (y - 1) ^ (p ^ k) = y ^ (p ^ k) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hPoly : ((Polynomial.X - 1 : Polynomial (ZMod p)) ^ (p ^ k)) =
      Polynomial.X ^ (p ^ k) - 1 := by
    rw [sub_pow_char_pow, one_pow]
  simpa using congrArg (Polynomial.aeval y) hPoly

/-- Explicit `ZMod p`-algebra isomorphism
`(ZMod p)[u_1, ..., u_r] ⧸ (u_1^{p^{a_1}}, ..., u_r^{p^{a_r}}) ≃ₐ[ZMod p]
  (ZMod p)[∏_i C_{p^{a_i}}]` (`main.tex:211, 288`). -/
noncomputable def piZModPowAlgEquiv {p r : ℕ} (hp : p.Prime) {a : Fin r → ℕ}
    (ha : ∀ i, 0 < a i) :
    (MvPolynomial (Fin r) (ZMod p) ⧸ piZModPowFrobeniusIdeal p a) ≃ₐ[ZMod p]
      MonoidAlgebra (ZMod p) (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) := by
  have : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : ∀ i : Fin r, NeZero (p ^ a i) := fun i => ⟨pow_ne_zero (a i) hp.ne_zero⟩
  let I := piZModPowFrobeniusIdeal p a
  let Q := MvPolynomial (Fin r) (ZMod p) ⧸ I
  have hKerLe : I ≤ RingHom.ker (piZModPowEvalAlgHom p a).toRingHom := by
    change piZModPowFrobeniusIdeal p a ≤ _
    rw [piZModPowFrobeniusIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change (piZModPowEvalAlgHom p a ((MvPolynomial.X i) ^ (p ^ a i))) = 0
    rw [map_pow, piZModPowEvalAlgHom, MvPolynomial.aeval_X,
      sub_one_pow_char_pow_of_algebra_zmod hp, MonoidAlgebra.single_pow, one_pow]
    have hGenPow : (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ a i))) :
        ∀ j : Fin r, Multiplicative (ZMod (p ^ a j))) ^ (p ^ a i) = 1 := by
      ext j
      by_cases hij : j = i
      · subst hij
        apply Multiplicative.toAdd.injective
        simp [toAdd_pow]
      · simp [Pi.mulSingle_eq_of_ne hij]
    rw [hGenPow]
    exact sub_self 1
  let toGrp : Q →ₐ[ZMod p]
      MonoidAlgebra (ZMod p) (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) :=
    Ideal.Quotient.liftₐ I (piZModPowEvalAlgHom p a) fun x hx => hKerLe hx
  let uBar (i : Fin r) : Q := Ideal.Quotient.mk I (MvPolynomial.X i)
  have huPow : ∀ i : Fin r, (1 + uBar i) ^ (p ^ a i) = 1 := by
    intro i
    have hPolyPow : ((1 + MvPolynomial.X i : MvPolynomial (Fin r) (ZMod p)) ^ (p ^ a i)) =
        1 + (MvPolynomial.X i) ^ (p ^ a i) := by
      rw [add_pow_char_pow, one_pow]
    have hQuot := congrArg (Ideal.Quotient.mk I) hPolyPow
    rw [map_pow, map_add, map_one, map_add, map_one] at hQuot
    have hu0 : Ideal.Quotient.mk I ((MvPolynomial.X i) ^ (p ^ a i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    rw [hu0, add_zero] at hQuot
    exact hQuot
  let factorHom (i : Fin r) : Multiplicative (ZMod (p ^ a i)) →* Q :=
    { toFun := fun g => (1 + uBar i) ^ (Multiplicative.toAdd g).val
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        have hval : (Multiplicative.toAdd (g₁ * g₂)).val =
            ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % (p ^ a i) := by
          rw [toAdd_mul]
          exact ZMod.val_add _ _
        have hdiv := Nat.div_add_mod
          ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) (p ^ a i)
        rw [← pow_add, ← hdiv, pow_add, pow_mul, huPow i, one_pow, one_mul, hval] }
  let prodHom : (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) →* Q :=
    { toFun := fun g => ∏ i : Fin r, factorHom i (g i)
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
  let fromGrp : MonoidAlgebra (ZMod p) (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) →ₐ[ZMod p]
      Q :=
    MonoidAlgebra.lift (R := ZMod p) (M := ∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) (A := Q)
      prodHom
  refine AlgEquiv.ofAlgHom toGrp fromGrp ?_ ?_
  · apply MonoidAlgebra.algHom_ext
    · intro g
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fromGrp]
      rw [MonoidAlgebra.lift_single, one_smul]
      simp only [prodHom, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
      have hFactor : ∀ i : Fin r, toGrp (factorHom i (g i)) =
          MonoidAlgebra.single (Pi.mulSingle i (g i)) 1 := by
        intro i
        simp only [factorHom, MonoidHom.coe_mk, OneHom.coe_mk, map_pow, map_add, map_one]
        have hBar : toGrp (uBar i) =
            MonoidAlgebra.single
              (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ a i)))) 1 - 1 :=
          MvPolynomial.aeval_X _ i
        rw [hBar, add_sub_cancel, MonoidAlgebra.single_pow, one_pow, ← Pi.mulSingle_pow]
        congr 2
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [Finset.prod_congr rfl fun i _ => hFactor i]
      have hProdSingle : ∀ s : Finset (Fin r),
          (∏ i ∈ s, MonoidAlgebra.single
            (Pi.mulSingle i (g i) : ∀ j : Fin r, Multiplicative (ZMod (p ^ a j))) (1 : ZMod p)) =
            MonoidAlgebra.single (∏ i ∈ s, Pi.mulSingle i (g i)) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MonoidAlgebra.one_def]
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, MonoidAlgebra.single_mul_single,
            one_mul]
      rw [hProdSingle Finset.univ]
      congr 1
      ext j
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp
      · intro i _ hij
        exact Pi.mulSingle_eq_of_ne hij.symm _
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ j))
    · ext
  · have hCompEq : (fromGrp.comp toGrp).comp (Ideal.Quotient.mkₐ (ZMod p) I) =
        (AlgHom.id (ZMod p) Q).comp (Ideal.Quotient.mkₐ (ZMod p) I) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change fromGrp (toGrp (Ideal.Quotient.mk I (MvPolynomial.X i))) = uBar i
      have hBar : toGrp (Ideal.Quotient.mk I (MvPolynomial.X i)) =
          MonoidAlgebra.single (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ a i)))) 1 - 1 :=
        MvPolynomial.aeval_X _ i
      rw [hBar, map_sub, map_one fromGrp]
      change (MonoidAlgebra.lift (R := ZMod p) (M := _) (A := Q)) prodHom
        (MonoidAlgebra.single (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ a i)))) 1) - 1 =
        uBar i
      rw [MonoidAlgebra.lift_single, one_smul]
      simp only [prodHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Finset.prod_eq_single i]
      · have hgt1 : 1 < p ^ a i := one_lt_pow₀ hp.one_lt (ha i).ne'
        dsimp only [factorHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [Pi.mulSingle_eq_same, toAdd_ofAdd, ZMod.val_one'' hgt1.ne', pow_one,
          add_sub_cancel_left]
      · intro j _ hji
        dsimp only [factorHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [Pi.mulSingle_eq_of_ne hji, toAdd_one, ZMod.val_zero, pow_zero]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ i))
    ext q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact AlgHom.congr_fun hCompEq f

theorem piZModPowEvalAlgHom_surjective {p r : ℕ} (hp : p.Prime) {a : Fin r → ℕ}
    (ha : ∀ i, 0 < a i) :
    Function.Surjective (piZModPowEvalAlgHom p a) := by
  intro y
  obtain ⟨q, hq⟩ := (piZModPowAlgEquiv hp ha).surjective y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨f, hq⟩

theorem ker_piZModPowEvalAlgHom {p r : ℕ} (hp : p.Prime) {a : Fin r → ℕ} (ha : ∀ i, 0 < a i) :
    RingHom.ker (piZModPowEvalAlgHom p a).toRingHom = piZModPowFrobeniusIdeal p a := by
  ext f
  rw [RingHom.mem_ker]
  change (piZModPowAlgEquiv hp ha) (Ideal.Quotient.mk (piZModPowFrobeniusIdeal p a) f) = 0 ↔
    f ∈ piZModPowFrobeniusIdeal p a
  rw [← map_zero (piZModPowAlgEquiv hp ha), (piZModPowAlgEquiv hp ha).injective.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

end GroupAlgebraShiftedPresentation

section Polarization

/-- Polynomial identity `∑_{k=0}^{p-1} y^k = (y - 1)^{p-1}` in any commutative `ZMod p`-algebra for
a prime `p` (`main.tex:215-217`). -/
theorem sum_range_pow_eq_sub_one_pow {p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (y : A) :
    (∑ k ∈ Finset.range p, y ^ k) = (y - 1) ^ (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hPoly : (∑ k ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ k) =
      (Polynomial.X - 1) ^ (p - 1) := by
    have hX1_ne : (Polynomial.X - 1 : Polynomial (ZMod p)) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero 1
    apply mul_right_cancel₀ hX1_ne
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (by have := hp.two_le; omega),
      sub_pow_char, one_pow]
  have hEval := congrArg (Polynomial.aeval y) hPoly
  simpa using hEval

/-- Polarization lemma (`main.tex:229-230`): over `ZMod p` (`p` prime), the `(p - 1)`-st powers of
linear forms `∑_{i=1}^r a_i X_i` (`a ∈ (ZMod p)^r`) span all monic degree-`(p - 1)` monomials over
`ZMod p`. -/
theorem monomial_mem_span_linearForm_pow {p r : ℕ} (hp : p.Prime) {d : Fin r →₀ ℕ}
    (hd : d.degree = p - 1) :
    MvPolynomial.monomial d (1 : ZMod p) ∈
      Submodule.span (ZMod p)
        (Set.range fun a : Fin r → ZMod p =>
          (∑ i : Fin r, MvPolynomial.C (a i) * MvPolynomial.X i) ^ (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  let Idx := Finset.piAntidiag (Finset.univ : Finset (Fin r)) (p - 1)
  let V := Idx → ZMod p
  let genVec (a : Fin r → ZMod p) : V :=
    fun k => (Nat.multinomial Finset.univ k.1 : ZMod p) * ∏ i : Fin r, (a i) ^ (k.1 i)
  let W : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range genVec)
  have hMultNeZero : ∀ k : Idx, (Nat.multinomial Finset.univ k.1 : ZMod p) ≠ 0 := by
    intro k hk0
    have hdvd : p ∣ Nat.multinomial Finset.univ k.1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hk0
    have hSpec := Nat.multinomial_spec Finset.univ k.1
    rw [(Finset.mem_piAntidiag.mp k.2).1] at hSpec
    have hdvdFact : p ∣ Nat.factorial (p - 1) := by
      rw [← hSpec]
      exact dvd_mul_of_dvd_right hdvd _
    have hNotDvdFact : ∀ m : ℕ, m < p → ¬ p ∣ Nat.factorial m := by
      intro m hm
      induction m with
      | zero => exact hp.not_dvd_one
      | succ m ih =>
        rw [Nat.factorial_succ]
        intro hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
        · exact ih (by omega) h2
    exact hNotDvdFact (p - 1) (Nat.sub_lt hp.pos Nat.one_pos) hdvdFact
  have hW_top : W = ⊤ := by
    by_contra hNeTop
    obtain ⟨φ, hφ_ne0, hφ_ker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hNeTop) inferInstance
    have hex_k : ∃ k₀ : Idx, φ (Pi.single k₀ 1) ≠ 0 := by
      by_contra hAll0
      have hAll0' : ∀ k₀ : Idx, φ (Pi.single k₀ 1) = 0 := fun k₀ =>
        not_ne_iff.mp fun hne => hAll0 ⟨k₀, hne⟩
      apply hφ_ne0
      refine LinearMap.ext fun v => ?_
      have hv : v = ∑ k : Idx, v k • Pi.single k 1 := by
        ext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro x _ hxk
          simp [Pi.single_eq_of_ne hxk.symm]
        · intro hAbs
          exact False.elim (hAbs (Finset.mem_univ k))
      rw [hv, map_sum]
      simp [hAll0']
    obtain ⟨k₀, hk₀⟩ := hex_k
    let cCoeff (k : Idx) : ZMod p :=
      φ (Pi.single k 1) * (Nat.multinomial Finset.univ k.1 : ZMod p)
    let F : MvPolynomial (Fin r) (ZMod p) :=
      ∑ k : Idx, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.1) (cCoeff k)
    let t₀ : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm k₀.1
    have ht₀_deg : t₀.degree = p - 1 := by
      rw [Finsupp.degree_eq_sum]
      exact (Finset.mem_piAntidiag.mp k₀.2).1
    have hCoeff_t₀ : F.coeff t₀ ≠ 0 := by
      simp only [F, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single k₀]
      · simp only [MvPolynomial.coeff_monomial, t₀, ↓reduceIte]
        exact mul_ne_zero hk₀ (hMultNeZero k₀)
      · intro k _ hkNe
        have htNe : Finsupp.equivFunOnFinite.symm k.1 ≠ t₀ := by
          intro hEq
          apply hkNe
          ext i
          exact congrFun (congrArg Finsupp.equivFunOnFinite hEq) i
        simp [MvPolynomial.coeff_monomial, htNe]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ k₀))
    have hTotDeg : F.totalDegree = t₀.degree := by
      refine le_antisymm ?_ ?_
      · rw [MvPolynomial.totalDegree]
        apply Finset.sup_le
        intro m hm
        obtain ⟨k, _, hk_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by simpa [F, MvPolynomial.coeff_sum] using MvPolynomial.mem_support_iff.mp hm)
        have hEqm : Finsupp.equivFunOnFinite.symm k.1 = m := by
          by_contra hNe
          simp [hNe] at hk_nz
        rw [← hEqm]
        change (Finsupp.equivFunOnFinite.symm k.1).degree ≤ t₀.degree
        rw [ht₀_deg, Finsupp.degree_eq_sum]
        exact le_of_eq (Finset.mem_piAntidiag.mp k.2).1
      · exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hCoeff_t₀)
    have htS : ∀ i : Fin r, t₀ i < (Finset.univ : Finset (ZMod p)).card := by
      intro i
      rw [Finset.card_univ, ZMod.card]
      have hle : t₀ i ≤ t₀.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hp_pos := hp.pos
      omega
    obtain ⟨a, _, ha_nz⟩ :=
      MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero F t₀ hCoeff_t₀ hTotDeg
        (fun _ => Finset.univ) htS
    apply ha_nz
    have hEvalEq : MvPolynomial.eval a F = φ (genVec a) := by
      simp only [F, map_sum, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hGen : genVec a = ∑ k : Idx,
          ((Nat.multinomial Finset.univ k.1 : ZMod p) * ∏ i : Fin r, a i ^ k.1 i) •
            Pi.single k 1 := by
        ext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp [genVec]
        · intro x _ hxk
          simp [Pi.single_eq_of_ne hxk.symm]
        · intro hAbs
          exact False.elim (hAbs (Finset.mem_univ k))
      rw [hGen, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      change cCoeff k * (∏ x : Fin r, a x ^ k.1 x) = _
      dsimp only [cCoeff]
      ring
    rw [hEvalEq]
    have hmem : φ (genVec a) ∈ W.map φ := ⟨genVec a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩
    rwa [hφ_ker, Submodule.mem_bot] at hmem
  have hd_mem : (d : Fin r → ℕ) ∈ Idx :=
    Finset.mem_piAntidiag.mpr ⟨by rwa [← Finsupp.degree_eq_sum], fun _ _ => Finset.mem_univ _⟩
  let k_d : Idx := ⟨d, hd_mem⟩
  have hLinearExpand : ∀ a : Fin r → ZMod p,
      (∑ i : Fin r, MvPolynomial.C (a i) * MvPolynomial.X i) ^ (p - 1) =
        ∑ k : Idx, (genVec a k) •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.1) (1 : ZMod p) := by
    intro a
    rw [Finset.sum_pow_eq_sum_piAntidiag, ← Finset.sum_attach Idx]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hProd : (∏ i : Fin r, (MvPolynomial.C (a i) * MvPolynomial.X i) ^ (k.1 i)) =
        MvPolynomial.C (∏ i : Fin r, a i ^ k.1 i) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.1) 1 := by
      simp_rw [mul_pow, ← map_pow, Finset.prod_mul_distrib, ← map_prod]
      congr 1
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [hProd, ← mul_assoc]
    have hCastC : (Nat.multinomial Finset.univ k.1 : MvPolynomial (Fin r) (ZMod p)) =
        MvPolynomial.C (Nat.multinomial Finset.univ k.1 : ZMod p) := by
      rw [map_natCast]
    rw [hCastC, ← map_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  let linMap : V →ₗ[ZMod p] MvPolynomial (Fin r) (ZMod p) :=
    { toFun := fun v =>
        ∑ k : Idx, v k • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.1) 1
      map_add' := fun u v => by
        change ∑ k : Idx, (u k + v k) • _ = _
        simp_rw [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        change ∑ k : Idx, (c * v k) • _ = c • ∑ k : Idx, v k • _
        simp_rw [mul_smul, ← Finset.smul_sum] }
  have hMapSpan : ∀ v ∈ W, linMap v ∈ Submodule.span (ZMod p)
      (Set.range fun a : Fin r → ZMod p =>
        (∑ i : Fin r, MvPolynomial.C (a i) * MvPolynomial.X i) ^ (p - 1)) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, rfl⟩
      change ∑ k : Idx, genVec a k • _ ∈ _
      rw [← hLinearExpand a]
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ih
  let vTarget : V := Pi.single k_d 1
  have hv_mem : vTarget ∈ W := by rw [hW_top]; trivial
  have hTargetEq : linMap vTarget = MvPolynomial.monomial d 1 := by
    simp only [linMap, LinearMap.coe_mk, AddHom.coe_mk, vTarget]
    rw [Finset.sum_eq_single k_d]
    · simp only [Pi.single_eq_same, one_smul]
      apply congrArg (fun m => MvPolynomial.monomial m (1 : ZMod p))
      ext i
      rfl
    · intro k _ hkd
      simp [Pi.single_eq_of_ne hkd]
    · intro hAbs
      exact False.elim (hAbs (Finset.mem_univ k_d))
  rw [← hTargetEq]
  exact hMapSpan vTarget hv_mem

end Polarization

end Papers.arxiv_2610_33086
