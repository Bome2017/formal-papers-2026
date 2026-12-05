module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Negacyclic Rings, Flat Kähler Torus, and Key Bundle Geometry

Formalizes Section 3 (`\label{sec:geom}`) of Andrea Rondelli, *"Z-Sigil: A Public-Key Cryptosystem
with Chained Selection over a Fiber Bundle of Module-Lattice Keys"* (`arXiv:2609.38668v1`):

All declarations live in `namespace Papers.arxiv_2609_38668`.

1. **Negacyclic rings (`\eqref{eq:ring}`, `\eqref{eq:negacyclic}`)**: `NegacyclicIntRing`,
   `NegacyclicRing`, `intMk`, `modMk`, `redModq`, `intCoeffEquiv`, `coeffEquiv`,
   `card_negacyclicRing`, `intCoeffEquiv_mul`, `coeffEquiv_mul`.
2. **Module inner product and adjoint identity (Section 3.3)**: `vecInner`,
   `vecInner_transpose_left` (`⟪s, Aᵀ r⟫ = ⟪A s, r⟫`), `redModqVec`, `redModqMat`.
3. **Flat Kähler torus and `q`-torsion (`\eqref{eq:iota}`, Section 3.1)**:
   `fullRankLattice`, `FlatTorus`, `kahlerForm`, `fderiv_kahlerForm`, `extDeriv_kahlerForm`,
   `kahlerForm_nondegenerate`, `TorusQTorsion`, `torusIota`, `card_torusQTorsion`.
4. **Key bundle and plaintext-fed walk (Definitions 3.1 & 3.2)**: `KeyBundle`, `bundleProj`,
   `secretSection`, `errorSection`, `publicSection`, `fibreEndo`,
   `publicSection_eq_fibreEndo_add_errorSection` (`\eqref{eq:sections}`),
   `constantPolyTorsionEmb`, `defaultParamKeyBundle`, `DomainHash`, `xorDomainHash`,
   `chainState`, `blockSelector`, `blockMask`, `maskedBlock`, `messageWalk`, `PullbackBundle`,
   `pullbackSecretSection`, `pullbackSecretSection_vec_eq`.

## Source correspondence

* `Z-Sigil_version2.tex`, Section 3 (`\label{sec:geom}`):
  Section 3.1 (`\label{eq:ring}`, `\label{eq:iota}`), Section 3.2 (`\label{def:bundle}`,
  `\label{eq:sections}`, `\label{def:walk}`), and Section 3.3 (`\label{eq:negacyclic}`).
-/

public section

namespace Papers.arxiv_2609_38668

open scoped Matrix

/-! ### Negacyclic polynomial rings `RInt` and `R_q` -/

section NegacyclicRings

private lemma monic_X_pow_add_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X ^ n + 1 : Polynomial R).Monic := Polynomial.monic_X_pow_add_C 1 (by omega)

private lemma degree_X_pow_add_one_le (R : Type*) [CommRing R] (n : ℕ) :
    (Polynomial.X ^ n + 1 : Polynomial R).degree ≤ n :=
  (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_X_pow_le n)
    (Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))

private lemma degree_sum_monomial_lt (R : Type*) [CommRing R] (n : ℕ) (v : Fin n → R) :
    (∑ j : Fin n, Polynomial.monomial j.val (v j)).degree < n :=
  (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j _ ↦
    (Polynomial.degree_monomial_le j.val (v j)).trans_lt (WithBot.coe_lt_coe.mpr j.isLt))

private noncomputable def polyQuotCoeffHom (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial R →+ (Fin n → R) where
  toFun p i := (p %ₘ (Polynomial.X ^ n + 1)).coeff i.val
  map_zero' := by ext i; simp
  map_add' p₁ p₂ := by ext i; rw [Polynomial.add_modByMonic, Polynomial.coeff_add, Pi.add_apply]

private noncomputable def polyQuotCoeffEquiv (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial R ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) ≃+ (Fin n → R) where
  toFun := QuotientAddGroup.lift (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}).toAddSubgroup
    (polyQuotCoeffHom R n) fun p hp ↦ by
      rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hp
      have hmod : p %ₘ (Polynomial.X ^ n + 1) = 0 %ₘ (Polynomial.X ^ n + 1) :=
        Polynomial.modByMonic_eq_of_dvd_sub (monic_X_pow_add_one R hn) (by simpa using hp)
      rw [Polynomial.zero_modByMonic] at hmod; ext i; simp [polyQuotCoeffHom, hmod]
  invFun v := Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)})
    (∑ j : Fin n, Polynomial.monomial j.val (v j))
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ p =>
      change Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)})
        (∑ j : Fin n, Polynomial.monomial j.val ((p %ₘ (Polynomial.X ^ n + 1)).coeff j.val)) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) p
      rw [Polynomial.sum_modByMonic_coeff (monic_X_pow_add_one R hn)
        (degree_X_pow_add_one_le R n), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      rw [Ideal.mem_span_singleton]
      exact Polynomial.dvd_modByMonic_sub p (Polynomial.X ^ n + 1)
  right_inv v := by
    ext i; rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    · have hmon := monic_X_pow_add_one R hn
      have hdeg : (∑ j : Fin n, Polynomial.monomial j.val (v j)).degree <
          (Polynomial.X ^ n + 1 : Polynomial R).degree := by
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero, ← Polynomial.C_1,
          Polynomial.natDegree_X_pow_add_C]; exact degree_sum_monomial_lt R n v
      change ((∑ j : Fin n, Polynomial.monomial j.val (v j)) %ₘ
        (Polynomial.X ^ n + 1)).coeff i.val = v i
      rw [(Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg, Polynomial.finsetSum_coeff]
      simp [Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  map_add' x y := map_add _ x y

private lemma polyQuotCoeffEquiv_mk (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (p : Polynomial R) (i : Fin n) : polyQuotCoeffEquiv R n hn
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) p) i =
      (p %ₘ (Polynomial.X ^ n + 1)).coeff i.val := rfl

private lemma polyQuotCoeffEquiv_symm_apply (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (v : Fin n → R) : (polyQuotCoeffEquiv R n hn).symm v = Ideal.Quotient.mk
      (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)})
      (∑ j : Fin n, Polynomial.monomial j.val (v j)) := rfl

private lemma polyQuotCoeffEquiv_mk_of_degree_lt (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    {p : Polynomial R} (hp : p.degree < n) (i : Fin n) : polyQuotCoeffEquiv R n hn
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) p) i =
      p.coeff i.val := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hmon := monic_X_pow_add_one R hn
    have hdeg : p.degree < (Polynomial.X ^ n + 1 : Polynomial R).degree := by
      rwa [Polynomial.degree_eq_natDegree hmon.ne_zero, ← Polynomial.C_1,
        Polynomial.natDegree_X_pow_add_C]
    rw [polyQuotCoeffEquiv_mk, (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg]

private lemma polyQuotCoeffEquiv_C_mul (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (r : R) (x : Polynomial R ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) (i : Fin n) :
    polyQuotCoeffEquiv R n hn (Ideal.Quotient.mk
      (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) (Polynomial.C r) * x) i =
      r * polyQuotCoeffEquiv R n hn x i := by
  induction x using Quotient.inductionOn with
  | _ p =>
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    · have hmon := monic_X_pow_add_one R hn; set rem := p %ₘ (Polynomial.X ^ n + 1)
      have hdeg : (Polynomial.C r * rem).degree < (Polynomial.X ^ n + 1 : Polynomial R).degree :=
        (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le le_rfl).trans_lt
          (by rw [zero_add]; exact Polynomial.degree_modByMonic_lt p hmon))
      have hdvd : (Polynomial.X ^ n + 1) ∣ Polynomial.C r * p - Polynomial.C r * rem := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right
          (dvd_sub_comm.mp (Polynomial.dvd_modByMonic_sub p (Polynomial.X ^ n + 1))) _
      have hmod : (Polynomial.C r * p) %ₘ (Polynomial.X ^ n + 1) = Polynomial.C r * rem := by
        rw [Polynomial.modByMonic_eq_of_dvd_sub hmon hdvd]
        exact (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg
      let I := Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}
      have hp' : (⟦p⟧ : Polynomial R ⧸ I) = Ideal.Quotient.mk I p := rfl
      have hmul' : Ideal.Quotient.mk I (Polynomial.C r) * Ideal.Quotient.mk I p =
          Ideal.Quotient.mk I (Polynomial.C r * p) := rfl
      rw [hp', hmul', polyQuotCoeffEquiv_mk, polyQuotCoeffEquiv_mk, hmod, Polynomial.coeff_C_mul]

private lemma polyQuotCoeffEquiv_X_pow_mul_X_pow (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (a b c : Fin n) : polyQuotCoeffEquiv R n hn (Ideal.Quotient.mk
      (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) (Polynomial.X ^ a.val) *
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)})
        (Polynomial.X ^ b.val)) c =
      (if a.val + b.val = c.val then (1 : R) else 0) -
        (if a.val + b.val = c.val + n then (1 : R) else 0) := by
  rw [← map_mul, ← pow_add]
  by_cases hab : a.val + b.val < n
  · have hdeg : (Polynomial.X ^ (a.val + b.val) : Polynomial R).degree < n :=
      (Polynomial.degree_X_pow_le _).trans_lt (WithBot.coe_lt_coe.mpr hab)
    rw [polyQuotCoeffEquiv_mk_of_degree_lt R n hn hdeg c, Polynomial.coeff_X_pow]
    have hne : a.val + b.val ≠ c.val + n := by omega
    simp [hne, eq_comm]
  · have hlt : a.val + b.val - n < n := by omega
    have hexp : a.val + b.val = (a.val + b.val - n) + n := by omega
    let I := Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}
    have hxn : Ideal.Quotient.mk I (Polynomial.X ^ n) = (-1 : Polynomial R ⧸ I) := by
      rw [eq_neg_iff_add_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_add,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    conv_lhs => rw [hexp, pow_add, map_mul, hxn, mul_neg_one, map_neg]
    rw [Pi.neg_apply]
    have hdeg : (Polynomial.X ^ (a.val + b.val - n) : Polynomial R).degree < n :=
      (Polynomial.degree_X_pow_le _).trans_lt (WithBot.coe_lt_coe.mpr hlt)
    rw [polyQuotCoeffEquiv_mk_of_degree_lt R n hn hdeg c, Polynomial.coeff_X_pow]
    have hne1 : a.val + b.val ≠ c.val := by omega
    have hiff : c.val = a.val + b.val - n ↔ a.val + b.val = c.val + n := by omega
    simp [hne1, hiff]

private lemma polyQuotCoeffEquiv_mul (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (x y : Polynomial R ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) (c : Fin n) :
    polyQuotCoeffEquiv R n hn (x * y) c =
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1.val + ij.2.val = c.val),
        polyQuotCoeffEquiv R n hn x ij.1 * polyQuotCoeffEquiv R n hn y ij.2) -
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1.val + ij.2.val = c.val + n),
        polyQuotCoeffEquiv R n hn x ij.1 * polyQuotCoeffEquiv R n hn y ij.2) := by
  let e := polyQuotCoeffEquiv R n hn
  let mk := Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)})
  have hx : x = ∑ i : Fin n, mk (Polynomial.C (e x i)) * mk (Polynomial.X ^ i.val) := by
    conv_lhs => rw [← e.symm_apply_apply x]; rw [polyQuotCoeffEquiv_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
  have hy : y = ∑ j : Fin n, mk (Polynomial.C (e y j)) * mk (Polynomial.X ^ j.val) := by
    conv_lhs => rw [← e.symm_apply_apply y]; rw [polyQuotCoeffEquiv_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
  conv_lhs => rw [hx, hy, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]; simp only [Finset.sum_apply]
  have hterm : ∀ i j : Fin n, e ((mk (Polynomial.C (e x i)) * mk (Polynomial.X ^ i.val)) *
      (mk (Polynomial.C (e y j)) * mk (Polynomial.X ^ j.val))) c =
      (if i.val + j.val = c.val then e x i * e y j else 0) -
        (if i.val + j.val = c.val + n then e x i * e y j else 0) := fun i j ↦ by
    have hmul : (mk (Polynomial.C (e x i)) * mk (Polynomial.X ^ i.val)) *
        (mk (Polynomial.C (e y j)) * mk (Polynomial.X ^ j.val)) =
        mk (Polynomial.C (e x i * e y j)) *
          (mk (Polynomial.X ^ i.val) * mk (Polynomial.X ^ j.val)) := by
      rw [map_mul (Polynomial.C : R →+* Polynomial R), map_mul mk]; ring
    rw [hmul, polyQuotCoeffEquiv_C_mul R n hn, polyQuotCoeffEquiv_X_pow_mul_X_pow R n hn]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
  simp_rw [Finset.sum_sub_distrib, ← Fintype.sum_prod_type']
  rw [Finset.sum_filter, Finset.sum_filter]

private lemma polyQuotCoeffEquiv_one (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    polyQuotCoeffEquiv R n hn 1 i = if i.val = 0 then 1 else 0 := by
  let I := Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}
  have h1 : (1 : Polynomial R ⧸ I) = Ideal.Quotient.mk I 1 := rfl
  rw [h1, polyQuotCoeffEquiv_mk_of_degree_lt R n hn
    (Polynomial.degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr hn)) i, Polynomial.coeff_one]

private lemma polyQuotCoeffEquiv_C (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (a : R) (i : Fin n) : polyQuotCoeffEquiv R n hn
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)}) (Polynomial.C a)) i =
      if i.val = 0 then a else 0 := by
  rw [polyQuotCoeffEquiv_mk_of_degree_lt R n hn
    (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hn)) i, Polynomial.coeff_C]

private lemma polyQuotCoeffEquiv_X_pow (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    {j : ℕ} (hj : j < n) (i : Fin n) : polyQuotCoeffEquiv R n hn
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial R)})
        (Polynomial.X ^ j)) i =
      if i.val = j then 1 else 0 := by
  rw [polyQuotCoeffEquiv_mk_of_degree_lt R n hn
    ((Polynomial.degree_X_pow_le j).trans_lt (WithBot.coe_lt_coe.mpr hj)) i, Polynomial.coeff_X_pow]

/-- The integer negacyclic polynomial ring `ℤ[X] / (X^n + 1)` used for unreduced representatives. -/
@[expose] noncomputable def NegacyclicIntRing (n : ℕ) : Type :=
  Polynomial ℤ ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial ℤ)}
noncomputable instance instCommRingNegacyclicIntRing (n : ℕ) : CommRing (NegacyclicIntRing n) :=
  inferInstanceAs (CommRing (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial ℤ)}))
noncomputable instance instInhabitedNegacyclicIntRing (n : ℕ) :
    Inhabited (NegacyclicIntRing n) := ⟨0⟩
/-- Canonical quotient ring homomorphism `ℤ[X] →+* NegacyclicIntRing n`. -/
@[expose] noncomputable def intMk (n : ℕ) : Polynomial ℤ →+* NegacyclicIntRing n :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial ℤ)})
/-- Surjectivity of `intMk n`. -/
theorem intMk_surjective (n : ℕ) : Function.Surjective (intMk n) := Ideal.Quotient.mk_surjective
/-- Quotient induction principle for `NegacyclicIntRing n`. -/
@[elab_as_elim] theorem intRing_induction_on {n : ℕ} {motive : NegacyclicIntRing n → Prop}
    (x : NegacyclicIntRing n) (h : ∀ p, motive (intMk n p)) : motive x := Quotient.inductionOn x h
/-- Kernel characterization for `intMk n`. -/
theorem intMk_eq_zero_iff (n : ℕ) (p : Polynomial ℤ) :
    intMk n p = 0 ↔ (Polynomial.X ^ n + 1) ∣ p := by
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial ℤ)}) p =
    (0 : Polynomial ℤ ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial ℤ)}) ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
/-- Equality criterion in `NegacyclicIntRing n`. -/
theorem intMk_eq_iff (n : ℕ) (p₁ p₂ : Polynomial ℤ) :
    intMk n p₁ = intMk n p₂ ↔ (Polynomial.X ^ n + 1) ∣ p₁ - p₂ := by
  rw [← sub_eq_zero, ← map_sub, intMk_eq_zero_iff]
@[simp] theorem intMk_X_pow_n (n : ℕ) : intMk n (Polynomial.X ^ n) = -1 := by
  rw [eq_neg_iff_add_eq_zero, ← map_one (intMk n), ← map_add, intMk_eq_zero_iff]

/-- The modular negacyclic polynomial ring `R_q = ℤ_q[X] / (X^n + 1)` (`\eqref{eq:ring}`). -/
@[expose] noncomputable def NegacyclicRing (q n : ℕ) : Type :=
  Polynomial (ZMod q) ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial (ZMod q))}
noncomputable instance instCommRingNegacyclicRing (q n : ℕ) : CommRing (NegacyclicRing q n) :=
  inferInstanceAs
    (CommRing (Polynomial (ZMod q) ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial (ZMod q))}))
noncomputable instance instInhabitedNegacyclicRing (q n : ℕ) :
    Inhabited (NegacyclicRing q n) := ⟨0⟩
/-- Canonical quotient ring homomorphism `ℤ_q[X] →+* NegacyclicRing q n`. -/
@[expose] noncomputable def modMk (q n : ℕ) : Polynomial (ZMod q) →+* NegacyclicRing q n :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial (ZMod q))})
/-- Surjectivity of `modMk q n`. -/
theorem modMk_surjective (q n : ℕ) : Function.Surjective (modMk q n) := Ideal.Quotient.mk_surjective
/-- Quotient induction principle for `NegacyclicRing q n`. -/
@[elab_as_elim] theorem negacyclicRing_induction_on {q n : ℕ} {motive : NegacyclicRing q n → Prop}
    (x : NegacyclicRing q n) (h : ∀ p, motive (modMk q n p)) : motive x := Quotient.inductionOn x h
/-- Kernel characterization for `modMk q n`. -/
theorem modMk_eq_zero_iff (q n : ℕ) (p : Polynomial (ZMod q)) :
    modMk q n p = 0 ↔ (Polynomial.X ^ n + 1) ∣ p := by
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial (ZMod q))}) p =
    (0 : Polynomial (ZMod q) ⧸ Ideal.span {(Polynomial.X ^ n + 1 : Polynomial (ZMod q))}) ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
/-- Equality criterion in `NegacyclicRing q n`. -/
theorem modMk_eq_iff (q n : ℕ) (p₁ p₂ : Polynomial (ZMod q)) :
    modMk q n p₁ = modMk q n p₂ ↔ (Polynomial.X ^ n + 1) ∣ p₁ - p₂ := by
  rw [← sub_eq_zero, ← map_sub, modMk_eq_zero_iff]
@[simp] theorem modMk_X_pow_n (q n : ℕ) : modMk q n (Polynomial.X ^ n) = -1 := by
  rw [eq_neg_iff_add_eq_zero, ← map_one (modMk q n), ← map_add, modMk_eq_zero_iff]

/-- Canonical modulo-`q` reduction `NegacyclicIntRing n →+* NegacyclicRing q n`. -/
@[expose] noncomputable def redModq (q n : ℕ) : NegacyclicIntRing n →+* NegacyclicRing q n :=
  Ideal.quotientMap (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial (ZMod q))})
    (Polynomial.mapRingHom (Int.castRingHom (ZMod q)))
    (fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨k, rfl⟩
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨k.map (Int.castRingHom (ZMod q)), by simp⟩)
@[simp] theorem redModq_intMk (q n : ℕ) (p : Polynomial ℤ) :
    redModq q n (intMk n p) = modMk q n (p.map (Int.castRingHom (ZMod q))) := rfl
/-- Surjectivity of `redModq q n`. -/
theorem redModq_surjective (q n : ℕ) : Function.Surjective (redModq q n) := by
  intro y; obtain ⟨p, rfl⟩ := modMk_surjective q n y
  obtain ⟨p₀, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod q)) ZMod.intCast_surjective p
  exact ⟨intMk n p₀, rfl⟩

/-- Canonical coefficient additive equivalence `NegacyclicIntRing n ≃+ (Fin n → ℤ)` for `1 ≤ n`. -/
noncomputable def intCoeffEquiv (n : ℕ) (hn : 1 ≤ n) : NegacyclicIntRing n ≃+ (Fin n → ℤ) :=
  polyQuotCoeffEquiv ℤ n hn
theorem intCoeffEquiv_zero (n : ℕ) (hn : 1 ≤ n) : intCoeffEquiv n hn 0 = 0 := map_zero _
theorem intCoeffEquiv_add (n : ℕ) (hn : 1 ≤ n) (a b : NegacyclicIntRing n) :
    intCoeffEquiv n hn (a + b) = intCoeffEquiv n hn a + intCoeffEquiv n hn b := map_add _ a b
theorem intCoeffEquiv_sub (n : ℕ) (hn : 1 ≤ n) (a b : NegacyclicIntRing n) :
    intCoeffEquiv n hn (a - b) = intCoeffEquiv n hn a - intCoeffEquiv n hn b := map_sub _ a b
theorem intCoeffEquiv_neg (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n) :
    intCoeffEquiv n hn (-a) = -intCoeffEquiv n hn a := map_neg _ a
theorem intCoeffEquiv_symm_apply (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℤ) :
    (intCoeffEquiv n hn).symm v = intMk n (∑ j : Fin n, Polynomial.monomial j.val (v j)) :=
  polyQuotCoeffEquiv_symm_apply ℤ n hn v
theorem intCoeffEquiv_apply_symm (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℤ) :
    intCoeffEquiv n hn ((intCoeffEquiv n hn).symm v) = v := (intCoeffEquiv n hn).apply_symm_apply v
/-- Coefficient extraction for polynomials of degree `< n` in `NegacyclicIntRing n`. -/
theorem intCoeffEquiv_intMk_of_degree_lt (n : ℕ) (hn : 1 ≤ n) {p : Polynomial ℤ}
    (hp : p.degree < n) (i : Fin n) : intCoeffEquiv n hn (intMk n p) i = p.coeff i.val :=
  polyQuotCoeffEquiv_mk_of_degree_lt ℤ n hn hp i
@[simp] theorem intCoeffEquiv_one (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    intCoeffEquiv n hn 1 i = if i.val = 0 then 1 else 0 := polyQuotCoeffEquiv_one ℤ n hn i
/-- Coefficient extraction for constant integer polynomials in `NegacyclicIntRing n`. -/
theorem intCoeffEquiv_C (n : ℕ) (hn : 1 ≤ n) (a : ℤ) (i : Fin n) :
    intCoeffEquiv n hn (intMk n (Polynomial.C a)) i = if i.val = 0 then a else 0 :=
  polyQuotCoeffEquiv_C ℤ n hn a i
@[simp] theorem intCoeffEquiv_X_pow (n : ℕ) (hn : 1 ≤ n) {j : ℕ} (hj : j < n) (i : Fin n) :
    intCoeffEquiv n hn ((intMk n Polynomial.X) ^ j) i = if i.val = j then 1 else 0 := by
  rw [← map_pow]; exact polyQuotCoeffEquiv_X_pow ℤ n hn hj i
@[simp] theorem intCoeffEquiv_X (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    intCoeffEquiv n (by omega) (intMk n Polynomial.X) i = if i.val = 1 then 1 else 0 := by
  simpa using intCoeffEquiv_X_pow n (by omega) (j := 1) (by omega) i

/-- Canonical coefficient additive equivalence `NegacyclicRing q n ≃+ (Fin n → ZMod q)`
for `1 ≤ n`. -/
noncomputable def coeffEquiv (q n : ℕ) (hn : 1 ≤ n) :
    NegacyclicRing q n ≃+ (Fin n → ZMod q) := polyQuotCoeffEquiv (ZMod q) n hn
theorem coeffEquiv_zero (q n : ℕ) (hn : 1 ≤ n) : coeffEquiv q n hn 0 = 0 := map_zero _
theorem coeffEquiv_add (q n : ℕ) (hn : 1 ≤ n) (a b : NegacyclicRing q n) :
    coeffEquiv q n hn (a + b) = coeffEquiv q n hn a + coeffEquiv q n hn b := map_add _ a b
theorem coeffEquiv_sub (q n : ℕ) (hn : 1 ≤ n) (a b : NegacyclicRing q n) :
    coeffEquiv q n hn (a - b) = coeffEquiv q n hn a - coeffEquiv q n hn b := map_sub _ a b
theorem coeffEquiv_neg (q n : ℕ) (hn : 1 ≤ n) (a : NegacyclicRing q n) :
    coeffEquiv q n hn (-a) = -coeffEquiv q n hn a := map_neg _ a
theorem coeffEquiv_symm_apply (q n : ℕ) (hn : 1 ≤ n) (v : Fin n → ZMod q) :
    (coeffEquiv q n hn).symm v = modMk q n (∑ j : Fin n, Polynomial.monomial j.val (v j)) :=
  polyQuotCoeffEquiv_symm_apply (ZMod q) n hn v
theorem coeffEquiv_apply_symm (q n : ℕ) (hn : 1 ≤ n) (v : Fin n → ZMod q) :
    coeffEquiv q n hn ((coeffEquiv q n hn).symm v) = v := (coeffEquiv q n hn).apply_symm_apply v
/-- Coefficient extraction for polynomials of degree `< n` in `NegacyclicRing q n`. -/
theorem coeffEquiv_modMk_of_degree_lt (q n : ℕ) (hn : 1 ≤ n)
    {p : Polynomial (ZMod q)} (hp : p.degree < n) (i : Fin n) :
    coeffEquiv q n hn (modMk q n p) i = p.coeff i.val :=
  polyQuotCoeffEquiv_mk_of_degree_lt (ZMod q) n hn hp i
@[simp] theorem coeffEquiv_redModq (q n : ℕ) (hn : 1 ≤ n)
    (a : NegacyclicIntRing n) (i : Fin n) :
    coeffEquiv q n hn (redModq q n a) i = (intCoeffEquiv n hn a i : ZMod q) := by
  induction a using intRing_induction_on with
  | h p =>
    have hmon := monic_X_pow_add_one ℤ hn
    have hmap : (Polynomial.X ^ n + 1 : Polynomial ℤ).map (Int.castRingHom (ZMod q)) =
        (Polynomial.X ^ n + 1 : Polynomial (ZMod q)) := by simp
    change (polyQuotCoeffEquiv (ZMod q) n hn)
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial (ZMod q))})
          (p.map (Int.castRingHom (ZMod q)))) i =
      ((polyQuotCoeffEquiv ℤ n hn)
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ n + 1 : Polynomial ℤ)}) p) i : ZMod q)
    rw [polyQuotCoeffEquiv_mk, polyQuotCoeffEquiv_mk, ← hmap,
      ← Polynomial.map_modByMonic (Int.castRingHom (ZMod q)) hmon,
      Polynomial.coeff_map, Int.coe_castRingHom]
@[simp] theorem coeffEquiv_one (q n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    coeffEquiv q n hn 1 i = if i.val = 0 then 1 else 0 := polyQuotCoeffEquiv_one (ZMod q) n hn i
/-- Coefficient extraction for constant modular polynomials in `NegacyclicRing q n`. -/
theorem coeffEquiv_C (q n : ℕ) (hn : 1 ≤ n) (a : ZMod q) (i : Fin n) :
    coeffEquiv q n hn (modMk q n (Polynomial.C a)) i = if i.val = 0 then a else 0 :=
  polyQuotCoeffEquiv_C (ZMod q) n hn a i
@[simp] theorem coeffEquiv_X_pow (q n : ℕ) (hn : 1 ≤ n)
    {j : ℕ} (hj : j < n) (i : Fin n) :
    coeffEquiv q n hn ((modMk q n Polynomial.X) ^ j) i = if i.val = j then 1 else 0 := by
  rw [← map_pow]; exact polyQuotCoeffEquiv_X_pow (ZMod q) n hn hj i
@[simp] theorem coeffEquiv_X (q n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    coeffEquiv q n (by omega) (modMk q n Polynomial.X) i = if i.val = 1 then 1 else 0 := by
  simpa using coeffEquiv_X_pow q n (by omega) (j := 1) (by omega) i
noncomputable instance instFintypeNegacyclicRing (q n : ℕ) [NeZero q] [NeZero n] :
    Fintype (NegacyclicRing q n) :=
  Fintype.ofEquiv (Fin n → ZMod q) (coeffEquiv q n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).symm
/-- Cardinality of `NegacyclicRing q n` is `q ^ n` when `q ≠ 0` and `n ≠ 0`. -/
@[simp] theorem card_negacyclicRing (q n : ℕ) [NeZero q] [NeZero n] :
    Fintype.card (NegacyclicRing q n) = q ^ n := by
  rw [Fintype.card_congr (coeffEquiv q n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).toEquiv]; simp
/-- Negacyclic multiplication formula in `NegacyclicIntRing n` (`\eqref{eq:negacyclic}`). -/
theorem intCoeffEquiv_mul (n : ℕ) (hn : 1 ≤ n) (a b : NegacyclicIntRing n) (c : Fin n) :
    intCoeffEquiv n hn (a * b) c =
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1.val + ij.2.val = c.val),
        intCoeffEquiv n hn a ij.1 * intCoeffEquiv n hn b ij.2) -
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1.val + ij.2.val = c.val + n),
        intCoeffEquiv n hn a ij.1 * intCoeffEquiv n hn b ij.2) :=
  polyQuotCoeffEquiv_mul ℤ n hn a b c
/-- Negacyclic multiplication formula in `NegacyclicRing q n` (`\eqref{eq:negacyclic}`). -/
theorem coeffEquiv_mul (q n : ℕ) (hn : 1 ≤ n)
    (a b : NegacyclicRing q n) (c : Fin n) :
    coeffEquiv q n hn (a * b) c =
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1.val + ij.2.val = c.val),
        coeffEquiv q n hn a ij.1 * coeffEquiv q n hn b ij.2) -
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ ij.1.val + ij.2.val = c.val + n),
        coeffEquiv q n hn a ij.1 * coeffEquiv q n hn b ij.2) :=
  polyQuotCoeffEquiv_mul (ZMod q) n hn a b c

end NegacyclicRings

/-! ### Module inner product, adjoint identity, and modular reductions -/

section ModuleInner

/-- Bilinear inner product `⟪a, b⟫ = ∑ j, a j * b j` on `Fin k → R` (Section 3.3). -/
@[expose] def vecInner {R : Type*} [CommSemiring R] {k : ℕ} :
    (Fin k → R) →ₗ[R] (Fin k → R) →ₗ[R] R where
  toFun a :=
    { toFun := fun b ↦ ∑ j : Fin k, a j * b j
      map_add' := fun b₁ b₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r b ↦ by simp [Finset.mul_sum, mul_left_comm] }
  map_add' a₁ a₂ := by ext b; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by ext b; simp [Finset.mul_sum, mul_assoc]

@[simp] theorem vecInner_apply {R : Type*} [CommSemiring R] {k : ℕ} (a b : Fin k → R) :
    vecInner a b = ∑ j : Fin k, a j * b j := rfl
/-- Left zero cancellation for `vecInner`. -/
theorem vecInner_zero_left {R : Type*} [CommSemiring R] {k : ℕ} (b : Fin k → R) :
    vecInner (0 : Fin k → R) b = 0 := by rw [map_zero, LinearMap.zero_apply]
/-- Right zero cancellation for `vecInner`. -/
theorem vecInner_zero_right {R : Type*} [CommSemiring R] {k : ℕ} (a : Fin k → R) :
    vecInner a (0 : Fin k → R) = 0 := map_zero (vecInner a)
/-- Left additivity for `vecInner`. -/
theorem vecInner_add_left {R : Type*} [CommSemiring R] {k : ℕ} (a₁ a₂ b : Fin k → R) :
    vecInner (a₁ + a₂) b = vecInner a₁ b + vecInner a₂ b := by rw [map_add, LinearMap.add_apply]
/-- Right additivity for `vecInner`. -/
theorem vecInner_add_right {R : Type*} [CommSemiring R] {k : ℕ} (a b₁ b₂ : Fin k → R) :
    vecInner a (b₁ + b₂) = vecInner a b₁ + vecInner a b₂ := map_add (vecInner a) b₁ b₂
/-- Left scalar linearity for `vecInner`. -/
theorem vecInner_smul_left {R : Type*} [CommSemiring R] {k : ℕ} (r : R) (a b : Fin k → R) :
    vecInner (r • a) b = r * vecInner a b := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
/-- Right scalar linearity for `vecInner`. -/
theorem vecInner_smul_right {R : Type*} [CommSemiring R] {k : ℕ}
    (r : R) (a b : Fin k → R) : vecInner a (r • b) = r * vecInner a b := map_smul (vecInner a) r b
/-- Symmetry of `vecInner` over any commutative semiring. -/
theorem vecInner_comm {R : Type*} [CommSemiring R] {k : ℕ} (a b : Fin k → R) :
    vecInner a b = vecInner b a := by
  simp only [vecInner_apply]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
/-- Adjoint identity `⟪s, Aᵀ r⟫ = ⟪A s, r⟫` over a commutative ring without invertibility
(Section 3.3). -/
theorem vecInner_transpose_left {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) (s r : Fin k → R) :
    vecInner s (Aᵀ *ᵥ r) = vecInner (A *ᵥ s) r := by
  simp only [vecInner_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
/-- Componentwise modulo-`q` reduction on vectors over `NegacyclicIntRing n`. -/
@[expose] noncomputable def redModqVec (q n : ℕ) {k : ℕ} (v : Fin k → NegacyclicIntRing n) :
    Fin k → NegacyclicRing q n := fun i ↦ redModq q n (v i)
/-- Entrywise modulo-`q` reduction on matrices over `NegacyclicIntRing n`. -/
@[expose] noncomputable def redModqMat (q n : ℕ) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) :
    Matrix (Fin k) (Fin k) (NegacyclicRing q n) := A.map (redModq q n)
@[simp] theorem redModqVec_apply (q n : ℕ) {k : ℕ} (v : Fin k → NegacyclicIntRing n) (i : Fin k) :
    redModqVec q n v i = redModq q n (v i) := rfl
@[simp] theorem redModqVec_zero (q n k : ℕ) :
    redModqVec q n (0 : Fin k → NegacyclicIntRing n) = 0 := by ext i; simp
@[simp] theorem redModqVec_add (q n : ℕ) {k : ℕ} (u v : Fin k → NegacyclicIntRing n) :
    redModqVec q n (u + v) = redModqVec q n u + redModqVec q n v := by ext i; simp
@[simp] theorem redModqVec_sub (q n : ℕ) {k : ℕ} (u v : Fin k → NegacyclicIntRing n) :
    redModqVec q n (u - v) = redModqVec q n u - redModqVec q n v := by ext i; simp
@[simp] theorem redModqVec_neg (q n : ℕ) {k : ℕ} (v : Fin k → NegacyclicIntRing n) :
    redModqVec q n (-v) = -redModqVec q n v := by ext i; simp
@[simp] theorem redModqMat_apply (q n : ℕ) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) (i j : Fin k) :
    redModqMat q n A i j = redModq q n (A i j) := rfl
@[simp] theorem redModqMat_zero (q n k : ℕ) :
    redModqMat q n (0 : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) = 0 := by ext i j; simp
@[simp] theorem redModqMat_add (q n : ℕ) {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) :
    redModqMat q n (A + B) = redModqMat q n A + redModqMat q n B := by ext i j; simp
@[simp] theorem redModqMat_sub (q n : ℕ) {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) :
    redModqMat q n (A - B) = redModqMat q n A - redModqMat q n B := by ext i j; simp
@[simp] theorem redModqMat_neg (q n : ℕ) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) :
    redModqMat q n (-A) = -redModqMat q n A := by ext i j; simp
@[simp] theorem redModqMat_transpose (q n : ℕ) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) :
    redModqMat q n Aᵀ = (redModqMat q n A)ᵀ := rfl
@[simp] theorem redModqVec_mulVec (q n : ℕ) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) (v : Fin k → NegacyclicIntRing n) :
    redModqVec q n (A *ᵥ v) = redModqMat q n A *ᵥ redModqVec q n v := by
  ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
@[simp] theorem vecInner_redModqVec (q n : ℕ) {k : ℕ} (u v : Fin k → NegacyclicIntRing n) :
    vecInner (redModqVec q n u) (redModqVec q n v) = redModq q n (vecInner u v) := by
  simp [vecInner_apply, map_sum, map_mul]
/-- Surjectivity of `redModqVec`. -/
theorem redModqVec_surjective (q n k : ℕ) : Function.Surjective (redModqVec q n (k := k)) := by
  intro v; choose u hu using fun i ↦ redModq_surjective q n (v i); exact ⟨u, funext hu⟩
/-- Surjectivity of `redModqMat`. -/
theorem redModqMat_surjective (q n k : ℕ) : Function.Surjective (redModqMat q n (k := k)) := by
  intro A; choose B hB using fun i j ↦ redModq_surjective q n (A i j)
  exact ⟨Matrix.of B, Matrix.ext hB⟩

end ModuleInner

/-! ### Flat Kähler torus and `q`-torsion isomorphism -/

section FlatKählerTorus

/-- Full-rank integer lattice `Λ₀ = ∑ j, ℤ c_j ⊂ ℝ^n` spanned by a basis `c` (Section 3.1). -/
@[expose] noncomputable def fullRankLattice (n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℤ (Set.range c)

private lemma repr_mem_int_of_mem_fullRankLattice (n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ fullRankLattice n c) (j : Fin n) :
    ∃ k : ℤ, c.repr x j = k := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy; rw [Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> [exact ⟨1, Int.cast_one.symm⟩; exact ⟨0, Int.cast_zero.symm⟩]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨kx, hkx⟩ := ihx; obtain ⟨ky, hky⟩ := ihy; exact ⟨kx + ky, by simp [hkx, hky]⟩
  | smul m x _ ihx =>
    obtain ⟨kx, hkx⟩ := ihx; exact ⟨m * kx, by simp [hkx, zsmul_eq_mul]⟩

/-- A real linear combination `∑ j, r j • c j` lies in `fullRankLattice n c` if and only if
every coordinate `r j` is an integer. -/
theorem sum_smul_mem_fullRankLattice_iff (n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (r : Fin n → ℝ) :
    (∑ j : Fin n, r j • c j) ∈ fullRankLattice n c ↔ ∀ j : Fin n, ∃ k : ℤ, r j = k := by
  constructor
  · intro h j; obtain ⟨k, hk⟩ := repr_mem_int_of_mem_fullRankLattice n c h j
    refine ⟨k, ?_⟩
    have h1 : (c.equivFun (∑ x : Fin n, r x • c x)) j = k := hk
    rw [map_sum, Finset.sum_apply] at h1
    simpa [Finsupp.single_apply, Finset.sum_ite_eq] using h1
  · intro h; choose k hk using h
    have hsum : (∑ j : Fin n, r j • c j) = ∑ j : Fin n, k j • c j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hk j, ← Int.cast_smul_eq_zsmul ℝ]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The flat Kähler torus `𝕋 = ℝ^n / Λ₀` (Section 3.1). -/
@[expose] noncomputable def FlatTorus (n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Type :=
  EuclideanSpace ℝ (Fin n) ⧸ fullRankLattice n c
noncomputable instance instAddCommGroupFlatTorus (n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : AddCommGroup (FlatTorus n c) :=
  QuotientAddGroup.Quotient.addCommGroup (fullRankLattice n c).toAddSubgroup
noncomputable instance instInhabitedFlatTorus (n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Inhabited (FlatTorus n c) := ⟨0⟩
/-- Canonical quotient homomorphism `ℝ^n →+ FlatTorus n c`. -/
@[expose] noncomputable def flatTorusMk (n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) →+ FlatTorus n c :=
  QuotientAddGroup.mk' (fullRankLattice n c).toAddSubgroup
@[simp] theorem flatTorusMk_apply (n : ℕ) (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : flatTorusMk n c x = QuotientAddGroup.mk x := rfl
private lemma flatTorusMk_eq_zero_iff (n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    flatTorusMk n c x = 0 ↔ x ∈ fullRankLattice n c := QuotientAddGroup.eq_zero_iff x

/-- Constant-coefficient Kähler (symplectic) 2-form `ω = ∑ j, dx_{2j} ∧ dx_{2j+1}`
on `ℝ^{2d} ≅ ℂ^d` (Section 3.1). -/
@[expose] noncomputable def kahlerForm (d : ℕ) :
    (EuclideanSpace ℝ (Fin (2 * d))) [⋀^Fin 2]→L[ℝ] ℝ :=
  let alt : (EuclideanSpace ℝ (Fin (2 * d))) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    { toFun := fun m ↦ ∑ j : Fin d,
        (m 0 ⟨2 * j.val, by omega⟩ * m 1 ⟨2 * j.val + 1, by omega⟩ -
         m 0 ⟨2 * j.val + 1, by omega⟩ * m 1 ⟨2 * j.val, by omega⟩)
      map_update_add' := fun m i x y ↦ by
        fin_cases i <;> rw [← Finset.sum_add_distrib] <;>
          exact Finset.sum_congr rfl fun j _ ↦ by simp [Function.update]; ring
      map_update_smul' := fun m i r x ↦ by
        fin_cases i <;> simp_rw [smul_eq_mul, Finset.mul_sum] <;>
          exact Finset.sum_congr rfl fun j _ ↦ by simp [Function.update]; ring
      map_eq_zero_of_eq' := fun m i₁ i₂ h hij ↦ by
        fin_cases i₁ <;> fin_cases i₂
        · exact absurd rfl hij
        · exact Finset.sum_eq_zero fun j _ ↦ by have h01 : m 0 = m 1 := h; rw [h01]; ring
        · exact Finset.sum_eq_zero fun j _ ↦ by have h10 : m 1 = m 0 := h; rw [h10]; ring
        · exact absurd rfl hij }
  alt.mkContinuous (2 * d) fun m ↦ by
    rw [Real.norm_eq_abs, Fin.prod_univ_two]
    refine LE.le.trans (Finset.abs_sum_le_sum_abs
      (fun j : Fin d ↦ m 0 ⟨2 * j.val, by omega⟩ * m 1 ⟨2 * j.val + 1, by omega⟩ -
        m 0 ⟨2 * j.val + 1, by omega⟩ * m 1 ⟨2 * j.val, by omega⟩) Finset.univ) ?_
    have hterm : ∀ j : Fin d,
        |m 0 ⟨2 * j.val, by omega⟩ * m 1 ⟨2 * j.val + 1, by omega⟩ -
         m 0 ⟨2 * j.val + 1, by omega⟩ * m 1 ⟨2 * j.val, by omega⟩| ≤
          2 * (‖m 0‖ * ‖m 1‖) := fun j ↦ by
      have h1 : |m 0 ⟨2 * j.val, by omega⟩| * |m 1 ⟨2 * j.val + 1, by omega⟩| ≤ ‖m 0‖ * ‖m 1‖ :=
        mul_le_mul (PiLp.norm_apply_le (m 0) _) (PiLp.norm_apply_le (m 1) _)
          (abs_nonneg _) (norm_nonneg _)
      have h2 : |m 0 ⟨2 * j.val + 1, by omega⟩| * |m 1 ⟨2 * j.val, by omega⟩| ≤ ‖m 0‖ * ‖m 1‖ :=
        mul_le_mul (PiLp.norm_apply_le (m 0) _) (PiLp.norm_apply_le (m 1) _)
          (abs_nonneg _) (norm_nonneg _)
      have habs := abs_sub (m 0 ⟨2 * j.val, by omega⟩ * m 1 ⟨2 * j.val + 1, by omega⟩)
        (m 0 ⟨2 * j.val + 1, by omega⟩ * m 1 ⟨2 * j.val, by omega⟩)
      rw [abs_mul, abs_mul] at habs; linarith
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

@[simp] theorem kahlerForm_apply (d : ℕ) (m : Fin 2 → EuclideanSpace ℝ (Fin (2 * d))) :
    kahlerForm d m = ∑ j : Fin d,
      (m 0 ⟨2 * j.val, by omega⟩ * m 1 ⟨2 * j.val + 1, by omega⟩ -
       m 0 ⟨2 * j.val + 1, by omega⟩ * m 1 ⟨2 * j.val, by omega⟩) := rfl

/-- Constant coefficients of `kahlerForm d` give zero Fréchet derivative everywhere (`dω = 0`). -/
theorem fderiv_kahlerForm (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) :
    fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (2 * d)) ↦ kahlerForm d) x = 0 :=
  fderiv_const_apply (kahlerForm d)

/-- The exterior derivative of the constant-coefficient Kähler 2-form vanishes (`dω = 0`). -/
theorem extDeriv_kahlerForm (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) :
    extDeriv (fun _ : EuclideanSpace ℝ (Fin (2 * d)) ↦ kahlerForm d) x = 0 := by
  ext v; simp [extDeriv, fderiv_kahlerForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Nondegeneracy of the Kähler symplectic 2-form `kahlerForm d` on `ℝ^{2d}`. -/
theorem kahlerForm_nondegenerate (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d)))
    (hv : ∀ w, kahlerForm d ![v, w] = 0) : v = 0 := by
  ext k; have hdiv : k.val / 2 < d := Nat.div_lt_of_lt_mul (by omega)
  let j : Fin d := ⟨k.val / 2, hdiv⟩
  rcases (by dsimp [j]; omega : k.val = 2 * j.val ∨ k.val = 2 * j.val + 1) with hk | hk
  · have h := hv (EuclideanSpace.single ⟨2 * j.val + 1, by dsimp [j]; omega⟩ 1)
    simp only [kahlerForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.single_apply] at h
    rw [Finset.sum_eq_single j] at h
    · have hne : (⟨2 * j.val, by dsimp [j]; omega⟩ : Fin (2 * d)) ≠
          ⟨2 * j.val + 1, by dsimp [j]; omega⟩ := Fin.ne_of_val_ne (by dsimp [j]; omega)
      simp only [↓reduceIte, mul_one, hne, mul_zero, sub_zero] at h
      have hk' : k = ⟨2 * j.val, by dsimp [j]; omega⟩ := Fin.ext hk
      rw [← hk'] at h; simpa using h
    · intro i _ hij
      have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * j.val + 1, by dsimp [j]; omega⟩ :=
        Fin.ne_of_val_ne (by intro h'; exact hij (Fin.ext (by dsimp [j] at h'; omega)))
      have h2 : (⟨2 * i.val, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * j.val + 1, by dsimp [j]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp [j]; omega)
      simp [h1, h2]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · have h := hv (EuclideanSpace.single ⟨2 * j.val, by dsimp [j]; omega⟩ 1)
    simp only [kahlerForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.single_apply] at h
    rw [Finset.sum_eq_single j] at h
    · have hne : (⟨2 * j.val + 1, by dsimp [j]; omega⟩ : Fin (2 * d)) ≠
          ⟨2 * j.val, by dsimp [j]; omega⟩ := Fin.ne_of_val_ne (by dsimp [j]; omega)
      simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_sub, neg_eq_zero] at h
      have hk' : k = ⟨2 * j.val + 1, by dsimp [j]; omega⟩ := Fin.ext hk
      rw [← hk'] at h; simpa using h
    · intro i _ hij
      have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * j.val, by dsimp [j]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp [j]; omega)
      have h2 : (⟨2 * i.val, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * j.val, by dsimp [j]; omega⟩ :=
        Fin.ne_of_val_ne (by intro h'; exact hij (Fin.ext (by dsimp [j] at h'; omega)))
      simp [h1, h2]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- The `q`-torsion subgroup `𝕋[q] = {x : FlatTorus n c // q • x = 0}` (Section 3.1). -/
@[ext] structure TorusQTorsion (q n : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) where
  /-- Underlying coset in `FlatTorus n c`. -/
  val : FlatTorus n c
  /-- `q`-torsion condition `q • val = 0`. -/
  torsion : q • val = 0

section TorusQTorsionInstances

variable {q n : ℕ} {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}

noncomputable instance instZeroTorusQTorsion : Zero (TorusQTorsion q n c) := ⟨⟨0, smul_zero q⟩⟩
noncomputable instance instAddTorusQTorsion : Add (TorusQTorsion q n c) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by rw [smul_add, x.torsion, y.torsion, add_zero]⟩⟩
noncomputable instance instNegTorusQTorsion : Neg (TorusQTorsion q n c) :=
  ⟨fun x ↦ ⟨-x.val, by rw [smul_neg, x.torsion, neg_zero]⟩⟩
noncomputable instance instSubTorusQTorsion : Sub (TorusQTorsion q n c) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by rw [smul_sub, x.torsion, y.torsion, sub_zero]⟩⟩
noncomputable instance instNSMulTorusQTorsion : SMul ℕ (TorusQTorsion q n c) :=
  ⟨fun m x ↦ ⟨m • x.val, by rw [nsmul_left_comm, x.torsion, smul_zero]⟩⟩
noncomputable instance instZSMulTorusQTorsion : SMul ℤ (TorusQTorsion q n c) :=
  ⟨fun m x ↦ ⟨m • x.val, by rw [smul_comm, x.torsion, smul_zero]⟩⟩
noncomputable instance instAddCommGroupTorusQTorsion : AddCommGroup (TorusQTorsion q n c) :=
  Function.Injective.addCommGroup TorusQTorsion.val (fun _ _ h ↦ TorusQTorsion.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instInhabitedTorusQTorsion : Inhabited (TorusQTorsion q n c) := ⟨0⟩
@[simp] theorem torusQTorsion_val_zero : (0 : TorusQTorsion q n c).val = 0 := rfl
@[simp] theorem torusQTorsion_val_add (x y : TorusQTorsion q n c) :
    (x + y : TorusQTorsion q n c).val = x.val + y.val := rfl
@[simp] theorem torusQTorsion_val_neg (x : TorusQTorsion q n c) :
    (-x : TorusQTorsion q n c).val = -x.val := rfl
@[simp] theorem torusQTorsion_val_sub (x y : TorusQTorsion q n c) :
    (x - y : TorusQTorsion q n c).val = x.val - y.val := rfl

end TorusQTorsionInstances

private lemma mk_one_div_mul_sum_eq_of_zmod_eq (q n : ℕ) [NeZero q]
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (u v : Fin n → ℤ) (huv : ∀ j : Fin n, (u j : ZMod q) = (v j : ZMod q)) :
    flatTorusMk n c ((1 / (q : ℝ)) • ∑ j : Fin n, (u j : ℝ) • c j) =
      flatTorusMk n c ((1 / (q : ℝ)) • ∑ j : Fin n, (v j : ℝ) • c j) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [← sub_eq_zero, ← map_sub, flatTorusMk_eq_zero_iff]
  have hdiff : ((1 / (q : ℝ)) • ∑ j : Fin n, (u j : ℝ) • c j) -
      ((1 / (q : ℝ)) • ∑ j : Fin n, (v j : ℝ) • c j) =
      ∑ j : Fin n, (((u j - v j : ℤ) : ℝ) / (q : ℝ)) • c j := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul, smul_smul]; congr 1; push_cast; ring
  rw [hdiff, sum_smul_mem_fullRankLattice_iff]
  intro j; obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u j - v j) q).mp
    (by rw [Int.cast_sub, huv j, sub_self])
  exact ⟨k, by rw [hk, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hq]⟩

/-- Additive homomorphism `(Fin n → ZMod q) →+ TorusQTorsion q n c` sending coordinate residues
to `q`-torsion cosets `(1 / q) ∑ j, z_j c_j + Λ₀`. -/
@[expose] noncomputable def torusTorsionHom (q n : ℕ) [NeZero q]
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (Fin n → ZMod q) →+ TorusQTorsion q n c where
  toFun z := ⟨flatTorusMk n c ((1 / (q : ℝ)) • ∑ j : Fin n, (((z j).val : ℤ) : ℝ) • c j), by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    rw [← map_nsmul, flatTorusMk_eq_zero_iff]
    have hsmul : q • ((1 / (q : ℝ)) • ∑ j : Fin n, (((z j).val : ℤ) : ℝ) • c j) =
        ∑ j : Fin n, (((z j).val : ℤ) : ℝ) • c j := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hq, one_smul]
    rw [hsmul, sum_smul_mem_fullRankLattice_iff]; exact fun j ↦ ⟨((z j).val : ℤ), rfl⟩⟩
  map_zero' := TorusQTorsion.ext (by simp; rfl)
  map_add' u v := TorusQTorsion.ext (by
    simp only [torusQTorsion_val_add, ← map_add, Pi.add_apply]
    rw [mk_one_div_mul_sum_eq_of_zmod_eq q n c
      (fun j ↦ ((u j + v j).val : ℤ)) (fun j ↦ ((u j).val : ℤ) + ((v j).val : ℤ))
      (fun j ↦ by simp)]
    congr 1; rw [← smul_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_add, add_smul])

lemma torusTorsionHom_bijective (q n : ℕ) [NeZero q]
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Function.Bijective (torusTorsionHom q n c) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro z hz
    have hmem : ((1 / (q : ℝ)) • ∑ j : Fin n, (((z j).val : ℤ) : ℝ) • c j) ∈
        fullRankLattice n c := (flatTorusMk_eq_zero_iff n c _).mp (congrArg TorusQTorsion.val hz)
    have hmem' : (∑ j : Fin n, ((1 / (q : ℝ)) * (((z j).val : ℤ) : ℝ)) • c j) ∈
        fullRankLattice n c := by
      convert hmem using 1; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_smul _ _ _).symm
    rw [sum_smul_mem_fullRankLattice_iff] at hmem'; ext j; obtain ⟨k, hk⟩ := hmem' j
    have hmul : (((z j).val : ℤ) : ℝ) = ((q * k : ℤ) : ℝ) := by
      calc (((z j).val : ℤ) : ℝ)
          = (q : ℝ) * ((1 / (q : ℝ)) * (((z j).val : ℤ) : ℝ)) := by
              rw [← mul_assoc, mul_one_div_cancel hq, one_mul]
        _ = (q : ℝ) * (k : ℝ) := by rw [hk]
        _ = ((q * k : ℤ) : ℝ) := by push_cast; ring
    have hint : ((z j).val : ℤ) = q * k := Int.cast_injective hmul
    have hzmod : z j = (((z j).val : ℤ) : ZMod q) := by simp
    rw [hzmod, hint, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  · intro y
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective (fullRankLattice n c).toAddSubgroup y.val
    have hqv : q • v ∈ fullRankLattice n c := by
      rw [← flatTorusMk_eq_zero_iff n c, map_nsmul]; exact hv.symm ▸ y.torsion
    have hrepr : q • v = ∑ j : Fin n, ((q : ℝ) * c.repr v j) • c j := by
      conv_lhs => rw [← c.sum_repr v]
      rw [← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    rw [hrepr, sum_smul_mem_fullRankLattice_iff] at hqv; choose m hm using hqv
    refine ⟨fun j ↦ (m j : ZMod q), TorusQTorsion.ext ?_⟩
    change flatTorusMk n c ((1 / (q : ℝ)) • ∑ j : Fin n, (((m j : ZMod q).val : ℤ) : ℝ) • c j) =
      y.val
    rw [mk_one_div_mul_sum_eq_of_zmod_eq q n c
      (fun j ↦ ((m j : ZMod q).val : ℤ)) m (fun j ↦ by simp), ← hv]
    congr 1; conv_rhs => rw [← c.sum_repr v]
    conv_lhs => rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_smul, ← hm j, ← mul_assoc, one_div_mul_cancel hq, one_mul]

/-- Additive isomorphism `(Fin n → ZMod q) ≃+ TorusQTorsion q n c` between coordinate residues
and `q`-torsion points of the flat torus. -/
@[expose] noncomputable def torusTorsionEquiv (q n : ℕ) [NeZero q]
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (Fin n → ZMod q) ≃+ TorusQTorsion q n c :=
  AddEquiv.ofBijective (torusTorsionHom q n c) (torusTorsionHom_bijective q n c)

/-- Basis-dependent additive isomorphism `ι : R_q ≃+ 𝕋[q]` mapping `∑ j, a_j X^j` to the
coset `(1 / q) ∑ j, a_j c_j + Λ₀` (`\eqref{eq:iota}`). -/
@[expose] noncomputable def torusIota (q n : ℕ) [NeZero q] (hn : 1 ≤ n)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    NegacyclicRing q n ≃+ TorusQTorsion q n c :=
  (coeffEquiv q n hn).trans (torusTorsionEquiv q n c)
@[simp] theorem torusIota_apply (q n : ℕ) [NeZero q] (hn : 1 ≤ n)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : NegacyclicRing q n) :
    (torusIota q n hn c a).val = QuotientAddGroup.mk
      ((1 / (q : ℝ)) • ∑ j : Fin n, (((coeffEquiv q n hn a j).val : ℤ) : ℝ) • c j) := rfl
noncomputable instance instFintypeTorusQTorsion (q n : ℕ) [NeZero q]
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Fintype (TorusQTorsion q n c) :=
  Fintype.ofEquiv (Fin n → ZMod q) (torusTorsionEquiv q n c)
/-- Cardinality of `TorusQTorsion q n c` is `q ^ n` for any `q ≠ 0`. -/
@[simp] theorem card_torusQTorsion (q n : ℕ) [NeZero q]
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Fintype.card (TorusQTorsion q n c) = q ^ n := by
  rw [Fintype.card_congr (torusTorsionEquiv q n c).symm.toEquiv]; simp

end FlatKählerTorus

/-! ### Key bundle, sections, hash state recurrence, and message walk -/

section KeyBundleAndWalk

/-- Key bundle `ℰ_P = P × R_q^k` over a finite set `P = {θ_t : t ∈ [T]} ⊂ 𝕋[q]` of
`q`-torsion points with shared matrix `A ∈ R_q^{k × k}`, secret vectors `s_t`, error vectors
`e_t`, and public vectors `b_t = A s_t + e_t` (Definition 3.1). -/
@[ext] structure KeyBundle (q n k T : ℕ)
    (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) where
  /-- Distinct `q`-torsion base points `θ_t ∈ 𝕋[q]` for `t : Fin T`. -/
  basePoints : Fin T ↪ TorusQTorsion q n c
  /-- Shared public matrix `A ∈ R_q^{k × k}` defining the fibrewise endomorphism. -/
  matrixA : Matrix (Fin k) (Fin k) (NegacyclicRing q n)
  /-- Secret vectors `s_t ∈ R_q^k` forming the secret section `σ`. -/
  secretVec : Fin T → Fin k → NegacyclicRing q n
  /-- Key-generation error vectors `e_t ∈ R_q^k` forming the error section `ε`. -/
  errorVec : Fin T → Fin k → NegacyclicRing q n
  /-- Public vectors `b_t ∈ R_q^k` forming the public section `β`. -/
  publicVec : Fin T → Fin k → NegacyclicRing q n
  /-- Fibrewise Module-LWE key relation `b_t = A s_t + e_t`. -/
  key_rel : ∀ t, publicVec t = matrixA *ᵥ secretVec t + errorVec t

namespace KeyBundle

variable {q n k T : ℕ} {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}

/-- Finite base `P = {θ_t : t ∈ [T]} ⊂ 𝕋[q]` of a `KeyBundle`. -/
noncomputable abbrev Base (kb : KeyBundle q n k T c) : Type :=
  {θ : TorusQTorsion q n c // θ ∈ Set.range kb.basePoints}
@[ext] theorem base_ext {kb : KeyBundle q n k T c} {θ₁ θ₂ : kb.Base} (h : θ₁.1 = θ₂.1) :
    θ₁ = θ₂ := Subtype.ext h
/-- Base point `θ_t ∈ P` indexed by `t : Fin T`. -/
@[expose] noncomputable def basePoint (kb : KeyBundle q n k T c) (t : Fin T) : kb.Base :=
  ⟨kb.basePoints t, Set.mem_range_self t⟩
/-- Canonical equivalence `Fin T ≃ kb.Base` induced by `kb.basePoints`. -/
@[expose] noncomputable def baseEquiv (kb : KeyBundle q n k T c) : Fin T ≃ kb.Base where
  toFun := kb.basePoint; invFun θ := Classical.choose θ.2
  left_inv t := kb.basePoints.injective (Classical.choose_spec (kb.basePoint t).2)
  right_inv θ := Subtype.ext (Classical.choose_spec θ.2)
@[simp] theorem baseEquiv_apply (kb : KeyBundle q n k T c) (t : Fin T) :
    kb.baseEquiv t = kb.basePoint t := rfl
@[simp] theorem baseEquiv_symm_basePoint (kb : KeyBundle q n k T c) (t : Fin T) :
    kb.baseEquiv.symm (kb.basePoint t) = t := kb.baseEquiv.symm_apply_apply t
/-- Total space `ℰ_P = P × R_q^k` of a `KeyBundle`. -/
noncomputable abbrev TotalSpace (kb : KeyBundle q n k T c) : Type :=
  kb.Base × (Fin k → NegacyclicRing q n)
/-- Injectivity of `kb.basePoints` bounds the base cardinality by `T ≤ q ^ n` (Definition 3.1). -/
theorem card_le [NeZero q] (kb : KeyBundle q n k T c) : T ≤ q ^ n := by
  calc T = Fintype.card (Fin T) := (Fintype.card_fin T).symm
    _ ≤ Fintype.card (TorusQTorsion q n c) :=
      Fintype.card_le_of_injective kb.basePoints kb.basePoints.injective
    _ = q ^ n := card_torusQTorsion q n c

end KeyBundle

/-- Bundle projection `π : ℰ_P → P`, `(θ, v) ↦ θ` (Definition 3.1). -/
@[expose] noncomputable def bundleProj {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (kb : KeyBundle q n k T c) :
    kb.TotalSpace → kb.Base := Prod.fst
@[simp] theorem bundleProj_apply {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (kb : KeyBundle q n k T c) (p : kb.TotalSpace) : bundleProj kb p = p.1 := rfl

/-- Type of sections `s : P → ℰ_P` satisfying `π (s θ) = θ`, endowed with fibrewise addition. -/
@[ext] structure KeyBundleSection {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (kb : KeyBundle q n k T c) where
  /-- Underlying section map `P → ℰ_P`. -/
  toFun : kb.Base → kb.TotalSpace
  /-- Section projection condition `π (toFun θ) = θ`. -/
  proj_eq : ∀ θ, bundleProj kb (toFun θ) = θ

section KeyBundleOps

variable {q n k T : ℕ} {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}

noncomputable instance instFunLikeKeyBundleSection (kb : KeyBundle q n k T c) :
    FunLike (KeyBundleSection kb) kb.Base kb.TotalSpace where
  coe := KeyBundleSection.toFun; coe_injective _ _ h := KeyBundleSection.ext h
theorem keyBundleSection_ext {kb : KeyBundle q n k T c} {s₁ s₂ : KeyBundleSection kb}
    (h : ∀ θ, s₁ θ = s₂ θ) : s₁ = s₂ := KeyBundleSection.ext (funext h)
@[simp] theorem keyBundleSection_coe_mk (kb : KeyBundle q n k T c) (f : kb.Base → kb.TotalSpace)
    (hf : ∀ θ, bundleProj kb (f θ) = θ) (θ : kb.Base) :
    (⟨f, hf⟩ : KeyBundleSection kb) θ = f θ := rfl
/-- Base projection of a section evaluates to the base point. -/
theorem bundleProj_section (kb : KeyBundle q n k T c) (s : KeyBundleSection kb)
    (θ : kb.Base) : bundleProj kb (s θ) = θ := s.proj_eq θ

noncomputable instance instZeroKeyBundleSection (kb : KeyBundle q n k T c) :
    Zero (KeyBundleSection kb) := ⟨⟨fun θ ↦ (θ, 0), fun _ ↦ rfl⟩⟩
noncomputable instance instAddKeyBundleSection (kb : KeyBundle q n k T c) :
    Add (KeyBundleSection kb) := ⟨fun s₁ s₂ ↦ ⟨fun θ ↦ (θ, (s₁ θ).2 + (s₂ θ).2), fun _ ↦ rfl⟩⟩
noncomputable instance instNegKeyBundleSection (kb : KeyBundle q n k T c) :
    Neg (KeyBundleSection kb) := ⟨fun s ↦ ⟨fun θ ↦ (θ, -(s θ).2), fun _ ↦ rfl⟩⟩
noncomputable instance instSubKeyBundleSection (kb : KeyBundle q n k T c) :
    Sub (KeyBundleSection kb) := ⟨fun s₁ s₂ ↦ ⟨fun θ ↦ (θ, (s₁ θ).2 - (s₂ θ).2), fun _ ↦ rfl⟩⟩
noncomputable instance instNSMulKeyBundleSection (kb : KeyBundle q n k T c) :
    SMul ℕ (KeyBundleSection kb) := ⟨fun m s ↦ ⟨fun θ ↦ (θ, m • (s θ).2), fun _ ↦ rfl⟩⟩
noncomputable instance instZSMulKeyBundleSection (kb : KeyBundle q n k T c) :
    SMul ℤ (KeyBundleSection kb) := ⟨fun m s ↦ ⟨fun θ ↦ (θ, m • (s θ).2), fun _ ↦ rfl⟩⟩
noncomputable instance instAddCommGroupKeyBundleSection (kb : KeyBundle q n k T c) :
    AddCommGroup (KeyBundleSection kb) :=
  Function.Injective.addCommGroup (fun s : KeyBundleSection kb ↦ fun θ ↦ (s θ).2)
    (fun s₁ s₂ h ↦ keyBundleSection_ext fun θ ↦
      Prod.ext ((s₁.proj_eq θ).trans (s₂.proj_eq θ).symm)
        (funext fun x ↦ congrFun (congrFun h θ) x))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem keyBundleSection_zero_apply (kb : KeyBundle q n k T c) (θ : kb.Base) :
    (0 : KeyBundleSection kb) θ = (θ, 0) := rfl
@[simp] theorem keyBundleSection_add_apply (kb : KeyBundle q n k T c)
    (s₁ s₂ : KeyBundleSection kb) (θ : kb.Base) : (s₁ + s₂) θ = (θ, (s₁ θ).2 + (s₂ θ).2) := rfl
@[simp] theorem keyBundleSection_sub_apply (kb : KeyBundle q n k T c)
    (s₁ s₂ : KeyBundleSection kb) (θ : kb.Base) : (s₁ - s₂) θ = (θ, (s₁ θ).2 - (s₂ θ).2) := rfl
@[simp] theorem keyBundleSection_neg_apply (kb : KeyBundle q n k T c)
    (s : KeyBundleSection kb) (θ : kb.Base) : (-s) θ = (θ, -(s θ).2) := rfl

/-- Secret section `σ(θ_t) = (θ_t, s_t)` of `kb` (Definition 3.1). -/
@[expose] noncomputable def secretSection (kb : KeyBundle q n k T c) : KeyBundleSection kb :=
  ⟨fun θ ↦ (θ, kb.secretVec (kb.baseEquiv.symm θ)), fun _ ↦ rfl⟩
/-- Error section `ε(θ_t) = (θ_t, e_t)` of `kb` (Definition 3.1). -/
@[expose] noncomputable def errorSection (kb : KeyBundle q n k T c) : KeyBundleSection kb :=
  ⟨fun θ ↦ (θ, kb.errorVec (kb.baseEquiv.symm θ)), fun _ ↦ rfl⟩
/-- Public section `β(θ_t) = (θ_t, b_t)` of `kb` (Definition 3.1). -/
@[expose] noncomputable def publicSection (kb : KeyBundle q n k T c) : KeyBundleSection kb :=
  ⟨fun θ ↦ (θ, kb.publicVec (kb.baseEquiv.symm θ)), fun _ ↦ rfl⟩
@[simp] theorem secretSection_apply (kb : KeyBundle q n k T c) (θ : kb.Base) :
    secretSection kb θ = (θ, kb.secretVec (kb.baseEquiv.symm θ)) := rfl
@[simp] theorem errorSection_apply (kb : KeyBundle q n k T c) (θ : kb.Base) :
    errorSection kb θ = (θ, kb.errorVec (kb.baseEquiv.symm θ)) := rfl
@[simp] theorem publicSection_apply (kb : KeyBundle q n k T c) (θ : kb.Base) :
    publicSection kb θ = (θ, kb.publicVec (kb.baseEquiv.symm θ)) := rfl

/-- Fibrewise endomorphism `Â : ℰ_P → ℰ_P`, `(θ, v) ↦ (θ, A v)` covering `id_P`
(Definition 3.1). -/
@[expose] noncomputable def fibreEndo (kb : KeyBundle q n k T c) :
    kb.TotalSpace → kb.TotalSpace := fun p ↦ (p.1, kb.matrixA *ᵥ p.2)
@[simp] theorem fibreEndo_apply (kb : KeyBundle q n k T c) (p : kb.TotalSpace) :
    fibreEndo kb p = (p.1, kb.matrixA *ᵥ p.2) := rfl
@[simp] theorem bundleProj_fibreEndo (kb : KeyBundle q n k T c) (p : kb.TotalSpace) :
    bundleProj kb (fibreEndo kb p) = bundleProj kb p := rfl
/-- Action of the fibrewise endomorphism `Â` on sections `s ↦ Â ∘ s`. -/
@[expose] noncomputable def fibreEndoSection (kb : KeyBundle q n k T c) :
    KeyBundleSection kb →+ KeyBundleSection kb where
  toFun s := ⟨fun θ ↦ fibreEndo kb (s θ), fun θ ↦ s.proj_eq θ⟩
  map_zero' := keyBundleSection_ext fun θ ↦ Prod.ext rfl (funext fun x ↦ by simp)
  map_add' s₁ s₂ := keyBundleSection_ext fun θ ↦
    Prod.ext rfl (funext fun x ↦ by simp [Matrix.mulVec_add])
@[simp] theorem fibreEndoSection_apply (kb : KeyBundle q n k T c)
    (s : KeyBundleSection kb) (θ : kb.Base) : fibreEndoSection kb s θ = fibreEndo kb (s θ) := rfl

/-- Section-level public-key relation `β = Â ∘ σ + ε` (`\eqref{eq:sections}`). -/
theorem publicSection_eq_fibreEndo_add_errorSection (kb : KeyBundle q n k T c) :
    publicSection kb = fibreEndoSection kb (secretSection kb) + errorSection kb :=
  keyBundleSection_ext fun θ ↦ Prod.ext rfl (funext fun x ↦ by
    simp [kb.key_rel (kb.baseEquiv.symm θ)])

/-- Pointwise evaluation of the section identity `β(θ) = (θ, (Â (σ θ)).2 + (ε θ).2)`. -/
theorem publicSection_apply_eq (kb : KeyBundle q n k T c) (θ : kb.Base) :
    publicSection kb θ = (θ, (fibreEndo kb (secretSection kb θ)).2 + (errorSection kb θ).2) :=
  Prod.ext rfl (funext fun x ↦ by simp [kb.key_rel (kb.baseEquiv.symm θ)])

/-- Construct a `KeyBundle` from distinct base points, matrix `A`, secrets `s`, and errors `e`. -/
@[expose] noncomputable def KeyBundle.ofData (basePoints : Fin T ↪ TorusQTorsion q n c)
    (matrixA : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (secretVec errorVec : Fin T → Fin k → NegacyclicRing q n) : KeyBundle q n k T c where
  basePoints := basePoints; matrixA := matrixA
  secretVec := secretVec; errorVec := errorVec
  publicVec := fun t ↦ matrixA *ᵥ secretVec t + errorVec t
  key_rel := fun _ ↦ rfl

end KeyBundleOps

/-- Canonical embedding `Fin T ↪ TorusQTorsion q n c` via constant polynomials when `1 ≤ n`
and `T ≤ q`. -/
@[expose] noncomputable def constantPolyTorsionEmb (q n T : ℕ) [NeZero q] (hn : 1 ≤ n)
    (hTq : T ≤ q) (c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Fin T ↪ TorusQTorsion q n c where
  toFun t := torusIota q n hn c (modMk q n (Polynomial.C (t.val : ZMod q)))
  inj' t₁ t₂ h := by
    have h1 := congrArg (fun x ↦ coeffEquiv q n hn ((torusIota q n hn c).symm x) ⟨0, hn⟩) h
    simp only [AddEquiv.symm_apply_apply, coeffEquiv_C, ↓reduceIte] at h1
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (t₁.isLt.trans_le hTq), Nat.mod_eq_of_lt (t₂.isLt.trans_le hTq)] at hval
    exact Fin.ext hval

/-- Non-vacuous witness inhabiting `KeyBundle` at the default Z-Sigil parameters
`q = 3329`, `n = 256`, `k = 3`, `T = 16`, with nontrivial error and secret sections. -/
noncomputable def defaultParamKeyBundle :
    KeyBundle 3329 256 3 16 (EuclideanSpace.basisFun (Fin 256) ℝ).toBasis :=
  KeyBundle.ofData (constantPolyTorsionEmb 3329 256 16 (by decide) (by decide) _)
    1 (fun t j ↦ modMk 3329 256 (Polynomial.C ((t.val + 1 : ℕ) : ZMod 3329) + Polynomial.X))
    (fun _ j ↦ modMk 3329 256 (Polynomial.C ((j.val + 1 : ℕ) : ZMod 3329)))

/-- Typed domain-separated hash interface `(INIT, FIBRE, MASK, CHAIN)` (Section 1.1 & 4.1). -/
structure DomainHash (State : Type*) (n T : ℕ) where
  /-- Initial state `x_{-1} = H(INIT, iv)` from a 32-byte public nonce `iv`. -/
  init : (Fin 32 → UInt8) → State
  /-- Fibre selector `t_i = H(FIBRE, x_{i-1}) ∈ Fin T`. -/
  fibre : State → Fin T
  /-- Bit mask `κ_i = H(MASK, x_{i-1}) ∈ {0, 1}^n`. -/
  mask : State → (Fin n → Bool)
  /-- State update `x_i = H(CHAIN, i, x_{i-1}, m_i)`. -/
  chain : ℕ → State → (Fin n → Bool) → State

/-- Concrete non-vacuous XOR-based `DomainHash` on `n`-bit states for any `T ≠ 0`. -/
@[expose] def xorDomainHash (n T : ℕ) [NeZero T] : DomainHash (Fin n → Bool) n T where
  init iv j := decide ((iv ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩).toNat % 2 = 1)
  fibre st := ⟨(∑ j : Fin n, if st j then 1 else 0) % T, Nat.mod_lt _ (NeZero.pos T)⟩
  mask st := st
  chain i st m j := xor (st j) (xor (m j) (decide (i % 2 = 1)))

/-- Definitional expansion of `xorDomainHash`. -/
theorem xorDomainHash_def (n T : ℕ) [NeZero T] :
    xorDomainHash n T = {
      init := fun iv j ↦ decide ((iv ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩).toNat % 2 = 1)
      fibre := fun st ↦ ⟨(∑ j : Fin n, if st j then 1 else 0) % T, Nat.mod_lt _ (NeZero.pos T)⟩
      mask := fun st ↦ st
      chain := fun i st m j ↦ xor (st j) (xor (m j) (decide (i % 2 = 1))) } := rfl
/-- Initializer of `xorDomainHash`. -/
theorem xorDomainHash_init (n T : ℕ) [NeZero T] (iv : Fin 32 → UInt8) (j : Fin n) :
    (xorDomainHash n T).init iv j =
      decide ((iv ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩).toNat % 2 = 1) := rfl
/-- Fibre selector of `xorDomainHash`. -/
theorem xorDomainHash_fibre (n T : ℕ) [NeZero T] (st : Fin n → Bool) :
    (xorDomainHash n T).fibre st =
      ⟨(∑ j : Fin n, if st j then 1 else 0) % T, Nat.mod_lt _ (NeZero.pos T)⟩ := rfl
/-- Mask function of `xorDomainHash`. -/
theorem xorDomainHash_mask (n T : ℕ) [NeZero T] (st : Fin n → Bool) :
    (xorDomainHash n T).mask st = st := rfl
/-- Chain update of `xorDomainHash`. -/
theorem xorDomainHash_chain (n T : ℕ) [NeZero T] (i : ℕ) (st m : Fin n → Bool) (j : Fin n) :
    (xorDomainHash n T).chain i st m j = xor (st j) (xor (m j) (decide (i % 2 = 1))) := rfl

section WalkOps

variable {State : Type*} {n T : ℕ} (H : DomainHash State n T)
  (iv : Fin 32 → UInt8) {L : ℕ} (m : Fin L → Fin n → Bool)

/-- Running hash state `x_{i-1}` before processing block `i`, with `chainState H iv m 0 = H.init iv`
and `chainState H iv m (i + 1) = H.chain i (chainState H iv m i) (m i)` (`\eqref{eq:chain}`). -/
@[expose] def chainState : ℕ → State
  | 0 => H.init iv
  | i + 1 =>
    if hi : i < L then H.chain i (chainState i) (m ⟨i, hi⟩) else chainState i
@[simp] theorem chainState_zero : chainState H iv m 0 = H.init iv := rfl
@[simp] theorem chainState_succ_of_lt {i : ℕ} (hi : i < L) :
    chainState H iv m (i + 1) = H.chain i (chainState H iv m i) (m ⟨i, hi⟩) := by
  dsimp only [chainState]; split_ifs; rfl
/-- Fibre index `t_i = H.fibre x_{i-1}` selected before block `i` (`\eqref{eq:select}`). -/
@[expose] def blockSelector (i : Fin L) : Fin T := H.fibre (chainState H iv m i.val)
/-- Definitional expansion of `blockSelector`. -/
theorem blockSelector_def (i : Fin L) :
    blockSelector H iv m i = H.fibre (chainState H iv m i.val) := rfl
/-- Bit mask `κ_i = H.mask x_{i-1}` derived before block `i` (`\eqref{eq:select}`). -/
@[expose] def blockMask (i : Fin L) : Fin n → Bool := H.mask (chainState H iv m i.val)
/-- Definitional expansion of `blockMask`. -/
theorem blockMask_def (i : Fin L) :
    blockMask H iv m i = H.mask (chainState H iv m i.val) := rfl
/-- Masked plaintext block `μ_i = m_i ⊕ κ_i` at position `i` (`\eqref{eq:select}`). -/
@[expose] def maskedBlock (i : Fin L) : Fin n → Bool :=
  fun j ↦ xor (m i j) (blockMask H iv m i j)
@[simp] theorem maskedBlock_apply (i : Fin L) (j : Fin n) :
    maskedBlock H iv m i j = xor (m i j) (blockMask H iv m i j) := rfl
/-- Unmasking a masked block recovers the original plaintext bit. -/
theorem maskedBlock_xor_blockMask (i : Fin L) (j : Fin n) :
    xor (maskedBlock H iv m i j) (blockMask H iv m i j) = m i j := by simp

end WalkOps

/-- One-block delay prefix invariance: if two streams agree on all blocks `< k`, then their
running hash states agree at all indices `≤ k`. -/
theorem chainState_eq_of_lt {State : Type*} {n T : ℕ} (H : DomainHash State n T)
    (iv : Fin 32 → UInt8) {L : ℕ} (m₁ m₂ : Fin L → Fin n → Bool) {k : ℕ}
    (hm : ∀ j : Fin L, j.val < k → m₁ j = m₂ j) :
    ∀ i ≤ k, chainState H iv m₁ i = chainState H iv m₂ i := by
  intro i hik; induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hi : i < L
    · rw [chainState_succ_of_lt H iv m₁ hi, chainState_succ_of_lt H iv m₂ hi,
        ih (by omega), hm ⟨i, hi⟩ hik]
    · dsimp only [chainState]; split_ifs; exact ih (by omega)

/-- One-block delay for selectors: streams agreeing strictly before `k` select the same fibre
up to and including block `k`. -/
theorem blockSelector_eq_of_le {State : Type*} {n T : ℕ} (H : DomainHash State n T)
    (iv : Fin 32 → UInt8) {L : ℕ} (m₁ m₂ : Fin L → Fin n → Bool) {k : ℕ}
    (hm : ∀ j : Fin L, j.val < k → m₁ j = m₂ j) (i : Fin L) (hik : i.val ≤ k) :
    blockSelector H iv m₁ i = blockSelector H iv m₂ i := by
  rw [blockSelector, blockSelector, chainState_eq_of_lt H iv m₁ m₂ hm i.val hik]

/-- Walk `γ : Fin L → P`, `γ(i) = θ_{t_i}` traced by a nonce and plaintext stream on the base
of `kb` (Definition 3.2). -/
@[expose] noncomputable def messageWalk {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (kb : KeyBundle q n k T c)
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
    {L : ℕ} (m : Fin L → Fin n → Bool) (i : Fin L) : kb.Base :=
  kb.basePoint (blockSelector H iv m i)
@[simp] theorem messageWalk_apply {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (kb : KeyBundle q n k T c)
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
    {L : ℕ} (m : Fin L → Fin n → Bool) (i : Fin L) :
    messageWalk kb H iv m i = kb.basePoint (blockSelector H iv m i) := rfl

/-- Total space of the pulled-back key bundle `γ^* ℰ_P` over `Fin L` along a walk
`γ : Fin L → kb.Base`, having fibre `ℰ_P|_{γ(i)} = {γ(i)} × R_q^k` at `i` (Definition 3.2). -/
@[ext] structure PullbackBundle {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (kb : KeyBundle q n k T c) {L : ℕ} (γ : Fin L → kb.Base) where
  /-- Block index `i : Fin L` in the message stream. -/
  blockIdx : Fin L
  /-- Fibre vector `v ∈ R_q^k` over `γ(i)`. -/
  vec : Fin k → NegacyclicRing q n

/-- Canonical embedding of `PullbackBundle kb γ` into `Fin L × kb.TotalSpace` realizing the
categorical pullback `{(i, e) ∈ Fin L × ℰ_P // π e = γ i}`. -/
@[expose] noncomputable def PullbackBundle.toPullbackSubtype {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {kb : KeyBundle q n k T c} {L : ℕ} {γ : Fin L → kb.Base} (x : PullbackBundle kb γ) :
    {p : Fin L × kb.TotalSpace // bundleProj kb p.2 = γ p.1} :=
  ⟨(x.blockIdx, (γ x.blockIdx, x.vec)), rfl⟩

/-- Induced secret section `i ↦ (i, σ(γ(i)))` of the pulled-back bundle along `messageWalk`
(Definition 3.2). -/
@[expose] noncomputable def pullbackSecretSection {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (kb : KeyBundle q n k T c)
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
    {L : ℕ} (m : Fin L → Fin n → Bool) (i : Fin L) : PullbackBundle kb (messageWalk kb H iv m) where
  blockIdx := i; vec := (secretSection kb (messageWalk kb H iv m i)).2

/-- In product coordinates, the secret-vector component of `pullbackSecretSection` at block `i`
is `s_{t_i}` (Definition 3.2). -/
@[simp] theorem pullbackSecretSection_vec_eq {q n k T : ℕ}
    {c : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (kb : KeyBundle q n k T c)
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
    {L : ℕ} (m : Fin L → Fin n → Bool) (i : Fin L) :
    (pullbackSecretSection kb H iv m i).vec = kb.secretVec (blockSelector H iv m i) := by
  simp [pullbackSecretSection]

end KeyBundleAndWalk

end Papers.arxiv_2609_38668
