module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.MatrixProgram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifted Four-Call Matrix Powering (**Corollary 4.3.2**)

This module formalizes **Section 4.3** (**Corollary 4.3.2**, `cor:catalytic-matrix-powering`)
of Antoine Vinciguerra, *An Operator Approach to Register Programs for Catalytic Computing*
(`arXiv:2609.18692`).
-/

public section

namespace Papers.arxiv_2609_18692

open Matrix MvPolynomial

/-! ### Weight-homogeneity of the four-call program over arbitrary fields -/

private theorem coeff_X_add_C_pow_of_le {R : Type*} [CommRing R] (c : R) {n k : ℕ} (hk : k ≤ n) :
    ((Polynomial.X + Polynomial.C c) ^ n).coeff k = (n.choose k : R) * c ^ (n - k) := by
  rw [add_pow, poly_coeff_sum, Finset.sum_eq_single k]
  · rw [mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← map_mul, mul_comm,
      Polynomial.coeff_C_mul_X_pow]
    simp [mul_comm]
  · intro b _ hbk
    rw [mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← map_mul, mul_comm,
      Polynomial.coeff_C_mul_X_pow]
    exact ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hbk))
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem coeff_C_mul_X_add_C_pow_of_le {R : Type*} [CommRing R] (a c : R) {n k : ℕ}
    (hk : k ≤ n) :
    (Polynomial.C a * (Polynomial.X + Polynomial.C c) ^ n).coeff k =
      a * ((n.choose k : R) * c ^ (n - k)) := by
  rw [Polynomial.coeff_C_mul, coeff_X_add_C_pow_of_le c hk]

private theorem coeff_C_mul_X_add_C_pow_of_gt {R : Type*} [CommRing R] (a c : R) {n k : ℕ}
    (hk : n < k) :
    (Polynomial.C a * (Polynomial.X + Polynomial.C c) ^ n).coeff k = 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt]
  · simp
  · calc ((Polynomial.X + Polynomial.C c) ^ n).natDegree
        ≤ n * (Polynomial.X + Polynomial.C c).natDegree := Polynomial.natDegree_pow_le
      _ ≤ n * 1 := by
          gcongr
          exact (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      _ = n := mul_one n
      _ < k := hk

private theorem wtDeg_centeredToYHom_X {a : ℕ} (ha : 1 ≤ a) (j : Fin a) :
    ∀ d ∈ (centeredToYHom ℚ a ha (MvPolynomial.X j)).support, wtDeg d = j.1 + 1 := by
  let hOfY : MvPolynomial (Fin a) ℚ := -((a : ℚ)⁻¹) • MvPolynomial.X ⟨0, by omega⟩
  have hh_wt : ∀ n : ℕ, ∀ d ∈ (hOfY ^ n).support, wtDeg d = n := by
    intro n
    induction n with
    | zero =>
      intro d hd; simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hd
      subst hd; simp [wtDeg_def]
    | succ n ih =>
      intro d hd
      rw [pow_succ] at hd
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      rw [wtDeg_add, ih d₁ hd₁]
      have hd₂' : d₂ ∈ (MvPolynomial.X (R := ℚ) ⟨0, by omega⟩).support :=
        MvPolynomial.support_smul hd₂
      simp only [MvPolynomial.support_X, Finset.mem_singleton] at hd₂'
      subst hd₂'; simp [wtDeg_single]
  intro d hd
  rw [centeredToYHom_def] at hd
  simp only [MvPolynomial.aeval_X] at hd
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte] at hd
    have h1 := hh_wt 1 d (by simpa [pow_one, hOfY] using hd)
    omega
  · simp only [hj0, ↓reduceIte] at hd
    set k : ℕ := a - 1 - j.1
    rw [monicStatePoly_def, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sum_comp, Polynomial.coeff_add, poly_coeff_sum] at hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
    · have hk_le : k ≤ a := by omega
      rw [coeff_X_add_C_pow_of_le hOfY hk_le] at h1
      have h1' : d ∈ (hOfY ^ (a - k)).support := by
        rw [← MvPolynomial.C_eq_natCast, ← MvPolynomial.smul_eq_C_mul] at h1
        exact MvPolynomial.support_smul h1
      have hwt := hh_wt (a - k) d h1'
      omega
    · have hne := MvPolynomial.mem_support_iff.mp h2
      rw [MvPolynomial.coeff_sum] at hne
      obtain ⟨i, _, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hi_mem := MvPolynomial.mem_support_iff.mpr hne'
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp] at hi_mem
      by_cases hle : k ≤ a - 1 - i.1
      · rw [coeff_C_mul_X_add_C_pow_of_le (MvPolynomial.X i) hOfY hle] at hi_mem
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hi_mem) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        simp only [MvPolynomial.support_X, Finset.mem_singleton] at hd₁
        subst hd₁
        have hd₂' : d₂ ∈ (hOfY ^ (a - 1 - i.1 - k)).support := by
          rw [← MvPolynomial.C_eq_natCast, ← MvPolynomial.smul_eq_C_mul] at hd₂
          exact MvPolynomial.support_smul hd₂
        rw [wtDeg_add, wtDeg_single, hh_wt (a - 1 - i.1 - k) d₂ hd₂']
        omega
      · rw [coeff_C_mul_X_add_C_pow_of_gt (MvPolynomial.X i) hOfY (by omega)] at hi_mem
        simp at hi_mem

private theorem wtDeg_centeredToYHom {a W : ℕ} (ha : 1 ≤ a) (f : MvPolynomial (Fin a) ℚ)
    (hf : ∀ m ∈ f.support, wtDeg m = W) :
    ∀ d ∈ (centeredToYHom ℚ a ha f).support, wtDeg d = W := by
  intro d hd
  rw [MvPolynomial.as_sum f, map_sum] at hd
  have hne := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sum] at hne
  obtain ⟨m, hm, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hm' := MvPolynomial.mem_support_iff.mpr hne'
  rw [MvPolynomial.monomial_eq, map_mul] at hm'
  have hc : centeredToYHom ℚ a ha (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  rw [hc, ← MvPolynomial.smul_eq_C_mul] at hm'
  have hprod_mem := MvPolynomial.support_smul hm'
  rw [Finsupp.prod, map_prod] at hprod_mem
  have hprod_wt : ∀ (s : Finset (Fin a)) (d' : Fin a →₀ ℕ),
      d' ∈ (∏ j ∈ s, centeredToYHom ℚ a ha (MvPolynomial.X j) ^ m j).support →
      wtDeg d' = ∑ j ∈ s, (j.1 + 1) * m j := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro d' hd'; simp only [Finset.prod_empty, MvPolynomial.support_one,
        Finset.mem_singleton] at hd'
      subst hd'; simp [wtDeg_def]
    | cons j s hjs ih =>
      intro d' hd'
      rw [Finset.prod_cons] at hd'
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd') with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      rw [wtDeg_add, ih d₂ hd₂, Finset.sum_cons]
      have hpow_wt : ∀ (n : ℕ) (d₀ : Fin a →₀ ℕ),
          d₀ ∈ (centeredToYHom ℚ a ha (MvPolynomial.X j) ^ n).support →
          wtDeg d₀ = (j.1 + 1) * n := by
        intro n
        induction n with
        | zero =>
          intro d₀ hd₀; simp only [pow_zero, MvPolynomial.support_one,
            Finset.mem_singleton] at hd₀
          subst hd₀; simp [wtDeg_def]
        | succ n ihn =>
          intro d₀ hd₀
          rw [pow_succ] at hd₀
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd₀) with ⟨e₁, he₁, e₂, he₂, rfl⟩
          rw [wtDeg_add, ihn e₁ he₁, wtDeg_centeredToYHom_X ha j e₂ he₂]; ring
      rw [hpow_wt (m j) d₁ hd₁]
  have h1 := hprod_wt m.support d (by simpa [map_pow] using hprod_mem)
  have h2 := hf m hm
  rw [wtDeg_def] at h2
  have h3 : ∑ j ∈ m.support, (j.1 + 1) * m j = ∑ j : Fin a, (j.1 + 1) * m j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp [Finsupp.notMem_support_iff.mp hj]
  omega

private theorem wtDeg_of_mem_potentialSpace {a : ℕ} (ha : 2 ≤ a) {Φ : MvPolynomial (Fin a) ℚ}
    (hΦ : Φ ∈ potentialSpace ℚ a ha) :
    ∀ d ∈ Φ.support, wtDeg d = 2 * a + 1 := by
  let S : Submodule ℚ (MvPolynomial (Fin a) ℚ) :=
    { carrier := {p | ∀ d ∈ p.support, wtDeg d = 2 * a + 1}
      zero_mem' := fun d hd => by simp at hd
      add_mem' := fun {p q} hp hq d hd =>
        (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hp d) (hq d)
      smul_mem' := fun c {p} hp d hd => hp d (MvPolynomial.support_smul hd) }
  have hle : potentialSpace ℚ a ha ≤ S := by
    rw [potentialSpace_def, Submodule.span_le]
    rintro p ((rfl | ⟨i, hi, rfl⟩) | ⟨i, j, hi, hij, rfl⟩) d hd
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
        ite_eq_right_of_eq_false _ _ (eq_false one_ne_zero), Finset.mem_singleton] at hd
      subst hd
      rw [wtDeg_def, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.support_monomial, ite_eq_right_of_eq_false _ _ (eq_false one_ne_zero),
        Finset.mem_singleton] at hd
      subst hd
      rw [wtDeg_add, wtDeg_single, wtDeg_def, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp; omega
      · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← pow_one (MvPolynomial.X i), ← pow_one (MvPolynomial.X j),
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.support_monomial,
        ite_eq_right_of_eq_false _ _ (eq_false one_ne_zero), Finset.mem_singleton] at hd
      subst hd
      rw [wtDeg_add, wtDeg_single, wtDeg_add, wtDeg_single, wtDeg_def,
        Finset.sum_eq_single ⟨0, by omega⟩]
      · simp; omega
      · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact hle hΦ

/-- Weight-homogeneity predicate on a single scalar instruction. -/
private def RegInstr.IsWtHomog {K : Type*} [CommRing K] {a : ℕ} (ha1 : 1 ≤ a) (W : ℕ)
    (instr : RegInstr K (a + 1)) : Prop :=
  match instr with
  | .basic i p _ =>
      Fin.last a ∉ p.vars ∧
      (∀ j : Fin a, i = Fin.castSucc j →
        ∀ d ∈ p.support, ∑ k : Fin a, (k.1 + 1) * d (Fin.castSucc k) = j.1 + 1) ∧
      (i = Fin.last a →
        ∀ d ∈ p.support, ∑ k : Fin a, (k.1 + 1) * d (Fin.castSucc k) = W)
  | .input i _ => i = Fin.castSucc ⟨0, ha1⟩

/-- Weight-homogeneity predicate on a scalar `(a + 1)`-register program computing a weight-`W`
output into register `Fin.last a` with input accesses only on register `0`. -/
private def RegProg.IsWtHomog {K : Type*} [CommRing K] {a : ℕ} (ha1 : 1 ≤ a) (W : ℕ)
    (P : RegProg K (a + 1)) : Prop :=
  ∀ instr ∈ P, instr.IsWtHomog ha1 W

private theorem mem_regProg_map_iff {R S : Type*} [CommRing R] [CommRing S] {r : ℕ}
    (φ : R →+* S) (Q : RegProg R r) (instr' : RegInstr S r) :
    instr' ∈ Q.map φ ↔ ∃ instr₀ ∈ Q, instr₀.map φ = instr' := by
  induction Q with
  | nil => simp
  | cons a l ih =>
    rw [RegProg.map_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨a, List.mem_cons_self .., rfl⟩
      · exact ⟨i, List.mem_cons_of_mem _ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi', rfl⟩

private theorem four_call_field_wtHomog {K : Type*} [Field K] {a : ℕ} (ha : 2 ≤ a)
    (hchar : ringChar K = 0 ∨ 2 * a + 1 < ringChar K) :
    ∃ P : RegProg K (a + 1),
      P.IsPassive (Fin.last a) ∧
      P.inputCount = 4 ∧
      P.IsWtHomog (by omega) (2 * a + 1) ∧
      P.CleanlyComputesPoly (Fin.last a) (Polynomial.X ^ (2 * a + 1)) := by
  obtain ⟨P, hpass, hcnt, hden, hstruct, hclean⟩ := four_call_rat_exists ha
  let Plift := RegProg.liftDenomLe P hden
  let φ : DenomLe (2 * a + 1) →+* K := denomLeToField hchar
  refine ⟨Plift.map φ, RegProg.isPassive_map φ (RegProg.isPassive_liftDenomLe P hden hpass),
    by rw [RegProg.inputCount_map, RegProg.inputCount_liftDenomLe, hcnt], ?_,
    by simpa [Polynomial.map_pow, Polynomial.map_X] using (liftDenomLe_clean hden hclean).map φ⟩
  have hP_wt : P.IsWtHomog (by omega) (2 * a + 1) := by
    have hφ_wt : ∀ d ∈ ((centeredEquiv ℚ a (by omega)).symm
        (Phi_sol ℚ a (by omega))).support, wtDeg d = 2 * a + 1 := by
      rw [centeredEquiv_symm_apply]
      exact wtDeg_centeredToYHom (by omega) _
        (wtDeg_of_mem_potentialSpace ha (Phi_sol_mem_potentialSpace ℚ ha))
    have hψ_wt : ∀ d ∈ ((centeredEquiv ℚ a (by omega)).symm
        (Psi_sol ℚ a (by omega))).support, wtDeg d = 2 * a + 1 := by
      rw [centeredEquiv_symm_apply]
      exact wtDeg_centeredToYHom (by omega) _
        (wtDeg_of_mem_potentialSpace ha (Psi_sol_mem_potentialSpace ℚ ha))
    intro instr hmem
    have hs := hstruct instr hmem
    cases instr with
    | basic i p hvar =>
      refine ⟨hs.1, hs.2.1, fun hlast d hd => ?_⟩
      obtain ⟨q, rfl, hq⟩ := hs.2.2 hlast
      rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective a),
        Finset.mem_image] at hd
      rcases hd with ⟨m, hm, rfl⟩
      have hqm : wtDeg m = 2 * a + 1 := by
        rcases hq with rfl | rfl | rfl | rfl
        · exact hφ_wt m (by simpa [MvPolynomial.support_neg] using hm)
        · rw [sub_eq_add_neg] at hm
          exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hφ_wt m)
            (fun h => hψ_wt m (by simpa [MvPolynomial.support_neg] using h))
        · rw [sub_eq_add_neg] at hm
          exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hψ_wt m)
            (fun h => hφ_wt m (by simpa [MvPolynomial.support_neg] using h))
        · exact hφ_wt m hm
      rw [wtDeg_def] at hqm
      simpa [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective a)] using hqm
    | input i c => exact hs
  intro instr' hmem'
  rcases (mem_regProg_map_iff φ Plift instr').mp hmem' with ⟨instr₀, hmem₀, rfl⟩
  have hmemP : instr₀.map (DenomLe (2 * a + 1)).subtype ∈ P := by
    rw [← RegProg.map_subtype_liftDenomLe P hden]
    exact (mem_regProg_map_iff _ Plift _).mpr ⟨instr₀, hmem₀, rfl⟩
  have h0 := hP_wt _ hmemP
  cases instr₀ with
  | basic idx p₀ hvar₀ =>
    simp only [RegInstr.IsWtHomog, RegInstr.map_basic] at h0 ⊢
    have hsub_supp : ∀ d ∈ (MvPolynomial.map φ p₀).support,
        d ∈ (MvPolynomial.map (DenomLe (2 * a + 1)).subtype p₀).support := by
      intro d hd
      have h1 := MvPolynomial.support_map_subset φ p₀ hd
      rw [MvPolynomial.mem_support_iff] at h1 ⊢
      rw [MvPolynomial.coeff_map]
      intro hz
      exact h1 (Subtype.ext hz)
    have hsub_vars : (MvPolynomial.map φ p₀).vars ⊆
        (MvPolynomial.map (DenomLe (2 * a + 1)).subtype p₀).vars := by
      intro x hx
      rw [MvPolynomial.mem_vars_iff_mem_support] at hx ⊢
      rcases hx with ⟨d, hd, hxd⟩
      exact ⟨d, hsub_supp d hd, hxd⟩
    refine ⟨fun hm => h0.1 (hsub_vars hm),
      fun j hj d hd => h0.2.1 j hj d (hsub_supp d hd),
      fun hl d hd => h0.2.2 hl d (hsub_supp d hd)⟩
  | input idx c₀ => simpa [RegInstr.IsWtHomog, RegInstr.map_input] using h0

/-! ### Monomial indexing (`Sym`), hockey-stick cardinality, and matrix evaluation map `μ_N` -/

/-- Work-register index type for the lifted matrix program: pairs `(j, α)` with `j : Fin a`
and degree-`(j + 1)` multiset `α : Sym (Fin m × Fin m) (j.1 + 1)`. -/
private abbrev WorkIdx (m a : ℕ) := Σ j : Fin a, Sym (Fin m × Fin m) (j.1 + 1)

/-- Full scalar register index type: `m²` matrix output registers plus work registers. -/
private abbrev AllIdx (m a : ℕ) := (Fin m × Fin m) ⊕ WorkIdx m a

/-- Convert a degree-`k` multiset `α : Sym B k` into its exponent vector `B →₀ ℕ`. -/
private noncomputable def symToFinsupp {B : Type*} [DecidableEq B] {k : ℕ}
    (α : Sym B k) : B →₀ ℕ :=
  Multiset.toFinsupp α.1

private theorem symToFinsupp_injective {B : Type*} [DecidableEq B] {k : ℕ} :
    Function.Injective (symToFinsupp (B := B) (k := k)) := fun _ _ h =>
  Subtype.ext (Multiset.toFinsupp.injective h)

private theorem symToFinsupp_sum {B : Type*} [DecidableEq B] {k : ℕ} (α : Sym B k) :
    (symToFinsupp α).sum (fun _ n => n) = k := by
  have h : (Multiset.toFinsupp α.1).sum (fun _ n => n) = Multiset.card α.1 := by
    induction α.1 using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [← Multiset.singleton_add, map_add,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]
      simp [Multiset.toFinsupp_singleton]; omega
  rw [symToFinsupp, h, α.2]

private noncomputable def finsuppToSym {B : Type*} [DecidableEq B] {k : ℕ} (d : B →₀ ℕ)
    (hd : d.sum (fun _ n => n) = k) : Sym B k :=
  ⟨Multiset.toFinsupp.symm d, by
    have h : Multiset.card (Multiset.toFinsupp.symm d) = d.sum (fun _ n => n) := by
      rw [← Multiset.toFinsupp.apply_symm_apply d]
      generalize Multiset.toFinsupp.symm d = s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [← Multiset.singleton_add, map_add,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ← ih]
        simp [Multiset.toFinsupp_singleton]; omega
    rw [h, hd]⟩

private theorem symToFinsupp_finsuppToSym {B : Type*} [DecidableEq B] {k : ℕ} (d : B →₀ ℕ)
    (hd : d.sum (fun _ n => n) = k) :
    symToFinsupp (finsuppToSym d hd) = d := by
  simp [symToFinsupp, finsuppToSym]

/-- Degree-1 multiset singleton `{uv} : Sym B 1`. -/
private def symSingle {B : Type*} (uv : B) : Sym B 1 := ⟨{uv}, rfl⟩

private theorem symSingle_injective {B : Type*} :
    Function.Injective (symSingle (B := B)) := fun _ _ h => by
  have := congrArg Subtype.val h
  exact Multiset.singleton_inj.mp this

private theorem symSingle_surjective {B : Type*} :
    Function.Surjective (symSingle (B := B)) := fun ⟨s, hs⟩ => by
  rcases Multiset.card_eq_one.mp hs with ⟨uv, rfl⟩
  exact ⟨uv, rfl⟩

private theorem symToFinsupp_symSingle {B : Type*} [DecidableEq B] (uv : B) :
    symToFinsupp (symSingle uv) = Finsupp.single uv 1 := by
  simp [symToFinsupp, symSingle, Multiset.toFinsupp_singleton]

/-- Hockey-stick identity: `∑_{j = 0}^{a - 1} C(b + j, j + 1) + 1 = C(b + a, a)`. -/
private theorem hockey_stick_sum (b : ℕ) :
    ∀ a : ℕ, (∑ j ∈ Finset.range a, (b + j).choose (j + 1)) + 1 = (b + a).choose a := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have h1 : (∑ j ∈ Finset.range a, (b + j).choose (j + 1)) +
        (b + a).choose (a + 1) + 1 =
        (b + a).choose a + (b + a).choose (a + 1) := by omega
    rw [h1, ← Nat.choose_succ_succ (b + a) a]
    congr 1

/-- Exact scalar register count for `AllIdx m a`:
`Fintype.card (AllIdx m a) = m ^ 2 + (m ^ 2 + a).choose a - 1`. -/
private theorem card_allIdx (m a : ℕ) :
    Fintype.card (AllIdx m a) = m ^ 2 + (m ^ 2 + a).choose a - 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← sq, Fintype.card_sigma]
  have hsym : ∀ j : Fin a, Fintype.card (Sym (Fin m × Fin m) (j.1 + 1)) =
      (m ^ 2 + j.1).choose (j.1 + 1) := fun j => by
    rw [Sym.card_sym_eq_choose, Fintype.card_prod, Fintype.card_fin, ← sq]
    congr 1
  simp_rw [hsym]
  rw [Fin.sum_univ_eq_sum_range (fun j => (m ^ 2 + j).choose (j + 1)) a]
  have hhs := hockey_stick_sum (m ^ 2) a
  omega

/-- Linear form `ℓ_A(z) = ∑_{u, v} A_{u, v} z_{u, v}` associated to a matrix `A`. -/
private noncomputable def matLinForm {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) : MvPolynomial (Fin m × Fin m) K :=
  ∑ uv : Fin m × Fin m, MvPolynomial.C (A uv.1 uv.2) * MvPolynomial.X uv

/-- Content (multidegree) of a length-`N` word over `Fin m × Fin m`. -/
private noncomputable def wordContent {B : Type*} {N : ℕ} (w : Fin N → B) : B →₀ ℕ :=
  ∑ k : Fin N, Finsupp.single (w k) 1

private theorem wordContent_sum {B : Type*} {N : ℕ} (w : Fin N → B) :
    (wordContent w).sum (fun _ n => n) = N := by
  unfold wordContent
  have h : ∀ s : Finset (Fin N),
      (∑ k ∈ s, Finsupp.single (w k) 1).sum (fun _ n => n) = s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hks ih =>
      rw [Finset.sum_cons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ih, Finset.card_cons]; omega
  simpa using h Finset.univ

/-- Product of standard matrix units along a length-`N` word `w`. -/
private noncomputable def wordMatrix {K : Type*} [CommRing K] {m N : ℕ}
    (w : Fin N → Fin m × Fin m) : Matrix (Fin m) (Fin m) K :=
  ((List.finRange N).map fun k => Matrix.single (w k).1 (w k).2 (1 : K)).prod

/-- Fiber of all length-`N` words with content `d`. -/
private noncomputable def wordFiber {B : Type*} [Fintype B] [DecidableEq B]
    (N : ℕ) (d : B →₀ ℕ) : Finset (Fin N → B) :=
  Finset.univ.filter fun w => wordContent w = d

/-- Multinomial identity `(wordFiber N d).card * ∏ x, (d x)! = N!` for every degree-`N` exponent
vector `d`. -/
private theorem wordFiber_card_mul_factorial {B : Type*} [Fintype B] [DecidableEq B] :
    ∀ (N : ℕ) (d : B →₀ ℕ), d.sum (fun _ n => n) = N →
      (wordFiber N d).card * (∏ x : B, (d x).factorial) = N.factorial := by
  intro N
  induction N with
  | zero =>
    intro d hd
    have hd0 : d = 0 := by
      ext x
      have hx : d x ≤ d.sum (fun _ n => n) := by
        by_cases hxm : x ∈ d.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxm
        · rw [Finsupp.notMem_support_iff.mp hxm]; exact Nat.zero_le _
      rw [Finsupp.coe_zero, Pi.zero_apply]; omega
    subst hd0
    have hfib : wordFiber 0 (0 : B →₀ ℕ) = Finset.univ := by
      ext w; simp [wordFiber, wordContent]
    rw [hfib, Finset.card_univ, Fintype.card_unique]; simp
  | succ N ih =>
    intro d hd
    have hpart : (wordFiber (N + 1) d).card =
        ∑ uv ∈ d.support, (wordFiber N (d - Finsupp.single uv 1)).card := by
      let f : (Fin (N + 1) → B) → B := fun w => w (Fin.last N)
      have hfilt : (wordFiber (N + 1) d).filter (fun w => f w ∈ d.support) =
          wordFiber (N + 1) d := by
        rw [Finset.filter_eq_self]
        intro w hw
        have hwc : wordContent w = d := (Finset.mem_filter.mp hw).2
        rw [Finsupp.mem_support_iff, ← hwc]
        have hpos : 0 < wordContent w (f w) := by
          unfold wordContent
          rw [show (∑ k : Fin (N + 1), Finsupp.single (w k) 1) (f w) =
              ∑ k : Fin (N + 1), (Finsupp.single (w k) 1) (f w) from
              map_sum (Finsupp.applyAddHom (f w)) _ _]
          have hle := Finset.single_le_sum
            (f := fun k : Fin (N + 1) => Finsupp.single (w k) 1 (f w))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last N))
          simp only [f, Finsupp.single_eq_same] at hle ⊢; omega
        omega
      rw [← hfilt, ← Finset.sum_card_fiberwise_eq_card_filter (s := wordFiber (N + 1) d)
        (t := d.support) (g := f)]
      refine Finset.sum_congr rfl fun uv huv => ?_
      refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, wordFiber, Finset.mem_univ, true_and] at hw ⊢
        rcases hw with ⟨hwc, hlast⟩
        have hwc_split : wordContent w = wordContent (Fin.init w) + Finsupp.single uv 1 := by
          unfold wordContent
          rw [Fin.sum_univ_castSucc, ← hlast]; rfl
        rw [← hwc, hwc_split, add_tsub_cancel_right]
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_filter] at hw₁ hw₂
        funext k
        refine Fin.lastCases ?_ ?_ k
        · exact hw₁.2.trans hw₂.2.symm
        · intro j; exact congr_fun heq j
      · intro v hv
        simp only [wordFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨Fin.snoc v uv, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ?_⟩, by simp [f]⟩, by ext j; simp [Fin.init]⟩
        have hwc_split : wordContent (Fin.snoc v uv) =
            wordContent v + Finsupp.single uv 1 := by
          unfold wordContent
          rw [Fin.sum_univ_castSucc]
          simp
        rw [hwc_split, hv]
        ext x
        by_cases hxu : x = uv
        · subst hxu
          have hpos : 1 ≤ d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp huv)
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            Ne.symm hxu, ↓reduceIte, Nat.sub_zero, add_zero]
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ uv ∈ d.support,
        (wordFiber N (d - Finsupp.single uv 1)).card * (∏ x : B, (d x).factorial) =
          d uv * N.factorial := by
      intro uv huv
      have hpos : 1 ≤ d uv := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp huv)
      let d' : B →₀ ℕ := d - Finsupp.single uv 1
      have hsub_sum : d'.sum (fun _ n => n) = N := by
        have hadd : d' + Finsupp.single uv 1 = d := by
          ext x
          by_cases hxu : x = uv
          · subst hxu
            simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              Ne.symm hxu, ↓reduceIte, Nat.sub_zero, add_zero]
        have hs := congrArg (fun g : B →₀ ℕ => g.sum fun _ n => n) hadd
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, hd] at hs
        omega
      have hfac_split : (∏ x : B, (d x).factorial) =
          d uv * ∏ x : B, (d' x).factorial := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ uv),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ uv)]
        have hrest : ∏ x ∈ Finset.univ.erase uv, (d x).factorial =
            ∏ x ∈ Finset.univ.erase uv, (d' x).factorial := by
          refine Finset.prod_congr rfl fun x hx => ?_
          have hne : x ≠ uv := (Finset.mem_erase.mp hx).1
          simp only [d', Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hne, ↓reduceIte,
            Nat.sub_zero]
        rw [hrest, ← mul_assoc]
        congr 1
        have hsub_uv : d' uv = d uv - 1 := by
          simp only [d', Finsupp.tsub_apply, Finsupp.single_eq_same]
        rw [hsub_uv, Nat.mul_factorial_pred (by omega : d uv ≠ 0)]
      change (wordFiber N d').card * (∏ x : B, (d x).factorial) = d uv * N.factorial
      rw [hfac_split, show (wordFiber N d').card * (d uv * ∏ x : B, (d' x).factorial) =
          d uv * ((wordFiber N d').card * ∏ x : B, (d' x).factorial) by ring,
        ih d' hsub_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_d : ∑ uv ∈ d.support, d uv = N + 1 := hd
    rw [hsum_d, Nat.factorial_succ]

private theorem wordFiber_card_cast_ne_zero {K : Type*} [Field K] {B : Type*}
    [Fintype B] [DecidableEq B] {N : ℕ}
    (hchar : ringChar K = 0 ∨ N < ringChar K) {d : B →₀ ℕ} (hd : d.sum (fun _ n => n) = N) :
    ((wordFiber N d).card : K) ≠ 0 := by
  have hmul := wordFiber_card_mul_factorial N d hd
  have hfac_ne : (N.factorial : K) ≠ 0 := by
    rcases hchar with h0 | hgt
    · intro hz
      have hdvd := (ringChar.spec K N.factorial).mp hz
      rw [h0, zero_dvd_iff] at hdvd
      exact Nat.factorial_ne_zero N hdvd
    · intro hz
      have hdvd : ringChar K ∣ N.factorial := (ringChar.spec K N.factorial).mp hz
      have hp : Nat.Prime (ringChar K) := by
        rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
        · exact hp
        · omega
      have hle := (Nat.Prime.dvd_factorial hp).mp hdvd
      omega
  intro hz
  have hcast : ((wordFiber N d).card : K) * ((∏ x : B, (d x).factorial : ℕ) : K) =
      (N.factorial : K) := by
    rw [← Nat.cast_mul, hmul]
  rw [hz, zero_mul] at hcast
  exact hfac_ne hcast.symm

/-- Linear matrix evaluation map `μ_N : MvPolynomial (Fin m × Fin m) K → Matrix (Fin m) (Fin m) K`
(eq. `eq:matrix-evaluation-map` of `arXiv:2609.18692`). -/
private noncomputable def muEval {K : Type*} [Field K] {m : ℕ} (N : ℕ)
    (Q : MvPolynomial (Fin m × Fin m) K) : Matrix (Fin m) (Fin m) K :=
  ∑ α : Sym (Fin m × Fin m) N,
    (((wordFiber N (symToFinsupp α)).card : K)⁻¹ * Q.coeff (symToFinsupp α)) •
      ∑ w ∈ wordFiber N (symToFinsupp α), wordMatrix (K := K) w

private theorem muEval_zero {K : Type*} [Field K] {m : ℕ} (N : ℕ) :
    muEval (K := K) (m := m) N 0 = 0 := by
  simp [muEval]

private theorem muEval_add {K : Type*} [Field K] {m : ℕ} (N : ℕ)
    (Q₁ Q₂ : MvPolynomial (Fin m × Fin m) K) :
    muEval N (Q₁ + Q₂) = muEval N Q₁ + muEval N Q₂ := by
  simp [muEval, mul_add, add_smul, Finset.sum_add_distrib]

/-- Fundamental identity `μ_N (ℓ_A(z)^N) = A^N` (Section 4.3 of `arXiv:2609.18692`). -/
private theorem muEval_matLinForm_pow {K : Type*} [Field K] {m N : ℕ}
    (hchar : ringChar K = 0 ∨ N < ringChar K) (A : Matrix (Fin m) (Fin m) K) :
    muEval N (matLinForm A ^ N) = A ^ N := by
  have hword_coeff : ∀ w : Fin N → Fin m × Fin m,
      (∏ k : Fin N, A (w k).1 (w k).2) = (wordContent w).prod (fun uv n => (A uv.1 uv.2) ^ n) := by
    intro w
    have h : ∀ s : Finset (Fin N),
        (∏ k ∈ s, A (w k).1 (w k).2) =
        (∑ k ∈ s, Finsupp.single (w k) 1).prod (fun uv n => (A uv.1 uv.2) ^ n) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons k s hks ih =>
        rw [Finset.prod_cons, Finset.sum_cons,
          Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        have h1 : (Finsupp.single (w k) 1).prod (fun (uv : Fin m × Fin m) (n : ℕ) =>
            (A uv.1 uv.2) ^ n) = A (w k).1 (w k).2 := by
          rw [Finsupp.prod_single_index (h := fun (uv : Fin m × Fin m) (n : ℕ) =>
            (A uv.1 uv.2) ^ n) (pow_zero _), pow_one]
        rw [h1, ih]
    exact h Finset.univ
  have hlin_pow : matLinForm A ^ N =
      ∑ w : Fin N → Fin m × Fin m,
        MvPolynomial.monomial (wordContent w) (∏ k : Fin N, A (w k).1 (w k).2) := by
    unfold matLinForm
    rw [sum_pow_eq_sum_words]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hlist : ∀ (l : List (Fin N)),
        (l.map fun k => MvPolynomial.C (A (w k).1 (w k).2) * MvPolynomial.X (w k)).prod =
        MvPolynomial.monomial (l.map fun k => Finsupp.single (w k) 1).sum
          (l.map fun k => A (w k).1 (w k).2).prod := by
      intro l
      induction l with
      | nil => simp
      | cons k l ih =>
        rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
          List.map_cons, List.prod_cons, MvPolynomial.C_mul_X_eq_monomial,
          MvPolynomial.monomial_mul_monomial]
    rw [hlist, wordContent]
    rfl
  have hA_pow : A ^ N =
      ∑ w : Fin N → Fin m × Fin m, (∏ k : Fin N, A (w k).1 (w k).2) • wordMatrix (K := K) w := by
    have hA_decomp : A = ∑ uv : Fin m × Fin m, A uv.1 uv.2 • Matrix.single uv.1 uv.2 (1 : K) := by
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
      · simp [Matrix.single]
      · intro uv _ hne
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single]
        have : ¬ (uv.1 = i ∧ uv.2 = j) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hA_decomp]
    rw [sum_pow_eq_sum_words]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hlist : ∀ (l : List (Fin N)),
        (l.map fun k => A (w k).1 (w k).2 • Matrix.single (w k).1 (w k).2 (1 : K)).prod =
        (l.map fun k => A (w k).1 (w k).2).prod •
          (l.map fun k => Matrix.single (w k).1 (w k).2 (1 : K)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons k l ih =>
        rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
          List.map_cons, List.prod_cons, smul_mul_smul_comm]
    rw [hlist, wordMatrix]
    rfl
  have hcoeff : ∀ α : Sym (Fin m × Fin m) N,
      (matLinForm A ^ N).coeff (symToFinsupp α) =
        ((wordFiber N (symToFinsupp α)).card : K) *
          (symToFinsupp α).prod (fun uv n => (A uv.1 uv.2) ^ n) := by
    intro α
    rw [hlin_pow, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial, hword_coeff]
    rw [← Finset.sum_filter]
    have hcongr : ∑ w ∈ (Finset.univ : Finset (Fin N → Fin m × Fin m)).filter
            (fun w => wordContent w = symToFinsupp α),
          (wordContent w).prod (fun uv n => (A uv.1 uv.2) ^ n) =
        ∑ _w ∈ wordFiber N (symToFinsupp α),
          (symToFinsupp α).prod (fun uv n => (A uv.1 uv.2) ^ n) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.mp hw).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [muEval, hA_pow]
  have hcancel : ∀ α : Sym (Fin m × Fin m) N,
      (((wordFiber N (symToFinsupp α)).card : K)⁻¹ *
          (matLinForm A ^ N).coeff (symToFinsupp α)) •
        ∑ w ∈ wordFiber N (symToFinsupp α), wordMatrix (K := K) w =
      ∑ w ∈ wordFiber N (symToFinsupp α),
        (∏ k : Fin N, A (w k).1 (w k).2) • wordMatrix (K := K) w := by
    intro α
    rw [hcoeff α, ← mul_assoc,
      inv_mul_cancel₀ (wordFiber_card_cast_ne_zero hchar (symToFinsupp_sum α)), one_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hword_coeff w, (Finset.mem_filter.mp hw).2]
  simp_rw [hcancel]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, wordFiber, Finset.mem_filter,
      iff_true]
    exact ⟨finsuppToSym (wordContent w) (wordContent_sum w),
      (symToFinsupp_finsuppToSym _ _).symm⟩
  · intro α₁ _ α₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    have e1 : wordContent w = symToFinsupp α₁ := (Finset.mem_filter.mp h1).2
    have e2 : wordContent w = symToFinsupp α₂ := (Finset.mem_filter.mp h2).2
    exact hne (symToFinsupp_injective (e1.symm.trans e2))

/-! ### Lifting a weight-homogeneous scalar program to `MatrixRegProg` -/

/-- Lift a weight-homogeneous scalar `(a + 1)`-register program (`a ≥ 1`, output weight `N`) to a
matrix register program on `s_0 = m ^ 2 + (m ^ 2 + a).choose a - 1` scalar registers. -/
private theorem lift_wtHomog_to_matrix {K : Type*} [Field K] {m a N : ℕ}
    (ha1 : 1 ≤ a) (hchar : ringChar K = 0 ∨ N < ringChar K)
    {P : RegProg K (a + 1)} (hwt : P.IsWtHomog ha1 N)
    (hclean : P.CleanlyComputesPoly (Fin.last a) (Polynomial.X ^ N)) :
    let s₀ := m ^ 2 + (m ^ 2 + a).choose a - 1
    ∃ (outBlock : Fin m × Fin m ↪ Fin s₀) (PM : MatrixRegProg K m s₀),
      PM.IsPassive outBlock ∧
      PM.InputDisjoint outBlock ∧
      PM.inputCount = P.inputCount ∧
      PM.CleanlyComputes outBlock (fun A => A ^ N) := by
  intro s₀
  let eAll : AllIdx m a ≃ Fin s₀ := Fintype.equivFinOfCardEq (card_allIdx m a)
  let outBlock : Fin m × Fin m ↪ Fin s₀ :=
    ⟨fun uv => eAll (Sum.inl uv), fun _ _ h => Sum.inl.inj (eAll.injective h)⟩
  let block₁ : Fin m × Fin m ↪ Fin s₀ :=
    ⟨fun uv => eAll (Sum.inr ⟨⟨0, ha1⟩, symSingle uv⟩), fun _ _ h => by
      have h1 := Sum.inr.inj (eAll.injective h)
      have h2 := eq_of_heq (Sigma.mk.inj h1).2
      exact symSingle_injective h2⟩
  let Rpoly := MvPolynomial (Fin s₀) K
  -- Symbolic homogeneous polynomial for each work layer `j : Fin a`
  let workPoly : Fin a → MvPolynomial (Fin m × Fin m) Rpoly := fun j =>
    ∑ α : Sym (Fin m × Fin m) (j.1 + 1),
      MvPolynomial.C (MvPolynomial.X (eAll (Sum.inr ⟨j, α⟩))) *
        MvPolynomial.monomial (symToFinsupp α) (1 : Rpoly)
  let evalWork : MvPolynomial (Fin (a + 1)) K →ₐ[K] MvPolynomial (Fin m × Fin m) Rpoly :=
    MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin m × Fin m) Rpoly) workPoly)
  -- Helper: variables occurring in any `z`-coefficient of `evalWork p` come only from work layers
  -- appearing in `p.vars`.
  have hvars_workPoly : ∀ (j : Fin a) (d : Fin m × Fin m →₀ ℕ),
      ((workPoly j).coeff d).vars ⊆
        Finset.univ.image (fun α : Sym (Fin m × Fin m) (j.1 + 1) =>
          eAll (Sum.inr ⟨j, α⟩)) := by
    intro j d x hx
    simp only [workPoly, MvPolynomial.coeff_sum] at hx
    have h1 := MvPolynomial.vars_sum_subset _ _ hx
    rw [Finset.mem_biUnion] at h1
    rcases h1 with ⟨α, _, hxα⟩
    rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hxα
    split_ifs at hxα with hda
    · simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hxα
      subst hxα
      exact Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩
    · simp at hxα
  have hvars_evalWork : ∀ (p : MvPolynomial (Fin (a + 1)) K) (d : Fin m × Fin m →₀ ℕ)
      (x : Fin s₀), x ∈ ((evalWork p).coeff d).vars →
      ∃ (k : Fin a) (α : Sym (Fin m × Fin m) (k.1 + 1)),
        Fin.castSucc k ∈ p.vars ∧ x = eAll (Sum.inr ⟨k, α⟩) := by
    intro p d x hx
    rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum] at hx
    have hsum := MvPolynomial.vars_sum_subset _ _ hx
    rw [Finset.mem_biUnion] at hsum
    rcases hsum with ⟨mon, hmon, hxmon⟩
    let fPoly : Fin (a + 1) → MvPolynomial (Fin m × Fin m) Rpoly :=
      Fin.lastCases (0 : MvPolynomial (Fin m × Fin m) Rpoly) workPoly
    have heval : evalWork (MvPolynomial.monomial mon (p.coeff mon)) =
        MvPolynomial.C (MvPolynomial.C (p.coeff mon)) *
          ∏ i ∈ mon.support, fPoly i ^ mon i := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      congr 1
      · simp [evalWork]; rfl
      · refine Finset.prod_congr rfl fun i _ => by simp [evalWork, fPoly]
    rw [heval, MvPolynomial.coeff_C_mul] at hxmon
    have hx' := MvPolynomial.vars_mul _ _ hxmon
    simp only [Finset.mem_union, MvPolynomial.vars_C, Finset.notMem_empty, false_or] at hx'
    have hsupp_prod : ∀ (s : Finset (Fin (a + 1))) (d' : Fin m × Fin m →₀ ℕ) (x' : Fin s₀),
        x' ∈ ((∏ i ∈ s, fPoly i ^ mon i).coeff d').vars →
        ∃ (k : Fin a) (α : Sym (Fin m × Fin m) (k.1 + 1)),
          Fin.castSucc k ∈ s ∧ x' = eAll (Sum.inr ⟨k, α⟩) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro d' x' hx0
        simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hx0
        split_ifs at hx0 <;> simp at hx0
      | cons i s his ihs =>
        intro d' x' hx0
        rw [Finset.prod_cons, MvPolynomial.coeff_mul] at hx0
        have h1 := MvPolynomial.vars_sum_subset _ _ hx0
        rw [Finset.mem_biUnion] at h1
        rcases h1 with ⟨⟨d₁, d₂⟩, _, hxd⟩
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hxd) with h1' | h2'
        · by_cases hi : i = Fin.last a
          · subst hi
            simp only [fPoly, Fin.lastCases_last] at h1'
            cases hm0 : mon (Fin.last a) with
            | zero =>
              rw [hm0, pow_zero, MvPolynomial.coeff_one] at h1'
              split_ifs at h1' <;> simp at h1'
            | succ n =>
              rw [hm0, zero_pow (Nat.succ_ne_zero n)] at h1'; simp at h1'
          · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            simp only [fPoly, Fin.lastCases_castSucc] at h1'
            have hpow : ∀ (n : ℕ) (e : Fin m × Fin m →₀ ℕ),
                x' ∈ ((workPoly k ^ n).coeff e).vars →
                ∃ α : Sym (Fin m × Fin m) (k.1 + 1), x' = eAll (Sum.inr ⟨k, α⟩) := by
              intro n
              induction n with
              | zero =>
                intro e he
                simp only [pow_zero, MvPolynomial.coeff_one] at he
                split_ifs at he <;> simp at he
              | succ n ihn =>
                intro e he
                rw [pow_succ, MvPolynomial.coeff_mul] at he
                have hb := MvPolynomial.vars_sum_subset _ _ he
                rw [Finset.mem_biUnion] at hb
                rcases hb with ⟨⟨e₁, e₂⟩, _, hxe⟩
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hxe) with ha' | hb'
                · exact ihn e₁ ha'
                · rcases Finset.mem_image.mp (hvars_workPoly k e₂ hb') with ⟨α, _, rfl⟩
                  exact ⟨α, rfl⟩
            obtain ⟨α, rfl⟩ := hpow (mon (Fin.castSucc k)) d₁ h1'
            exact ⟨k, α, Finset.mem_cons_self _ _, rfl⟩
        · obtain ⟨k, α, hk, rfl⟩ := ihs d₂ x' h2'
          exact ⟨k, α, Finset.mem_cons_of_mem hk, rfl⟩
    obtain ⟨k, α, hk, rfl⟩ := hsupp_prod mon.support d x hx'
    exact ⟨k, α, (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨mon, hmon, hk⟩, rfl⟩
  -- Symbolic output polynomial for an output update `p`: apply `μ_N` over `Rpoly`
  let muPoly : MvPolynomial (Fin m × Fin m) Rpoly → Matrix (Fin m) (Fin m) Rpoly := fun Q =>
    ∑ α : Sym (Fin m × Fin m) N,
      (MvPolynomial.C ((wordFiber N (symToFinsupp α)).card : K)⁻¹ *
        Q.coeff (symToFinsupp α)) •
        ∑ w ∈ wordFiber N (symToFinsupp α),
          (wordMatrix (K := K) w).map MvPolynomial.C
  have hvars_muPoly : ∀ (p : MvPolynomial (Fin (a + 1)) K) (u v : Fin m) (x : Fin s₀),
      x ∈ (muPoly (evalWork p) u v).vars →
      ∃ (k : Fin a) (α : Sym (Fin m × Fin m) (k.1 + 1)),
        Fin.castSucc k ∈ p.vars ∧ x = eAll (Sum.inr ⟨k, α⟩) := by
    intro p u v x hx
    simp only [muPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hx
    have h1 := MvPolynomial.vars_sum_subset _ _ hx
    rw [Finset.mem_biUnion] at h1
    rcases h1 with ⟨α, _, hxα⟩
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hxα) with hl | hr
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hl) with hc | hco
      · simp at hc
      · exact hvars_evalWork p (symToFinsupp α) x hco
    · simp only [Matrix.map_apply] at hr
      have h2 := MvPolynomial.vars_sum_subset _ _ hr
      rw [Finset.mem_biUnion] at h2
      rcases h2 with ⟨w, _, hxw⟩
      simp at hxw
  -- Encoding of a scalar register state `st : Fin s₀ → K` into the `a` work polynomials
  let workVec : (Fin s₀ → K) → Fin (a + 1) → MvPolynomial (Fin m × Fin m) K := fun st =>
    Fin.lastCases 0 fun j : Fin a =>
      ∑ α : Sym (Fin m × Fin m) (j.1 + 1),
        MvPolynomial.C (st (eAll (Sum.inr ⟨j, α⟩))) *
          MvPolynomial.monomial (symToFinsupp α) (1 : K)
  have hmap_evalWork : ∀ (st : Fin s₀ → K) (p : MvPolynomial (Fin (a + 1)) K),
      Fin.last a ∉ p.vars →
      MvPolynomial.map (MvPolynomial.aeval st).toRingHom (evalWork p) =
        MvPolynomial.aeval (workVec st) p := by
    intro st p _
    let φ : MvPolynomial (Fin m × Fin m) Rpoly →ₐ[K] MvPolynomial (Fin m × Fin m) K :=
      { toRingHom := MvPolynomial.map (MvPolynomial.aeval st).toRingHom
        commutes' := fun c => by
          change MvPolynomial.map (MvPolynomial.aeval st).toRingHom
            (MvPolynomial.C (MvPolynomial.C c)) = MvPolynomial.C c
          simp }
    change (φ.comp evalWork) p = MvPolynomial.aeval (workVec st) p
    refine AlgHom.congr_fun ?_ p
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [φ, evalWork, workVec]
    · intro j
      simp only [AlgHom.comp_apply, evalWork, MvPolynomial.aeval_X, Fin.lastCases_castSucc,
        workVec, φ, AlgHom.coe_mk, workPoly, map_sum, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_monomial, map_one]
      refine Finset.sum_congr rfl fun α _ => ?_
      change MvPolynomial.C (MvPolynomial.aeval st (MvPolynomial.X _)) * _ = _
      rw [MvPolynomial.aeval_X]
  have haev_coeff_evalWork : ∀ (st : Fin s₀ → K) (p : MvPolynomial (Fin (a + 1)) K)
      (d : Fin m × Fin m →₀ ℕ), Fin.last a ∉ p.vars →
      MvPolynomial.aeval st ((evalWork p).coeff d) =
        (MvPolynomial.aeval (workVec st) p).coeff d := by
    intro st p d hlast
    rw [← hmap_evalWork st p hlast, MvPolynomial.coeff_map]; rfl
  have haev_muPoly : ∀ (st : Fin s₀ → K) (p : MvPolynomial (Fin (a + 1)) K) (u v : Fin m),
      Fin.last a ∉ p.vars →
      MvPolynomial.aeval st (muPoly (evalWork p) u v) =
        muEval N (MvPolynomial.aeval (workVec st) p) u v := by
    intro st p u v hlast
    simp only [muPoly, muEval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
      MvPolynomial.aeval_C, haev_coeff_evalWork st p _ hlast]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    simp [Matrix.map_apply]
  -- Degree homogeneity of `MvPolynomial.aeval (workVec st) p`
  have hdeg_workVec : ∀ (st : Fin s₀ → K) (j : Fin a) (d : Fin m × Fin m →₀ ℕ),
      d ∈ (workVec st (Fin.castSucc j)).support → d.sum (fun _ n => n) = j.1 + 1 := by
    intro st j d hd
    simp only [workVec, Fin.lastCases_castSucc] at hd
    have hne := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_sum] at hne
    obtain ⟨α, _, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne'
    split_ifs at hne' with hda
    · subst hda; exact symToFinsupp_sum α
    · exact absurd rfl hne'
  have hdeg_aeval : ∀ (st : Fin s₀ → K) (p : MvPolynomial (Fin (a + 1)) K) (W : ℕ),
      Fin.last a ∉ p.vars →
      (∀ mon ∈ p.support, ∑ k : Fin a, (k.1 + 1) * mon (Fin.castSucc k) = W) →
      ∀ d ∈ (MvPolynomial.aeval (workVec st) p).support, d.sum (fun _ n => n) = W := by
    intro st p W hlast hp d hd
    rw [MvPolynomial.as_sum p, map_sum] at hd
    have hne := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_sum] at hne
    obtain ⟨mon, hmon, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hmem := MvPolynomial.mem_support_iff.mpr hne'
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      ← MvPolynomial.smul_eq_C_mul] at hmem
    have hpm := MvPolynomial.support_smul hmem
    rw [Finsupp.prod, map_prod] at hpm
    have hprod_deg : ∀ (s : Finset (Fin (a + 1))) (e : Fin m × Fin m →₀ ℕ),
        (Fin.last a ∉ s) →
        e ∈ (∏ i ∈ s, workVec st i ^ mon i).support →
        e.sum (fun _ n => n) = ∑ i ∈ s, (i.1 + 1) * mon i := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro e _ he
        simp only [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at he
        subst he; simp
      | cons i s his ihs =>
        intro e hns he
        have hne_last : i ≠ Fin.last a := fun h => hns (h ▸ Finset.mem_cons_self _ _)
        have hns' : Fin.last a ∉ s := fun h => hns (Finset.mem_cons_of_mem h)
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hne_last
        rw [Finset.prod_cons] at he
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ihs e₂ hns' he₂,
          Finset.sum_cons]
        have hpow_deg : ∀ (n : ℕ) (e₀ : Fin m × Fin m →₀ ℕ),
            e₀ ∈ (workVec st (Fin.castSucc k) ^ n).support →
            e₀.sum (fun _ n => n) = (k.1 + 1) * n := by
          intro n
          induction n with
          | zero =>
            intro e₀ he₀
            simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at he₀
            subst he₀; simp
          | succ n ihn =>
            intro e₀ he₀
            rw [pow_succ] at he₀
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ he₀) with
              ⟨f₁, hf₁, f₂, hf₂, rfl⟩
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ihn f₁ hf₁,
              hdeg_workVec st k f₂ hf₂]
            ring
        rw [hpow_deg (mon (Fin.castSucc k)) e₁ he₁]; simp
    have hlast_mon : Fin.last a ∉ mon.support := fun hm =>
      hlast ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨mon, hmon, hm⟩)
    have h1 := hprod_deg mon.support d hlast_mon (by simpa [map_pow] using hpm)
    have h2 : ∑ i ∈ mon.support, (i.1 + 1) * mon i =
        ∑ k : Fin a, (k.1 + 1) * mon (Fin.castSucc k) := by
      have hfull : ∑ i ∈ mon.support, (i.1 + 1) * mon i =
          ∑ i : Fin (a + 1), (i.1 + 1) * mon i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp [Finsupp.notMem_support_iff.mp hi]
      rw [hfull, Fin.sum_univ_castSucc]
      simp [Finsupp.notMem_support_iff.mp hlast_mon]
    rw [h1, h2, hp mon hmon]
  -- Lift a single scalar instruction to a list of matrix register instructions
  let liftInstr : RegInstr K (a + 1) → MatrixRegProg K m s₀ := fun instr =>
    match instr with
    | .basic i p hvar =>
      Fin.lastCases (motive := fun i => i ∉ p.vars → MatrixRegProg K m s₀)
        (fun _ => (Finset.univ : Finset (Fin m × Fin m)).toList.map fun uv =>
          MatrixRegInstr.basic (outBlock uv) (muPoly (evalWork p) uv.1 uv.2) (fun hm => by
            obtain ⟨k, α, _, heq⟩ := hvars_muPoly p uv.1 uv.2 (outBlock uv) hm
            cases eAll.injective heq))
        (fun j hj =>
          (Finset.univ : Finset (Sym (Fin m × Fin m) (j.1 + 1))).toList.map fun α =>
            MatrixRegInstr.basic (eAll (Sum.inr ⟨j, α⟩))
              ((evalWork p).coeff (symToFinsupp α)) (fun hm => by
                obtain ⟨k, β, hk, heq⟩ := hvars_evalWork p (symToFinsupp α) _ hm
                have hjk : j = k := (Sigma.mk.inj (Sum.inr.inj (eAll.injective heq))).1
                subst hjk; exact hj hk))
        i hvar
    | .input _ c => [MatrixRegInstr.matInput block₁ c]
  let liftProg : RegProg K (a + 1) → MatrixRegProg K m s₀ := fun Q => (List.map liftInstr Q).flatten
  -- Check passiveness, inputDisjoint, inputCount
  have hlift_pass : ∀ Q : RegProg K (a + 1), (liftProg Q).IsPassive outBlock := by
    intro Q
    rw [MatrixRegProg.isPassive_iff]
    intro instr hmem
    rcases List.mem_flatten.mp hmem with ⟨l, hl, hml⟩
    rcases List.mem_map.mp hl with ⟨i₀, _, rfl⟩
    cases i₀ with
    | basic i p hvar =>
      refine Fin.lastCases (motive := fun i => ∀ hv : i ∉ p.vars,
          instr ∈ liftInstr (RegInstr.basic i p hv) → instr.IsPassive outBlock)
        (fun _ hm => ?_) (fun j _ hm => ?_) i hvar hml
      · simp only [liftInstr, Fin.lastCases_last] at hm
        rcases List.mem_map.mp hm with ⟨uv, _, rfl⟩
        rw [MatrixRegInstr.isPassive_basic]
        intro uv' hvar'
        obtain ⟨k, α, _, heq⟩ := hvars_muPoly p uv.1 uv.2 (outBlock uv') hvar'
        cases eAll.injective heq
      · simp only [liftInstr, Fin.lastCases_castSucc] at hm
        rcases List.mem_map.mp hm with ⟨α, _, rfl⟩
        rw [MatrixRegInstr.isPassive_basic]
        intro uv' hvar'
        obtain ⟨k, β, _, heq⟩ := hvars_evalWork p (symToFinsupp α) (outBlock uv') hvar'
        cases eAll.injective heq
    | input i c =>
      simp only [liftInstr, List.mem_singleton] at hml
      subst hml; simp
  have hlift_disj : ∀ Q : RegProg K (a + 1), (liftProg Q).InputDisjoint outBlock := by
    intro Q
    rw [MatrixRegProg.inputDisjoint_iff]
    intro b c hmem
    rcases List.mem_flatten.mp hmem with ⟨l, hl, hml⟩
    rcases List.mem_map.mp hl with ⟨i₀, _, rfl⟩
    cases i₀ with
    | basic i p hvar =>
      refine Fin.lastCases (motive := fun i => ∀ hv : i ∉ p.vars,
          MatrixRegInstr.matInput b c ∈ liftInstr (RegInstr.basic i p hv) →
            Disjoint (Set.range b) (Set.range outBlock))
        (fun _ hm => ?_) (fun j _ hm => ?_) i hvar hml
      · simp only [liftInstr, Fin.lastCases_last] at hm
        rcases List.mem_map.mp hm with ⟨_, _, heq⟩; cases heq
      · simp only [liftInstr, Fin.lastCases_castSucc] at hm
        rcases List.mem_map.mp hm with ⟨_, _, heq⟩; cases heq
    | input i c' =>
      simp only [liftInstr, List.mem_singleton] at hml
      cases hml
      rw [Set.disjoint_left]
      rintro _ ⟨uv₁, rfl⟩ ⟨uv₂, heq⟩
      cases eAll.injective heq
  have hlift_cnt : ∀ Q : RegProg K (a + 1), (liftProg Q).inputCount = Q.inputCount := by
    intro Q
    induction Q with
    | nil => simp [liftProg]
    | cons instr Q ih =>
      simp only [liftProg, List.map_cons, List.flatten_cons, MatrixRegProg.inputCount_append,
        RegProg.inputCount_cons]
      change (liftInstr instr).inputCount + (liftProg Q).inputCount = _
      rw [ih]
      cases instr with
      | basic i p hvar =>
        have hzero : (liftInstr (RegInstr.basic i p hvar)).inputCount = 0 := by
          refine Fin.lastCases (motive := fun i => ∀ hv : i ∉ p.vars,
              (liftInstr (RegInstr.basic i p hv)).inputCount = 0)
            (fun _ => ?_) (fun j _ => ?_) i hvar
          · simp only [liftInstr, Fin.lastCases_last]
            generalize (Finset.univ : Finset (Fin m × Fin m)).toList = l
            induction l with
            | nil => simp
            | cons _ _ ih' => simpa using ih'
          · simp only [liftInstr, Fin.lastCases_castSucc]
            generalize (Finset.univ : Finset (Sym (Fin m × Fin m) (j.1 + 1))).toList = l
            induction l with
            | nil => simp
            | cons _ _ ih' => simpa using ih'
        simp [hzero, RegInstr.isInput_basic]
      | input i c => simp [liftInstr, RegInstr.isInput_input]
  -- Simulation invariant for one instruction and by induction for `Q`
  let outMat : (Fin s₀ → K) → Matrix (Fin m) (Fin m) K := fun st =>
    Matrix.of fun u v => st (outBlock (u, v))
  have hstep : ∀ (A : Matrix (Fin m) (Fin m) K) (U₀ : Matrix (Fin m) (Fin m) K)
      (instr : RegInstr K (a + 1)), instr.IsWtHomog ha1 N →
      ∀ (st : Fin s₀ → K) (outPoly : MvPolynomial (Fin m × Fin m) K),
        outMat st = U₀ + muEval N outPoly →
        let st' := (liftInstr instr).eval A st
        let sc := Function.update (workVec st) (Fin.last a) outPoly
        let sc' := instr.evalA (matLinForm A) sc
        (∀ j : Fin a, workVec st' (Fin.castSucc j) = sc' (Fin.castSucc j)) ∧
        outMat st' = U₀ + muEval N (sc' (Fin.last a)) := by
    intro A U₀ instr hwi st outPoly hout
    cases instr with
    | basic i p hvar =>
      obtain ⟨hlast, hwork_deg, hout_deg⟩ := hwi
      have haev_sc : MvPolynomial.aeval (Function.update (workVec st) (Fin.last a) outPoly) p =
          MvPolynomial.aeval (workVec st) p :=
        RegInstr.aeval_eq_of_eq_on_vars_aux p fun k hk =>
          Function.update_of_ne (by rintro rfl; exact hlast hk) _ _
      refine Fin.lastCases ?_ ?_ i hvar hwork_deg hout_deg
      · intro hvar' _ hout_deg'
        -- Output block update
        have hlist : ∀ (l : List (Fin m × Fin m)), l.Nodup →
            ∀ (st1 : Fin s₀ → K),
              (∀ w : WorkIdx m a, st1 (eAll (Sum.inr w)) = st (eAll (Sum.inr w))) →
            let prog : MatrixRegProg K m s₀ := l.map fun uv =>
              MatrixRegInstr.basic (outBlock uv) (muPoly (evalWork p) uv.1 uv.2) (fun hm => by
                obtain ⟨k, α, _, heq⟩ := hvars_muPoly p uv.1 uv.2 (outBlock uv) hm
                cases eAll.injective heq)
            (∀ uv, prog.eval A st1 (outBlock uv) =
              if uv ∈ l then
                st1 (outBlock uv) + muEval N (MvPolynomial.aeval (workVec st) p) uv.1 uv.2
              else st1 (outBlock uv)) ∧
            (∀ w : WorkIdx m a, prog.eval A st1 (eAll (Sum.inr w)) = st1 (eAll (Sum.inr w))) := by
          intro l hl
          induction l with
          | nil => intro st1 _; exact ⟨fun _ => by simp, fun _ => by simp⟩
          | cons uv l ih =>
            intro st1 hst1
            rw [List.nodup_cons] at hl
            have haev1 : MvPolynomial.aeval st1 (muPoly (evalWork p) uv.1 uv.2) =
                muEval N (MvPolynomial.aeval (workVec st) p) uv.1 uv.2 := by
              rw [← haev_muPoly st p uv.1 uv.2 hlast]
              exact RegInstr.aeval_eq_of_eq_on_vars_aux _ fun x hx => by
                obtain ⟨k, α, _, rfl⟩ := hvars_muPoly p uv.1 uv.2 x hx
                exact hst1 ⟨k, α⟩
            let st2 := Function.update st1 (outBlock uv)
              (st1 (outBlock uv) + MvPolynomial.aeval st1 (muPoly (evalWork p) uv.1 uv.2))
            have hst2_w : ∀ w : WorkIdx m a, st2 (eAll (Sum.inr w)) = st (eAll (Sum.inr w)) := by
              intro w
              have hne : eAll (Sum.inr w) ≠ outBlock uv := fun h => by
                cases eAll.injective h
              dsimp only [st2]; rw [Function.update_of_ne hne, hst1 w]
            obtain ⟨ih1, ih2⟩ := ih hl.2 st2 hst2_w
            refine ⟨fun uv' => ?_, fun w => ?_⟩
            · rw [List.map_cons, MatrixRegProg.eval_cons, MatrixRegInstr.eval_basic, ih1 uv']
              by_cases heq : uv' = uv
              · subst heq
                simp only [List.mem_cons, true_or, ↓reduceIte, hl.1, st2, Function.update_self,
                  haev1]
              · have hne : outBlock uv' ≠ outBlock uv := outBlock.injective.ne heq
                simp only [List.mem_cons, heq, false_or, st2, Function.update_of_ne hne]
            · rw [List.map_cons, MatrixRegProg.eval_cons, MatrixRegInstr.eval_basic, ih2 w]
              have hne : eAll (Sum.inr w) ≠ outBlock uv := fun h => by
                cases eAll.injective h
              exact Function.update_of_ne hne _ _
        obtain ⟨hl1, hl2⟩ := hlist (Finset.univ : Finset (Fin m × Fin m)).toList
          (Finset.nodup_toList _) st (fun _ => rfl)
        refine ⟨fun j => ?_, ?_⟩
        · simp only [RegInstr.evalA_basic, Function.update_of_ne (Fin.castSucc_ne_last j)]
          simp only [workVec, Fin.lastCases_castSucc]
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 2
          simp only [liftInstr, Fin.lastCases_last]
          exact hl2 ⟨j, α⟩
        · ext u v
          simp only [outMat, Matrix.of_apply, Matrix.add_apply, RegInstr.evalA_basic,
            Function.update_self, haev_sc, muEval_add]
          have h1 := hl1 (u, v)
          simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte] at h1
          have hout_uv := congr_fun (congr_fun hout u) v
          simp only [outMat, Matrix.of_apply, Matrix.add_apply] at hout_uv
          simp only [liftInstr, Fin.lastCases_last]
          rw [h1, hout_uv]
          ring
      · intro j hvar' hwork_deg' _
        -- Work layer `j` update
        have hlist : ∀ (l : List (Sym (Fin m × Fin m) (j.1 + 1))), l.Nodup →
            ∀ (st1 : Fin s₀ → K),
              (∀ (k : Fin a) (β : Sym (Fin m × Fin m) (k.1 + 1)), k ≠ j →
                st1 (eAll (Sum.inr ⟨k, β⟩)) = st (eAll (Sum.inr ⟨k, β⟩))) →
            let prog : MatrixRegProg K m s₀ := l.map fun α =>
              MatrixRegInstr.basic (eAll (Sum.inr ⟨j, α⟩))
                ((evalWork p).coeff (symToFinsupp α)) (fun hm => by
                  obtain ⟨k, β, hk, heq⟩ := hvars_evalWork p (symToFinsupp α) _ hm
                  have hjk : j = k := (Sigma.mk.inj (Sum.inr.inj (eAll.injective heq))).1
                  subst hjk; exact hvar' hk)
            (∀ α, prog.eval A st1 (eAll (Sum.inr ⟨j, α⟩)) =
              if α ∈ l then st1 (eAll (Sum.inr ⟨j, α⟩)) +
                (MvPolynomial.aeval (workVec st) p).coeff (symToFinsupp α)
              else st1 (eAll (Sum.inr ⟨j, α⟩))) ∧
            (∀ (k : Fin a) (β : Sym (Fin m × Fin m) (k.1 + 1)), k ≠ j →
              prog.eval A st1 (eAll (Sum.inr ⟨k, β⟩)) = st1 (eAll (Sum.inr ⟨k, β⟩))) ∧
            (∀ uv, prog.eval A st1 (outBlock uv) = st1 (outBlock uv)) := by
          intro l hl
          induction l with
          | nil => intro st1 _; exact ⟨fun _ => by simp, fun _ _ _ => by simp, fun _ => by simp⟩
          | cons α l ih =>
            intro st1 hst1
            rw [List.nodup_cons] at hl
            have haev1 : MvPolynomial.aeval st1
                ((evalWork p).coeff (symToFinsupp α)) =
                (MvPolynomial.aeval (workVec st) p).coeff (symToFinsupp α) := by
              rw [← haev_coeff_evalWork st p (symToFinsupp α) hlast]
              exact RegInstr.aeval_eq_of_eq_on_vars_aux _ fun x hx => by
                obtain ⟨k, β, hk, rfl⟩ := hvars_evalWork p (symToFinsupp α) x hx
                have hkj : k ≠ j := fun h => hvar' (h ▸ hk)
                exact hst1 k β hkj
            let st2 := Function.update st1 (eAll (Sum.inr ⟨j, α⟩))
              (st1 (eAll (Sum.inr ⟨j, α⟩)) +
                MvPolynomial.aeval st1 ((evalWork p).coeff (symToFinsupp α)))
            have hst2_k : ∀ (k : Fin a) (β : Sym (Fin m × Fin m) (k.1 + 1)), k ≠ j →
                st2 (eAll (Sum.inr ⟨k, β⟩)) = st (eAll (Sum.inr ⟨k, β⟩)) := by
              intro k β hkj
              have hne : eAll (Sum.inr ⟨k, β⟩) ≠ eAll (Sum.inr ⟨j, α⟩) := fun h =>
                hkj (Sigma.mk.inj (Sum.inr.inj (eAll.injective h))).1
              dsimp only [st2]; rw [Function.update_of_ne hne, hst1 k β hkj]
            obtain ⟨ih1, ih2, ih3⟩ := ih hl.2 st2 hst2_k
            refine ⟨fun α' => ?_, fun k β hkj => ?_, fun uv => ?_⟩
            · rw [List.map_cons, MatrixRegProg.eval_cons, MatrixRegInstr.eval_basic, ih1 α']
              by_cases heq : α' = α
              · subst heq
                simp only [List.mem_cons, true_or, ↓reduceIte, hl.1, st2, Function.update_self,
                  haev1]
              · have hne : eAll (Sum.inr ⟨j, α'⟩) ≠ eAll (Sum.inr ⟨j, α⟩) := fun h =>
                  heq (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (eAll.injective h))).2)
                simp only [List.mem_cons, heq, false_or, st2, Function.update_of_ne hne]
            · rw [List.map_cons, MatrixRegProg.eval_cons, MatrixRegInstr.eval_basic, ih2 k β hkj]
              have hne : eAll (Sum.inr ⟨k, β⟩) ≠ eAll (Sum.inr ⟨j, α⟩) := fun h =>
                hkj (Sigma.mk.inj (Sum.inr.inj (eAll.injective h))).1
              exact Function.update_of_ne hne _ _
            · rw [List.map_cons, MatrixRegProg.eval_cons, MatrixRegInstr.eval_basic, ih3 uv]
              have hne : outBlock uv ≠ eAll (Sum.inr ⟨j, α⟩) := fun h => by
                cases eAll.injective h
              exact Function.update_of_ne hne _ _
        obtain ⟨hl1, hl2, hl3⟩ := hlist
          (Finset.univ : Finset (Sym (Fin m × Fin m) (j.1 + 1))).toList
          (Finset.nodup_toList _) st (fun _ _ _ => rfl)
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hkj : k = j
          · subst hkj
            simp only [RegInstr.evalA_basic, Function.update_self, haev_sc,
              Function.update_of_ne (Fin.castSucc_ne_last k)]
            simp only [workVec, Fin.lastCases_castSucc]
            have hadd_poly : MvPolynomial.aeval (workVec st) p =
                ∑ α : Sym (Fin m × Fin m) (k.1 + 1),
                  MvPolynomial.C ((MvPolynomial.aeval (workVec st) p).coeff (symToFinsupp α)) *
                  MvPolynomial.monomial (symToFinsupp α) (1 : K) := by
              conv_lhs => rw [MvPolynomial.as_sum (MvPolynomial.aeval (workVec st) p)]
              refine Finset.sum_bij_ne_zero (fun d hd _ =>
                  finsuppToSym d (hdeg_aeval st p (k.1 + 1) hlast (hwork_deg' k rfl) d hd))
                (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro d₁ hd₁ _ d₂ hd₂ _ heq
                have := congrArg symToFinsupp heq
                rwa [symToFinsupp_finsuppToSym, symToFinsupp_finsuppToSym] at this
              · intro α _ hne
                have hsupp : symToFinsupp α ∈ (MvPolynomial.aeval (workVec st) p).support := by
                  rw [MvPolynomial.mem_support_iff]
                  intro hz; apply hne; simp [hz]
                refine ⟨symToFinsupp α, hsupp, by
                  intro hz; apply hne
                  rw [MvPolynomial.C_mul_monomial, mul_one]; exact hz, ?_⟩
                apply symToFinsupp_injective
                exact symToFinsupp_finsuppToSym _ _
              · intro d hd _
                rw [symToFinsupp_finsuppToSym, MvPolynomial.C_mul_monomial, mul_one]
            rw [hadd_poly, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ => ?_
            have h1 := hl1 α
            simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte] at h1
            simp only [liftInstr, Fin.lastCases_castSucc]
            rw [h1, map_add, add_mul]
          · simp only [RegInstr.evalA_basic,
              Function.update_of_ne (Fin.castSucc_injective a |>.ne hkj),
              Function.update_of_ne (Fin.castSucc_ne_last k)]
            simp only [workVec, Fin.lastCases_castSucc]
            refine Finset.sum_congr rfl fun α _ => ?_
            congr 2
            simp only [liftInstr, Fin.lastCases_castSucc]
            exact hl2 k α hkj
        · simp only [RegInstr.evalA_basic,
            Function.update_of_ne (Fin.castSucc_ne_last j).symm, Function.update_self]
          rw [← hout]; ext u v
          simp only [outMat, Matrix.of_apply, liftInstr, Fin.lastCases_castSucc]
          exact hl3 (u, v)
    | input i c =>
      subst hwi
      simp only [liftInstr, MatrixRegProg.eval_cons, MatrixRegProg.eval_nil]
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk0 : k = ⟨0, ha1⟩
        · subst hk0
          simp only [RegInstr.evalA_input, Function.update_self,
            Function.update_of_ne (Fin.castSucc_ne_last _)]
          simp only [workVec, Fin.lastCases_castSucc]
          have hlin : algebraMap K (MvPolynomial (Fin m × Fin m) K) c * matLinForm A =
              ∑ α : Sym (Fin m × Fin m) 1,
                MvPolynomial.C (c * A (symSingle_surjective α).choose.1
                    (symSingle_surjective α).choose.2) *
                  MvPolynomial.monomial (symToFinsupp α) (1 : K) := by
            unfold matLinForm
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun uv _ => symSingle uv) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => symSingle_injective h)
              (fun α _ => ⟨(symSingle_surjective α).choose, Finset.mem_univ _,
                (symSingle_surjective α).choose_spec⟩)
              (fun uv _ => ?_)
            have hch : (symSingle_surjective (symSingle uv)).choose = uv :=
              symSingle_injective (symSingle_surjective (symSingle uv)).choose_spec
            rw [hch, symToFinsupp_symSingle, ← pow_one (MvPolynomial.X uv),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq, map_mul, mul_assoc]
          rw [hlin, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hα : α = symSingle (symSingle_surjective α).choose :=
            (symSingle_surjective α).choose_spec.symm
          have hstep_α :
              (MatrixRegInstr.matInput block₁ c).eval A st
                (eAll (Sum.inr ⟨⟨0, ha1⟩, α⟩)) =
              st (eAll (Sum.inr ⟨⟨0, ha1⟩, α⟩)) +
                c * A (symSingle_surjective α).choose.1 (symSingle_surjective α).choose.2 := by
            conv_lhs => rw [hα]
            change (MatrixRegInstr.matInput block₁ c).eval A st
                (block₁ (symSingle_surjective α).choose) = _
            rw [MatrixRegInstr.eval_matInput_apply]
            change st (eAll (Sum.inr ⟨⟨0, ha1⟩, symSingle (symSingle_surjective α).choose⟩)) + _ = _
            rw [← hα]
          rw [hstep_α, map_add, add_mul]
        · simp only [RegInstr.evalA_input,
            Function.update_of_ne (Fin.castSucc_injective a |>.ne hk0),
            Function.update_of_ne (Fin.castSucc_ne_last k)]
          simp only [workVec, Fin.lastCases_castSucc]
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 2
          refine MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ ?_
          rintro ⟨uv, huv⟩
          exact hk0 (Sigma.mk.inj (Sum.inr.inj (eAll.injective huv))).1.symm
      · simp only [RegInstr.evalA_input,
          Function.update_of_ne (Fin.castSucc_ne_last _).symm, Function.update_self]
        rw [← hout]; ext u v
        refine MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ ?_
        rintro ⟨uv, huv⟩
        cases eAll.injective huv
  -- Induction over the program `Q`
  have hsim : ∀ (Q : RegProg K (a + 1)), Q.IsWtHomog ha1 N →
      ∀ (A : Matrix (Fin m) (Fin m) K) (U₀ : Matrix (Fin m) (Fin m) K)
        (st : Fin s₀ → K) (outPoly : MvPolynomial (Fin m × Fin m) K),
        outMat st = U₀ + muEval N outPoly →
        let st' := (liftProg Q).eval A st
        let sc := Function.update (workVec st) (Fin.last a) outPoly
        let sc' := Q.evalA (matLinForm A) sc
        (∀ j : Fin a, workVec st' (Fin.castSucc j) = sc' (Fin.castSucc j)) ∧
        outMat st' = U₀ + muEval N (sc' (Fin.last a)) := by
    intro Q
    induction Q with
    | nil =>
      intro _ A U₀ st outPoly hout
      exact ⟨fun j => by simp [liftProg],
        by simpa [liftProg] using hout⟩
    | cons instr Q ih =>
      intro hQwt A U₀ st outPoly hout
      simp only [liftProg, List.map_cons, List.flatten_cons, MatrixRegProg.eval_append,
        RegProg.evalA_cons]
      have h1 := hstep A U₀ instr (hQwt instr (List.mem_cons_self ..)) st outPoly hout
      set st1 := (liftInstr instr).eval A st
      set sc1 := instr.evalA (matLinForm A) (Function.update (workVec st) (Fin.last a) outPoly)
      have hsc1_eq : Function.update (workVec st1) (Fin.last a) (sc1 (Fin.last a)) = sc1 := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; rw [Function.update_of_ne (Fin.castSucc_ne_last j)]; exact h1.1 j
      have h2 := ih (fun i hi => hQwt i (List.mem_cons_of_mem _ hi)) A U₀ st1
        (sc1 (Fin.last a)) h1.2
      rwa [hsc1_eq] at h2
  refine ⟨outBlock, liftProg P, hlift_pass P, hlift_disj P, hlift_cnt P,
    (MatrixRegProg.cleanlyComputes_iff ..).mpr fun A st₀ => ?_⟩
  have hfin := hsim P hwt A (outMat st₀) st₀ 0 (by simp [muEval_zero])
  have hPev := hclean.evalA_eq (matLinForm A) (Function.update (workVec st₀) (Fin.last a) 0)
  have hpow_eval : Polynomial.aeval (matLinForm A) (Polynomial.X ^ N : Polynomial K) =
      matLinForm A ^ N := by
    simp [map_pow]
  rw [hpow_eval] at hPev
  dsimp only at hfin
  rw [hPev] at hfin
  refine ⟨fun uv => ?_, fun idx hidx => ?_⟩
  · have hout_eq := hfin.2
    simp only [Function.update_self, zero_add] at hout_eq
    rw [muEval_matLinForm_pow hchar A] at hout_eq
    exact congr_fun (congr_fun hout_eq uv.1) uv.2
  · obtain ⟨x, rfl⟩ : ∃ x : AllIdx m a, eAll x = idx := ⟨eAll.symm idx, eAll.apply_symm_apply idx⟩
    cases x with
    | inl uv => exact absurd ⟨uv, rfl⟩ hidx
    | inr w =>
      rcases w with ⟨j, α⟩
      have hj := hfin.1 j
      simp only [Function.update_of_ne (Fin.castSucc_ne_last j)] at hj
      have hco := congrArg (fun q => q.coeff (symToFinsupp α)) hj
      have hcoeff_wv : ∀ (st : Fin s₀ → K),
          (workVec st (Fin.castSucc j)).coeff (symToFinsupp α) =
            st (eAll (Sum.inr ⟨j, α⟩)) := fun st => by
        simp only [workVec, Fin.lastCases_castSucc, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single α]
        · rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]
        · intro β _ hβα
          rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          exact ite_eq_right_of_eq_false _ _ (eq_false (fun h => hβα (symToFinsupp_injective h)))
        · intro h; exact absurd (Finset.mem_univ α) h
      rwa [hcoeff_wv, hcoeff_wv] at hco

/-! ### **Corollary 4.3.2** (`cor:catalytic-matrix-powering`) -/

/-- Strengthened internal version of **Corollary 4.3.2** also recording `InputDisjoint` for
clean recursive composition in **Theorem 5.2**. -/
theorem catalytic_matrix_powering_four_call_aux {K : Type*} [Field K] {r m : ℕ}
    (hr : 2 ≤ r) (hchar : ringChar K = 0 ∨ 2 * r - 1 < ringChar K) :
    let s₀ := m ^ 2 + (m ^ 2 + r - 1).choose (r - 1) - 1
    ∃ (outBlock : Fin m × Fin m ↪ Fin s₀) (P : MatrixRegProg K m s₀),
      P.IsPassive outBlock ∧
      P.InputDisjoint outBlock ∧
      P.inputCount ≤ 4 ∧
      P.CleanlyComputes outBlock (fun A => A ^ (2 * r - 1)) := by
  intro s₀
  by_cases hr2 : r = 2
  · subst hr2
    have hs₀ : s₀ = m ^ 2 + m ^ 2 := by
      dsimp only [s₀]
      have h1 : m ^ 2 + 2 - 1 = m ^ 2 + 1 := by omega
      rw [h1, show 2 - 1 = 1 by rfl, Nat.choose_one_right]
      omega
    let eB : (Fin m × Fin m) ⊕ (Fin m × Fin m) ≃ Fin s₀ :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← sq, hs₀])
    let workBlock : Fin m × Fin m ↪ Fin s₀ :=
      ⟨fun uv => eB (Sum.inl uv), fun _ _ h => Sum.inl.inj (eB.injective h)⟩
    let outBlock : Fin m × Fin m ↪ Fin s₀ :=
      ⟨fun uv => eB (Sum.inr uv), fun _ _ h => Sum.inr.inj (eB.injective h)⟩
    have hdisj : Disjoint (Set.range workBlock) (Set.range outBlock) := by
      rw [Set.disjoint_left]
      rintro _ ⟨uv₁, rfl⟩ ⟨uv₂, heq⟩
      cases eB.injective heq
    refine ⟨outBlock, matFiniteDiffProg workBlock outBlock hdisj 3,
      matFiniteDiffProg_isPassive workBlock outBlock hdisj 3,
      matFiniteDiffProg_inputDisjoint workBlock outBlock hdisj 3,
      by simp [matFiniteDiffProg_inputCount],
      matFiniteDiffProg_clean workBlock outBlock hdisj 3 hchar⟩
  · have ha : 2 ≤ r - 1 := by omega
    have h2r : 2 * (r - 1) + 1 = 2 * r - 1 := by omega
    have hs₀_eq : m ^ 2 + (m ^ 2 + (r - 1)).choose (r - 1) - 1 = s₀ := by
      dsimp only [s₀]
      rw [show m ^ 2 + r - 1 = m ^ 2 + (r - 1) by omega]
    obtain ⟨P, _, hcnt, hwt, hclean⟩ :=
      four_call_field_wtHomog (K := K) (a := r - 1) ha (by rwa [h2r])
    obtain ⟨outBlock, PM, hpass, hdisj, hPM_cnt, hPM_clean⟩ :=
      lift_wtHomog_to_matrix (K := K) (m := m) (a := r - 1) (N := 2 * (r - 1) + 1)
        (by omega) (by rwa [h2r]) hwt hclean
    have hPM_clean' : PM.CleanlyComputes outBlock (fun A => A ^ (2 * r - 1)) := by
      rwa [h2r] at hPM_clean
    have hres : ∃ (outBlock : Fin m × Fin m ↪
          Fin (m ^ 2 + (m ^ 2 + (r - 1)).choose (r - 1) - 1))
        (P : MatrixRegProg K m (m ^ 2 + (m ^ 2 + (r - 1)).choose (r - 1) - 1)),
        P.IsPassive outBlock ∧ P.InputDisjoint outBlock ∧ P.inputCount ≤ 4 ∧
        P.CleanlyComputes outBlock (fun A => A ^ (2 * r - 1)) :=
      ⟨outBlock, PM, hpass, hdisj, by rw [hPM_cnt, hcnt], hPM_clean'⟩
    exact hs₀_eq ▸ hres

/-- **Corollary 4.3.2** (`cor:catalytic-matrix-powering` of `arXiv:2609.18692`):
for every `r ≥ 2`, `m : ℕ`, and field `K` of characteristic `0` or characteristic `> 2 * r - 1`,
there exists a passive matrix register program on `m ^ 2 + (m ^ 2 + r - 1).choose (r - 1) - 1`
scalar registers cleanly computing `A ↦ A ^ (2 * r - 1)` using at most `4` input accesses to `A`. -/
theorem catalytic_matrix_powering_four_call {K : Type*} [Field K] {r m : ℕ}
    (hr : 2 ≤ r) (hchar : ringChar K = 0 ∨ 2 * r - 1 < ringChar K) :
    let s₀ := m ^ 2 + (m ^ 2 + r - 1).choose (r - 1) - 1
    ∃ (outBlock : Fin m × Fin m ↪ Fin s₀) (P : MatrixRegProg K m s₀),
      P.IsPassive outBlock ∧
      P.inputCount ≤ 4 ∧
      P.CleanlyComputes outBlock (fun A => A ^ (2 * r - 1)) := by
  obtain ⟨outBlock, P, hpass, _, hcnt, hclean⟩ :=
    catalytic_matrix_powering_four_call_aux (K := K) (m := m) hr hchar
  exact ⟨outBlock, P, hpass, hcnt, hclean⟩


end Papers.arxiv_2609_18692
