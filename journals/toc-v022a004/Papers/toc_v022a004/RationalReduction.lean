module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev ®, "A Lower Bound for
   Polynomial Calculus with Extension Rule", toc-v022a004, DOI:
   https://doi.org/10.4086/toc.2026.v022a004. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.toc_v022a004.CramerNormalization
public import Papers.toc_v022a004.Defs
public import Papers.toc_v022a004.IntegerLowerBound

import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Rational-to-Integer Translation and Lower Bounds over `ℚ`

This module formalizes Section 3.2 (Theorem 3.4, Theorem 3.5, Claim 3.6), Theorem 1.1, and
Theorem 4.12 of Yaroslav Alekseev, *"A Lower Bound for Polynomial Calculus with Extension Rule"*,
Theory of Computing, Vol. 22, Article 4 (2026), `doi:10.4086/toc.2026.v022a004`.

## Main results

* `Papers.toc_v022a004.claim_3_6_rescale_extensions`: rescaling extension variables
  `y'_j = T_j y_j` so all extension definitions become integer polynomials (Claim 3.6, both with
  and without `√`).
* `Papers.toc_v022a004.theorem_3_4_rat_to_int`: translating an `Ext-PC_ℚ^√` (or `Ext-PC_ℚ`)
  derivation of `R_t ∈ ℚ[x]` from integer axioms `Γ ⊂ ℤ[x]` into an `Ext-PC_ℤ^√` (resp. `Ext-PC_ℤ`)
  derivation of `F * R_t` (Theorem 3.4).
* `Papers.toc_v022a004.theorem_3_5_extPCSqrt_rat_lower_bound`: any `Ext-PC_ℚ^√` refutation of
  `BVP_n` requires line-only bit size `Ω(2^(n/2))` (hence `2^Ω(n)`) (Theorem 1.1 / Theorem 3.5).
* `Papers.toc_v022a004.theorem_3_5_extPCSqrt_rat_fullSize_lower_bound`: any witnessed
  `Ext-PC_ℚ^√` refutation of `BVP_n` requires explicit-scalar bit size `Ω(2^n)` (Theorem 3.5).
* `Papers.toc_v022a004.theorem_4_12_no_sqrt_simulation`: any square-root-free `Ext-PC_ℚ`
  derivation of `BVP_n` from `BVP_n ^ 2` and the Boolean axioms requires size `2^Ω(n)`
  (Theorem 4.12).
-/

public section

namespace Papers.toc_v022a004

open MvPolynomial

/-! ### Pruning unused extensions and rescaling (Claim 3.6) -/

theorem polyDenProd_extAxiom {n m : ℕ} (ext : ExtSystem n m ℚ) (j : Fin m) :
    polyDenProd (extAxiom ext j) = polyDenProd (ext j) := by
  classical
  let q := liftExtPoly j (ext j)
  let m₀ : (Fin n ⊕ Fin m) →₀ ℕ := Finsupp.single (Sum.inr j) 1
  have hinj : Function.Injective (Sum.map (id : Fin n → Fin n) (Fin.castLE j.isLt.le)) := by
    intro a b hab
    cases a <;> cases b <;> simp only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at hab
    · exact congrArg Sum.inl hab
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val hab))
  have hm₀_not : m₀ ∉ q.support := by
    intro hmem
    have hsupp : q.support = (ext j).support.image
        (Finsupp.mapDomain (Sum.map id (Fin.castLE j.isLt.le))) := by
      ext s
      simp only [mem_support_iff, Finset.mem_image]
      constructor
      · intro hs
        by_contra hno
        push Not at hno
        apply hs
        dsimp only [q]
        rw [liftExtPoly_eq_rename]
        conv_lhs => rw [MvPolynomial.as_sum (ext j)]
        rw [map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [rename_monomial, coeff_monomial,
          ite_eq_right_iff.mpr (fun h => absurd h (hno t (mem_support_iff.mp ht)))]
      · rintro ⟨t, ht, rfl⟩
        change (liftExtPoly j (ext j)).coeff _ ≠ 0
        rw [liftExtPoly_eq_rename, coeff_rename_mapDomain _ hinj]
        exact ht
    rw [hsupp, Finset.mem_image] at hmem
    obtain ⟨t, _, ht⟩ := hmem
    have heval := congrArg (fun f : (Fin n ⊕ Fin m) →₀ ℕ => f (Sum.inr j)) ht
    have hnot_range :
        Sum.inr j ∉ Set.range (Sum.map (id : Fin n → Fin n) (Fin.castLE j.isLt.le)) := by
      rintro ⟨a | k, hk⟩
      · simp at hk
      · simp only [Sum.map_inr, Sum.inr.injEq] at hk
        have hlt : k.val < j.val := k.isLt
        have heq : k.val = j.val := congrArg Fin.val hk
        omega
    have h0 : Finsupp.mapDomain (Sum.map id (Fin.castLE j.isLt.le)) t (Sum.inr j) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ hnot_range
    rw [h0] at heval
    simp [m₀] at heval
  have hsupp_eq : (extAxiom ext j).support = insert m₀ q.support := by
    ext s
    rw [extAxiom_eq_sub]
    simp only [mem_support_iff, Finset.mem_insert, coeff_sub, coeff_X]
    by_cases hs : s = m₀
    · subst hs
      have hq0 : q.coeff m₀ = 0 := MvPolynomial.notMem_support_iff.mp hm₀_not
      simp [m₀, q, hq0]
    · have hne : m₀ ≠ s := Ne.symm hs
      simp [m₀, q, hne, hs]
  have hpd_q : polyDenProd q = polyDenProd (ext j) := by
    rw [show q = rename (Sum.map id (Fin.castLE j.isLt.le)) (ext j) from liftExtPoly_eq_rename _ _]
    exact polyDenProd_rename hinj (ext j)
  rw [← hpd_q, polyDenProd_eq, polyDenProd_eq, hsupp_eq, Finset.prod_insert hm₀_not]
  have hc0 : ((extAxiom ext j).coeff m₀).den = 1 := by
    have hq0 : q.coeff m₀ = 0 := MvPolynomial.notMem_support_iff.mp hm₀_not
    rw [extAxiom_eq_sub]
    simp [q, m₀, coeff_X, hq0]
  rw [hc0, one_mul]
  refine Finset.prod_congr rfl fun s hs => ?_
  have hne : m₀ ≠ s := fun h => hm₀_not (h ▸ hs)
  have hc : (extAxiom ext j).coeff s = -q.coeff s := by
    rw [extAxiom_eq_sub]
    simp [q, m₀, coeff_X, hne]
  rw [hc, Rat.den_neg_eq_den]

/-- Replace extension definitions `ext j` whose axiom never occurs in `ls` by `0`. -/
noncomputable def pruneExtSystem {n m : ℕ} (ext : ExtSystem n m ℚ)
    (ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) : ExtSystem n m ℚ := by
  classical
  exact fun j => if extAxiom ext j ∈ ls then ext j else 0

/-- A witnessed derivation from `Γ ∪ extAxioms ext` remains valid after pruning unused extensions,
preserving the exact lines and linear-combination scalars. -/
noncomputable def pruneDerivation {n m : ℕ} {w : Bool} {Γ : List (MvPolynomial (Fin n) ℚ)}
    {ext : ExtSystem n m ℚ} {ls full : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (hsub : ls ⊆ full)
    (d : PCDerivation (Fin n ⊕ Fin m) ℚ w (liftOrig Γ ++ extAxioms ext) ls) :
    { d' : PCDerivation (Fin n ⊕ Fin m) ℚ w
        (liftOrig Γ ++ extAxioms (pruneExtSystem ext full)) ls //
      d'.linScalars = d.linScalars } := by
  induction d with
  | nil => exact ⟨.nil, by simp⟩
  | @cons ls₀ p d₀ s ih =>
    have hsub₀ : ls₀ ⊆ full := fun q hq => hsub (List.mem_cons_of_mem p hq)
    obtain ⟨d₀', hsc₀⟩ := ih hsub₀
    cases s with
    | mem _ hp =>
      have hp' : p ∈ liftOrig Γ ++ extAxioms (pruneExtSystem ext full) := by
        rcases List.mem_append.mp hp with hp | hp
        · exact List.mem_append_left _ hp
        · rcases mem_extAxioms.mp hp with ⟨j, rfl⟩
          have hjmem : extAxiom ext j ∈ full := hsub List.mem_cons_self
          have heq : extAxiom (pruneExtSystem ext full) j = extAxiom ext j := by
            classical
            rw [extAxiom_eq_sub, extAxiom_eq_sub]
            simp [pruneExtSystem, hjmem]
          exact List.mem_append_right _ (heq ▸ extAxiom_mem_extAxioms _ j)
      exact ⟨d₀'.cons (.mem p hp'), by simp [hsc₀]⟩
    | linear a b p₁ p₂ hp₁ hp₂ =>
      exact ⟨d₀'.cons (.linear a b p₁ p₂ hp₁ hp₂), by simp [hsc₀]⟩
    | mulVar v p₁ hp₁ =>
      exact ⟨d₀'.cons (.mulVar v p₁ hp₁), by simp [hsc₀]⟩
    | sqrt p₁ _ hp₁ hsq hw =>
      exact ⟨d₀'.cons (.sqrt p₁ p hp₁ hsq hw), by simp [hsc₀]⟩

/-- Scaling homomorphism `y_j ↦ (T j)⁻¹ * y_j` on `ℚ[Fin n ⊕ Fin k]`. -/
noncomputable def scaleDown {n k : ℕ} (T : Fin k → ℕ) :
    MvPolynomial (Fin n ⊕ Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin n ⊕ Fin k) ℚ :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (fun j => C ((T j : ℚ)⁻¹) * X (Sum.inr j)))

theorem scaleDown_X_inl {n k : ℕ} (T : Fin k → ℕ) (i : Fin n) :
    scaleDown T (X (Sum.inl i)) = X (Sum.inl i) := by
  simp [scaleDown]

theorem scaleDown_X_inr {n k : ℕ} (T : Fin k → ℕ) (j : Fin k) :
    scaleDown (n := n) T (X (Sum.inr j)) = C ((T j : ℚ)⁻¹) * X (Sum.inr j) := by
  simp [scaleDown]

theorem scaleDown_rename_inl {n k : ℕ} (T : Fin k → ℕ) (p : MvPolynomial (Fin n) ℚ) :
    scaleDown T (rename Sum.inl p) = rename Sum.inl p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleDown]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih => simp [map_mul, ih, scaleDown_X_inl]

theorem scaleDown_monomial {n k : ℕ} (T : Fin k → ℕ) (s : (Fin n ⊕ Fin k) →₀ ℕ) (r : ℚ) :
    scaleDown T (monomial s r) =
      monomial s (r * ∏ j : Fin k, ((T j : ℚ)⁻¹) ^ (s (Sum.inr j))) := by
  have hX : ∀ v : Fin n ⊕ Fin k,
      scaleDown T (X v) = C (Sum.elim (fun _ => (1 : ℚ)) (fun j => (T j : ℚ)⁻¹) v) * X v := by
    rintro (i | j)
    · simp [scaleDown_X_inl]
    · simp [scaleDown_X_inr]
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, Finsupp.prod, map_prod]
  have hprod :
      ∏ v ∈ s.support, scaleDown T (X v ^ s v) =
        C (∏ v ∈ s.support, (Sum.elim (fun _ => (1 : ℚ)) (fun j => (T j : ℚ)⁻¹) v) ^ s v) *
          ∏ v ∈ s.support, X v ^ s v := by
    simp_rw [map_pow, hX, mul_pow, ← map_pow, Finset.prod_mul_distrib, map_prod]
  rw [hprod, ← mul_assoc, ← map_mul, monomial_eq, Finsupp.prod]
  congr 1
  congr 1
  congr 1
  have hsplit :
      ∏ v ∈ s.support, (Sum.elim (fun _ => (1 : ℚ)) (fun j => (T j : ℚ)⁻¹) v) ^ s v =
        ∏ v : Fin n ⊕ Fin k, (Sum.elim (fun _ => (1 : ℚ)) (fun j => (T j : ℚ)⁻¹) v) ^ s v := by
    refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
    have hv0 : s v = 0 := Finsupp.notMem_support_iff.mp hv
    simp [hv0]
  rw [hsplit, Fintype.prod_sum_type]
  simp

theorem coeff_scaleDown {n k : ℕ} (T : Fin k → ℕ) (p : MvPolynomial (Fin n ⊕ Fin k) ℚ)
    (s : (Fin n ⊕ Fin k) →₀ ℕ) :
    (scaleDown T p).coeff s = p.coeff s * ∏ j : Fin k, ((T j : ℚ)⁻¹) ^ (s (Sum.inr j)) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, coeff_sum]
  by_cases hs : s ∈ p.support
  · rw [Finset.sum_eq_single s]
    · simp [scaleDown_monomial, coeff_monomial]
    · intro t _ hts
      rw [scaleDown_monomial, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hts)]
    · intro hnot; exact absurd hs hnot
  · have h0 : p.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hts : t ≠ s := fun h => hs (h ▸ ht)
    rw [scaleDown_monomial, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hts)]

/-- Multiplying `scaleDown T p` by `polyDenProd p * ∏ j, (T j) ^ (p.degreeOf (inr j))` clears all
denominators and produces an integer polynomial. -/
theorem isIntPoly_scaleDown_clear {n k : ℕ} (T : Fin k → ℕ) (hTpos : ∀ j, 0 < T j)
    (p : MvPolynomial (Fin n ⊕ Fin k) ℚ) :
    IsIntPoly (C ((polyDenProd p * ∏ j : Fin k, T j ^ p.degreeOf (Sum.inr j) : ℕ) : ℚ) *
      scaleDown T p) := by
  rw [isIntPoly_iff_forall_den_eq_one]
  intro s
  rw [coeff_C_mul, coeff_scaleDown]
  by_cases hs : s ∈ p.support
  · have hdvd1 : (p.coeff s).den ∣ polyDenProd p := by
      rw [polyDenProd_eq]; exact Finset.dvd_prod_of_mem _ hs
    obtain ⟨q₁, hq₁⟩ := hdvd1
    have hdeg : ∀ j : Fin k, s (Sum.inr j) ≤ p.degreeOf (Sum.inr j) := fun j => by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : (Fin n ⊕ Fin k) →₀ ℕ => m (Sum.inr j)) hs
    have hprod_eq :
        ((∏ j : Fin k, T j ^ p.degreeOf (Sum.inr j) : ℕ) : ℚ) *
          (∏ j : Fin k, ((T j : ℚ)⁻¹) ^ (s (Sum.inr j))) =
        ((∏ j : Fin k, T j ^ (p.degreeOf (Sum.inr j) - s (Sum.inr j)) : ℕ) : ℚ) := by
      push_cast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hTj : (T j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hTpos j).ne'
      have hle := hdeg j
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hTj), ← pow_add,
        Nat.sub_add_cancel hle]
    have hval :
        ((polyDenProd p * ∏ j : Fin k, T j ^ p.degreeOf (Sum.inr j) : ℕ) : ℚ) *
          (p.coeff s * ∏ j : Fin k, ((T j : ℚ)⁻¹) ^ (s (Sum.inr j))) =
        (((q₁ : ℤ) * (p.coeff s).num *
          ((∏ j : Fin k, T j ^ (p.degreeOf (Sum.inr j) - s (Sum.inr j)) : ℕ) : ℤ) : ℤ) : ℚ) := by
      have hden_ne : ((p.coeff s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff s).den_pos.ne'
      have hc_mul : ((p.coeff s).den : ℚ) * p.coeff s = ((p.coeff s).num : ℚ) := by
        conv_lhs => arg 2; rw [← Rat.num_div_den (p.coeff s)]
        exact mul_div_cancel₀ _ hden_ne
      calc ((polyDenProd p * ∏ j : Fin k, T j ^ p.degreeOf (Sum.inr j) : ℕ) : ℚ) *
              (p.coeff s * ∏ j : Fin k, ((T j : ℚ)⁻¹) ^ (s (Sum.inr j)))
          = ((polyDenProd p : ℚ) * p.coeff s) *
              (((∏ j : Fin k, T j ^ p.degreeOf (Sum.inr j) : ℕ) : ℚ) *
                (∏ j : Fin k, ((T j : ℚ)⁻¹) ^ (s (Sum.inr j)))) := by push_cast; ring
        _ = ((q₁ : ℚ) * ((p.coeff s).num : ℚ)) *
              ((∏ j : Fin k, T j ^ (p.degreeOf (Sum.inr j) - s (Sum.inr j)) : ℕ) : ℚ) := by
              rw [hprod_eq, hq₁, Nat.cast_mul, ← hc_mul]; ring
        _ = _ := by push_cast; ring
    rw [hval]
    exact Rat.den_intCast _
  · have h0 : p.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
    simp [h0]

/-- Recursive definition of the extension rescaling factors `T_0, ..., T_{k-1}` (Theorem 3.4). -/
noncomputable def scaleTAux {n m : ℕ} (ext : ExtSystem n m ℚ) :
    (k : ℕ) → (hk : k ≤ m) → Fin k → ℕ
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i =>
    if h : i.val < k then
      scaleTAux ext k (Nat.le_of_succ_le hk) ⟨i.val, h⟩
    else
      polyDenProd (ext ⟨k, hk⟩) *
        ∏ r : Fin k, (scaleTAux ext k (Nat.le_of_succ_le hk) r) ^
          ((ext ⟨k, hk⟩).degreeOf (Sum.inr r))

theorem scaleTAux_of_lt {n m : ℕ} (ext : ExtSystem n m ℚ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) (i : Fin k₁) :
    scaleTAux ext k₂ hk₂ (Fin.castLE hk₁ i) = scaleTAux ext k₁ (hk₁.trans hk₂) i := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := Nat.le_zero.mp hk₁
    subst this; exact Fin.elim0 i
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk₁ with rfl | hlt
    · rfl
    · have hk₁' : k₁ ≤ k := Nat.le_of_lt_succ hlt
      have hilt : i.val < k := lt_of_lt_of_le i.isLt hk₁'
      simp only [scaleTAux, Fin.val_castLE, hilt, ↓reduceDIte]
      exact ih hk₁' (Nat.le_of_succ_le hk₂)

/-- The scaling factor vector `T : Fin m → ℕ` for an extension system `ext`. -/
noncomputable def scaleT {n m : ℕ} (ext : ExtSystem n m ℚ) : Fin m → ℕ :=
  scaleTAux ext m le_rfl

theorem scaleTAux_pos {n m : ℕ} (ext : ExtSystem n m ℚ) :
    ∀ (k : ℕ) (hk : k ≤ m) (i : Fin k), 0 < scaleTAux ext k hk i := by
  intro k
  induction k with
  | zero => intro _ i; exact Fin.elim0 i
  | succ k ih =>
    intro hk i
    simp only [scaleTAux]
    split_ifs with h
    · exact ih (Nat.le_of_succ_le hk) ⟨i.val, h⟩
    · exact Nat.mul_pos (polyDenProd_pos _)
        (Finset.prod_pos fun r _ => pow_pos (ih (Nat.le_of_succ_le hk) r) _)

theorem scaleT_pos {n m : ℕ} (ext : ExtSystem n m ℚ) (j : Fin m) : 0 < scaleT ext j :=
  scaleTAux_pos ext m le_rfl j

theorem scaleT_eq {n m : ℕ} (ext : ExtSystem n m ℚ) (j : Fin m) :
    scaleT ext j =
      polyDenProd (ext j) *
        ∏ r : Fin j.val,
          (scaleT ext (Fin.castLE j.isLt.le r)) ^ ((ext j).degreeOf (Sum.inr r)) := by
  have h1 := scaleTAux_of_lt ext (Nat.succ_le_of_lt j.isLt) le_rfl ⟨j.val, Nat.lt_succ_self _⟩
  change scaleTAux ext m le_rfl (Fin.castLE (Nat.succ_le_of_lt j.isLt)
    ⟨j.val, Nat.lt_succ_self _⟩) = _
  rw [h1]
  simp only [scaleTAux, lt_self_iff_false, ↓reduceDIte]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 1
  exact (scaleTAux_of_lt ext j.isLt.le le_rfl r).symm

theorem scaleT_mem_submonoid {n m : ℕ} (ext : ExtSystem n m ℚ) (M : Submonoid ℕ)
    (hM : ∀ j : Fin m, polyDenProd (ext j) ∈ M) : ∀ j : Fin m, scaleT ext j ∈ M := by
  have haux : ∀ (k : ℕ) (hk : k ≤ m) (i : Fin k), scaleTAux ext k hk i ∈ M := by
    intro k
    induction k with
    | zero => intro _ i; exact Fin.elim0 i
    | succ k ih =>
      intro hk i
      simp only [scaleTAux]
      split_ifs with h
      · exact ih (Nat.le_of_succ_le hk) ⟨i.val, h⟩
      · exact M.mul_mem (hM ⟨k, hk⟩)
          (M.prod_mem fun r _ => M.pow_mem (ih (Nat.le_of_succ_le hk) r) _)
  exact haux m le_rfl

/-- Construct the rescaled integer extension system `ext' : ExtSystem n m ℤ` satisfying
`(liftExtPoly j (ext' j)).map (Int.castRingHom ℚ) =
  C (T j) * scaleDown T (liftExtPoly j (ext j))`. -/
theorem exists_rescaled_int_extSystem {n m : ℕ} (ext : ExtSystem n m ℚ) :
    ∃ ext' : ExtSystem n m ℤ, ∀ j : Fin m,
      (liftExtPoly j (ext' j)).map (Int.castRingHom ℚ) =
        C (scaleT ext j : ℚ) * scaleDown (scaleT ext) (liftExtPoly j (ext j)) := by
  have hspec : ∀ j : Fin m, ∃ z : MvPolynomial (Fin n ⊕ Fin j.val) ℤ,
      z.map (Int.castRingHom ℚ) =
        C (scaleT ext j : ℚ) *
          scaleDown (fun r : Fin j.val => scaleT ext (Fin.castLE j.isLt.le r)) (ext j) := by
    intro j
    rw [scaleT_eq ext j]
    exact isIntPoly_iff.mp (isIntPoly_scaleDown_clear _ (fun r => scaleT_pos ext _) (ext j))
  choose ext' hext' using hspec
  refine ⟨ext', fun j => ?_⟩
  have hcomm : ∀ (p : MvPolynomial (Fin n ⊕ Fin j.val) ℚ),
      rename (Sum.map id (Fin.castLE j.isLt.le))
        (scaleDown (fun r : Fin j.val => scaleT ext (Fin.castLE j.isLt.le r)) p) =
      scaleDown (scaleT ext) (rename (Sum.map id (Fin.castLE j.isLt.le)) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [scaleDown]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p v ih =>
      rw [map_mul, map_mul, map_mul, map_mul, ih]
      congr 1
      cases v with
      | inl i => simp [scaleDown_X_inl]
      | inr r => simp [scaleDown_X_inr]
  calc (liftExtPoly j (ext' j)).map (Int.castRingHom ℚ)
      = rename (Sum.map id (Fin.castLE j.isLt.le)) ((ext' j).map (Int.castRingHom ℚ)) := by
          rw [liftExtPoly_eq_rename]
          exact MvPolynomial.map_rename _ _ _
    _ = rename (Sum.map id (Fin.castLE j.isLt.le))
          (C (scaleT ext j : ℚ) *
            scaleDown (fun r : Fin j.val => scaleT ext (Fin.castLE j.isLt.le r)) (ext j)) := by
          rw [hext' j]
    _ = C (scaleT ext j : ℚ) * scaleDown (scaleT ext) (liftExtPoly j (ext j)) := by
          rw [map_mul, rename_C, hcomm, liftExtPoly_eq_rename]

private def consStepEq {V R : Type*} [CommRing R] {w : Bool}
    {Γ ls : List (MvPolynomial V R)} {p q : MvPolynomial V R}
    (d : PCDerivation V R w Γ ls) (h : p = q) (s : PCStep V R w Γ ls q) :
    PCDerivation V R w Γ (p :: ls) :=
  d.cons (h.symm ▸ s)

private theorem linScalars_consStepEq {V R : Type*} [CommRing R] {w : Bool}
    {Γ ls : List (MvPolynomial V R)} {p q : MvPolynomial V R}
    (d : PCDerivation V R w Γ ls) (h : p = q) (s : PCStep V R w Γ ls q) :
    (consStepEq d h s).linScalars = (d.cons s).linScalars := by
  subst h; rfl

private theorem linScalars_cast_ax {V R : Type*} [CommRing R] {w : Bool}
    {Γ₁ Γ₂ ls : List (MvPolynomial V R)} (h : Γ₁ = Γ₂) (d : PCDerivation V R w Γ₁ ls) :
    (h ▸ d).linScalars = d.linScalars := by
  subst h; rfl

/-- **Claim 3.6.** Rescaling an `Ext-PC_ℚ^√` (or `Ext-PC_ℚ`) derivation `d` from `Γ ⊂ ℤ[x]` with
extension system `ext` yields a derivation `d'` from `Γ` with integer extensions `ext'` such that:
- every original line `p` appears as `scaleDown T p`,
- every line of `d'` has the form `scaleDown T p` or `C (T j) * scaleDown T p`,
- every linear-combination scalar in `d'` is `0`, `(T j)⁻¹`, or an original scalar in `d`. -/
theorem claim_3_6_rescale_extensions {n m : ℕ} {w : Bool}
    {Γ : List (MvPolynomial (Fin n) ℤ)} {ext : ExtSystem n m ℚ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (d : PCDerivation (Fin n ⊕ Fin m) ℚ w
      (liftOrig (Γ.map (MvPolynomial.map (Int.castRingHom ℚ))) ++ extAxioms ext) ls) :
    ∃ (ext' : ExtSystem n m ℤ) (ls' : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (d' : PCDerivation (Fin n ⊕ Fin m) ℚ w
        (liftOrig (Γ.map (MvPolynomial.map (Int.castRingHom ℚ))) ++
          (extAxioms ext').map (MvPolynomial.map (Int.castRingHom ℚ))) ls'),
      (∀ p ∈ ls, scaleDown (scaleT ext) p ∈ ls') ∧
      (∀ q ∈ ls', ∃ p ∈ ls, q = scaleDown (scaleT ext) p ∨
        ∃ j : Fin m, q = C (scaleT ext j : ℚ) * scaleDown (scaleT ext) p) ∧
      (∀ a ∈ d'.linScalars, a = 0 ∨ (∃ j : Fin m, a = (scaleT ext j : ℚ)⁻¹) ∨
        a ∈ d.linScalars) ∧
      (∀ j : Fin m, (liftExtPoly j (ext' j)).map (Int.castRingHom ℚ) =
        C (scaleT ext j : ℚ) * scaleDown (scaleT ext) (liftExtPoly j (ext j))) := by
  obtain ⟨ext', hext'⟩ := exists_rescaled_int_extSystem ext
  let T := scaleT ext
  let Γ' : List (MvPolynomial (Fin n ⊕ Fin m) ℚ) :=
    liftOrig (Γ.map (MvPolynomial.map (Int.castRingHom ℚ))) ++
      (extAxioms ext').map (MvPolynomial.map (Int.castRingHom ℚ))
  suffices hmain :
      ∃ (ls' : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
        (d' : PCDerivation (Fin n ⊕ Fin m) ℚ w Γ' ls'),
        (∀ p ∈ ls, scaleDown T p ∈ ls') ∧
        (∀ q ∈ ls', ∃ p ∈ ls, q = scaleDown T p ∨ ∃ j : Fin m, q = C (T j : ℚ) * scaleDown T p) ∧
        (∀ a ∈ d'.linScalars, a = 0 ∨ (∃ j : Fin m, a = (T j : ℚ)⁻¹) ∨ a ∈ d.linScalars) by
    obtain ⟨ls', d', h1, h2, h3⟩ := hmain
    exact ⟨ext', ls', d', h1, h2, h3, hext'⟩
  induction d with
  | nil =>
    exact ⟨[], .nil, by simp, by simp, by simp⟩
  | @cons ls₀ p d₀ s ih =>
    obtain ⟨ls', d', hmem, hform, hsc⟩ := ih
    cases s with
    | mem _ hp =>
      rcases List.mem_append.mp hp with hp | hp
      · rcases mem_liftOrig.mp hp with ⟨f, hf, rfl⟩
        have hsd : scaleDown T (rename Sum.inl f) = rename Sum.inl f := scaleDown_rename_inl T f
        have hax : scaleDown T (rename Sum.inl f) ∈ Γ' := by
          rw [hsd]
          exact List.mem_append_left _ (rename_inl_mem_liftOrig hf)
        refine ⟨scaleDown T (rename Sum.inl f) :: ls', d'.cons (.mem _ hax), ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem q hq)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨rename Sum.inl f, List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨r, hr, hrf⟩ := hform q hq
            exact ⟨r, List.mem_cons_of_mem _ hr, hrf⟩
        · simpa using hsc
      · rcases mem_extAxioms.mp hp with ⟨j, rfl⟩
        have hTj_ne : (T j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (scaleT_pos ext j).ne'
        let ax' : MvPolynomial (Fin n ⊕ Fin m) ℚ := (extAxiom ext' j).map (Int.castRingHom ℚ)
        have hax'_mem : ax' ∈ Γ' :=
          List.mem_append_right _ (List.mem_map_of_mem (extAxiom_mem_extAxioms ext' j))
        have hax'_eq : ax' = C (T j : ℚ) * scaleDown T (extAxiom ext j) := by
          simp only [ax', extAxiom_eq_sub, map_sub, map_X, hext' j, scaleDown_X_inr]
          rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hTj_ne, map_one, one_mul]
        have hsd_eq : scaleDown T (extAxiom ext j) = C ((T j : ℚ)⁻¹) * ax' + C 0 * ax' := by
          rw [hax'_eq, map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hTj_ne, map_one, one_mul]
        let d₁ := d'.cons (.mem ax' hax'_mem)
        let d₂ := consStepEq d₁ hsd_eq
          (.linear (T j : ℚ)⁻¹ 0 ax' ax' List.mem_cons_self List.mem_cons_self)
        refine ⟨scaleDown T (extAxiom ext j) :: ax' :: ls', d₂, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem q hq))
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨extAxiom ext j, List.mem_cons_self, Or.inl rfl⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨extAxiom ext j, List.mem_cons_self, Or.inr ⟨j, hax'_eq⟩⟩
            · obtain ⟨r, hr, hrf⟩ := hform q hq
              exact ⟨r, List.mem_cons_of_mem _ hr, hrf⟩
        · intro a ha
          have hd₂sc : d₂.linScalars = (T j : ℚ)⁻¹ :: 0 :: d'.linScalars := by
            simp only [d₂, linScalars_consStepEq, d₁, PCDerivation.linScalars_cons_linear,
              PCDerivation.linScalars_cons_mem]
          rw [hd₂sc] at ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inr (Or.inl ⟨j, rfl⟩)
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact Or.inl rfl
            · simpa using hsc a ha
    | linear a b p₁ p₂ hp₁ hp₂ =>
      have hsd : scaleDown T (C a * p₁ + C b * p₂) =
          C a * scaleDown T p₁ + C b * scaleDown T p₂ := by
        simp [map_add, map_mul, scaleDown]
      let d₁ := consStepEq d' hsd
        (.linear a b (scaleDown T p₁) (scaleDown T p₂) (hmem p₁ hp₁) (hmem p₂ hp₂))
      refine ⟨scaleDown T (C a * p₁ + C b * p₂) :: ls', d₁, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem q hq)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨C a * p₁ + C b * p₂, List.mem_cons_self, Or.inl rfl⟩
        · obtain ⟨r, hr, hrf⟩ := hform q hq
          exact ⟨r, List.mem_cons_of_mem _ hr, hrf⟩
      · intro c hc
        have hsc' : d₁.linScalars = a :: b :: d'.linScalars := by
          simp only [d₁, linScalars_consStepEq, PCDerivation.linScalars_cons_linear]
        rw [hsc'] at hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr (Or.inr (by simp))
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact Or.inr (Or.inr (by simp))
          · rcases hsc c hc with h0 | hj | hd0
            · exact Or.inl h0
            · exact Or.inr (Or.inl hj)
            · exact Or.inr (Or.inr (by simp [hd0]))
    | mulVar v p₁ hp₁ =>
      cases v with
      | inl i =>
        have hsd : scaleDown T (X (Sum.inl i) * p₁) = X (Sum.inl i) * scaleDown T p₁ := by
          rw [map_mul, scaleDown_X_inl]
        let d₁ := consStepEq d' hsd (.mulVar (Sum.inl i) (scaleDown T p₁) (hmem p₁ hp₁))
        refine ⟨scaleDown T (X (Sum.inl i) * p₁) :: ls', d₁, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem q hq)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨X (Sum.inl i) * p₁, List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨r, hr, hrf⟩ := hform q hq
            exact ⟨r, List.mem_cons_of_mem _ hr, hrf⟩
        · intro c hc
          have hsc' : d₁.linScalars = d'.linScalars := by
            simp only [d₁, linScalars_consStepEq, PCDerivation.linScalars_cons_mulVar]
          rw [hsc'] at hc
          simpa using hsc c hc
      | inr j =>
        have hTj_ne : (T j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (scaleT_pos ext j).ne'
        let mid := X (Sum.inr j) * scaleDown T p₁
        have hmid_eq : mid = C (T j : ℚ) * scaleDown T (X (Sum.inr j) * p₁) := by
          simp only [mid, map_mul, scaleDown_X_inr]
          rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hTj_ne, map_one, one_mul]
        have hsd_eq : scaleDown T (X (Sum.inr j) * p₁) = C ((T j : ℚ)⁻¹) * mid + C 0 * mid := by
          rw [hmid_eq, map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hTj_ne, map_one, one_mul]
        let d₁ := d'.cons (.mulVar (Sum.inr j) (scaleDown T p₁) (hmem p₁ hp₁))
        let d₂ := consStepEq d₁ hsd_eq
          (.linear (T j : ℚ)⁻¹ 0 mid mid List.mem_cons_self List.mem_cons_self)
        refine ⟨scaleDown T (X (Sum.inr j) * p₁) :: mid :: ls', d₂, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem q hq))
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨X (Sum.inr j) * p₁, List.mem_cons_self, Or.inl rfl⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨X (Sum.inr j) * p₁, List.mem_cons_self, Or.inr ⟨j, hmid_eq⟩⟩
            · obtain ⟨r, hr, hrf⟩ := hform q hq
              exact ⟨r, List.mem_cons_of_mem _ hr, hrf⟩
        · intro c hc
          have hd₂sc : d₂.linScalars = (T j : ℚ)⁻¹ :: 0 :: d'.linScalars := by
            simp only [d₂, linScalars_consStepEq, d₁, PCDerivation.linScalars_cons_linear,
              PCDerivation.linScalars_cons_mulVar]
          rw [hd₂sc] at hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact Or.inr (Or.inl ⟨j, rfl⟩)
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact Or.inl rfl
            · simpa using hsc c hc
    | sqrt p₁ _ hp₁ hsq hw =>
      have hsq' : (scaleDown T p) ^ 2 = scaleDown T p₁ := by
        rw [← map_pow, hsq]
      refine ⟨scaleDown T p :: ls', d'.cons (.sqrt (scaleDown T p₁) (scaleDown T p)
          (hmem p₁ hp₁) hsq' hw), ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem q hq)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨p, List.mem_cons_self, Or.inl rfl⟩
        · obtain ⟨r, hr, hrf⟩ := hform q hq
          exact ⟨r, List.mem_cons_of_mem _ hr, hrf⟩
      · simpa using hsc

/-! ### Theorem 3.4: Translating `Ext-PC_ℚ^√` (and `Ext-PC_ℚ`) to `Ext-PC_ℤ^√` (resp. `Ext-PC_ℤ`) -/

/-- Every element of the submonoid generated by a finite list `gs` is a product of powers of
elements of `gs`. -/
theorem mem_submonoid_closure_list_iff {gs : List ℕ} {F : ℕ} :
    F ∈ Submonoid.closure {g | g ∈ gs} ↔
      ∃ e : Fin gs.length → ℕ, F = ∏ i : Fin gs.length, gs[i] ^ e i := by
  constructor
  · intro hF
    induction hF using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      refine ⟨fun j => if j = ⟨i, hi⟩ then 1 else 0, ?_⟩
      rw [Finset.prod_eq_single ⟨i, hi⟩]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    | one => exact ⟨fun _ => 0, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨ex, rfl⟩ := ihx
      obtain ⟨ey, rfl⟩ := ihy
      refine ⟨fun i => ex i + ey i, ?_⟩
      simp_rw [pow_add, Finset.prod_mul_distrib]
  · rintro ⟨e, rfl⟩
    exact Submonoid.prod_mem _ fun i _ =>
      Submonoid.pow_mem _ (Submonoid.subset_closure (List.getElem_mem i.isLt)) _

/-- Every prime dividing a product of powers from `gs` divides `gs.prod`. -/
theorem prime_dvd_list_prod_of_mem_closure {gs : List ℕ} {F p : ℕ} (hp : p.Prime)
    (hF : F ∈ Submonoid.closure {g | g ∈ gs}) (hdvd : p ∣ F) :
    p ∣ gs.prod := by
  induction hF using Submonoid.closure_induction with
  | mem x hx => exact hdvd.trans (List.dvd_prod hx)
  | one => exact absurd hdvd hp.not_dvd_one
  | mul x y _ _ ihx ihy =>
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ihx h
    · exact ihy h

private theorem rat_inv_natCast_den {k : ℕ} (hk : 0 < k) : ((k : ℚ)⁻¹).den = k := by
  have h1 : (k : ℚ)⁻¹ = ((1 : ℤ) : ℚ) / ((k : ℤ) : ℚ) := by simp
  have hle := (rat_num_den_le_of_eq_div (Int.natCast_ne_zero.mpr hk.ne') h1).2
  have hdvd : k ∣ ((k : ℚ)⁻¹).den := by
    have hmul : (k : ℚ)⁻¹ * (k : ℚ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')
    have hmul2 : (((k : ℚ)⁻¹).num : ℚ) * (k : ℚ) = (((k : ℚ)⁻¹).den : ℚ) := by
      have hdne : (((k : ℚ)⁻¹).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((k : ℚ)⁻¹).den_pos.ne'
      have hdiv : (((k : ℚ)⁻¹).num : ℚ) / (((k : ℚ)⁻¹).den : ℚ) * (k : ℚ) = 1 := by
        rwa [Rat.num_div_den]
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hdne] at hdiv
      exact hdiv
    have hZ : ((k : ℚ)⁻¹).num * (k : ℤ) = (((k : ℚ)⁻¹).den : ℤ) := by exact_mod_cast hmul2
    have hN := congrArg Int.natAbs hZ
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hN
    exact ⟨((k : ℚ)⁻¹).num.natAbs, by linarith⟩
  exact le_antisymm (by simpa using hle) (Nat.le_of_dvd ((k : ℚ)⁻¹).den_pos hdvd)

/-- **Theorem 3.4.** Given a witnessed `Ext-PC_ℚ^√` (`w = true`) or `Ext-PC_ℚ` (`w = false`)
derivation `d` from integer axioms `Γ ⊂ ℤ[x]` whose target `rename Sum.inl R_t` does not depend on
extension variables, there exists an `Ext-PC_ℤ^√` (resp. `Ext-PC_ℤ`) derivation from `Γ` deriving
`F * R_t`, where `F > 0` is a product of powers of line denominator products
`L_i = polyDenProd R_i` and linear-combination denominators `δ_j = a.den`. -/
theorem theorem_3_4_rat_to_int {n m : ℕ} {w : Bool}
    {Γ : List (MvPolynomial (Fin n) ℤ)} {ext : ExtSystem n m ℚ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (d : PCDerivation (Fin n ⊕ Fin m) ℚ w
      (liftOrig (Γ.map (MvPolynomial.map (Int.castRingHom ℚ))) ++ extAxioms ext) ls)
    {R_t : MvPolynomial (Fin n) ℚ} (ht : rename Sum.inl R_t ∈ ls) :
    ∃ (ext' : ExtSystem n m ℤ) (ls'' : List (MvPolynomial (Fin n ⊕ Fin m) ℤ))
      (c_sc : Fin d.linScalars.length → ℕ) (c_ln : Fin ls.length → ℕ)
      (z : MvPolynomial (Fin n ⊕ Fin m) ℤ),
      IsExtPCDerivation w Γ ext' ls'' ∧ z ∈ ls'' ∧
      z.map (Int.castRingHom ℚ) =
        C (((∏ i : Fin d.linScalars.length, d.linScalars[i].den ^ c_sc i) *
          (∏ j : Fin ls.length, polyDenProd ls[j] ^ c_ln j) : ℕ) : ℚ) *
          rename Sum.inl R_t := by
  let gs : List ℕ := d.linScalars.map Rat.den ++ ls.map polyDenProd
  let M : Submonoid ℕ := Submonoid.closure {g | g ∈ gs}
  let ext_p := pruneExtSystem ext ls
  obtain ⟨d_p, hsc_p⟩ := pruneDerivation (List.Subset.refl ls) d
  have hden_p : ∀ j : Fin m, polyDenProd (ext_p j) ∈ M := by
    intro j
    classical
    change polyDenProd (if extAxiom ext j ∈ ls then ext j else 0) ∈ M
    split_ifs with hmem
    · rw [← polyDenProd_extAxiom ext j]
      exact Submonoid.subset_closure (List.mem_append_right _ (List.mem_map_of_mem hmem))
    · rw [polyDenProd_zero]; exact M.one_mem
  obtain ⟨ext', ls', d', hmem', hform', hsc', _⟩ := claim_3_6_rescale_extensions d_p
  let T := scaleT ext_p
  have hT_mem : ∀ j : Fin m, T j ∈ M := scaleT_mem_submonoid ext_p M hden_p
  have hsc'_den : ∀ a ∈ d'.linScalars, a.den ∈ M := by
    intro a ha
    rcases hsc' a ha with rfl | ⟨j, rfl⟩ | ha₀
    · simp
    · rw [rat_inv_natCast_den (scaleT_pos ext_p j)]; exact hT_mem j
    · rw [hsc_p] at ha₀
      exact Submonoid.subset_closure (List.mem_append_left _ (List.mem_map_of_mem ha₀))
  have hclear : ∀ (ls₁ : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (d₁ : PCDerivation (Fin n ⊕ Fin m) ℚ w
        (liftOrig (Γ.map (MvPolynomial.map (Int.castRingHom ℚ))) ++
          (extAxioms ext').map (MvPolynomial.map (Int.castRingHom ℚ))) ls₁),
      (∀ q ∈ ls₁, ∃ p ∈ ls, q = scaleDown T p ∨ ∃ j : Fin m, q = C (T j : ℚ) * scaleDown T p) →
      (∀ a ∈ d₁.linScalars, a.den ∈ M) →
      ∃ ls'' : List (MvPolynomial (Fin n ⊕ Fin m) ℤ),
        IsExtPCDerivation w Γ ext' ls'' ∧
        ∀ q ∈ ls₁, ∃ F : ℕ, 0 < F ∧ F ∈ M ∧ ∃ z ∈ ls'',
          z.map (Int.castRingHom ℚ) = C (F : ℚ) * q := by
    intro ls₁ d₁
    induction d₁ with
    | nil =>
      intro _ _
      exact ⟨[], isExtPCDerivation_iff.mpr .nil, by simp⟩
    | @cons ls₀ q d₀ s ih =>
      intro hform₁ hsc₁
      have hform₀ : ∀ r ∈ ls₀, ∃ p ∈ ls, r = scaleDown T p ∨
          ∃ j : Fin m, r = C (T j : ℚ) * scaleDown T p :=
        fun r hr => hform₁ r (List.mem_cons_of_mem _ hr)
      cases s with
      | mem _ hq =>
        obtain ⟨ls'', hderiv'', hrep''⟩ := ih hform₀ (by simpa using hsc₁)
        have hq_int : ∃ z ∈ liftOrig Γ ++ extAxioms ext', z.map (Int.castRingHom ℚ) = q := by
          rcases List.mem_append.mp hq with hq | hq
          · rcases mem_liftOrig.mp hq with ⟨f, hf, rfl⟩
            rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
            refine ⟨rename Sum.inl g, List.mem_append_left _ (rename_inl_mem_liftOrig hg), ?_⟩
            exact MvPolynomial.map_rename _ _ _
          · rcases List.mem_map.mp hq with ⟨z, hz, rfl⟩
            exact ⟨z, List.mem_append_right _ hz, rfl⟩
        obtain ⟨z, hz_ax, hz_eq⟩ := hq_int
        refine ⟨z :: ls'',
          isExtPCDerivation_iff.mpr ((isExtPCDerivation_iff.mp hderiv'').mem hz_ax), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨1, Nat.one_pos, M.one_mem, z, List.mem_cons_self, by simp [hz_eq]⟩
        · obtain ⟨F, hFp, hFM, w₀, hw₀, hweq⟩ := hrep'' r hr
          exact ⟨F, hFp, hFM, w₀, List.mem_cons_of_mem _ hw₀, hweq⟩
      | linear a b q₁ q₂ hq₁ hq₂ =>
        have ha_den : a.den ∈ M := hsc₁ a (by simp)
        have hb_den : b.den ∈ M := hsc₁ b (by simp)
        have hsc₀ : ∀ c ∈ d₀.linScalars, c.den ∈ M := fun c hc => hsc₁ c (by simp [hc])
        obtain ⟨ls'', hderiv'', hrep''⟩ := ih hform₀ hsc₀
        obtain ⟨F₁, hF₁p, hF₁M, z₁, hz₁, hz₁eq⟩ := hrep'' q₁ hq₁
        obtain ⟨F₂, hF₂p, hF₂M, z₂, hz₂, hz₂eq⟩ := hrep'' q₂ hq₂
        let c₁ : ℤ := a.num * (b.den : ℤ) * (F₂ : ℤ)
        let c₂ : ℤ := b.num * (a.den : ℤ) * (F₁ : ℤ)
        let F : ℕ := a.den * b.den * F₁ * F₂
        let z : MvPolynomial (Fin n ⊕ Fin m) ℤ := C c₁ * z₁ + C c₂ * z₂
        refine ⟨z :: ls'',
          isExtPCDerivation_iff.mpr ((isExtPCDerivation_iff.mp hderiv'').linear c₁ c₂ hz₁ hz₂), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨F, by positivity [a.den_pos, b.den_pos],
            M.mul_mem (M.mul_mem (M.mul_mem ha_den hb_den) hF₁M) hF₂M,
            z, List.mem_cons_self, ?_⟩
          have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
          have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
          have ha_eq : (a.num : ℚ) = (a.den : ℚ) * a := by
            conv_rhs => arg 2; rw [← Rat.num_div_den a]
            exact (mul_div_cancel₀ _ had).symm
          have hb_eq : (b.num : ℚ) = (b.den : ℚ) * b := by
            conv_rhs => arg 2; rw [← Rat.num_div_den b]
            exact (mul_div_cancel₀ _ hbd).symm
          have hlin : ∀ (k : ℤ) (w : MvPolynomial (Fin n ⊕ Fin m) ℤ),
              (C k * w).map (Int.castRingHom ℚ) = C (k : ℚ) * w.map (Int.castRingHom ℚ) :=
            fun k w => by rw [map_mul, MvPolynomial.map_C]; rfl
          have hmapz : z.map (Int.castRingHom ℚ) =
              C (c₁ : ℚ) * (C (F₁ : ℚ) * q₁) + C (c₂ : ℚ) * (C (F₂ : ℚ) * q₂) := by
            change (C c₁ * z₁ + C c₂ * z₂).map (Int.castRingHom ℚ) = _
            rw [map_add, hlin c₁ z₁, hlin c₂ z₂, hz₁eq, hz₂eq]
          rw [hmapz]
          have hc1 : (c₁ : ℚ) = (a.den : ℚ) * a * (b.den : ℚ) * (F₂ : ℚ) := by
            simp only [c₁, Int.cast_mul, Int.cast_natCast, ha_eq]
          have hc2 : (c₂ : ℚ) = (b.den : ℚ) * b * (a.den : ℚ) * (F₁ : ℚ) := by
            simp only [c₂, Int.cast_mul, Int.cast_natCast, hb_eq]
          rw [hc1, hc2]
          simp only [F, Nat.cast_mul, map_mul]
          ring
        · obtain ⟨F', hFp', hFM', w₀, hw₀, hweq⟩ := hrep'' r hr
          exact ⟨F', hFp', hFM', w₀, List.mem_cons_of_mem _ hw₀, hweq⟩
      | mulVar v q₁ hq₁ =>
        obtain ⟨ls'', hderiv'', hrep''⟩ := ih hform₀ (by simpa using hsc₁)
        obtain ⟨F₁, hF₁p, hF₁M, z₁, hz₁, hz₁eq⟩ := hrep'' q₁ hq₁
        refine ⟨(X v * z₁) :: ls'',
          isExtPCDerivation_iff.mpr ((isExtPCDerivation_iff.mp hderiv'').mulVar v hz₁), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨F₁, hF₁p, hF₁M, X v * z₁, List.mem_cons_self, ?_⟩
          rw [map_mul, map_X, hz₁eq]; ring
        · obtain ⟨F', hFp', hFM', w₀, hw₀, hweq⟩ := hrep'' r hr
          exact ⟨F', hFp', hFM', w₀, List.mem_cons_of_mem _ hw₀, hweq⟩
      | sqrt q₁ _ hq₁ hsq hw =>
        obtain ⟨ls'', hderiv'', hrep''⟩ := ih hform₀ (by simpa using hsc₁)
        obtain ⟨F₁, hF₁p, hF₁M, z₁, hz₁, hz₁eq⟩ := hrep'' q₁ hq₁
        obtain ⟨p, hp_ls, hq_form⟩ := hform₁ q List.mem_cons_self
        let M' : ℕ := polyDenProd p * ∏ j : Fin m, T j ^ p.degreeOf (Sum.inr j)
        have hM'pos : 0 < M' :=
          Nat.mul_pos (polyDenProd_pos p)
            (Finset.prod_pos fun j _ => pow_pos (scaleT_pos ext_p j) _)
        have hM'M : M' ∈ M :=
          M.mul_mem (Submonoid.subset_closure (List.mem_append_right _ (List.mem_map_of_mem hp_ls)))
            (M.prod_mem fun j _ => M.pow_mem (hT_mem j) _)
        have hint_q : IsIntPoly (C (M' : ℚ) * q) := by
          have hbase := isIntPoly_scaleDown_clear T (scaleT_pos ext_p) p
          rcases hq_form with rfl | ⟨j, rfl⟩
          · exact hbase
          · have : C (M' : ℚ) * (C (T j : ℚ) * scaleDown T p) =
                C (T j : ℚ) * (C (M' : ℚ) * scaleDown T p) := by ring
            rw [this]
            exact isIntPoly_mul_of_isIntPoly (T j) hbase
        obtain ⟨W, hW⟩ := isIntPoly_iff.mp hint_q
        let z_sq : MvPolynomial (Fin n ⊕ Fin m) ℤ :=
          C (((F₁ * M' ^ 2 : ℕ) : ℤ)) * z₁ + C 0 * z₁
        let z : MvPolynomial (Fin n ⊕ Fin m) ℤ := C (F₁ : ℤ) * W
        have hz_sq_eq : z ^ 2 = z_sq := by
          apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
          simp only [z, z_sq, map_pow, map_mul, MvPolynomial.map_C,
            Int.coe_castRingHom, hW, hz₁eq, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
            map_zero, zero_mul, add_zero]
          rw [mul_pow, mul_pow, hsq]
          ring
        have hderiv₁ := (isExtPCDerivation_iff.mp hderiv'').linear ((F₁ * M' ^ 2 : ℕ) : ℤ) 0 hz₁ hz₁
        have hderiv₂ := isExtPCDerivation_iff.mpr (hderiv₁.sqrt List.mem_cons_self hz_sq_eq hw)
        refine ⟨z :: z_sq :: ls'', hderiv₂, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨F₁ * M', Nat.mul_pos hF₁p hM'pos, M.mul_mem hF₁M hM'M, z, List.mem_cons_self, ?_⟩
          simp only [z, map_mul, MvPolynomial.map_C, Int.coe_castRingHom, hW,
            Int.cast_natCast, Nat.cast_mul]
          ring
        · obtain ⟨F', hFp', hFM', w₀, hw₀, hweq⟩ := hrep'' r hr
          exact ⟨F', hFp', hFM', w₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw₀), hweq⟩
  obtain ⟨ls'', hderiv'', hrep''⟩ := hclear ls' d' hform' hsc'_den
  have hRt_mem : rename Sum.inl R_t ∈ ls' := by
    have := hmem' (rename Sum.inl R_t) ht
    rwa [scaleDown_rename_inl] at this
  obtain ⟨F, _, hFM, z, hz_mem, hz_eq⟩ := hrep'' (rename Sum.inl R_t) hRt_mem
  obtain ⟨e, hFe⟩ := mem_submonoid_closure_list_iff.mp hFM
  have hgs_len : gs.length = d.linScalars.length + ls.length := by simp [gs]
  let c_sc : Fin d.linScalars.length → ℕ := fun i => e ⟨i.val, by omega⟩
  let c_ln : Fin ls.length → ℕ := fun j => e ⟨d.linScalars.length + j.val, by omega⟩
  have hF_split : F =
      (∏ i : Fin d.linScalars.length, d.linScalars[i].den ^ c_sc i) *
      (∏ j : Fin ls.length, polyDenProd ls[j] ^ c_ln j) := by
    rw [hFe]
    let e' : Fin (d.linScalars.length + ls.length) → ℕ := fun k => e (k.cast hgs_len.symm)
    have h1 : ∏ i : Fin gs.length, gs[i] ^ e i =
        ∏ k : Fin (d.linScalars.length + ls.length),
          gs[(k.cast hgs_len.symm : Fin gs.length)] ^ e' k := by
      refine Fintype.prod_equiv (finCongr hgs_len)
        (fun i => gs[i] ^ e i)
        (fun k => gs[(k.cast hgs_len.symm : Fin gs.length)] ^ e' k) fun i => ?_
      have hcast : ((finCongr hgs_len i).cast hgs_len.symm : Fin gs.length) = i := Fin.ext rfl
      simp only [e', hcast]
    rw [h1, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hfin : ((Fin.castAdd ls.length i).cast hgs_len.symm : Fin gs.length) =
          ⟨i.val, by omega⟩ := Fin.ext rfl
      have hidx : gs[i.val]'(by omega) = d.linScalars[i].den := by simp [gs]
      simp only [c_sc, e', hfin, Fin.getElem_fin, hidx]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hfin : ((Fin.natAdd d.linScalars.length j).cast hgs_len.symm : Fin gs.length) =
          ⟨d.linScalars.length + j.val, by omega⟩ := Fin.ext rfl
      have hidx : gs[d.linScalars.length + j.val]'(by omega) = polyDenProd ls[j] := by simp [gs]
      simp only [c_ln, e', hfin, Fin.getElem_fin, hidx]
  exact ⟨ext', ls'', c_sc, c_ln, z, hderiv'', hz_mem, hF_split ▸ hz_eq⟩

/-! ### Theorem 3.5 & Theorem 1.1: Exponential lower bounds over `ℚ` -/

private theorem prod_den_le_two_pow_sum_ratSize (as : List ℚ) :
    (as.map Rat.den).prod ≤ 2 ^ (as.map ratSize).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (den_le_two_pow_ratSize a) ih

private theorem prod_den_le_of_forall_le {as : List ℚ} {B : ℕ}
    (ha : ∀ a ∈ as, a.den ≤ 2 ^ B) : (as.map Rat.den).prod ≤ 2 ^ (B * as.length) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, pow_add]
    rw [Nat.mul_comm (2 ^ (B * as.length)) (2 ^ B)]
    exact Nat.mul_le_mul (ha a List.mem_cons_self)
      (ih fun x hx => ha x (List.mem_cons_of_mem _ hx))

private theorem prod_polyDenProd_le {V : Type*} (ls : List (MvPolynomial V ℚ)) :
    (ls.map polyDenProd).prod ≤ 2 ^ ratProofSize ls := by
  induction ls with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, ratProofSize_cons, pow_add]
    exact Nat.mul_le_mul (polyDenProd_le_two_pow_ratPolySize p) ih

/-- Core primorial divisibility consequence of Theorem 3.4 + Claim 3.3 for any witnessed
`Ext-PC_ℚ^√` refutation of `BVP_n`. -/
theorem extPCSqrt_rat_refutation_primorial_dvd {n m : ℕ} {ext : ExtSystem n m ℚ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (d : PCDerivation (Fin n ⊕ Fin m) ℚ true (liftOrig (bvpSystem n ℚ) ++ extAxioms ext) ls)
    {M : ℚ} (hmem : C M ∈ ls) :
    primorial (2 ^ n - 1) ∣
      (d.linScalars.map Rat.den).prod * (ls.map polyDenProd).prod * M.num.natAbs := by
  have hax_eq : liftOrig (bvpSystem n ℚ) ++ extAxioms ext =
      liftOrig ((bvpSystem n ℤ).map (MvPolynomial.map (Int.castRingHom ℚ))) ++ extAxioms ext := by
    rw [bvpSystem_map_intCast]
  let hd_cast : PCDerivation (Fin n ⊕ Fin m) ℚ true
      (liftOrig ((bvpSystem n ℤ).map (MvPolynomial.map (Int.castRingHom ℚ))) ++ extAxioms ext) ls :=
    hax_eq ▸ d
  have hsc_cast : hd_cast.linScalars = d.linScalars := linScalars_cast_ax hax_eq d
  have ht : rename Sum.inl (C M : MvPolynomial (Fin n) ℚ) ∈ ls := by simpa using hmem
  obtain ⟨ext', ls'', c_sc, c_ln, z, hderiv'', hz_mem, hz_eq⟩ := theorem_3_4_rat_to_int hd_cast ht
  let F : ℕ :=
    (∏ i : Fin hd_cast.linScalars.length, hd_cast.linScalars[i].den ^ c_sc i) *
      (∏ j : Fin ls.length, polyDenProd ls[j] ^ c_ln j)
  have hF_mem : F ∈ Submonoid.closure
      {g | g ∈ hd_cast.linScalars.map Rat.den ++ ls.map polyDenProd} := by
    refine Submonoid.mul_mem _ ?_ ?_
    · exact Submonoid.prod_mem _ fun i _ => Submonoid.pow_mem _
        (Submonoid.subset_closure (List.mem_append_left _
          (List.mem_map_of_mem (List.getElem_mem _)))) _
    · exact Submonoid.prod_mem _ fun j _ => Submonoid.pow_mem _
        (Submonoid.subset_closure (List.mem_append_right _
          (List.mem_map_of_mem (List.getElem_mem _)))) _
  have hz_eq' : z.map (Int.castRingHom ℚ) = C ((F : ℚ) * M) := by
    rw [hz_eq, rename_C, ← map_mul]
  have hc0 : (z.coeff 0 : ℚ) = (F : ℚ) * M := by
    have h0 := congrArg (fun p : MvPolynomial (Fin n ⊕ Fin m) ℚ => p.coeff 0) hz_eq'
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C] at h0
    simpa using h0
  have hz_const : z = C (z.coeff 0) := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hz_eq', MvPolynomial.map_C]
    simp [hc0]
  let Z : ℤ := z.coeff 0
  have hZ_eq : (Z : ℚ) = (F : ℚ) * M := hc0
  have hZ_mul : Z * (M.den : ℤ) = (F : ℤ) * M.num := by
    have hden_ne : (M.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.den_pos.ne'
    have hMmul : M * (M.den : ℚ) = (M.num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den M]
      exact div_mul_cancel₀ _ hden_ne
    have h1 : (Z : ℚ) * (M.den : ℚ) = (F : ℚ) * (M.num : ℚ) := by
      rw [hZ_eq, mul_assoc, hMmul]
    exact_mod_cast h1
  refine primorial_dvd_of_forall_prime_dvd fun p hp hle => ?_
  have hlt : p < 2 ^ n := by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  have hp_dvd_Z : p ∣ Z.natAbs := claim_3_3_dvd_natAbs hderiv'' (hz_const ▸ hz_mem) hp hlt
  have hN : Z.natAbs * M.den = F * M.num.natAbs := by
    have := congrArg Int.natAbs hZ_mul; simpa [Int.natAbs_mul] using this
  have hp_dvd_FM : p ∣ F * M.num.natAbs := by rw [← hN]; exact dvd_mul_of_dvd_left hp_dvd_Z _
  rcases hp.dvd_mul.mp hp_dvd_FM with hpF | hpM
  · have hp_gs := prime_dvd_list_prod_of_mem_closure hp hF_mem hpF
    rw [List.prod_append, hsc_cast] at hp_gs
    exact dvd_mul_of_dvd_left hp_gs _
  · exact dvd_mul_of_dvd_right hpM _

/-- **Theorem 3.5 (explicit-scalar size).** Any witnessed `Ext-PC_ℚ^√` refutation of `BVP_n`
requires explicit-scalar bit size `Ω(2 ^ n)`. -/
theorem theorem_3_5_extPCSqrt_rat_fullSize_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (ext : ExtSystem n m ℚ)
      (ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (d : PCDerivation (Fin n ⊕ Fin m) ℚ true (liftOrig (bvpSystem n ℚ) ++ extAxioms ext) ls),
      (∃ M : ℚ, M ≠ 0 ∧ ls.head? = some (C M)) →
      c * (2 : ℝ) ^ n ≤ (d.fullRatSize : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := primorial_bvp_bit_lower_bound
  refine ⟨c / 2, by positivity, fun n m ext ls d ⟨M, hM, hhead⟩ => ?_⟩
  have hmem : C M ∈ ls := List.mem_of_head? hhead
  have hdvd := extPCSqrt_rat_refutation_primorial_dvd d hmem
  let P := (d.linScalars.map Rat.den).prod * (ls.map polyDenProd).prod * M.num.natAbs
  have hPpos : 0 < P := by
    refine Nat.mul_pos (Nat.mul_pos ?_ ?_) (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hM))
    · exact List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.den_pos
    · exact List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact polyDenProd_pos p
  have hsc_le : (d.linScalars.map Rat.den).prod ≤ 2 ^ (d.linScalars.map ratSize).sum :=
    prod_den_le_two_pow_sum_ratSize d.linScalars
  have hln_le : (ls.map polyDenProd).prod ≤ 2 ^ ratProofSize ls := prod_polyDenProd_le ls
  have hM_le : M.num.natAbs ≤ 2 ^ ratProofSize ls := by
    have h1 := num_natAbs_le_two_pow_ratSize M
    have h2 : ratSize M ≤ ratProofSize ls := by
      rw [← ratPolySize_C hM]; exact ratPolySize_le_ratProofSize hmem
    exact h1.trans (Nat.pow_le_pow_right (by decide) h2)
  have hP_le : P ≤ 2 ^ (2 * d.fullRatSize) := by
    calc P ≤ 2 ^ (d.linScalars.map ratSize).sum * 2 ^ ratProofSize ls * 2 ^ ratProofSize ls :=
          Nat.mul_le_mul (Nat.mul_le_mul hsc_le hln_le) hM_le
      _ = 2 ^ ((d.linScalars.map ratSize).sum + ratProofSize ls + ratProofSize ls) := by
          simp only [← pow_add]
      _ ≤ 2 ^ (2 * d.fullRatSize) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          rw [PCDerivation.fullRatSize_eq]; omega
  have hS1 : 1 ≤ 2 * d.fullRatSize := by
    have h1 : 1 ≤ ratProofSize ls :=
      (one_le_ratPolySize (C M)).trans (ratPolySize_le_ratProofSize hmem)
    rw [PCDerivation.fullRatSize_eq]; omega
  have hres := hbound n P (2 * d.fullRatSize) hPpos hS1 hdvd hP_le
  push_cast at hres
  linarith

/-- **Theorem 1.1 & Theorem 3.5 (line-only size).** Any `Ext-PC_ℚ^√` refutation of `BVP_n`
requires line-only bit size `Ω(2^(n/2))` (hence `2^Ω(n)`), with no charge for linear-combination
scalars. -/
theorem theorem_3_5_extPCSqrt_rat_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (ext : ExtSystem n m ℚ)
      (ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)),
      IsExtPCRefutation true (bvpSystem n ℚ) ext ls →
      c * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (ratProofSize ls : ℝ) := by
  obtain ⟨c₀, hc₀, hbound⟩ := primorial_bvp_bit_lower_bound
  refine ⟨Real.sqrt (c₀ / 10), by positivity, fun n m ext ls href => ?_⟩
  rcases isExtPCRefutation_iff.mp href with ⟨hderiv, M, hM, hhead⟩
  have hmem : C M ∈ ls := List.mem_of_head? hhead
  obtain ⟨⟨d, hlen, hden⟩⟩ := exists_normalized_pcDerivation (isExtPCDerivation_iff.mp hderiv)
  have hdvd := extPCSqrt_rat_refutation_primorial_dvd d hmem
  let S := ratProofSize ls
  have hS1 : 1 ≤ S := (one_le_ratPolySize (C M)).trans (ratPolySize_le_ratProofSize hmem)
  let P := (d.linScalars.map Rat.den).prod * (ls.map polyDenProd).prod * M.num.natAbs
  have hPpos : 0 < P := by
    refine Nat.mul_pos (Nat.mul_pos ?_ ?_) (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hM))
    · exact List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.den_pos
    · exact List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact polyDenProd_pos p
  have hM_le : M.num.natAbs ≤ 2 ^ S := by
    have h1 := num_natAbs_le_two_pow_ratSize M
    have h2 : ratSize M ≤ S := by
      rw [← ratPolySize_C hM]; exact ratPolySize_le_ratProofSize hmem
    exact h1.trans (Nat.pow_le_pow_right (by decide) h2)
  have hexp_le : (3 * S + 1) * d.linScalars.length + S + S ≤ 10 * S ^ 2 := by
    have hlenS : d.linScalars.length ≤ 2 * S :=
      hlen.trans (Nat.mul_le_mul_left 2 (length_le_ratProofSize ls))
    have hmul : (3 * S + 1) * d.linScalars.length ≤ (3 * S + 1) * (2 * S) :=
      Nat.mul_le_mul_left _ hlenS
    nlinarith
  have hP_le : P ≤ 2 ^ (10 * S ^ 2) := by
    calc P ≤ 2 ^ ((3 * S + 1) * d.linScalars.length) * 2 ^ S * 2 ^ S :=
          Nat.mul_le_mul (Nat.mul_le_mul (prod_den_le_of_forall_le hden)
            (prod_polyDenProd_le ls)) hM_le
      _ = 2 ^ ((3 * S + 1) * d.linScalars.length + S + S) := by simp only [← pow_add]
      _ ≤ 2 ^ (10 * S ^ 2) := Nat.pow_le_pow_right (by decide) hexp_le
  have hK1 : 1 ≤ 10 * S ^ 2 := by nlinarith
  have hres := hbound n P (10 * S ^ 2) hPpos hK1 hdvd hP_le
  have hsq : (Real.sqrt (c₀ / 10) * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 ≤ (S : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num)]
    have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    push_cast at hres
    linarith
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg S)

/-- **Theorem 1.1.** Any `Ext-PC_ℚ^√` refutation of `BVP_n` requires size `2^Ω(n)`. -/
theorem theorem_1_1_bvp_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (ext : ExtSystem n m ℚ)
      (ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)),
      IsExtPCRefutation true (bvpSystem n ℚ) ext ls →
      c * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (ratProofSize ls : ℝ) :=
  theorem_3_5_extPCSqrt_rat_lower_bound

/-- Unnormalized linear-combination scalars witness (Formalization Note on Theorem 3.5):
under literal line-only size `ratProofSize`, an unnormalized valid linear-combination step
`0 = (1/P) * X 0 + (-1/P) * X 0` has arbitrarily large scalar denominator `P` while the
line-only proof size stays `≤ 7`. Cramer normalization (`exists_bounded_poly_linear_comb`)
resolves this and proves `2^Ω(n)` unconditionally. -/
theorem unnormalized_linear_scalar_unbounded_den (P : ℕ) (hP : 0 < P) :
    ∃ (ls : List (MvPolynomial (Fin 1) ℚ))
      (d : PCDerivation (Fin 1) ℚ false [X 0] ls),
      ratProofSize ls ≤ 7 ∧ (P : ℚ)⁻¹ ∈ d.linScalars ∧ ((P : ℚ)⁻¹).den = P := by
  have hzero : (0 : MvPolynomial (Fin 1) ℚ) =
      C ((P : ℚ)⁻¹) * X 0 + C (-(P : ℚ)⁻¹) * X 0 := by
    rw [← add_mul, ← map_add, add_neg_cancel, map_zero, zero_mul]
  let d₀ : PCDerivation (Fin 1) ℚ false [X 0] [X 0] :=
    PCDerivation.nil.cons (.mem (X 0) List.mem_cons_self)
  let d₁ : PCDerivation (Fin 1) ℚ false [X 0] [0, X 0] :=
    consStepEq d₀ hzero
      (.linear (P : ℚ)⁻¹ (-(P : ℚ)⁻¹) (X 0) (X 0) List.mem_cons_self List.mem_cons_self)
  refine ⟨[0, X 0], d₁, ?_, ?_, rat_inv_natCast_den hP⟩
  · have hX : ratPolySize (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) = ratSize 1 := by
      have hne : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ≠ 0 := X_ne_zero 0
      rw [ratPolySize_eq_sum hne, MvPolynomial.support_X, Finset.sum_singleton,
        MvPolynomial.coeff_X]
      simp
    have hr1 : ratSize (1 : ℚ) = 3 := by decide
    simp [ratProofSize_cons, ratProofSize_nil, hX, hr1]
  · have hsc : d₁.linScalars = (P : ℚ)⁻¹ :: (-(P : ℚ)⁻¹) :: d₀.linScalars := by
      simp only [d₁, linScalars_consStepEq, PCDerivation.linScalars_cons_linear]
    rw [hsc]; exact List.mem_cons_self

/-! ### Theorem 4.12: `Ext-PC_ℚ` cannot simulate the square root rule -/

/-- **Theorem 4.12.** Any square-root-free `Ext-PC_ℚ` derivation of
`1 + x_0 + 2 x_1 + ... + 2^{n-1} x_{n-1} = 0` from `(1 + x_0 + ... + 2^{n-1} x_{n-1})^2 = 0`
and the Boolean axioms requires size `2^Ω(n)` (specifically `Ω(2^(n/2))` for line-only size). -/
theorem theorem_4_12_no_sqrt_simulation :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (ext : ExtSystem n m ℚ)
      (ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)),
      IsExtPCDerivation false (bvpSqSystem n ℚ) ext ls →
      rename Sum.inl (bvpPoly n ℚ) ∈ ls →
      c * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (ratProofSize ls : ℝ) := by
  obtain ⟨c₀, hc₀, hbound⟩ := primorial_bvp_bit_lower_bound
  refine ⟨Real.sqrt (c₀ / 10), by positivity, fun n m ext ls hderiv hmem => ?_⟩
  obtain ⟨⟨d, hlen, hden⟩⟩ := exists_normalized_pcDerivation (isExtPCDerivation_iff.mp hderiv)
  have hax_eq : liftOrig (bvpSqSystem n ℚ) ++ extAxioms ext =
      liftOrig ((bvpSqSystem n ℤ).map (MvPolynomial.map (Int.castRingHom ℚ))) ++
        extAxioms ext := by
    rw [bvpSqSystem_map_intCast]
  let hd_cast : PCDerivation (Fin n ⊕ Fin m) ℚ false
      (liftOrig ((bvpSqSystem n ℤ).map (MvPolynomial.map (Int.castRingHom ℚ))) ++
        extAxioms ext) ls :=
    hax_eq ▸ d
  have hsc_cast : hd_cast.linScalars = d.linScalars := linScalars_cast_ax hax_eq d
  obtain ⟨ext', ls'', c_sc, c_ln, z, hderiv'', hz_mem, hz_eq⟩ := theorem_3_4_rat_to_int hd_cast hmem
  let F : ℕ :=
    (∏ i : Fin hd_cast.linScalars.length, hd_cast.linScalars[i].den ^ c_sc i) *
      (∏ j : Fin ls.length, polyDenProd ls[j] ^ c_ln j)
  have hF_mem : F ∈ Submonoid.closure
      {g | g ∈ hd_cast.linScalars.map Rat.den ++ ls.map polyDenProd} := by
    refine Submonoid.mul_mem _ ?_ ?_
    · exact Submonoid.prod_mem _ fun i _ => Submonoid.pow_mem _
        (Submonoid.subset_closure (List.mem_append_left _
          (List.mem_map_of_mem (List.getElem_mem _)))) _
    · exact Submonoid.prod_mem _ fun j _ => Submonoid.pow_mem _
        (Submonoid.subset_closure (List.mem_append_right _
          (List.mem_map_of_mem (List.getElem_mem _)))) _
  have hz_eq_int : z = C (F : ℤ) * rename Sum.inl (bvpPoly n ℤ) := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hz_eq, map_mul, MvPolynomial.map_C, MvPolynomial.map_rename, bvpPoly_map_intCast]
    simp [F]
  have hdvd : primorial (2 ^ n - 1) ∣
      (d.linScalars.map Rat.den).prod * (ls.map polyDenProd).prod := by
    refine primorial_dvd_of_forall_prime_dvd fun p hp hle => ?_
    have hlt : p < 2 ^ n := by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    have hpF_Z : (p : ℤ) ∣ (F : ℤ) := claim_4_13_dvd_prime hderiv'' (hz_eq_int ▸ hz_mem) hp hlt
    have hpF : p ∣ F := Int.natCast_dvd_natCast.mp hpF_Z
    have hp_gs := prime_dvd_list_prod_of_mem_closure hp hF_mem hpF
    rwa [List.prod_append, hsc_cast] at hp_gs
  let S := ratProofSize ls
  have hS1 : 1 ≤ S :=
    (one_le_ratPolySize (rename Sum.inl (bvpPoly n ℚ))).trans (ratPolySize_le_ratProofSize hmem)
  let P := (d.linScalars.map Rat.den).prod * (ls.map polyDenProd).prod
  have hPpos : 0 < P := by
    refine Nat.mul_pos ?_ ?_
    · exact List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.den_pos
    · exact List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact polyDenProd_pos p
  have hexp_le : (3 * S + 1) * d.linScalars.length + S ≤ 10 * S ^ 2 := by
    have hlenS : d.linScalars.length ≤ 2 * S :=
      hlen.trans (Nat.mul_le_mul_left 2 (length_le_ratProofSize ls))
    have hmul : (3 * S + 1) * d.linScalars.length ≤ (3 * S + 1) * (2 * S) :=
      Nat.mul_le_mul_left _ hlenS
    nlinarith
  have hP_le : P ≤ 2 ^ (10 * S ^ 2) := by
    calc P ≤ 2 ^ ((3 * S + 1) * d.linScalars.length) * 2 ^ S :=
          Nat.mul_le_mul (prod_den_le_of_forall_le hden) (prod_polyDenProd_le ls)
      _ = 2 ^ ((3 * S + 1) * d.linScalars.length + S) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (10 * S ^ 2) := Nat.pow_le_pow_right (by decide) hexp_le
  have hK1 : 1 ≤ 10 * S ^ 2 := by nlinarith
  have hres := hbound n P (10 * S ^ 2) hPpos hK1 hdvd hP_le
  have hsq : (Real.sqrt (c₀ / 10) * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 ≤ (S : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num)]
    have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    push_cast at hres
    linarith
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg S)

end Papers.toc_v022a004
