module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Kollár–Rónyai–Szabó Theorem 3.1 (`[MR1417348]`)

Self-contained algebraic proof of **Kollár–Rónyai–Szabó Theorem 3.1** (`main.tex:521-525`):
for any field `K`, integer `m ≥ 1`, matrix `a : Fin m → Fin m → K` whose columns have pairwise
distinct entries (`a i₁ j ≠ a i₂ j` for `i₁ ≠ i₂`), and target vector `b : Fin m → K`, the
system of equations
`∏ j : Fin m, (x j - a i j) = b i` (`i : Fin m`)
has at most `m!` solutions `x : Fin m → K`.

The proof embeds `K ↪ K' := RatFunc K` to separate distinct points via the linear form
`α = ∑ j, X^j · X_j`, works over the polynomial subalgebra `R := (aeval (krsPoly a')).range ⊆ B`
(`B := MvPolynomial (Fin m) K'`), proves `B` is a finitely generated `R`-module, applies
Nakayama's lemma at `(Y_1, ..., Y_m)` to bound `[Frac(B) : Frac(R)] ≤ m!`, and invokes integral
closure of the UFD `R ≃ₐ[K'] MvPolynomial (Fin m) K'`
(`minpoly.isIntegrallyClosed_eq_field_fractions`) to obtain a single monic polynomial in `R[T]`
of degree `≤ m!` satisfied by `α`.
-/

namespace Papers.arxiv_2606_09785

public section

section KollarRonyaiSzabo

open MvPolynomial

/-- Univariate Lagrange-type basis factor `L_i(X) = ∏_{r ≠ i} (X - a_r)` in `K[X]`. -/
private noncomputable def krsLagrangeUni {K : Type*} [Field K] {m : ℕ}
    (a : Fin m → K) (i : Fin m) : Polynomial K :=
  ∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a r))

/-- Univariate monic vanishing polynomial `q(X) = ∏_{r} (X - a_r)` in `K[X]`. -/
private noncomputable def krsVanishUni {K : Type*} [Field K] {m : ℕ}
    (a : Fin m → K) : Polynomial K :=
  ∏ r : Fin m, (Polynomial.X - Polynomial.C (a r))

private lemma krsLagrangeUni_eval_self_ne_zero {K : Type*} [Field K] {m : ℕ}
    {a : Fin m → K} (hinj : Function.Injective a) (i : Fin m) :
    (krsLagrangeUni a i).eval (a i) ≠ 0 := by
  simp only [krsLagrangeUni, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [Finset.prod_ne_zero_iff]
  intro r hr
  exact sub_ne_zero.mpr fun hEq ↦ (Finset.ne_of_mem_erase hr) (hinj hEq).symm

private lemma krsLagrangeUni_eval_of_ne {K : Type*} [Field K] {m : ℕ}
    (a : Fin m → K) {i k : Fin m} (hik : k ≠ i) :
    (krsLagrangeUni a i).eval (a k) = 0 := by
  simp only [krsLagrangeUni, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩) (sub_self _)

private lemma krsLagrangeUni_natDegree_le {K : Type*} [Field K] {m : ℕ}
    (a : Fin m → K) (i : Fin m) : (krsLagrangeUni a i).natDegree ≤ m - 1 := by
  unfold krsLagrangeUni
  have h1 : (∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a r))).natDegree ≤
      ∑ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a r)).natDegree :=
    Polynomial.natDegree_prod_le (Finset.univ.erase i) fun r ↦ Polynomial.X - Polynomial.C (a r)
  have h2 : (∑ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a r)).natDegree) = m - 1 := by
    simp
  omega

private lemma krsVanishUni_monic {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) :
    (krsVanishUni a).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C (a r)

private lemma krsVanishUni_natDegree {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) :
    (krsVanishUni a).natDegree = m := by
  rw [krsVanishUni, Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C _]
  simp

/-- Lagrange interpolation: every polynomial `p : K[X]` of `natDegree < m` is a `K`-linear
combination of `{krsLagrangeUni a i | i : Fin m}`. -/
private lemma exists_lagrange_expansion {K : Type*} [Field K] {m : ℕ}
    {a : Fin m → K} (hinj : Function.Injective a) {p : Polynomial K} (hp : p.natDegree < m) :
    ∃ c : Fin m → K, p = ∑ i : Fin m, Polynomial.C (c i) * krsLagrangeUni a i := by
  classical
  let c : Fin m → K := fun i ↦ p.eval (a i) / (krsLagrangeUni a i).eval (a i)
  refine ⟨c, ?_⟩
  let diff := p - ∑ i : Fin m, Polynomial.C (c i) * krsLagrangeUni a i
  have hdiff_zero : diff = 0 := by
    by_contra hne
    have hdeg_sum : (∑ i : Fin m, Polynomial.C (c i) * krsLagrangeUni a i).natDegree < m := by
      have hle : (∑ i : Fin m, Polynomial.C (c i) * krsLagrangeUni a i).natDegree ≤ m - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
        calc (Polynomial.C (c i) * krsLagrangeUni a i).natDegree
            ≤ (Polynomial.C (c i)).natDegree + (krsLagrangeUni a i).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (m - 1) := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left (krsLagrangeUni_natDegree_le a i) 0
          _ = m - 1 := Nat.zero_add _
      omega
    have hdeg_diff : diff.natDegree < m :=
      (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hp hdeg_sum)
    have hroots : ∀ k : Fin m, a k ∈ diff.roots := fun k ↦ by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      have hev_sum : (∑ i : Fin m, Polynomial.C (c i) * krsLagrangeUni a i).eval (a k) =
          ∑ i : Fin m, c i * (krsLagrangeUni a i).eval (a k) := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      simp only [diff, Polynomial.eval_sub]
      rw [hev_sum]
      rw [Finset.sum_eq_single k]
      · dsimp only [c]
        rw [div_mul_cancel₀ _ (krsLagrangeUni_eval_self_ne_zero hinj k), sub_self]
      · intro i _ hik
        rw [krsLagrangeUni_eval_of_ne a hik.symm, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hcard_ge : m ≤ diff.roots.card := by
      have hsub : Finset.univ.image a ⊆ diff.roots.toFinset := by
        intro y hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        exact Multiset.mem_toFinset.mpr (hroots k)
      calc m = (Finset.univ.image a).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ diff.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ diff.roots.card := Multiset.toFinset_card_le _
    have hcard_le : diff.roots.card ≤ diff.natDegree := Polynomial.card_roots' diff
    omega
  exact sub_eq_zero.mp hdiff_zero

/-- Embed a univariate polynomial in the `j`-th variable of `MvPolynomial (Fin m) K`. -/
private noncomputable def evalVar {K : Type*} [CommSemiring K] {m : ℕ} (j : Fin m) :
    Polynomial K →ₐ[K] MvPolynomial (Fin m) K :=
  Polynomial.aeval (MvPolynomial.X j)

private lemma evalVar_X_pow {K : Type*} [CommSemiring K] {m : ℕ} (j : Fin m) (k : ℕ) :
    evalVar j (Polynomial.X ^ k) = (MvPolynomial.X j : MvPolynomial (Fin m) K) ^ k := by
  simp [evalVar]

/-- The `i`-th KRS polynomial `Y_i = ∏_j (X_j - a i j)` in `MvPolynomial (Fin m) K`. -/
private noncomputable def krsPoly {K : Type*} [CommRing K] {m : ℕ}
    (a : Fin m → Fin m → K) (i : Fin m) : MvPolynomial (Fin m) K :=
  ∏ j : Fin m, (MvPolynomial.X j - MvPolynomial.C (a i j))

/-- The multivariate Lagrange product `L_f = ∏_j ∏_{r ≠ f j} (X_j - a r j)`. -/
private noncomputable def krsLagrangeProd {K : Type*} [Field K] {m : ℕ}
    (a : Fin m → Fin m → K) (f : Fin m → Fin m) : MvPolynomial (Fin m) K :=
  ∏ j : Fin m, evalVar j (krsLagrangeUni (fun i ↦ a i j) (f j))

/-- The excess degree `∑ j, (e j - (m - 1))` above the box `{e | ∀ j, e j ≤ m - 1}`. -/
private def excessDeg {m : ℕ} (e : Fin m →₀ ℕ) : ℕ :=
  ∑ j : Fin m, (e j - (m - 1))

private lemma excessDeg_support_evalVar_le {K : Type*} [Field K] {m : ℕ}
    {j : Fin m} {p : Polynomial K} {s : Fin m →₀ ℕ} (hs : s ∈ (evalVar j p).support) :
    (∀ j' : Fin m, j' ≠ j → s j' = 0) ∧ s j ≤ p.natDegree := by
  have hmem : evalVar j p = ∑ k ∈ p.support, MvPolynomial.C (p.coeff k) * MvPolynomial.X j ^ k := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [evalVar, MvPolynomial.algebraMap_eq]
  rw [hmem] at hs
  obtain ⟨k, hk, hsk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  have hsingle : MvPolynomial.C (p.coeff k) * (MvPolynomial.X j : MvPolynomial (Fin m) K) ^ k =
      MvPolynomial.monomial (Finsupp.single j k) (p.coeff k) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hsingle] at hsk
  have hs_eq : s = Finsupp.single j k :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsk)
  subst hs_eq
  refine ⟨fun j' hj' ↦ Finsupp.single_eq_of_ne hj', ?_⟩
  rw [Finsupp.single_eq_same]
  exact Polynomial.le_natDegree_of_mem_supp k hk

/-- For any product `∏ j, evalVar j (p j)`, every exponent `s` in its support satisfies
`s j ≤ (p j).natDegree` for all `j`. -/
private lemma support_prod_evalVar_le {K : Type*} [Field K] {m : ℕ}
    (p : Fin m → Polynomial K) {s : Fin m →₀ ℕ}
    (hs : s ∈ (∏ j : Fin m, evalVar j (p j)).support) :
    ∀ j : Fin m, s j ≤ (p j).natDegree := by
  have hgen : ∀ (S : Finset (Fin m)) (s : Fin m →₀ ℕ),
      s ∈ (∏ j ∈ S, evalVar j (p j)).support →
      (∀ j ∈ S, s j ≤ (p j).natDegree) ∧ (∀ j ∉ S, s j = 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro s hs
      simp only [Finset.prod_empty] at hs
      have h0 : s = 0 := by
        rw [show (1 : MvPolynomial (Fin m) K) = MvPolynomial.monomial 0 1 from rfl] at hs
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
      subst h0
      exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
    | insert a S ha ih =>
      intro s hs
      rw [Finset.prod_insert ha] at hs
      obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
      have h1 := excessDeg_support_evalVar_le hs₁
      have h2 := ih s₂ hs₂
      constructor
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · simp [h2.2 j ha, h1.2]
        · have hja : j ≠ a := fun h ↦ ha (h ▸ hjS)
          simp [h1.1 j hja, h2.1 j hjS]
      · intro j hj
        have hja : j ≠ a := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl h))
        have hjS : j ∉ S := fun h ↦ hj (Finset.mem_insert.mpr (Or.inr h))
        simp [h1.1 j hja, h2.2 j hjS]
  exact fun j ↦ (hgen Finset.univ s hs).1 j (Finset.mem_univ j)

/-- **Step 3 (Finiteness of `B` over `R`)**: let `R := (aeval (krsPoly a)).range` be the
`K`-subalgebra of `B := MvPolynomial (Fin m) K` generated by `Y_1, ..., Y_m`. Then `B` is generated
as an `R`-module by the finite box of monomials `V_{m - 1} = {X^e | ∀ j, e j < m}`. -/
private lemma krs_mvPoly_mem_span_box {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {a : Fin m → Fin m → K} (hcol : ∀ j, Function.Injective (fun i ↦ a i j)) :
    let R : Subalgebra K (MvPolynomial (Fin m) K) := (MvPolynomial.aeval (krsPoly a)).range
    ∀ P : MvPolynomial (Fin m) K,
      P ∈ Submodule.span R
        (Set.range fun e : Fin m → Fin m ↦
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ (e j).1) (1 : K)) := by
  intro R
  let φ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K := MvPolynomial.aeval (krsPoly a)
  set M : Submodule R (MvPolynomial (Fin m) K) :=
    Submodule.span R
      (Set.range fun e : Fin m → Fin m ↦
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ (e j).1) (1 : K))
  have hK_smul : ∀ (c : K) (P : MvPolynomial (Fin m) K), P ∈ M → MvPolynomial.C c * P ∈ M := by
    intro c P hP
    let rc : R := ⟨MvPolynomial.C c, ⟨MvPolynomial.C c, by simp⟩⟩
    exact M.smul_mem rc hP
  have hY_mul : ∀ (r : Fin m) (P : MvPolynomial (Fin m) K), P ∈ M → krsPoly a r * P ∈ M := by
    intro r P hP
    let yr : R := ⟨krsPoly a r, ⟨MvPolynomial.X r, by simp⟩⟩
    exact M.smul_mem yr hP
  -- Strong induction on `E` shows every monomial `X^e` with `excessDeg e ≤ E` lies in `M`.
  have hmon : ∀ (E : ℕ) (e : Fin m →₀ ℕ), excessDeg e ≤ E →
      MvPolynomial.monomial e (1 : K) ∈ M := by
    intro E
    induction E using Nat.strong_induction_on with
    | ind E ih =>
      intro e heE
      have hpoly_lt : ∀ Q : MvPolynomial (Fin m) K,
          (∀ s ∈ Q.support, excessDeg s < E) → Q ∈ M := fun Q hQ ↦ by
        rw [Q.as_sum]
        refine M.sum_mem fun s hs ↦ ?_
        have h1 : MvPolynomial.monomial s (Q.coeff s) =
            MvPolynomial.C (Q.coeff s) * MvPolynomial.monomial s (1 : K) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [h1]
        exact hK_smul _ _ (ih (excessDeg s) (hQ s hs) s le_rfl)
      by_cases hbox : ∀ j : Fin m, e j ≤ m - 1
      · refine Submodule.subset_span ?_
        refine ⟨fun j ↦ ⟨e j, by have := hbox j; omega⟩, ?_⟩
        refine congrArg (fun f ↦ MvPolynomial.monomial f (1 : K)) ?_
        ext j; simp
      · push Not at hbox
        obtain ⟨j₀, hj₀⟩ := hbox
        have hE_pos : 0 < excessDeg e := by
          have h1 : 0 < e j₀ - (m - 1) := by omega
          exact lt_of_lt_of_le h1
            (Finset.single_le_sum (f := fun j ↦ e j - (m - 1)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ j₀))
        have hhigh : ∀ j : Fin m, m ≤ e j →
            ∃ Rpoly : Polynomial K, Rpoly.natDegree < e j ∧
              Polynomial.X ^ (e j) =
                Polynomial.X ^ (e j - m) * krsVanishUni (fun i ↦ a i j) + Rpoly := by
          intro j hj
          let A : Polynomial K := Polynomial.X ^ (e j)
          let B : Polynomial K := Polynomial.X ^ (e j - m) * krsVanishUni (fun i ↦ a i j)
          refine ⟨A - B, ?_, by ring⟩
          have hA_deg : A.natDegree = e j := Polynomial.natDegree_X_pow (e j)
          have hB_mon : B.Monic :=
            (Polynomial.monic_X_pow (e j - m)).mul (krsVanishUni_monic (fun i ↦ a i j))
          have hB_deg : B.natDegree = e j := by
            rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_pow _) (krsVanishUni_monic _),
              Polynomial.natDegree_X_pow, krsVanishUni_natDegree]
            omega
          have hA_mon : A.Monic := Polynomial.monic_X_pow (e j)
          have hlt : (A - B).natDegree < A.natDegree := by
            by_cases h0 : A - B = 0
            · rw [h0, Polynomial.natDegree_zero, hA_deg]; omega
            · refine lt_of_le_of_ne
                ((Polynomial.natDegree_sub_le A B).trans (by omega)) fun hEq ↦ ?_
              have hA_c : A.coeff (e j) = 1 := by
                rw [← hA_deg, Polynomial.coeff_natDegree, hA_mon.leadingCoeff]
              have hB_c : B.coeff (e j) = 1 := by
                rw [← hB_deg, Polynomial.coeff_natDegree, hB_mon.leadingCoeff]
              have hlc : (A - B).coeff (e j) = 0 := by
                rw [Polynomial.coeff_sub, hA_c, hB_c, sub_self]
              have hne : (A - B).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
              rw [Polynomial.leadingCoeff, hEq, hA_deg] at hne
              exact hne hlc
          rwa [hA_deg] at hlt
        let pLead : Fin m → Polynomial K := fun j ↦
          if m ≤ e j then Polynomial.X ^ (e j - m) * krsVanishUni (fun i ↦ a i j)
          else Polynomial.X ^ (e j)
        have hdiff_mem : (∏ j : Fin m, evalVar j (Polynomial.X ^ (e j))) -
            (∏ j : Fin m, evalVar j (pLead j)) ∈ M := by
          have htele : ∀ S : Finset (Fin m),
              (∏ j ∈ S, evalVar j (Polynomial.X ^ (e j))) *
                (∏ j ∈ Finset.univ \ S, evalVar j (pLead j)) -
              (∏ j : Fin m, evalVar j (pLead j)) ∈ M := by
            intro S
            induction S using Finset.induction with
            | empty => simp
            | insert j S hj ihS =>
              have hsplit : Finset.univ \ S = insert j (Finset.univ \ insert j S) := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hxj : x = j
                · subst hxj; simp [hj]
                · simp [hxj]
              have hj_not : j ∉ Finset.univ \ insert j S := by simp
              have hterm :
                  (∏ x ∈ insert j S, evalVar x (Polynomial.X ^ (e x))) *
                    (∏ x ∈ Finset.univ \ insert j S, evalVar x (pLead x)) -
                  (∏ x ∈ S, evalVar x (Polynomial.X ^ (e x))) *
                    (∏ x ∈ Finset.univ \ S, evalVar x (pLead x)) =
                  evalVar j (Polynomial.X ^ (e j) - pLead j) *
                    ((∏ x ∈ S, evalVar x (Polynomial.X ^ (e x))) *
                     (∏ x ∈ Finset.univ \ insert j S, evalVar x (pLead x))) := by
                rw [Finset.prod_insert hj, hsplit, Finset.prod_insert hj_not,
                  show evalVar j (Polynomial.X ^ (e j) - pLead j) =
                    evalVar j (Polynomial.X ^ (e j)) - evalVar j (pLead j) from map_sub _ _ _]
                ring
              have hsub_mem :
                  (∏ x ∈ insert j S, evalVar x (Polynomial.X ^ (e x))) *
                    (∏ x ∈ Finset.univ \ insert j S, evalVar x (pLead x)) -
                  (∏ x ∈ S, evalVar x (Polynomial.X ^ (e x))) *
                    (∏ x ∈ Finset.univ \ S, evalVar x (pLead x)) ∈ M := by
                rw [hterm]
                by_cases hje : m ≤ e j
                · obtain ⟨Rpoly, hRdeg, hReq⟩ := hhigh j hje
                  have hsub_eq : Polynomial.X ^ (e j) - pLead j = Rpoly := by
                    simp only [pLead, hje, ↓reduceIte]; rw [hReq]; ring
                  rw [hsub_eq]
                  let qAll : Fin m → Polynomial K := fun x ↦
                    if x = j then Rpoly
                    else if x ∈ S then Polynomial.X ^ (e x) else pLead x
                  have hprod_eq :
                      evalVar j Rpoly *
                        ((∏ x ∈ S, evalVar x (Polynomial.X ^ (e x))) *
                         (∏ x ∈ Finset.univ \ insert j S, evalVar x (pLead x))) =
                      ∏ x : Fin m, evalVar x (qAll x) := by
                    have hun : (Finset.univ : Finset (Fin m)) =
                        insert j (S ∪ (Finset.univ \ insert j S)) := by
                      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
                        Finset.mem_sdiff, true_and, true_iff]; tauto
                    have hdisj : Disjoint S (Finset.univ \ insert j S) := by
                      rw [Finset.disjoint_left]; intro x hxS hxD
                      exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_insert_of_mem hxS)
                    have hj_not_un : j ∉ S ∪ (Finset.univ \ insert j S) := by simp [hj]
                    conv_rhs => rw [hun, Finset.prod_insert hj_not_un, Finset.prod_union hdisj]
                    congr 1
                    · simp [qAll]
                    · congr 1
                      · refine Finset.prod_congr rfl fun x hxS ↦ ?_
                        have hxj : x ≠ j := fun h ↦ hj (h ▸ hxS)
                        simp [qAll, hxj, hxS]
                      · refine Finset.prod_congr rfl fun x hxD ↦ ?_
                        have hx_not := (Finset.mem_sdiff.mp hxD).2
                        have hxj : x ≠ j := fun h ↦ hx_not (Finset.mem_insert.mpr (Or.inl h))
                        have hxS : x ∉ S := fun h ↦ hx_not (Finset.mem_insert.mpr (Or.inr h))
                        simp [qAll, hxj, hxS]
                  rw [hprod_eq]
                  refine hpoly_lt _ fun s hs ↦ ?_
                  have hs_le := support_prod_evalVar_le qAll hs
                  have hle_all : ∀ x : Fin m, s x ≤ e x := fun x ↦ by
                    have h1 := hs_le x
                    dsimp only [qAll] at h1
                    split_ifs at h1 with hxj hxS
                    · subst hxj; omega
                    · simpa [Polynomial.natDegree_X_pow] using h1
                    · dsimp only [pLead] at h1
                      split_ifs at h1 with hxe
                      · have hdeg : (Polynomial.X ^ (e x - m) *
                            krsVanishUni (fun i ↦ a i x)).natDegree = e x := by
                          rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_pow _)
                            (krsVanishUni_monic _), Polynomial.natDegree_X_pow,
                            krsVanishUni_natDegree]; omega
                        omega
                      · simpa [Polynomial.natDegree_X_pow] using h1
                  have hj_lt : s j - (m - 1) < e j - (m - 1) := by
                    have h1 := hs_le j; simp only [qAll, ↓reduceIte] at h1; omega
                  have hsum_lt : excessDeg s < excessDeg e :=
                    Finset.sum_lt_sum (fun x _ ↦ Nat.sub_le_sub_right (hle_all x) _)
                      ⟨j, Finset.mem_univ j, hj_lt⟩
                  omega
                · simp [pLead, hje]
              have hadd := M.add_mem hsub_mem ihS
              simpa using hadd
          simpa using htele Finset.univ
        have hlead_mem : (∏ j : Fin m, evalVar j (pLead j)) ∈ M := by
          let lowSet : Finset (Fin m) := Finset.univ.filter fun j ↦ ¬ m ≤ e j
          let highSet : Finset (Fin m) := Finset.univ.filter fun j ↦ m ≤ e j
          have hlow_card : lowSet.card < m := by
            have hnot : j₀ ∉ lowSet := by simp [lowSet]; omega
            have hlt : lowSet.card < (Finset.univ : Finset (Fin m)).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.subset_univ _, fun hEq ↦ hnot (hEq ▸ Finset.mem_univ j₀)⟩)
            simpa using hlt
          have hexp : ∀ j : Fin m, ∃ c : Fin m → K,
              j ∈ lowSet →
                pLead j = ∑ i : Fin m, Polynomial.C (c i) * krsLagrangeUni (fun r ↦ a r j) i := by
            intro j
            by_cases hj : j ∈ lowSet
            · have hlt : e j < m := by simp only [lowSet, Finset.mem_filter] at hj; omega
              have hpeq : pLead j = Polynomial.X ^ (e j) := by
                simp only [pLead, show ¬ m ≤ e j by omega, ↓reduceIte]
              obtain ⟨c, hc⟩ := exists_lagrange_expansion (hcol j)
                (by rw [Polynomial.natDegree_X_pow]; exact hlt)
              exact ⟨c, fun _ ↦ hpeq.trans hc⟩
            · exact ⟨0, fun h ↦ absurd h hj⟩
          choose cLow hcLow using hexp
          have hun : (Finset.univ : Finset (Fin m)) = highSet ∪ lowSet := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, highSet, lowSet, Finset.mem_filter,
              true_and, true_iff]; exact Classical.em _
          have hdisj : Disjoint highSet lowSet := by
            rw [Finset.disjoint_left]; intro j h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hprod_split :
              (∏ j : Fin m, evalVar j (pLead j)) =
                (∏ j ∈ highSet, evalVar j (pLead j)) *
                (∏ j : lowSet, ∑ i : Fin m,
                  MvPolynomial.C (cLow j.1 i) *
                    evalVar j.1 (krsLagrangeUni (fun r ↦ a r j.1) i)) := by
            conv_lhs => rw [hun, Finset.prod_union hdisj]
            congr 1
            rw [← Finset.prod_coe_sort lowSet]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [hcLow j.1 j.2, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [evalVar, MvPolynomial.algebraMap_eq]
          rw [hprod_split, Fintype.prod_sum, Finset.mul_sum]
          refine M.sum_mem fun f _ ↦ ?_
          rw [Finset.prod_mul_distrib]
          have hpull :
              (∏ j ∈ highSet, evalVar j (pLead j)) *
                ((∏ j : lowSet, MvPolynomial.C (cLow j.1 (f j))) *
                 (∏ j : lowSet, evalVar j.1 (krsLagrangeUni (fun r ↦ a r j.1) (f j)))) =
              MvPolynomial.C (∏ j : lowSet, cLow j.1 (f j)) *
                ((∏ j ∈ highSet, evalVar j (pLead j)) *
                 (∏ j : lowSet, evalVar j.1 (krsLagrangeUni (fun r ↦ a r j.1) (f j)))) := by
            rw [map_prod]; ring
          rw [hpull]
          refine hK_smul _ _ ?_
          have hex_r : ∃ r : Fin m, ∀ j : lowSet, f j ≠ r := by
            let img : Finset (Fin m) := Finset.univ.image f
            have himg_lt : img.card < (Finset.univ : Finset (Fin m)).card := by
              calc img.card ≤ (Finset.univ : Finset lowSet).card := Finset.card_image_le
                _ = lowSet.card := by simp
                _ < m := hlow_card
                _ = (Finset.univ : Finset (Fin m)).card := by simp
            obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
            exact ⟨r, fun j hEq ↦ hr_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq⟩)⟩
          obtain ⟨r, hr⟩ := hex_r
          let qFac : Fin m → Polynomial K := fun j ↦
            if hj : j ∈ lowSet then
              ∏ t ∈ (Finset.univ.erase (f ⟨j, hj⟩)).erase r, (Polynomial.X - Polynomial.C (a t j))
            else
              Polynomial.X ^ (e j - m) * krsLagrangeUni (fun t ↦ a t j) r
          have hfac_eq :
              (∏ j ∈ highSet, evalVar j (pLead j)) *
                (∏ j : lowSet, evalVar j.1 (krsLagrangeUni (fun t ↦ a t j.1) (f j))) =
              krsPoly a r * (∏ j : Fin m, evalVar j (qFac j)) := by
            rw [krsPoly, ← Finset.prod_mul_distrib]
            conv_rhs => rw [hun, Finset.prod_union hdisj]
            congr 1
            · refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hnot_low : j ∉ lowSet := fun h ↦ Finset.disjoint_left.mp hdisj hj h
              have hje : m ≤ e j := (Finset.mem_filter.mp hj).2
              simp only [pLead, hje, ↓reduceIte, qFac, hnot_low, ↓reduceDIte]
              have hvan : krsVanishUni (fun t ↦ a t j) =
                  (Polynomial.X - Polynomial.C (a r j)) * krsLagrangeUni (fun t ↦ a t j) r := by
                rw [krsVanishUni, krsLagrangeUni, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
              rw [hvan, show Polynomial.X ^ (e j - m) * ((Polynomial.X - Polynomial.C (a r j)) *
                    krsLagrangeUni (fun t ↦ a t j) r) =
                  (Polynomial.X - Polynomial.C (a r j)) *
                    (Polynomial.X ^ (e j - m) * krsLagrangeUni (fun t ↦ a t j) r) by ring,
                map_mul]
              simp [evalVar, MvPolynomial.algebraMap_eq]
            · rw [← Finset.prod_coe_sort lowSet]
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              simp only [qFac, j.2, ↓reduceDIte]
              have hrmem : r ∈ Finset.univ.erase (f j) :=
                Finset.mem_erase.mpr ⟨(hr j).symm, Finset.mem_univ r⟩
              have hlag : krsLagrangeUni (fun t ↦ a t j.1) (f j) =
                  (Polynomial.X - Polynomial.C (a r j.1)) *
                    ∏ t ∈ (Finset.univ.erase (f j)).erase r,
                      (Polynomial.X - Polynomial.C (a t j.1)) := by
                rw [krsLagrangeUni, ← Finset.mul_prod_erase _ _ hrmem]
              rw [hlag, map_mul]
              simp [evalVar, MvPolynomial.algebraMap_eq]
          rw [hfac_eq]
          refine hY_mul r _ (hpoly_lt _ fun s hs ↦ ?_)
          have hs_le := support_prod_evalVar_le qFac hs
          have hle_all : ∀ j : Fin m, s j - (m - 1) ≤ e j - (m - 1) := fun j ↦ by
            have h1 := hs_le j
            dsimp only [qFac] at h1
            split_ifs at h1 with hj
            · have hdeg : (∏ t ∈ (Finset.univ.erase (f ⟨j, hj⟩)).erase r,
                  (Polynomial.X - Polynomial.C (a t j))).natDegree ≤ m - 1 := by
                calc _ ≤ ∑ _t ∈ (Finset.univ.erase (f ⟨j, hj⟩)).erase r,
                      (Polynomial.X - Polynomial.C (a _t j)).natDegree :=
                        Polynomial.natDegree_prod_le _ _
                  _ ≤ ((Finset.univ.erase (f ⟨j, hj⟩)).erase r).card := by simp
                  _ ≤ (Finset.univ.erase (f ⟨j, hj⟩)).card :=
                        Finset.card_le_card (Finset.erase_subset _ _)
                  _ = m - 1 := by simp
              omega
            · have hje : m ≤ e j := by
                simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
                exact hj
              have hdeg : (Polynomial.X ^ (e j - m) *
                  krsLagrangeUni (fun t ↦ a t j) r).natDegree ≤ e j - 1 := by
                calc _ ≤ (Polynomial.X ^ (e j - m)).natDegree +
                      (krsLagrangeUni (fun t ↦ a t j) r).natDegree := Polynomial.natDegree_mul_le
                  _ ≤ (e j - m) + (m - 1) := by
                        rw [Polynomial.natDegree_X_pow]
                        exact Nat.add_le_add_left (krsLagrangeUni_natDegree_le _ _) _
                  _ = e j - 1 := by omega
              omega
          have hj₀_lt : s j₀ - (m - 1) < e j₀ - (m - 1) := by
            have hnot_low : j₀ ∉ lowSet := by simp [lowSet]; omega
            have h1 := hs_le j₀
            simp only [qFac, hnot_low, ↓reduceDIte] at h1
            have hdeg : (Polynomial.X ^ (e j₀ - m) *
                krsLagrangeUni (fun t ↦ a t j₀) r).natDegree ≤ e j₀ - 1 := by
              calc _ ≤ (Polynomial.X ^ (e j₀ - m)).natDegree +
                    (krsLagrangeUni (fun t ↦ a t j₀) r).natDegree := Polynomial.natDegree_mul_le
                _ ≤ (e j₀ - m) + (m - 1) := by
                      rw [Polynomial.natDegree_X_pow]
                      exact Nat.add_le_add_left (krsLagrangeUni_natDegree_le _ _) _
                _ = e j₀ - 1 := by omega
            omega
          have hsum_lt : excessDeg s < excessDeg e :=
            Finset.sum_lt_sum (fun j _ ↦ hle_all j) ⟨j₀, Finset.mem_univ j₀, hj₀_lt⟩
          omega
        have hmon_eq : MvPolynomial.monomial e (1 : K) =
            ∏ j : Fin m, evalVar j (Polynomial.X ^ (e j)) := by
          simp_rw [evalVar_X_pow]
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        rw [hmon_eq]
        have hadd := M.add_mem hdiff_mem hlead_mem
        simpa using hadd
  intro P
  rw [P.as_sum]
  refine M.sum_mem fun e _ ↦ ?_
  rw [show MvPolynomial.monomial e (P.coeff e) =
    MvPolynomial.C (P.coeff e) * MvPolynomial.monomial e (1 : K) by
      rw [MvPolynomial.C_mul_monomial, mul_one]]
  exact hK_smul _ _ (hmon (excessDeg e) e le_rfl)

/-- **Step 4**: every polynomial `P ∈ MvPolynomial (Fin m) K` lies in
`span_R {krsLagrangeProd a π | π : Equiv.Perm (Fin m)} + I₀ • ⊤`, where
`R = (aeval (krsPoly a)).range` and `I₀ = (Y_1, ..., Y_m) ⊆ R`. -/
private lemma krs_top_le_permSpan_sup_idealSmul {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {a : Fin m → Fin m → K} (hcol : ∀ j, Function.Injective (fun i ↦ a i j)) :
    let R : Subalgebra K (MvPolynomial (Fin m) K) := (MvPolynomial.aeval (krsPoly a)).range
    let I₀ : Ideal R := Ideal.span (Set.range fun r : Fin m ↦
      (⟨krsPoly a r, ⟨MvPolynomial.X r, by simp⟩⟩ : R))
    let W : Submodule R (MvPolynomial (Fin m) K) :=
      Submodule.span R (Set.range fun π : Equiv.Perm (Fin m) ↦ krsLagrangeProd a π)
    (⊤ : Submodule R (MvPolynomial (Fin m) K)) ≤ W ⊔ (I₀ • ⊤) := by
  intro R I₀ W
  have hY_mem : ∀ r : Fin m, ∀ Q : MvPolynomial (Fin m) K,
      krsPoly a r * Q ∈ I₀ • (⊤ : Submodule R (MvPolynomial (Fin m) K)) := by
    intro r Q
    let yr : R := ⟨krsPoly a r, ⟨MvPolynomial.X r, by simp⟩⟩
    have hyr : yr ∈ I₀ := Ideal.subset_span ⟨r, rfl⟩
    exact Submodule.smul_mem_smul hyr Submodule.mem_top
  have hC_smul : ∀ (α : K) (P : MvPolynomial (Fin m) K),
      P ∈ W ⊔ (I₀ • ⊤) → MvPolynomial.C α * P ∈ W ⊔ (I₀ • ⊤) := fun α P hP ↦ by
    let rα : R := ⟨MvPolynomial.C α, ⟨MvPolynomial.C α, by simp⟩⟩
    exact (W ⊔ (I₀ • ⊤)).smul_mem rα hP
  have hbox_mem : ∀ e : Fin m → Fin m,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ (e j).1) (1 : K) ∈
        W ⊔ (I₀ • ⊤) := by
    intro e
    have hexp : ∀ j : Fin m, ∃ c : Fin m → K,
        (Polynomial.X ^ (e j).1 : Polynomial K) =
          ∑ i : Fin m, Polynomial.C (c i) * krsLagrangeUni (fun r ↦ a r j) i := fun j ↦
      exists_lagrange_expansion (hcol j) (by rw [Polynomial.natDegree_X_pow]; exact (e j).2)
    choose c hc using hexp
    have hmon_eq :
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ (e j).1) (1 : K) =
        ∏ j : Fin m, ∑ i : Fin m,
          MvPolynomial.C (c j i) * evalVar j (krsLagrangeUni (fun r ↦ a r j) i) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h1 : (MvPolynomial.X j : MvPolynomial (Fin m) K) ^ (e j).1 =
          evalVar j (Polynomial.X ^ (e j).1) := (evalVar_X_pow j (e j).1).symm
      rw [show (Finsupp.equivFunOnFinite.symm fun j ↦ (e j).1) j = (e j).1 from rfl, h1, hc j,
        map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [evalVar, MvPolynomial.algebraMap_eq]
    rw [hmon_eq, Fintype.prod_sum]
    refine Submodule.sum_mem _ fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod]
    refine hC_smul _ _ ?_
    change krsLagrangeProd a f ∈ W ⊔ (I₀ • ⊤)
    by_cases hbij : Function.Bijective f
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Equiv.ofBijective f hbij, rfl⟩)
    · have hnot_surj : ¬ Function.Surjective f := fun hs ↦
        hbij ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      simp only [Function.Surjective, not_forall, not_exists] at hnot_surj
      obtain ⟨r, hr⟩ := hnot_surj
      have hfac : krsLagrangeProd a f =
          krsPoly a r * ∏ j : Fin m,
            evalVar j (∏ t ∈ (Finset.univ.erase (f j)).erase r,
              (Polynomial.X - Polynomial.C (a t j))) := by
        rw [krsLagrangeProd, krsPoly, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hrmem : r ∈ Finset.univ.erase (f j) :=
          Finset.mem_erase.mpr ⟨Ne.symm (hr j), Finset.mem_univ r⟩
        have hlag : krsLagrangeUni (fun t ↦ a t j) (f j) =
            (Polynomial.X - Polynomial.C (a r j)) *
              ∏ t ∈ (Finset.univ.erase (f j)).erase r,
                (Polynomial.X - Polynomial.C (a t j)) := by
          rw [krsLagrangeUni, ← Finset.mul_prod_erase _ _ hrmem]
        rw [hlag, map_mul]
        simp [evalVar, MvPolynomial.algebraMap_eq]
      rw [hfac]
      exact Submodule.mem_sup_right (hY_mem r _)
  intro P _
  have hP := krs_mvPoly_mem_span_box hm hcol P
  refine Submodule.span_le.mpr ?_ hP
  rintro _ ⟨e, rfl⟩
  exact hbox_mem e

/-- **Step 6 (Algebraic independence of `Y_1, ..., Y_m` in every characteristic)**:
`φ = MvPolynomial.aeval (krsPoly a)` is injective whenever the columns of `a` have pairwise
distinct entries. Proved by shifting `X_j ↦ a j j + T_j` and inspecting the lowest-degree
homogeneous component. -/
private lemma krs_aeval_injective {K : Type*} [Field K] {m : ℕ}
    {a : Fin m → Fin m → K} (hcol : ∀ j, Function.Injective (fun i ↦ a i j)) :
    Function.Injective (MvPolynomial.aeval (krsPoly a) :
      MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  by_contra hQne
  let shift : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
    MvPolynomial.aeval (fun j : Fin m ↦ MvPolynomial.X j + MvPolynomial.C (a j j))
  have hshiftQ : shift (MvPolynomial.aeval (krsPoly a) Q) = 0 := by rw [hQ, map_zero]
  have hcomp : shift (MvPolynomial.aeval (krsPoly a) Q) =
      MvPolynomial.aeval (fun i ↦ shift (krsPoly a i)) Q := by
    rw [← AlgHom.comp_apply]
    congr 1; ext i; simp
  rw [hcomp] at hshiftQ
  let lam : Fin m → K := fun i ↦ ∏ k ∈ Finset.univ.erase i, (a k k - a i k)
  have hlam_ne : ∀ i : Fin m, lam i ≠ 0 := fun i ↦ by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    exact sub_ne_zero.mpr fun hEq ↦ (Finset.ne_of_mem_erase hk) (hcol k hEq)
  have hshiftY : ∀ i : Fin m, ∃ H : MvPolynomial (Fin m) K,
      (∀ s ∈ H.support, 2 ≤ s.sum fun _ k ↦ k) ∧
      shift (krsPoly a i) = MvPolynomial.C (lam i) * MvPolynomial.X i + H := by
    intro i
    have hprod_eq : shift (krsPoly a i) =
        MvPolynomial.X i *
          ∏ k ∈ Finset.univ.erase i, (MvPolynomial.X k + MvPolynomial.C (a k k - a i k)) := by
      simp only [krsPoly, map_prod, map_sub, shift, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · refine Finset.prod_congr rfl fun k _ ↦ by ring
    let P := ∏ k ∈ Finset.univ.erase i, (MvPolynomial.X k + MvPolynomial.C (a k k - a i k))
    have hP0 : P.coeff 0 = lam i := by
      rw [← MvPolynomial.constantCoeff_eq, map_prod]
      simp [lam]
    let P_hi := P - MvPolynomial.C (lam i)
    refine ⟨MvPolynomial.X i * P_hi, ?_, by rw [hprod_eq]; dsimp only [P_hi]; ring⟩
    intro s hs
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    have hs₁_eq : s₁ = Finsupp.single i 1 := by
      rw [show (MvPolynomial.X i : MvPolynomial (Fin m) K) = MvPolynomial.monomial
        (Finsupp.single i 1) 1 from rfl] at hs₁
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs₁)
    have hs₂_ne : s₂ ≠ 0 := by
      intro h0; subst h0
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, hP0, MvPolynomial.coeff_zero_C,
        sub_self] at hs₂
      exact hs₂ rfl
    have hs₂_pos : 1 ≤ s₂.sum fun _ k ↦ k := by
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hs₂_ne
      have hjpos : 1 ≤ s₂ j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      exact hjpos.trans (Finset.single_le_sum (f := fun x ↦ s₂ x) (fun _ _ ↦ Nat.zero_le _) hj)
    have hsum_add : (s₁ + s₂).sum (fun _ k ↦ k) = (s₁.sum fun _ k ↦ k) + (s₂.sum fun _ k ↦ k) := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rw [hsum_add, hs₁_eq, Finsupp.sum_single_index rfl]
    omega
  choose H hH_deg hH_eq using hshiftY
  have hpow_hi : ∀ (A B : MvPolynomial (Fin m) K) (d₁ d₂ : ℕ),
      (∀ s ∈ A.support, d₁ ≤ s.sum fun _ k ↦ k) →
      (∀ s ∈ B.support, d₂ ≤ s.sum fun _ k ↦ k) →
      ∀ s ∈ (A * B).support, d₁ + d₂ ≤ s.sum fun _ k ↦ k := by
    intro A B d₁ d₂ hA hB s hs
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact Nat.add_le_add (hA s₁ hs₁) (hB s₂ hs₂)
  have hterm_decomp : ∀ (e : Fin m →₀ ℕ), ∃ Rpoly : MvPolynomial (Fin m) K,
      (∀ s ∈ Rpoly.support, (e.sum fun _ k ↦ k) < s.sum fun _ k ↦ k) ∧
      (∏ i : Fin m, (shift (krsPoly a i)) ^ (e i)) =
        MvPolynomial.monomial e (∏ i : Fin m, (lam i) ^ (e i)) + Rpoly := by
    intro e
    have hsingle : ∀ (i : Fin m) (n : ℕ), ∃ Rpoly : MvPolynomial (Fin m) K,
        (∀ s ∈ Rpoly.support, n < s.sum fun _ k ↦ k) ∧
        (shift (krsPoly a i)) ^ n =
          MvPolynomial.monomial (Finsupp.single i n) ((lam i) ^ n) + Rpoly := by
      intro i n
      induction n with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ n ih =>
        obtain ⟨Rpoly, hRdeg, hReq⟩ := ih
        rw [pow_succ, hReq, hH_eq i]
        let L := MvPolynomial.C (lam i) * (MvPolynomial.X i : MvPolynomial (Fin m) K)
        let M₀ := MvPolynomial.monomial (Finsupp.single i n) ((lam i) ^ n)
        refine ⟨M₀ * H i + Rpoly * L + Rpoly * H i, ?_, ?_⟩
        · intro s hs
          have hsub := Finset.mem_union.mp (MvPolynomial.support_add hs)
          have hM₀_deg : ∀ u ∈ M₀.support, n ≤ u.sum fun _ k ↦ k := fun u hu ↦ by
            have hu_eq : u = Finsupp.single i n :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
            rw [hu_eq, Finsupp.sum_single_index rfl]
          have hL_deg : ∀ u ∈ L.support, 1 ≤ u.sum fun _ k ↦ k := fun u hu ↦ by
            have hL_eq : L = MvPolynomial.monomial (Finsupp.single i 1) (lam i) := by
              simp [L, MvPolynomial.X, MvPolynomial.C_mul_monomial]
            rw [hL_eq] at hu
            have hu_eq : u = Finsupp.single i 1 :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
            rw [hu_eq, Finsupp.sum_single_index rfl]
          rcases hsub with h12 | h3
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
            · have := hpow_hi M₀ (H i) n 2 hM₀_deg (hH_deg i) s h1; omega
            · have := hpow_hi Rpoly L (n + 1) 1 (fun u hu ↦ hRdeg u hu) hL_deg s h2; omega
          · have := hpow_hi Rpoly (H i) (n + 1) 2 (fun u hu ↦ hRdeg u hu) (hH_deg i) s h3; omega
        · have hLM : M₀ * L =
              MvPolynomial.monomial (Finsupp.single i (n + 1)) ((lam i) ^ (n + 1)) := by
            simp only [M₀, L, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.monomial_mul_monomial, ← Finsupp.single_add, pow_succ]
          rw [← hLM]; ring
    have hsum_single : ∀ T : Finset (Fin m),
        (∑ j ∈ T, Finsupp.single j (e j)).sum (fun _ k ↦ k) = ∑ j ∈ T, e j := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert x T hx ihT =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, ihT]
    have hprod_S : ∀ S : Finset (Fin m), ∃ Rpoly : MvPolynomial (Fin m) K,
        (∀ s ∈ Rpoly.support, (∑ i ∈ S, e i) < s.sum fun _ k ↦ k) ∧
        (∏ i ∈ S, (shift (krsPoly a i)) ^ (e i)) =
          MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i (e i))
            (∏ i ∈ S, (lam i) ^ (e i)) + Rpoly := by
      intro S
      induction S using Finset.induction with
      | empty => exact ⟨0, by simp, by simp⟩
      | insert i S hi ihS =>
        obtain ⟨R₁, hR₁, hEq₁⟩ := hsingle i (e i)
        obtain ⟨R₂, hR₂, hEq₂⟩ := ihS
        let M₁ := MvPolynomial.monomial (Finsupp.single i (e i)) ((lam i) ^ (e i))
        let M₂ := MvPolynomial.monomial (∑ j ∈ S, Finsupp.single j (e j))
          (∏ j ∈ S, (lam j) ^ (e j))
        refine ⟨M₁ * R₂ + R₁ * M₂ + R₁ * R₂, ?_, ?_⟩
        · intro s hs
          have hM₁ : ∀ u ∈ M₁.support, e i ≤ u.sum fun _ k ↦ k := fun u hu ↦ by
            have hu_eq : u = Finsupp.single i (e i) :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
            rw [hu_eq, Finsupp.sum_single_index rfl]
          have hM₂ : ∀ u ∈ M₂.support, (∑ j ∈ S, e j) ≤ u.sum fun _ k ↦ k := fun u hu ↦ by
            have hu_eq : u = ∑ j ∈ S, Finsupp.single j (e j) :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
            rw [hu_eq, hsum_single S]
          rw [Finset.sum_insert hi]
          rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h12 | h3
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
            · have := hpow_hi M₁ R₂ (e i) ((∑ j ∈ S, e j) + 1) hM₁ (fun u hu ↦ hR₂ u hu) s h1
              omega
            · have := hpow_hi R₁ M₂ (e i + 1) (∑ j ∈ S, e j) (fun u hu ↦ hR₁ u hu) hM₂ s h2
              omega
          · have := hpow_hi R₁ R₂ (e i + 1) ((∑ j ∈ S, e j) + 1)
              (fun u hu ↦ hR₁ u hu) (fun u hu ↦ hR₂ u hu) s h3
            omega
        · rw [Finset.prod_insert hi, hEq₁, hEq₂, Finset.sum_insert hi, Finset.prod_insert hi]
          have hMM : M₁ * M₂ = MvPolynomial.monomial
              (Finsupp.single i (e i) + ∑ j ∈ S, Finsupp.single j (e j))
              ((lam i) ^ (e i) * ∏ j ∈ S, (lam j) ^ (e j)) := by
            simp [M₁, M₂]
          rw [← hMM]; ring
    obtain ⟨Rpoly, hRdeg, hReq⟩ := hprod_S Finset.univ
    have he_eq : (∑ i : Fin m, Finsupp.single i (e i)) = e := by
      rw [← Finsupp.sum_fintype e (fun i k ↦ Finsupp.single i k) (fun _ ↦ Finsupp.single_zero _)]
      exact Finsupp.sum_single e
    have hdeg_eq : (∑ i : Fin m, e i) = e.sum fun _ k ↦ k := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [he_eq] at hReq
    rw [hdeg_eq] at hRdeg
    exact ⟨Rpoly, hRdeg, hReq⟩
  have hQsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQne
  obtain ⟨e₀, he₀_mem, he₀_min⟩ :=
    Finset.exists_min_image Q.support (fun e ↦ e.sum fun _ k ↦ k) hQsupp
  have hcoeff0 : (MvPolynomial.aeval (fun i ↦ shift (krsPoly a i)) Q).coeff e₀ = 0 := by
    rw [hshiftQ]
    rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hcoeff0
  rw [MvPolynomial.coeff_sum] at hcoeff0
  have hsum_single :
      (∑ e ∈ Q.support,
        (MvPolynomial.C (Q.coeff e) * ∏ i : Fin m, (shift (krsPoly a i)) ^ (e i)).coeff e₀) =
      Q.coeff e₀ * ∏ i : Fin m, (lam i) ^ (e₀ i) := by
    rw [Finset.sum_eq_single e₀]
    · obtain ⟨Rpoly, hRdeg, hReq⟩ := hterm_decomp e₀
      simp only [hReq, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ↓reduceIte]
      have hR0 : (MvPolynomial.C (Q.coeff e₀) * Rpoly).coeff e₀ = 0 := by
        rw [MvPolynomial.coeff_C_mul]
        have hnot : e₀ ∉ Rpoly.support := fun h ↦ lt_irrefl _ (hRdeg e₀ h)
        rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
      rw [hR0, add_zero]
    · intro e he hne
      obtain ⟨Rpoly, hRdeg, hReq⟩ := hterm_decomp e
      have hmin : (e₀.sum fun _ k ↦ k) ≤ (e.sum fun _ k ↦ k) := he₀_min e he
      simp only [hReq, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, hne, ↓reduceIte, zero_add,
        MvPolynomial.coeff_C_mul]
      have hnot : e₀ ∉ Rpoly.support := fun h ↦ not_lt_of_ge hmin (hRdeg e₀ h)
      rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
    · intro hnot; exact absurd he₀_mem hnot
  have halg_eq : ∀ c : K, algebraMap K (MvPolynomial (Fin m) K) c = MvPolynomial.C c := fun _ ↦ rfl
  simp only [halg_eq] at hcoeff0
  rw [hsum_single] at hcoeff0
  have hQ_ne : Q.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀_mem
  have hlam_prod_ne : (∏ i : Fin m, (lam i) ^ (e₀ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hlam_ne i)
  exact mul_ne_zero hQ_ne hlam_prod_ne hcoeff0

/-- Algebraic degree bound via generic-fiber rank and integral closure: if `B` is a finite integral
extension of an integrally closed domain `R`, and a single nonzero `g : R` multiplies all of `B`
into `span_R (range gen)` for a finite family `gen : ι → B`, then every `α : B` has
`(minpoly R α).natDegree ≤ Fintype.card ι`. -/
private lemma minpoly_natDegree_le_of_smul_mem_span
    {R B ι : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B]
    [Fintype ι] (gen : ι → B) (g : R) (hg_ne : g ≠ 0)
    (hg : ∀ P : B, g • P ∈ Submodule.span R (Set.range gen)) (α : B) :
    (minpoly R α).natDegree ≤ Fintype.card ι := by
  classical
  let F := FractionRing R
  let L := FractionRing B
  have hRB_inj : Function.Injective (algebraMap R B) := FaithfulSMul.algebraMap_injective R B
  have hmap_nzd : ∀ y : nonZeroDivisors R,
      IsUnit (((algebraMap B L).comp (algebraMap R B)) y.1) := fun ⟨x, hx⟩ ↦ by
    have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
    have hval : algebraMap R B x ≠ 0 := (map_ne_zero_iff (algebraMap R B) hRB_inj).mpr hx0
    exact IsUnit.mk0 _ ((map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr hval)
  let fFL : F →+* L := IsLocalization.lift (M := nonZeroDivisors R)
    (g := (algebraMap B L).comp (algebraMap R B)) hmap_nzd
  let : Algebra F L := fFL.toAlgebra
  have hFL_compat : ∀ r : R, algebraMap F L (algebraMap R F r) =
      algebraMap B L (algebraMap R B r) := fun r ↦ IsLocalization.lift_eq hmap_nzd r
  let : Algebra R L :=
    { algebraMap := (algebraMap B L).comp (algebraMap R B)
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun r x ↦ by
        rw [← IsScalarTower.algebraMap_smul B r x, Algebra.smul_def]
        rfl }
  have : IsScalarTower R F L := ⟨fun r f x ↦ by
    change algebraMap F L (r • f) * x = r • (algebraMap F L f * x)
    rw [Algebra.smul_def, map_mul, hFL_compat, ← IsScalarTower.algebraMap_smul B r,
      Algebra.smul_def, mul_assoc]⟩
  have hB_denom : ∀ b₀ : B, b₀ ≠ 0 → ∃ (c : B) (r₀ : R), r₀ ≠ 0 ∧ b₀ * c = algebraMap R B r₀ := by
    intro b₀ hb₀
    have hint : IsIntegral R b₀ := Algebra.IsIntegral.isIntegral (R := R) b₀
    let p := minpoly R b₀
    have hp_mon : p.Monic := minpoly.monic hint
    have hp_ev : Polynomial.aeval b₀ p = 0 := minpoly.aeval R b₀
    have hp0_ne : p.coeff 0 ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
      have hq_mon : q.Monic := by
        have h1 : (Polynomial.X * q).Monic := hq ▸ hp_mon
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at h1
        exact h1
      have hq_ev : Polynomial.aeval b₀ q = 0 := by
        have hmul : b₀ * Polynomial.aeval b₀ q = 0 := by
          have : Polynomial.aeval b₀ (Polynomial.X * q) = 0 := hq ▸ hp_ev
          simpa using this
        exact (mul_eq_zero.mp hmul).resolve_left hb₀
      have hle : p.natDegree ≤ q.natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.min R b₀ hq_mon hq_ev)
      have hdeg_eq : p.natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_X_mul hq_mon.ne_zero]
      omega
    let q₁ : Polynomial R := p.divX
    have hp_split : p = Polynomial.X * q₁ + Polynomial.C (p.coeff 0) :=
      (Polynomial.X_mul_divX_add p).symm
    have hev_split : b₀ * Polynomial.aeval b₀ q₁ + algebraMap R B (p.coeff 0) = 0 := by
      have := congrArg (Polynomial.aeval b₀) hp_split
      rw [hp_ev] at this
      simpa using this.symm
    refine ⟨-Polynomial.aeval b₀ q₁, p.coeff 0, hp0_ne, ?_⟩
    linear_combination -hev_split
  let genL : ι → L := fun i ↦ algebraMap B L (gen i)
  have hspanL : Submodule.span F (Set.range genL) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨b₁, ⟨b₂, hb₂⟩⟩, hmk⟩ := IsLocalization.surj (nonZeroDivisors B) z
    dsimp only at hmk
    have hb₂_ne : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
    obtain ⟨c, r₀, hr₀_ne, hbc⟩ := hB_denom b₂ hb₂_ne
    have hmem_W : g • (b₁ * c) ∈ Submodule.span R (Set.range gen) := hg (b₁ * c)
    have hW_to_L : ∀ u ∈ Submodule.span R (Set.range gen),
        algebraMap B L u ∈ Submodule.span F (Set.range genL) := by
      intro u hu
      refine Submodule.span_induction (p := fun u _ ↦
        algebraMap B L u ∈ Submodule.span F (Set.range genL))
        (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun r x _ hx ↦ ?_) hu
      · obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, rfl⟩
      · have hsmul_L : algebraMap B L (r • x) = (algebraMap R F r) • algebraMap B L x := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hFL_compat]
        rw [hsmul_L]
        exact Submodule.smul_mem _ _ hx
    have h1 := hW_to_L _ hmem_W
    have hgr₀_ne : algebraMap R F (g * r₀) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
        (mul_ne_zero hg_ne hr₀_ne)
    have hz_eq : z = (algebraMap R F (g * r₀))⁻¹ • algebraMap B L (g • (b₁ * c)) := by
      have hmul_eq : algebraMap F L (algebraMap R F (g * r₀)) * z =
          algebraMap B L (g • (b₁ * c)) := by
        rw [hFL_compat, map_mul, map_mul, Algebra.smul_def, map_mul, ← hbc, map_mul, map_mul]
        calc algebraMap B L (algebraMap R B g) *
              (algebraMap B L b₂ * algebraMap B L c) * z
            = algebraMap B L (algebraMap R B g) *
              ((z * algebraMap B L b₂) * algebraMap B L c) := by ring
          _ = algebraMap B L (algebraMap R B g) *
              (algebraMap B L b₁ * algebraMap B L c) := by rw [hmk]
      have hFL_ne : algebraMap F L (algebraMap R F (g * r₀)) ≠ 0 :=
        (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr hgr₀_ne
      rw [Algebra.smul_def, map_inv₀, ← hmul_eq, ← mul_assoc, inv_mul_cancel₀ hFL_ne, one_mul]
    rw [hz_eq]
    exact Submodule.smul_mem _ _ h1
  have hcoe : ((Finset.univ.image genL : Finset L) : Set L) = Set.range genL := by
    simp [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have : Module.Finite F L := Module.Finite.of_fg_top ⟨Finset.univ.image genL, hcoe.symm ▸ hspanL⟩
  have hfinrank_le : Module.finrank F L ≤ Fintype.card ι := by
    have hle := finrank_span_le_card (R := F) (Set.range genL)
    rw [hspanL, finrank_top] at hle
    calc Module.finrank F L
        ≤ (Set.range genL).toFinset.card := by simpa [Set.toFinset_range] using hle
      _ ≤ Fintype.card ι := by rw [Set.toFinset_range]; exact Finset.card_image_le
  have hα_int : IsIntegral R α := Algebra.IsIntegral.isIntegral (R := R) α
  have hP_map : (minpoly R α).map (algebraMap R F) = minpoly F (algebraMap B L α) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions (R := R) (K := F) (L := L) hα_int).symm
  have hdeg_eq : (minpoly R α).natDegree = (minpoly F (algebraMap B L α)).natDegree := by
    rw [← hP_map, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R F)]
  rw [hdeg_eq]
  have : Algebra.IsIntegral F L := Algebra.IsIntegral.of_finite F L
  have hαL_int : IsIntegral F (algebraMap B L α) := Algebra.IsIntegral.isIntegral (R := F) _
  have hdim_le : Module.finrank F (IntermediateField.adjoin F {algebraMap B L α}) ≤
      Module.finrank F L :=
    Submodule.finrank_le (IntermediateField.adjoin F {algebraMap B L α}).toSubmodule
  rw [← IntermediateField.adjoin.finrank hαL_int]
  exact hdim_le.trans hfinrank_le

/-- **Kollár–Rónyai–Szabó Theorem 3.1** (`[MR1417348]`, `main.tex:521-525`):
for any field `K`, any integer `m ≥ 1`, any matrix `a : Fin m → Fin m → K` with pairwise distinct
entries in every column (`a i₁ j ≠ a i₂ j` for `i₁ ≠ i₂`), and any `b : Fin m → K`, any finite
set `S` of solutions `x : Fin m → K` to `∏ j, (x j - a i j) = b i` (`∀ i : Fin m`) has
cardinality at most `m!`. -/
theorem kollar_ronyai_szabo_card_solutions_le {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → Fin m → K) (hcol : ∀ j, Function.Injective (fun i ↦ a i j))
    (b : Fin m → K) (S : Finset (Fin m → K))
    (hS : ∀ x ∈ S, ∀ i : Fin m, ∏ j : Fin m, (x j - a i j) = b i) :
    S.card ≤ m.factorial := by
  classical
  -- Step 1: Embed `K ↪ K' := RatFunc K` so `α = ∑ j, X^j · X_j` separates distinct points of `S`.
  let K' := RatFunc K
  let ι : K →+* K' := algebraMap K K'
  have hι_inj : Function.Injective ι := ι.injective
  let a' : Fin m → Fin m → K' := fun i j ↦ ι (a i j)
  let b' : Fin m → K' := fun i ↦ ι (b i)
  have hcol' : ∀ j, Function.Injective (fun i ↦ a' i j) := fun j i₁ i₂ h ↦
    hcol j (hι_inj h)
  -- Step 2: Work over the polynomial subalgebra `R := φ.range ⊆ B = MvPolynomial (Fin m) K'`.
  let φ : MvPolynomial (Fin m) K' →ₐ[K'] MvPolynomial (Fin m) K' :=
    MvPolynomial.aeval (krsPoly a')
  have hφ_inj : Function.Injective φ := krs_aeval_injective hcol'
  let R : Subalgebra K' (MvPolynomial (Fin m) K') := φ.range
  let e : MvPolynomial (Fin m) K' ≃ₐ[K'] R := AlgEquiv.ofInjective φ hφ_inj
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : FaithfulSMul R (MvPolynomial (Fin m) K') :=
    (faithfulSMul_iff_algebraMap_injective R (MvPolynomial (Fin m) K')).mpr Subtype.val_injective
  -- Step 3: `B` is finite (hence integral) over `R`.
  have hB_fg : (⊤ : Submodule R (MvPolynomial (Fin m) K')).FG := by
    let box : Finset (MvPolynomial (Fin m) K') :=
      (Finset.univ : Finset (Fin m → Fin m)).image fun f ↦
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ (f j).1) (1 : K')
    refine ⟨box, eq_top_iff.mpr fun P _ ↦ ?_⟩
    have hP := krs_mvPoly_mem_span_box hm hcol' P
    refine Submodule.span_mono ?_ hP
    rintro _ ⟨f, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)
  have : Module.Finite R (MvPolynomial (Fin m) K') := Module.Finite.of_fg_top hB_fg
  -- Step 4 & 5: Apply Nakayama's lemma at `I₀ = (Y_1, ..., Y_m) ⊆ R` to `B / W`.
  let I₀ : Ideal R := Ideal.span (Set.range fun r : Fin m ↦
    (⟨krsPoly a' r, ⟨MvPolynomial.X r, by simp [φ]⟩⟩ : R))
  let W : Submodule R (MvPolynomial (Fin m) K') :=
    Submodule.span R (Set.range fun π : Equiv.Perm (Fin m) ↦ krsLagrangeProd a' π)
  have htop_le : (⊤ : Submodule R (MvPolynomial (Fin m) K')) ≤ W ⊔ (I₀ • ⊤) :=
    krs_top_le_permSpan_sup_idealSmul hm hcol'
  have hQ_fg : (⊤ : Submodule R (MvPolynomial (Fin m) K' ⧸ W)).FG := by
    have hmap_top : Submodule.map W.mkQ ⊤ = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact Submodule.mkQ_surjective W
    rw [← hmap_top]
    exact hB_fg.map W.mkQ
  have hQ_le : (⊤ : Submodule R (MvPolynomial (Fin m) K' ⧸ W)) ≤ I₀ • ⊤ := by
    intro q _
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective W q
    have hP := htop_le (Submodule.mem_top (x := P))
    rcases Submodule.mem_sup.mp hP with ⟨w, hw, z, hz, rfl⟩
    change W.mkQ (w + z) ∈ I₀ • ⊤
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, zero_add]
    have hmap : W.mkQ z ∈ Submodule.map W.mkQ (I₀ • ⊤) := Submodule.mem_map_of_mem hz
    rwa [Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective W)] at hmap
  obtain ⟨g, hg_sub, hg_kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I₀ ⊤ hQ_fg hQ_le
  have hg_ne : g ≠ 0 := by
    intro hg0
    subst hg0
    have hneg1 : (-1 : R) ∈ I₀ := by simpa using hg_sub
    let ev0 : R →+* K' := (MvPolynomial.eval (0 : Fin m → K')).comp e.symm.toRingHom
    have hle : I₀ ≤ RingHom.ker ev0 := by
      rw [Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      have hes : e.symm ⟨krsPoly a' r, ⟨MvPolynomial.X r, by simp [φ]⟩⟩ = MvPolynomial.X r := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        apply Subtype.ext
        change krsPoly a' r = φ (MvPolynomial.X r)
        simp [φ]
      change MvPolynomial.eval (0 : Fin m → K')
        (e.symm ⟨krsPoly a' r, ⟨MvPolynomial.X r, by simp [φ]⟩⟩) = 0
      rw [hes]
      simp
    have hev := hle hneg1
    change ev0 (-1) = 0 at hev
    rw [map_neg, map_one, neg_eq_zero] at hev
    exact one_ne_zero hev
  have hg_into_W : ∀ P : MvPolynomial (Fin m) K', g • P ∈ W := fun P ↦ by
    have h0 := hg_kill (W.mkQ P) Submodule.mem_top
    rw [← map_smul] at h0
    exact (Submodule.Quotient.mk_eq_zero W).mp h0
  -- Step 6 & 7: Separating linear form `α = ∑ j, C (RatFunc.X ^ j.1) * X j ∈ B` has
  -- `natDegree (minpoly R α) ≤ m!`.
  let α : MvPolynomial (Fin m) K' :=
    ∑ j : Fin m, MvPolynomial.C ((RatFunc.X : K') ^ j.1) * MvPolynomial.X j
  have hα_int : IsIntegral R α := Algebra.IsIntegral.isIntegral (R := R) α
  let P : Polynomial R := minpoly R α
  have hP_mon : P.Monic := minpoly.monic hα_int
  have hP_aeval : Polynomial.aeval α P = 0 := minpoly.aeval R α
  have hP_deg_le : P.natDegree ≤ m.factorial := by
    calc P.natDegree ≤ Fintype.card (Equiv.Perm (Fin m)) :=
          minpoly_natDegree_le_of_smul_mem_span (fun π : Equiv.Perm (Fin m) ↦ krsLagrangeProd a' π)
            g hg_ne hg_into_W α
      _ = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  -- Step 8: Evaluate `P` at `b'` to get a monic polynomial `pb ∈ K'[T]` of degree `≤ m!`.
  let evB : R →+* K' := (MvPolynomial.aeval b').toRingHom.comp e.symm.toRingHom
  let pb : Polynomial K' := P.map evB
  have hpb_mon : pb.Monic := hP_mon.map evB
  have hpb_ne : pb ≠ 0 := hpb_mon.ne_zero
  have hpb_deg : pb.natDegree ≤ m.factorial :=
    Polynomial.natDegree_map_le.trans hP_deg_le
  let sep : (Fin m → K) → K' := fun x ↦ ∑ j : Fin m, ι (x j) * (RatFunc.X : K') ^ j.1
  have hsep_inj : Function.Injective sep := by
    intro x y hxy
    have hpoly_eq : (∑ j : Fin m, Polynomial.C (x j) * (Polynomial.X : Polynomial K) ^ j.1) =
        ∑ j : Fin m, Polynomial.C (y j) * (Polynomial.X : Polynomial K) ^ j.1 := by
      apply RatFunc.algebraMap_injective K
      simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      simpa only [sep, ι, K', RatFunc.algebraMap_eq_C] using hxy
    funext j
    have hc := congrArg (fun q : Polynomial K ↦ Polynomial.lcoeff K j.1 q) hpoly_eq
    simp only [map_sum, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [Fin.val_ne_of_ne hkj.symm]) (by simp),
      Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [Fin.val_ne_of_ne hkj.symm]) (by simp)] at hc
    simpa using hc
  have hsep_root : ∀ x ∈ S, sep x ∈ pb.roots := by
    intro x hx
    rw [Polynomial.mem_roots hpb_ne, Polynomial.IsRoot.def]
    let evX : MvPolynomial (Fin m) K' →+* K' :=
      (MvPolynomial.aeval (fun j ↦ ι (x j))).toRingHom
    have hcomp_ev : evX.comp (algebraMap R (MvPolynomial (Fin m) K')) = evB := by
      ext r
      obtain ⟨q, rfl⟩ := e.surjective r
      have hsymm : e.symm (e q) = q := e.symm_apply_apply q
      change evX (φ q) = MvPolynomial.aeval b' (e.symm (e q))
      rw [hsymm]
      have hhom : evX.comp φ.toRingHom = (MvPolynomial.aeval b').toRingHom := by
        ext i
        · simp [evX, φ]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ,
            MvPolynomial.aeval_X, krsPoly, map_prod, map_sub, evX, MvPolynomial.aeval_C,
            Algebra.algebraMap_self, RingHom.id_apply, a', b']
          have hprod : (∏ j : Fin m, (ι (x j) - ι (a i j))) =
              ι (∏ j : Fin m, (x j - a i j)) := by
            rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ (map_sub ι _ _).symm
          rw [hprod, hS x hx i]
      exact congrArg (fun f : MvPolynomial (Fin m) K' →+* K' ↦ f q) hhom
    have hevα : evX α = sep x := by
      simp only [α, sep, evX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hzero : evX (Polynomial.aeval α P) = 0 := by rw [hP_aeval, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp_ev, hevα] at hzero
    simpa only [pb, Polynomial.eval_map] using hzero
  have hsub : S.image sep ⊆ pb.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr (hsep_root x hx)
  calc S.card = (S.image sep).card := (Finset.card_image_of_injective S hsep_inj).symm
    _ ≤ pb.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ pb.roots.card := Multiset.toFinset_card_le _
    _ ≤ pb.natDegree := Polynomial.card_roots' pb
    _ ≤ m.factorial := hpb_deg

end KollarRonyaiSzabo

end

end Papers.arxiv_2606_09785
