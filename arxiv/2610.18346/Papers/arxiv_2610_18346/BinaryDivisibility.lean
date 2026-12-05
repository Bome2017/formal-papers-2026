module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bhat, Enrico Carlini,
   Shreedevi K. Masuti, Ronnie Sebastian, "Waring rank of certain complete intersection forms",
   arXiv:2610.18346 (v1), https://arxiv.org/abs/2610.18346. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18346.BinaryAnnihilatorGenerators

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Non-Reduced Binary Annihilator Generators and Sylvester's Binary Waring Rank

Section 4.2 of Bhat–Carlini–Masuti–Sebastian (`arXiv:2610.18346v1`): replacement of the top-degree
complete-intersection generator of a binary form's apolar annihilator by a non-squarefree
homogeneous generator over an algebraically closed field of characteristic zero, and Sylvester's
binary Waring rank formula.

## Main declarations

* `Papers.«arxiv-2610.18346».exists_not_squarefree_generators_apolarAnnihilator_binary`,
  `Papers.«arxiv-2610.18346».waringRank_binary_eq_of_generators`.

## Source correspondence

* `main.tex` (`arXiv:2610.18346v1`), Sections 4.2 and 5:
  * `\label{lem:binary}` (lines 431–448):
    `exists_not_squarefree_generators_apolarAnnihilator_binary`.
  * `\label{eq:Sylvesters algo}` (lines 558–565): `waringRank_binary_eq_of_generators`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open MvPolynomial Finset RingTheory.Sequence

attribute [local instance] MvPolynomial.gradedAlgebra

section NonReducedBinary

private lemma irreducible_of_isHomogeneous_one {K : Type*} [Field K]
    {ℓ : MvPolynomial (Fin 2) K} (hℓ : ℓ.IsHomogeneous 1) (hℓ_ne : ℓ ≠ 0) : Irreducible ℓ := by
  have hℓ_nu : ¬ IsUnit ℓ := fun hu ↦ by
    obtain ⟨z, hz⟩ : ℓ ∣ 1 := hu.dvd
    have h1_hom : (ℓ * z).IsHomogeneous 0 := hz ▸ isHomogeneous_one (Fin 2) K
    have h1_ne : ℓ * z ≠ 0 := hz ▸ one_ne_zero
    have hz_hom := IsHomogeneous.of_mul_right h1_hom hℓ_ne
    have hdeg := (hℓ.mul hz_hom).inj_right h1_hom h1_ne
    omega
  refine ⟨hℓ_nu, fun a b hab ↦ ?_⟩
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hℓ_ne)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hℓ_ne)
  have ha_hom := IsHomogeneous.of_mul_left (hab ▸ hℓ) hb_ne
  have hb_hom := IsHomogeneous.of_mul_right (hab ▸ hℓ) ha_ne
  have hdeg := (ha_hom.mul hb_hom).inj_right (hab ▸ hℓ) (hab ▸ hℓ_ne)
  by_cases hda : a.totalDegree = 0
  · left
    have hc := totalDegree_eq_zero_iff_eq_C.mp hda
    exact hc ▸ (IsUnit.mk0 (a.coeff 0) (fun hc0 ↦ ha_ne (by rw [hc, hc0, map_zero]))).map C
  · right
    have hc := totalDegree_eq_zero_iff_eq_C.mp (by omega : b.totalDegree = 0)
    exact hc ▸ (IsUnit.mk0 (b.coeff 0) (fun hc0 ↦ hb_ne (by rw [hc, hc0, map_zero]))).map C

private lemma rootMultiplicity_wronskian_le_sub_one {K : Type*} [Field K] [CharZero K]
    {P Q : Polynomial K} {r : K} (hP : P ≠ 0) (hrP : P.eval r = 0) (hrQ : Q.eval r ≠ 0) :
    (P.derivative * Q - P * Q.derivative).rootMultiplicity r + 1 ≤ P.rootMultiplicity r := by
  let m := P.rootMultiplicity r
  have hm_pos : 1 ≤ m := (Polynomial.rootMultiplicity_pos hP).mpr hrP
  obtain ⟨U, hP_eq⟩ := Polynomial.pow_rootMultiplicity_dvd P r
  have hU_r : U.eval r ≠ 0 := fun hUr ↦ by
    obtain ⟨V, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hUr
    have hdvd : (Polynomial.X - Polynomial.C r) ^ (m + 1) ∣ P := ⟨V, by
      rw [hP_eq, pow_succ]; ring⟩
    exact absurd ((Polynomial.le_rootMultiplicity_iff hP).mpr hdvd) (by omega)
  have hW_eq : P.derivative * Q - P * Q.derivative =
      (Polynomial.X - Polynomial.C r) ^ (m - 1) *
        (Polynomial.C (m : K) * U * Q +
          (Polynomial.X - Polynomial.C r) * (U.derivative * Q - U * Q.derivative)) := by
    have hm_succ : P.rootMultiplicity r = (m - 1) + 1 := by dsimp only [m]; omega
    have hP_eq' : P = (Polynomial.X - Polynomial.C r) ^ ((m - 1) + 1) * U := by
      rwa [← hm_succ]
    conv_lhs => rw [hP_eq']
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one, pow_succ]
    have hm_cast : (((m - 1 + 1 : ℕ)) : K) = (m : K) := congrArg Nat.cast hm_succ.symm
    have hm_sub : m - 1 + 1 - 1 = m - 1 := by omega
    rw [hm_cast, hm_sub]
    ring
  have hsub_ne : (Polynomial.X - Polynomial.C r : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have hW_ne : P.derivative * Q - P * Q.derivative ≠ 0 := fun hW0 ↦ by
    have hfac0 : Polynomial.C (m : K) * U * Q +
        (Polynomial.X - Polynomial.C r) * (U.derivative * Q - U * Q.derivative) = 0 :=
      (mul_eq_zero.mp (hW_eq.symm.trans hW0)).resolve_left (pow_ne_zero (m - 1) hsub_ne)
    have hev := congrArg (Polynomial.eval r) hfac0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero, Polynomial.eval_zero] at hev
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hU_r) hrQ hev
  by_contra hgt
  obtain ⟨V, hV⟩ := (Polynomial.le_rootMultiplicity_iff hW_ne).mp
    (by omega : m ≤ (P.derivative * Q - P * Q.derivative).rootMultiplicity r)
  have hm_succ : m = (m - 1) + 1 := by omega
  have hsub_ne : (Polynomial.X - Polynomial.C r : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have hcancel : Polynomial.C (m : K) * U * Q +
      (Polynomial.X - Polynomial.C r) * (U.derivative * Q - U * Q.derivative) =
      (Polynomial.X - Polynomial.C r) * V :=
    mul_left_cancel₀ (pow_ne_zero (m - 1) hsub_ne) (by
      calc (Polynomial.X - Polynomial.C r) ^ (m - 1) *
              (Polynomial.C (m : K) * U * Q +
                (Polynomial.X - Polynomial.C r) * (U.derivative * Q - U * Q.derivative))
          = P.derivative * Q - P * Q.derivative := hW_eq.symm
        _ = (Polynomial.X - Polynomial.C r) ^ m * V := hV
        _ = (Polynomial.X - Polynomial.C r) ^ (m - 1) * ((Polynomial.X - Polynomial.C r) * V) := by
            conv_lhs => enter [1, 2]; rw [hm_succ]
            rw [pow_succ]; ring)
  have hev := congrArg (Polynomial.eval r) hcancel
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, sub_self, zero_mul, add_zero] at hev
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hU_r) hrQ hev

private lemma span_pair_sub_mul_eq {K : Type*} [Field K]
    (g₀ m g₁ : MvPolynomial (Fin 2) K) {lam : K} (hlam : lam ≠ 0) :
    Ideal.span ({g₀, m * g₀ - C lam * g₁} : Set (MvPolynomial (Fin 2) K)) =
      Ideal.span ({g₀, g₁} : Set (MvPolynomial (Fin 2) K)) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro r (rfl | rfl)
    · exact Ideal.subset_span (Or.inl rfl)
    · exact Ideal.sub_mem _
        (Ideal.mul_mem_left _ m (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_left _ (C lam) (Ideal.subset_span (Or.inr rfl)))
  · rintro r (rfl | hr)
    · exact Ideal.subset_span (Or.inl rfl)
    · rw [hr]
      let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {g₀, m * g₀ - C lam * g₁}
      change g₁ ∈ I
      have hid : g₁ = C lam⁻¹ * (m * g₀ - (m * g₀ - C lam * g₁)) := by
        rw [sub_sub_cancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam, map_one, one_mul]
      rw [hid]
      exact Ideal.mul_mem_left I (C lam⁻¹) (Ideal.sub_mem I
        (Ideal.mul_mem_left I m (Ideal.subset_span (Or.inl rfl)))
        (Ideal.subset_span (Or.inr rfl)))

private lemma exists_not_squarefree_of_coprime_fin2 {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {g₀ g₁ : MvPolynomial (Fin 2) K} {d₀ d₁ : ℕ}
    (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁)
    (hd₀ : 1 ≤ d₀) (hd₀_le : d₀ ≤ d₁) (hd₁ : 2 ≤ d₁)
    (hreg : IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁]) :
    ∃ h : MvPolynomial (Fin 2) K,
      h.IsHomogeneous d₁ ∧ ¬ Squarefree h ∧
      IsRegular (MvPolynomial (Fin 2) K) [g₀, h] ∧
      Ideal.span {g₀, h} = Ideal.span {g₀, g₁} := by
  classical
  have finset_sum_coeff_poly : ∀ (s : Finset (Fin 2 →₀ ℕ))
      (f : (Fin 2 →₀ ℕ) → Polynomial K) (k : ℕ),
      (∑ e ∈ s, f e).coeff k = ∑ e ∈ s, (f e).coeff k := fun s f k ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  by_cases hsq1 : Squarefree g₁
  · have hofFn : List.ofFn ![g₀, g₁] = [g₀, g₁] := by simp [List.ofFn_succ]
    have hpos := pos_deg_of_isRegular_mvPolynomial (hofFn ▸ hreg) (a := ![d₀, d₁]) fun i ↦ by
      fin_cases i <;> simpa using ‹_›
    have hg₀_ne : g₀ ≠ 0 := (hpos 0).1
    have hg₁_ne : g₁ ≠ 0 := (hpos 1).1
    have hex_c : ∃ c : K, eval ![1, c] g₁ ≠ 0 := by
      let R1 : Polynomial K := aeval (![1, Polynomial.X] : Fin 2 → Polynomial K) g₁
      have hR1_ne : R1 ≠ 0 := fun h0 ↦ by
        apply hg₁_ne; refine MvPolynomial.ext _ _ fun e ↦ ?_
        by_cases hdeg_e : e 0 + e 1 = d₁
        · have hc := congrArg (fun p : Polynomial K ↦ p.coeff (e 1)) h0
          dsimp only [R1] at hc
          rw [g₁.as_sum, map_sum, finset_sum_coeff_poly] at hc
          by_cases hes : e ∈ g₁.support
          · rw [Finset.sum_eq_single e] at hc
            · simpa [aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
            · intro e' he' hne
              have hd' : e' 0 + e' 1 = d₁ := by
                have := hg₁ (mem_support_iff.mp he')
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
              have he1_ne : e' 1 ≠ e 1 := fun h1 ↦ hne (Finsupp.ext fun j ↦ by
                fin_cases j <;> simp [h1]; omega)
              simp [aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm he1_ne]
            · intro hnot; exact absurd hes hnot
          · exact notMem_support_iff.mp hes
        · by_contra hne0
          have := hg₁ hne0
          exact hdeg_e (by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset R1.roots.toFinset
      refine ⟨c, fun hev0 ↦ hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR1_ne).mpr ?_))⟩
      have hcomp_all : ∀ q : MvPolynomial (Fin 2) K,
          Polynomial.eval c (aeval (![1, Polynomial.X] : Fin 2 → Polynomial K) q) =
            eval ![1, c] q := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C _ => simp
        | add _ _ ihp ihq => rw [map_add, map_add, Polynomial.eval_add, ihp, ihq]
        | mul_X _ j ih => rw [map_mul, map_mul, Polynomial.eval_mul, ih]; fin_cases j <;> simp
      exact (hcomp_all g₁).trans hev0
    obtain ⟨c, hc⟩ := hex_c
    obtain ⟨ℓ₀, hℓ₀_hom, hℓ₀_ne, hℓ₀_dvd⟩ := exists_linearForm_dvd_fin2 hg₀ hd₀
    let g₀' : MvPolynomial (Fin 2) K := ℓ₀ ^ (d₁ - d₀) * g₀
    have hg₀'_hom : g₀'.IsHomogeneous d₁ := by
      simpa [Nat.sub_add_cancel hd₀_le] using (hℓ₀_hom.pow (d₁ - d₀)).mul hg₀
    have hg₀'_ne : g₀' ≠ 0 := mul_ne_zero (pow_ne_zero _ hℓ₀_ne) hg₀_ne
    have hspan_eq : ∀ lam : K, lam ≠ 0 →
        Ideal.span {g₀, g₀' - C lam * g₁} = Ideal.span {g₀, g₁} := fun lam hlam ↦
      span_pair_sub_mul_eq g₀ (ℓ₀ ^ (d₁ - d₀)) g₁ hlam
    have hreg_of_lam : ∀ lam : K, lam ≠ 0 →
        IsRegular (MvPolynomial (Fin 2) K) [g₀, g₀' - C lam * g₁] := fun lam hlam ↦ by
      refine isRegular_fin2_of_coprime hg₀ (hg₀'_hom.sub (hg₁.C_mul lam)) hd₀ (by omega)
        hg₀_ne (fun p hp hp0 hph ↦ ?_)
      · have hpg₁ : p ∣ g₁ := by
          obtain ⟨q₀, hq₀⟩ := hp0
          have hdvd_cg₁ : p ∣ C lam * g₁ := by
            have hdvd1 : p ∣ g₀' - (g₀' - C lam * g₁) := by
              obtain ⟨qh, hqh⟩ := hph
              exact ⟨ℓ₀ ^ (d₁ - d₀) * q₀ - qh, by
                calc g₀' - (g₀' - C lam * g₁)
                    = ℓ₀ ^ (d₁ - d₀) * (p * q₀) - p * qh := by rw [← hq₀, ← hqh]
                  _ = p * (ℓ₀ ^ (d₁ - d₀) * q₀ - qh) := by ring⟩
            rwa [sub_sub_cancel] at hdvd1
          exact ((IsUnit.mk0 lam hlam).map C).dvd_mul_left.mp hdvd_cg₁
        have hw_mod := hreg.toIsWeaklyRegular.regular_mod_prev 1 (by simp)
        rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hw_mod
        simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
          List.getElem_cons_zero] at hw_mod
        have hI0 : Ideal.ofList [g₀] • (⊤ : Ideal (MvPolynomial (Fin 2) K)) =
            Ideal.span {g₀} := by simp [Ideal.ofList]
        rw [hI0] at hw_mod
        obtain ⟨u₀, hu₀⟩ := hp0; obtain ⟨u₁, hu₁⟩ := hpg₁
        obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp
          (hw_mod u₀ (Ideal.mem_span_singleton.mpr
            ⟨u₁, by rw [smul_eq_mul, hu₀, hu₁]; ring⟩))
        have hpv1 : p * v = 1 := mul_left_cancel₀ hg₀_ne (by
          calc g₀ * (p * v) = p * (g₀ * v) := by ring
            _ = p * u₀ := by rw [hv]
            _ = g₀ := hu₀.symm
            _ = g₀ * 1 := (mul_one g₀).symm)
        exact hp.not_isUnit (IsUnit.of_mul_eq_one v hpv1)
    let τ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval ![X 0, X 1 + C c * X 0]
    let τinv : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval ![X 0, X 1 - C c * X 0]
    have hτ_inv : ∀ q : MvPolynomial (Fin 2) K, τinv (τ q) = q := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => simp [τ, τinv]
      | add p q ihp ihq => simp [τ, τinv, ihp, ihq]
      | mul_X p j ih => fin_cases j <;> simp [τ, τinv, ih]
    have hτ_τinv : ∀ q : MvPolynomial (Fin 2) K, τ (τinv q) = q := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => simp [τ, τinv]
      | add p q ihp ihq => simp [τ, τinv, ihp, ihq]
      | mul_X p j ih => fin_cases j <;> simp [τ, τinv, ih]
    have hτ_hom : ∀ {q : MvPolynomial (Fin 2) K} {m : ℕ},
        q.IsHomogeneous m → (τ q).IsHomogeneous m := fun {q m} hq ↦ by
      conv_lhs => rw [q.as_sum, map_sum]
      refine IsHomogeneous.sum _ _ _ fun e he ↦ ?_
      have hdeg_e : e 0 + e 1 = m := by
        have := hq (mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
      dsimp only [τ]
      rw [aeval_monomial, Finsupp.prod_fintype e _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq]
      have h1 : (X 1 + C c * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
        (isHomogeneous_X K 1).add ((isHomogeneous_X K 0).C_mul c)
      simpa [one_mul, hdeg_e] using ((isHomogeneous_X_pow 0 (e 0)).mul (h1.pow (e 1))).C_mul _
    have hτ_eval : ∀ (q : MvPolynomial (Fin 2) K) (x y : K),
        eval ![x, y] (τ q) = eval ![x, y + c * x] q := fun q x y ↦ by
      dsimp only [τ]; induction q using MvPolynomial.induction_on with
      | C a => simp | add p q ihp ihq => simp [ihp, ihq] | mul_X p j ih => fin_cases j <;> simp [ih]
    let dehomog1 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
      aeval (![Polynomial.X, 1] : Fin 2 → Polynomial K)
    have hdeh_eval : ∀ (q : MvPolynomial (Fin 2) K) (r : K),
        (dehomog1 q).eval r = eval ![r, 1] q := fun q r ↦ by
      dsimp only [dehomog1]; induction q using MvPolynomial.induction_on with
      | C a => simp | add p q ihp ihq => simp [ihp, ihq] | mul_X p j ih => fin_cases j <;> simp [ih]
    have hdeh_coeff : ∀ {q : MvPolynomial (Fin 2) K} {m : ℕ} (hq : q.IsHomogeneous m) (k : ℕ),
        (dehomog1 q).coeff k = q.coeff (Finsupp.single 0 k + Finsupp.single 1 (m - k)) := by
      intro q m hq k; dsimp only [dehomog1]
      conv_lhs => rw [q.as_sum, map_sum, finset_sum_coeff_poly]
      by_cases hkm : k ≤ m
      · let e₀ := Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (m - k)
        by_cases he₀ : e₀ ∈ q.support
        · rw [Finset.sum_eq_single e₀]
          · simp [e₀, aeval_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro e he hne
            have hdeg_e : e 0 + e 1 = m := by
              have := hq (mem_support_iff.mp he)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
            have he0_ne : e 0 ≠ k := fun h0 ↦ hne (Finsupp.ext fun j ↦ by
              fin_cases j <;> simp [e₀, h0]; omega)
            simp [aeval_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm he0_ne]
          · intro hnot; exact absurd he₀ hnot
        · rw [notMem_support_iff.mp he₀]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hdeg_e : e 0 + e 1 = m := by
            have := hq (mem_support_iff.mp he)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
          have he0_ne : e 0 ≠ k := fun h0 ↦ he₀ (by
            convert he using 1; ext j; fin_cases j <;> simp [e₀, h0]; omega)
          simp [aeval_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm he0_ne]
      · rw [notMem_support_iff.mp (fun hm ↦ by
          have := hq (mem_support_iff.mp hm)
          simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this; omega)]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hdeg_e : e 0 + e 1 = m := by
          have := hq (mem_support_iff.mp he)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
        simp [aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, show k ≠ e 0 by omega]
    have hdeh_ne : ∀ {q : MvPolynomial (Fin 2) K} {m : ℕ},
        q.IsHomogeneous m → q ≠ 0 → dehomog1 q ≠ 0 := fun {q m} hq hq0 h0 ↦ by
      apply hq0; refine MvPolynomial.ext _ _ fun e ↦ ?_
      by_cases hdeg_e : e 0 + e 1 = m
      · have hc := congrArg (fun p : Polynomial K ↦ p.coeff (e 0)) h0
        rw [Polynomial.coeff_zero, hdeh_coeff hq (e 0)] at hc
        refine (congrArg q.coeff (Finsupp.ext fun j ↦ ?_)).trans hc
        fin_cases j <;> simp; omega
      · by_contra hne0
        have := hq hne0
        exact hdeg_e (by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this)
    have hnsq_of_sq_dvd : ∀ {q : MvPolynomial (Fin 2) K} {m : ℕ},
        q.IsHomogeneous m → q ≠ 0 → ∀ r : K, (Polynomial.X - Polynomial.C r) ^ 2 ∣ dehomog1 q →
        ¬ Squarefree q := fun {q m} hq hq0 r ⟨u, hu⟩ hsq ↦ by
      obtain ⟨w, hw⟩ := linearForm_dvd_of_eval_eq_zero hq r (by rw [← hdeh_eval, hu]; simp)
      have hw_hom0 := IsHomogeneous.of_mul_right (hw ▸ hq) (left_ne_zero_of_mul (hw ▸ hq0))
      have hlin_hom : (X 0 - C r * X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
        (isHomogeneous_X K 0).sub ((isHomogeneous_X K 1).C_mul r)
      have hw_deg : 1 + w.totalDegree = m :=
        (hlin_hom.mul hw_hom0).inj_right (hw ▸ hq) (hw ▸ hq0)
      have hw_hom : w.IsHomogeneous (m - 1) := by convert hw_hom0; omega
      have hdeh_w : dehomog1 w = (Polynomial.X - Polynomial.C r) * u :=
        mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r) (by
          have h1 : dehomog1 q = (Polynomial.X - Polynomial.C r) * dehomog1 w := by
            rw [hw, map_mul]; congr 1; simp [dehomog1]
          rw [← h1, hu]; ring)
      obtain ⟨v, hv⟩ := linearForm_dvd_of_eval_eq_zero hw_hom r (by rw [← hdeh_eval, hdeh_w]; simp)
      obtain ⟨z, hz⟩ : (X 0 - C r * X 1 : MvPolynomial (Fin 2) K) ∣ 1 :=
        (hsq (X 0 - C r * X 1) ⟨v, by rw [hw, hv]; ring⟩).dvd
      have := congrArg (eval ![r, 1]) hz; simp at this
    let f₀' := τ g₀'; let f₁ := τ g₁
    have hf₀'_hom : f₀'.IsHomogeneous d₁ := hτ_hom hg₀'_hom
    have hf₁_hom : f₁.IsHomogeneous d₁ := hτ_hom hg₁
    have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hg₁_ne (by
      have := congrArg τinv h0; simpa [f₁, hτ_inv] using this)
    have hf₁_sq : Squarefree f₁ := fun u ⟨v, hv⟩ ↦ by
      have hu := (hsq1 (τinv u) ⟨τinv v, by
        have := congrArg τinv hv; simp only [f₁, map_mul, hτ_inv] at this; exact this⟩).map
        τ.toRingHom
      change IsUnit (τ (τinv u)) at hu
      rwa [hτ_τinv] at hu
    have hf₁_10 : eval ![1, 0] f₁ ≠ 0 := by simpa [f₁, hτ_eval] using hc
    let P : Polynomial K := dehomog1 f₀'; let Q : Polynomial K := dehomog1 f₁
    have hQ_cd1 : Q.coeff d₁ = eval ![1, 0] f₁ := by
      rw [hdeh_coeff hf₁_hom, Nat.sub_self, Finsupp.single_zero, add_zero, eval_eq]
      by_cases hs : Finsupp.single (0 : Fin 2) d₁ ∈ f₁.support
      · rw [Finset.sum_eq_single (Finsupp.single 0 d₁)]
        · simp [Finsupp.support_single, show d₁ ≠ 0 by omega]
        · intro e he hne
          have hdeg_e : e 0 + e 1 = d₁ := by
            have := hf₁_hom (mem_support_iff.mp he)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
          have he1_pos : 0 < e 1 := by
            by_contra h0
            have he10 : e 1 = 0 := by omega
            exact hne (Finsupp.ext fun j ↦ by fin_cases j <;> simp [he10]; omega)
          have hmem1 : (1 : Fin 2) ∈ e.support := Finsupp.mem_support_iff.mpr he1_pos.ne'
          rw [Finset.prod_eq_zero hmem1 (by simp [zero_pow he1_pos.ne']), mul_zero]
        · intro hnot; exact absurd hs hnot
      · rw [notMem_support_iff.mp hs]; symm
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hdeg_e : e 0 + e 1 = d₁ := by
          have := hf₁_hom (mem_support_iff.mp he)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
        have he1_pos : 0 < e 1 := by
          by_contra h0
          have he10 : e 1 = 0 := by omega
          exact hs (by convert he using 1; ext j; fin_cases j <;> simp [he10]; omega)
        have hmem1 : (1 : Fin 2) ∈ e.support := Finsupp.mem_support_iff.mpr he1_pos.ne'
        rw [Finset.prod_eq_zero hmem1 (by simp [zero_pow he1_pos.ne']), mul_zero]
    have hQ_deg : Q.natDegree = d₁ := by
      refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hdeh_coeff hf₁_hom, notMem_support_iff.mp (fun hm ↦ by
          have := hf₁_hom (mem_support_iff.mp hm)
          simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this; omega)]) ?_
      exact Polynomial.le_natDegree_of_ne_zero (hQ_cd1 ▸ hf₁_10)
    have hQ_sq : Squarefree Q := by
      intro q ⟨u, hu⟩; by_contra hnu
      have hq_ne : q ≠ 0 := fun hq0 ↦ by
        rw [hq0, zero_mul, zero_mul] at hu
        rw [hu] at hQ_deg; simp at hQ_deg; omega
      have hq_deg : 1 ≤ q.natDegree := by
        by_contra h0
        have hq0 : q.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0] at hnu hq_ne
        exact hnu ((IsUnit.mk0 (q.coeff 0) (by simpa using hq_ne)).map Polynomial.C)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (by
        rw [Polynomial.degree_eq_natDegree hq_ne]; exact Nat.cast_ne_zero.mpr (by omega))
      obtain ⟨v, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      dsimp only [Q] at hu
      exact hnsq_of_sq_dvd hf₁_hom hf₁_ne r ⟨v ^ 2 * u, by rw [hu]; ring⟩ hf₁_sq
    have hPQ_cop : ∀ r : K, ¬ (P.eval r = 0 ∧ Q.eval r = 0) := fun r ⟨hrP, hrQ⟩ ↦ by
      rw [hdeh_eval] at hrP hrQ
      let ℓr : MvPolynomial (Fin 2) K := τinv (X 0 - C r * X 1)
      have hℓr_dvd_g₀' : ℓr ∣ g₀' := by
        obtain ⟨w, hw⟩ := linearForm_dvd_of_eval_eq_zero hf₀'_hom r hrP
        exact ⟨τinv w, by have := congrArg τinv hw; simpa [f₀', hτ_inv, ℓr] using this⟩
      have hℓr_dvd_g₁ : ℓr ∣ g₁ := by
        obtain ⟨w, hw⟩ := linearForm_dvd_of_eval_eq_zero hf₁_hom r hrQ
        exact ⟨τinv w, by have := congrArg τinv hw; simpa [f₁, hτ_inv, ℓr] using this⟩
      have hℓr_hom : ℓr.IsHomogeneous 1 := by
        dsimp only [ℓr, τinv]
        rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, algebraMap_eq]
        exact (isHomogeneous_X K 0).sub
          (((isHomogeneous_X K 1).sub ((isHomogeneous_X K 0).C_mul c)).C_mul r)
      have hℓr_ne : ℓr ≠ 0 := fun h0 ↦ by
        have := congrArg (eval ![1, c]) h0
        simp [ℓr, τinv] at this
      have hℓr_pr : Prime ℓr := (irreducible_of_isHomogeneous_one hℓr_hom hℓr_ne).prime
      have hℓr_g₀ : ℓr ∣ g₀ := by
        rcases hℓr_pr.dvd_mul.mp hℓr_dvd_g₀' with hpow | hg0
        · exact dvd_trans (hℓr_pr.dvd_of_dvd_pow hpow) hℓ₀_dvd
        · exact hg0
      have hw_mod := hreg.toIsWeaklyRegular.regular_mod_prev 1 (by simp)
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hw_mod
      simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
        List.getElem_cons_zero] at hw_mod
      have hI0 : Ideal.ofList [g₀] • (⊤ : Ideal (MvPolynomial (Fin 2) K)) =
          Ideal.span {g₀} := by simp [Ideal.ofList]
      rw [hI0] at hw_mod
      obtain ⟨u₀, hu₀⟩ := hℓr_g₀; obtain ⟨u₁, hu₁⟩ := hℓr_dvd_g₁
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp
        (hw_mod u₀ (Ideal.mem_span_singleton.mpr
          ⟨u₁, by rw [smul_eq_mul, hu₀, hu₁]; ring⟩))
      have hunit1 : ℓr * v = 1 := mul_left_cancel₀ hg₀_ne (by
        calc g₀ * (ℓr * v) = ℓr * (g₀ * v) := by ring
          _ = ℓr * u₀ := by rw [hv]
          _ = g₀ := hu₀.symm
          _ = g₀ * 1 := (mul_one g₀).symm)
      exact hℓr_pr.not_isUnit (IsUnit.of_mul_eq_one v hunit1)
    let lamBase : K := if P.coeff d₁ = 0 then 0 else P.coeff d₁ / Q.coeff d₁
    have hQ_cd1_ne : Q.coeff d₁ ≠ 0 := hQ_cd1 ▸ hf₁_10
    have hex_lam : ∃ lam : K, lam ≠ 0 ∧ ¬ Squarefree (f₀' - C lam * f₁) := by
      by_cases hcase0 : P.coeff d₁ ≠ 0 ∧ (X 1 : MvPolynomial (Fin 2) K) ^ 2 ∣ f₀' - C lamBase * f₁
      · refine ⟨lamBase, by simp [lamBase, hcase0.1, hQ_cd1_ne], fun hsq ↦ ?_⟩
        obtain ⟨z, hz⟩ : (X 1 : MvPolynomial (Fin 2) K) ∣ 1 :=
          (hsq (X 1) (pow_two (X 1 : MvPolynomial (Fin 2) K) ▸ hcase0.2)).dvd
        have := congrArg (eval ![1, 0]) hz; simp at this
      · let P₁ : Polynomial K := P - Polynomial.C lamBase * Q
        have hP₁_eq : P₁ = dehomog1 (f₀' - C lamBase * f₁) := by simp [P₁, P, Q, dehomog1]
        have hf_diff_hom : (f₀' - C lamBase * f₁).IsHomogeneous d₁ :=
          hf₀'_hom.sub (hf₁_hom.C_mul lamBase)
        have hf_diff_ne_of_lam : ∀ lam : K, f₀' - C lam * f₁ ≠ 0 := fun lam h0 ↦ by
          have hlam_ne0 : lam ≠ 0 := fun hlb0 ↦ hg₀'_ne (by
            have := congrArg τinv h0; simpa [f₀', f₁, hlb0, hτ_inv] using this)
          exact absurd (hreg_of_lam lam hlam_ne0) (fun hreg' ↦ by
            have hlist : List.ofFn (![g₀, g₀' - C lam * g₁] : Fin 2 → _) =
                [g₀, g₀' - C lam * g₁] := by simp [List.ofFn_succ]
            have hpos' := pos_deg_of_isRegular_mvPolynomial (a := ![d₀, d₁])
              (hlist.symm ▸ hreg') fun i ↦ by
                fin_cases i
                · exact hg₀
                · exact hg₀'_hom.sub (hg₁.C_mul lam)
            apply (hpos' 1).1
            have h0' := congrArg τinv h0
            simp only [f₀', f₁, τinv, map_sub, map_mul, aeval_C, algebraMap_eq, hτ_inv] at h0'
            exact h0')
        have hf_diff_ne : f₀' - C lamBase * f₁ ≠ 0 := hf_diff_ne_of_lam lamBase
        have hP₁_ne : P₁ ≠ 0 := hP₁_eq ▸ hdeh_ne hf_diff_hom hf_diff_ne
        have hP₁_cd1 : P₁.coeff d₁ = 0 := by
          dsimp only [P₁, lamBase]; split_ifs with hp0
          · simp [hp0]
          · simp [div_mul_cancel₀ _ hQ_cd1_ne]
        have hP₁_deg_lt : P₁.natDegree < d₁ := by
          refine Nat.lt_of_le_of_ne (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
            rw [hP₁_eq, hdeh_coeff hf_diff_hom, notMem_support_iff.mp (fun hm ↦ by
              have := hf_diff_hom (mem_support_iff.mp hm)
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
              omega)]) ?_
          intro heq; apply Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
          rw [Polynomial.leadingCoeff, heq]; exact hP₁_cd1
        let W : Polynomial K := P₁.derivative * Q - P₁ * Q.derivative
        have hW_eq_PQ : W = P.derivative * Q - P * Q.derivative := by
          dsimp only [W, P₁]; simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
          ring
        have hW_deg : W.natDegree = P₁.natDegree + d₁ - 1 := by
          by_cases hp1_0 : P₁.natDegree = 0
          · have hP₁_C : P₁ = Polynomial.C (P₁.coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero hp1_0
            have hc0_ne : P₁.coeff 0 ≠ 0 := fun hc0 ↦ hP₁_ne (hP₁_C ▸ by simp [hc0])
            have hW_C : W = - (Polynomial.C (P₁.coeff 0) * Q.derivative) := by
              conv_lhs => dsimp only [W]; rw [hP₁_C]
              simp only [Polynomial.derivative_C, zero_mul, zero_sub]
            rw [hW_C, Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hc0_ne,
              Polynomial.natDegree_derivative, hQ_deg, hp1_0, zero_add]
          · have hlead_mul : ∀ (A B : Polynomial K) (m n : ℕ), A.natDegree ≤ m → B.natDegree ≤ n →
                (A * B).coeff (m + n) = A.coeff m * B.coeff n := fun A B m n hm hn ↦ by
              rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
              · intro ⟨i, j⟩ hij hne
                rw [Finset.mem_antidiagonal] at hij
                dsimp only at hij ⊢
                have hij_ne : i ≠ m ∨ j ≠ n := by
                  by_contra hall_eq; push Not at hall_eq
                  exact hne (Prod.ext hall_eq.1 hall_eq.2)
                by_cases him : m < i
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < j),
                    mul_zero]
              · intro hnot
                exact absurd (Finset.mem_antidiagonal.mpr (rfl : (m, n).1 + (m, n).2 = m + n)) hnot
            have hlead : W.coeff (P₁.natDegree + d₁ - 1) =
                ((P₁.natDegree : K) - (d₁ : K)) * P₁.leadingCoeff * Q.leadingCoeff := by
              dsimp only [W]
              rw [Polynomial.coeff_sub,
                show P₁.natDegree + d₁ - 1 = (P₁.natDegree - 1) + d₁ by omega,
                hlead_mul P₁.derivative Q (P₁.natDegree - 1) d₁
                  (by rw [Polynomial.natDegree_derivative]) (by rw [hQ_deg]),
                show (P₁.natDegree - 1) + d₁ = P₁.natDegree + (d₁ - 1) by omega,
                hlead_mul P₁ Q.derivative P₁.natDegree (d₁ - 1) le_rfl
                  (by rw [Polynomial.natDegree_derivative, hQ_deg]),
                Polynomial.coeff_derivative, Polynomial.coeff_derivative]
              have h1 : P₁.natDegree - 1 + 1 = P₁.natDegree := by omega
              have h2 : d₁ - 1 + 1 = d₁ := by omega
              rw [h1, h2]
              dsimp only [Polynomial.leadingCoeff]
              rw [hQ_deg]
              simp only [Nat.cast_sub (by omega : 1 ≤ P₁.natDegree),
                Nat.cast_sub (by omega : 1 ≤ d₁), Nat.cast_one]; ring
            have hlead_ne : W.coeff (P₁.natDegree + d₁ - 1) ≠ 0 := by
              rw [hlead]
              exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (by omega)))
                (Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne))
                (Polynomial.leadingCoeff_ne_zero.mpr (fun hQ0 ↦ by simp [hQ0] at hQ_deg; omega))
            refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hlead_ne)
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
            · refine le_trans Polynomial.natDegree_mul_le ?_
              rw [Polynomial.natDegree_derivative, hQ_deg]; omega
            · refine le_trans Polynomial.natDegree_mul_le ?_
              rw [Polynomial.natDegree_derivative, hQ_deg]; omega
        have hW_ne : W ≠ 0 := fun hW0 ↦ by simp [hW0] at hW_deg; omega
        have hex_r : ∃ r : K, W.eval r = 0 ∧ P.eval r ≠ 0 ∧ Q.eval r ≠ 0 := by
          by_contra! hall
          have hsub_roots : W.roots.toFinset ⊆ P.roots.toFinset := fun r hr ↦ by
            have hrW : W.eval r = 0 := (Polynomial.mem_roots hW_ne).mp (Multiset.mem_toFinset.mp hr)
            have hQ_r : Q.eval r ≠ 0 := fun hrQ ↦ by
              have hrP : P.eval r ≠ 0 := fun hrP ↦ hPQ_cop r ⟨hrP, hrQ⟩
              have hrQ' : Q.derivative.eval r ≠ 0 := fun hrQ' ↦ by
                obtain ⟨U, hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hrQ
                have hUr : U.eval r = 0 := by
                  have := congrArg (Polynomial.eval r) (congrArg Polynomial.derivative hQ_eq)
                  simp only [hrQ', Polynomial.derivative_mul, Polynomial.derivative_sub,
                    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
                    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
                    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
                  exact this.symm
                have hsq_r : (Polynomial.X - Polynomial.C r) ^ 2 ∣ Q := by
                  obtain ⟨V, hU⟩ := Polynomial.dvd_iff_isRoot.mpr hUr
                  exact ⟨V, by rw [hQ_eq, hU, pow_two]; ring⟩
                obtain ⟨z, hz⟩ : (Polynomial.X - Polynomial.C r) ∣ 1 :=
                  (hQ_sq (Polynomial.X - Polynomial.C r)
                    (pow_two (Polynomial.X - Polynomial.C r) ▸ hsq_r)).dvd
                have := congrArg (Polynomial.eval r) hz; simp at this
              have hevW :
                  W.eval r = P₁.derivative.eval r * Q.eval r - P₁.eval r * Q.derivative.eval r := by
                dsimp only [W]; simp only [Polynomial.eval_sub, Polynomial.eval_mul]
              have hP₁_r : P₁.eval r = P.eval r := by simp [P₁, hrQ]
              rw [hrW, hrQ, mul_zero, zero_sub, hP₁_r] at hevW
              exact mul_ne_zero hrP hrQ' (neg_eq_zero.mp hevW.symm)
            have hrP : P.eval r = 0 := by
              by_contra hrP_ne; exact hQ_r (hall r hrW hrP_ne)
            have hP_ne : P ≠ 0 := fun hP0 ↦ hP₁_ne (by dsimp only [P₁, lamBase]; rw [hP0]; simp)
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hrP)
          have hP_ne : P ≠ 0 := fun hP0 ↦ hP₁_ne (by dsimp only [P₁, lamBase]; rw [hP0]; simp)
          have hsum_le : W.natDegree ≤ ∑ r ∈ W.roots.toFinset, (P.rootMultiplicity r - 1) := by
            have hsp := (IsAlgClosed.splits W).natDegree_eq_card_roots
            rw [hsp, ← Multiset.toFinset_sum_count_eq W.roots]
            refine Finset.sum_le_sum fun r hr ↦ ?_
            rw [Polynomial.count_roots]
            have hrP : P.eval r = 0 := (Polynomial.mem_roots hP_ne).mp
              (Multiset.mem_toFinset.mp (hsub_roots hr))
            have hrQ : Q.eval r ≠ 0 := fun hrQ ↦ hPQ_cop r ⟨hrP, hrQ⟩
            have hmult := rootMultiplicity_wronskian_le_sub_one hP_ne hrP hrQ
            rw [← hW_eq_PQ] at hmult; omega
          have hne_roots : W.roots.toFinset.Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            rw [hempty, Finset.sum_empty] at hsum_le; omega
          by_cases hP₁_0 : P₁.natDegree = 0
          · have hlb0 : lamBase = 0 := by
              by_contra hlb_ne
              have hp0 : P.coeff d₁ ≠ 0 := fun h0 ↦ hlb_ne (by simp [lamBase, h0])
              apply hcase0; refine ⟨hp0, ?_⟩
              have hP₁_C : P₁ = Polynomial.C (P₁.coeff 0) :=
                Polynomial.eq_C_of_natDegree_eq_zero hP₁_0
              have hf_eq : f₀' - C lamBase * f₁ = C (P₁.coeff 0) * X 1 ^ d₁ := by
                ext e
                by_cases hdeg_e : e 0 + e 1 = d₁
                · by_cases he0 : e 0 = 0
                  · obtain rfl : e = Finsupp.single 1 d₁ := by
                      ext j; fin_cases j <;> simp [he0]; omega
                    have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0)
                      (hP₁_C.symm.trans hP₁_eq)
                    rw [Polynomial.coeff_C_zero, hdeh_coeff hf_diff_hom 0,
                      Finsupp.single_zero, zero_add, tsub_zero] at hc0
                    rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial, ite_eq_left rfl, ← hc0]
                    ring
                  · have hck := congrArg (fun p : Polynomial K ↦ p.coeff (e 0))
                      (hP₁_C.symm.trans hP₁_eq)
                    rw [Polynomial.coeff_C, ite_eq_right he0, hdeh_coeff hf_diff_hom (e 0)] at hck
                    have he_eq :
                        Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (d₁ - e 0) = e := by
                      ext j; fin_cases j <;> simp; omega
                    rw [he_eq] at hck
                    rw [← hck, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
                      ite_eq_right (fun he1 ↦ he0 (by rw [← he1]; simp))]
                · have h1 : (f₀' - C lamBase * f₁).coeff e = 0 := by
                    by_contra hc1
                    have := hf_diff_hom hc1
                    exact hdeg_e (by
                      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
                        using this)
                  have h2 : (C (P₁.coeff 0) * (X 1 : MvPolynomial (Fin 2) K) ^ d₁).coeff e = 0 := by
                    rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
                      ite_eq_right (fun he1 ↦ hdeg_e (by subst he1; simp))]
                  exact h1.trans h2.symm
              rw [hf_eq]
              exact dvd_mul_of_dvd_right ⟨X 1 ^ (d₁ - 2), by
                rw [← pow_add, show 2 + (d₁ - 2) = d₁ by omega]⟩ _
            have hP_C : P = Polynomial.C (P₁.coeff 0) := by
              have : P = P₁ := by simp [P₁, hlb0]
              rw [this]; exact Polynomial.eq_C_of_natDegree_eq_zero hP₁_0
            obtain ⟨r, hr⟩ := hne_roots
            have hrP := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp (hsub_roots hr))
            rw [hP_C, Polynomial.IsRoot, Polynomial.eval_C] at hrP
            exact hP_ne (hP_C ▸ by simp [hrP])
          · have htot : ∑ r ∈ W.roots.toFinset, (P.rootMultiplicity r - 1) +
                W.roots.toFinset.card ≤ P.natDegree := by
              calc ∑ r ∈ W.roots.toFinset, (P.rootMultiplicity r - 1) + W.roots.toFinset.card
                  = ∑ r ∈ W.roots.toFinset, P.rootMultiplicity r := by
                    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun r hr ↦ ?_
                    have hrP := (Polynomial.mem_roots hP_ne).mp
                      (Multiset.mem_toFinset.mp (hsub_roots hr))
                    have hm1 := (Polynomial.rootMultiplicity_pos hP_ne).mpr hrP
                    omega
                _ ≤ ∑ r ∈ P.roots.toFinset, P.rootMultiplicity r :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_roots fun _ _ _ ↦ Nat.zero_le _
                _ = P.roots.card := by
                    rw [← Multiset.toFinset_sum_count_eq P.roots]
                    simp_rw [Polynomial.count_roots]
                _ ≤ P.natDegree := Polynomial.card_roots' P
            have hP_deg_le : P.natDegree ≤ d₁ :=
              Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
                rw [hdeh_coeff hf₀'_hom, notMem_support_iff.mp (fun hm ↦ by
                  have := hf₀'_hom (mem_support_iff.mp hm)
                  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
                  omega)]
            have hcard1 : 1 ≤ W.roots.toFinset.card := Finset.card_pos.mpr hne_roots
            omega
        obtain ⟨r, hrW, hrP, hrQ⟩ := hex_r
        let lam : K := P.eval r / Q.eval r
        have hlam_ne : lam ≠ 0 := div_ne_zero hrP hrQ
        refine ⟨lam, hlam_ne,
          hnsq_of_sq_dvd (hf₀'_hom.sub (hf₁_hom.C_mul lam)) (hf_diff_ne_of_lam lam) r ?_⟩
        let H : Polynomial K := P - Polynomial.C lam * Q
        have hH_eq : dehomog1 (f₀' - C lam * f₁) = H := by simp [H, P, Q, dehomog1]
        rw [hH_eq]
        have hHr : H.eval r = 0 := by simp [H, lam, div_mul_cancel₀ _ hrQ]
        have hH'r : H.derivative.eval r = 0 := by
          have h1 : H.derivative.eval r * Q.eval r = W.eval r := by
            rw [hW_eq_PQ]; dsimp only [H]
            simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul,
              Polynomial.eval_sub, Polynomial.eval_mul]
            have this : Polynomial.eval r (Polynomial.C lam) * Q.eval r = P.eval r := by
              rw [Polynomial.eval_C]; exact div_mul_cancel₀ _ hrQ
            linear_combination - Q.derivative.eval r * this
          rw [hrW] at h1; exact (mul_eq_zero.mp h1).resolve_right hrQ
        obtain ⟨U, hU⟩ := Polynomial.dvd_iff_isRoot.mpr hHr
        have hUr : U.eval r = 0 := by
          have := congrArg (Polynomial.eval r) (congrArg Polynomial.derivative hU)
          simp only [hH'r, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
          exact this.symm
        obtain ⟨V, hV⟩ := Polynomial.dvd_iff_isRoot.mpr hUr
        exact ⟨V, by rw [hU, hV, pow_two]; ring⟩
    obtain ⟨lam, hlam_ne, hnsq_τ⟩ := hex_lam
    refine ⟨g₀' - C lam * g₁, hg₀'_hom.sub (hg₁.C_mul lam), fun hsq ↦ hnsq_τ fun u ⟨v, hv⟩ ↦ ?_,
      hreg_of_lam lam hlam_ne, hspan_eq lam hlam_ne⟩
    have hu_inv : IsUnit (τinv u) := hsq (τinv u) ⟨τinv v, by
      have := congrArg τinv hv
      simp only [f₀', f₁, τinv, map_sub, map_mul, aeval_C, algebraMap_eq, hτ_inv] at this
      exact this⟩
    simpa [hτ_τinv] using hu_inv.map τ.toRingHom
  · exact ⟨g₁, hg₁, hsq1, hreg, rfl⟩

/-- **Non-reduced top-degree binary annihilator generator**: over an algebraically closed field `K`
of characteristic zero, any nonzero homogeneous binary form `F ∈ K[x_0, x_1]_d` (`1 ≤ d`) has
`F^⊥ = (g₀, g₁)` with `g₀, g₁` homogeneous of degrees `1 ≤ d₀ ≤ d₁` (`d₀ + d₁ = d + 2`),
`IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁]`, and `¬ Squarefree g₁`. -/
theorem exists_not_squarefree_generators_apolarAnnihilator_binary {K : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF_ne : F ≠ 0) (hd : 1 ≤ d) :
    ∃ (g₀ g₁ : MvPolynomial (Fin 2) K) (d₀ d₁ : ℕ),
      g₀.IsHomogeneous d₀ ∧ g₁.IsHomogeneous d₁ ∧
      1 ≤ d₀ ∧ d₀ ≤ d₁ ∧ d₀ + d₁ = d + 2 ∧
      IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁] ∧
      apolarAnnihilator F = Ideal.span {g₀, g₁} ∧
      ¬ Squarefree g₁ := by
  obtain ⟨g₀, g₁, d₀, d₁, hg₀, hg₁, hd₀, hd₀_le, hsum, hreg, hFperp⟩ :=
    exists_generators_apolarAnnihilator_binary d F hF hF_ne hd
  obtain ⟨h, hh_hom, hh_nsq, hreg', hspan'⟩ :=
    exists_not_squarefree_of_coprime_fin2 hg₀ hg₁ hd₀ hd₀_le (by omega) hreg
  exact ⟨g₀, h, d₀, d₁, hg₀, hh_hom, hd₀, hd₀_le, hsum, hreg', hFperp.trans hspan'.symm, hh_nsq⟩

/-- **Sylvester's binary Waring rank formula**: over an algebraically closed field `K` of
characteristic zero, if `F ∈ K[x_0, x_1]_d` has `F^⊥ = (g₀, g₁)` for a homogeneous regular
sequence `g₀, g₁` of degrees `d₀ ≤ d₁`, then
`waringRank F d = if Squarefree g₀ then d₀ else d₁`. -/
theorem waringRank_binary_eq_of_generators {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F g₀ g₁ : MvPolynomial (Fin 2) K} {d d₀ d₁ : ℕ}
    (hF : F.IsHomogeneous d) (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁)
    (hd₀_le : d₀ ≤ d₁)
    (hreg : IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁])
    (hFperp : apolarAnnihilator F = Ideal.span {g₀, g₁}) :
    waringRank F d = @ite _ (Squarefree g₀) (Classical.dec _) d₀ d₁ := by
  have hofFn : List.ofFn ![g₀, g₁] = [g₀, g₁] := by simp [List.ofFn_succ]
  have hreg' : IsRegular (MvPolynomial (Fin 2) K) (List.ofFn ![g₀, g₁]) := hofFn ▸ hreg
  have hhom' : ∀ i : Fin 2, (![g₀, g₁] i).IsHomogeneous (![d₀, d₁] i) := fun i ↦ by
    fin_cases i <;> simpa using ‹_›
  have hmono' : Monotone ![d₀, d₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [hd₀_le]
  have hFperp' : apolarAnnihilator F = Ideal.ofList (List.ofFn ![g₀, g₁]) := by
    rw [hFperp, hofFn, Ideal.ofList]; congr 1; ext; simp
  by_cases hsq0 : Squarefree g₀
  · rw [ite_eq_left hsq0]
    simpa [Fin.prod_univ_one] using waringRank_eq_prod_init_of_isReduced_prefix (n := 1)
      hF hhom' hmono' hreg' hFperp'
      (isReduced_proj_prefixHomogIdeal_one_of_squarefree le_rfl hhom' hreg' hsq0)
  · rw [ite_eq_right hsq0]
    simpa [Fin.prod_univ_one] using waringRank_eq_prod_of_completeIntersection (n := 1)
      hF hhom' hmono' hreg' hFperp' (k := 0) hsq0
      (isReduced_proj_prefixHomogIdeal_zero hhom' hreg')

end NonReducedBinary

end Papers.arxiv_2610_18346
