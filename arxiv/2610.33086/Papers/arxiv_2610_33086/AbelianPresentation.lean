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

public import Papers.arxiv_2610_33086.AbelianTorsion
public import Papers.arxiv_2610_33086.MonomialBasis
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Polynomial Presentations of `Q_k(G)` for Non-Cyclic Abelian `p`-Groups

This module formalizes the second half of Section 2.2 (Proposition 8, the associated-graded
dimension formula `main.tex:267-270`, Example 1 for `C_3^2`, and Lemma 9) of Sean Dimmock,
*Non-Induced Representations in Characteristic Zero* (`arXiv:2610.33086`).

## Main declarations

* `Papers.«arxiv-2610.33086».comap_orderPSubgroupSumIdeal_elemAbelian`: ideal identification
  `J(C_p^r) = (u_1, ..., u_r)^{p-1}` (`main.tex:212-234`).
* `Papers.«arxiv-2610.33086».nonInducedRepRing_elementaryAbelian_algEquiv`: Proposition 8
  (`main.tex:203-207`) — for `G ≃* C_p^r` with `p` prime and `1 < r`,
  `Q_k(G) ≃ₐ[ZMod p] (ZMod p)[u_1, ..., u_r] ⧸ (u_1, ..., u_r)^{p-1}`.
* `Papers.«arxiv-2610.33086».finrank_nonInducedRepRing_elementaryAbelian_eq_sum` and
  `Papers.«arxiv-2610.33086».finrank_nonInducedRepRing_elementaryAbelian`: dimension formulas
  (`main.tex:267-270`) `dim_{𝔽_p} Q_k(C_p^r) = ∑_{d=0}^{p-2} (r + d - 1).choose d =
  (r + p - 2).choose r`.
* `Papers.«arxiv-2610.33086».nonInducedRepRing_c3_sq_algEquiv`,
  `Papers.«arxiv-2610.33086».finrank_nonInducedRepRing_c3_sq`, and
  `Papers.«arxiv-2610.33086».shifted_linearChar_relations_c3_sq`: Example 1 (`main.tex:273-277`)
  for `G = C_3^2`.
* `Papers.«arxiv-2610.33086».nonInducedRepRing_abelianPGroup_algEquiv` and
  `Papers.«arxiv-2610.33086».finrank_nonInducedRepRing_abelianPGroup`: Lemma 9 (`main.tex:281-285`)
  — for a non-cyclic finite abelian `p`-group `G` of invariant-factor type `(a_1, ..., a_r)`,
  `Q_k(G) ≃ₐ[ZMod p] (ZMod p)[u_1, ..., u_r] ⧸ (u_1^{p^{a_1-1}}, ..., u_r^{p^{a_r-1}})^{p-1}` of
  `𝔽_p`-dimension `p^{∑ a_i - r} * (p + r - 2).choose r`.

## Source correspondence

* Proposition 8 (`main.tex:203-234`): `comap_orderPSubgroupSumIdeal_elemAbelian`,
  `nonInducedRepRing_elementaryAbelian_algEquiv`.
* Associated-graded dimension calculation (`main.tex:238-271`):
  `finrank_nonInducedRepRing_elementaryAbelian_eq_sum`,
  `finrank_nonInducedRepRing_elementaryAbelian`.
* Example 1 (`main.tex:273-277`): `nonInducedRepRing_c3_sq_algEquiv`,
  `finrank_nonInducedRepRing_c3_sq`, `shifted_linearChar_relations_c3_sq`.
* Lemma 9 (`main.tex:281-294`): `nonInducedRepRing_abelianPGroup_algEquiv`,
  `finrank_nonInducedRepRing_abelianPGroup`.

-/

public section

open scoped MonoidAlgebra

namespace Papers.arxiv_2610_33086

universe u

section PropositionEightAndLemmaNine

private theorem add_mem_sq_pow_sub {R : Type*} [CommRing R] (I : Ideal R) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I ^ 2) (n : ℕ) :
    (x + y) ^ n - x ^ n ∈ I ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hSplit : (x + y) ^ (k + 1) - x ^ (k + 1) =
        ((x + y) ^ k - x ^ k) * x + (x + y) ^ k * y := by ring
    rw [hSplit]
    refine (I ^ (k + 2)).add_mem ?_ ?_
    · rw [pow_succ I (k + 1)]
      exact Ideal.mul_mem_mul ih hx
    · have hxy : (x + y) ^ k ∈ I ^ k := by
        have hxy1 : x + y ∈ I := I.add_mem hx (Ideal.pow_le_self (by decide) hy)
        exact Ideal.pow_mem_pow hxy1 k
      have hpow : I ^ k * I ^ 2 = I ^ (k + 2) := (pow_add I k 2).symm
      rw [← hpow]
      exact Ideal.mul_mem_mul hxy hy

private theorem one_add_pow_sub_linear_mem_sq {R : Type*} [CommRing R] (I : Ideal R) {u : R}
    (hu : u ∈ I) (m : ℕ) :
    (1 + u) ^ m - 1 - (m : R) * u ∈ I ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hEq : (1 + u) ^ (k + 1) - 1 - ((k + 1 : ℕ) : R) * u =
        ((1 + u) ^ k - 1 - (k : R) * u) * (1 + u) + (k : R) * (u * u) := by
      push_cast
      ring
    rw [hEq]
    refine (I ^ 2).add_mem (Ideal.mul_mem_right (1 + u) _ ih) ?_
    rw [sq]
    exact Ideal.mul_mem_left _ (k : R) (Ideal.mul_mem_mul hu hu)

private theorem prod_one_add_sub_sum_mem_sq {R ι : Type*} [CommRing R] (I : Ideal R)
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) :
    (∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i ∈ I ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hfi : f i ∈ I := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ∈ I := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hSumMem : ∑ j ∈ s, f j ∈ I := I.sum_mem fun j hj => hfs j hj
    have hRewrite : (1 + f i) * (∏ x ∈ s, (1 + f x)) - 1 - (f i + ∑ x ∈ s, f x) =
        (1 + f i) * ((∏ x ∈ s, (1 + f x)) - 1 - ∑ x ∈ s, f x) +
          f i * ∑ x ∈ s, f x := by ring
    rw [hRewrite, sq]
    exact (I * I).add_mem
      (Ideal.mul_mem_left _ (1 + f i) (by simpa [sq] using ih hfs))
      (Ideal.mul_mem_mul hfi hSumMem)

/-- Key ideal computation of Proposition 8 (`main.tex:212-234`): under the shifted evaluation
`X_i ↦ e_{x_i} - 1` onto `(ZMod p)[C_p^r]`, the preimage of `orderPSubgroupSumIdeal p C_p^r` is
precisely `(u_1, ..., u_r)^{p-1}`. -/
theorem comap_orderPSubgroupSumIdeal_elemAbelian {p r : ℕ} [Fact p.Prime] :
    Ideal.comap (piZModPowEvalAlgHom p (fun _ : Fin r => 1)).toRingHom
        (orderPSubgroupSumIdeal p (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1)))) =
      (MvPolynomial.idealOfVars (Fin r) (ZMod p)) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  have ha1 : ∀ _ : Fin r, 0 < 1 := fun _ => Nat.one_pos
  let π := piZModPowEvalAlgHom p (fun _ : Fin r => 1)
  let M := MvPolynomial.idealOfVars (Fin r) (ZMod p)
  have hX_mem (i : Fin r) : MvPolynomial.X i ∈ M := Ideal.subset_span (Set.mem_range_self i)
  let K := Ideal.comap π.toRingHom
    (orderPSubgroupSumIdeal p (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))))
  change K = M ^ (p - 1)
  have hKerLeK : RingHom.ker π.toRingHom ≤ K := fun x hx => by
    rw [Ideal.mem_comap]
    change π x ∈ _
    rw [show π x = 0 from hx]
    exact Ideal.zero_mem _
  have hFrobLePowP : piZModPowFrobeniusIdeal p (fun _ : Fin r => 1) ≤ M ^ p := by
    rw [piZModPowFrobeniusIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [pow_one]
    exact Ideal.pow_mem_pow (hX_mem i) p
  have hPowPLe : M ^ p ≤ M ^ (p - 1) :=
    Ideal.pow_le_pow_right (Nat.sub_le p 1)
  have hElemPoly : ∀ g : (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))),
      π ((∏ i : Fin r, (1 + MvPolynomial.X i) ^ (Multiplicative.toAdd (g i)).val) - 1) =
        MonoidAlgebra.single g 1 - 1 := by
    intro g
    rw [map_sub, map_one, map_prod]
    congr 1
    have hFactor : ∀ i : Fin r,
        π ((1 + MvPolynomial.X i) ^ (Multiplicative.toAdd (g i)).val) =
          MonoidAlgebra.single (Pi.mulSingle i (g i)) 1 := by
      intro i
      rw [map_pow, map_add, map_one, piZModPowEvalAlgHom_X, add_sub_cancel,
        MonoidAlgebra.single_pow, one_pow, ← Pi.mulSingle_pow]
      congr 2
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [Finset.prod_congr rfl fun i _ => hFactor i]
    have hProdSingle : ∀ s : Finset (Fin r),
        (∏ i ∈ s, MonoidAlgebra.single
          (Pi.mulSingle i (g i) : ∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))) (1 : ZMod p)) =
          MonoidAlgebra.single (∏ i ∈ s, Pi.mulSingle i (g i)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MonoidAlgebra.one_def]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, MonoidAlgebra.single_mul_single,
          one_mul]
    rw [hProdSingle Finset.univ]
    congr 1
    funext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.mulSingle_eq_of_ne (M := fun _ : Fin r => Multiplicative (ZMod (p ^ 1)))
        hij.symm (g i)
    · intro hAbs
      exact False.elim (hAbs (Finset.mem_univ j))
  have hp0_pow1 : (p : ZMod (p ^ 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by rw [pow_one])
  have hSubgroupSumEq : ∀ (C : Subgroup (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))))
      (g : ∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))),
      Nat.card C = p → g ∈ C → g ≠ 1 →
      modPSubgroupSum p C = (MonoidAlgebra.single g 1 - 1) ^ (p - 1) := by
    intro C g hCardC hgC hgNe1
    have hgPowP : g ^ p = 1 := by
      funext i
      apply Multiplicative.toAdd.injective
      rw [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one, nsmul_eq_mul, hp0_pow1, zero_mul]
    have hOrdG : orderOf g = p := by
      have hdvd : orderOf g ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hgPowP
      have hne1 : orderOf g ≠ 1 := fun h1 => hgNe1 (orderOf_eq_one_iff.mp h1)
      exact ((hp.dvd_iff_eq hne1).mp hdvd).symm
    have hZpowEqC : Subgroup.zpowers g = C := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgC)
      rw [Nat.card_zpowers, hOrdG, hCardC]
    let : Fintype C := Fintype.ofFinite C
    rw [modPSubgroupSum_eq_sum, ← sum_range_pow_eq_sub_one_pow hp (MonoidAlgebra.single g 1)]
    have hBij : Function.Bijective (fun k : Fin p => (⟨g ^ k.1, by
        rw [← hZpowEqC]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) k.1⟩ : C)) := by
      refine ⟨fun k₁ k₂ hk => ?_, ?_⟩
      · have hEq : g ^ k₁.1 = g ^ k₂.1 := congrArg Subtype.val hk
        have hAux : ∀ {m₁ m₂ : ℕ}, m₁ < p → m₂ ≤ m₁ → g ^ m₁ = g ^ m₂ → m₁ = m₂ := by
          intro m₁ m₂ hm₁ hm₂ hmEq
          have hSub : g ^ (m₁ - m₂) = 1 := by
            apply mul_right_cancel (b := g ^ m₂)
            rw [← pow_add, Nat.sub_add_cancel hm₂, one_mul, hmEq]
          have hdvd : p ∣ m₁ - m₂ := by
            rw [← hOrdG]
            exact orderOf_dvd_iff_pow_eq_one.mpr hSub
          have h0 : m₁ - m₂ = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm₁)
          exact Nat.le_antisymm (Nat.le_of_sub_eq_zero h0) hm₂
        rcases le_total k₂.1 k₁.1 with hle | hle
        · exact Fin.ext (hAux k₁.2 hle hEq)
        · exact Fin.ext (hAux k₂.2 hle hEq.symm).symm
      · intro c
        have hc : c.1 ∈ Subgroup.zpowers g := hZpowEqC.symm ▸ c.2
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hc
        let j : ZMod p := (z : ZMod p)
        refine ⟨⟨j.val, j.val_lt⟩, ?_⟩
        ext1
        dsimp only
        rw [← hz]
        have hSubCast : ((z - (j.val : ℤ) : ℤ) : ZMod p) = 0 := by
          rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hSubCast
        have hz_eq : z = (j.val : ℤ) + (p : ℤ) * q := by linarith
        rw [hz_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hgPowP, one_zpow, mul_one]
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    refine Fintype.sum_bijective _ hBij _ _ fun k => ?_
    rw [MonoidAlgebra.single_pow, one_pow]
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [Ideal.mem_comap] at hf
    have hSpanLe : orderPSubgroupSumIdeal p (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))) ≤
        Ideal.map π.toRingHom (M ^ (p - 1)) := by
      rw [orderPSubgroupSumIdeal_def, Ideal.span_le]
      rintro _ ⟨C, hCardC, rfl⟩
      have hCardGt1 : 1 < Nat.card C := by rw [hCardC]; exact hp.one_lt
      have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp hCardGt1
      obtain ⟨c, hcNe1⟩ := exists_ne (1 : C)
      have hcValNe1 : (c : ∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))) ≠ 1 :=
        fun h => hcNe1 (Subtype.ext h)
      rw [hSubgroupSumEq C c.1 hCardC c.2 hcValNe1]
      let P_c : MvPolynomial (Fin r) (ZMod p) :=
        (∏ i : Fin r, (1 + MvPolynomial.X i) ^ (Multiplicative.toAdd (c.1 i)).val) - 1
      have hPc_mem : P_c ∈ M := by
        have hLin : ∑ i : Fin r,
            ((Multiplicative.toAdd (c.1 i)).val : MvPolynomial (Fin r) (ZMod p)) *
              MvPolynomial.X i ∈ M :=
          M.sum_mem fun i _ => Ideal.mul_mem_left _ _ (hX_mem i)
        have hDiff : P_c - ∑ i : Fin r,
            ((Multiplicative.toAdd (c.1 i)).val : MvPolynomial (Fin r) (ZMod p)) *
              MvPolynomial.X i ∈ M ^ 2 := by
          have hStep1 := prod_one_add_sub_sum_mem_sq M Finset.univ
            (fun i => (1 + MvPolynomial.X i) ^ (Multiplicative.toAdd (c.1 i)).val - 1)
            (fun i _ => by
              have h1 := one_add_pow_sub_linear_mem_sq M (hX_mem i)
                (Multiplicative.toAdd (c.1 i)).val
              have h2 : ((Multiplicative.toAdd (c.1 i)).val : MvPolynomial (Fin r) (ZMod p)) *
                  MvPolynomial.X i ∈ M :=
                Ideal.mul_mem_left _ _ (hX_mem i)
              have h3 := M.add_mem (Ideal.pow_le_self (by decide) h1) h2
              convert h3 using 1
              ring)
          have hStep1' : P_c - ∑ i : Fin r,
              ((1 + MvPolynomial.X i) ^ (Multiplicative.toAdd (c.1 i)).val - 1) ∈ M ^ 2 := by
            simpa [P_c] using hStep1
          have hStep2 : (∑ i : Fin r,
              ((1 + MvPolynomial.X i) ^ (Multiplicative.toAdd (c.1 i)).val - 1)) -
              ∑ i : Fin r,
                ((Multiplicative.toAdd (c.1 i)).val : MvPolynomial (Fin r) (ZMod p)) *
                  MvPolynomial.X i ∈ M ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            exact (M ^ 2).sum_mem fun i _ =>
              one_add_pow_sub_linear_mem_sq M (hX_mem i) _
          convert (M ^ 2).add_mem hStep1' hStep2 using 1
          ring
        have hSum := M.add_mem (Ideal.pow_le_self (by decide) hDiff) hLin
        convert hSum using 1
        ring
      have hMapPc : π (P_c ^ (p - 1)) = (MonoidAlgebra.single c.1 1 - 1) ^ (p - 1) := by
        rw [map_pow, hElemPoly c.1]
      rw [← hMapPc]
      exact Ideal.mem_map_of_mem π.toRingHom (Ideal.pow_mem_pow hPc_mem (p - 1))
    have hfMap : π.toRingHom f ∈ Ideal.map π.toRingHom (M ^ (p - 1)) := hSpanLe hf
    rw [Ideal.mem_map_iff_of_surjective π.toRingHom (piZModPowEvalAlgHom_surjective hp ha1)]
      at hfMap
    rcases hfMap with ⟨g, hg, hgf⟩
    have hdiff : f - g ∈ RingHom.ker π.toRingHom := by
      rw [RingHom.mem_ker, map_sub, hgf, sub_self]
    rw [ker_piZModPowEvalAlgHom hp ha1] at hdiff
    have hdiffMem : f - g ∈ M ^ (p - 1) := hPowPLe (hFrobLePowP hdiff)
    have hfEq : f = (f - g) + g := (sub_add_cancel f g).symm
    rw [hfEq]
    exact (M ^ (p - 1)).add_mem hdiffMem hg
  · have hStep : M ^ (p - 1) ≤ K ⊔ M ^ p := by
      rw [MvPolynomial.pow_idealOfVars_eq_span, Ideal.span_le]
      rintro _ ⟨d, hd, rfl⟩
      have hSpanMem := monomial_mem_span_linearForm_pow hp hd
      have hLinPowMem : ∀ a : Fin r → ZMod p,
          (∑ i : Fin r, MvPolynomial.C (a i) * MvPolynomial.X i) ^ (p - 1) ∈ K ⊔ M ^ p := by
        intro a
        by_cases ha0 : a = 0
        · subst ha0
          have hp1_ne0 : p - 1 ≠ 0 := by have := hp.two_le; omega
          simp [zero_pow hp1_ne0]
        · let g_a : ∀ _ : Fin r, Multiplicative (ZMod (p ^ 1)) :=
            fun i => Multiplicative.ofAdd (((a i).val : ℕ) : ZMod (p ^ 1))
          have hga_val : ∀ i : Fin r, (Multiplicative.toAdd (g_a i)).val = (a i).val := by
            intro i
            have hlt : (a i).val < p ^ 1 := by rw [pow_one]; exact ZMod.val_lt (a i)
            exact ZMod.val_natCast_of_lt hlt
          have hga_ne1 : g_a ≠ 1 := by
            intro h1
            apply ha0
            ext i
            have hi := congrArg (fun u => (Multiplicative.toAdd (u i)).val) h1
            rw [hga_val i, Pi.one_apply, toAdd_one, ZMod.val_zero] at hi
            exact ZMod.val_injective p (hi.trans ZMod.val_zero.symm)
          have hga_pow_p : g_a ^ p = 1 := by
            funext i
            apply Multiplicative.toAdd.injective
            rw [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one, nsmul_eq_mul, hp0_pow1, zero_mul]
          have hOrdGa : orderOf g_a = p := by
            have hdvd : orderOf g_a ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hga_pow_p
            have hne1 : orderOf g_a ≠ 1 := fun h1 => hga_ne1 (orderOf_eq_one_iff.mp h1)
            exact ((hp.dvd_iff_eq hne1).mp hdvd).symm
          let C_a := Subgroup.zpowers g_a
          have hCardCa : Nat.card C_a = p := by rw [Nat.card_zpowers, hOrdGa]
          let P_a : MvPolynomial (Fin r) (ZMod p) :=
            (∏ i : Fin r, (1 + MvPolynomial.X i) ^ (a i).val) - 1
          have hPa_eq : P_a =
              (∏ i : Fin r, (1 + MvPolynomial.X i) ^ (Multiplicative.toAdd (g_a i)).val) - 1 := by
            dsimp only [P_a]
            simp_rw [hga_val]
          have hPa_mem_K : P_a ^ (p - 1) ∈ K := by
            rw [Ideal.mem_comap]
            change π (P_a ^ (p - 1)) ∈ _
            rw [map_pow, hPa_eq, hElemPoly g_a,
              ← hSubgroupSumEq C_a g_a hCardCa (Subgroup.mem_zpowers g_a) hga_ne1,
              orderPSubgroupSumIdeal_def]
            exact Ideal.subset_span ⟨C_a, hCardCa, rfl⟩
          let l_a : MvPolynomial (Fin r) (ZMod p) :=
            ∑ i : Fin r, MvPolynomial.C (a i) * MvPolynomial.X i
          have hla_mem : l_a ∈ M :=
            M.sum_mem fun i _ => Ideal.mul_mem_left _ _ (hX_mem i)
          have hha_mem : P_a - l_a ∈ M ^ 2 := by
            have hCast_a : ∀ i : Fin r,
                ((a i).val : MvPolynomial (Fin r) (ZMod p)) = MvPolynomial.C (a i) := by
              intro i
              rw [← map_natCast MvPolynomial.C (a i).val, ZMod.natCast_zmod_val]
            have hStep1 := prod_one_add_sub_sum_mem_sq M Finset.univ
              (fun i => (1 + MvPolynomial.X i) ^ (a i).val - 1)
              (fun i _ => by
                have h1 := one_add_pow_sub_linear_mem_sq M (hX_mem i) (a i).val
                have h2 : ((a i).val : MvPolynomial (Fin r) (ZMod p)) * MvPolynomial.X i ∈ M :=
                  Ideal.mul_mem_left _ _ (hX_mem i)
                have h3 := M.add_mem (Ideal.pow_le_self (by decide) h1) h2
                convert h3 using 1
                ring)
            have hStep1' : P_a - ∑ i : Fin r, ((1 + MvPolynomial.X i) ^ (a i).val - 1) ∈
                M ^ 2 := by
              simpa [P_a] using hStep1
            have hStep2 : (∑ i : Fin r, ((1 + MvPolynomial.X i) ^ (a i).val - 1)) - l_a ∈
                M ^ 2 := by
              simp only [l_a, ← hCast_a, ← Finset.sum_sub_distrib]
              exact (M ^ 2).sum_mem fun i _ =>
                one_add_pow_sub_linear_mem_sq M (hX_mem i) (a i).val
            convert (M ^ 2).add_mem hStep1' hStep2 using 1
            ring
          have hPowDiff : P_a ^ (p - 1) - l_a ^ (p - 1) ∈ M ^ p := by
            have hp_eq : p - 1 + 1 = p := by have := hp.two_le; omega
            have hMem := add_mem_sq_pow_sub M hla_mem hha_mem (p - 1)
            rwa [add_sub_cancel, hp_eq] at hMem
          have hSubMem : P_a ^ (p - 1) - (P_a ^ (p - 1) - l_a ^ (p - 1)) ∈ K ⊔ M ^ p :=
            (K ⊔ M ^ p).sub_mem (Ideal.mem_sup_left hPa_mem_K) (Ideal.mem_sup_right hPowDiff)
          simpa using hSubMem
      have hSubSpan : Submodule.span (ZMod p)
          (Set.range fun a : Fin r → ZMod p =>
            (∑ i : Fin r, MvPolynomial.C (a i) * MvPolynomial.X i) ^ (p - 1)) ≤
          (K ⊔ M ^ p).restrictScalars (ZMod p) := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact hLinPowMem a
      exact hSubSpan hSpanMem
    have hIter : ∀ t : ℕ, M ^ (p - 1) ≤ K ⊔ M ^ (p - 1 + t) := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        refine iht.trans (sup_le le_sup_left ?_)
        rw [pow_add M (p - 1) t]
        refine (Ideal.mul_mono_left hStep).trans (Ideal.mul_le.mpr fun x hx y hy => ?_)
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rw [add_mul]
        refine (K ⊔ M ^ (p - 1 + (t + 1))).add_mem
          (Ideal.mem_sup_left (K.mul_mem_right y hx₁)) (Ideal.mem_sup_right ?_)
        have hp_add : p + t = p - 1 + (t + 1) := by have := hp.two_le; omega
        rw [← hp_add, pow_add]
        exact Ideal.mul_mem_mul hx₂ hy
    have hHighNilp : M ^ (p - 1 + r * p) ≤ K := by
      rw [MvPolynomial.pow_idealOfVars_eq_span, Ideal.span_le]
      rintro _ ⟨d, hd, rfl⟩
      dsimp only
      change d.degree = p - 1 + r * p at hd
      have hExistsGeP : ∃ i : Fin r, p ≤ d i := by
        by_contra hAllLt
        have hAllLt' : ∀ i : Fin r, d i < p := fun i =>
          not_le.mp fun hge => hAllLt ⟨i, hge⟩
        have hSumLe : ∑ i : Fin r, d i ≤ r * (p - 1) := by
          calc ∑ i : Fin r, d i
              ≤ ∑ _ : Fin r, (p - 1) := Finset.sum_le_sum fun i _ => by have := hAllLt' i; omega
            _ = r * (p - 1) := by simp
        rw [← Finsupp.degree_eq_sum, hd] at hSumLe
        have hp_two := hp.two_le
        have : r * (p - 1) + (p - 1) ≤ r * (p - 1) := by
          calc r * (p - 1) + (p - 1) ≤ r * p + (p - 1) :=
                Nat.add_le_add_right (Nat.mul_le_mul_left r (by omega)) _
            _ = p - 1 + r * p := add_comm _ _
            _ ≤ r * (p - 1) := hSumLe
        omega
      obtain ⟨i, hi⟩ := hExistsGeP
      let d' : Fin r →₀ ℕ := d - Finsupp.single i p
      have hd_eq : d' + Finsupp.single i p = d := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp [d', Nat.sub_add_cancel hi]
        · simp [d', Finsupp.single_eq_of_ne hji]
      have hFactor : MvPolynomial.monomial d (1 : ZMod p) =
          MvPolynomial.monomial d' 1 * (MvPolynomial.X i) ^ p := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hd_eq]
      rw [hFactor]
      apply Ideal.mul_mem_left
      apply hKerLeK
      rw [ker_piZModPowEvalAlgHom hp ha1, piZModPowFrobeniusIdeal_def]
      refine Ideal.subset_span ⟨i, ?_⟩
      rw [pow_one]
    exact (hIter (r * p)).trans (sup_le le_rfl hHighNilp)

theorem orderPSubgroupSumIdeal_congr (p : ℕ) {M N : Type*} [Group M] [Finite M] [Group N]
    [Finite N] (e : M ≃* N) :
    Ideal.map (MonoidAlgebra.mapDomainRingHom (ZMod p) e.toMonoidHom)
        (orderPSubgroupSumIdeal p M) =
      orderPSubgroupSumIdeal p N := by
  rw [orderPSubgroupSumIdeal_def, orderPSubgroupSumIdeal_def, Ideal.map_span]
  congr 1
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨C, hCardC, rfl⟩, rfl⟩
    let C' := C.map e.toMonoidHom
    let eC : C ≃* C' := Subgroup.equivMapOfInjective C e.toMonoidHom e.injective
    have hCardC' : Nat.card C' = p := by rw [← Nat.card_congr eC.toEquiv, hCardC]
    refine ⟨C', hCardC', ?_⟩
    let : Fintype C := Fintype.ofFinite C
    let : Fintype C' := Fintype.ofFinite C'
    rw [modPSubgroupSum_eq_sum, modPSubgroupSum_eq_sum, map_sum]
    refine Fintype.sum_equiv eC.toEquiv _ _ fun x => ?_
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rfl
  · rintro ⟨C', hCardC', rfl⟩
    let C := C'.map e.symm.toMonoidHom
    let eC : C' ≃* C := Subgroup.equivMapOfInjective C' e.symm.toMonoidHom e.symm.injective
    have hCardC : Nat.card C = p := by rw [← Nat.card_congr eC.toEquiv, hCardC']
    refine ⟨modPSubgroupSum p C, ⟨C, hCardC, rfl⟩, ?_⟩
    let : Fintype C := Fintype.ofFinite C
    let : Fintype C' := Fintype.ofFinite C'
    rw [modPSubgroupSum_eq_sum, modPSubgroupSum_eq_sum, map_sum]
    refine Fintype.sum_equiv eC.symm.toEquiv _ _ fun x => ?_
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    congr 1
    obtain ⟨y, _, hyx⟩ := Subgroup.mem_map.mp x.2
    have h1 : (eC.symm.toEquiv x : N) = y := by
      apply e.symm.injective
      have h2 : e.symm (eC.symm.toEquiv x : N) = (eC (eC.symm x) : M) := rfl
      rw [h2, eC.apply_symm_apply]
      exact hyx.symm
    rw [h1]
    change e ↑x = y
    rw [← hyx]
    exact e.apply_symm_apply y

/-- **Lemma 9 (`main.tex:281-285`)**: Let `G` be a non-cyclic finite abelian `p`-group with
`p`-primary invariant-factor type `(a_1, ..., a_r)` (`a_i > 0`) over an algebraically closed field
`k` of characteristic `0`. Equipping `Q_k(G)` with its canonical `ZMod p`-algebra structure from
Lemma 5, we have a `ZMod p`-algebra isomorphism
`Q_k(G) ≃ₐ[ZMod p] (ZMod p)[u_1, ..., u_r] ⧸ (u_1^{p^{a_1-1}}, ..., u_r^{p^{a_r-1}})^{p-1}`. -/
noncomputable def nonInducedRepRing_abelianPGroup_algEquiv (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {p r : ℕ} {G : Type u} [CommGroup G] [Finite G] {a : Fin r → ℕ}
    (hPG : IsPGroup p G) (hNonCyc : ¬ IsCyclic G) (hType : HasPPrimaryType p G a) :
    @AlgEquiv (ZMod p) (nonInducedRepRing k G)
      (MvPolynomial (Fin r) (ZMod p) ⧸
        scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1))
      _ _ _ (zmodAlgebraOfNonCyclicPPrimary k
        ⟨hType.1, by
          rw [pPrimaryComponent_eq_top_of_isPGroup hPG]
          exact fun hTop => hNonCyc
            (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)⟩) _ := by
  have hp : p.Prime := hType.1
  have ha : ∀ i, 0 < a i := hType.2.1
  let ePrim := hType.2.2.some
  have : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : ∀ i : Fin r, NeZero (p ^ a i) := fun i => ⟨pow_ne_zero (a i) hp.ne_zero⟩
  let : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  have ha1 : ∀ _ : Fin r, 0 < 1 := fun _ => Nat.one_pos
  have hGNonCycP : HasNonCyclicPPrimary p G :=
    ⟨hp, by
      rw [pPrimaryComponent_eq_top_of_isPGroup hPG]
      exact fun hTop => hNonCyc
        (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)⟩
  let _ : Algebra (ZMod p) (nonInducedRepRing k G) := zmodAlgebraOfNonCyclicPPrimary k hGNonCycP
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos))
  have := hasEnoughRootsOfUnity_exponent k (G := G)
  let eAG := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k).some
  let eTop : G ≃* pPrimaryComponent p G :=
    (MulEquiv.subgroupCongr (pPrimaryComponent_eq_top_of_isPGroup hPG)).trans Subgroup.topEquiv
      |>.symm
  let eA : (G →* kˣ) ≃* ∀ i : Fin r, Multiplicative (ZMod (p ^ a i)) :=
    eAG.trans (eTop.trans ePrim)
  let eqvModP : nonInducedRepRing k G ≃+*
      MonoidAlgebra (ZMod p) (G →* kˣ) ⧸ modPInducedIdeal k p G :=
    nonInducedRepRing_abelianPGroup_equiv_modP k hp hPG hNonCyc
  have hMapOrder : Ideal.map (MonoidAlgebra.mapDomainRingEquiv (ZMod p) eA).toRingHom
      (modPInducedIdeal k p G) =
      orderPSubgroupSumIdeal p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) := by
    rw [modPInducedIdeal_eq_orderPSubgroupSumIdeal k hp hPG,
      MonoidAlgebra.toRingHom_mapDomainRingEquiv]
    exact orderPSubgroupSumIdeal_congr p eA
  let eqvDom : (MonoidAlgebra (ZMod p) (G →* kˣ) ⧸ modPInducedIdeal k p G) ≃+*
      (MonoidAlgebra (ZMod p) (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) ⧸
        orderPSubgroupSumIdeal p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i)))) :=
    Ideal.quotientEquiv _ _ (MonoidAlgebra.mapDomainRingEquiv (ZMod p) eA) hMapOrder.symm
  let ePow1 : (Fin r → Multiplicative (ZMod p)) ≃*
      (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))) :=
    MulEquiv.piCongrRight fun _ => multiplicativeZModCongr (pow_one p).symm
  let embTors : (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))) →*
      (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) :=
    (pTorsionSubgroup p _).subtype.comp
      ((piZModPowPTorsionEquiv hp ha).toMonoidHom.comp ePow1.symm.toMonoidHom)
  have hOrderEqMap : orderPSubgroupSumIdeal p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) =
      Ideal.map (MonoidAlgebra.mapDomainRingHom (ZMod p) embTors)
        (orderPSubgroupSumIdeal p (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1)))) := by
    let P_a := ∀ i : Fin r, Multiplicative (ZMod (p ^ a i))
    let B := pTorsionSubgroup p P_a
    have hStepB : orderPSubgroupSumIdeal p P_a =
        Ideal.map (MonoidAlgebra.mapDomainRingHom (ZMod p) B.subtype)
          (orderPSubgroupSumIdeal p B) := by
      rw [orderPSubgroupSumIdeal_def, orderPSubgroupSumIdeal_def, Ideal.map_span]
      congr 1
      ext w
      simp only [Set.mem_image]
      constructor
      · rintro ⟨C, hCardC, rfl⟩
        let : Fintype C := Fintype.ofFinite C
        have hCB : C ≤ B := by
          intro x hx
          rw [mem_pTorsionSubgroup_iff]
          have hxC : (⟨x, hx⟩ : C) ^ p = 1 := by
            have hCardEq : Fintype.card C = p := Nat.card_eq_fintype_card.symm.trans hCardC
            have hpow := pow_card_eq_one (x := (⟨x, hx⟩ : C))
            rwa [hCardEq] at hpow
          exact congrArg Subtype.val hxC
        let C_B := C.subgroupOf B
        let eC : C_B ≃* C :=
          (Subgroup.equivMapOfInjective C_B B.subtype Subtype.val_injective).trans
            (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hCB))
        have hCardCB : Nat.card C_B = p := by rw [Nat.card_congr eC.toEquiv, hCardC]
        refine ⟨modPSubgroupSum p C_B, ⟨C_B, hCardCB, rfl⟩, ?_⟩
        let : Fintype C_B := Fintype.ofFinite C_B
        rw [modPSubgroupSum_eq_sum, modPSubgroupSum_eq_sum, map_sum]
        refine Fintype.sum_equiv eC.toEquiv _ _ fun x => ?_
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        rfl
      · rintro ⟨_, ⟨C_B, hCardCB, rfl⟩, rfl⟩
        let C := C_B.map B.subtype
        let eC : C_B ≃* C := Subgroup.equivMapOfInjective C_B B.subtype Subtype.val_injective
        have hCardC : Nat.card C = p := by rw [← Nat.card_congr eC.toEquiv, hCardCB]
        refine ⟨C, hCardC, ?_⟩
        let : Fintype C_B := Fintype.ofFinite C_B
        let : Fintype C := Fintype.ofFinite C
        rw [modPSubgroupSum_eq_sum, modPSubgroupSum_eq_sum, map_sum]
        refine Fintype.sum_equiv eC.toEquiv _ _ fun x => ?_
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        rfl
    have hStepTors := orderPSubgroupSumIdeal_congr p
      (ePow1.symm.trans (piZModPowPTorsionEquiv hp ha))
    rw [hStepB, ← hStepTors, Ideal.map_map, ← MonoidAlgebra.mapDomainRingHom_comp]
    rfl
  let π_A := piZModPowEvalAlgHom p a
  let π_B := piZModPowEvalAlgHom p (fun _ : Fin r => 1)
  let powSub : MvPolynomial (Fin r) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin r) (ZMod p) :=
    MvPolynomial.aeval fun i : Fin r => (MvPolynomial.X i) ^ (p ^ (a i - 1))
  have hCommDiag : (MonoidAlgebra.mapDomainRingHom (ZMod p) embTors).comp π_B.toRingHom =
      π_A.toRingHom.comp powSub.toRingHom := by
    change ((MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) embTors).comp π_B).toRingHom =
      (π_A.comp powSub).toRingHom
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, π_B, π_A, powSub, piZModPowEvalAlgHom_X, MvPolynomial.aeval_X,
      map_pow, sub_one_pow_char_pow_of_algebra_zmod hp, map_sub, map_one,
      MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_pow, one_pow]
    congr 2
    have heSymm : ePow1.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ 1)))) =
        Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod p)) := by
      apply ePow1.injective
      rw [ePow1.apply_symm_apply]
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [ePow1, MulEquiv.piCongrRight_apply, Pi.mulSingle_eq_same]
        exact (multiplicativeZModCongr_ofAdd_one (pow_one p).symm).symm
      · simp [ePow1, Pi.mulSingle_eq_of_ne hji]
    change (piZModPowPTorsionEquiv hp ha
      (ePow1.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)))).1 = _
    rw [heSymm, piZModPowPTorsionEquiv_mulSingle_one hp ha i]
  have hMapB : orderPSubgroupSumIdeal p (∀ _ : Fin r, Multiplicative (ZMod (p ^ 1))) =
      Ideal.map π_B.toRingHom ((MvPolynomial.idealOfVars (Fin r) (ZMod p)) ^ (p - 1)) := by
    rw [← comap_orderPSubgroupSumIdeal_elemAbelian (p := p)]
    exact (Ideal.map_comap_of_surjective π_B.toRingHom
      (piZModPowEvalAlgHom_surjective hp ha1) _).symm
  have hMapPowSub : Ideal.map powSub.toRingHom
      ((MvPolynomial.idealOfVars (Fin r) (ZMod p)) ^ (p - 1)) =
      scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1) := by
    rw [Ideal.map_pow, MvPolynomial.idealOfVars, Ideal.map_span, scaledVarsPowIdeal_def]
    congr 2
    ext f
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simp [powSub]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, ⟨i, rfl⟩, MvPolynomial.aeval_X _ i⟩
  have hOrderEqMapScaled :
      orderPSubgroupSumIdeal p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) =
        Ideal.map π_A.toRingHom
          (scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1)) := by
    rw [hOrderEqMap, hMapB, Ideal.map_map, hCommDiag, ← Ideal.map_map, hMapPowSub]
  have hKerALeScaled : RingHom.ker π_A.toRingHom ≤
      scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1) := by
    rw [ker_piZModPowEvalAlgHom hp ha, piZModPowFrobeniusIdeal_def, scaledVarsPowIdeal_def,
      Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hexp : p ^ a i = p ^ (a i - 1) * (p - 1) + p ^ (a i - 1) := by
      calc p ^ a i = p ^ (a i - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (ha i)]
        _ = p ^ (a i - 1) * ((p - 1) + 1) := by
            rw [Nat.sub_add_cancel (by have := hp.two_le; omega)]
        _ = p ^ (a i - 1) * (p - 1) + p ^ (a i - 1) := by ring
    rw [hexp, pow_add, pow_mul]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (p - 1))
  let quotMap := (Ideal.Quotient.mk
    (orderPSubgroupSumIdeal p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))))).comp π_A.toRingHom
  have hQuotSurj : Function.Surjective quotMap :=
    Ideal.Quotient.mk_surjective.comp (piZModPowEvalAlgHom_surjective hp ha)
  have hKerQuot : RingHom.ker quotMap =
      scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1) := by
    refine le_antisymm ?_ ?_
    · intro f hf
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        hOrderEqMapScaled,
        Ideal.mem_map_iff_of_surjective π_A.toRingHom (piZModPowEvalAlgHom_surjective hp ha)]
        at hf
      rcases hf with ⟨g, hg, hgf⟩
      have hdiff : f - g ∈ RingHom.ker π_A.toRingHom := by
        rw [RingHom.mem_ker, map_sub, hgf, sub_self]
      have hfEq : f = (f - g) + g := (sub_add_cancel f g).symm
      rw [hfEq]
      exact (scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1)).add_mem
        (hKerALeScaled hdiff) hg
    · intro f hf
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hOrderEqMapScaled]
      exact Ideal.mem_map_of_mem π_A.toRingHom hf
  let eqvPoly : (MvPolynomial (Fin r) (ZMod p) ⧸
      scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1)) ≃+*
      (MonoidAlgebra (ZMod p) (∀ i : Fin r, Multiplicative (ZMod (p ^ a i))) ⧸
        orderPSubgroupSumIdeal p (∀ i : Fin r, Multiplicative (ZMod (p ^ a i)))) :=
    (Ideal.quotEquivOfEq hKerQuot.symm).trans (RingHom.quotientKerEquivOfSurjective hQuotSurj)
  exact algEquivZModOfRingEquiv ((eqvModP.trans eqvDom).trans eqvPoly.symm)

/-- `𝔽_p`-dimension formula for Lemma 9:
`dim_{𝔽_p} Q_k(G) = p^{(∑_i a_i) - r} * (p + r - 2).choose r`. -/
theorem finrank_nonInducedRepRing_abelianPGroup (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {p r : ℕ} {G : Type u} [CommGroup G] [Finite G] {a : Fin r → ℕ}
    (hPG : IsPGroup p G) (hNonCyc : ¬ IsCyclic G) (hType : HasPPrimaryType p G a) :
    @Module.finrank (ZMod p) (nonInducedRepRing k G) _ _
      (zmodAlgebraOfNonCyclicPPrimary k
        ⟨hType.1, by
          rw [pPrimaryComponent_eq_top_of_isPGroup hPG]
          exact fun hTop => hNonCyc
            (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)⟩).toModule =
      p ^ ((∑ i : Fin r, a i) - r) * (p + r - 2).choose r := by
  have hp : p.Prime := hType.1
  have ha : ∀ i, 0 < a i := hType.2.1
  have : Fact p.Prime := ⟨hp⟩
  have hr_gt1 : 1 < r := by
    rw [← hType.pRank_eq]
    by_contra hle
    exact hNonCyc ((isCyclic_iff_pRank_le_one_of_isPGroup hp G hPG).mpr (not_lt.mp hle))
  let algEqv := nonInducedRepRing_abelianPGroup_algEquiv k hPG hNonCyc hType
  let _ : Algebra (ZMod p) (nonInducedRepRing k G) :=
    zmodAlgebraOfNonCyclicPPrimary k
      ⟨hp, by
        rw [pPrimaryComponent_eq_top_of_isPGroup hPG]
        exact fun hTop => hNonCyc
          (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)⟩
  rw [algEqv.toLinearEquiv.finrank_eq,
    finrank_quotient_scaledVarsPowIdeal (ZMod p) (by omega)
      (by have := hp.two_le; omega) (fun i => pow_pos hp.pos (a i - 1))]
  congr 1
  · have hProdPow : ∀ s : Finset (Fin r),
        (∏ i ∈ s, p ^ (a i - 1)) = p ^ ∑ i ∈ s, (a i - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
    rw [hProdPow Finset.univ]
    congr 1
    have hSum : (∑ i : Fin r, (a i - 1)) + r = ∑ i : Fin r, a i := by
      calc (∑ i : Fin r, (a i - 1)) + r
          = (∑ i : Fin r, (a i - 1)) + ∑ _ : Fin r, 1 := by simp
        _ = ∑ i : Fin r, (a i - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin r, a i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
    omega
  · have hEq : r + (p - 1) - 1 = p + r - 2 := by have := hp.two_le; omega
    rw [hEq]

/-- Any group isomorphic to `Fin r → Multiplicative (ZMod p)` with `p` prime and `1 < r` has a
non-cyclic `p`-primary component. -/
theorem hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian {p r : ℕ} (hp : p.Prime) (hr : 1 < r)
    {G : Type u} [CommGroup G] [Finite G] (eG : G ≃* (Fin r → Multiplicative (ZMod p))) :
    HasNonCyclicPPrimary p G := by
  let e1 : (Fin r → Multiplicative (ZMod p)) ≃* ∀ _ : Fin r, Multiplicative (ZMod (p ^ 1)) :=
    MulEquiv.piCongrRight fun _ => multiplicativeZModCongr (pow_one p).symm
  have hRank : pRank p G = r := by
    rw [pRank_congr p (eG.trans e1), pRank_pi_zmod_pow hp (fun _ => Nat.one_pos)]
  exact (hasNonCyclicPPrimary_iff_one_lt_pRank hp G).mpr (hRank ▸ hr)

/-- **Proposition 8 (`main.tex:203-207`)**: For an elementary abelian `p`-group `G ≃* C_p^r` with
`p` prime and `1 < r` over an algebraically closed field `k` of characteristic `0`,
`Q_k(G) ≃ₐ[ZMod p] (ZMod p)[u_1, ..., u_r] ⧸ (u_1, ..., u_r)^{p-1}`. -/
noncomputable def nonInducedRepRing_elementaryAbelian_algEquiv (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {p r : ℕ} (hp : p.Prime) (hr : 1 < r)
    {G : Type u} [CommGroup G] [Finite G] (eG : G ≃* (Fin r → Multiplicative (ZMod p))) :
    @AlgEquiv (ZMod p) (nonInducedRepRing k G)
      (MvPolynomial (Fin r) (ZMod p) ⧸ (MvPolynomial.idealOfVars (Fin r) (ZMod p)) ^ (p - 1))
      _ _ _ (zmodAlgebraOfNonCyclicPPrimary k
        (hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian hp hr eG)) _ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hPG : IsPGroup p G := by
    intro g
    refine ⟨1, ?_⟩
    apply eG.injective
    rw [map_pow, map_one, pow_one]
    funext i
    apply Multiplicative.toAdd.injective
    rw [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]
  let e1 : (Fin r → Multiplicative (ZMod p)) ≃*
      ∀ _ : Fin r, Multiplicative (ZMod (p ^ 1)) :=
    MulEquiv.piCongrRight fun _ => multiplicativeZModCongr (pow_one p).symm
  have hNonCycP := hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian hp hr eG
  have hNonCyc : ¬ IsCyclic G := by
    intro hCyc
    have hle := (isCyclic_iff_pRank_le_one_of_isPGroup hp G hPG).mp hCyc
    rw [pRank_congr p (eG.trans e1), pRank_pi_zmod_pow hp (fun _ => Nat.one_pos)] at hle
    omega
  have hType : HasPPrimaryType p G (fun _ : Fin r => 1) := by
    refine ⟨hp, fun _ => Nat.one_pos, ⟨?_⟩⟩
    exact (MulEquiv.subgroupCongr (pPrimaryComponent_eq_top_of_isPGroup hPG)).trans
      (Subgroup.topEquiv.trans (eG.trans e1))
  let eqv9 := nonInducedRepRing_abelianPGroup_algEquiv k hPG hNonCyc hType
  have hIdealEq : scaledVarsPowIdeal (ZMod p) (fun _ : Fin r => p ^ (1 - 1)) (p - 1) =
      (MvPolynomial.idealOfVars (Fin r) (ZMod p)) ^ (p - 1) := by
    simp [scaledVarsPowIdeal_ones]
  let _ : Algebra (ZMod p) (nonInducedRepRing k G) := zmodAlgebraOfNonCyclicPPrimary k hNonCycP
  exact algEquivZModOfRingEquiv (eqv9.toRingEquiv.trans (Ideal.quotEquivOfEq hIdealEq))

/-- Associated-graded dimension sum (`main.tex:267-268`): for `G ≃* C_p^r` with `p` prime and
`1 < r`, `dim_{𝔽_p} Q_k(G) = ∑_{d=0}^{p-2} (r + d - 1).choose d`. -/
theorem finrank_nonInducedRepRing_elementaryAbelian_eq_sum (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {p r : ℕ} (hp : p.Prime) (hr : 1 < r)
    {G : Type u} [CommGroup G] [Finite G] (eG : G ≃* (Fin r → Multiplicative (ZMod p))) :
    @Module.finrank (ZMod p) (nonInducedRepRing k G) _ _
      (zmodAlgebraOfNonCyclicPPrimary k
        (hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian hp hr eG)).toModule =
      ∑ d ∈ Finset.range (p - 1), (r + d - 1).choose d := by
  have : Fact p.Prime := ⟨hp⟩
  let eqv := nonInducedRepRing_elementaryAbelian_algEquiv k hp hr eG
  let _ : Algebra (ZMod p) (nonInducedRepRing k G) :=
    zmodAlgebraOfNonCyclicPPrimary k (hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian hp hr eG)
  rw [eqv.toLinearEquiv.finrank_eq, ← scaledVarsPowIdeal_ones,
    finrank_quotient_scaledVarsPowIdeal_eq_sum (ZMod p) (fun _ => Nat.one_pos) (p - 1)]
  simp

/-- Closed-form binomial dimension formula (`main.tex:267-270`): for `G ≃* C_p^r` with `p` prime and
`1 < r`, `dim_{𝔽_p} Q_k(G) = (r + p - 2).choose r`. -/
theorem finrank_nonInducedRepRing_elementaryAbelian (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {p r : ℕ} (hp : p.Prime) (hr : 1 < r)
    {G : Type u} [CommGroup G] [Finite G] (eG : G ≃* (Fin r → Multiplicative (ZMod p))) :
    @Module.finrank (ZMod p) (nonInducedRepRing k G) _ _
      (zmodAlgebraOfNonCyclicPPrimary k
        (hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian hp hr eG)).toModule =
      (r + p - 2).choose r := by
  rw [finrank_nonInducedRepRing_elementaryAbelian_eq_sum k hp hr eG,
    sum_range_choose_eq_choose (by omega) (by have := hp.two_le; omega)]
  have hSub : r + (p - 1) - 1 = r + p - 2 := by have := hp.two_le; omega
  rw [hSub]

end PropositionEightAndLemmaNine

section ExampleOne

/-- **Example 1 (`main.tex:273-275`)**: For `G ≃* C_3^2 := Fin 2 → Multiplicative (ZMod 3)`,
`Q_k(G) ≃ₐ[ZMod 3] (ZMod 3)[u, v] ⧸ (u, v)^2`. -/
noncomputable def nonInducedRepRing_c3_sq_algEquiv (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {G : Type u} [CommGroup G] [Finite G]
    (eG : G ≃* (Fin 2 → Multiplicative (ZMod 3))) :
    @AlgEquiv (ZMod 3) (nonInducedRepRing k G)
      (MvPolynomial (Fin 2) (ZMod 3) ⧸ (MvPolynomial.idealOfVars (Fin 2) (ZMod 3)) ^ 2)
      _ _ _ (zmodAlgebraOfNonCyclicPPrimary k
        (hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian Nat.prime_three (by decide) eG)) _ :=
  nonInducedRepRing_elementaryAbelian_algEquiv k Nat.prime_three (by decide) eG

/-- **Example 1 (`main.tex:275-276`)**: For `G ≃* C_3^2`, `Q_k(G)` has dimension `3` over
`ZMod 3`. -/
theorem finrank_nonInducedRepRing_c3_sq (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type u} [CommGroup G] [Finite G] (eG : G ≃* (Fin 2 → Multiplicative (ZMod 3))) :
    @Module.finrank (ZMod 3) (nonInducedRepRing k G) _ _
      (zmodAlgebraOfNonCyclicPPrimary k
        (hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian Nat.prime_three (by decide)
          eG)).toModule = 3 := by
  rw [finrank_nonInducedRepRing_elementaryAbelian k Nat.prime_three (by decide) eG]
  decide

/-- **Example 1 (`main.tex:276-277`)**: For `G ≃* C_3^2` and any linear characters `χ, ψ` of `G`,
the shifted classes `u := [χ] - [1]` and `v := [ψ] - [1]` in `Q_k(G)` satisfy `u^2 = 0`,
`u * v = 0`, and `v^2 = 0`. -/
theorem shifted_linearChar_relations_c3_sq (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type u} [CommGroup G] [Finite G] (eG : G ≃* (Fin 2 → Multiplicative (ZMod 3)))
    (χ ψ : G →* kˣ) :
    let u : nonInducedRepRing k G := nonInducedMk k G (linearCharClass k χ - 1)
    let v : nonInducedRepRing k G := nonInducedMk k G (linearCharClass k ψ - 1)
    u ^ 2 = 0 ∧ u * v = 0 ∧ v ^ 2 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos))
  have hPG : IsPGroup 3 G := by
    intro g
    refine ⟨1, ?_⟩
    apply eG.injective
    rw [map_pow, map_one, pow_one]
    funext i
    apply Multiplicative.toAdd.injective
    rw [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]
  let e1 : (Fin 2 → Multiplicative (ZMod 3)) ≃* ∀ _ : Fin 2, Multiplicative (ZMod (3 ^ 1)) :=
    MulEquiv.piCongrRight fun _ => multiplicativeZModCongr (pow_one 3).symm
  have hNonCycP :=
    hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian Nat.prime_three (by decide) eG
  have := hasEnoughRootsOfUnity_exponent k (G := G)
  let eAG := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k).some
  let eA : (G →* kˣ) ≃* ∀ _ : Fin 2, Multiplicative (ZMod (3 ^ 1)) := eAG.trans (eG.trans e1)
  let augAlg : MonoidAlgebra (ZMod 3) (G →* kˣ) →ₐ[ZMod 3] ZMod 3 :=
    MonoidAlgebra.lift (R := ZMod 3) (M := G →* kˣ) (A := ZMod 3) (1 : (G →* kˣ) →* ZMod 3)
  let aug : MonoidAlgebra (ZMod 3) (G →* kˣ) →+* ZMod 3 := augAlg.toRingHom
  have hAugPow2Le : (RingHom.ker aug) ^ 2 ≤ modPInducedIdeal k 3 G := by
    let domEqv := MonoidAlgebra.mapDomainRingEquiv (ZMod 3) eA
    let π := piZModPowEvalAlgHom 3 (fun _ : Fin 2 => 1)
    let augPoly : MvPolynomial (Fin 2) (ZMod 3) →+* ZMod 3 :=
      (MvPolynomial.aeval (0 : Fin 2 → ZMod 3)).toRingHom
    have hKerAugPoly : RingHom.ker augPoly = MvPolynomial.idealOfVars (Fin 2) (ZMod 3) := by
      refine le_antisymm ?_ ?_
      · intro f hf
        rw [RingHom.mem_ker] at hf
        have hf0 : f.coeff 0 = 0 := by
          simpa [augPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_zero,
            MvPolynomial.constantCoeff_eq] using hf
        rw [MvPolynomial.idealOfVars, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
        intro m hm
        by_contra hAll0
        have hm0 : m = 0 := by
          ext i
          exact not_ne_iff.mp fun hne => hAll0 ⟨i, Set.mem_univ i, hne⟩
        subst hm0
        exact (MvPolynomial.mem_support_iff.mp hm) hf0
      · rw [MvPolynomial.idealOfVars, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp [augPoly]
    have hAugComm : (aug.comp domEqv.symm.toRingHom).comp π.toRingHom = augPoly := by
      have hAlg : (augAlg.comp
          ((MonoidAlgebra.domCongr (ZMod 3) (ZMod 3) eA.symm).toAlgHom.comp π)) =
          MvPolynomial.aeval (0 : Fin 2 → ZMod 3) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [augAlg, π, piZModPowEvalAlgHom_X]
      exact congrArg AlgHom.toRingHom hAlg
    have hPreKer : Ideal.comap (domEqv.symm.toRingHom.comp π.toRingHom) (RingHom.ker aug) =
        MvPolynomial.idealOfVars (Fin 2) (ZMod 3) := by
      rw [← hKerAugPoly, ← hAugComm]
      rfl
    have hSurjComp : Function.Surjective (domEqv.symm.toRingHom.comp π.toRingHom) :=
      domEqv.symm.surjective.comp (piZModPowEvalAlgHom_surjective Nat.prime_three
        (fun _ => Nat.one_pos))
    have hKerEqMap : RingHom.ker aug =
        Ideal.map (domEqv.symm.toRingHom.comp π.toRingHom)
          (MvPolynomial.idealOfVars (Fin 2) (ZMod 3)) := by
      rw [← hPreKer]
      exact (Ideal.map_comap_of_surjective _ hSurjComp _).symm
    rw [hKerEqMap, ← Ideal.map_pow, Ideal.map_le_iff_le_comap, ← Ideal.comap_comap,
      modPInducedIdeal_eq_orderPSubgroupSumIdeal k Nat.prime_three hPG]
    have hComapDom : Ideal.comap domEqv.symm.toRingHom (orderPSubgroupSumIdeal 3 (G →* kˣ)) =
        orderPSubgroupSumIdeal 3 (∀ _ : Fin 2, Multiplicative (ZMod (3 ^ 1))) := by
      have hMap := orderPSubgroupSumIdeal_congr 3 eA
      have hDomHom : domEqv.toRingHom = MonoidAlgebra.mapDomainRingHom (ZMod 3) eA.toMonoidHom :=
        MonoidAlgebra.toRingHom_mapDomainRingEquiv eA
      rw [← hDomHom] at hMap
      rw [← hMap]
      ext x
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective domEqv.toRingHom domEqv.surjective]
      exact ⟨fun hx => ⟨domEqv.symm x, hx, domEqv.apply_symm_apply x⟩,
        fun ⟨y, hy, hyx⟩ => by
          have hx : domEqv.symm x = y := by
            rw [← hyx]
            exact domEqv.symm_apply_apply y
          rwa [← hx] at hy⟩
    rw [hComapDom]
    exact le_of_eq (comap_orderPSubgroupSumIdeal_elemAbelian (p := 3)).symm
  have hProdZero : ∀ μ ν : G →* kˣ,
      nonInducedMk k G (linearCharClass k μ - 1) *
        nonInducedMk k G (linearCharClass k ν - 1) = 0 := by
    intro μ ν
    rw [← map_mul]
    change Ideal.Quotient.mk (fullInducedIdeal k G) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hToModP : ∀ τ : G →* kˣ,
        modPReduction 3 (G →* kˣ)
          ((abelianRepRingEquivMonoidAlgebra k).symm (linearCharClass k τ - 1)) ∈
            RingHom.ker aug := by
      intro τ
      rw [map_sub, map_one, abelianRepRingEquivMonoidAlgebra_symm_linearCharClass, map_sub,
        map_one, modPReduction_single, Int.cast_one, RingHom.mem_ker, map_sub, map_one]
      change augAlg (MonoidAlgebra.single τ 1) - 1 = 0
      simp [augAlg]
    have hProdModP : modPReduction 3 (G →* kˣ)
        ((abelianRepRingEquivMonoidAlgebra k).symm
          ((linearCharClass k μ - 1) * (linearCharClass k ν - 1))) ∈
            modPInducedIdeal k 3 G := by
      rw [map_mul, map_mul]
      apply hAugPow2Le
      rw [sq]
      exact Ideal.mul_mem_mul (hToModP μ) (hToModP ν)
    let xInt := (abelianRepRingEquivMonoidAlgebra k).symm
      ((linearCharClass k μ - 1) * (linearCharClass k ν - 1))
    rw [modPInducedIdeal_def,
      Ideal.mem_map_iff_of_surjective _ (modPReduction_surjective 3 (G →* kˣ))] at hProdModP
    rcases hProdModP with ⟨y, hy, hyx⟩
    have hdiff : xInt - y ∈ RingHom.ker (modPReduction 3 (G →* kˣ)) := by
      rw [RingHom.mem_ker, map_sub, hyx, sub_self]
    rw [ker_modPReduction, Ideal.mem_span_singleton] at hdiff
    rcases hdiff with ⟨q, hq⟩
    have hxEq : xInt = y + ((3 : ℕ) : MonoidAlgebra ℤ (G →* kˣ)) * q := by
      simpa using sub_eq_iff_eq_add'.mp hq
    have hpMemJ : ((3 : ℕ) : MonoidAlgebra ℤ (G →* kˣ)) ∈
        Ideal.comap (abelianRepRingEquivMonoidAlgebra k).toRingHom (fullInducedIdeal k G) := by
      rw [Ideal.mem_comap, map_natCast]
      have h0 := natCast_prime_nonInducedRepRing_eq_zero k hNonCycP
      rw [← map_natCast (nonInducedMk k G) 3] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hxMem : xInt ∈
        Ideal.comap (abelianRepRingEquivMonoidAlgebra k).toRingHom (fullInducedIdeal k G) := by
      rw [hxEq]
      exact Ideal.add_mem _ hy (Ideal.mul_mem_right q _ hpMemJ)
    rw [Ideal.mem_comap] at hxMem
    simpa [xInt] using hxMem
  refine ⟨?_, hProdZero χ ψ, ?_⟩
  · rw [sq]
    exact hProdZero χ χ
  · rw [sq]
    exact hProdZero ψ ψ

end ExampleOne

end Papers.arxiv_2610_33086
