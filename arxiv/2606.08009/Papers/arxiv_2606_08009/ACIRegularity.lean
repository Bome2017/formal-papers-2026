module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Mafi, Rando Rasul Qadir, "On the
   Regularity of Dominant and Almost Complete Intersection Monomial Ideals", arXiv:2606.08009,
   https://arxiv.org/abs/2606.08009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08009.ScarfRegularity

/-!
# Explicit Regularity Formulas for Almost Complete Intersection Monomial Ideals

Over a field `k` and a finite variable index type `V`, this module establishes Theorem 1.6,
proving the explicit Castelnuovo–Mumford regularity formulas for both
semidominant and dominant almost complete intersection (ACI) monomial ideals (`\label{eq5}`, and
repaired `\label{dreg}`), together with the regularity formula for complete
intersection monomial ideals and a compiling counterexample refuting the unguarded cutoff version of
`\label{dreg}`.

## Main declarations

- `Papers.arxiv_2606_08009.degree_erase_last_sup_aci`: degree identity for the omitted-generator
  LCM in minimal-LCM-divisible ACI tuples.
- `Papers.arxiv_2606_08009.polyReg_ofIdeal_completeIntersection_monomial`: regularity of
  complete intersection monomial ideals.
- `Papers.arxiv_2606_08009.polyReg_quotient_of_aci_minimalLcm`,
  `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_aci_minimalLcm`: regularity of semidominant ACI
  monomial ideals.
- `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_aci_not_le_sup`,
  `Papers.arxiv_2606_08009.polyReg_ofIdeal_of_aci_not_le_sup_cutoff`: regularity of dominant ACI
  monomial ideals (repaired `\label{dreg}`).
- `Papers.arxiv_2606_08009.theorem16_dreg_literal_counterexample`: compiling counterexample
  in `ℚ[x_1, x_2, x_3]` refuting the unguarded cutoff form of `\label{dreg}`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
Theorem 1.6 `\label{th1.3}`, lines 175–209).

## Formalization Notes

In `Manuscript.tex` (`arXiv:2606.08009`, Theorem 1.6, lines 180–183), the hypothesis asks only
for some `1 ≤ h ≤ q` such that
`supp(u_j) ∩ supp(u_{q+1})` is nonempty for `1 ≤ j ≤ h`, omitting the disjointness condition
`supp(u_j) ∩ supp(u_{q+1}) = ∅` for `h < j ≤ q`. Without disjointness for `j > h`, the partial GCD
sum stops early and refutes `\label{dreg}` on `(x_1^2, x_2^2, x_1 x_2 x_3)` in `ℚ[x_1, x_2, x_3]`
with `h = 1` (`theorem16_dreg_literal_counterexample`: formula gives `4` while `reg(I) = 3`).
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators

section Theorem16
universe u
variable {V k : Type u}

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma finset_sup_apply_eq {ι : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

private lemma degree_le_add_card_of_forall_succ_le' [Finite V] {α β : V →₀ ℕ} (hle : α ≤ β)
    {S : Finset V} (hS : ∀ v ∈ S, α v + 1 ≤ β v) : α.degree + S.card ≤ β.degree := by
  classical
  let _ := Fintype.ofFinite V
  simp only [Finsupp.degree_eq_sum]
  rw [← Finset.sum_add_sum_compl S α, ← Finset.sum_add_sum_compl S β]
  have h1 : (∑ v ∈ S, α v) + S.card ≤ ∑ v ∈ S, β v := by
    rw [show S.card = ∑ _ ∈ S, 1 from by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv ↦ hS v hv
  have h2 : ∑ v ∈ Sᶜ, α v ≤ ∑ v ∈ Sᶜ, β v := Finset.sum_le_sum fun v _ ↦ hle v
  omega

private lemma sup_degree_sub_card_le_of_subset_dom [Finite V] {m : ℕ}
    {u : Fin m → V →₀ ℕ} (hinj : Function.Injective u) {τ σ : Finset (Fin m)} (hτσ : τ ⊆ σ)
    (hdom : ∀ a ∈ σ \ τ, IsDominantIn (Set.range u) (u a)) :
    ((τ.sup u).degree : ℤ) - (τ.card : ℤ) ≤ ((σ.sup u).degree : ℤ) - (σ.card : ℤ) := by
  classical
  choose xDom hxDom_supp hxDom_lt using fun a (ha : a ∈ σ \ τ) ↦ hdom a ha
  have hx_inj : ∀ a ∈ σ \ τ, ∀ b ∈ σ \ τ, ∀ ha hb, xDom a ha = xDom b hb → a = b := by
    intro a _ b _ ha hb heq
    by_contra hab
    have h1 := hxDom_lt a ha (u b) ⟨b, rfl⟩ (hinj.ne (Ne.symm hab))
    have h2 := hxDom_lt b hb (u a) ⟨a, rfl⟩ (hinj.ne hab)
    rw [← heq] at h2
    omega
  have hx_sub : ∀ a (ha : a ∈ σ \ τ), (τ.sup u) (xDom a ha) + 1 ≤ (σ.sup u) (xDom a ha) := by
    intro a ha
    have haσ : a ∈ σ := (Finset.mem_sdiff.mp ha).1
    have haτ : a ∉ τ := (Finset.mem_sdiff.mp ha).2
    have hpos : 0 < u a (xDom a ha) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hxDom_supp a ha))
    have hlt : (τ.sup u) (xDom a ha) < u a (xDom a ha) := by
      rw [finset_sup_apply_eq]
      exact (Finset.sup_lt_iff hpos).mpr fun b hb ↦
        hxDom_lt a ha (u b) ⟨b, rfl⟩ (hinj.ne fun hba ↦ haτ (hba ▸ hb))
    have hle_σ : u a (xDom a ha) ≤ (σ.sup u) (xDom a ha) := by
      rw [finset_sup_apply_eq]
      exact Finset.le_sup (f := fun r ↦ u r (xDom a ha)) haσ
    omega
  let S : Finset V := (σ \ τ).attach.image fun a ↦ xDom a.1 a.2
  have hS_card : S.card = (σ \ τ).card := by
    calc S.card = (σ \ τ).attach.card := Finset.card_image_of_injOn fun a _ b _ heq ↦
            Subtype.ext (hx_inj a.1 a.2 b.1 b.2 a.2 b.2 heq)
      _ = (σ \ τ).card := Finset.card_attach
  have hdeg := degree_le_add_card_of_forall_succ_le' (Finset.sup_mono hτσ) (S := S) fun v hv ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact hx_sub a.1 a.2
  have hcard : σ.card = τ.card + (σ \ τ).card := by
    have := Finset.card_sdiff_add_card_eq_card hτσ
    omega
  rw [hS_card] at hdeg
  omega

private lemma sup_disjoint_degree_sum {ι : Type*} (s : Finset ι) (f : ι → V →₀ ℕ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a).support (f b).support) :
    (s.sup f).degree = ∑ a ∈ s, (f a).degree := by
  classical
  have hdeg_add : ∀ α β : V →₀ ℕ, (α + β).degree = α.degree + β.degree := fun α β ↦ by
    simp only [Finsupp.degree_eq_weight_one, map_add]
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have hdisj_s : Disjoint (f a).support (s.sup f).support := by
        rw [Finset.disjoint_left]
        intro v hva hvs
        rw [Finsupp.mem_support_iff, finset_sup_apply_eq] at hvs
        have hpos : 0 < s.sup fun b ↦ f b v := Nat.pos_of_ne_zero hvs
        obtain ⟨b, hbs, hbv⟩ := Finset.lt_sup_iff.mp hpos
        have hab : a ≠ b := fun h ↦ ha (h ▸ hbs)
        exact Finset.disjoint_left.mp
          (hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hbs) hab)
          hva (Finsupp.mem_support_iff.mpr hbv.ne')
      have hadd : f a ⊔ s.sup f = f a + s.sup f := Finsupp.ext fun v ↦ by
        simp only [Finsupp.sup_apply, Finsupp.add_apply]
        by_cases hva : v ∈ (f a).support
        · have hv0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_s hva)
          omega
        · have hva0 := Finsupp.notMem_support_iff.mp hva
          omega
      rw [hadd, hdeg_add, ih fun x hx y hy hxy ↦
        hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy]

/-- **Equation `\label{eq5}`:** for an ACI generator tuple `u : Fin (q + 1) → V →₀ ℕ` in
`IsMinimalLcmDivisibleACITuple u s` form and any `j : Fin q` with `j.1 < s`,
`deg(lcm(u_0, ..., \hat{u_j}, ..., u_{q-1}, u_q)) = ∑ i, deg(u_i) - deg(u_j / gcd(u_j, u_q))`. -/
theorem degree_erase_last_sup_aci [CommRing k]
    {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s)
    {j : Fin q} (_ : j.1 < s) :
    ((Finset.univ.erase j.castSucc).sup u).degree =
      (∑ i : Fin q, (u i.castSucc).degree) -
        (u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree := by
  classical
  let g : Fin (q + 1) → V →₀ ℕ := fun r ↦
    if r = j.castSucc then monomialGcd (u j.castSucc) (u (Fin.last q))
    else if r = Fin.last q then 0
    else u r
  have hsup_eq : (Finset.univ.erase j.castSucc).sup u =
      Finset.univ.sup (fun i : Fin q ↦ g i.castSucc) := by
    refine Finsupp.ext fun v ↦ ?_
    simp only [finset_sup_apply_eq]
    by_cases hvj : v ∈ (u j.castSucc).support
    · have hother : ∀ i : Fin q, i ≠ j → u i.castSucc v = 0 := fun i hij ↦
        Finsupp.notMem_support_iff.mp
          (Finset.disjoint_right.mp (hu.pairwise_disjoint_support hij) hvj)
      have hlast_le : u (Fin.last q) v ≤ u j.castSucc v := by
        by_cases hvl : v ∈ (u (Fin.last q)).support
        · exact (hu.one_le_and_last_le_castSucc_of_mem_support hm hvj hvl).2
        · rw [Finsupp.notMem_support_iff.mp hvl]; exact Nat.zero_le _
      have hLHS : ((Finset.univ.erase j.castSucc).sup fun r ↦ u r v) = u (Fin.last q) v := by
        refine le_antisymm (Finset.sup_le fun r hr ↦ ?_)
          (Finset.le_sup (f := fun r ↦ u r v)
            (Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩))
        rcases Fin.eq_castSucc_or_eq_last r with ⟨i, rfl⟩ | rfl
        · have hij : i ≠ j := fun h ↦ (Finset.mem_erase.mp hr).1 (congrArg Fin.castSucc h)
          rw [hother i hij]; exact Nat.zero_le _
        · exact le_rfl
      have hRHS : (Finset.univ.sup fun i : Fin q ↦ g i.castSucc v) = u (Fin.last q) v := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
        · by_cases hij : i = j
          · subst hij; simp [g, hlast_le]
          · simp [g, Fin.castSucc_inj.not.mpr hij, Fin.castSucc_ne_last i, hother i hij]
        · have hj_le := Finset.le_sup (f := fun i : Fin q ↦ g i.castSucc v) (Finset.mem_univ j)
          simpa [g, hlast_le] using hj_le
      rw [hLHS, hRHS]
    · have hvj0 : u j.castSucc v = 0 := Finsupp.notMem_support_iff.mp hvj
      have hlast_le_other : u (Fin.last q) v ≤
          (Finset.univ.erase j).sup fun i : Fin q ↦ u i.castSucc v := by
        by_cases hvl : v ∈ (u (Fin.last q)).support
        · obtain ⟨i, _, hvi⟩ := Set.mem_iUnion₂.mp (hu.support_last_subset_iUnion hm hvl)
          have hij : i ≠ j := fun h ↦ hvj (h ▸ hvi)
          exact (hu.one_le_and_last_le_castSucc_of_mem_support hm hvi hvl).2.trans
            (Finset.le_sup (f := fun t : Fin q ↦ u t.castSucc v)
              (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
        · rw [Finsupp.notMem_support_iff.mp hvl]; exact Nat.zero_le _
      have hLHS : ((Finset.univ.erase j.castSucc).sup fun r ↦ u r v) =
          (Finset.univ.erase j).sup fun i : Fin q ↦ u i.castSucc v := by
        refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
        · rcases Fin.eq_castSucc_or_eq_last r with ⟨i, rfl⟩ | rfl
          · have hij : i ≠ j := fun h ↦ (Finset.mem_erase.mp hr).1 (congrArg Fin.castSucc h)
            exact Finset.le_sup (f := fun t : Fin q ↦ u t.castSucc v)
              (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
          · exact hlast_le_other
        · exact Finset.le_sup (f := fun r ↦ u r v)
            (Finset.mem_erase.mpr ⟨Fin.castSucc_inj.not.mpr (Finset.mem_erase.mp hi).1,
              Finset.mem_univ _⟩)
      have hRHS : (Finset.univ.sup fun i : Fin q ↦ g i.castSucc v) =
          (Finset.univ.erase j).sup fun i : Fin q ↦ u i.castSucc v := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
        · by_cases hij : i = j
          · subst hij; simp [g, hvj0]
          · simp only [g, Fin.castSucc_inj.not.mpr hij, Fin.castSucc_ne_last i, ↓reduceIte]
            exact Finset.le_sup (f := fun t : Fin q ↦ u t.castSucc v)
              (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        · have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have := Finset.le_sup (f := fun t : Fin q ↦ g t.castSucc v) (Finset.mem_univ i)
          simpa [g, Fin.castSucc_inj.not.mpr hij, Fin.castSucc_ne_last i] using this
      rw [hLHS, hRHS]
  have hdisj_g : Pairwise fun a b : Fin q ↦
      Disjoint (g a.castSucc).support (g b.castSucc).support := fun a b hab ↦ by
    refine Finset.disjoint_left.mpr fun v hva hvb ↦ ?_
    have ha_sub : (g a.castSucc).support ⊆ (u a.castSucc).support := by
      intro x hx
      by_cases haj : a = j
      · subst haj
        simp only [g, ↓reduceIte, Finsupp.mem_support_iff, monomialGcd_apply] at hx ⊢
        omega
      · simpa [g, Fin.castSucc_inj.not.mpr haj, Fin.castSucc_ne_last a] using hx
    have hb_sub : (g b.castSucc).support ⊆ (u b.castSucc).support := by
      intro x hx
      by_cases hbj : b = j
      · subst hbj
        simp only [g, ↓reduceIte, Finsupp.mem_support_iff, monomialGcd_apply] at hx ⊢
        omega
      · simpa [g, Fin.castSucc_inj.not.mpr hbj, Fin.castSucc_ne_last b] using hx
    exact Finset.disjoint_left.mp (hu.pairwise_disjoint_support hab) (ha_sub hva) (hb_sub hvb)
  rw [hsup_eq, sup_disjoint_degree_sum Finset.univ (fun i : Fin q ↦ g i.castSucc)
    (fun a _ b _ hab ↦ hdisj_g hab)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i : Fin q ↦ (u i.castSucc).degree) (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (g i.castSucc).degree =
      ∑ i ∈ Finset.univ.erase j, (u i.castSucc).degree :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [g, Fin.castSucc_inj.not.mpr hij, Fin.castSucc_ne_last i]
  have hj_gcd : (g j.castSucc).degree = (monomialGcd (u j.castSucc) (u (Fin.last q))).degree := by
    simp [g]
  have hdeg := degree_sub_monomialGcd_add_degree_monomialGcd (u j.castSucc) (u (Fin.last q))
  rw [hrest, hj_gcd]
  omega

/-- Regularity of the complete intersection monomial ideal `I' = (u_0, ..., u_{q-1})` for
a nonzero monic monomial regular sequence `u : Fin q → V →₀ ℕ` (`1 ≤ q`):
`polyReg I' = ∑ i, deg(u_i) - q + 1`. -/
theorem polyReg_ofIdeal_completeIntersection_monomial [Field k] [Finite V]
    {q : ℕ} (hq : 1 ≤ q) {u : Fin q → V →₀ ℕ}
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial V k)
      (List.ofFn fun i : Fin q ↦ MvPolynomial.monomial (u i) (1 : k))) :
    let I' : Ideal (MvPolynomial V k) :=
      Ideal.span (Set.range fun i : Fin q ↦ MvPolynomial.monomial (u i) (1 : k))
    have hI' : MvPolynomial.IsMonomialIdeal I' := by
      have himg : (Set.range fun i : Fin q ↦ MvPolynomial.monomial (u i) (1 : k)) =
          (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range u := by ext p; simp
      dsimp only [I']
      rw [himg]
      exact MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) (Set.range u)
    TauCeti.polyReg (TauCeti.ofIdealObj V k I'
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI')) =
      (((∑ i : Fin q, (u i).degree : ℤ) - (q : ℤ) + 1 : ℤ) : WithBot ℤ) := by
  classical
  intro I' hI'
  have hci : IsCompleteIntersectionMonomialIdeal k I' :=
    isCompleteIntersectionMonomialIdeal_span_of_isRegular hreg
  have hdom : IsDominantMonomialIdeal I' := hci.isDominantMonomialIdeal
  have hbot : I' ≠ ⊥ := fun hbot ↦ by
    have hm : MvPolynomial.monomial (u (⟨0, hq⟩ : Fin q)) (1 : k) ∈
        (⊥ : Ideal (MvPolynomial V k)) :=
      hbot ▸ Ideal.subset_span (Set.mem_range_self (⟨0, hq⟩ : Fin q))
    rw [Ideal.mem_bot] at hm
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp hm)
  have hmin : MvPolynomial.minimalMonomialFinset I' = Finset.univ.image u := by
    ext α
    rw [MvPolynomial.mem_minimalMonomialFinset_iff,
      minimalMonomialExponents_span_of_isRegular_monomial_ofFn hreg]
    simp
  have hcard : (MvPolynomial.minimalMonomialFinset I').card = q := by
    rw [hmin,
      Finset.card_image_of_injective Finset.univ (injective_of_isRegular_monomial_ofFn hreg),
      Finset.card_univ, Fintype.card_fin]
  have hdisj := (isRegular_monomial_ofFn_iff.mp hreg).2
  have hlcm : (monomialLcm (MvPolynomial.minimalMonomialFinset I')).degree =
      ∑ i : Fin q, (u i).degree := by
    rw [hmin, monomialLcm_image]
    exact sup_disjoint_degree_sum Finset.univ u fun a _ b _ hab ↦ hdisj hab
  rw [polyReg_ofIdeal_of_isDominantMonomialIdeal hdom hbot, hlcm, hcard]
  simp only [Nat.cast_sum]

/-- **Theorem 1.6 (Quotient form of `\label{sdreg}`):** for a semidominant ACI generator tuple
`u` in `IsMinimalLcmDivisibleACITuple u s` form,
`polyReg (R / I) = max_{j < s} (deg(lcm(u_0, ..., \hat{u_j}, ..., u_{q-1}, u_q)) - q)`
`= ∑ i, deg(u_i) - q - min_{j < s} deg(u_j / gcd(u_j, u_q))`. -/
theorem polyReg_quotient_of_aci_minimalLcm [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) :
    let S : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ j.1 < s
    have hS : S.Nonempty := by
      have hm' := (isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm
      exact ⟨⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 2) (hm'.1.trans hm'.2.1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (by omega : 0 < 2) hm'.1⟩⟩
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) =
      (((S.sup' hS fun j ↦
          (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - (q : ℤ) : ℤ) : WithBot ℤ) ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) =
      ((((∑ i : Fin q, (u i.castSucc).degree : ℤ) - (q : ℤ)) -
          (S.inf' hS fun j ↦
            ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ)) : ℤ) :
        WithBot ℤ) := by
  classical
  have hm' := (isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm
  have hs2 : 2 ≤ s := hm'.1
  have hsq : s ≤ q := hm'.2.1
  let S : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ j.1 < s
  have hS : S.Nonempty := ⟨⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 2) (hs2.trans hsq)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (by omega : 0 < 2) hs2⟩⟩
  have hsemi : IsSemidominantExponentSet (Set.range u) := by
    rw [hu.range_eq]
    exact (hu.isSemidominantMonomialIdeal_of_minimalLcm hm).isSemidominantExponentSet
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  have hsup_eq :
      (S.sup' hS fun j ↦ (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - (q : ℤ) =
        ((∑ i : Fin q, (u i.castSucc).degree : ℤ) - (q : ℤ)) -
          (S.inf' hS fun j ↦
            ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ)) := by
    let C : ℤ := ∑ i : Fin q, (u i.castSucc).degree
    have hpt : ∀ j ∈ S, (((Finset.univ.erase j.castSucc).sup u).degree : ℤ) =
        C - ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ) := by
      intro j hj
      have hj_lt : j.1 < s := (Finset.mem_filter.mp hj).2
      rw [degree_erase_last_sup_aci hu hm hj_lt]
      have hle : (u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree ≤
          ∑ i : Fin q, (u i.castSucc).degree := by
        have h1 : (u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree ≤
            (u j.castSucc).degree := by
          have := degree_sub_monomialGcd_add_degree_monomialGcd (u j.castSucc) (u (Fin.last q))
          omega
        exact h1.trans (Finset.single_le_sum (f := fun i : Fin q ↦ (u i.castSucc).degree)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      have hcast : ((∑ i : Fin q, (u i.castSucc).degree : ℕ) : ℤ) = C := by
        simp only [C, Nat.cast_sum]
      omega
    have hle1 : S.sup' hS (fun j ↦ (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) ≤
        C - S.inf' hS fun j ↦
          ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ) := by
      rw [Finset.sup'_le_iff]
      intro j hj
      rw [hpt j hj]
      have hinf := Finset.inf'_le (f := fun j : Fin q ↦
        ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ)) hj
      omega
    have hle2 : C - S.inf' hS (fun j ↦
          ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ)) ≤
        S.sup' hS fun j ↦ (((Finset.univ.erase j.castSucc).sup u).degree : ℤ) := by
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hS fun j : Fin q ↦
        ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ)
      rw [hj₀_eq, ← hpt j₀ hj₀]
      exact Finset.le_sup' (f := fun j : Fin q ↦
        (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) hj₀
    have heq := le_antisymm hle1 hle2
    omega
  have hreg_eq : TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) =
      (((S.sup' hS fun j ↦ (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - (q : ℤ)) :
        WithBot ℤ) := by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.polyReg_le_iff]
      intro i j hij
      by_contra hne
      obtain ⟨τ, hτ_scarf, rfl, rfl⟩ := exists_scarfFace_of_polyBetti_quotient_ne_zero u
        hu.injective hu.entry_ne_zero (Or.inr hsemi) hI hu.span_eq hne
      obtain ⟨k₀, hk₀_lt, hk₀_not⟩ :=
        (isScarfFace_iff_exists_notMem_of_minimalLcm hu hm τ).mp hτ_scarf
      let τ' : Finset (Fin (q + 1)) := insert (Fin.last q) τ
      have hτ_le_τ' : ((τ.sup u).degree : ℤ) - (τ.card : ℤ) ≤
          ((τ'.sup u).degree : ℤ) - (τ'.card : ℤ) := by
        by_cases hlast : Fin.last q ∈ τ
        · rw [show τ' = τ from Finset.insert_eq_of_mem hlast]
        · have hnot_le : ¬ (u (Fin.last q) ≤ τ.sup u) := by
            have h := hτ_scarf.not_le_sup_erase (Fin.last q)
            rwa [Finset.erase_eq_of_notMem hlast] at h
          have hex : ∃ x : V, (τ.sup u) x < u (Fin.last q) x := by
            by_contra! hall; exact hnot_le hall
          obtain ⟨x, hxlt⟩ := hex
          have hdeg_succ : (τ.sup u).degree + 1 ≤ (τ'.sup u).degree :=
            degree_le_add_card_of_forall_succ_le' (Finset.sup_mono (Finset.subset_insert _ τ))
              (S := {x}) fun y hy ↦ by
                rw [Finset.mem_singleton.mp hy]
                have hle_y : u (Fin.last q) x ≤ (τ'.sup u) x :=
                  (finset_sup_apply_eq τ' u x).symm ▸
                    Finset.le_sup (f := fun r ↦ u r x) (Finset.mem_insert_self _ τ : _ ∈ τ')
                exact Nat.lt_of_lt_of_le hxlt hle_y
          have hcard_τ' : τ'.card = τ.card + 1 := Finset.card_insert_of_notMem hlast
          omega
      let σ : Finset (Fin (q + 1)) := Finset.univ.erase k₀.castSucc
      have hτ'σ : τ' ⊆ σ := Finset.subset_erase.mpr
        ⟨Finset.subset_univ _, fun hmem ↦ (Finset.mem_insert.mp hmem).elim
          (Fin.castSucc_ne_last k₀) hk₀_not⟩
      have hdom_diff : ∀ a ∈ σ \ τ', IsDominantIn (Set.range u) (u a) := fun a ha ↦ by
        rcases Fin.eq_castSucc_or_eq_last a with ⟨r, rfl⟩ | rfl
        · exact hu.isDominantIn_castSucc r
        · exact False.elim ((Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_self _ τ))
      have hle_σ := sup_degree_sub_card_le_of_subset_dom hu.injective hτ'σ hdom_diff
      have hσ_card : σ.card = q := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hk₀S : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_lt⟩
      have hle_sup : (((σ.sup u).degree : ℤ)) ≤
          S.sup' hS fun j ↦ (((Finset.univ.erase j.castSucc).sup u).degree : ℤ) :=
        Finset.le_sup' (f := fun j : Fin q ↦
          (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) hk₀S
      rw [hσ_card] at hle_σ
      omega
    · obtain ⟨j, hj, hj_max⟩ := Finset.exists_mem_eq_sup' hS
        fun j ↦ (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)
      rw [hj_max]
      let σ : Finset (Fin (q + 1)) := Finset.univ.erase j.castSucc
      have hj_lt : j.1 < s := (Finset.mem_filter.mp hj).2
      have hσ_scarf : IsScarfFace u σ :=
        (isScarfFace_iff_exists_notMem_of_minimalLcm hu hm σ).mpr
          ⟨j, hj_lt, Finset.notMem_erase _ _⟩
      have hpos := polyBetti_quotient_pos_of_isScarfFace u hu.injective hu.entry_ne_zero
        (Or.inr hsemi) hI hu.span_eq hσ_scarf
      have hcard : σ.card = q := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hreg := TauCeti.le_polyReg_of_polyBetti_ne_zero hpos.ne'
      simpa [hcard] using hreg
  exact ⟨hreg_eq, hreg_eq.trans (congrArg WithBot.some hsup_eq)⟩

/-- **Theorem 1.6 (Semidominant ACI formula):** for an ACI generator tuple
`u : Fin (q + 1) → V →₀ ℕ` in `IsMinimalLcmDivisibleACITuple u s` form with regular sequence
ideal `I' = (u_0, ..., u_{q-1})`,
`polyReg I + min_{j < s} deg(u_j / gcd(u_j, u_q)) = polyReg I'` and
`polyReg I = ∑ i, deg(u_i) - q + 1 - min_{j < s} deg(u_j / gcd(u_j, u_q))`. -/
theorem polyReg_ofIdeal_of_aci_minimalLcm [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) :
    let I' : Ideal (MvPolynomial V k) :=
      Ideal.span (Set.range fun i : Fin q ↦ MvPolynomial.monomial (u i.castSucc) (1 : k))
    have hI' : MvPolynomial.IsMonomialIdeal I' := by
      have himg : (Set.range fun i : Fin q ↦ MvPolynomial.monomial (u i.castSucc) (1 : k)) =
          (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
            Set.range (u ∘ Fin.castSucc) := by ext p; simp
      dsimp only [I']
      rw [himg]
      exact MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) _
    let S : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ j.1 < s
    have hS : S.Nonempty := by
      have hm' := (isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm
      exact ⟨⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 2) (hm'.1.trans hm'.2.1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (by omega : 0 < 2) hm'.1⟩⟩
    TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) +
        ((S.inf' hS fun j ↦
          ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ) : ℤ) :
          WithBot ℤ) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k I'
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI')) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) =
        (((∑ i : Fin q, (u i.castSucc).degree : ℤ) - (q : ℤ) + 1 -
          S.inf' hS fun j ↦
            ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ) : ℤ) :
          WithBot ℤ) := by
  intro I' hI' S hS
  have hm' := (isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm
  have hs2 : 2 ≤ s := hm'.1
  have hsq : s ≤ q := hm'.2.1
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  have hq_reg := (polyReg_quotient_of_aci_minimalLcm hI hu hm).2
  have hI_add := TauCeti.polyReg_quotientIdealObj_add_one hI hu.ne_bot hu.ne_top
  have hI'_reg := polyReg_ofIdeal_completeIntersection_monomial (by omega : 1 ≤ q) hu.isRegular
  let m : ℤ := S.inf' hS fun j ↦
    ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last q))).degree : ℤ)
  have hI_val : TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) =
      (((∑ i : Fin q, (u i.castSucc).degree : ℤ) - (q : ℤ) + 1 - m : ℤ) : WithBot ℤ) := by
    rw [← hI_add, hq_reg, ← WithBot.coe_one, ← WithBot.coe_add]
    exact congrArg WithBot.some (by dsimp only [m]; ring)
  refine ⟨?_, hI_val⟩
  rw [hI_val, hI'_reg, ← WithBot.coe_add]
  exact congrArg WithBot.some (by dsimp only [m]; ring)

/-- **Theorem 1.6 (Dominant ACI formula):** for any ACI generator tuple
`u : Fin (q + 1) → V →₀ ℕ` where `u (Fin.last q)` does not divide the LCM of `{u_0, ..., u_{q-1}}`,
`polyReg I = ∑_{l=0}^q deg(u_l) - q - ∑_{i=0}^{q-1} deg(gcd(u_i, u_q))`. -/
theorem polyReg_ofIdeal_of_aci_not_le_sup [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u)
    (hnot : ¬ (u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc))) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) =
      (((∑ l : Fin (q + 1), (u l).degree : ℤ) - (q : ℤ) -
          ∑ i : Fin q, ((monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℤ) : ℤ) :
        WithBot ℤ) := by
  classical
  have hdom : IsDominantMonomialIdeal I := hu.isDominantMonomialIdeal_of_not_le_sup hnot
  have hcard : (MvPolynomial.minimalMonomialFinset I).card = q + 1 := by
    have he : Fin (q + 1) ≃ ↥(MvPolynomial.minimalMonomialFinset I) :=
      Equiv.ofBijective
        (fun r ↦ ⟨u r, MvPolynomial.mem_minimalMonomialFinset_iff.mpr
          (hu.range_eq ▸ Set.mem_range_self r)⟩)
        ⟨fun _ _ h ↦ hu.injective (congrArg Subtype.val h), fun ⟨α, hα⟩ ↦ by
          obtain ⟨r, rfl⟩ := hu.range_eq.symm ▸ MvPolynomial.mem_minimalMonomialFinset_iff.mp hα
          exact ⟨r, rfl⟩⟩
    have hc := Fintype.card_congr he
    rwa [Fintype.card_fin, Fintype.card_coe, eq_comm] at hc
  have hlcm_eq : monomialLcm (MvPolynomial.minimalMonomialFinset I) =
      Finset.univ.sup (u ∘ Fin.castSucc) ⊔ u (Fin.last q) := by
    rw [monomialLcm_def]
    refine le_antisymm (Finset.sup_le fun α hα ↦ ?_) (sup_le (Finset.sup_le fun i _ ↦ ?_) ?_)
    · obtain ⟨r, rfl⟩ := hu.range_eq.symm ▸ MvPolynomial.mem_minimalMonomialFinset_iff.mp hα
      rcases Fin.eq_castSucc_or_eq_last r with ⟨i, rfl⟩ | rfl
      · exact (Finset.le_sup (f := u ∘ Fin.castSucc) (Finset.mem_univ i)).trans le_sup_left
      · exact le_sup_right
    · exact Finset.le_sup (f := id)
        (MvPolynomial.mem_minimalMonomialFinset_iff.mpr (hu.range_eq ▸ Set.mem_range_self _))
    · exact Finset.le_sup (f := id)
        (MvPolynomial.mem_minimalMonomialFinset_iff.mpr (hu.range_eq ▸ Set.mem_range_self _))
  let Lq : V →₀ ℕ := Finset.univ.sup (u ∘ Fin.castSucc)
  have hLq_deg : Lq.degree = ∑ i : Fin q, (u i.castSucc).degree :=
    sup_disjoint_degree_sum Finset.univ (u ∘ Fin.castSucc)
      fun a _ b _ hab ↦ hu.pairwise_disjoint_support hab
  have hinf_eq : Lq ⊓ u (Fin.last q) =
      ∑ i : Fin q, monomialGcd (u i.castSucc) (u (Fin.last q)) := by
    refine Finsupp.ext fun v ↦ ?_
    rw [Finsupp.inf_apply,
      show (∑ i : Fin q, monomialGcd (u i.castSucc) (u (Fin.last q))) v =
        ∑ i : Fin q, (monomialGcd (u i.castSucc) (u (Fin.last q))) v from
        map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ,
      show Lq v = Finset.univ.sup (fun i : Fin q ↦ u i.castSucc v) from
        finset_sup_apply_eq Finset.univ (u ∘ Fin.castSucc) v]
    by_cases hv : ∃ i : Fin q, v ∈ (u i.castSucc).support
    · obtain ⟨i, hvi⟩ := hv
      have hother : ∀ j : Fin q, j ≠ i → u j.castSucc v = 0 := fun j hij ↦
        Finsupp.notMem_support_iff.mp
          (Finset.disjoint_right.mp (hu.pairwise_disjoint_support hij) hvi)
      have hsup : (Finset.univ.sup fun j : Fin q ↦ u j.castSucc v) = u i.castSucc v := by
        refine le_antisymm (Finset.sup_le fun j _ ↦ ?_)
          (Finset.le_sup (f := fun j : Fin q ↦ u j.castSucc v) (Finset.mem_univ i))
        by_cases hij : j = i
        · subst hij; exact le_rfl
        · rw [hother j hij]; exact Nat.zero_le _
      have hsum : (∑ j : Fin q, (monomialGcd (u j.castSucc) (u (Fin.last q))) v) =
          (monomialGcd (u i.castSucc) (u (Fin.last q))) v :=
        Finset.sum_eq_single i (fun j _ hij ↦ by simp [hother j hij])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [hsup, hsum, monomialGcd_apply]
    · push Not at hv
      have hall0 : ∀ j : Fin q, u j.castSucc v = 0 := fun j ↦
        Finsupp.notMem_support_iff.mp (hv j)
      simp [hall0]
  have hsup_add_inf : (Lq ⊔ u (Fin.last q)) + (Lq ⊓ u (Fin.last q)) = Lq + u (Fin.last q) :=
    Finsupp.ext fun v ↦ by
      simp only [Finsupp.add_apply, Finsupp.sup_apply, Finsupp.inf_apply]; omega
  have hdeg_sum : (Lq ⊔ u (Fin.last q)).degree + (Lq ⊓ u (Fin.last q)).degree =
      Lq.degree + (u (Fin.last q)).degree := by
    have h := congrArg Finsupp.degree hsup_add_inf
    simpa only [Finsupp.degree_eq_weight_one, map_add] using h
  have hinf_deg : (Lq ⊓ u (Fin.last q)).degree =
      ∑ i : Fin q, (monomialGcd (u i.castSucc) (u (Fin.last q))).degree := by
    rw [hinf_eq]
    simp only [Finsupp.degree_eq_weight_one, map_sum]
  have hsum_all : (∑ l : Fin (q + 1), (u l).degree) =
      (∑ i : Fin q, (u i.castSucc).degree) + (u (Fin.last q)).degree :=
    Fin.sum_univ_castSucc fun l ↦ (u l).degree
  have hnat : (Lq ⊔ u (Fin.last q)).degree +
        ∑ i : Fin q, (monomialGcd (u i.castSucc) (u (Fin.last q))).degree =
      ∑ l : Fin (q + 1), (u l).degree := by
    rw [hsum_all, ← hLq_deg, ← hinf_deg, hdeg_sum]
  have hdeg_eq : ((monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree : ℤ) =
      (∑ l : Fin (q + 1), (u l).degree : ℤ) -
        ∑ i : Fin q, ((monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℤ) := by
    have hz0 : ((Lq ⊔ u (Fin.last q)).degree : ℤ) +
          ∑ i : Fin q, ((monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℤ) =
        ∑ l : Fin (q + 1), ((u l).degree : ℤ) := by
      have h0 : ((Lq ⊔ u (Fin.last q)).degree : ℤ) +
            ((∑ i : Fin q, (monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℕ) : ℤ) =
          ((∑ l : Fin (q + 1), (u l).degree : ℕ) : ℤ) := by exact_mod_cast hnat
      simpa only [Nat.cast_sum] using h0
    rw [hlcm_eq]
    exact eq_sub_of_add_eq hz0
  rw [polyReg_ofIdeal_of_isDominantMonomialIdeal hdom hu.ne_bot, hdeg_eq, hcard]
  exact congrArg WithBot.some (by push_cast; omega)

/-- **Theorem 1.6 (Repaired `h`-cutoff form of `\label{dreg}`):** if `u (Fin.last q)` does not
divide the LCM of `{u_0, ..., u_{q-1}}`, `h ≤ q`, and `(u i.castSucc).support` is disjoint from
`(u (Fin.last q)).support` for all `h ≤ i.1`, then the GCD sum truncates to `i.1 < h`:
`polyReg I = ∑_{l=0}^q deg(u_l) - q - ∑_{i < h} deg(gcd(u_i, u_q))`. -/
theorem polyReg_ofIdeal_of_aci_not_le_sup_cutoff [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q h : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u)
    (hnot : ¬ (u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc)))
    (_ : 1 ≤ h) (_ : h ≤ q)
    (_ : ∀ i : Fin q, i.1 < h → ¬ Disjoint (u i.castSucc).support (u (Fin.last q)).support)
    (hdisj_ge : ∀ i : Fin q, h ≤ i.1 → Disjoint (u i.castSucc).support (u (Fin.last q)).support) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) =
      (((∑ l : Fin (q + 1), (u l).degree : ℤ) - (q : ℤ) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.1 < h),
            ((monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℤ) : ℤ) :
        WithBot ℤ) := by
  rw [polyReg_ofIdeal_of_aci_not_le_sup hI hu hnot]
  have hsum : (∑ i : Fin q, ((monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℤ)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.1 < h),
        ((monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin q ↦ i.1 < h)
      (fun i : Fin q ↦ ((monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℤ))]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ ¬ i.1 < h),
        ((monomialGcd (u i.castSucc) (u (Fin.last q))).degree : ℤ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hhi : h ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
        rw [(disjoint_support_iff_monomialGcd_eq_zero _ _).mp (hdisj_ge i hhi)]
        simp
    rw [hzero, add_zero]
  rw [hsum]

private lemma degree_equivFunOnFinite_symm' {n : ℕ} (f : Fin n → ℕ) :
    (Finsupp.equivFunOnFinite.symm f).degree = ∑ i : Fin n, f i := by
  simp [Finsupp.degree_eq_sum]

private lemma degree_monomialGcd_equivFunOnFinite_symm' {n : ℕ} (f g : Fin n → ℕ) :
    (monomialGcd (Finsupp.equivFunOnFinite.symm f)
      (Finsupp.equivFunOnFinite.symm g)).degree = ∑ i : Fin n, min (f i) (g i) := by
  simp [Finsupp.degree_eq_sum, monomialGcd_apply]

/-- Counterexample refuting the literal unguarded cutoff form of eq. `\label{dreg}`
(`Manuscript.tex` lines 180–183): on `I = (x_1^2, x_2^2, x_1 x_2 x_3)` in `ℚ[x_1, x_2, x_3]`
with `q = 2` and `h = 1`, `u_3 = x_1 x_2 x_3` does not divide `lcm(u_1, u_2) = x_1^2 x_2^2`,
`supp(u_1) ∩ supp(u_3) ≠ ∅`, yet the truncated formula yields `4` while `reg(I) = 3`. -/
theorem theorem16_dreg_literal_counterexample :
    let u : Fin 3 → Fin 3 →₀ ℕ :=
      ![Finsupp.equivFunOnFinite.symm ![2, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 2, 0],
        Finsupp.equivFunOnFinite.symm ![1, 1, 1]]
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span (Set.range fun r : Fin 3 ↦ MvPolynomial.monomial (u r) (1 : ℚ))
    have hI : MvPolynomial.IsMonomialIdeal I := by
      have himg : (Set.range fun r : Fin 3 ↦ MvPolynomial.monomial (u r) (1 : ℚ)) =
          (fun α : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) '' Set.range u := by ext p; simp
      dsimp only [I]
      rw [himg]
      exact MvPolynomial.isMonomialIdeal_span_monomial_image (R := ℚ) (Set.range u)
    IsACIGeneratorTuple ℚ I u ∧
      (¬ (u (Fin.last 2) ≤ Finset.univ.sup (u ∘ Fin.castSucc))) ∧
      (∀ i : Fin 2, i.1 < 1 → ¬ Disjoint (u i.castSucc).support (u (Fin.last 2)).support) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) ℚ I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ hI)) = (3 : ℤ) ∧
      (((∑ l : Fin 3, (u l).degree : ℤ) - 2 -
          ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1),
            ((monomialGcd (u i.castSucc) (u (Fin.last 2))).degree : ℤ)) : ℤ) = (4 : ℤ) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) ℚ I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ hI)) ≠
        ((((∑ l : Fin 3, (u l).degree : ℤ) - 2 -
          ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1),
            ((monomialGcd (u i.castSucc) (u (Fin.last 2))).degree : ℤ)) : ℤ) : WithBot ℤ) := by
  intro u I hI
  have hu0 : ∀ i : Fin 2, u i.castSucc ≠ 0 := fun i ↦ by
    fin_cases i
    · intro h; exact (by decide : (2 : ℕ) ≠ 0) (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h)
    · intro h; exact (by decide : (2 : ℕ) ≠ 0) (congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h)
  have hdisj : Pairwise fun i j : Fin 2 ↦
      Disjoint (u i.castSucc).support (u j.castSucc).support := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Finset.disjoint_left.mpr fun x h0 h1 ↦ by
        fin_cases x <;> simp [u] at h0 h1
    · exact Finset.disjoint_left.mpr fun x h1 h0 ↦ by
        fin_cases x <;> simp [u] at h1 h0
    · exact absurd rfl hij
  have hinj : Function.Injective u := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact False.elim ((by decide : _ ≠ _) (congrArg (· 0) hab))
  have hanti : IsAntichain (· ≤ ·) (Set.range u) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hle
    fin_cases a <;> fin_cases b <;>
      first | exact hne rfl
            | exact absurd (hle 0) (by decide)
            | exact absurd (hle 1) (by decide)
  have himg : (Set.range fun r : Fin 3 ↦ MvPolynomial.monomial (u r) (1 : ℚ)) =
      (fun α : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) '' Set.range u := by ext p; simp
  have hrange : Set.range u = MvPolynomial.minimalMonomialExponents I :=
    (hI.eq_minimalMonomialExponents_iff (B := Set.range u)).mpr ⟨hanti, congrArg Ideal.span himg⟩
  have hu_aci : IsACIGeneratorTuple ℚ I u := IsACIGeneratorTuple.of_pos (by omega) hI hinj hrange
    (isRegular_monomial_ofFn_iff.mpr ⟨hu0, hdisj⟩)
  have hnot : ¬ (u (Fin.last 2) ≤ Finset.univ.sup (u ∘ Fin.castSucc)) := fun hle ↦ by
    have h2 := hle 2
    rw [finset_sup_apply_eq] at h2
    simp [u] at h2
  have hmeet : ∀ i : Fin 2, i.1 < 1 →
      ¬ Disjoint (u i.castSucc).support (u (Fin.last 2)).support := fun i hi ↦ by
    fin_cases i
    · rw [Finset.not_disjoint_iff]
      exact ⟨0, by simp [u], by simp [u]⟩
    · exact absurd hi (by decide)
  have hreg := polyReg_ofIdeal_of_aci_not_le_sup
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ hI) hu_aci hnot
  have hc0 : u (0 : Fin 2).castSucc = Finsupp.equivFunOnFinite.symm ![2, 0, 0] := rfl
  have hc1 : u (1 : Fin 2).castSucc = Finsupp.equivFunOnFinite.symm ![0, 2, 0] := rfl
  have hcl : u (Fin.last 2) = Finsupp.equivFunOnFinite.symm ![1, 1, 1] := rfl
  have hdeg_u : (∑ l : Fin 3, (u l).degree : ℤ) = 7 := by
    rw [Fin.sum_univ_three]
    change (((u (0 : Fin 2).castSucc).degree + (u (1 : Fin 2).castSucc).degree +
      (u (Fin.last 2)).degree : ℕ) : ℤ) = 7
    rw [hc0, hc1, hcl, degree_equivFunOnFinite_symm', degree_equivFunOnFinite_symm',
      degree_equivFunOnFinite_symm']
    simp only [Fin.sum_univ_three]
    decide
  have hgcd_all : (∑ i : Fin 2, ((monomialGcd (u i.castSucc) (u (Fin.last 2))).degree : ℤ)) =
      2 := by
    rw [Fin.sum_univ_two, hc0, hc1, hcl, degree_monomialGcd_equivFunOnFinite_symm',
      degree_monomialGcd_equivFunOnFinite_symm']
    simp only [Fin.sum_univ_three]
    decide
  have hgcd_part : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1),
      ((monomialGcd (u i.castSucc) (u (Fin.last 2))).degree : ℤ)) = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton]
    change ((monomialGcd (u (0 : Fin 2).castSucc) (u (Fin.last 2))).degree : ℤ) = 1
    rw [hc0, hcl, degree_monomialGcd_equivFunOnFinite_symm']
    simp only [Fin.sum_univ_three]
    decide
  have hreg3 : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) ℚ I
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ hI)) = (3 : ℤ) := by
    rw [hreg, hdeg_u, hgcd_all]
    norm_num
  have hform4 : (((∑ l : Fin 3, (u l).degree : ℤ) - 2 -
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1),
        ((monomialGcd (u i.castSucc) (u (Fin.last 2))).degree : ℤ)) : ℤ) = (4 : ℤ) := by
    rw [hdeg_u, hgcd_part]
    norm_num
  refine ⟨hu_aci, hnot, hmeet, hreg3, hform4, ?_⟩
  rw [hreg3, hform4]
  decide

end Theorem16

end Papers.arxiv_2606_08009
