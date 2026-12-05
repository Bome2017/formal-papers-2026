module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, Enrique
   Treviño, "Supercharacter theory and applications to Ramanujan sums over a finite Frobenius
   ring", arXiv:2609.30407, https://arxiv.org/abs/2609.30407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30407.RamanujanMoments

/-!
# Kluyver's Formula for Generalized Ramanujan Sums over Finite Frobenius Rings

This module formalizes Section 4 (, lines 673–710) of `arXiv:2609.30407v1`,
proving that for every finite commutative Frobenius ring $R$ and every $g \in R$,
$$c(g, R) = \sum_{Rg \subseteq I} N(I)\,\mu(R / \mathrm{Ann}_R(I)),$$
where $N(I) = |R / I|$ is the ideal norm and $\mathrm{Ann}_R(I)$ is the annihilator of $I$.

## Main declarations

* `Papers.arxiv_2609_30407.kluyverSum`: the right-hand sum
  $\sum_{Rg \subseteq I} |R/I|\,\mu(R/\mathrm{Ann}_R(I))$.
* `Papers.arxiv_2609_30407.ringEquiv_kluyverSum`,
  `Papers.arxiv_2609_30407.kluyverSum_prod`,
  `Papers.arxiv_2609_30407.kluyverSum_pi`: ring-isomorphism invariance and multiplicativity of
  `kluyverSum` over direct products.
* `Papers.arxiv_2609_30407.ringRamanujanSum_eq_kluyverSum_of_isLocalRing`: local case of
  Kluyver's formula via the three-way case split ($g = 0$, $Rg = Re$, or $Rg \supsetneq Re$).
* `Papers.arxiv_2609_30407.ringRamanujanSum_eq_kluyverSum`: main theorem of Section 4
  ($c(g, R) = \sum_{Rg \subseteq I} N(I)\,\mu(R/\mathrm{Ann}_R(I))$ for any finite
  commutative Frobenius ring $R$).

## Source correspondence

`arXiv:2609.30407v1`, Section 4 (lines 673–710 of `main_arxiv.tex`):
* Section 4 Theorem (lines 677–710): `kluyverSum`, `ringEquiv_kluyverSum`,
  `kluyverSum_prod`, `kluyverSum_pi`, `ringRamanujanSum_eq_kluyverSum_of_isLocalRing`,
  `ringRamanujanSum_eq_kluyverSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30407

/-! ### Definition and Multiplicativity of the Kluyver Sum -/

section KluyverMultiplicativity

/-- The **Kluyver sum**
`∑_{Rg ⊆ I} N(I) * μ(R ⧸ Ann_R(I))`, where `N(I) = Nat.card (R ⧸ I)`. -/
noncomputable def kluyverSum (R : Type*) [CommRing R] [Finite R] (g : R) : ℤ :=
  let _ := Classical.propDecidable
  let _ : Fintype (Ideal R) := Fintype.ofFinite (Ideal R)
  ∑ I ∈ Finset.univ.filter (fun I : Ideal R ↦ Ideal.span ({g} : Set R) ≤ I),
    have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (R ⧸ I.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    (Nat.card (R ⧸ I) : ℤ) * ringMobius (R ⧸ I.annihilator)

/-- Definitional sum formula for `kluyverSum` with respect to an arbitrary `Fintype (Ideal R)`. -/
theorem kluyverSum_def (R : Type*) [CommRing R] [Finite R] [Fintype (Ideal R)] (g : R) :
    let _ := Classical.propDecidable
    kluyverSum R g =
      ∑ I ∈ Finset.univ.filter (fun I : Ideal R ↦ Ideal.span ({g} : Set R) ≤ I),
        have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
        have : Finite (R ⧸ I.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
        (Nat.card (R ⧸ I) : ℤ) * ringMobius (R ⧸ I.annihilator) := by
  classical
  dsimp only
  unfold kluyverSum
  refine Finset.sum_congr (by ext I; simp) fun I _ ↦ ?_
  dsimp only

/-- Ring equivalences preserve `kluyverSum`. -/
theorem ringEquiv_kluyverSum {R S : Type*} [CommRing R] [Finite R] [CommRing S] [Finite S]
    (e : R ≃+* S) (g : R) :
    kluyverSum R g = kluyverSum S (e g) := by
  classical
  let _ : Fintype (Ideal R) := Fintype.ofFinite (Ideal R)
  let _ : Fintype (Ideal S) := Fintype.ofFinite (Ideal S)
  rw [kluyverSum_def, kluyverSum_def]
  dsimp only
  let eId : Ideal R ≃ Ideal S :=
    { toFun := fun I ↦ Ideal.map e.toRingHom I
      invFun := fun J ↦ Ideal.map e.symm.toRingHom J
      left_inv := fun I ↦ by
        ext x
        rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
        refine ⟨?_, fun hx ↦ ⟨e x, Ideal.mem_map_of_mem _ hx, e.symm_apply_apply x⟩⟩
        rintro ⟨y, hy, rfl⟩
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hy
        rcases hy with ⟨z, hz, rfl⟩
        simpa using hz
      right_inv := fun J ↦ by
        ext y
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
        refine ⟨?_, fun hy ↦ ⟨e.symm y, Ideal.mem_map_of_mem _ hy, e.apply_symm_apply y⟩⟩
        rintro ⟨x, hx, rfl⟩
        rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective] at hx
        rcases hx with ⟨z, hz, rfl⟩
        simpa using hz }
  refine Finset.sum_bij (fun (I : Ideal R) _ ↦ eId I) ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_filter] at hI ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Ideal.span_singleton_le_iff_mem] at hI ⊢
    exact Ideal.mem_map_of_mem e.toRingHom hI.2
  · intro I₁ _ I₂ _ h
    exact eId.injective h
  · intro J hJ
    rw [Finset.mem_filter] at hJ
    refine ⟨eId.symm J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eId.apply_symm_apply J⟩
    rw [Ideal.span_singleton_le_iff_mem] at hJ ⊢
    simpa [eId] using Ideal.mem_map_of_mem e.symm.toRingHom hJ.2
  · intro I _
    let J := eId I
    have hIJ : J = Ideal.map e.toRingHom I := rfl
    let eQ : R ⧸ I ≃+* S ⧸ J := Ideal.quotientEquiv I J e hIJ
    have hAnn : J.annihilator = Ideal.map e.toRingHom I.annihilator := by
      ext y
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      simp only [J, eId, Submodule.mem_annihilator, smul_eq_mul, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe]
      refine ⟨fun hy ↦ ⟨e.symm y, fun x hx ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
      · apply e.injective
        rw [map_mul, e.apply_symm_apply, map_zero]
        exact hy (e x) (Ideal.mem_map_of_mem e.toRingHom hx)
      · rintro ⟨x, hx, rfl⟩ z hz
        change z ∈ Ideal.map e.toRingHom I at hz
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hz
        rcases hz with ⟨w, hw, rfl⟩
        rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← map_mul, hx w hw, map_zero]
    let eAnnQ : R ⧸ I.annihilator ≃+* S ⧸ J.annihilator :=
      Ideal.quotientEquiv I.annihilator J.annihilator e hAnn
    have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (S ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (R ⧸ I.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (S ⧸ J.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    rw [Nat.card_congr eQ.toEquiv, ringEquiv_ringMobius eAnnQ]

/-- Multiplicativity of `kluyverSum` over binary products:
`kluyverSum (R₁ × R₂) (r₁, r₂) = kluyverSum R₁ r₁ * kluyverSum R₂ r₂`. -/
theorem kluyverSum_prod (R₁ R₂ : Type*) [CommRing R₁] [Finite R₁] [CommRing R₂] [Finite R₂]
    (r₁ : R₁) (r₂ : R₂) :
    kluyverSum (R₁ × R₂) (r₁, r₂) = kluyverSum R₁ r₁ * kluyverSum R₂ r₂ := by
  classical
  let _ : Fintype (Ideal R₁) := Fintype.ofFinite (Ideal R₁)
  let _ : Fintype (Ideal R₂) := Fintype.ofFinite (Ideal R₂)
  let _ : Fintype (Ideal (R₁ × R₂)) := Fintype.ofFinite (Ideal (R₁ × R₂))
  rw [kluyverSum_def, kluyverSum_def, kluyverSum_def]
  dsimp only
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (M := ℤ)
    (s := (Finset.univ.filter fun I₁ : Ideal R₁ ↦ Ideal.span ({r₁} : Set R₁) ≤ I₁) ×ˢ
      (Finset.univ.filter fun I₂ : Ideal R₂ ↦ Ideal.span ({r₂} : Set R₂) ≤ I₂))
    (t := Finset.univ.filter fun I : Ideal (R₁ × R₂) ↦ Ideal.span ({(r₁, r₂)} : Set (R₁ × R₂)) ≤ I)
    (fun (p : Ideal R₁ × Ideal R₂) _ ↦ p.1.prod p.2) ?_ ?_ ?_ ?_
  · intro ⟨I₁, I₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_filter] at h1 h2 ⊢
    rw [Ideal.span_singleton_le_iff_mem] at h1 h2 ⊢
    exact ⟨Finset.mem_univ _, ⟨h1.2, h2.2⟩⟩
  · intro ⟨I₁, I₂⟩ _ ⟨J₁, J₂⟩ _ heq
    dsimp only at heq
    refine Prod.ext (Ideal.ext fun x ↦ ?_) (Ideal.ext fun y ↦ ?_)
    · have hx : (x, (0 : R₂)) ∈ I₁.prod I₂ ↔ (x, (0 : R₂)) ∈ J₁.prod J₂ := by rw [heq]
      simpa [Ideal.mem_prod] using hx
    · have hy : ((0 : R₁), y) ∈ I₁.prod I₂ ↔ ((0 : R₁), y) ∈ J₁.prod J₂ := by rw [heq]
      simpa [Ideal.mem_prod] using hy
  · intro I hI
    rw [Finset.mem_filter] at hI
    rw [Ideal.span_singleton_le_iff_mem] at hI
    let I₁ : Ideal R₁ := I.map (RingHom.fst R₁ R₂)
    let I₂ : Ideal R₂ := I.map (RingHom.snd R₁ R₂)
    have hprod : I₁.prod I₂ = I := (Ideal.ideal_prod_eq I).symm
    have hr₁ : r₁ ∈ I₁ := Ideal.mem_map_of_mem (RingHom.fst R₁ R₂) hI.2
    have hr₂ : r₂ ∈ I₂ := Ideal.mem_map_of_mem (RingHom.snd R₁ R₂) hI.2
    refine ⟨(I₁, I₂), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Ideal.span_singleton_le_iff_mem I₁).mpr hr₁⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Ideal.span_singleton_le_iff_mem I₂).mpr hr₂⟩⟩,
      hprod⟩
  · intro ⟨I₁, I₂⟩ _
    dsimp only
    let φ : R₁ × R₂ →+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂) :=
      RingHom.prodMap (Ideal.Quotient.mk I₁) (Ideal.Quotient.mk I₂)
    have hker : RingHom.ker φ = I₁.prod I₂ := by
      ext ⟨x₁, x₂⟩
      simp [φ, Ideal.mem_prod]
    have hsurj : Function.Surjective φ :=
      Prod.map_surjective.mpr ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective⟩
    let eQ : (R₁ × R₂) ⧸ (I₁.prod I₂) ≃+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂) :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hann : (I₁.prod I₂).annihilator = I₁.annihilator.prod I₂.annihilator :=
      Ideal.annihilator_prod I₁ I₂
    let ψ : R₁ × R₂ →+* (R₁ ⧸ I₁.annihilator) × (R₂ ⧸ I₂.annihilator) :=
      RingHom.prodMap (Ideal.Quotient.mk I₁.annihilator) (Ideal.Quotient.mk I₂.annihilator)
    have hkerAnn : RingHom.ker ψ = (I₁.prod I₂).annihilator := by
      rw [hann]
      ext ⟨x₁, x₂⟩
      simp [ψ, Ideal.mem_prod]
    have hsurjAnn : Function.Surjective ψ :=
      Prod.map_surjective.mpr ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective⟩
    let eAnnQ : (R₁ × R₂) ⧸ (I₁.prod I₂).annihilator ≃+*
        (R₁ ⧸ I₁.annihilator) × (R₂ ⧸ I₂.annihilator) :=
      (Ideal.quotEquivOfEq hkerAnn.symm).trans (RingHom.quotientKerEquivOfSurjective hsurjAnn)
    have : Finite (R₁ ⧸ I₁) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (R₂ ⧸ I₂) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite ((R₁ × R₂) ⧸ I₁.prod I₂) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (R₁ ⧸ I₁.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (R₂ ⧸ I₂.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite ((R₁ × R₂) ⧸ (I₁.prod I₂).annihilator) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    rw [Nat.card_congr eQ.toEquiv, Nat.card_prod, Nat.cast_mul,
      ringEquiv_ringMobius eAnnQ, ringMobius_prod]
    ring

/-- Multiplicativity of `kluyverSum` over finite indexed products:
`kluyverSum (∏ i, R i) g = ∏ i, kluyverSum (R i) (g i)`. -/
theorem kluyverSum_pi.{u, v} {ι : Type u} [Fintype ι] (R : ι → Type v)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] (g : ∀ i, R i) :
    kluyverSum (∀ i, R i) g = ∏ i : ι, kluyverSum (R i) (g i) := by
  classical
  let P : Type u → Prop := fun α ↦ [Fintype α] → ∀ {A : α → Type v} [∀ i, CommRing (A i)]
    [∀ i, Finite (A i)] (x : ∀ i, A i),
    kluyverSum (∀ i, A i) x = ∏ i : α, kluyverSum (A i) (x i)
  refine Finite.induction_empty_option (P := P) ?_ ?_ ?_ ι g
  · intro α β e ih _ A _ _ x
    have : Fintype α := Fintype.ofEquiv β e.symm
    let eR : (∀ j : β, A j) ≃+* (∀ i : α, A (e i)) := (RingEquiv.piCongrLeft A e).symm
    rw [ringEquiv_kluyverSum eR x, ih (eR x),
      Fintype.prod_equiv e (fun i ↦ kluyverSum (A (e i)) (eR x i))
        (fun j ↦ kluyverSum (A j) (x j)) fun i ↦ ?_]
    have heRi : eR x i = x (e i) := by
      simp [eR, RingEquiv.piCongrLeft]
    rw [heRi]
  · intro _ A _ _ x
    have : Subsingleton (∀ i : PEmpty.{u + 1}, A i) := inferInstance
    let _ : Fintype (Ideal (∀ i : PEmpty.{u + 1}, A i)) := Fintype.ofFinite _
    rw [kluyverSum_def]
    dsimp only
    have huniv_bot : (Finset.univ.filter fun I : Ideal (∀ i : PEmpty.{u + 1}, A i) ↦
        Ideal.span ({x} : Set (∀ i : PEmpty.{u + 1}, A i)) ≤ I) = {⊥} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim I ⊥, fun h ↦ by
        rw [h, Subsingleton.elim x 0, Ideal.span_singleton_eq_bot.mpr rfl]⟩
    rw [huniv_bot, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
    have : Finite ((∀ i : PEmpty.{u + 1}, A i) ⧸ (⊥ : Ideal (∀ i : PEmpty.{u + 1}, A i))) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite ((∀ i : PEmpty.{u + 1}, A i) ⧸
        (⊥ : Ideal (∀ i : PEmpty.{u + 1}, A i)).annihilator) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have hcard1 : Nat.card ((∀ i : PEmpty.{u + 1}, A i) ⧸
        (⊥ : Ideal (∀ i : PEmpty.{u + 1}, A i))) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    rw [hcard1, Nat.cast_one, one_mul, ringMobius_of_subsingleton]
  · intro α _ ih _ A _ _ x
    have : Fintype α := Fintype.ofInjective Option.some (Option.some_injective α)
    let eR : (∀ i : Option α, A i) ≃+* A none × ∀ i : α, A (some i) :=
      RingEquiv.piOptionEquivProd
    rw [ringEquiv_kluyverSum eR x, kluyverSum_prod, ih]
    convert (Fintype.prod_option fun i ↦ kluyverSum (A i) (x i)).symm <;> rfl

end KluyverMultiplicativity

/-! ### Local and Global Kluyver Formula (Section 4 Theorem) -/

section KluyverTheorem

/-- **Local Kluyver's formula**: for any finite commutative local Frobenius ring `R` and `g : R`,
`c(g, R) = ∑_{Rg ⊆ I} N(I) * μ(R ⧸ Ann_R(I))`. -/
theorem ringRamanujanSum_eq_kluyverSum_of_isLocalRing (R : Type*) [CommRing R] [Finite R]
    [IsLocalRing R] (hFrob : IsFrobeniusRing R) (g : R) :
    ringRamanujanSum R g = kluyverSum R g := by
  classical
  let _ : Fintype (Ideal R) := Fintype.ofFinite (Ideal R)
  have hQF : IsQuasiFrobeniusRing R := hFrob.isQuasiFrobeniusRing
  obtain ⟨e, he0, hmin⟩ := (isLocalRing_isFrobeniusRing_iff_exists_minimal_ideal R).mp hFrob
  let I₀ : Ideal R := Ideal.span ({e} : Set R)
  have hI₀_ne : I₀ ≠ ⊥ := by
    intro hbot
    exact he0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self e))
  have hI₀_ann : I₀.annihilator = IsLocalRing.maximalIdeal R :=
    annihilator_minimal_eq_maximalIdeal he0 hmin
  have hbot_ann : (⊥ : Ideal R).annihilator = ⊤ := Submodule.annihilator_bot
  have hmob_zero : ∀ I : Ideal R, I ≠ ⊥ → I ≠ I₀ →
      have : Finite (R ⧸ I.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
      ringMobius (R ⧸ I.annihilator) = 0 := by
    intro I hI_bot hI_I₀
    dsimp only
    have : Finite (R ⧸ I.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have hlt_I : I₀ < I := lt_of_le_of_ne (hmin I hI_bot) hI_I₀.symm
    have hann_le : I.annihilator ≤ I₀.annihilator := by
      intro r hr
      rw [Submodule.mem_annihilator] at hr ⊢
      intro x hx
      exact hr x (hlt_I.le hx)
    have hann_lt : I.annihilator < IsLocalRing.maximalIdeal R := by
      rw [← hI₀_ann]
      refine lt_of_le_of_ne hann_le fun heq ↦ ?_
      have h1 := congrArg Submodule.annihilator heq
      rw [hQF.annihilator_annihilator_eq, hQF.annihilator_annihilator_eq] at h1
      exact hlt_I.ne h1.symm
    have : Nontrivial (R ⧸ I.annihilator) :=
      Ideal.Quotient.nontrivial_iff.mpr (lt_of_lt_of_le hann_lt le_top).ne
    have : IsLocalRing (R ⧸ I.annihilator) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hnot_field : ¬ IsField (R ⧸ I.annihilator) := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq]
      intro hbot
      obtain ⟨_, m, hm, hmn⟩ := IsConcreteLE.lt_iff_le_and_exists.mp hann_lt
      have hmk_m : Ideal.Quotient.mk I.annihilator m ∈
          IsLocalRing.maximalIdeal (R ⧸ I.annihilator) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hunit
        obtain ⟨u, hu⟩ := hunit
        obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ I.annihilator)ˣ).1
        have h1_eq : Ideal.Quotient.mk I.annihilator (m * c) = 1 := by
          rw [map_mul, ← hu, hc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hsub_mem : 1 - m * c ∈ IsLocalRing.maximalIdeal R :=
          hann_lt.le (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, h1_eq, sub_self]))
        have h1_mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          simpa using (IsLocalRing.maximalIdeal R).add_mem hsub_mem
            ((IsLocalRing.maximalIdeal R).mul_mem_right c hm)
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
      rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmk_m
      exact hmn hmk_m
    rw [ringMobius_local_iff, ite_eq_right hnot_field]
  have hterm_bot :
      (have : Finite (R ⧸ (⊥ : Ideal R)) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
       have : Finite (R ⧸ (⊥ : Ideal R).annihilator) :=
         Finite.of_surjective _ Ideal.Quotient.mk_surjective
       (Nat.card (R ⧸ (⊥ : Ideal R)) : ℤ) *
         ringMobius (R ⧸ (⊥ : Ideal R).annihilator)) = (Nat.card R : ℤ) := by
    dsimp only
    have : Finite (R ⧸ (⊥ : Ideal R)) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (R ⧸ (⊥ : Ideal R).annihilator) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Subsingleton (R ⧸ (⊥ : Ideal R).annihilator) := by
      rw [hbot_ann]
      infer_instance
    rw [Nat.card_congr (RingEquiv.quotientBot R).toEquiv, ringMobius_of_subsingleton, mul_one]
  have hterm_I₀ :
      (have : Finite (R ⧸ I₀) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
       have : Finite (R ⧸ I₀.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
       (Nat.card (R ⧸ I₀) : ℤ) * ringMobius (R ⧸ I₀.annihilator)) =
        -(Nat.card (IsLocalRing.maximalIdeal R) : ℤ) := by
    dsimp only
    have : Finite (R ⧸ I₀) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Finite (R ⧸ I₀.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Nontrivial (R ⧸ I₀.annihilator) :=
      Ideal.Quotient.nontrivial_iff.mpr (hI₀_ann ▸ (IsLocalRing.maximalIdeal.isMaximal R).ne_top)
    have : IsLocalRing (R ⧸ I₀.annihilator) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    let eRes : (R ⧸ I₀.annihilator) ≃+* IsLocalRing.ResidueField R :=
      Ideal.quotEquivOfEq hI₀_ann
    have : Finite (IsLocalRing.ResidueField R) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have hfield : IsField (R ⧸ I₀.annihilator) :=
      eRes.toMulEquiv.isField (Field.toIsField (IsLocalRing.ResidueField R))
    have hI₀_card : Nat.card I₀ = Nat.card (IsLocalRing.ResidueField R) := by
      let φ : R →+ I₀ :=
        { toFun := fun r ↦ ⟨r * e, Ideal.mem_span_singleton.mpr ⟨r, mul_comm r e⟩⟩
          map_zero' := Subtype.ext (zero_mul e)
          map_add' := fun a b ↦ Subtype.ext (add_mul a b e) }
      have hsurj : Function.Surjective φ := by
        rintro ⟨y, hy⟩
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        exact ⟨r, rfl⟩
      have hker : AddMonoidHom.ker φ = (IsLocalRing.maximalIdeal R).toAddSubgroup := by
        ext r
        simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Subtype.ext_iff,
          ZeroMemClass.coe_zero, Submodule.mem_toAddSubgroup]
        rw [← hI₀_ann, Submodule.mem_annihilator_span_singleton, smul_eq_mul]
      let eAdd : (R ⧸ IsLocalRing.maximalIdeal R) ≃+ I₀ :=
        (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
      exact (Nat.card_congr eAdd.toEquiv).symm
    have hN_I₀ : Nat.card (R ⧸ I₀) = Nat.card (IsLocalRing.maximalIdeal R) := by
      have hidx1 := AddSubgroup.index_mul_card I₀.toAddSubgroup
      have heq1 : I₀.toAddSubgroup.index = Nat.card (R ⧸ I₀) := AddSubgroup.index_eq_card _
      have hidx2 := AddSubgroup.index_mul_card (IsLocalRing.maximalIdeal R).toAddSubgroup
      have heq2 : (IsLocalRing.maximalIdeal R).toAddSubgroup.index =
          Nat.card (IsLocalRing.ResidueField R) := AddSubgroup.index_eq_card _
      have hprod1 : Nat.card (R ⧸ I₀) * Nat.card (IsLocalRing.ResidueField R) = Nat.card R := by
        rw [← heq1, ← hI₀_card]
        exact hidx1
      have hprod2 : Nat.card (IsLocalRing.maximalIdeal R) *
          Nat.card (IsLocalRing.ResidueField R) = Nat.card R := by
        rw [← heq2, mul_comm]
        exact hidx2
      have hk_pos : 0 < Nat.card (IsLocalRing.ResidueField R) := Nat.card_pos
      exact Nat.mul_right_cancel hk_pos (hprod1.trans hprod2.symm)
    rw [hN_I₀, ringMobius_local_iff, ite_eq_left hfield]
    ring
  rw [kluyverSum_def]
  dsimp only
  by_cases hg0 : g = 0
  · subst hg0
    rw [ringRamanujanSum_zero]
    have hsub : ({⊥, I₀} : Finset (Ideal R)) ⊆
        Finset.univ.filter (fun I : Ideal R ↦ Ideal.span ({(0 : R)} : Set R) ≤ I) := by
      intro I hI
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp⟩
    rw [← Finset.sum_subset hsub (fun I _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hmob_zero I hnot.1 hnot.2, mul_zero]),
      Finset.sum_pair hI₀_ne.symm, hterm_bot, hterm_I₀]
    have htot_m := ringTotient_add_card_maximalIdeal R
    zify at htot_m
    linear_combination htot_m
  · by_cases hassoc : Associated g e
    · rw [ringRamanujanSum_of_associated_minimal he0 hmin hassoc]
      have hI₀_mem : I₀ ∈ Finset.univ.filter
          (fun I : Ideal R ↦ Ideal.span ({g} : Set R) ≤ I) := by
        rw [Finset.mem_filter, associated_iff_span_singleton_eq.mp hassoc]
        exact ⟨Finset.mem_univ _, le_rfl⟩
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hI₀_mem) (fun I hI hne ↦ by
        rw [Finset.mem_filter] at hI
        rw [Finset.mem_singleton] at hne
        have hI_bot : I ≠ ⊥ := by
          intro hbot
          rw [hbot, le_bot_iff] at hI
          exact hg0 (Ideal.mem_bot.mp (hI.2 ▸ Ideal.mem_span_singleton_self g))
        rw [hmob_zero I hI_bot hne, mul_zero]),
        Finset.sum_singleton, hterm_I₀]
    · rw [ringRamanujanSum_of_ne_zero_of_not_associated_minimal hFrob he0 hmin hg0 hassoc]
      symm
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      rw [Finset.mem_filter] at hI
      have hI_bot : I ≠ ⊥ := by
        intro hbot
        rw [hbot, le_bot_iff] at hI
        exact hg0 (Ideal.mem_bot.mp (hI.2 ▸ Ideal.mem_span_singleton_self g))
      have hI_I₀ : I ≠ I₀ := by
        intro heq
        rw [heq] at hI
        have hsp_eq : Ideal.span ({g} : Set R) = I₀ :=
          le_antisymm hI.2 (hmin _ (by
            intro hbot
            exact hg0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self g))))
        exact hassoc (associated_iff_span_singleton_eq.mpr hsp_eq)
      rw [hmob_zero I hI_bot hI_I₀, mul_zero]

private theorem ringEquiv_ringRamanujanSum {R S : Type*} [CommRing R] [Finite R]
    [CommRing S] [Finite S] (e : R ≃+* S) (g : R) :
    ringRamanujanSum R g = ringRamanujanSum S (e g) := by
  rw [ringRamanujanSum_def, ringRamanujanSum_def]
  dsimp only
  let I : Ideal R := (Ideal.span ({g} : Set R)).annihilator
  let J : Ideal S := (Ideal.span ({e g} : Set S)).annihilator
  have hIJ : Ideal.map e.toRingHom I = J := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    simp only [I, J, Submodule.mem_annihilator_span_singleton, smul_eq_mul,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← map_mul, hx, map_zero]
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, hy, map_zero]
  let e' : R ⧸ I ≃+* S ⧸ J := Ideal.quotientEquiv I J e hIJ.symm
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (S ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rw [ringEquiv_ringTotient e, ringEquiv_ringTotient e', ringEquiv_ringMobius e']

private theorem ringRamanujanSum_pi.{u, v} {ι : Type u} [Fintype ι] (R : ι → Type v)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] (g : ∀ i, R i) :
    ringRamanujanSum (∀ i, R i) g = ∏ i : ι, ringRamanujanSum (R i) (g i) := by
  classical
  let P : Type u → Prop := fun α ↦ [Fintype α] → ∀ {A : α → Type v} [∀ i, CommRing (A i)]
    [∀ i, Finite (A i)] (x : ∀ i, A i),
    ringRamanujanSum (∀ i, A i) x = ∏ i : α, ringRamanujanSum (A i) (x i)
  refine Finite.induction_empty_option (P := P) ?_ ?_ ?_ ι g
  · intro α β e ih _ A _ _ x
    have : Fintype α := Fintype.ofEquiv β e.symm
    let eR : (∀ j : β, A j) ≃+* (∀ i : α, A (e i)) := (RingEquiv.piCongrLeft A e).symm
    rw [ringEquiv_ringRamanujanSum eR x, ih (eR x),
      Fintype.prod_equiv e (fun i ↦ ringRamanujanSum (A (e i)) (eR x i))
        (fun j ↦ ringRamanujanSum (A j) (x j)) fun i ↦ ?_]
    have heRi : eR x i = x (e i) := by simp [eR, RingEquiv.piCongrLeft]
    rw [heRi]
  · intro _ A _ _ x
    have : Subsingleton (∀ i : PEmpty.{u + 1}, A i) := inferInstance
    rw [Finset.univ_eq_empty, Finset.prod_empty,
      Subsingleton.elim x (0 : ∀ i : PEmpty.{u + 1}, A i),
      ringRamanujanSum_zero, ringTotient_def]
    have hcard1 : Nat.card (∀ i : PEmpty.{u + 1}, A i)ˣ = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    rw [hcard1, Nat.cast_one]
  · intro α _ ih _ A _ _ x
    have : Fintype α := Fintype.ofInjective Option.some (Option.some_injective α)
    let eR : (∀ i : Option α, A i) ≃+* A none × ∀ i : α, A (some i) :=
      RingEquiv.piOptionEquivProd
    rw [ringEquiv_ringRamanujanSum eR x, ringRamanujanSum_prod, ih]
    convert (Fintype.prod_option fun i ↦ ringRamanujanSum (A i) (x i)).symm <;> rfl

/-- **Kluyver's formula (Section 4 Theorem)**: for any finite commutative Frobenius ring `R` and
any `g : R`,
`c(g, R) = ∑_{Rg ⊆ I} N(I) * μ(R ⧸ Ann_R(I))`. -/
theorem ringRamanujanSum_eq_kluyverSum (R : Type*) [CommRing R] [Finite R]
    (hFrob : IsFrobeniusRing R) (g : R) :
    ringRamanujanSum R g =
      let _ := Classical.propDecidable
      let _ : Fintype (Ideal R) := Fintype.ofFinite (Ideal R)
      ∑ I ∈ Finset.univ.filter (fun I : Ideal R ↦ Ideal.span ({g} : Set R) ≤ I),
        have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
        have : Finite (R ⧸ I.annihilator) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
        (Nat.card (R ⧸ I) : ℤ) * ringMobius (R ⧸ I.annihilator) := by
  classical
  dsimp only
  let _ : Fintype (Ideal R) := Fintype.ofFinite (Ideal R)
  rw [← kluyverSum_def]
  obtain ⟨ι, hFin, S, hRing, hFinite, hLoc, hFrobS, ⟨e⟩⟩ :=
    exists_pi_isLocalRing_isFrobeniusRing R hFrob
  rw [ringEquiv_ringRamanujanSum e g, ringEquiv_kluyverSum e g,
    ringRamanujanSum_pi, kluyverSum_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ringRamanujanSum_eq_kluyverSum_of_isLocalRing (S i) (hFrobS i) (e g i)

end KluyverTheorem

end Papers.arxiv_2609_30407
