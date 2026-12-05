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

public import Papers.arxiv_2609_30407.RamanujanOrthogonality

/-!
# Moments of Generalized Ramanujan Sums over Finite Frobenius Rings

This module formalizes Definition `def:k-moment`, Proposition `prop:k-moment`, and the
graph-theoretic derivation of the third moment $M_3(R)$ via closed walks of length $3$ in the
unitary Cayley graph $G_R$ from Section 2.3 of `arXiv:2609.30407v1`.

## Main declarations

* `Papers.arxiv_2609_30407.ramanujanMoment`: the $k$-th moment
  $M_k(R) = \sum_{g \in R} c(g, R)^k$.
* `Papers.arxiv_2609_30407.ramanujanMoment_zero`,
  `Papers.arxiv_2609_30407.ramanujanMoment_one`,
  `Papers.arxiv_2609_30407.ramanujanMoment_two`: low-order moment identities
  $M_0(R) = |R|$, $M_1(R) = 0$ (for nontrivial $R$), and $M_2(R) = \varphi(R)|R|$.
* `Papers.arxiv_2609_30407.ramanujanMoment_prod`,
  `Papers.arxiv_2609_30407.ramanujanMoment_pi`: multiplicativity of $M_k(R)$ over direct
  products.
* `Papers.arxiv_2609_30407.ramanujanMoment_local_frobenius`,
  `Papers.arxiv_2609_30407.ramanujanMoment_pi_local_frobenius`: closed formula (`prop:k-moment`)
  for $M_k(R)$ when $R = \prod_{i=1}^d R_i$ is a product of finite local Frobenius rings.
* `Papers.arxiv_2609_30407.ramanujanMoment_three_eq_sum_commonNeighbors`,
  `Papers.arxiv_2609_30407.ramanujanMoment_three_via_cayleyGraph`: graph-theoretic formula for
  $M_3(R)$ via triangles in $G_R$.

## Source correspondence

`arXiv:2609.30407v1`, Section 2.3 (lines 465–508 of `main_arxiv.tex`):
*  (line 466): `ramanujanMoment`, `ramanujanMoment_zero`,
  `ramanujanMoment_one`, `ramanujanMoment_two`.
*  (line 476): `ramanujanMoment_prod`, `ramanujanMoment_pi`,
  `annihilator_minimal_eq_maximalIdeal`, `ringRamanujanSum_of_associated_minimal`,
  `ringRamanujanSum_of_ne_zero_of_not_associated_minimal`, `ramanujanMoment_local_frobenius`,
  `ramanujanMoment_pi_local_frobenius`.
* Third moment Proposition (lines 497–508): `ramanujanMoment_three_eq_sum_commonNeighbors`,
  `card_commonNeighbors_unitaryCayleyGraph_of_isLocalRing`,
  `card_commonNeighbors_unitaryCayleyGraph_pi_local`, `ramanujanMoment_three_via_cayleyGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30407

open scoped Pointwise

/-! ### Definition and Low-Order Identities (`def:k-moment`) -/

section BasicMoments

/-- The **`k`-th moment of Ramanujan sums** (`def:k-moment`):
`M_k(R) = ∑ g : R, c(g, R)^k`. -/
noncomputable def ramanujanMoment (R : Type*) [CommRing R] [Finite R] (k : ℕ) : ℤ :=
  let _ : Fintype R := Fintype.ofFinite R
  ∑ g : R, (ringRamanujanSum R g) ^ k

/-- Definitional sum formula for `ramanujanMoment` with respect to an arbitrary `Fintype R`. -/
theorem ramanujanMoment_def (R : Type*) [CommRing R] [Fintype R] (k : ℕ) :
    ramanujanMoment R k = ∑ g : R, (ringRamanujanSum R g) ^ k := by
  unfold ramanujanMoment
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

/-- Zero-th moment: `M_0(R) = |R|`. -/
@[simp]
theorem ramanujanMoment_zero (R : Type*) [CommRing R] [Finite R] :
    ramanujanMoment R 0 = (Nat.card R : ℤ) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  rw [ramanujanMoment_def]
  simp [Nat.card_eq_fintype_card]

/-- First moment: for any nontrivial finite commutative Frobenius ring `R`, `M_1(R) = 0`. -/
theorem ramanujanMoment_one (R : Type*) [CommRing R] [Finite R] [Nontrivial R]
    (hFrob : IsFrobeniusRing R) :
    ramanujanMoment R 1 = 0 := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have hnonassoc : ¬ Associated (1 : R) (0 : R) := by
    rintro ⟨u, hu⟩
    rw [one_mul] at hu
    exact False.elim (Units.ne_zero u hu)
  have horth := sum_ringRamanujanSum_mul_eq_zero R hFrob hnonassoc
  dsimp only at horth
  simp only [one_mul, zero_mul, ringRamanujanSum_zero, ← Finset.sum_mul] at horth
  rw [ramanujanMoment_def]
  simp only [pow_one]
  have htot_ne : (ringTotient R : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (ringTotient_pos R).ne'
  exact (mul_eq_zero.mp horth).resolve_right htot_ne

/-- Second moment: for any finite commutative Frobenius ring `R`, `M_2(R) = |R| * φ(R)`. -/
theorem ramanujanMoment_two (R : Type*) [CommRing R] [Finite R] (hFrob : IsFrobeniusRing R) :
    ramanujanMoment R 2 = (Nat.card R : ℤ) * (ringTotient R : ℤ) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  rw [ramanujanMoment_def]
  exact sum_ringRamanujanSum_sq R hFrob

/-- Ring equivalences preserve `ramanujanMoment`. -/
theorem ringEquiv_ramanujanMoment {R S : Type*} [CommRing R] [Finite R] [CommRing S] [Finite S]
    (e : R ≃+* S) (k : ℕ) :
    ramanujanMoment R k = ramanujanMoment S k := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype S := Fintype.ofFinite S
  rw [ramanujanMoment_def, ramanujanMoment_def]
  refine Fintype.sum_bijective e e.bijective _ _ fun g ↦ ?_
  congr 1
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

/-- Multiplicativity of `ramanujanMoment` over binary products:
`M_k(R₁ × R₂) = M_k(R₁) * M_k(R₂)`. -/
theorem ramanujanMoment_prod (R₁ R₂ : Type*) [CommRing R₁] [Finite R₁] [CommRing R₂] [Finite R₂]
    (k : ℕ) :
    ramanujanMoment (R₁ × R₂) k = ramanujanMoment R₁ k * ramanujanMoment R₂ k := by
  classical
  let _ : Fintype R₁ := Fintype.ofFinite R₁
  let _ : Fintype R₂ := Fintype.ofFinite R₂
  rw [ramanujanMoment_def, ramanujanMoment_def, ramanujanMoment_def, Fintype.sum_prod_type]
  simp_rw [ringRamanujanSum_prod, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Multiplicativity of `ramanujanMoment` over finite indexed products:
`M_k(∏ i, R i) = ∏ i, M_k(R i)`. -/
theorem ramanujanMoment_pi.{u, v} {ι : Type u} [Fintype ι] (R : ι → Type v)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] (k : ℕ) :
    ramanujanMoment (∀ i, R i) k = ∏ i : ι, ramanujanMoment (R i) k := by
  classical
  let P : Type u → Prop := fun α ↦ [Fintype α] → ∀ {A : α → Type v} [∀ i, CommRing (A i)]
    [∀ i, Finite (A i)], ramanujanMoment (∀ i, A i) k = ∏ i : α, ramanujanMoment (A i) k
  refine Finite.induction_empty_option (P := P) ?_ ?_ ?_ ι
  · intro α β e ih _ A _ _
    have : Fintype α := Fintype.ofEquiv β e.symm
    rw [ringEquiv_ramanujanMoment (RingEquiv.piCongrLeft A e).symm, ih,
      Fintype.prod_equiv e (fun i ↦ ramanujanMoment (A (e i)) k)
        (fun j ↦ ramanujanMoment (A j) k) fun _ ↦ rfl]
  · intro _ A _ _
    rw [ramanujanMoment_def, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, Subsingleton.elim default (0 : ∀ i : PEmpty.{u + 1}, A i),
      ringRamanujanSum_zero, ringTotient_def]
    have hcard1 : Nat.card (∀ i : PEmpty.{u + 1}, A i)ˣ = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    rw [hcard1, Nat.cast_one, one_pow]
  · intro α _ ih _ A _ _
    have : Fintype α := Fintype.ofInjective Option.some (Option.some_injective α)
    rw [ringEquiv_ramanujanMoment RingEquiv.piOptionEquivProd, ramanujanMoment_prod, ih,
      ← Fintype.prod_option fun i ↦ ramanujanMoment (A i) k]
    congr 1
    ext x
    simp

end BasicMoments

/-! ### Explicit Formula on Products of Local Frobenius Rings (`prop:k-moment`) -/

section LocalFrobeniusMoments

/-- In a finite commutative local ring `R`, the annihilator of any minimal nonzero principal ideal
`Re` (`e ≠ 0`, `∀ I ≠ ⊥, Re ≤ I`) equals the maximal ideal `𝔪`. -/
theorem annihilator_minimal_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {e : R} (he0 : e ≠ 0) (hmin : ∀ I : Ideal R, I ≠ ⊥ → Ideal.span ({e} : Set R) ≤ I) :
    (Ideal.span ({e} : Set R)).annihilator = IsLocalRing.maximalIdeal R := by
  apply le_antisymm
  · intro r hr
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hru
    have hre : r * e = 0 := by
      simpa [smul_eq_mul] using (Submodule.mem_annihilator_span_singleton e r).mp hr
    exact he0 ((hru.mul_right_eq_zero).mp hre)
  · intro m hm
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
    by_contra hme
    have hspan : Ideal.span ({m * e} : Set R) ≠ ⊥ := by
      intro hbot
      exact hme (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (m * e)))
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (hmin (Ideal.span {m * e}) hspan (Ideal.mem_span_singleton_self e))
    have h1 : (1 - r * m) * e = 0 := by
      calc
        (1 - r * m) * e = e - r * (m * e) := by ring
        _ = 0 := sub_eq_zero.mpr hr.symm
    have hunit : IsUnit (1 - r * m) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h1mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        simpa using (IsLocalRing.maximalIdeal R).add_mem hmem
          ((IsLocalRing.maximalIdeal R).mul_mem_left r hm)
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
    exact he0 ((hunit.mul_right_eq_zero).mp h1)

/-- In a finite commutative local ring `R` with minimal nonzero ideal `Re`, if `g` is associated
to `e`, then `c(g, R) = -|𝔪|`. -/
theorem ringRamanujanSum_of_associated_minimal {R : Type*} [CommRing R] [Finite R] [IsLocalRing R]
    {e g : R} (he0 : e ≠ 0) (hmin : ∀ I : Ideal R, I ≠ ⊥ → Ideal.span ({e} : Set R) ≤ I)
    (hassoc : Associated g e) :
    ringRamanujanSum R g = -(Nat.card (IsLocalRing.maximalIdeal R) : ℤ) := by
  have hann : (Ideal.span ({g} : Set R)).annihilator = IsLocalRing.maximalIdeal R := by
    rw [associated_iff_span_singleton_eq.mp hassoc]
    exact annihilator_minimal_eq_maximalIdeal he0 hmin
  have : Finite (R ⧸ (Ideal.span ({g} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Nontrivial (R ⧸ (Ideal.span ({g} : Set R)).annihilator) :=
    Ideal.Quotient.nontrivial_iff.mpr (hann ▸ (IsLocalRing.maximalIdeal.isMaximal R).ne_top)
  have : IsLocalRing (R ⧸ (Ideal.span ({g} : Set R)).annihilator) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let eRes : (R ⧸ (Ideal.span ({g} : Set R)).annihilator) ≃+* IsLocalRing.ResidueField R :=
    Ideal.quotEquivOfEq hann
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hfield : IsField (R ⧸ (Ideal.span ({g} : Set R)).annihilator) :=
    eRes.toMulEquiv.isField (Field.toIsField (IsLocalRing.ResidueField R))
  rw [ringRamanujanSum_def]
  dsimp only
  rw [ringMobius_local_iff, ite_eq_left hfield, ringEquiv_ringTotient eRes]
  have htot_res : ringTotient (IsLocalRing.ResidueField R) =
      Nat.card (IsLocalRing.ResidueField R) - 1 := by
    rw [ringTotient_def, Nat.card_units]
  have htot_mul := ringTotient_mul_card_residueField R
  have hres_pos : 0 < Nat.card (IsLocalRing.ResidueField R) - 1 := by
    have h1 : 1 < Nat.card (IsLocalRing.ResidueField R) := by
      classical
      let _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    omega
  have hdiv : ringTotient R / ringTotient (IsLocalRing.ResidueField R) =
      Nat.card (IsLocalRing.maximalIdeal R) := by
    rw [htot_res]
    apply Nat.div_eq_of_eq_mul_left hres_pos
    have hR : Nat.card R =
        Nat.card (IsLocalRing.maximalIdeal R) * Nat.card (IsLocalRing.ResidueField R) := by
      have hidx := AddSubgroup.index_mul_card (IsLocalRing.maximalIdeal R).toAddSubgroup
      have heq : (IsLocalRing.maximalIdeal R).toAddSubgroup.index =
          Nat.card (IsLocalRing.ResidueField R) := AddSubgroup.index_eq_card _
      rw [← hidx, heq, mul_comm]
      rfl
    rw [hR] at htot_mul
    have hk_ne : Nat.card (IsLocalRing.ResidueField R) ≠ 0 := by omega
    have hmul_eq : ringTotient R * Nat.card (IsLocalRing.ResidueField R) =
        (Nat.card (IsLocalRing.maximalIdeal R) * (Nat.card (IsLocalRing.ResidueField R) - 1)) *
          Nat.card (IsLocalRing.ResidueField R) := by
      calc ringTotient R * Nat.card (IsLocalRing.ResidueField R)
          = Nat.card (IsLocalRing.maximalIdeal R) * Nat.card (IsLocalRing.ResidueField R) *
              (Nat.card (IsLocalRing.ResidueField R) - 1) := htot_mul
        _ = (Nat.card (IsLocalRing.maximalIdeal R) * (Nat.card (IsLocalRing.ResidueField R) - 1)) *
              Nat.card (IsLocalRing.ResidueField R) := by ring
    exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hk_ne) hmul_eq
  rw [hdiv]
  ring

/-- In a finite commutative local Frobenius ring `R` with minimal nonzero ideal `Re`, if `g ≠ 0`
and `g` is not associated to `e`, then `c(g, R) = 0`. -/
theorem ringRamanujanSum_of_ne_zero_of_not_associated_minimal {R : Type*} [CommRing R] [Finite R]
    [IsLocalRing R] (hFrob : IsFrobeniusRing R) {e g : R} (he0 : e ≠ 0)
    (hmin : ∀ I : Ideal R, I ≠ ⊥ → Ideal.span ({e} : Set R) ≤ I)
    (hg0 : g ≠ 0) (hnot : ¬ Associated g e) :
    ringRamanujanSum R g = 0 := by
  have hQF : IsQuasiFrobeniusRing R := hFrob.isQuasiFrobeniusRing
  have hg_span_ne : Ideal.span ({g} : Set R) ≠ ⊥ := by
    intro hbot
    exact hg0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self g))
  have hlt : Ideal.span ({e} : Set R) < Ideal.span ({g} : Set R) :=
    lt_of_le_of_ne (hmin _ hg_span_ne) fun heq ↦
      hnot (associated_iff_span_singleton_eq.mpr heq.symm)
  have hann_le : (Ideal.span ({g} : Set R)).annihilator ≤
      (Ideal.span ({e} : Set R)).annihilator := by
    intro r hr
    rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hlt.le (Ideal.mem_span_singleton_self e))
    calc r • e = r * e := smul_eq_mul r e
      _ = r * (c * g) := by rw [hc]
      _ = c * (r • g) := by simp [smul_eq_mul, mul_left_comm]
      _ = 0 := by rw [hr, mul_zero]
  have hann_lt : (Ideal.span ({g} : Set R)).annihilator < IsLocalRing.maximalIdeal R := by
    rw [← annihilator_minimal_eq_maximalIdeal he0 hmin]
    refine lt_of_le_of_ne hann_le fun heq ↦ ?_
    have h1 := congrArg Submodule.annihilator heq
    rw [hQF.annihilator_annihilator_eq, hQF.annihilator_annihilator_eq] at h1
    exact hlt.ne h1.symm
  have : Finite (R ⧸ (Ideal.span ({g} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Nontrivial (R ⧸ (Ideal.span ({g} : Set R)).annihilator) :=
    Ideal.Quotient.nontrivial_iff.mpr (lt_of_lt_of_le hann_lt le_top).ne
  have : IsLocalRing (R ⧸ (Ideal.span ({g} : Set R)).annihilator) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hnot_field : ¬ IsField (R ⧸ (Ideal.span ({g} : Set R)).annihilator) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    intro hbot
    obtain ⟨_, m, hm, hmn⟩ := IsConcreteLE.lt_iff_le_and_exists.mp hann_lt
    have hmk_m : Ideal.Quotient.mk (Ideal.span ({g} : Set R)).annihilator m ∈
        IsLocalRing.maximalIdeal (R ⧸ (Ideal.span ({g} : Set R)).annihilator) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hunit
      obtain ⟨u, hu⟩ := hunit
      obtain ⟨c, hc⟩ :=
        Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ (Ideal.span ({g} : Set R)).annihilator)ˣ).1
      have h1_eq : Ideal.Quotient.mk (Ideal.span ({g} : Set R)).annihilator (m * c) = 1 := by
        rw [map_mul, ← hu, hc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hsub_mem : 1 - m * c ∈ IsLocalRing.maximalIdeal R :=
        hann_lt.le (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, h1_eq, sub_self]))
      have h1_mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        simpa using (IsLocalRing.maximalIdeal R).add_mem hsub_mem
          ((IsLocalRing.maximalIdeal R).mul_mem_right c hm)
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmk_m
    exact hmn hmk_m
  rw [ringRamanujanSum_def]
  dsimp only
  rw [ringMobius_local_iff, ite_eq_right hnot_field, mul_zero]

/-- Explicit formula for `M_k(R)` (`k ≥ 1`) on a finite commutative local Frobenius ring `R`
with residue field `k_R = IsLocalRing.ResidueField R`:
`M_k(R) = |R|^k * ((1 - 1 / |k_R|)^k + (-1)^k * (|k_R| - 1) / |k_R|^k)`. -/
theorem ramanujanMoment_local_frobenius (R : Type*) [CommRing R] [Finite R] [IsLocalRing R]
    (hFrob : IsFrobeniusRing R) {k : ℕ} (hk : 1 ≤ k) :
    (ramanujanMoment R k : ℚ) =
      (Nat.card R : ℚ) ^ k *
        ((1 - 1 / (Nat.card (IsLocalRing.ResidueField R) : ℚ)) ^ k +
          (-1 : ℚ) ^ k * ((Nat.card (IsLocalRing.ResidueField R) : ℚ) - 1) /
            (Nat.card (IsLocalRing.ResidueField R) : ℚ) ^ k) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  obtain ⟨e, he0, hmin⟩ := (isLocalRing_isFrobeniusRing_iff_exists_minimal_ideal R).mp hFrob
  let sAssoc : Finset R := Finset.univ.filter fun g : R ↦ Associated g e
  have hzero_not_assoc : (0 : R) ∉ sAssoc := by
    simp only [sAssoc, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨u, hu⟩
    rw [zero_mul] at hu
    exact he0 hu.symm
  have hsAssoc_card : sAssoc.card = Nat.card (IsLocalRing.ResidueField R) - 1 := by
    have heq_set : (sAssoc : Set R) = MulAction.orbit Rˣ e := by
      ext g
      simp only [sAssoc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        MulAction.mem_orbit_iff, Units.smul_def, smul_eq_mul]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu, mul_left_comm, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one]⟩, fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu, mul_right_comm, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mul]⟩⟩
    have hcard_orb := card_unitOrbit_eq e
    dsimp only at hcard_orb
    rw [annihilator_minimal_eq_maximalIdeal he0 hmin] at hcard_orb
    let eRes : (R ⧸ IsLocalRing.maximalIdeal R) ≃+* IsLocalRing.ResidueField R :=
      RingEquiv.refl _
    have : Finite (IsLocalRing.ResidueField R) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have htot_res : ringTotient (R ⧸ IsLocalRing.maximalIdeal R) =
        Nat.card (IsLocalRing.ResidueField R) - 1 := by
      rw [ringEquiv_ringTotient eRes, ringTotient_def, Nat.card_units]
    have hfin_card : sAssoc.card = Nat.card (MulAction.orbit Rˣ e) := by
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun (g : R) (hg : g ∈ sAssoc) ↦
          (⟨g, heq_set ▸ (Finset.mem_coe.mpr hg)⟩ : MulAction.orbit Rˣ e)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro y _; exact ⟨y.1, Finset.mem_coe.mp (heq_set.symm ▸ y.2), rfl⟩
    rw [hfin_card, hcard_orb, htot_res]
  have hsum_split : ∑ g : R, (ringRamanujanSum R g) ^ k =
      (ringRamanujanSum R 0) ^ k + ∑ g ∈ sAssoc, (ringRamanujanSum R g) ^ k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : R))]
    congr 1
    symm
    refine Finset.sum_subset (fun g hg ↦ Finset.mem_erase.mpr
      ⟨fun hg0 ↦ hzero_not_assoc (hg0 ▸ hg), Finset.mem_univ g⟩) fun g hg hnot_s ↦ ?_
    have hg0 : g ≠ 0 := (Finset.mem_erase.mp hg).1
    have hnot_a : ¬ Associated g e := by
      simpa [sAssoc] using hnot_s
    rw [ringRamanujanSum_of_ne_zero_of_not_associated_minimal hFrob he0 hmin hg0 hnot_a,
      zero_pow (by omega)]
  have hsum_assoc : ∑ g ∈ sAssoc, (ringRamanujanSum R g) ^ k =
      ((Nat.card (IsLocalRing.ResidueField R) - 1 : ℕ) : ℤ) *
        (-(Nat.card (IsLocalRing.maximalIdeal R) : ℤ)) ^ k := by
    have hconst : ∀ g ∈ sAssoc,
        (ringRamanujanSum R g) ^ k = (-(Nat.card (IsLocalRing.maximalIdeal R) : ℤ)) ^ k := by
      intro g hg
      have ha : Associated g e := by simpa [sAssoc] using hg
      rw [ringRamanujanSum_of_associated_minimal he0 hmin ha]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hsAssoc_card, nsmul_eq_mul]
  have hM_int : ramanujanMoment R k =
      (ringTotient R : ℤ) ^ k +
        ((Nat.card (IsLocalRing.ResidueField R) - 1 : ℕ) : ℤ) *
          (-(Nat.card (IsLocalRing.maximalIdeal R) : ℤ)) ^ k := by
    rw [ramanujanMoment_def, hsum_split, ringRamanujanSum_zero, hsum_assoc]
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hf_pos : 1 ≤ Nat.card (IsLocalRing.ResidueField R) := Nat.card_pos
  have hf_ne : (Nat.card (IsLocalRing.ResidueField R) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hR_eq : Nat.card (IsLocalRing.ResidueField R) * Nat.card (IsLocalRing.maximalIdeal R) =
      Nat.card R := by
    have hidx := AddSubgroup.index_mul_card (IsLocalRing.maximalIdeal R).toAddSubgroup
    have heq : (IsLocalRing.maximalIdeal R).toAddSubgroup.index =
        Nat.card (IsLocalRing.ResidueField R) := AddSubgroup.index_eq_card _
    rw [← hidx, heq]
    rfl
  have htot_eq := ringTotient_mul_card_residueField R
  have htot_ℚ : (ringTotient R : ℚ) =
      (Nat.card R : ℚ) * (1 - 1 / (Nat.card (IsLocalRing.ResidueField R) : ℚ)) := by
    have h1 : ((ringTotient R * Nat.card (IsLocalRing.ResidueField R) : ℕ) : ℚ) =
        ((Nat.card R * (Nat.card (IsLocalRing.ResidueField R) - 1) : ℕ) : ℚ) :=
      congrArg Nat.cast htot_eq
    push_cast [hf_pos] at h1
    field_simp [hf_ne] at h1 ⊢
    linear_combination h1
  have hm_ℚ : (Nat.card (IsLocalRing.maximalIdeal R) : ℚ) =
      (Nat.card R : ℚ) / (Nat.card (IsLocalRing.ResidueField R) : ℚ) := by
    have h1 : ((Nat.card (IsLocalRing.ResidueField R) *
        Nat.card (IsLocalRing.maximalIdeal R) : ℕ) : ℚ) = (Nat.card R : ℚ) :=
      congrArg Nat.cast hR_eq
    push_cast at h1
    field_simp [hf_ne]
    linear_combination h1
  have hM_ℚ := congrArg (Int.cast (R := ℚ)) hM_int
  push_cast [hf_pos] at hM_ℚ
  rw [hM_ℚ, htot_ℚ, hm_ℚ]
  have hneg_pow : (-((Nat.card R : ℚ) / (Nat.card (IsLocalRing.ResidueField R) : ℚ))) ^ k =
      (Nat.card R : ℚ) ^ k * (-1 : ℚ) ^ k /
        (Nat.card (IsLocalRing.ResidueField R) : ℚ) ^ k := by
    have hsplit_neg : -((Nat.card R : ℚ) / (Nat.card (IsLocalRing.ResidueField R) : ℚ)) =
        (Nat.card R : ℚ) * (-1 : ℚ) / (Nat.card (IsLocalRing.ResidueField R) : ℚ) := by ring
    rw [hsplit_neg, div_pow, mul_pow]
  rw [mul_pow, hneg_pow]
  ring

/-- **Proposition `prop:k-moment`**: for a finite product `R = ∏ i, R i` of finite commutative
local Frobenius rings and `k ≥ 1`,
`M_k(R) = |R|^k * ∏ i, ((1 - 1 / f_i)^k + (-1)^k * (f_i - 1) / f_i^k)`,
where `f_i = |IsLocalRing.ResidueField (R i)|`. -/
theorem ramanujanMoment_pi_local_frobenius {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, IsLocalRing (R i)]
    (hFrob : ∀ i, IsFrobeniusRing (R i)) {k : ℕ} (hk : 1 ≤ k) :
    (ramanujanMoment (∀ i, R i) k : ℚ) =
      (Nat.card (∀ i, R i) : ℚ) ^ k *
        ∏ i : ι,
          ((1 - 1 / (Nat.card (IsLocalRing.ResidueField (R i)) : ℚ)) ^ k +
            (-1 : ℚ) ^ k * ((Nat.card (IsLocalRing.ResidueField (R i)) : ℚ) - 1) /
              (Nat.card (IsLocalRing.ResidueField (R i)) : ℚ) ^ k) := by
  rw [ramanujanMoment_pi, Int.cast_prod, Nat.card_pi, Nat.cast_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ramanujanMoment_local_frobenius (R i) (hFrob i) hk

end LocalFrobeniusMoments

/-! ### Graph-Theoretic Formula for the Third Moment `M_3(R)` -/

section ThirdMomentGraph

/-- **Walk-counting formula for `M_3(R)`**: on any nontrivial finite commutative Frobenius ring `R`,
`M_3(R)` equals the number of closed walks of length `3` in the unitary Cayley graph `G_R`,
namely `∑ a : R, ∑ b ∈ neighborFinset a, #{c ∈ R | Adj a c ∧ Adj b c}`. -/
theorem ramanujanMoment_three_eq_sum_commonNeighbors (R : Type*) [CommRing R] [Finite R]
    [Nontrivial R] (hFrob : IsFrobeniusRing R) :
    let _ : Fintype R := Fintype.ofFinite R
    let _ := Classical.decRel (unitaryCayleyGraph R).Adj
    ramanujanMoment R 3 =
      ∑ a : R, ∑ b ∈ (unitaryCayleyGraph R).neighborFinset a,
        ((Finset.univ.filter fun c : R ↦
          (unitaryCayleyGraph R).Adj a c ∧ (unitaryCayleyGraph R).Adj b c).card : ℤ) := by
  classical
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  obtain ⟨n, hn, hAlg, ψ, hψ⟩ := (isFrobeniusRing_iff R).mp hFrob
  let _ : NeZero n := hn
  let _ : Algebra (ZMod n) R := hAlg
  let S₃ : Finset (Rˣ × Rˣ × Rˣ) :=
    Finset.univ.filter fun t : Rˣ × Rˣ × Rˣ ↦ (t.1 : R) + (t.2.1 : R) + (t.2.2 : R) = 0
  have hM3_ℂ : (ramanujanMoment R 3 : ℂ) = (Nat.card R : ℂ) * (S₃.card : ℂ) := by
    rw [ramanujanMoment_def, Int.cast_sum]
    have hterm : ∀ g : R, (((ringRamanujanSum R g) ^ 3 : ℤ) : ℂ) =
        ∑ a : Rˣ, ∑ b : Rˣ, ∑ c : Rˣ,
          frobTwistChar ψ ((a : R) + (b : R) + (c : R)) g := fun g ↦ by
      rw [Int.cast_pow, ← ramanujanSum_eq_ringRamanujanSum hψ g, pow_three, ramanujanSum_def]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [frobTwistChar_apply, frobAddChar_apply, ← AddChar.map_add_eq_mul, ← map_add]
      congr 1
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, a]
      rw [Finset.sum_comm]
      enter [2, b]
      rw [Finset.sum_comm]
    have hinner : ∀ a b c : Rˣ,
        ∑ g : R, frobTwistChar ψ ((a : R) + (b : R) + (c : R)) g =
          if (a : R) + (b : R) + (c : R) = 0 then (Nat.card R : ℂ) else 0 := by
      intro a b c
      rw [AddChar.sum_eq_ite, Nat.card_eq_fintype_card]
      by_cases habc : (a : R) + (b : R) + (c : R) = 0
      · have h0 : frobTwistChar ψ ((a : R) + (b : R) + (c : R)) = 0 := by
          rw [habc]; ext g; simp
        rw [ite_eq_left habc, ite_eq_left h0]
      · have hne : frobTwistChar ψ ((a : R) + (b : R) + (c : R)) ≠ 0 := fun h0 ↦
          habc ((frobTwistChar_injective hψ) (h0.trans (by ext g; simp)))
        rw [ite_eq_right habc, ite_eq_right hne]
    have hsum_inner :
        (∑ a : Rˣ, ∑ b : Rˣ, ∑ c : Rˣ, ∑ g : R,
          frobTwistChar ψ ((a : R) + (b : R) + (c : R)) g) =
        ∑ a : Rˣ, ∑ b : Rˣ, ∑ c : Rˣ,
          if (a : R) + (b : R) + (c : R) = 0 then (Nat.card R : ℂ) else 0 :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ hinner a b c
    rw [hsum_inner, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    exact Finset.card_bij (fun (p : (Rˣ × Rˣ) × Rˣ) _ ↦ (p.1.1, p.1.2, p.2))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext
        (Prod.ext (congrArg (Prod.fst : Rˣ × Rˣ × Rˣ → Rˣ) h) (congrArg (fun x ↦ x.2.1) h))
        (congrArg (fun x ↦ x.2.2) h))
      (fun ⟨a, b, c⟩ h ↦
        ⟨((a, b), c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
  have hwalk_card : (∑ a : R, ∑ b ∈ (unitaryCayleyGraph R).neighborFinset a,
      (Finset.univ.filter fun c : R ↦
        (unitaryCayleyGraph R).Adj a c ∧ (unitaryCayleyGraph R).Adj b c).card) =
      Nat.card R * S₃.card := by
    let triSet : Finset (R × R × R) :=
      Finset.univ.filter fun p : R × R × R ↦
        (unitaryCayleyGraph R).Adj p.1 p.2.1 ∧
          (unitaryCayleyGraph R).Adj p.1 p.2.2 ∧
          (unitaryCayleyGraph R).Adj p.2.1 p.2.2
    have hrewrite : (∑ a : R, ∑ b ∈ (unitaryCayleyGraph R).neighborFinset a,
        (Finset.univ.filter fun c : R ↦
          (unitaryCayleyGraph R).Adj a c ∧ (unitaryCayleyGraph R).Adj b c).card) =
        triSet.card := by
      dsimp only [triSet]
      simp only [Finset.card_filter]
      symm
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      symm
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [SimpleGraph.neighborFinset_def, Set.toFinset_ofPred, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hmem
      · have hab : (unitaryCayleyGraph R).Adj a b := hmem
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs <;> tauto
      · symm
        exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hmem h.1
    rw [hrewrite, Nat.card_eq_fintype_card, ← Finset.card_univ (α := R), ← Finset.card_product]
    let unitOfDiff : R → R → Rˣ := fun x y ↦
      if h : ∃ u : Rˣ, (u : R) = x - y then h.choose else 1
    have hunitOfDiff : ∀ {x y : R}, (unitaryCayleyGraph R).Adj x y →
        (unitOfDiff x y : R) = x - y := by
      intro x y h
      have hex : ∃ u : Rˣ, (u : R) = x - y := Set.mem_range.mp ((unitaryCayleyGraph_adj _ _).mp h).2
      simp only [unitOfDiff, hex, ↓reduceDIte]
      exact hex.choose_spec
    let toTriple : (p : R × R × R) → p ∈ triSet → R × Rˣ × Rˣ × Rˣ :=
      fun p _ ↦ (p.1, unitOfDiff p.1 p.2.2, -unitOfDiff p.2.1 p.2.2, -unitOfDiff p.1 p.2.1)
    refine Finset.card_bij toTriple ?_ ?_ ?_
    · intro p hp
      dsimp only [toTriple]
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      have h : (unitaryCayleyGraph R).Adj p.1 p.2.1 ∧
          (unitaryCayleyGraph R).Adj p.1 p.2.2 ∧
          (unitaryCayleyGraph R).Adj p.2.1 p.2.2 := (Finset.mem_filter.mp hp).2
      have hu1 := hunitOfDiff h.2.1
      have hu2 := hunitOfDiff h.2.2
      have hu3 := hunitOfDiff h.1
      rw [Units.val_neg, Units.val_neg]
      linear_combination hu1 - hu2 - hu3
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only [toTriple] at heq
      have h₁ : (unitaryCayleyGraph R).Adj p₁.1 p₁.2.1 ∧
          (unitaryCayleyGraph R).Adj p₁.1 p₁.2.2 ∧
          (unitaryCayleyGraph R).Adj p₁.2.1 p₁.2.2 := (Finset.mem_filter.mp hp₁).2
      have h₂ : (unitaryCayleyGraph R).Adj p₂.1 p₂.2.1 ∧
          (unitaryCayleyGraph R).Adj p₂.1 p₂.2.2 ∧
          (unitaryCayleyGraph R).Adj p₂.2.1 p₂.2.2 := (Finset.mem_filter.mp hp₂).2
      have ha : p₁.1 = p₂.1 := congrArg (Prod.fst : R × Rˣ × Rˣ × Rˣ → R) heq
      have hu1_eq : unitOfDiff p₁.1 p₁.2.2 = unitOfDiff p₂.1 p₂.2.2 :=
        congrArg (fun x ↦ x.2.1) heq
      have hu2_eq : unitOfDiff p₁.2.1 p₁.2.2 = unitOfDiff p₂.2.1 p₂.2.2 :=
        neg_injective (congrArg (fun x ↦ x.2.2.1) heq)
      have hc : p₁.2.2 = p₂.2.2 := by
        have hspec1 := hunitOfDiff h₁.2.1
        have hspec2 := hunitOfDiff h₂.2.1
        rw [hu1_eq] at hspec1
        linear_combination ha + hspec1 - hspec2
      have hb : p₁.2.1 = p₂.2.1 := by
        have hspec1 := hunitOfDiff h₁.2.2
        have hspec2 := hunitOfDiff h₂.2.2
        rw [hu2_eq] at hspec1
        linear_combination hc - hspec1 + hspec2
      exact Prod.ext ha (Prod.ext hb hc)
    · intro ⟨a, u, v, w⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨_, hwS⟩
      have hw0 : (u : R) + (v : R) + (w : R) = 0 := (Finset.mem_filter.mp hwS).2
      let c : R := a - (u : R)
      let b : R := c - (v : R)
      have hab : (unitaryCayleyGraph R).Adj a b :=
        (unitaryCayleyGraph_adj _ _).mpr
          ⟨fun h ↦ (-w).ne_zero (by
            rw [Units.val_neg]
            dsimp only [b, c] at h
            linear_combination -hw0 + h),
            -w, by rw [Units.val_neg]; dsimp only [b, c]; linear_combination -hw0⟩
      have hac : (unitaryCayleyGraph R).Adj a c :=
        (unitaryCayleyGraph_adj _ _).mpr
          ⟨fun h ↦ u.ne_zero (by dsimp only [c] at h; linear_combination h),
            u, by dsimp only [c]; ring⟩
      have hbc : (unitaryCayleyGraph R).Adj b c :=
        (unitaryCayleyGraph_adj _ _).mpr
          ⟨fun h ↦ (-v).ne_zero (by rw [Units.val_neg]; dsimp only [b] at h; linear_combination h),
            -v, by rw [Units.val_neg]; dsimp only [b]; ring⟩
      refine ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hac, hbc⟩, ?_⟩
      dsimp only [toTriple]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact Units.ext ((hunitOfDiff hac).trans (by dsimp only [c]; ring))
      · apply neg_injective
        rw [neg_neg]
        apply Units.ext
        rw [Units.val_neg]
        have hspec := hunitOfDiff hbc
        dsimp only [b] at hspec
        linear_combination hspec
      · apply Units.ext
        rw [Units.val_neg]
        have hspec := hunitOfDiff hab
        dsimp only [b, c] at hspec
        linear_combination -hspec - hw0
  have hM3_int : (ramanujanMoment R 3 : ℂ) =
      ((∑ a : R, ∑ b ∈ (unitaryCayleyGraph R).neighborFinset a,
        ((Finset.univ.filter fun c : R ↦
          (unitaryCayleyGraph R).Adj a c ∧ (unitaryCayleyGraph R).Adj b c).card : ℤ) : ℤ) : ℂ) := by
    rw [hM3_ℂ]
    norm_cast
    exact hwalk_card.symm
  exact Int.cast_injective hM3_int

/-- On a finite commutative local ring `R` with maximal ideal `𝔪`, two adjacent vertices `a, b`
in `unitaryCayleyGraph R` have `|R| - 2 * |𝔪|` common neighbors. -/
theorem card_commonNeighbors_unitaryCayleyGraph_of_isLocalRing (R : Type*) [CommRing R] [Finite R]
    [IsLocalRing R] {a b : R} (hab : (unitaryCayleyGraph R).Adj a b) :
    let _ : Fintype R := Fintype.ofFinite R
    let _ := Classical.decRel (unitaryCayleyGraph R).Adj
    (Finset.univ.filter fun c : R ↦
      (unitaryCayleyGraph R).Adj a c ∧ (unitaryCayleyGraph R).Adj b c).card =
      Nat.card R - 2 * Nat.card (IsLocalRing.maximalIdeal R) := by
  classical
  dsimp only
  let _ : Fintype R := Fintype.ofFinite R
  let 𝔪 := IsLocalRing.maximalIdeal R
  let sA : Finset R := Finset.univ.filter fun c : R ↦ a - c ∈ 𝔪
  let sB : Finset R := Finset.univ.filter fun c : R ↦ b - c ∈ 𝔪
  have hdisj : Disjoint sA sB := by
    rw [Finset.disjoint_left]
    intro c hcA hcB
    have ha : a - c ∈ 𝔪 := (Finset.mem_filter.mp hcA).2
    have hb : b - c ∈ 𝔪 := (Finset.mem_filter.mp hcB).2
    have hab_m : a - b ∈ 𝔪 := by
      simpa using 𝔪.sub_mem ha hb
    rcases ((unitaryCayleyGraph_adj _ _).mp hab).2 with ⟨u, hu⟩
    rw [← hu, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hab_m
    exact hab_m u.isUnit
  have hcardA : sA.card = Nat.card 𝔪 := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun (c : R) (hc : c ∈ sA) ↦
        (⟨a - c, (Finset.mem_filter.mp hc).2⟩ : 𝔪)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ _ c₂ _ h
      have hval := congrArg Subtype.val h
      dsimp only at hval
      linear_combination -hval
    · intro m _
      refine ⟨a - m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [m.2]⟩,
        Subtype.ext (by ring)⟩
  have hcardB : sB.card = Nat.card 𝔪 := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun (c : R) (hc : c ∈ sB) ↦
        (⟨b - c, (Finset.mem_filter.mp hc).2⟩ : 𝔪)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ _ c₂ _ h
      have hval := congrArg Subtype.val h
      dsimp only at hval
      linear_combination -hval
    · intro m _
      refine ⟨b - m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [m.2]⟩,
        Subtype.ext (by ring)⟩
  have hcompl : (Finset.univ.filter fun c : R ↦
      (unitaryCayleyGraph R).Adj a c ∧ (unitaryCayleyGraph R).Adj b c) =
      Finset.univ \ (sA ∪ sB) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
      sA, sB, unitaryCayleyGraph_adj, not_or]
    refine ⟨fun ⟨⟨_, u, hu⟩, ⟨_, v, hv⟩⟩ ↦ ⟨fun hma ↦ ?_, fun hmb ↦ ?_⟩, fun ⟨hma, hmb⟩ ↦ ?_⟩
    · rw [← hu, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hma
      exact hma u.isUnit
    · rw [← hv, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmb
      exact hmb v.isUnit
    · have hu1 : IsUnit (a - c) := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hma
      have hu2 : IsUnit (b - c) := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hmb
      exact ⟨⟨fun h ↦ hu1.ne_zero (sub_eq_zero.mpr h), hu1.unit, rfl⟩,
        ⟨fun h ↦ hu2.ne_zero (sub_eq_zero.mpr h), hu2.unit, rfl⟩⟩
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, Finset.card_union_of_disjoint hdisj, hcardA, hcardB, two_mul]

/-- On a finite indexed product `R = ∏ i, R i` of finite commutative local rings, two adjacent
vertices `a, b` in `unitaryCayleyGraph R` have `∏ i, (|R i| - 2 * |𝔪_i|)` common neighbors. -/
theorem card_commonNeighbors_unitaryCayleyGraph_pi_local {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, IsLocalRing (R i)]
    {a b : ∀ i, R i} (hab : (unitaryCayleyGraph (∀ i, R i)).Adj a b) :
    let _ : Fintype (∀ i, R i) := Fintype.ofFinite (∀ i, R i)
    let _ := Classical.decRel (unitaryCayleyGraph (∀ i, R i)).Adj
    (Finset.univ.filter fun c : ∀ i, R i ↦
      (unitaryCayleyGraph (∀ i, R i)).Adj a c ∧
        (unitaryCayleyGraph (∀ i, R i)).Adj b c).card =
      ∏ i : ι, (Nat.card (R i) - 2 * Nat.card (IsLocalRing.maximalIdeal (R i))) := by
  classical
  dsimp only
  let _ : Fintype (∀ i, R i) := Fintype.ofFinite (∀ i, R i)
  let _ : ∀ i, Fintype (R i) := fun _ ↦ Fintype.ofFinite _
  let _ := Classical.decRel (unitaryCayleyGraph (∀ i, R i)).Adj
  let _ : ∀ i, DecidableRel (unitaryCayleyGraph (R i)).Adj := fun _ ↦ Classical.decRel _
  have hab_i : ∀ i : ι, (unitaryCayleyGraph (R i)).Adj (a i) (b i) := by
    intro i
    rcases ((unitaryCayleyGraph_adj _ _).mp hab).2 with ⟨u, hu⟩
    have hui : (MulEquiv.piUnits u i : R i) = a i - b i := congrFun hu i
    exact (unitaryCayleyGraph_adj _ _).mpr
      ⟨fun h ↦ (MulEquiv.piUnits u i).ne_zero (hui.trans (sub_eq_zero.mpr h)),
        MulEquiv.piUnits u i, hui⟩
  let S : ∀ i : ι, Finset (R i) := fun i ↦
    Finset.univ.filter fun x : R i ↦
      (unitaryCayleyGraph (R i)).Adj (a i) x ∧ (unitaryCayleyGraph (R i)).Adj (b i) x
  have hpi : (Finset.univ.filter fun c : ∀ i, R i ↦
      (unitaryCayleyGraph (∀ i, R i)).Adj a c ∧
        (unitaryCayleyGraph (∀ i, R i)).Adj b c) = Fintype.piFinset S := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S,
      unitaryCayleyGraph_adj]
    refine ⟨fun ⟨⟨_, u, hu⟩, ⟨_, v, hv⟩⟩ i ↦ ?_, fun hi ↦ ?_⟩
    · have hui : (MulEquiv.piUnits u i : R i) = a i - c i := congrFun hu i
      have hvi : (MulEquiv.piUnits v i : R i) = b i - c i := congrFun hv i
      exact ⟨⟨fun h ↦ (MulEquiv.piUnits u i).ne_zero (hui.trans (sub_eq_zero.mpr h)),
        MulEquiv.piUnits u i, hui⟩,
        ⟨fun h ↦ (MulEquiv.piUnits v i).ne_zero (hvi.trans (sub_eq_zero.mpr h)),
          MulEquiv.piUnits v i, hvi⟩⟩
    · have hne : a ≠ b := ((unitaryCayleyGraph_adj _ _).mp hab).1
      have : Nontrivial (∀ i, R i) := ⟨⟨a, b, hne⟩⟩
      let u : (∀ i, R i)ˣ := (MulEquiv.piUnits).symm fun i ↦ (hi i).1.2.choose
      let v : (∀ i, R i)ˣ := (MulEquiv.piUnits).symm fun i ↦ (hi i).2.2.choose
      have hu : (u : ∀ i, R i) = a - c := funext fun i ↦ (hi i).1.2.choose_spec
      have hv : (v : ∀ i, R i) = b - c := funext fun i ↦ (hi i).2.2.choose_spec
      exact ⟨⟨fun h ↦ u.ne_zero (hu.trans (sub_eq_zero.mpr h)), u, hu⟩,
        ⟨fun h ↦ v.ne_zero (hv.trans (sub_eq_zero.mpr h)), v, hv⟩⟩
  rw [hpi, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact card_commonNeighbors_unitaryCayleyGraph_of_isLocalRing (R i) (hab_i i)

/-- **Graph-theoretic third moment formula (Section 2.3 Proposition)**:
for a finite product `R = ∏ i, R i` of finite commutative local Frobenius rings with residue field
orders `f_i = |IsLocalRing.ResidueField (R i)|`,
`M_3(R) = |R|^3 * ∏ i, (1 - 1 / f_i) * (1 - 2 / f_i)`. -/
theorem ramanujanMoment_three_via_cayleyGraph {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, IsLocalRing (R i)]
    (hFrob : ∀ i, IsFrobeniusRing (R i)) :
    (ramanujanMoment (∀ i, R i) 3 : ℚ) =
      (Nat.card (∀ i, R i) : ℚ) ^ 3 *
        ∏ i : ι,
          (1 - 1 / (Nat.card (IsLocalRing.ResidueField (R i)) : ℚ)) *
            (1 - 2 / (Nat.card (IsLocalRing.ResidueField (R i)) : ℚ)) := by
  classical
  by_cases hι : IsEmpty ι
  · have : Subsingleton (∀ i, R i) := inferInstance
    let _ : Fintype (∀ i, R i) := Fintype.ofFinite (∀ i, R i)
    have hcard1 : Nat.card (∀ i, R i) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    rw [ramanujanMoment_def, Finset.univ_unique, Finset.sum_singleton,
      Subsingleton.elim default (0 : ∀ i, R i), ringRamanujanSum_zero,
      ringTotient_def, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
      Finset.univ_eq_empty, Finset.prod_empty, hcard1]
    norm_num
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    have : Nontrivial (∀ i, R i) :=
      ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h i₀)⟩⟩
    let _ : Fintype (∀ i, R i) := Fintype.ofFinite (∀ i, R i)
    let _ := Classical.decRel (unitaryCayleyGraph (∀ i, R i)).Adj
    have hFrobAll : IsFrobeniusRing (∀ i, R i) := isFrobeniusRing_pi_iff.mpr hFrob
    have hwalk := ramanujanMoment_three_eq_sum_commonNeighbors (∀ i, R i) hFrobAll
    dsimp only at hwalk
    have hinner : ∀ a : ∀ i, R i,
        ∑ b ∈ (unitaryCayleyGraph (∀ i, R i)).neighborFinset a,
          ((Finset.univ.filter fun c : ∀ i, R i ↦
            (unitaryCayleyGraph (∀ i, R i)).Adj a c ∧
              (unitaryCayleyGraph (∀ i, R i)).Adj b c).card : ℤ) =
          (ringTotient (∀ i, R i) : ℤ) *
            ∏ i : ι,
              ((Nat.card (R i) - 2 * Nat.card (IsLocalRing.maximalIdeal (R i)) : ℕ) : ℤ) := by
      intro a
      have hconst : ∀ b ∈ (unitaryCayleyGraph (∀ i, R i)).neighborFinset a,
          ((Finset.univ.filter fun c : ∀ i, R i ↦
            (unitaryCayleyGraph (∀ i, R i)).Adj a c ∧
              (unitaryCayleyGraph (∀ i, R i)).Adj b c).card : ℤ) =
            ∏ i : ι,
              ((Nat.card (R i) - 2 * Nat.card (IsLocalRing.maximalIdeal (R i)) : ℕ) : ℤ) := by
        intro b hb
        have hab : (unitaryCayleyGraph (∀ i, R i)).Adj a b :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp hb
        rw [card_commonNeighbors_unitaryCayleyGraph_pi_local R hab, Nat.cast_prod]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        unitaryCayleyGraph_degree_eq_ringTotient, nsmul_eq_mul]
    rw [hwalk]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    push_cast
    rw [ringTotient_pi, Nat.cast_prod, Nat.card_pi, Nat.cast_prod]
    have hpow3 : (∏ i : ι, (Nat.card (R i) : ℚ)) ^ 3 =
        ((∏ i : ι, (Nat.card (R i) : ℚ)) * (∏ i : ι, (Nat.card (R i) : ℚ))) *
          (∏ i : ι, (Nat.card (R i) : ℚ)) := by ring
    rw [hpow3]
    simp only [← Finset.prod_mul_distrib]
    congr 1
    funext i
    have : Finite (IsLocalRing.ResidueField (R i)) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have hf_pos : 1 ≤ Nat.card (IsLocalRing.ResidueField (R i)) := Nat.card_pos
    have hf_ne : (Nat.card (IsLocalRing.ResidueField (R i)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have hR_eq : Nat.card (IsLocalRing.ResidueField (R i)) *
        Nat.card (IsLocalRing.maximalIdeal (R i)) = Nat.card (R i) := by
      have hidx := AddSubgroup.index_mul_card (IsLocalRing.maximalIdeal (R i)).toAddSubgroup
      have heq : (IsLocalRing.maximalIdeal (R i)).toAddSubgroup.index =
          Nat.card (IsLocalRing.ResidueField (R i)) := AddSubgroup.index_eq_card _
      rw [← hidx, heq]
      rfl
    have h2m_le : 2 * Nat.card (IsLocalRing.maximalIdeal (R i)) ≤ Nat.card (R i) := by
      have hf2 : 2 ≤ Nat.card (IsLocalRing.ResidueField (R i)) := by
        let _ : Fintype (IsLocalRing.ResidueField (R i)) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card
      nlinarith
    have htot_ℚ : (ringTotient (R i) : ℚ) =
        (Nat.card (R i) : ℚ) * (1 - 1 / (Nat.card (IsLocalRing.ResidueField (R i)) : ℚ)) := by
      have h1 := congrArg (Nat.cast (R := ℚ)) (ringTotient_mul_card_residueField (R i))
      push_cast [hf_pos] at h1
      field_simp [hf_ne] at h1 ⊢
      linear_combination h1
    have hm_ℚ : (Nat.card (IsLocalRing.maximalIdeal (R i)) : ℚ) =
        (Nat.card (R i) : ℚ) / (Nat.card (IsLocalRing.ResidueField (R i)) : ℚ) := by
      have h1 := congrArg (Nat.cast (R := ℚ)) hR_eq
      push_cast at h1
      field_simp [hf_ne]
      linear_combination h1
    rw [Nat.cast_sub h2m_le, Nat.cast_mul, Nat.cast_ofNat, htot_ℚ, hm_ℚ]
    ring

end ThirdMomentGraph

end Papers.arxiv_2609_30407
