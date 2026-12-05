module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis
   N. G, Batkam Mbatchou V. Jacky III, "Descending Chain Conditions on Leibniz Algebras",
   arXiv:2605.29865, https://arxiv.org/abs/2605.29865. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_29865/README.md.
-/

public import Papers.arxiv_2605_29865.Defs

/-!
# Two-Step Subideals, Solvable Radicals, and Socle Decomposition (Section 5)

Formalization of the Section 5 Lie specialization of Definition 5.1, Proposition 5.2,
Remark 5.3(1)–(2), and Definition 5.4 / Proposition 5.5 socle results (`atom_ideal_dichotomy`,
`mem_leibnizKernel_ideal_iff_compl_invariant`, `leibnizSocle_eq_top_iff`,
`isSimple_iff_isSimpleLeibniz_of_compl_semisimple`) of Tcheka, Biyogmam, Bogmis, and Mbatchou,
*Descending Chain Conditions on Leibniz Algebras* (`arXiv:2605.29865`), under standard Lean
axioms. The non-Lie split semisimple witness `Sl2SemiDirectQ2` lives in `SocleWitness.lean`.
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

universe u v w

section Definition51Lie

/-- **Definition 5.1 (Lie specialization)**: Over any commutative ring `R`, a Lie algebra `L` is
semisimple (as a left Leibniz algebra) if and only if it contains no nonzero solvable two-sided
ideal. -/
theorem isSemisimple_lie_iff
    {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsSemisimple R L ↔ ∀ I : LeftLeibnizIdeal R L, IsSolvable R I → I = ⊥ := by
  have hker : leibnizKernelIdeal R L = ⊥ :=
    LeftLeibnizIdeal.toSubmodule_injective (leibnizKernel_eq_bot_of_lieAlgebra R L)
  rw [isSemisimple_def, hker, solvableRadical_def]
  constructor
  · intro h I hI
    exact le_bot_iff.mp (h ▸ le_sSup hI)
  · intro h
    exact le_antisymm (sSup_le fun I hI => le_of_eq (h I hI)) bot_le

private theorem derivedSeries_toSubmodule_eq_lie
    {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] (k : ℕ) :
    (LeftLeibnizAlgebra.derivedSeries R L k).toSubmodule =
      (LieAlgebra.derivedSeries R L k).toSubmodule := by
  induction k with
  | zero =>
    rw [LeftLeibnizAlgebra.derivedSeries_zero, top_toSubmodule,
      LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
    rfl
  | succ k ih =>
    rw [LeftLeibnizAlgebra.derivedSeries_succ, idealBracket_self_toSubmodule,
      bracketSubmodule_def, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def, LieSubmodule.lieIdeal_oper_eq_linear_span']
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hu' : u ∈ LieAlgebra.derivedSeries R L k := by
        rw [← LieSubmodule.mem_toSubmodule, ← ih]; exact hu
      have hv' : v ∈ LieAlgebra.derivedSeries R L k := by
        rw [← LieSubmodule.mem_toSubmodule, ← ih]; exact hv
      exact ⟨u, hu', v, hv', rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hu' : u ∈ LeftLeibnizAlgebra.derivedSeries R L k := by
        rw [← mem_toSubmodule, ih]; exact hu
      have hv' : v ∈ LeftLeibnizAlgebra.derivedSeries R L k := by
        rw [← mem_toSubmodule, ih]; exact hv
      exact ⟨u, hu', v, hv', rfl⟩

private theorem isSolvable_lieIdeal_iff
    {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] (I : LieIdeal R L) :
    IsSolvable R I.toLeftLeibnizIdeal ↔ LieAlgebra.IsSolvable I := by
  let e : LeibnizEquiv R ↥I.toLeftLeibnizIdeal ↥I :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun _ _ => rfl }
  have he : Function.Surjective e.toLeibnizHom := e.surjective
  have hes : Function.Surjective e.symm.toLeibnizHom := e.symm.surjective
  have hleib : IsSolvable R ↥I.toLeftLeibnizIdeal ↔ IsSolvable R ↥I :=
    ⟨fun h => isSolvable_of_surjective he h, fun h => isSolvable_of_surjective hes h⟩
  rw [hleib, isSolvable_def, LieAlgebra.isSolvable_iff R I]
  refine exists_congr fun k => ?_
  rw [← toSubmodule_inj, bot_toSubmodule, derivedSeries_toSubmodule_eq_lie k,
    ← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule]

/-- **Definition 5.1 (`LieIdeal` specialization)**: Over any commutative ring `R`, a Lie algebra
`L` is semisimple if and only if it contains no nonzero solvable `LieIdeal`. -/
theorem isSemisimple_lieIdeal_iff
    {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsSemisimple R L ↔ ∀ I : LieIdeal R L, LieAlgebra.IsSolvable I → I = ⊥ := by
  rw [isSemisimple_lie_iff]
  constructor
  · intro h I hI
    have hbot : I.toLeftLeibnizIdeal = ⊥ := h _ ((isSolvable_lieIdeal_iff I).mpr hI)
    ext x
    change x ∈ I.toLeftLeibnizIdeal ↔ x ∈ (⊥ : LieIdeal R L)
    rw [hbot, mem_bot, LieSubmodule.mem_bot]
  · intro h I hI
    have hbot : I.toLieIdeal = ⊥ := h I.toLieIdeal ((isSolvable_lieIdeal_iff I.toLieIdeal).mp
      (by rwa [LeftLeibnizIdeal.toLeftLeibnizIdeal_toLieIdeal]))
    ext x
    change x ∈ I.toLieIdeal ↔ x ∈ (⊥ : LeftLeibnizIdeal R L)
    rw [hbot, LieSubmodule.mem_bot, mem_bot]

end Definition51Lie

section FiniteDimHelpers

private theorem exists_not_mem_span_finset
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (hnot : ¬ FiniteDimensional K M) (s : Finset M) :
    ∃ w : M, w ∉ Submodule.span K (s : Set M) := by
  by_contra hall
  push Not at hall
  have htop : Submodule.span K (s : Set M) = ⊤ := eq_top_iff.mpr fun x _ => hall x
  have : FiniteDimensional K (Submodule.span K (s : Set M)) :=
    FiniteDimensional.span_of_finite K s.finite_toSet
  exact hnot (LinearEquiv.finiteDimensional (LinearEquiv.ofTop _ htop))

private noncomputable def infiniteSpanSeq
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (hnot : ¬ FiniteDimensional K M) : ℕ → M := by
  classical
  exact WellFounded.fix Nat.lt_wfRel.wf fun n prev =>
    Classical.choose (exists_not_mem_span_finset hnot
      ((Finset.range n).attach.image fun i => prev i.1 (Finset.mem_range.mp i.2)))

private theorem infiniteSpanSeq_not_mem
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (hnot : ¬ FiniteDimensional K M) (n : ℕ) :
    infiniteSpanSeq hnot n ∉
      Submodule.span K (Set.range fun i : Fin n => infiniteSpanSeq hnot i.1) := by
  classical
  have hunfold : infiniteSpanSeq hnot n =
      Classical.choose (exists_not_mem_span_finset hnot
        ((Finset.range n).attach.image fun i => infiniteSpanSeq hnot i.1)) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _ n
  have hset :
      (((Finset.range n).attach.image fun i => infiniteSpanSeq hnot i.1 : Finset M) : Set M) =
      Set.range fun i : Fin n => infiniteSpanSeq hnot i.1 := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_range, Set.mem_range, Fin.exists_iff]
  rw [hunfold, ← hset]
  exact Classical.choose_spec (exists_not_mem_span_finset hnot _)

private theorem finiteDimensional_of_wellFoundedGT_submodule
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (hwf : WellFoundedGT (Submodule K M)) : FiniteDimensional K M := by
  by_contra hnot
  let e := infiniteSpanSeq hnot
  let f : ℕ → Submodule K M := fun n =>
    Submodule.span K (Set.range fun i : Fin n => e i.1)
  have hlt : ∀ n : ℕ, f n < f (n + 1) := by
    intro n
    refine lt_of_le_of_ne (Submodule.span_mono ?_) fun heq => ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, rfl⟩
    · have hmem : e n ∈ f n :=
        heq ▸ Submodule.subset_span ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
      exact infiniteSpanSeq_not_mem hnot n hmem
  exact (RelEmbedding.natGT (r := fun a b : Submodule K M => b < a) f hlt).not_wellFounded
    hwf

private theorem finiteDimensional_of_wellFoundedLT_submodule
    {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
    (hwf : WellFoundedLT (Submodule K M)) : FiniteDimensional K M := by
  classical
  by_contra hnot
  let e := infiniteSpanSeq hnot
  let g : ℕ → Submodule K M := fun n => Submodule.span K (Set.range fun k : ℕ => e (n + k))
  have hlt : ∀ n : ℕ, g (n + 1) < g n := by
    intro n
    refine lt_of_le_of_ne (Submodule.span_le.mpr ?_) fun heq => ?_
    · rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k + 1, by ring_nf⟩
    · have hmem : e n ∈ g (n + 1) := heq ▸ Submodule.subset_span ⟨0, by simp⟩
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc_ne : c.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h0 : e n = 0 := by rw [← hc, Finsupp.sum, hemp, Finset.sum_empty]
        exact infiniteSpanSeq_not_mem hnot n (show e n ∈ _ from h0 ▸ zero_mem _)
      let k : ℕ := c.support.max' hc_ne
      have hk_mem : k ∈ c.support := Finset.max'_mem c.support hc_ne
      have hck : c k ≠ 0 := Finsupp.mem_support_iff.mp hk_mem
      have hsum_split :
          e n = c k • e (n + 1 + k) + ∑ j ∈ c.support.erase k, c j • e (n + 1 + j) := by
        rw [← hc, Finsupp.sum, ← Finset.add_sum_erase c.support _ hk_mem]
      have hek :
          e (n + 1 + k) =
            (c k)⁻¹ • (e n - ∑ j ∈ c.support.erase k, c j • e (n + 1 + j)) := by
        have h1 : c k • e (n + 1 + k) = e n - ∑ j ∈ c.support.erase k, c j • e (n + 1 + j) :=
          eq_sub_of_add_eq hsum_split.symm
        rw [← h1, inv_smul_smul₀ hck]
      let W := Submodule.span K (Set.range fun i : Fin (n + 1 + k) => e i.1)
      have henW : e n ∈ W := Submodule.subset_span ⟨⟨n, by omega⟩, rfl⟩
      have hrestW : (∑ j ∈ c.support.erase k, c j • e (n + 1 + j)) ∈ W := by
        refine Submodule.sum_mem W fun j hj => ?_
        have hj_le : j ≤ k := Finset.le_max' c.support j (Finset.mem_of_mem_erase hj)
        have hj_ne : j ≠ k := (Finset.mem_erase.mp hj).1
        exact W.smul_mem (c j) (Submodule.subset_span ⟨⟨n + 1 + j, by omega⟩, rfl⟩)
      exact infiniteSpanSeq_not_mem hnot (n + 1 + k)
        (show e (n + 1 + k) ∈ W from hek ▸ W.smul_mem (c k)⁻¹ (W.sub_mem henW hrestW))
  exact (RelEmbedding.natGT g hlt).not_wellFounded hwf

private theorem finiteDimensional_of_quotient_and_ideal
    {K : Type u} {L : Type v} [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
    (A I : LeftLeibnizIdeal K L) (hAI : A ≤ I)
    (hfinA : FiniteDimensional K A)
    (hfinQ : FiniteDimensional K (I.map A.mkQ)) :
    FiniteDimensional K I := by
  let I' := I.map A.mkQ
  let f : I.toSubmodule →ₗ[K] I'.toSubmodule :=
    { toFun := fun x => ⟨A.mkQ x.1, mem_map A.mkQ x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, hq⟩
    rcases (mem_map_of_surjective A.mkQ_surjective).mp hq with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let eker : LinearMap.ker f ≃ₗ[K] A.toSubmodule :=
    { toFun := fun x => ⟨x.1.1, (A.mkQ_eq_zero_iff).mp (congrArg Subtype.val x.2)⟩
      invFun := fun a => ⟨⟨a.1, hAI a.2⟩, Subtype.ext ((A.mkQ_eq_zero_iff).mpr a.2)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have : FiniteDimensional K (LinearMap.ker f) := LinearEquiv.finiteDimensional eker.symm
  have : FiniteDimensional K (I.toSubmodule ⧸ LinearMap.ker f) :=
    LinearEquiv.finiteDimensional (LinearMap.quotKerEquivOfSurjective f hf_surj).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

end FiniteDimHelpers

section Proposition52

private def submoduleInAbelianIdeal
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (A : LeftLeibnizIdeal R L) (hAb : IsAbelian R A) (W : Submodule R A) :
    LeftLeibnizSubalgebra R L where
  toSubmodule := W.map A.toSubmodule.subtype
  lie_mem' := by
    rintro _ _ ⟨a, _, rfl⟩ ⟨b, _, rfl⟩
    have h0 := (isAbelian_iff_bracket_eq_zero.mp hAb)
      (⟨a.1, a.2⟩ : A) ⟨b.1, b.2⟩
    change ⁅(a : L), (b : L)⁆ ∈ W.map A.toSubmodule.subtype
    rw [show ⁅(a : L), (b : L)⁆ = 0 from congrArg Subtype.val h0]
    exact zero_mem _

private theorem submoduleInAbelianIdeal_twoStep
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (A : LeftLeibnizIdeal R L) (hAb : IsAbelian R A) (W : Submodule R A) :
    IsTwoStepSubideal R L (submoduleInAbelianIdeal A hAb W) := by
  rw [isTwoStepSubideal_def]
  refine ⟨A, by rintro _ ⟨a, _, rfl⟩; exact a.2, ?_⟩
  rintro x hx _ ⟨b, _, rfl⟩
  let x' : A := ⟨x, hx⟩
  let b' : A := ⟨b.1, b.2⟩
  have h1 := (isAbelian_iff_bracket_eq_zero.mp hAb) x' b'
  have h2 := (isAbelian_iff_bracket_eq_zero.mp hAb) b' x'
  change ⁅x, (b : L)⁆ ∈ submoduleInAbelianIdeal A hAb W ∧
    ⁅(b : L), x⁆ ∈ submoduleInAbelianIdeal A hAb W
  exact ⟨by rw [show ⁅x, (b : L)⁆ = 0 from congrArg Subtype.val h1]; exact zero_mem _,
    by rw [show ⁅(b : L), x⁆ = 0 from congrArg Subtype.val h2]; exact zero_mem _⟩

private def submoduleToTwoStepOrderEmbedding
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (A : LeftLeibnizIdeal R L) (hAb : IsAbelian R A) :
    Submodule R A ↪o {H : LeftLeibnizSubalgebra R L // IsTwoStepSubideal R L H} where
  toFun W := ⟨submoduleInAbelianIdeal A hAb W, submoduleInAbelianIdeal_twoStep A hAb W⟩
  inj' _ _ h := Submodule.map_injective_of_injective A.toSubmodule.subtype_injective
    (congrArg LeftLeibnizSubalgebra.toSubmodule (congrArg Subtype.val h))
  map_rel_iff' := Submodule.map_le_map_iff_of_injective A.toSubmodule.subtype_injective _ _

private theorem comap_isTwoStepSubideal
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (Q : LeftLeibnizIdeal R L) (H' : LeftLeibnizSubalgebra R (L ⧸ Q))
    (hH' : IsTwoStepSubideal R (L ⧸ Q) H') :
    IsTwoStepSubideal R L (H'.comap Q.mkQ) := by
  rw [isTwoStepSubideal_def] at hH' ⊢
  rcases hH' with ⟨K', hHK', hK'⟩
  refine ⟨K'.comap Q.mkQ, fun _ hx => hHK' hx, fun x hx y hy => ?_⟩
  change Q.mkQ ⁅x, y⁆ ∈ H' ∧ Q.mkQ ⁅y, x⁆ ∈ H'
  rw [Q.mkQ.map_lie, Q.mkQ.map_lie]
  exact hK' (Q.mkQ x) hx (Q.mkQ y) hy

private def comapTwoStepOrderEmbedding
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (Q : LeftLeibnizIdeal R L) :
    {H' : LeftLeibnizSubalgebra R (L ⧸ Q) //
      IsTwoStepSubideal R (L ⧸ Q) H'} ↪o
    {H : LeftLeibnizSubalgebra R L // IsTwoStepSubideal R L H} where
  toFun H' := ⟨H'.1.comap Q.mkQ, comap_isTwoStepSubideal Q H'.1 H'.2⟩
  inj' _ _ h := by
    ext q; rcases Q.mkQ_surjective q with ⟨x, rfl⟩
    exact SetLike.ext_iff.mp (congrArg Subtype.val h) x
  map_rel_iff' := ⟨fun h q hq => by rcases Q.mkQ_surjective q with ⟨x, rfl⟩; exact h hq,
    fun h _ hx => h hx⟩

private theorem hasTwoStepCC_quotient
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hcc : HasAccTwoStepSubideals R L ∨ HasDccTwoStepSubideals R L) (Q : LeftLeibnizIdeal R L) :
    HasAccTwoStepSubideals R (L ⧸ Q) ∨ HasDccTwoStepSubideals R (L ⧸ Q) := by
  rcases hcc with hacc | hdcc
  · left; rw [hasAccTwoStepSubideals_def] at hacc ⊢
    exact RelEmbedding.wellFounded (comapTwoStepOrderEmbedding Q).dual.ltEmbedding hacc
  · right; rw [hasDccTwoStepSubideals_def] at hdcc ⊢
    exact RelEmbedding.wellFounded (comapTwoStepOrderEmbedding Q).ltEmbedding hdcc

private theorem finiteDimensional_of_isAbelian_of_twoStepCC
    {K : Type u} {L : Type v} [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
    (hcc : HasAccTwoStepSubideals K L ∨ HasDccTwoStepSubideals K L)
    (A : LeftLeibnizIdeal K L) (hAb : IsAbelian K A) : FiniteDimensional K A := by
  rcases hcc with hacc | hdcc
  · rw [hasAccTwoStepSubideals_def] at hacc
    exact finiteDimensional_of_wellFoundedGT_submodule
      (RelEmbedding.wellFounded (submoduleToTwoStepOrderEmbedding A hAb).dual.ltEmbedding hacc)
  · rw [hasDccTwoStepSubideals_def] at hdcc
    exact finiteDimensional_of_wellFoundedLT_submodule
      (RelEmbedding.wellFounded (submoduleToTwoStepOrderEmbedding A hAb).ltEmbedding hdcc)

/-- **Proposition 5.2**: Over a field `K`, if a left Leibniz algebra `L` satisfies ACC or DCC on
2-step subideals, then every solvable two-sided ideal `I` of `L` is finite-dimensional. -/
theorem finiteDimensional_of_isSolvable_of_twoStepCC
    {K : Type u} {L : Type v} [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
    (hcc : HasAccTwoStepSubideals K L ∨ HasDccTwoStepSubideals K L)
    (I : LeftLeibnizIdeal K L) (hsol : IsSolvable K I) :
    FiniteDimensional K I := by
  rcases LeftLeibnizAlgebra.isSolvable_def.mp hsol with ⟨s, hs⟩
  clear hsol
  induction s generalizing L I with
  | zero =>
    rw [LeftLeibnizAlgebra.derivedSeries_zero] at hs
    have : Subsingleton I := ⟨fun x y => by
      have hx : x ∈ (⊥ : LeftLeibnizIdeal K I) := hs ▸ trivial
      have hy : y ∈ (⊥ : LeftLeibnizIdeal K I) := hs ▸ trivial
      rw [LeftLeibnizIdeal.mem_bot] at hx hy; rw [hx, hy]⟩
    have : Finite I := Finite.of_subsingleton
    exact Module.Finite.of_finite
  | succ s ih =>
    let A : LeftLeibnizIdeal K L := idealDerivedSeries I s
    have hAb : IsAbelian K A := by
      rw [isAbelian_iff_bracket_eq_zero]
      intro x y
      obtain ⟨hxI, hx'⟩ := (mem_idealDerivedSeries_iff I s x.1).mp x.2
      obtain ⟨hyI, hy'⟩ := (mem_idealDerivedSeries_iff I s y.1).mp y.2
      have hbr : ⁅(⟨x.1, hxI⟩ : I), (⟨y.1, hyI⟩ : I)⁆ ∈
          LeftLeibnizAlgebra.derivedSeries K I (s + 1) := by
        rw [LeftLeibnizAlgebra.derivedSeries_succ]; exact lie_mem_idealBracket hx' hy'
      rw [hs, LeftLeibnizIdeal.mem_bot] at hbr
      exact Subtype.ext (congrArg (fun z : I => (z : L)) hbr)
    let I' : LeftLeibnizIdeal K (L ⧸ A) := I.map A.mkQ
    let φ : LeibnizHom K I I' :=
      { toFun := fun x => ⟨A.mkQ x.1, mem_map A.mkQ x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        map_lie' := fun _ _ => Subtype.ext (A.mkQ.map_lie _ _) }
    have hφ : Function.Surjective φ := by
      rintro ⟨_, hq⟩
      rcases (mem_map_of_surjective A.mkQ_surjective).mp hq with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hs' : LeftLeibnizAlgebra.derivedSeries K I' s = ⊥ := by
      rw [← map_derivedSeries_of_surjective hφ s, eq_bot_iff]
      intro y hy
      rcases (mem_map_of_surjective hφ).mp hy with ⟨x, hx, rfl⟩
      have hxA : x.1 ∈ A := (mem_idealDerivedSeries_iff I s x.1).mpr ⟨x.2, hx⟩
      rw [LeftLeibnizIdeal.mem_bot]
      exact Subtype.ext ((A.mkQ_eq_zero_iff).mpr hxA)
    exact finiteDimensional_of_quotient_and_ideal A I (idealDerivedSeries_le_self I s)
      (finiteDimensional_of_isAbelian_of_twoStepCC hcc A hAb)
      (ih (hasTwoStepCC_quotient hcc A) I' hs')

/-- **Proposition 5.2 (finitely generated corollary)**: Over a field `K`, if `L` satisfies ACC
or DCC on 2-step subideals, then every solvable two-sided ideal `I` of `L` is finitely
generated as a `K`-submodule. -/
theorem fg_of_isSolvable_of_twoStepCC
    {K : Type u} {L : Type v} [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
    (hcc : HasAccTwoStepSubideals K L ∨ HasDccTwoStepSubideals K L)
    (I : LeftLeibnizIdeal K L) (hsol : IsSolvable K I) :
    I.toSubmodule.FG :=
  Module.Finite.iff_fg.mp (finiteDimensional_of_isSolvable_of_twoStepCC hcc I hsol)

end Proposition52

section Remark53

private theorem isSolvable_bot_ideal
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    IsSolvable R (⊥ : LeftLeibnizIdeal R L) := by
  rw [LeftLeibnizAlgebra.isSolvable_def]
  refine ⟨0, eq_bot_iff.mpr fun x _ => ?_⟩
  rw [LeftLeibnizIdeal.mem_bot]
  exact Subtype.ext ((LeftLeibnizIdeal.mem_bot).mp x.2)

private theorem isSolvable_comap_of_isSolvable_of_isSolvable_quotient
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (Q : LeftLeibnizIdeal R L) (hQ : IsSolvable R Q)
    (J : LeftLeibnizIdeal R (L ⧸ Q)) (hJ : IsSolvable R J) :
    IsSolvable R (J.comap Q.mkQ) := by
  let I := J.comap Q.mkQ
  have hQI : Q ≤ I := fun x hx => by
    change Q.mkQ x ∈ J; rw [(Q.mkQ_eq_zero_iff).mpr hx]; exact zero_mem J
  let K : LeftLeibnizIdeal R ↥I :=
    { toSubmodule := Submodule.comap I.incl.toLinearMap Q.toSubmodule
      lie_mem_left' := fun hx => Q.lie_mem_left hx
      lie_mem_right' := fun hy => Q.lie_mem_right hy }
  have hK : IsSolvable R ↥K := by
    let ψ : LeibnizHom R ↥K ↥Q :=
      { toFun := fun x => ⟨x.1.1, x.2⟩, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl, map_lie' := fun _ _ => rfl }
    have hψ : Function.Surjective ψ := fun x => ⟨⟨⟨x.1, hQI x.2⟩, x.2⟩, Subtype.ext rfl⟩
    rcases LeftLeibnizAlgebra.isSolvable_def.mp hQ with ⟨k, hk⟩
    rw [LeftLeibnizAlgebra.isSolvable_def]
    refine ⟨k, eq_bot_iff.mpr fun x hx => ?_⟩
    have hmem : ψ x ∈ LeftLeibnizAlgebra.derivedSeries R ↥Q k := by
      rw [← map_derivedSeries_of_surjective hψ k]; exact mem_map ψ hx
    rw [hk, LeftLeibnizIdeal.mem_bot, Subtype.ext_iff] at hmem
    exact Subtype.ext (Subtype.ext hmem)
  let π : LeibnizHom R ↥I ↥J :=
    { toFun := fun x => ⟨Q.mkQ x.1, x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      map_lie' := fun _ _ => Subtype.ext (Q.mkQ.map_lie _ _) }
  have hker : K ≤ π.ker := fun _ hx => by
    rw [LeibnizHom.mem_ker]
    exact Subtype.ext ((Q.mkQ_eq_zero_iff).mpr hx)
  let πQ : LeibnizHom R (↥I ⧸ K) ↥J := K.liftQ π hker
  have hπQ : Function.Surjective πQ := by
    rintro ⟨q, hq⟩; rcases Q.mkQ_surjective q with ⟨x, rfl⟩; exact ⟨K.mkQ ⟨x, hq⟩, rfl⟩
  have hQ' : IsSolvable R (↥I ⧸ K) := by
    rcases LeftLeibnizAlgebra.isSolvable_def.mp hJ with ⟨m, hm⟩
    rw [LeftLeibnizAlgebra.isSolvable_def]
    refine ⟨m, eq_bot_iff.mpr fun z hz => ?_⟩
    have hmem : πQ z ∈ LeftLeibnizAlgebra.derivedSeries R ↥J m := by
      rw [← map_derivedSeries_of_surjective hπQ m]; exact mem_map πQ hz
    rw [hm, LeftLeibnizIdeal.mem_bot] at hmem
    rcases K.mkQ_surjective z with ⟨x, rfl⟩
    rw [LeftLeibnizIdeal.mem_bot, K.mkQ_eq_zero_iff]
    exact (Q.mkQ_eq_zero_iff).mp (congrArg Subtype.val hmem)
  exact isSolvable_of_ideal_and_quotient K hK hQ'

/-- **Remark 5.3(1) (quotient)**: If `L` is a semisimple left Leibniz algebra over `R`, then
`L ⧸ Leib(L)` has trivial Leibniz kernel and contains no nonzero solvable ideals. -/
theorem remark_5_3_one_quotient
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hss : IsSemisimple R L) :
    leibnizKernelIdeal R (L ⧸ leibnizKernelIdeal R L) = ⊥ ∧
      ∀ J : LeftLeibnizIdeal R (L ⧸ leibnizKernelIdeal R L), IsSolvable R J → J = ⊥ := by
  let Q := leibnizKernelIdeal R L
  refine ⟨?_, fun J hJ => ?_⟩
  · apply LeftLeibnizIdeal.toSubmodule_injective
    rw [leibnizKernelIdeal_toSubmodule, bot_toSubmodule, leibnizKernel_eq_bot_iff]
    intro q; rcases Q.mkQ_surjective q with ⟨x, rfl⟩
    rw [← Q.mkQ.map_lie, Q.mkQ_eq_zero_iff]
    exact lie_self_mem_leibnizKernel x
  · have hle_rad : J.comap Q.mkQ ≤ solvableRadical R L :=
      le_solvableRadical_of_isSolvable
        (isSolvable_comap_of_isSolvable_of_isSolvable_quotient Q
          isAbelian_leibnizKernelIdeal.isSolvable J hJ)
    rw [(isSemisimple_def R L).mp hss] at hle_rad
    ext q; rcases Q.mkQ_surjective q with ⟨x, rfl⟩
    simp only [LeftLeibnizIdeal.mem_bot]
    refine ⟨fun hx => ?_, fun hx => by
      have hxQ : x ∈ Q := by rw [Q.mkQ_eq_zero_iff] at hx; exact hx
      change Q.mkQ x ∈ J; rw [(Q.mkQ_eq_zero_iff).mpr hxQ]; exact zero_mem J⟩
    change Q.mkQ x ∈ J at hx
    exact (Q.mkQ_eq_zero_iff).mpr (hle_rad hx)

/-- **Remark 5.3(1) (quotient `IsSemisimple`)**: If `L` is a semisimple left Leibniz algebra
over `R`, then `L ⧸ Leib(L)` satisfies `IsSemisimple` unconditionally. -/
theorem remark_5_3_one_quotient_isSemisimple
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hss : IsSemisimple R L) :
    IsSemisimple R (L ⧸ leibnizKernelIdeal R L) := by
  obtain ⟨hker_bot, hno_sol⟩ := remark_5_3_one_quotient hss
  rw [isSemisimple_def, hker_bot, solvableRadical_def]
  exact le_antisymm (sSup_le fun J hJ => le_of_eq (hno_sol J hJ)) bot_le

/-- **Remark 5.3(1) (complement)**: If `L` is a semisimple left Leibniz algebra over `R` and
`A` is a subalgebra complementing `Leib(L)`, then `A` is a Lie algebra containing no nonzero
solvable ideals (hence semisimple). -/
theorem remark_5_3_one_compl
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hss : IsSemisimple R L) (A : LeftLeibnizSubalgebra R L)
    (hcompl : IsCompl A.toSubmodule (leibnizKernelIdeal R L).toSubmodule) :
    (∀ x : A, ⁅x, x⁆ = 0) ∧
      (∀ I : LeftLeibnizIdeal R A, IsSolvable R I → I = ⊥) := by
  let Q := leibnizKernelIdeal R L
  have hlie : ∀ x : A, ⁅x, x⁆ = 0 := fun x => Subtype.ext ((Submodule.mem_bot R).mp
    (hcompl.inf_eq_bot ▸ Submodule.mem_inf.mpr
      ⟨A.lie_mem x.2 x.2, lie_self_mem_leibnizKernel x.1⟩))
  let f : A →ₗ[R] L ⧸ Q := Q.mkQ.toLinearMap.comp A.incl.toLinearMap
  have hker : LinearMap.ker f = ⊥ := eq_bot_iff.mpr fun x hx => by
    rw [LinearMap.mem_ker] at hx
    change Q.mkQ x.1 = 0 at hx
    exact Subtype.ext ((Submodule.mem_bot R).mp
      (hcompl.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨x.2, (Q.mkQ_eq_zero_iff).mp hx⟩))
  have hrange : LinearMap.range f = ⊤ := eq_top_iff.mpr fun q _ => by
    rcases Q.mkQ_surjective q with ⟨x, rfl⟩
    have hx_sup : x ∈ A.toSubmodule ⊔ Q.toSubmodule := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx_sup with ⟨a, ha, k, hk, rfl⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    change Q.mkQ a = Q.mkQ (a + k)
    rw [map_add, (Q.mkQ_eq_zero_iff).mpr hk, add_zero]
  let e : LeibnizEquiv R A (L ⧸ Q) :=
    { LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
        with
      map_lie' := fun x y => by
        change f ⁅x, y⁆ = ⁅f x, f y⁆
        change Q.mkQ ⁅x.1, y.1⁆ = ⁅Q.mkQ x.1, Q.mkQ y.1⁆
        exact Q.mkQ.map_lie x.1 y.1 }
  obtain ⟨_, hno_sol⟩ := remark_5_3_one_quotient hss
  refine ⟨hlie, fun I hI => ?_⟩
  let I' : LeftLeibnizIdeal R (L ⧸ Q) := I.map e.toLeibnizHom
  let φ : LeibnizHom R I I' :=
    { toFun := fun x => ⟨e x.1, mem_map e.toLeibnizHom x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      map_lie' := fun _ _ => Subtype.ext (e.map_lie _ _) }
  have hφ : Function.Surjective φ := by
    rintro ⟨_, hq⟩
    rcases (mem_map_of_surjective e.surjective).mp hq with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hI'_bot : I' = ⊥ := hno_sol I' (isSolvable_of_surjective hφ hI)
  ext a; simp only [LeftLeibnizIdeal.mem_bot]
  refine ⟨fun ha => ?_, fun ha => ha ▸ zero_mem I⟩
  have hmem : e a ∈ I' := mem_map e.toLeibnizHom ha
  rw [hI'_bot, LeftLeibnizIdeal.mem_bot] at hmem
  exact e.injective (hmem.trans (map_zero e).symm)

/-- **Remark 5.3(1) (complement `IsSemisimple`)**: Any subalgebra `A` complementing `Leib(L)`
in a semisimple left Leibniz algebra `L` is itself semisimple. -/
theorem remark_5_3_one_compl_isSemisimple
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hss : IsSemisimple R L) (A : LeftLeibnizSubalgebra R L)
    (hcompl : IsCompl A.toSubmodule (leibnizKernelIdeal R L).toSubmodule) :
    IsSemisimple R A := by
  obtain ⟨hlie, hno_sol⟩ := remark_5_3_one_compl hss A hcompl
  have hker : leibnizKernelIdeal R A = ⊥ :=
    LeftLeibnizIdeal.toSubmodule_injective
      (by rw [leibnizKernelIdeal_toSubmodule, bot_toSubmodule, leibnizKernel_eq_bot_iff]
          exact hlie)
  rw [isSemisimple_def, hker, solvableRadical_def]
  exact le_antisymm (sSup_le fun I hI => le_of_eq (hno_sol I hI)) bot_le

private theorem exists_max_solvable_of_hasAccTwoStepSubideals
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hacc : HasAccTwoStepSubideals R L) :
    ∃ M : LeftLeibnizIdeal R L,
      IsSolvable R M ∧ ∀ I : LeftLeibnizIdeal R L, IsSolvable R I → I ≤ M := by
  let emb : LeftLeibnizIdeal R L ↪o
      {H : LeftLeibnizSubalgebra R L // IsTwoStepSubideal R L H} :=
    { toFun := fun I => ⟨I.toLeftLeibnizSubalgebra, (isTwoStepSubideal_def R L _).mpr
        ⟨⊤, fun _ _ => trivial, fun _ _ _ hy => ⟨I.lie_mem_right hy, I.lie_mem_left hy⟩⟩⟩
      inj' := fun _ _ h =>
        LeftLeibnizIdeal.ext fun x => SetLike.ext_iff.mp (congrArg Subtype.val h) x
      map_rel_iff' := Iff.rfl }
  have hwf : WellFoundedGT (LeftLeibnizIdeal R L) :=
    RelEmbedding.wellFounded emb.dual.ltEmbedding ((hasAccTwoStepSubideals_def R L).mp hacc)
  obtain ⟨M, hM, hmax⟩ := hwf.has_min {I : LeftLeibnizIdeal R L | IsSolvable R I}
    ⟨⊥, isSolvable_bot_ideal⟩
  refine ⟨M, hM, fun I hI => ?_⟩
  have heq : I ⊔ M = M := by
    by_contra hne'
    exact hmax (I ⊔ M) (isSolvable_sup hI hM) (lt_of_le_of_ne le_sup_right (Ne.symm hne'))
  exact heq ▸ le_sup_left

private theorem isArtinianLeibniz_ideal_of_hasDccTwoStepSubideals
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hdcc : HasDccTwoStepSubideals R L) (U : LeftLeibnizIdeal R L) :
    IsArtinianLeibniz R U := by
  let emb : LeftLeibnizIdeal R ↥U ↪o
      {H : LeftLeibnizSubalgebra R L // IsTwoStepSubideal R L H} :=
    { toFun := fun J =>
        ⟨{ toSubmodule := J.toSubmodule.map U.incl.toLinearMap
           lie_mem' := by
             rintro _ _ ⟨a, ha, rfl⟩ ⟨b, _, rfl⟩
             exact ⟨⁅a, b⁆, J.lie_mem_left ha, rfl⟩ },
         (isTwoStepSubideal_def R L _).mpr
           ⟨U, by rintro _ ⟨a, _, rfl⟩; exact a.2,
            by rintro x hx _ ⟨b, hb, rfl⟩
               exact ⟨⟨⁅(⟨x, hx⟩ : U), b⁆, J.lie_mem_right hb, rfl⟩,
                 ⟨⁅b, (⟨x, hx⟩ : U)⁆, J.lie_mem_left hb, rfl⟩⟩⟩⟩
      inj' := fun _ _ h => LeftLeibnizIdeal.toSubmodule_injective
        (Submodule.map_injective_of_injective U.incl_injective
          (congrArg LeftLeibnizSubalgebra.toSubmodule (congrArg Subtype.val h)))
      map_rel_iff' := Submodule.map_le_map_iff_of_injective U.incl_injective _ _ }
  rw [isArtinianLeibniz_def]
  exact RelEmbedding.wellFounded emb.ltEmbedding ((hasDccTwoStepSubideals_def R L).mp hdcc)

private theorem exists_max_solvable_of_hasDccTwoStepSubideals
    {K : Type u} {L : Type v} [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
    (hdcc : HasDccTwoStepSubideals K L) :
    ∃ M : LeftLeibnizIdeal K L,
      IsSolvable K M ∧ ∀ I : LeftLeibnizIdeal K L, IsSolvable K I → I ≤ M := by
  classical
  by_contra hno_max
  push Not at hno_max
  have hstep : ∀ I : LeftLeibnizIdeal K L, IsSolvable K I →
      ∃ I' : LeftLeibnizIdeal K L, IsSolvable K I' ∧ I < I' := by
    intro I hI
    rcases hno_max I hI with ⟨J, hJ, hnJI⟩
    exact ⟨I ⊔ J, isSolvable_sup hI hJ,
      lt_of_le_of_ne le_sup_left fun e => hnJI (e ▸ le_sup_right)⟩
  let P : Type _ := {I : LeftLeibnizIdeal K L // IsSolvable K I}
  let chain : ℕ → P := Nat.rec ⟨⊥, isSolvable_bot_ideal⟩ fun _ p =>
    ⟨Classical.choose (hstep p.1 p.2), (Classical.choose_spec (hstep p.1 p.2)).1⟩
  have hlt_chain : ∀ n : ℕ, (chain n).1 < (chain (n + 1)).1 := fun n =>
    (Classical.choose_spec (hstep (chain n).1 (chain n).2)).2
  have hmono_chain : Monotone (fun n => (chain n).1) :=
    monotone_nat_of_le_succ fun n => le_of_lt (hlt_chain n)
  have hfin_chain : ∀ n : ℕ, FiniteDimensional K (chain n).1 := fun n =>
    finiteDimensional_of_isSolvable_of_twoStepCC (Or.inr hdcc) (chain n).1 (chain n).2
  have hrank_ge : ∀ n : ℕ, n ≤ Module.finrank K (chain n).1.toSubmodule := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have : FiniteDimensional K (chain (n + 1)).1.toSubmodule := hfin_chain (n + 1)
      have := Submodule.finrank_lt_finrank_of_lt (hlt_chain n)
      omega
  let U : LeftLeibnizIdeal K L := ⨆ n : ℕ, (chain n).1
  have hArtU : IsArtinianLeibniz K ↥U := isArtinianLeibniz_ideal_of_hasDccTwoStepSubideals hdcc U
  let InU (n : ℕ) : LeftLeibnizIdeal K ↥U :=
    { toSubmodule := Submodule.comap U.incl.toLinearMap (chain n).1.toSubmodule
      lie_mem_left' := fun hx => (chain n).1.lie_mem_left hx
      lie_mem_right' := fun hy => (chain n).1.lie_mem_right hy }
  have hInU_eq : ∀ n : ℕ, (InU n).toSubmodule.map U.incl.toLinearMap =
      (chain n).1.toSubmodule := by
    intro n; ext x
    exact ⟨by rintro ⟨⟨_, _⟩, hy, rfl⟩; exact hy,
      fun hx => ⟨⟨x, (le_iSup (fun m => (chain m).1) n) hx⟩, hx, rfl⟩⟩
  have hfin_InU : ∀ n : ℕ, FiniteDimensional K (InU n).toSubmodule := by
    intro n; have : FiniteDimensional K (chain n).1.toSubmodule := hfin_chain n
    let e : (InU n).toSubmodule ≃ₗ[K] (chain n).1.toSubmodule :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, (le_iSup (fun m => (chain m).1) n) x.2⟩, x.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl), right_inv := fun _ => Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl, map_smul' := fun _ _ => Subtype.ext rfl }
    exact LinearEquiv.finiteDimensional e.symm
  let C (n : ℕ) : LeftLeibnizIdeal K ↥U :=
    { toSubmodule :=
        { carrier := {u : ↥U | ∀ x ∈ InU n, ⁅u, x⁆ = 0 ∧ ⁅x, u⁆ = 0}
          zero_mem' := fun _ _ => ⟨by simp, by simp⟩
          add_mem' := fun hu₁ hu₂ x hx =>
            ⟨by rw [LeftLeibnizRing.add_lie, (hu₁ x hx).1, (hu₂ x hx).1, add_zero],
             by rw [LeftLeibnizRing.lie_add, (hu₁ x hx).2, (hu₂ x hx).2, add_zero]⟩
          smul_mem' := fun _ _ hu x hx =>
            ⟨by rw [LeftLeibnizAlgebra.smul_lie, (hu x hx).1, smul_zero],
             by rw [LeftLeibnizAlgebra.lie_smul, (hu x hx).2, smul_zero]⟩ }
      lie_mem_left' := fun {u y} hu x hx => by
        have hid : ⁅⁅u, y⁆, x⁆ = ⁅u, ⁅y, x⁆⁆ - ⁅y, ⁅u, x⁆⁆ := by
          rw [LeftLeibnizRing.leibniz_lie, add_sub_cancel_right]
        exact ⟨by rw [hid, (hu ⁅y, x⁆ ((InU n).lie_mem_right hx)).1, (hu x hx).1,
            LeftLeibnizRing.lie_zero, sub_self],
          by rw [LeftLeibnizRing.leibniz_lie, (hu x hx).2, LeftLeibnizRing.zero_lie,
            (hu ⁅x, y⁆ ((InU n).lie_mem_left hx)).1, add_zero]⟩
      lie_mem_right' := fun {y u} hu x hx => by
        have hid : ⁅⁅y, u⁆, x⁆ = ⁅y, ⁅u, x⁆⁆ - ⁅u, ⁅y, x⁆⁆ := by
          rw [LeftLeibnizRing.leibniz_lie, add_sub_cancel_right]
        exact ⟨by rw [hid, (hu x hx).1, LeftLeibnizRing.lie_zero,
            (hu ⁅y, x⁆ ((InU n).lie_mem_right hx)).1, sub_self],
          by rw [LeftLeibnizRing.leibniz_lie, (hu ⁅x, y⁆ ((InU n).lie_mem_left hx)).2,
            (hu x hx).2, LeftLeibnizRing.lie_zero, zero_add]⟩ }
  have hfin_quotC : ∀ n : ℕ, FiniteDimensional K (↥U ⧸ C n) := by
    intro n; have : FiniteDimensional K (InU n).toSubmodule := hfin_InU n
    let act : ↥U →ₗ[K]
        ((InU n).toSubmodule →ₗ[K] (InU n).toSubmodule) ×
          ((InU n).toSubmodule →ₗ[K] (InU n).toSubmodule) :=
      { toFun := fun u =>
          ({ toFun := fun x => ⟨⁅u, x.1⁆, (InU n).lie_mem_right x.2⟩
             map_add' := fun _ _ => Subtype.ext (LeftLeibnizRing.lie_add _ _ _)
             map_smul' := fun _ _ => Subtype.ext (LeftLeibnizAlgebra.lie_smul _ _ _) },
           { toFun := fun x => ⟨⁅x.1, u⁆, (InU n).lie_mem_left x.2⟩
             map_add' := fun _ _ => Subtype.ext (LeftLeibnizRing.add_lie _ _ _)
             map_smul' := fun _ _ => Subtype.ext (LeftLeibnizAlgebra.smul_lie _ _ _) })
        map_add' := fun _ _ => Prod.ext
          (LinearMap.ext fun _ => Subtype.ext (LeftLeibnizRing.add_lie _ _ _))
          (LinearMap.ext fun _ => Subtype.ext (LeftLeibnizRing.lie_add _ _ _))
        map_smul' := fun _ _ => Prod.ext
          (LinearMap.ext fun _ => Subtype.ext (LeftLeibnizAlgebra.smul_lie _ _ _))
          (LinearMap.ext fun _ => Subtype.ext (LeftLeibnizAlgebra.lie_smul _ _ _)) }
    have hker_act : LinearMap.ker act = (C n).toSubmodule := by
      ext u; rw [LinearMap.mem_ker]
      exact ⟨fun h x hx => ⟨congrArg (fun p => (p.1 ⟨x, hx⟩).1) h,
          congrArg (fun p => (p.2 ⟨x, hx⟩).1) h⟩,
        fun hu => Prod.ext
          (LinearMap.ext fun x => Subtype.ext (hu x.1 x.2).1)
          (LinearMap.ext fun x => Subtype.ext (hu x.1 x.2).2)⟩
    exact LinearEquiv.finiteDimensional
      ((Submodule.quotEquivOfEq _ _ hker_act.symm).trans (LinearMap.quotKerEquivRange act)).symm
  rcases (isArtinianLeibniz_iff_antitone_terminates K ↥U).mp hArtU C
    (fun _ _ hab _ hu x hx => hu x (hmono_chain hab hx)) with ⟨m, hm⟩
  have hCm_central : ∀ u ∈ C m, ∀ y : ↥U, ⁅u, y⁆ = 0 ∧ ⁅y, u⁆ = 0 := by
    intro u hu y
    have hyU : y.1 ∈ (⨆ n : ℕ, (chain n).1).toSubmodule := y.2
    rw [iSup, LeftLeibnizIdeal.sSup_toSubmodule] at hyU
    obtain ⟨t, ht, hyt⟩ := Submodule.mem_sSup_iff_exists_finset.mp hyU
    have hex_all : ∀ (s : Finset (Submodule K L)),
        (s : Set (Submodule K L)) ⊆
          LeftLeibnizIdeal.toSubmodule '' Set.range (fun n => (chain n).1) →
        ∀ z : L, z ∈ ⨆ i ∈ s, i → ∃ N : ℕ, z ∈ (chain N).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ z hz
        exact ⟨0, (by simpa using hz : z = 0) ▸ zero_mem _⟩
      | insert q t' _ ih =>
        intro hs z hz
        rw [Finset.iSup_insert] at hz
        rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
        rcases hs (Finset.mem_insert_self q t') with ⟨_, ⟨n₁, rfl⟩, rfl⟩
        obtain ⟨n₂, hn₂⟩ := ih (Set.Subset.trans (Finset.subset_insert _ t') hs) b hb
        exact ⟨max n₁ n₂, add_mem (hmono_chain (le_max_left n₁ n₂) ha)
          (hmono_chain (le_max_right n₁ n₂) hn₂)⟩
    obtain ⟨N, hN⟩ := hex_all t ht y.1 hyt
    exact (hm (max m N) (le_max_left m N) ▸ hu) y (hmono_chain (le_max_right m N) hN)
  have : FiniteDimensional K (↥U ⧸ C m) := hfin_quotC m
  let B := Module.finBasis K (↥U ⧸ C m)
  let rep : Fin (Module.finrank K (↥U ⧸ C m)) → ↥U :=
    fun i => Classical.choose ((C m).mkQ_surjective (B i))
  have hrep : ∀ i, (C m).mkQ (rep i) = B i := fun i =>
    Classical.choose_spec ((C m).mkQ_surjective (B i))
  let S_gen : Finset ↥U := Finset.univ.image fun p :
      Fin (Module.finrank K (↥U ⧸ C m)) × Fin (Module.finrank K (↥U ⧸ C m)) =>
    ⁅rep p.1, rep p.2⁆
  have hder_le : (LeftLeibnizAlgebra.derivedSeries K ↥U 1).toSubmodule ≤
      Submodule.span K (S_gen : Set ↥U) := by
    rw [LeftLeibnizAlgebra.derivedSeries_succ, LeftLeibnizAlgebra.derivedSeries_zero,
      LeftLeibnizIdeal.idealBracket_self_toSubmodule, bracketSubmodule_def, Submodule.span_le]
    rintro _ ⟨u, _, v, _, rfl⟩
    set u₀ := ∑ i, B.repr ((C m).mkQ u) i • rep i
    set v₀ := ∑ j, B.repr ((C m).mkQ v) j • rep j
    have hu_diff : u - u₀ ∈ C m := by
      rw [← (C m).mkQ_eq_zero_iff, map_sub, map_sum]
      simp only [map_smul, hrep, Module.Basis.sum_repr, sub_self]
    have hv_diff : v - v₀ ∈ C m := by
      rw [← (C m).mkQ_eq_zero_iff, map_sub, map_sum]
      simp only [map_smul, hrep, Module.Basis.sum_repr, sub_self]
    have h1 : ⁅u - u₀, v⁆ = 0 := (hCm_central (u - u₀) hu_diff v).1
    have h2 : ⁅u₀, v - v₀⁆ = 0 := (hCm_central (v - v₀) hv_diff u₀).2
    rw [LeftLeibnizRing.sub_lie] at h1; rw [LeftLeibnizRing.lie_sub] at h2
    rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2]
    have hsumL : ⁅u₀, v₀⁆ = ∑ i, B.repr ((C m).mkQ u) i • ⁅rep i, v₀⁆ := by
      rw [show ⁅u₀, v₀⁆ = (LeftLeibnizAlgebra.bracketBil K ↥U).flip v₀ u₀ from rfl, map_sum]
      simp only [LinearMap.flip_apply, bracketBil_apply, LeftLeibnizAlgebra.smul_lie]
    have hsumR : ∀ i, ⁅rep i, v₀⁆ = ∑ j, B.repr ((C m).mkQ v) j • ⁅rep i, rep j⁆ := fun i => by
      rw [show ⁅rep i, v₀⁆ = LeftLeibnizAlgebra.bracketBil K ↥U (rep i) v₀ from rfl, map_sum]
      simp only [bracketBil_apply, LeftLeibnizAlgebra.lie_smul]
    rw [hsumL]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [hsumR i]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
  have : FiniteDimensional K (Submodule.span K (S_gen : Set ↥U)) :=
    FiniteDimensional.span_of_finite K S_gen.finite_toSet
  have : FiniteDimensional K (LeftLeibnizAlgebra.derivedSeries K ↥U 1).toSubmodule :=
    Submodule.finiteDimensional_of_le hder_le
  let D1 := LeftLeibnizAlgebra.derivedSeries K ↥U 1
  let embD1 : LeftLeibnizIdeal K (↥U ⧸ D1) ↪o LeftLeibnizIdeal K ↥U :=
    { toFun := fun J => J.comap D1.mkQ
      inj' := fun _ _ h => by
        ext q; rcases D1.mkQ_surjective q with ⟨x, rfl⟩
        exact SetLike.ext_iff.mp h x
      map_rel_iff' := ⟨fun h q hq => by rcases D1.mkQ_surjective q with ⟨x, rfl⟩; exact h hq,
        fun h _ hx => h hx⟩ }
  have hArt_ab : IsArtinianLeibniz K (↥U ⧸ D1) := by
    rw [isArtinianLeibniz_def] at hArtU ⊢
    exact RelEmbedding.wellFounded embD1.ltEmbedding hArtU
  have hbr0 : ∀ x y : ↥U ⧸ D1, ⁅x, y⁆ = 0 := by
    intro x y
    have h0 : ⁅x, y⁆ ∈ LeftLeibnizAlgebra.derivedSeries K (↥U ⧸ D1) 1 := by
      rw [LeftLeibnizAlgebra.derivedSeries_succ, LeftLeibnizAlgebra.derivedSeries_zero]
      exact lie_mem_idealBracket trivial trivial
    rw [(derivedSeries_quotient_eq_bot_iff D1 1).mpr le_rfl, LeftLeibnizIdeal.mem_bot] at h0
    exact h0
  let emb_ab : Submodule K (↥U ⧸ D1) ↪o LeftLeibnizIdeal K (↥U ⧸ D1) :=
    { toFun := fun W =>
        { toSubmodule := W
          lie_mem_left' := fun _ => by rw [hbr0]; exact zero_mem W
          lie_mem_right' := fun _ => by rw [hbr0]; exact zero_mem W }
      inj' := fun _ _ h => congrArg LeftLeibnizIdeal.toSubmodule h
      map_rel_iff' := Iff.rfl }
  have : FiniteDimensional K (↥U ⧸ D1) := by
    rw [isArtinianLeibniz_def] at hArt_ab
    exact finiteDimensional_of_wellFoundedLT_submodule
      (RelEmbedding.wellFounded emb_ab.ltEmbedding hArt_ab)
  have : FiniteDimensional K ↥U := Module.Finite.of_submodule_quotient D1.toSubmodule
  let d := Module.finrank K ↥U
  have hle_d : d + 1 ≤ Module.finrank K (chain (d + 1)).1.toSubmodule := hrank_ge (d + 1)
  have hge_d : Module.finrank K (chain (d + 1)).1.toSubmodule ≤ d := by
    rw [← hInU_eq (d + 1), U.toLinearMap_incl, Submodule.finrank_map_subtype_eq]
    have : FiniteDimensional K (InU (d + 1)).toSubmodule := hfin_InU (d + 1)
    exact Submodule.finrank_le (InU (d + 1)).toSubmodule
  omega

/-- **Remark 5.3(2) (unique maximum solvable ideal)**: Over a field `K`, if `L` satisfies ACC or
DCC on 2-step subideals, then `L` has a unique maximum solvable ideal `M`, `M` is
finite-dimensional, `L ⧸ M` is a Lie algebra with no nonzero solvable ideals, and if `L` is
infinite-dimensional then `L ⧸ M` is infinite-dimensional. -/
theorem remark_5_3_two_unique_max_solvable
    {K : Type u} {L : Type v} [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
    (hcc : HasAccTwoStepSubideals K L ∨ HasDccTwoStepSubideals K L) :
    ∃! M : LeftLeibnizIdeal K L,
      (IsSolvable K M ∧ ∀ I : LeftLeibnizIdeal K L, IsSolvable K I → I ≤ M) ∧
      FiniteDimensional K M ∧
      leibnizKernelIdeal K (L ⧸ M) = ⊥ ∧
      (∀ J : LeftLeibnizIdeal K (L ⧸ M), IsSolvable K J → J = ⊥) ∧
      (¬ FiniteDimensional K L → ¬ FiniteDimensional K (L ⧸ M)) := by
  have hex : ∃ M : LeftLeibnizIdeal K L,
      IsSolvable K M ∧ ∀ I : LeftLeibnizIdeal K L, IsSolvable K I → I ≤ M := by
    rcases hcc with hacc | hdcc
    · exact exists_max_solvable_of_hasAccTwoStepSubideals hacc
    · exact exists_max_solvable_of_hasDccTwoStepSubideals hdcc
  rcases hex with ⟨M, hM_sol, hM_max⟩
  refine ⟨M, ⟨⟨hM_sol, hM_max⟩, finiteDimensional_of_isSolvable_of_twoStepCC hcc M hM_sol,
    ?_, ?_, ?_⟩, fun N ⟨⟨hN_sol, hN_max⟩, _⟩ => le_antisymm (hM_max N hN_sol) (hN_max M hM_sol)⟩
  · have hker_le : leibnizKernelIdeal K L ≤ M :=
      hM_max (leibnizKernelIdeal K L) isAbelian_leibnizKernelIdeal.isSolvable
    apply LeftLeibnizIdeal.toSubmodule_injective
    rw [leibnizKernelIdeal_toSubmodule, bot_toSubmodule, leibnizKernel_eq_bot_iff]
    intro q; rcases M.mkQ_surjective q with ⟨x, rfl⟩
    rw [← M.mkQ.map_lie, M.mkQ_eq_zero_iff]
    exact hker_le (lie_self_mem_leibnizKernel x)
  · intro J hJ
    have hI_le : J.comap M.mkQ ≤ M :=
      hM_max _ (isSolvable_comap_of_isSolvable_of_isSolvable_quotient M hM_sol J hJ)
    ext q; rcases M.mkQ_surjective q with ⟨x, rfl⟩
    simp only [LeftLeibnizIdeal.mem_bot]
    refine ⟨fun hx => ?_, fun hx => by
      have hxM : x ∈ M := by rw [M.mkQ_eq_zero_iff] at hx; exact hx
      change M.mkQ x ∈ J; rw [(M.mkQ_eq_zero_iff).mpr hxM]; exact zero_mem J⟩
    change M.mkQ x ∈ J at hx
    exact (M.mkQ_eq_zero_iff).mpr (hI_le hx)
  · intro hnot_fin hfin_quot
    have : FiniteDimensional K M.toSubmodule :=
      finiteDimensional_of_isSolvable_of_twoStepCC hcc M hM_sol
    exact hnot_fin (Module.Finite.of_submodule_quotient M.toSubmodule)

/-- **Remark 5.3(2) (`solvableRadical` form)**: Over a field `K`, if `L` satisfies ACC or DCC on
2-step subideals, then unconditionally `solvableRadical K L` is solvable,
`L ⧸ solvableRadical K L` is a semisimple Lie algebra, and it remains infinite-dimensional when
`L` is infinite-dimensional. -/
theorem remark_5_3_two_solvableRadical
    {K : Type u} {L : Type v} [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
    (hcc : HasAccTwoStepSubideals K L ∨ HasDccTwoStepSubideals K L) :
    IsSolvable K (solvableRadical K L) ∧
      IsSemisimple K (L ⧸ solvableRadical K L) ∧
      leibnizKernelIdeal K (L ⧸ solvableRadical K L) = ⊥ ∧
      (¬ FiniteDimensional K L → ¬ FiniteDimensional K (L ⧸ solvableRadical K L)) := by
  obtain ⟨M, ⟨⟨hM_sol, hM_max⟩, _, hker_bot, hno_sol, hinf⟩, _⟩ :=
    remark_5_3_two_unique_max_solvable hcc
  have hrad_eq : solvableRadical K L = M := by
    rw [solvableRadical_def]
    exact le_antisymm (sSup_le fun I hI => hM_max I hI)
      (by rw [← solvableRadical_def]; exact le_solvableRadical_of_isSolvable hM_sol)
  rw [hrad_eq]
  refine ⟨hM_sol, ?_, hker_bot, hinf⟩
  rw [isSemisimple_def, hker_bot, solvableRadical_def]
  exact le_antisymm (sSup_le fun J hJ => le_of_eq (hno_sol J hJ)) bot_le

end Remark53

section Proposition55

/-- **Proposition 5.5 (socle dichotomy)**: In any left Leibniz algebra `L`, every minimal nonzero
two-sided ideal `M` (`IsAtom M`) either lies inside `Leib(L)` or meets `Leib(L)` trivially, in
which case `M` embeds isomorphically onto a minimal nonzero two-sided ideal of `L ⧸ Leib(L)`. -/
theorem atom_ideal_dichotomy
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (M : LeftLeibnizIdeal R L) (hM : IsAtom M) :
    M ≤ leibnizKernelIdeal R L ∨
      (M ⊓ leibnizKernelIdeal R L = ⊥ ∧
        Nonempty (LeibnizEquiv R M (M.map (leibnizKernelIdeal R L).mkQ)) ∧
        IsAtom (M.map (leibnizKernelIdeal R L).mkQ)) := by
  let Q := leibnizKernelIdeal R L
  rcases hM.le_iff.mp (inf_le_left : M ⊓ Q ≤ M) with hbot | heq
  · right
    let M' := M.map Q.mkQ
    let f : M.toSubmodule →ₗ[R] M'.toSubmodule :=
      { toFun := fun x => ⟨Q.mkQ x.1, mem_map Q.mkQ x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    have hfinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hx_inf : x.1 ∈ M ⊓ Q := ⟨x.2, (Q.mkQ_eq_zero_iff).mp (congrArg Subtype.val hx)⟩
      rw [hbot, LeftLeibnizIdeal.mem_bot] at hx_inf
      exact Subtype.ext hx_inf
    have hfsurj : Function.Surjective f := by
      rintro ⟨_, hq⟩
      rcases (mem_map_of_surjective Q.mkQ_surjective).mp hq with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    let e : LeibnizEquiv R M M' :=
      { LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩ with
        map_lie' := fun _ _ => Subtype.ext (Q.mkQ.map_lie _ _) }
    refine ⟨hbot, ⟨e⟩, ?_, ?_⟩
    · intro hM'_bot
      have hM_le_Q : M ≤ Q := fun x hx => by
        have hmem : Q.mkQ x ∈ M' := mem_map Q.mkQ hx
        change Q.mkQ x ∈ M.map Q.mkQ at hmem
        rw [hM'_bot, LeftLeibnizIdeal.mem_bot] at hmem
        exact (Q.mkQ_eq_zero_iff).mp hmem
      exact hM.1 ((inf_eq_left.mpr hM_le_Q).symm.trans hbot)
    · intro J' hJ'_lt
      rcases hM.le_iff.mp (inf_le_left : M ⊓ J'.comap Q.mkQ ≤ M) with hN_bot | hN_eq
      · ext y; simp only [LeftLeibnizIdeal.mem_bot]
        refine ⟨fun hy => ?_, fun hy => hy ▸ zero_mem J'⟩
        rcases (mem_map_of_surjective Q.mkQ_surjective).mp ((le_of_lt hJ'_lt) hy) with
          ⟨x, hxM, rfl⟩
        have hxN : x ∈ M ⊓ J'.comap Q.mkQ := ⟨hxM, hy⟩
        rw [hN_bot, LeftLeibnizIdeal.mem_bot] at hxN
        rw [hxN, map_zero]
      · exfalso
        have hM_le : M ≤ J'.comap Q.mkQ := hN_eq ▸ inf_le_right
        refine not_le_of_gt hJ'_lt ?_
        intro z hz
        rcases (mem_map_of_surjective Q.mkQ_surjective).mp hz with ⟨x, hxM, rfl⟩
        exact hM_le hxM
  · left; rw [← heq]; exact inf_le_right

/-- **Definition 5.4 (`A`-module ideal correspondence inside `Leib(L)`)**: If `A` complements
`Leib(L)` as an `R`-submodule, then an `R`-submodule `M ≤ Leib(L)` is the underlying submodule of
a two-sided ideal of `L` if and only if `M` is invariant under the left adjoint action of `A`. -/
theorem mem_leibnizKernel_ideal_iff_compl_invariant
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (A : LeftLeibnizSubalgebra R L)
    (hcompl : IsCompl A.toSubmodule (leibnizKernelIdeal R L).toSubmodule)
    (M : Submodule R L) (hM : M ≤ (leibnizKernelIdeal R L).toSubmodule) :
    (∃ I : LeftLeibnizIdeal R L, I.toSubmodule = M) ↔ (∀ a ∈ A, ∀ m ∈ M, ⁅a, m⁆ ∈ M) := by
  refine ⟨by rintro ⟨I, rfl⟩ a _ m hm; exact I.lie_mem_right hm, fun hinv => ⟨{
    toSubmodule := M
    lie_mem_left' := fun {m z} hm => by
      rw [lie_eq_zero_of_mem_leibnizKernel ((mem_leibnizKernelIdeal R L).mp (hM hm)) z]
      exact zero_mem M
    lie_mem_right' := fun {z m} hm => by
      rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (trivial : z ∈ ⊤)) with
        ⟨a, ha, k, hk, rfl⟩
      rw [LeftLeibnizRing.add_lie,
        lie_eq_zero_of_mem_leibnizKernel ((mem_leibnizKernelIdeal R L).mp hk) m, add_zero]
      exact hinv a ha m hm }, rfl⟩⟩

/-- **Definition 5.4 (socle decomposition criterion)**: For any subalgebra complement `A` of
`Leib(L)`, the socle `leibnizSocle R L A` equals `⊤` if and only if the simple ideals of `A` span
`A` and the minimal nonzero ideals of `L` inside `Leib(L)` span `Leib(L)`. -/
theorem leibnizSocle_eq_top_iff
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (A : LeftLeibnizSubalgebra R L)
    (hcompl : IsCompl A.toSubmodule (leibnizKernelIdeal R L).toSubmodule) :
    leibnizSocle R L A = ⊤ ↔
      sSup {I : LeftLeibnizIdeal R ↥A | IsSimple R I} = ⊤ ∧
        leibnizKernelSocle R L = leibnizKernelIdeal R L := by
  let Q := leibnizKernelIdeal R L
  constructor
  · intro htop
    have hmem : ∀ x : L,
        ∃ a ∈ lieComplSocle R L A, ∃ k ∈ leibnizKernelSocle R L, a + k = x := fun x =>
      (mem_leibnizSocle_iff R L A).mp (htop.symm ▸ LeftLeibnizSubalgebra.mem_top x)
    refine ⟨eq_top_iff.mpr fun a _ => ?_,
      le_antisymm (leibnizKernelSocle_le_leibnizKernelIdeal R L) fun k hk => ?_⟩
    · rcases hmem a.1 with ⟨s₁, hs₁, s₂, hs₂, heq⟩
      have hs₂_A : s₂ ∈ A.toSubmodule :=
        eq_sub_of_add_eq' heq ▸ sub_mem a.2 (lieComplSocle_le R L A hs₁)
      have hs₂_0 : s₂ = 0 := (Submodule.mem_bot R).mp <|
        hcompl.disjoint.le_bot ⟨hs₂_A, leibnizKernelSocle_le_leibnizKernelIdeal R L hs₂⟩
      have hs₁_eq : s₁ = a.1 := by simpa [hs₂_0] using heq
      rw [hs₁_eq, lieComplSocle_def, LeftLeibnizSubalgebra.mem_map] at hs₁
      rcases hs₁ with ⟨b, hb, hba⟩
      exact (Subtype.ext hba : b = a) ▸ hb
    · rcases hmem k with ⟨s₁, hs₁, s₂, hs₂, heq⟩
      have hs₁_Q : s₁ ∈ Q.toSubmodule :=
        eq_sub_of_add_eq heq ▸ sub_mem hk (leibnizKernelSocle_le_leibnizKernelIdeal R L hs₂)
      have hs₁_0 : s₁ = 0 := (Submodule.mem_bot R).mp <|
        hcompl.disjoint.le_bot ⟨lieComplSocle_le R L A hs₁, hs₁_Q⟩
      exact (by simpa [hs₁_0] using heq.symm : k = s₂) ▸ hs₂
  · rintro ⟨hA_soc, hK_soc⟩
    apply LeftLeibnizSubalgebra.toSubmodule_injective
    rw [leibnizSocle_toSubmodule, LeftLeibnizSubalgebra.top_toSubmodule, hK_soc]
    have hS1 : (lieComplSocle R L A).toSubmodule = A.toSubmodule :=
      le_antisymm (lieComplSocle_le R L A) fun x hx => by
        change x ∈ lieComplSocle R L A
        rw [lieComplSocle_def, LeftLeibnizSubalgebra.mem_map]
        exact ⟨⟨x, hx⟩, hA_soc.symm ▸ LeftLeibnizIdeal.mem_top _, rfl⟩
    rw [hS1, hcompl.sup_eq_top]

/-- **Definition 5.4 (simple ideals of a Lie complement in a semisimple Leibniz algebra)**: If `L`
is semisimple and `A` complements `Leib(L)`, then a two-sided ideal `I` of `A` is ideal-simple
(`IsSimple`) if and only if it is Leibniz-simple (`IsSimpleLeibniz`). -/
theorem isSimple_iff_isSimpleLeibniz_of_compl_semisimple
    {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hss : IsSemisimple R L) (A : LeftLeibnizSubalgebra R L)
    (hcompl : IsCompl A.toSubmodule (leibnizKernelIdeal R L).toSubmodule)
    (I : LeftLeibnizIdeal R ↥A) :
    IsSimple R I ↔ IsSimpleLeibniz R I := by
  let Q := leibnizKernelIdeal R L
  have hI_lie : leibnizKernelIdeal R ↥I = ⊥ := by
    apply LeftLeibnizIdeal.toSubmodule_injective
    rw [leibnizKernelIdeal_toSubmodule, bot_toSubmodule, leibnizKernel_eq_bot_iff]
    intro x
    exact Subtype.ext <| Subtype.ext <| (Submodule.mem_bot R).mp <|
      hcompl.disjoint.le_bot ⟨A.lie_mem x.1.2 x.1.2, lie_self_mem_leibnizKernel x.1.1⟩
  rw [isSimpleLeibniz_iff_of_lie R ↥I hI_lie]
  refine ⟨fun hI => ⟨hI, fun hAb => ?_⟩, And.left⟩
  let J : LeftLeibnizIdeal R L :=
    { toSubmodule := I.toSubmodule.map A.incl.toLinearMap ⊔ Q.toSubmodule
      lie_mem_left' := fun {x z} hx => by
        rcases Submodule.mem_sup.mp hx with ⟨_, ⟨i, hi, rfl⟩, k₁, hk₁, rfl⟩
        rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (trivial : z ∈ ⊤)) with
          ⟨b, hb, k₂, hk₂, rfl⟩
        rw [LeftLeibnizRing.add_lie,
          lie_eq_zero_of_mem_leibnizKernel ((mem_leibnizKernelIdeal R L).mp hk₁), add_zero,
          LeftLeibnizRing.lie_add]
        exact Submodule.add_mem_sup ⟨⁅i, ⟨b, hb⟩⁆, I.lie_mem_left hi, rfl⟩ (Q.lie_mem_right hk₂)
      lie_mem_right' := fun {z x} hx => by
        rcases Submodule.mem_sup.mp hx with ⟨_, ⟨i, hi, rfl⟩, k₁, hk₁, rfl⟩
        rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (trivial : z ∈ ⊤)) with
          ⟨b, hb, k₂, hk₂, rfl⟩
        rw [LeftLeibnizRing.add_lie,
          lie_eq_zero_of_mem_leibnizKernel ((mem_leibnizKernelIdeal R L).mp hk₂), add_zero,
          LeftLeibnizRing.lie_add]
        exact Submodule.add_mem_sup
          ⟨⁅(⟨b, hb⟩ : ↥A), i⁆, I.lie_mem_right hi, rfl⟩ (Q.lie_mem_right hk₁) }
  have hD1_le : (LeftLeibnizAlgebra.derivedSeries R ↥J 1).toSubmodule ≤
      Submodule.comap J.incl.toLinearMap Q.toSubmodule := by
    rw [LeftLeibnizAlgebra.derivedSeries_succ, LeftLeibnizAlgebra.derivedSeries_zero,
      idealBracket_self_toSubmodule, bracketSubmodule_le_iff]
    intro x _ y _
    change ⁅(x : L), (y : L)⁆ ∈ Q
    rcases Submodule.mem_sup.mp x.2 with ⟨_, ⟨i₁, hi₁, rfl⟩, k₁, hk₁, hx⟩
    rcases Submodule.mem_sup.mp y.2 with ⟨_, ⟨i₂, hi₂, rfl⟩, k₂, hk₂, hy⟩
    have hab0 : ⁅(i₁ : L), (i₂ : L)⁆ = 0 :=
      congrArg (fun z : ↥I => (z.1 : L)) (isAbelian_iff_bracket_eq_zero.mp hAb ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩)
    rw [← hx, ← hy, LeftLeibnizRing.add_lie,
      lie_eq_zero_of_mem_leibnizKernel ((mem_leibnizKernelIdeal R L).mp hk₁), add_zero,
      LeftLeibnizRing.lie_add]
    change ⁅(i₁ : L), (i₂ : L)⁆ + ⁅(i₁ : L), k₂⁆ ∈ Q
    rw [hab0, zero_add]
    exact Q.lie_mem_right hk₂
  have hJ_sol : IsSolvable R ↥J := by
    rw [isSolvable_def]
    refine ⟨2, LeftLeibnizIdeal.toSubmodule_injective ?_⟩
    rw [LeftLeibnizAlgebra.derivedSeries_succ, idealBracket_self_toSubmodule, bot_toSubmodule,
      eq_bot_iff, bracketSubmodule_le_iff]
    intro u hu v _
    exact (Submodule.mem_bot R).mpr <| Subtype.ext <|
      lie_eq_zero_of_mem_leibnizKernel ((mem_leibnizKernelIdeal R L).mp (hD1_le hu)) (v : L)
  have hJ_le_Q : J ≤ Q := by
    have hrad : solvableRadical R L = Q := by rw [← isSemisimple_def]; exact hss
    exact hrad ▸ le_solvableRadical_of_isSolvable hJ_sol
  have : Nontrivial ↥I := ((isSimple_def R ↥I).mp hI).1
  rcases exists_ne (0 : ↥I) with ⟨x, hx0⟩
  have hxQ : (x.1 : L) ∈ Q.toSubmodule := hJ_le_Q (Submodule.mem_sup_left ⟨x.1, x.2, rfl⟩)
  exact hx0 (Subtype.ext (Subtype.ext
    ((Submodule.mem_bot R).mp (hcompl.disjoint.le_bot ⟨x.1.2, hxQ⟩))))

end Proposition55

end Papers.arxiv_2605_29865
