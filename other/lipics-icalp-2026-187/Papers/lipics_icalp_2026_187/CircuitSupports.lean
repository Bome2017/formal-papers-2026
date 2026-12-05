module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_187.ModCircuit
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Papers.lipics_icalp_2026_187.SmallIndexSym

/-!
# Supports of Gates in Symmetric Modular Circuits (Lemmas 6 and 7)

Formalizes:
- **Lemma 6(1)**: In a `Sym_n`-symmetric rigid circuit (`n > 8`) with `1 ≤ k ≤ n/4` and
  `maxOrb(C) < n.choose k`, every gate `g` has a unique minimal support `sup(g)` of size `< k`.
- **Lemma 6(2)**: In an `Aut(T_n^k)`-symmetric rigid circuit (`k_min > 8`) with
  `1 ≤ kB ≤ |B|/4` and `maxOrb_{Stab(B)}(C) < |B|.choose kB`, every gate `g` has a unique minimal
  `B`-support `sup_B(g)` of size `< kB`.
- **Lemma 7**: Equivariance of `sup(g)` and `sup_B(g)` under `Sym_n` and `Aut(T_n^k)`.
-/

namespace Papers.lipics_icalp_2026_187

public section

section SupportLemmas

private lemma three_cycle_mem_alt {β : Type*} [Fintype β] [DecidableEq β] {a b c : β}
    (hab : a ≠ b) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c ∈ alternatingGroup β := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul,
    Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
  norm_num

private lemma exists_two_not_mem {β : Type*} [Fintype β] (U : Finset β)
    (hcard : U.card + 2 ≤ Fintype.card β) :
    ∃ a b : β, a ≠ b ∧ a ∉ U ∧ b ∉ U := by
  classical
  have hc : 2 ≤ Uᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < Uᶜ.card)
  exact ⟨a, b, hab, Finset.mem_compl.1 ha, Finset.mem_compl.1 hb⟩

private lemma index_map_topEquiv {ι : Type*} [Finite ι]
    (K : Subgroup (⊤ : Subgroup (Equiv.Perm ι))) :
    (K.map Subgroup.topEquiv.toMonoidHom).index = K.index := by
  have h1 := K.index_mul_card
  have h2 := (K.map Subgroup.topEquiv.toMonoidHom).index_mul_card
  have hc1 : Nat.card ↥(⊤ : Subgroup (Equiv.Perm ι)) = Nat.card (Equiv.Perm ι) :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  let e : ↥K ≃ ↥(K.map Subgroup.topEquiv.toMonoidHom) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨⟨y.1, trivial⟩, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have hx' : x.1 = y.1 := hxy
        exact hx' ▸ hx⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hc2 : Nat.card ↥(K.map Subgroup.topEquiv.toMonoidHom) = Nat.card ↥K :=
    Nat.card_congr e.symm
  rw [hc1, ← h2, hc2] at h1
  exact (Nat.mul_right_cancel Nat.card_pos h1).symm

/-- **Lemma 6(1)**: In a `Sym_n`-symmetric rigid `MOD_m`-circuit (`n > 8`) with `1 ≤ k ≤ n/4` and
`maxOrb(C) < n.choose k`, every gate `g` has a unique minimal support `sup(g)` of size `< k`. -/
theorem lemma_6_part_1 {m : ℕ} {ι : Type*} [Fintype ι] {k : ℕ}
    (hn : 8 < Fintype.card ι) (hk1 : 1 ≤ k) (hk4 : 4 * k ≤ Fintype.card ι)
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (horb : C.maxOrb hsym hrig < (Fintype.card ι).choose k) (g : Fin C.numGates) :
    (C.gateSupport hsym hrig g).card < k ∧
      IsSupport (C.fullGateStab hsym hrig g) (C.gateSupport hsym hrig g) ∧
      HasSmallSupport (C.fullGateStab hsym hrig g) := by
  classical
  let fullAut : Equiv.Perm ι →* C.Aut :=
    (C.symAutHom hsym hrig).comp Subgroup.topEquiv.symm.toMonoidHom
  have hmem_full : ∀ (π : Equiv.Perm ι) (v : Fin C.numGates),
      π ∈ C.fullGateStab hsym hrig v ↔ (fullAut π).1 v = v := by
    intro π v
    change π ∈ (C.gateStab hsym hrig v).map Subgroup.topEquiv.toMonoidHom ↔ _
    rw [Subgroup.mem_map_equiv]
    exact Iff.rfl
  have hsmall : ∀ v : Fin C.numGates,
      ∃ S : Finset ι, S.card < k ∧
        pointwiseStab S ⊓ alternatingGroup ι ≤ C.fullGateStab hsym hrig v ∧
        C.fullGateStab hsym hrig v ≤ setwiseStab S := by
    intro v
    have hidx : (C.fullGateStab hsym hrig v).index < (Fintype.card ι).choose k := by
      rw [ModCircuit.fullGateStab_eq, index_map_topEquiv, C.card_gateOrbit]
      exact (C.card_gateOrbit_le_maxOrb hsym hrig v).trans_lt horb
    exact small_index_subgroup_sym hn hk1 hk4 hidx
  let S : Fin C.numGates → Finset ι := fun v => Classical.choose (hsmall v)
  have hS_lt : ∀ v, (S v).card < k := fun v => (Classical.choose_spec (hsmall v)).1
  have hS_alt : ∀ v, pointwiseStab (S v) ⊓ alternatingGroup ι ≤ C.fullGateStab hsym hrig v :=
    fun v => (Classical.choose_spec (hsmall v)).2.1
  have hex_pair : ∀ v, ∃ a b : ι, a ≠ b ∧ a ∉ S v ∧ b ∉ S v := fun v =>
    exists_two_not_mem (S v) (by have := hS_lt v; omega)
  let τ₀ : Fin C.numGates → Equiv.Perm ι := fun v =>
    Equiv.swap (Classical.choose (hex_pair v))
      (Classical.choose (Classical.choose_spec (hex_pair v)))
  have hτ₀_swap : ∀ v, ∃ a b, a ≠ b ∧ a ∉ S v ∧ b ∉ S v ∧ τ₀ v = Equiv.swap a b := fun v => by
    have h1 := Classical.choose_spec (hex_pair v)
    have h2 := Classical.choose_spec h1
    exact ⟨_, _, h2.1, h2.2.1, h2.2.2, rfl⟩
  let Φ : Fin C.numGates → Fin C.numGates := fun v => (fullAut (τ₀ v)).1 v
  have hΦ_eq_of_swap : ∀ v a b, a ≠ b → a ∉ S v → b ∉ S v →
      (fullAut (Equiv.swap a b)).1 v = Φ v := by
    intro v a b hab ha hb
    obtain ⟨a₀, b₀, ha₀b₀, ha₀, hb₀, hτ_eq⟩ := hτ₀_swap v
    have hprod_mem : (Equiv.swap a b)⁻¹ * τ₀ v ∈ pointwiseStab (S v) ⊓ alternatingGroup ι := by
      refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
      · rw [mem_pointwiseStab]
        intro s hs
        have hsa₀ : s ≠ a₀ := fun h => ha₀ (h ▸ hs)
        have hsb₀ : s ≠ b₀ := fun h => hb₀ (h ▸ hs)
        have hsa : s ≠ a := fun h => ha (h ▸ hs)
        have hsb : s ≠ b := fun h => hb (h ▸ hs)
        rw [Equiv.Perm.mul_apply, Equiv.swap_inv, hτ_eq,
          Equiv.swap_apply_of_ne_of_ne hsa₀ hsb₀, Equiv.swap_apply_of_ne_of_ne hsa hsb]
      · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hτ_eq,
          Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap ha₀b₀]
        norm_num
    have hfix : (fullAut ((Equiv.swap a b)⁻¹ * τ₀ v)).1 v = v :=
      (hmem_full _ v).1 (hS_alt v hprod_mem)
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply] at hfix
    have := congrArg (fullAut (Equiv.swap a b)).1 hfix
    simpa [Φ] using this.symm
  have hpair_common : ∀ u v : Fin C.numGates, ∃ a b : ι, a ≠ b ∧ a ∉ S u ∧ b ∉ S u ∧
      a ∉ S v ∧ b ∉ S v := fun u v => by
    have hcard : (S u ∪ S v).card + 2 ≤ Fintype.card ι := by
      have hu := hS_lt u
      have hv := hS_lt v
      have hle := Finset.card_union_le (S u) (S v)
      omega
    obtain ⟨a, b, hab, ha, hb⟩ := exists_two_not_mem (S u ∪ S v) hcard
    simp only [Finset.mem_union, not_or] at ha hb
    exact ⟨a, b, hab, ha.1, hb.1, ha.2, hb.2⟩
  have hΦ_inj : Function.Injective Φ := by
    intro u v heq
    obtain ⟨a, b, hab, hau, hbu, hav, hbv⟩ := hpair_common u v
    rw [← hΦ_eq_of_swap u a b hab hau hbu, ← hΦ_eq_of_swap v a b hab hav hbv] at heq
    exact (fullAut (Equiv.swap a b)).1.injective heq
  let Φ_perm : Equiv.Perm (Fin C.numGates) := Equiv.ofBijective Φ
    ((Fintype.bijective_iff_injective_and_card Φ).2 ⟨hΦ_inj, rfl⟩)
  have hΦ_aut : Φ_perm ∈ C.Aut := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Φ C.outputGate = C.outputGate
      exact (C.mem_Aut.1 (fullAut (τ₀ C.outputGate)).2).1
    · intro u v
      change C.wireMult (Φ u) (Φ v) = C.wireMult u v
      obtain ⟨a, b, hab, hau, hbu, hav, hbv⟩ := hpair_common u v
      rw [← hΦ_eq_of_swap u a b hab hau hbu, ← hΦ_eq_of_swap v a b hab hav hbv]
      exact (C.mem_Aut.1 (fullAut (Equiv.swap a b)).2).2.1 u v
    · intro v R hv
      change C.label (Φ v) = GateLabel.mod R
      exact (C.mem_Aut.1 (fullAut (τ₀ v)).2).2.2.1 v R hv
    · intro v
      change (∃ i, C.label v = GateLabel.input i) ↔ (∃ i, C.label (Φ v) = GateLabel.input i)
      exact (C.mem_Aut.1 (fullAut (τ₀ v)).2).2.2.2 v
  have hΦ_fix_input : ∀ i : ι, Φ_perm (C.inputGate i) = C.inputGate i := by
    intro i
    let v := C.inputGate i
    change Φ v = v
    have hact_v : ∀ π : Equiv.Perm ι, (fullAut π).1 v = C.inputGate (π i) := fun π => by
      have h1 := C.actionHom_inputGate (fullAut π) i
      have h2 : C.actionHom (fullAut π) = π := by
        change C.actionHom (C.symAutHom hsym hrig (Subgroup.topEquiv.symm π)) = π
        rw [C.actionHom_symAutHom]
        rfl
      rwa [h2] at h1
    have hi_in : i ∈ S v := by
      by_contra hi_not
      have hcard : (insert i (S v)).card + 2 ≤ Fintype.card ι := by
        have hv := hS_lt v
        have hle := Finset.card_insert_le i (S v)
        omega
      obtain ⟨a, b, hab, ha, hb⟩ := exists_two_not_mem (insert i (S v)) hcard
      simp only [Finset.mem_insert, not_or] at ha hb
      let γ : Equiv.Perm ι := Equiv.swap i a * Equiv.swap a b
      have hγ_mem : γ ∈ pointwiseStab (S v) ⊓ alternatingGroup ι := by
        refine Subgroup.mem_inf.2 ⟨?_, three_cycle_mem_alt (Ne.symm ha.1) hab⟩
        rw [mem_pointwiseStab]
        intro s hs
        have his : s ≠ i := fun h => hi_not (h ▸ hs)
        have has : s ≠ a := fun h => ha.2 (h ▸ hs)
        have hbs : s ≠ b := fun h => hb.2 (h ▸ hs)
        rw [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne has hbs, Equiv.swap_apply_of_ne_of_ne his has]
      have hγ_fix : (fullAut γ).1 v = v := (hmem_full γ v).1 (hS_alt v hγ_mem)
      rw [hact_v γ] at hγ_fix
      have hγ_i : γ i = i := C.inputGate_injective hγ_fix
      have hγ_eval : γ i = a := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
          Equiv.swap_apply_left]
      exact ha.1 (hγ_eval.symm.trans hγ_i)
    obtain ⟨a₀, b₀, _, ha₀, hb₀, hτ_eq⟩ := hτ₀_swap v
    have hia₀ : i ≠ a₀ := fun h => ha₀ (h ▸ hi_in)
    have hib₀ : i ≠ b₀ := fun h => hb₀ (h ▸ hi_in)
    dsimp only [Φ]
    rw [hact_v (τ₀ v), hτ_eq, Equiv.swap_apply_of_ne_of_ne hia₀ hib₀]
  have hΦ_act_one : C.actionHom ⟨Φ_perm, hΦ_aut⟩ = 1 := by
    apply Equiv.Perm.ext; intro i
    apply C.inputGate_injective
    rw [← C.actionHom_inputGate ⟨Φ_perm, hΦ_aut⟩ i, Equiv.Perm.one_apply]
    exact hΦ_fix_input i
  have hΦ_eq_one : Φ_perm = 1 :=
    congrArg Subtype.val (hrig (hΦ_act_one.trans (map_one C.actionHom).symm))
  have hΦ_id : ∀ v : Fin C.numGates, Φ v = v := fun v => Equiv.Perm.ext_iff.1 hΦ_eq_one v
  have hsupp_S : ∀ v, IsSupport (C.fullGateStab hsym hrig v) (S v) := by
    intro v
    refine pointwiseStab_le_of_swap_mem fun a b ha hb => ?_
    by_cases hab : a = b
    · subst hab
      rw [Equiv.swap_self]
      exact (C.fullGateStab hsym hrig v).one_mem
    · rw [hmem_full]
      exact (hΦ_eq_of_swap v a b hab ha hb).trans (hΦ_id v)
  have hsmall_g : HasSmallSupport (C.fullGateStab hsym hrig g) :=
    ⟨S g, hsupp_S g, by have := hS_lt g; omega⟩
  refine ⟨?_, minSupport_isSupport hsmall_g, hsmall_g⟩
  have hsub := minSupport_subset (hsupp_S g) (by have := hS_lt g; omega)
  exact (Finset.card_le_card hsub).trans_lt (hS_lt g)

/-- **Lemma 6(2)**: In an `Aut(T_n^k)`-symmetric rigid `MOD_m`-circuit with all block sizes
`> 8`, `1 ≤ kB ≤ |B|/4`, and `maxOrb_{Stab(B)}(C) < |B|.choose kB`, every gate `g` has a unique
minimal `B`-support `sup_B(g)` of size `< kB`. -/
theorem lemma_6_part_2 {m h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i) (h8 : ∀ i, 8 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (B : TreeBlock k) {kB : ℕ} (hkB1 : 1 ≤ kB) (hkB4 : 4 * kB ≤ k B.level)
    (horb : C.maxSubOrb hsym hrig (blockStab B) < (k B.level).choose kB)
    (g : Fin C.numGates) :
    (C.gateBlockSupport hk hsym hrig B g).card < kB ∧
      IsBlockSupport hk B (C.gateStab hsym hrig g) (C.gateBlockSupport hk hsym hrig B g) ∧
      HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig g)) := by
  classical
  let β := Fin (k B.level)
  have hβ8 : 8 < Fintype.card β := by simpa [β] using h8 B.level
  have hkB4' : 4 * kB ≤ Fintype.card β := by simpa [β] using hkB4
  let liftHom : Equiv.Perm β →* treeAut k := (blockStab B).subtype.comp (blockLiftHom B)
  let liftAut : Equiv.Perm β →* C.Aut := (C.symAutHom hsym hrig).comp liftHom
  let Hv : Fin C.numGates → Subgroup (Equiv.Perm β) := fun v =>
    (C.gateStab hsym hrig v).comap liftHom
  have hmem_Hv : ∀ π v, π ∈ Hv v ↔ (liftAut π).1 v = v := fun _ _ => Iff.rfl
  have hsmall : ∀ v : Fin C.numGates,
      ∃ S : Finset β, S.card < kB ∧
        pointwiseStab S ⊓ alternatingGroup β ≤ Hv v ∧ Hv v ≤ setwiseStab S := by
    intro v
    have hidx : (Hv v).index < (Fintype.card β).choose kB := by
      let Hsub := (C.gateStab hsym hrig v).subgroupOf (blockStab B)
      let ψ : Equiv.Perm β ⧸ Hv v → blockStab B ⧸ Hsub :=
        Quotient.lift (fun π => Quotient.mk _ (blockLiftHom B π)) (fun π₁ π₂ h => by
          apply Quotient.sound
          apply QuotientGroup.leftRel_apply.mpr
          have h1 := QuotientGroup.leftRel_apply.mp h
          change (blockLiftHom B (π₁⁻¹ * π₂)).1 ∈ C.gateStab hsym hrig v at h1
          change ((blockLiftHom B π₁)⁻¹ * (blockLiftHom B π₂)).1 ∈ C.gateStab hsym hrig v
          rwa [← map_inv, ← map_mul])
      have hψ_inj : Function.Injective ψ := by
        intro q₁ q₂ heq
        induction q₁ using Quotient.inductionOn with
        | h π₁ =>
          induction q₂ using Quotient.inductionOn with
          | h π₂ =>
            apply Quotient.sound
            apply QuotientGroup.leftRel_apply.mpr
            have h1 := QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
            change ((blockLiftHom B π₁)⁻¹ * (blockLiftHom B π₂)).1 ∈ C.gateStab hsym hrig v at h1
            change (blockLiftHom B (π₁⁻¹ * π₂)).1 ∈ C.gateStab hsym hrig v
            rwa [map_mul, map_inv]
      have : Fintype (Equiv.Perm β ⧸ Hv v) := Fintype.ofFinite _
      have : Fintype (blockStab B ⧸ Hsub) := Fintype.ofFinite _
      have hcard_le : (Hv v).index ≤ Hsub.index := by
        rw [Subgroup.index_eq_card, Subgroup.index_eq_card,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective ψ hψ_inj
      rw [C.card_subOrbit hsym hrig (blockStab B) v] at hcard_le
      have hlt := hcard_le.trans_lt ((Finset.le_sup (f := fun w =>
        (C.subOrbit hsym hrig (blockStab B) w).card) (Finset.mem_univ v) :
        (C.subOrbit hsym hrig (blockStab B) v).card ≤
          C.maxSubOrb hsym hrig (blockStab B)).trans_lt horb)
      simpa [β] using hlt
    exact small_index_subgroup_sym hβ8 hkB1 hkB4' hidx
  let S : Fin C.numGates → Finset β := fun v => Classical.choose (hsmall v)
  have hS_lt : ∀ v, (S v).card < kB := fun v => (Classical.choose_spec (hsmall v)).1
  have hS_alt : ∀ v, pointwiseStab (S v) ⊓ alternatingGroup β ≤ Hv v :=
    fun v => (Classical.choose_spec (hsmall v)).2.1
  have hex_pair : ∀ v, ∃ a b : β, a ≠ b ∧ a ∉ S v ∧ b ∉ S v := fun v =>
    exists_two_not_mem (S v) (by have := hS_lt v; omega)
  let τ₀ : Fin C.numGates → Equiv.Perm β := fun v =>
    Equiv.swap (Classical.choose (hex_pair v))
      (Classical.choose (Classical.choose_spec (hex_pair v)))
  have hτ₀_swap : ∀ v, ∃ a b, a ≠ b ∧ a ∉ S v ∧ b ∉ S v ∧ τ₀ v = Equiv.swap a b := fun v => by
    have h1 := Classical.choose_spec (hex_pair v)
    have h2 := Classical.choose_spec h1
    exact ⟨_, _, h2.1, h2.2.1, h2.2.2, rfl⟩
  let Φ : Fin C.numGates → Fin C.numGates := fun v => (liftAut (τ₀ v)).1 v
  have hΦ_eq_of_swap : ∀ v a b, a ≠ b → a ∉ S v → b ∉ S v →
      (liftAut (Equiv.swap a b)).1 v = Φ v := by
    intro v a b hab ha hb
    obtain ⟨a₀, b₀, ha₀b₀, ha₀, hb₀, hτ_eq⟩ := hτ₀_swap v
    have hprod_mem : (Equiv.swap a b)⁻¹ * τ₀ v ∈ pointwiseStab (S v) ⊓ alternatingGroup β := by
      refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
      · rw [mem_pointwiseStab]
        intro s hs
        have hsa₀ : s ≠ a₀ := fun h => ha₀ (h ▸ hs)
        have hsb₀ : s ≠ b₀ := fun h => hb₀ (h ▸ hs)
        have hsa : s ≠ a := fun h => ha (h ▸ hs)
        have hsb : s ≠ b := fun h => hb (h ▸ hs)
        rw [Equiv.Perm.mul_apply, Equiv.swap_inv, hτ_eq,
          Equiv.swap_apply_of_ne_of_ne hsa₀ hsb₀, Equiv.swap_apply_of_ne_of_ne hsa hsb]
      · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hτ_eq,
          Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap ha₀b₀]
        norm_num
    have hfix : (liftAut ((Equiv.swap a b)⁻¹ * τ₀ v)).1 v = v := hS_alt v hprod_mem
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply] at hfix
    have := congrArg (liftAut (Equiv.swap a b)).1 hfix
    simpa [Φ] using this.symm
  have hpair_common : ∀ u v : Fin C.numGates, ∃ a b : β, a ≠ b ∧ a ∉ S u ∧ b ∉ S u ∧
      a ∉ S v ∧ b ∉ S v := fun u v => by
    have hcard : (S u ∪ S v).card + 2 ≤ Fintype.card β := by
      have hu := hS_lt u
      have hv := hS_lt v
      have hle := Finset.card_union_le (S u) (S v)
      omega
    obtain ⟨a, b, hab, ha, hb⟩ := exists_two_not_mem (S u ∪ S v) hcard
    simp only [Finset.mem_union, not_or] at ha hb
    exact ⟨a, b, hab, ha.1, hb.1, ha.2, hb.2⟩
  have hΦ_inj : Function.Injective Φ := by
    intro u v heq
    obtain ⟨a, b, hab, hau, hbu, hav, hbv⟩ := hpair_common u v
    rw [← hΦ_eq_of_swap u a b hab hau hbu, ← hΦ_eq_of_swap v a b hab hav hbv] at heq
    exact (liftAut (Equiv.swap a b)).1.injective heq
  let Φ_perm : Equiv.Perm (Fin C.numGates) := Equiv.ofBijective Φ
    ((Fintype.bijective_iff_injective_and_card Φ).2 ⟨hΦ_inj, rfl⟩)
  have hΦ_aut : Φ_perm ∈ C.Aut := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Φ C.outputGate = C.outputGate
      exact (C.mem_Aut.1 (liftAut (τ₀ C.outputGate)).2).1
    · intro u v
      change C.wireMult (Φ u) (Φ v) = C.wireMult u v
      obtain ⟨a, b, hab, hau, hbu, hav, hbv⟩ := hpair_common u v
      rw [← hΦ_eq_of_swap u a b hab hau hbu, ← hΦ_eq_of_swap v a b hab hav hbv]
      exact (C.mem_Aut.1 (liftAut (Equiv.swap a b)).2).2.1 u v
    · intro v R hv
      change C.label (Φ v) = GateLabel.mod R
      exact (C.mem_Aut.1 (liftAut (τ₀ v)).2).2.2.1 v R hv
    · intro v
      change (∃ i, C.label v = GateLabel.input i) ↔ (∃ i, C.label (Φ v) = GateLabel.input i)
      exact (C.mem_Aut.1 (liftAut (τ₀ v)).2).2.2.2 v
  have hΦ_fix_input : ∀ ℓ : TreeLeaves k, Φ_perm (C.inputGate ℓ) = C.inputGate ℓ := by
    intro ℓ
    let v := C.inputGate ℓ
    change Φ v = v
    have hact_v : ∀ π : Equiv.Perm β,
        (liftAut π).1 v = C.inputGate ((blockLiftHom B π).1.1 ℓ) := fun π => by
      have h1 := C.actionHom_inputGate (liftAut π) ℓ
      have h2 : C.actionHom (liftAut π) = (blockLiftHom B π).1.1 := by
        change C.actionHom (C.symAutHom hsym hrig (liftHom π)) = _
        rw [C.actionHom_symAutHom]
        rfl
      rwa [h2] at h1
    by_cases hmem : ℓ ∈ blockLeaves B
    · have hanc : ancestor k ⟨B.level.val + 1, by omega⟩ ℓ = B.parent :=
        mem_blockLeaves.1 hmem
      let u₀ : β := ℓ B.level
      have hu₀_in : u₀ ∈ S v := by
        by_contra hu₀_not
        have hcard : (insert u₀ (S v)).card + 2 ≤ Fintype.card β := by
          have hv := hS_lt v
          have hle := Finset.card_insert_le u₀ (S v)
          omega
        obtain ⟨a, b, hab, ha, hb⟩ := exists_two_not_mem (insert u₀ (S v)) hcard
        simp only [Finset.mem_insert, not_or] at ha hb
        let γ : Equiv.Perm β := Equiv.swap u₀ a * Equiv.swap a b
        have hγ_mem : γ ∈ pointwiseStab (S v) ⊓ alternatingGroup β := by
          refine Subgroup.mem_inf.2 ⟨?_, three_cycle_mem_alt (Ne.symm ha.1) hab⟩
          rw [mem_pointwiseStab]
          intro s hs
          have hus : s ≠ u₀ := fun h => hu₀_not (h ▸ hs)
          have has : s ≠ a := fun h => ha.2 (h ▸ hs)
          have hbs : s ≠ b := fun h => hb.2 (h ▸ hs)
          rw [Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne has hbs, Equiv.swap_apply_of_ne_of_ne hus has]
        have hγ_fix : (liftAut γ).1 v = v := hS_alt v hγ_mem
        rw [hact_v γ] at hγ_fix
        have hℓ_fix : (blockLiftHom B γ).1.1 ℓ = ℓ := C.inputGate_injective hγ_fix
        have hγ_u₀ : γ u₀ = u₀ := by
          have h1 := congrFun hℓ_fix B.level
          rw [blockLiftHom_apply] at h1
          simp only [hanc, ↓reduceIte, Function.update_self] at h1
          exact h1
        have hγ_eval : γ u₀ = a := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
            Equiv.swap_apply_left]
        exact ha.1 (hγ_eval.symm.trans hγ_u₀)
      obtain ⟨a₀, b₀, _, ha₀, hb₀, hτ_eq⟩ := hτ₀_swap v
      have hu₀a₀ : u₀ ≠ a₀ := fun h => ha₀ (h ▸ hu₀_in)
      have hu₀b₀ : u₀ ≠ b₀ := fun h => hb₀ (h ▸ hu₀_in)
      have hτ_fix_u₀ : τ₀ v u₀ = u₀ := by
        rw [hτ_eq]
        exact Equiv.swap_apply_of_ne_of_ne hu₀a₀ hu₀b₀
      dsimp only [Φ]
      rw [hact_v (τ₀ v)]
      congr 1
      funext i
      rw [blockLiftHom_apply]
      simp only [hanc, ↓reduceIte]
      by_cases hi : i = B.level
      · subst hi; simp [hτ_fix_u₀, u₀]
      · simp [Function.update_of_ne hi]
    · dsimp only [Φ]
      rw [hact_v (τ₀ v), blockLiftHom_apply_of_not_mem B (τ₀ v) hmem]
  have hΦ_act_one : C.actionHom ⟨Φ_perm, hΦ_aut⟩ = 1 := by
    apply Equiv.Perm.ext; intro ℓ
    apply C.inputGate_injective
    rw [← C.actionHom_inputGate ⟨Φ_perm, hΦ_aut⟩ ℓ, Equiv.Perm.one_apply]
    exact hΦ_fix_input ℓ
  have hΦ_eq_one : Φ_perm = 1 :=
    congrArg Subtype.val (hrig (hΦ_act_one.trans (map_one C.actionHom).symm))
  have hΦ_id : ∀ v : Fin C.numGates, Φ v = v := fun v => Equiv.Perm.ext_iff.1 hΦ_eq_one v
  have hsupp_S : ∀ v, IsBlockSupport hk B (C.gateStab hsym hrig v) (S v) := by
    intro v
    refine pointwiseStab_le_of_swap_mem fun a b ha hb => ?_
    rw [mem_blockRestrictSubgroup]
    by_cases hab : a = b
    · subst hab
      refine ⟨1, (C.gateStab hsym hrig v).one_mem, ?_⟩
      rw [map_one, Equiv.swap_self]
      rfl
    · refine ⟨blockLiftHom B (Equiv.swap a b), ?_, blockRestrictHom_blockLiftHom hk B _⟩
      exact (hΦ_eq_of_swap v a b hab ha hb).trans (hΦ_id v)
  have hsmall_g : HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig g)) :=
    ⟨S g, hsupp_S g, by simp only [Fintype.card_fin]; have := hS_lt g; omega⟩
  refine ⟨?_, minSupport_isSupport hsmall_g, hsmall_g⟩
  have hsub := minSupport_subset (hsupp_S g)
    (by simp only [Fintype.card_fin]; have := hS_lt g; omega)
  exact (Finset.card_le_card hsub).trans_lt (hS_lt g)

/-- **Lemma 7(1)**: Supports in a `Sym_n`-symmetric rigid circuit are `Sym_n`-equivariant:
`sup(π(g)) = π(sup(g))`. -/
theorem lemma_7_gateSupport_act {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (π : Equiv.Perm ι) (g : Fin C.numGates)
    (hsmall : HasSmallSupport (C.fullGateStab hsym hrig g)) :
    C.gateSupport hsym hrig ((C.symAutHom hsym hrig (Subgroup.topEquiv.symm π)).1 g) =
      (C.gateSupport hsym hrig g).image π := by
  let g' := (C.symAutHom hsym hrig (Subgroup.topEquiv.symm π)).1 g
  have hconj : C.fullGateStab hsym hrig g' =
      (C.fullGateStab hsym hrig g).map (MulAut.conj π).toMonoidHom := by
    ext τ
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change τ ∈ (C.gateStab hsym hrig g').map Subgroup.topEquiv.toMonoidHom ↔
      ∃ σ ∈ (C.gateStab hsym hrig g).map Subgroup.topEquiv.toMonoidHom, π * σ * π⁻¹ = τ
    simp only [Subgroup.mem_map_equiv]
    change (C.symAutHom hsym hrig (Subgroup.topEquiv.symm τ)).1 g' = g' ↔
      ∃ σ, (C.symAutHom hsym hrig (Subgroup.topEquiv.symm σ)).1 g = g ∧ π * σ * π⁻¹ = τ
    constructor
    · intro hτ
      refine ⟨π⁻¹ * τ * π, ?_, by group⟩
      have h1 : Subgroup.topEquiv.symm (π⁻¹ * τ * π) =
          (Subgroup.topEquiv.symm π)⁻¹ * Subgroup.topEquiv.symm τ * Subgroup.topEquiv.symm π :=
        by simp
      rw [h1, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      change ((C.symAutHom hsym hrig (Subgroup.topEquiv.symm π)).1⁻¹ *
        ((C.symAutHom hsym hrig (Subgroup.topEquiv.symm τ)).1 *
          (C.symAutHom hsym hrig (Subgroup.topEquiv.symm π)).1)) g = g
      simp only [Equiv.Perm.mul_apply]
      change _ = g' at hτ
      rw [hτ]
      simp [g']
    · rintro ⟨σ, hσ, rfl⟩
      have h1 : Subgroup.topEquiv.symm (π * σ * π⁻¹) =
          Subgroup.topEquiv.symm π * Subgroup.topEquiv.symm σ * (Subgroup.topEquiv.symm π)⁻¹ :=
        by simp
      rw [h1, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      dsimp only [g']
      simp [Equiv.Perm.mul_apply, hσ]
  rw [C.gateSupport_eq, hconj, minSupport_map_conj hsmall, C.gateSupport_eq]

/-- **Lemma 7(2)**: Blockwise supports in an `Aut(T_n^k)`-symmetric rigid circuit are
`Aut(T_n^k)`-equivariant: `sup_{π(B)}(π(g)) = π(sup_B(g))`. -/
theorem lemma_7_gateBlockSupport_act {m h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (π : treeAut k) (B : TreeBlock k) (g : Fin C.numGates)
    (hsmall : HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig g))) :
    C.gateBlockSupport hk hsym hrig (actBlock hk π B) ((C.symAutHom hsym hrig π).1 g) =
      (C.gateBlockSupport hk hsym hrig B g).image (actBlockElem hk π B) := by
  let g' := (C.symAutHom hsym hrig π).1 g
  have hconj_stab : C.gateStab hsym hrig g' =
      (C.gateStab hsym hrig g).map (MulAut.conj π).toMonoidHom := by
    ext τ
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change (C.symAutHom hsym hrig τ).1 g' = g' ↔
      ∃ σ, (C.symAutHom hsym hrig σ).1 g = g ∧ π * σ * π⁻¹ = τ
    constructor
    · intro hτ
      refine ⟨π⁻¹ * τ * π, ?_, by group⟩
      rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      simp only [Equiv.Perm.mul_apply]
      change _ = g' at hτ
      rw [hτ]
      simp [g']
    · rintro ⟨σ, hσ, rfl⟩
      rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      dsimp only [g']
      simp [Equiv.Perm.mul_apply, hσ]
  have h1 : C.gateBlockSupport hk hsym hrig (actBlock hk π B) g' =
      minSupport ((blockRestrictSubgroup hk B (C.gateStab hsym hrig g)).map
        (MulAut.conj (actBlockElem hk π B)).toMonoidHom) := by
    rw [C.gateBlockSupport_eq, minBlockSupport_eq, hconj_stab, blockRestrictSubgroup_conj]
    rfl
  rw [h1, minSupport_map_conj hsmall, ← minBlockSupport_eq, ← C.gateBlockSupport_eq]

end SupportLemmas

end

end Papers.lipics_icalp_2026_187
