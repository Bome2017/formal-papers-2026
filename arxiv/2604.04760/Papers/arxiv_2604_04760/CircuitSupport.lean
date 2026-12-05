module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04760.CircuitSymmetry
public import Papers.arxiv_2604_04760.SmallIndexSubgroups

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Supports of Gates in Symmetric Rigid Modular Circuits

This module proves the circuit-support theorems from Section 2.2 and Appendix A of
`arXiv:2604.04760` unconditionally under standard Lean axioms:

1. **Unified rigidity-involution upgrade** (`pointwiseStab_le_of_alt_rigid`): given any
   homomorphism `ι : Sym(β) →* Γ` acting on a rigid `Γ`-symmetric circuit `C` with
   `maxOrb_Γ(C) < C(|β|, k)` (`|β| > 8`, `1 ≤ k`, `4 * k ≤ |β| + 3`) and input stabilisers
   admitting supports of size `≤ 1`, Dixon–Mortimer Theorem 5.2B yields `Alt(β \ S_g) ≤ H_g` for
   every gate `g`, and a global circuit involution `ψ` upgrades this by rigidity to
   `Stab•(S_g) ≤ H_g`.
2. **Lemma `lem:supportSizes` (1) & (2)** (`supportSizes_sym`, `supportSizes_nested`), together
   with public `0-sorry` counterexamples (`lem_supportSizes_sym_le_counterexample`,
   `lem_supportSizes_nested_le_counterexample`) showing that the literal non-strict bound
   `maxOrb ≤ C(n, k)` in the paper fails at `k = 1` and requires strict `<`.
3. **Lemma `lem:supportsMoveWithPermutation`** (`supportsMoveWithPermutation_sym`,
   `supportsMoveWithPermutation_nested`) and input-gate support characterisations.
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Unified Rigidity-Involution Support Upgrade -/

section RigidSupportUpgrade

/-- For any homomorphism `ι : Sym(β) →* Γ`, the index of the pullback stabiliser of gate `g` in
`Sym(β)` is at most the `Γ`-orbit size of `g`. -/
theorem gateStab_comap_index_le_orbit {m n : ℕ} (C : ModCircuit m n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    {β : Type*} [Finite β] (ι : Equiv.Perm β →* Γ) (g : C.Gate) :
    ((C.gateStab Γ hsym hrig g).comap (Γ.subtype.comp ι)).index ≤
      (C.gateOrbit Γ hsym hrig g).card := by
  classical
  have : Fintype β := Fintype.ofFinite β
  let H : Subgroup (Equiv.Perm β) := (C.gateStab Γ hsym hrig g).comap (Γ.subtype.comp ι)
  have : Fintype (Equiv.Perm β ⧸ H) := Fintype.ofFinite _
  have : Fintype Γ := Fintype.ofFinite Γ
  have hmem_orb : ∀ π : Equiv.Perm β, C.actGate Γ hsym hrig (ι π) g ∈ C.gateOrbit Γ hsym hrig g :=
    fun π ↦ (C.mem_gateOrbit_iff Γ hsym hrig g _).mpr ⟨ι π, rfl⟩
  let f : Equiv.Perm β ⧸ H → C.gateOrbit Γ hsym hrig g := fun q ↦
    Quotient.liftOn' q (fun π ↦ ⟨C.actGate Γ hsym hrig (ι π) g, hmem_orb π⟩) (fun π₁ π₂ h12 ↦ by
      rw [QuotientGroup.leftRel_apply] at h12
      apply Subtype.ext
      have hstab : C.actGate Γ hsym hrig (ι (π₁⁻¹ * π₂)) g = g := by
        rcases (C.mem_gateStab_iff Γ hsym hrig g _).mp h12 with ⟨hmem, hact⟩
        have heq : (⟨((Γ.subtype.comp ι) (π₁⁻¹ * π₂)), hmem⟩ : Γ) = ι (π₁⁻¹ * π₂) := rfl
        rwa [heq] at hact
      calc C.actGate Γ hsym hrig (ι π₁) g
          = C.actGate Γ hsym hrig (ι π₁) (C.actGate Γ hsym hrig (ι (π₁⁻¹ * π₂)) g) := by
            rw [hstab]
        _ = C.actGate Γ hsym hrig (ι π₁ * ι (π₁⁻¹ * π₂)) g := (C.actGate_mul _ _ _ _ _ _).symm
        _ = C.actGate Γ hsym hrig (ι (π₁ * (π₁⁻¹ * π₂))) g := by rw [← map_mul]
        _ = C.actGate Γ hsym hrig (ι π₂) g := by rw [mul_inv_cancel_left])
  have hinj : Function.Injective f := by
    intro q₁ q₂ h12
    rcases QuotientGroup.mk_surjective q₁ with ⟨π₁, rfl⟩
    rcases QuotientGroup.mk_surjective q₂ with ⟨π₂, rfl⟩
    have heq : C.actGate Γ hsym hrig (ι π₁) g = C.actGate Γ hsym hrig (ι π₂) g :=
      congrArg Subtype.val h12
    apply QuotientGroup.eq.mpr
    change (Γ.subtype.comp ι) (π₁⁻¹ * π₂) ∈ C.gateStab Γ hsym hrig g
    rw [C.mem_gateStab_iff]
    refine ⟨(ι (π₁⁻¹ * π₂)).2, ?_⟩
    have hsub : (⟨((Γ.subtype.comp ι) (π₁⁻¹ * π₂)), (ι (π₁⁻¹ * π₂)).2⟩ : Γ) =
        ι (π₁⁻¹ * π₂) := rfl
    rw [hsub, map_mul, map_inv, C.actGate_mul, ← heq, ← C.actGate_mul, inv_mul_cancel,
      C.actGate_one]
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective f hinj

/-- Unified rigidity-involution support upgrade: if `maxOrb_Γ(C) < C(|β|, k)` with `|β| > 8` and
`1 ≤ k ≤ ⌈|β|/4⌉`, and every input gate stabiliser admits a support of size `≤ 1` in `β`, then
every gate stabiliser pulled back along `ι : Sym(β) →* Γ` admits a support of size `< k`. -/
theorem pointwiseStab_le_of_alt_rigid {m n k : ℕ} (C : ModCircuit m n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    {β : Type*} [Fintype β] (ι : Equiv.Perm β →* Γ)
    (hβ : 8 < Fintype.card β) (hk1 : 1 ≤ k) (hk4 : 4 * k ≤ Fintype.card β + 3)
    (hmax : C.maxOrb Γ hsym hrig < Nat.choose (Fintype.card β) k)
    (hin : ∀ i : Fin n, ∃ S₀ : Finset β, S₀.card ≤ 1 ∧
      IsSupport ((C.gateStab Γ hsym hrig (Sum.inl i)).comap (Γ.subtype.comp ι)) S₀) :
    ∀ g : C.Gate, ∃ S : Finset β, S.card < k ∧
      IsSupport ((C.gateStab Γ hsym hrig g).comap (Γ.subtype.comp ι)) S := by
  classical
  let H : C.Gate → Subgroup (Equiv.Perm β) :=
    fun g ↦ (C.gateStab Γ hsym hrig g).comap (Γ.subtype.comp ι)
  have hact_mem_H : ∀ (g : C.Gate) (π : Equiv.Perm β),
      π ∈ H g ↔ C.actGate Γ hsym hrig (ι π) g = g := by
    intro g π
    constructor
    · intro hπ
      rcases (C.mem_gateStab_iff Γ hsym hrig g _).mp hπ with ⟨hmem, hact⟩
      have heq : (⟨((Γ.subtype.comp ι) π), hmem⟩ : Γ) = ι π := rfl
      rwa [heq] at hact
    · intro hact
      change (Γ.subtype.comp ι) π ∈ C.gateStab Γ hsym hrig g
      rw [C.mem_gateStab_iff]
      exact ⟨(ι π).2, hact⟩
  have hH_idx : ∀ g : C.Gate, (H g).index < Nat.choose (Fintype.card β) k := by
    intro g
    calc (H g).index ≤ (C.gateOrbit Γ hsym hrig g).card :=
          gateStab_comap_index_le_orbit C Γ hsym hrig ι g
      _ ≤ C.maxOrb Γ hsym hrig := C.card_gateOrbit_le_maxOrb Γ hsym hrig g
      _ < Nat.choose (Fintype.card β) k := hmax
  -- Apply Dixon–Mortimer 5.2B to every gate `g`.
  have hDM : ∀ g : C.Gate, ∃ S : Finset β, S.card < k ∧ altPointwiseStab S ≤ H g := fun g ↦ by
    rcases exists_alt_le_of_index_lt_choose hβ hk1 hk4 (hH_idx g) with ⟨S, hSc, hAlt, _⟩
    exact ⟨S, hSc, hAlt⟩
  let S : C.Gate → Finset β := fun g ↦ (hDM g).choose
  have hScard : ∀ g : C.Gate, (S g).card < k := fun g ↦ (hDM g).choose_spec.1
  have hAlt : ∀ g : C.Gate, altPointwiseStab (S g) ≤ H g := fun g ↦ (hDM g).choose_spec.2
  -- Helper: any subset `T ⊆ β` with `T.card + 2 ≤ |β|` admits an odd swap outside `T`.
  have hex_odd : ∀ T : Finset β, T.card + 2 ≤ Fintype.card β →
      ∃ a b : β, a ≠ b ∧ a ∉ T ∧ b ∉ T := by
    intro T hT
    have hcard_c : 2 ≤ Tᶜ.card := by rw [Finset.card_compl]; omega
    rcases Finset.one_lt_card.mp (by omega : 1 < Tᶜ.card) with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, b, hab, Finset.mem_compl.mp ha, Finset.mem_compl.mp hb⟩
  -- For every gate `u`, pick one odd swap outside `S u` to define `ψ u`.
  have hpair_le : ∀ u v : C.Gate, (S u ∪ S v).card + 2 ≤ Fintype.card β := by
    intro u v
    have h1 := Finset.card_union_le (S u) (S v)
    have hu := hScard u
    have hv := hScard v
    omega
  have hex_u : ∀ u : C.Gate, ∃ a b : β, a ≠ b ∧ a ∉ S u ∧ b ∉ S u :=
    fun u ↦ hex_odd (S u) (by have := hScard u; omega)
  let τ : C.Gate → Equiv.Perm β :=
    fun u ↦ Equiv.swap (hex_u u).choose (hex_u u).choose_spec.choose
  have hτ_ne : ∀ u : C.Gate, (hex_u u).choose ≠ (hex_u u).choose_spec.choose :=
    fun u ↦ (hex_u u).choose_spec.choose_spec.1
  have hτ_mem : ∀ u : C.Gate, τ u ∈ pointwiseStab (S u) := fun u ↦
    swap_mem_pointwiseStab (hex_u u).choose_spec.choose_spec.2.1
      (hex_u u).choose_spec.choose_spec.2.2
  have hτ_sign : ∀ u : C.Gate, Equiv.Perm.sign (τ u) = -1 :=
    fun u ↦ Equiv.Perm.sign_swap (hτ_ne u)
  let ψFun : C.Gate → C.Gate := fun u ↦ C.actGate Γ hsym hrig (ι (τ u)) u
  -- Key invariance: ANY odd permutation in `pointwiseStab (S u)` maps `u` to `ψFun u`.
  have hψ_eq_of_odd : ∀ (u : C.Gate) (σ : Equiv.Perm β),
      σ ∈ pointwiseStab (S u) → Equiv.Perm.sign σ = -1 →
      C.actGate Γ hsym hrig (ι σ) u = ψFun u := by
    intro u σ hσ hsign
    have hprod_mem : σ⁻¹ * τ u ∈ altPointwiseStab (S u) := by
      rw [mem_altPointwiseStab_iff]
      refine ⟨mem_pointwiseStab.mp ((pointwiseStab (S u)).mul_mem
        ((pointwiseStab (S u)).inv_mem hσ) (hτ_mem u)), ?_⟩
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hsign, hτ_sign u]
      decide
    have hfix := (hact_mem_H u (σ⁻¹ * τ u)).mp (hAlt u hprod_mem)
    calc C.actGate Γ hsym hrig (ι σ) u
        = C.actGate Γ hsym hrig (ι σ) (C.actGate Γ hsym hrig (ι (σ⁻¹ * τ u)) u) := by rw [hfix]
      _ = C.actGate Γ hsym hrig (ι σ * ι (σ⁻¹ * τ u)) u := (C.actGate_mul _ _ _ _ _ _).symm
      _ = C.actGate Γ hsym hrig (ι (σ * (σ⁻¹ * τ u))) u := by rw [← map_mul]
      _ = ψFun u := by rw [mul_inv_cancel_left]
  -- `ψFun` fixes every input gate `Sum.inl i`.
  have hψ_inl : ∀ i : Fin n, ψFun (Sum.inl i) = Sum.inl i := by
    intro i
    rcases hin i with ⟨S₀, hS₀c, hS₀sup⟩
    have hcard_u : (S (Sum.inl i) ∪ S₀).card + 2 ≤ Fintype.card β := by
      have h1 := Finset.card_union_le (S (Sum.inl i)) S₀
      have h2 := hScard (Sum.inl i)
      omega
    rcases hex_odd (S (Sum.inl i) ∪ S₀) hcard_u with ⟨a, b, hab, ha, hb⟩
    rw [Finset.mem_union, not_or] at ha hb
    have hsw1 : Equiv.swap a b ∈ pointwiseStab (S (Sum.inl i)) :=
      swap_mem_pointwiseStab ha.1 hb.1
    have hsw2 : Equiv.swap a b ∈ pointwiseStab S₀ := swap_mem_pointwiseStab ha.2 hb.2
    have hfix : C.actGate Γ hsym hrig (ι (Equiv.swap a b)) (Sum.inl i) = Sum.inl i :=
      (hact_mem_H (Sum.inl i) (Equiv.swap a b)).mp ((isSupport_iff.mp hS₀sup) hsw2)
    rw [← hψ_eq_of_odd (Sum.inl i) (Equiv.swap a b) hsw1 (Equiv.Perm.sign_swap hab), hfix]
  -- `ψFun` is an involution: `ψFun (ψFun u) = u`.
  have hψ_invol : ∀ u : C.Gate, ψFun (ψFun u) = u := by
    intro u
    rcases hex_odd (S u ∪ S (ψFun u)) (hpair_le u (ψFun u)) with ⟨a, b, hab, ha, hb⟩
    rw [Finset.mem_union, not_or] at ha hb
    have hsw1 : Equiv.swap a b ∈ pointwiseStab (S u) := swap_mem_pointwiseStab ha.1 hb.1
    have hsw2 : Equiv.swap a b ∈ pointwiseStab (S (ψFun u)) := swap_mem_pointwiseStab ha.2 hb.2
    have hsign := Equiv.Perm.sign_swap hab
    calc ψFun (ψFun u)
        = C.actGate Γ hsym hrig (ι (Equiv.swap a b)) (ψFun u) :=
          (hψ_eq_of_odd (ψFun u) (Equiv.swap a b) hsw2 hsign).symm
      _ = C.actGate Γ hsym hrig (ι (Equiv.swap a b))
            (C.actGate Γ hsym hrig (ι (Equiv.swap a b)) u) := by
          rw [hψ_eq_of_odd u (Equiv.swap a b) hsw1 hsign]
      _ = C.actGate Γ hsym hrig (ι (Equiv.swap a b * Equiv.swap a b)) u := by
          rw [map_mul, C.actGate_mul]
      _ = u := by simp [C.actGate_one]
  -- Package `ψFun` as an `Equiv.Perm C.Gate` and prove `C.IsAut ψ`.
  let ψ : Equiv.Perm C.Gate :=
    { toFun := ψFun
      invFun := ψFun
      left_inv := hψ_invol
      right_inv := hψ_invol }
  have hAut : C.IsAut ψ :=
    { map_root := by
        change C.actGate Γ hsym hrig (ι (τ C.root)) C.root = C.root
        rw [C.actGate_eq]
        exact (ModCircuit.isAut_of_mem_autGroup (C.liftAut Γ hsym hrig (ι (τ C.root))).2).map_root
      map_inl := fun i ↦ ⟨i, hψ_inl i⟩
      map_inr := fun j ↦ by
        change ∃ j', C.actGate Γ hsym hrig (ι (τ (Sum.inr j))) (Sum.inr j) = Sum.inr j'
        rw [C.actGate_eq]
        exact (ModCircuit.isAut_of_mem_autGroup
          (C.liftAut Γ hsym hrig (ι (τ (Sum.inr j)))).2).map_inr j
      map_accept := fun j j' hjj' ↦ by
        change C.actGate Γ hsym hrig (ι (τ (Sum.inr j))) (Sum.inr j) = Sum.inr j' at hjj'
        rw [C.actGate_eq] at hjj'
        exact (ModCircuit.isAut_of_mem_autGroup
          (C.liftAut Γ hsym hrig (ι (τ (Sum.inr j)))).2).map_accept j j' hjj'
      map_mult := fun u j j' hjj' ↦ by
        rcases hex_odd (S u ∪ S (Sum.inr j)) (hpair_le u (Sum.inr j)) with ⟨a, b, hab, ha, hb⟩
        rw [Finset.mem_union, not_or] at ha hb
        have hswu : Equiv.swap a b ∈ pointwiseStab (S u) := swap_mem_pointwiseStab ha.1 hb.1
        have hswj : Equiv.swap a b ∈ pointwiseStab (S (Sum.inr j)) :=
          swap_mem_pointwiseStab ha.2 hb.2
        have hsign := Equiv.Perm.sign_swap hab
        have hψu : ψ u = (C.liftAut Γ hsym hrig (ι (Equiv.swap a b))).1 u := by
          change ψFun u = _
          rw [← hψ_eq_of_odd u (Equiv.swap a b) hswu hsign, C.actGate_eq]
        have hψj : (C.liftAut Γ hsym hrig (ι (Equiv.swap a b))).1 (Sum.inr j) = Sum.inr j' := by
          rw [← C.actGate_eq, hψ_eq_of_odd (Sum.inr j) (Equiv.swap a b) hswj hsign]
          exact hjj'
        rw [hψu]
        exact (ModCircuit.isAut_of_mem_autGroup
          (C.liftAut Γ hsym hrig (ι (Equiv.swap a b))).2).map_mult u j j' hψj }
  -- By rigidity, `ψ = 1`!
  have hψ_eq_one : ψ = 1 := by
    let ψAut : C.autGroup := ⟨ψ, ModCircuit.mem_autGroup_iff.mpr hAut⟩
    have hres : C.restrictInputs ψAut = 1 := by
      apply Equiv.Perm.ext
      intro i
      have h1 := C.restrictInputs_spec ψAut i
      have h2 : ψAut.1 (Sum.inl i) = Sum.inl i := hψ_inl i
      rw [h2] at h1
      exact (Sum.inl.inj h1).symm
    have heq : ψAut = 1 := (C.isRigid_iff.mp hrig) (by rw [hres, map_one])
    exact congrArg Subtype.val heq
  -- Upgrade `altPointwiseStab (S g) ≤ H g` to `pointwiseStab (S g) ≤ H g`!
  intro g
  refine ⟨S g, hScard g, ?_⟩
  rw [isSupport_iff]
  intro σ hσ
  by_cases heven : Equiv.Perm.sign σ = 1
  · exact hAlt g (mem_altPointwiseStab_iff.mpr ⟨mem_pointwiseStab.mp hσ,
      Equiv.Perm.mem_alternatingGroup.mpr heven⟩)
  · have hodd : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact absurd h1 heven
      · exact hm1
    rw [hact_mem_H]
    rw [hψ_eq_of_odd g σ hσ hodd]
    change ψ g = g
    rw [hψ_eq_one]
    rfl

end RigidSupportUpgrade

/-! ### Supports of Gates in `Sym_n`-Symmetric Circuits (`lem:supportSizes` (1)) -/

section SymCircuitSupport

/-- The canonical minimal support `supp(g) ⊆ Fin n` of gate `g` in a rigid `Sym_n`-symmetric
circuit (`def:support`). -/
noncomputable def gateSupport {m n : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (g : C.Gate) : Finset (Fin n) :=
  minSupport (C.gateStab ⊤ hsym hrig g)

/-- Unfolding identity for `gateSupport`. -/
theorem gateSupport_eq {m n : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (g : C.Gate) :
    gateSupport C hsym hrig g = minSupport (C.gateStab ⊤ hsym hrig g) := by rfl

/-- The maximum minimal support size `maxSup(C)` over all gates `g ∈ V(C)`. -/
noncomputable def maxSup {m n : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) : ℕ :=
  Finset.univ.sup (fun g : C.Gate ↦ (gateSupport C hsym hrig g).card)

/-- Each gate's minimal support size is at most `maxSup C`. -/
theorem card_gateSupport_le_maxSup {m n : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (g : C.Gate) :
    (gateSupport C hsym hrig g).card ≤ maxSup C hsym hrig :=
  Finset.le_sup (f := fun v : C.Gate ↦ (gateSupport C hsym hrig v).card) (Finset.mem_univ g)

/-- Upper-bound characterization for `maxSup`. -/
theorem maxSup_le_iff {m n s : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) :
    maxSup C hsym hrig ≤ s ↔ ∀ g : C.Gate, (gateSupport C hsym hrig g).card ≤ s := by
  simp [maxSup]

/-- `lem:supportSizes` (1) (sharpened with strict inequality `<`): for `n > 8`, `1 ≤ k`,
`4 * k ≤ n + 3` (in particular `1 ≤ k ≤ n / 4`), if a rigid `Sym_n`-symmetric circuit `C` has
`maxOrb(C) < C(n, k)`, then every gate `g` has a unique minimal support of size `< k`. -/
theorem supportSizes_sym {m n k : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hn : 8 < n) (hk1 : 1 ≤ k) (hk4 : 4 * k ≤ n + 3)
    (hmax : C.maxOrb ⊤ hsym hrig < Nat.choose n k) :
    (∀ g : C.Gate, HasSmallSupport (C.gateStab ⊤ hsym hrig g) ∧
      (gateSupport C hsym hrig g).card < k) ∧
    maxSup C hsym hrig < k := by
  let ι : Equiv.Perm (Fin n) →* (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
    { toFun := fun π ↦ ⟨π, trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcomap_eq : ∀ g : C.Gate,
      (C.gateStab ⊤ hsym hrig g).comap ((⊤ : Subgroup (Equiv.Perm (Fin n))).subtype.comp ι) =
        C.gateStab ⊤ hsym hrig g := by
    intro g; ext π; rfl
  have hin : ∀ i : Fin n, ∃ S₀ : Finset (Fin n), S₀.card ≤ 1 ∧
      IsSupport ((C.gateStab ⊤ hsym hrig (Sum.inl i)).comap
        ((⊤ : Subgroup (Equiv.Perm (Fin n))).subtype.comp ι)) S₀ := by
    intro i
    refine ⟨{i}, by simp, ?_⟩
    rw [hcomap_eq, isSupport_iff]
    intro π hπ
    rw [C.mem_gateStab_iff]
    refine ⟨trivial, ?_⟩
    rw [C.actGate_inl]
    exact congrArg Sum.inl (mem_pointwiseStab.mp hπ i (Finset.mem_singleton_self i))
  have hup := pointwiseStab_le_of_alt_rigid C ⊤ hsym hrig ι (by simpa using hn) hk1
    (by simpa using hk4) (by simpa using hmax) hin
  have hall : ∀ g : C.Gate, HasSmallSupport (C.gateStab ⊤ hsym hrig g) ∧
      (gateSupport C hsym hrig g).card < k := by
    intro g
    rcases hup g with ⟨S, hSc, hSsup⟩
    rw [hcomap_eq] at hSsup
    have h2S : 2 * S.card < Fintype.card (Fin n) := by simp; omega
    have hsmall : HasSmallSupport (C.gateStab ⊤ hsym hrig g) :=
      hasSmallSupport_iff.mpr ⟨S, hSsup, h2S⟩
    have hsub : gateSupport C hsym hrig g ⊆ S := minSupport_subset_of_isSupport hSsup h2S
    exact ⟨hsmall, lt_of_le_of_lt (Finset.card_le_card hsub) hSc⟩
  refine ⟨hall, ?_⟩
  unfold maxSup
  rw [Finset.sup_lt_iff (by omega : 0 < k)]
  intro g _
  exact (hall g).2

/-- Conjugation formula for `gateStab` under the action of `Γ` on gates. -/
theorem gateStab_actGate {m n : ℕ} (C : ModCircuit m n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (π : Γ) (g : C.Gate) :
    C.gateStab Γ hsym hrig (C.actGate Γ hsym hrig π g) =
      (C.gateStab Γ hsym hrig g).map (MulAut.conj π.1).toMonoidHom := by
  ext σ
  rw [C.mem_gateStab_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨hσΓ, hact⟩
    refine ⟨π.1⁻¹ * σ * π.1, ?_, ?_⟩
    · rw [C.mem_gateStab_iff]
      refine ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem π.2) hσΓ) π.2, ?_⟩
      have hsub : (⟨π.1⁻¹ * σ * π.1, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem π.2) hσΓ) π.2⟩ : Γ) =
          π⁻¹ * ⟨σ, hσΓ⟩ * π := rfl
      rw [hsub, C.actGate_mul, C.actGate_mul, hact, ← C.actGate_mul, inv_mul_cancel,
        C.actGate_one]
    · change π.1 * (π.1⁻¹ * σ * π.1) * π.1⁻¹ = σ
      group
  · rintro ⟨τ, hτ, rfl⟩
    rcases (C.mem_gateStab_iff Γ hsym hrig g τ).mp hτ with ⟨hτΓ, hact⟩
    change ∃ h : π.1 * τ * π.1⁻¹ ∈ Γ,
      C.actGate Γ hsym hrig ⟨π.1 * τ * π.1⁻¹, h⟩ (C.actGate Γ hsym hrig π g) =
        C.actGate Γ hsym hrig π g
    refine ⟨Γ.mul_mem (Γ.mul_mem π.2 hτΓ) (Γ.inv_mem π.2), ?_⟩
    have hsub : (⟨π.1 * τ * π.1⁻¹, Γ.mul_mem (Γ.mul_mem π.2 hτΓ) (Γ.inv_mem π.2)⟩ : Γ) =
        π * ⟨τ, hτΓ⟩ * π⁻¹ := rfl
    rw [hsub, ← C.actGate_mul]
    have hcancel : π * ⟨τ, hτΓ⟩ * π⁻¹ * π = π * ⟨τ, hτΓ⟩ := by group
    rw [hcancel, C.actGate_mul, hact]

/-- `lem:supportsMoveWithPermutation` (`Sym_n` case): for every gate `g` having a small support and
every `π ∈ Sym_n`, `supp(π(g)) = π(supp(g))`. -/
theorem supportsMoveWithPermutation_sym {m n : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) {g : C.Gate}
    (hsmall : HasSmallSupport (C.gateStab ⊤ hsym hrig g)) (π : Equiv.Perm (Fin n)) :
    gateSupport C hsym hrig (C.actGate ⊤ hsym hrig ⟨π, trivial⟩ g) =
      (gateSupport C hsym hrig g).image π := by
  unfold gateSupport
  rw [gateStab_actGate C ⊤ hsym hrig ⟨π, trivial⟩ g]
  exact minSupport_conj hsmall π

/-- For `n ≥ 3`, every input gate `Sum.inl i` has unique minimal support `{i}`. -/
theorem gateSupport_inl {m n : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (hn : 3 ≤ n) (i : Fin n) :
    gateSupport C hsym hrig (Sum.inl i) = {i} := by
  have hsup : IsSupport (C.gateStab ⊤ hsym hrig (Sum.inl i)) {i} := by
    rw [isSupport_iff]
    intro π hπ
    rw [C.mem_gateStab_iff]
    refine ⟨trivial, ?_⟩
    rw [C.actGate_inl]
    exact congrArg Sum.inl (mem_pointwiseStab.mp hπ i (Finset.mem_singleton_self i))
  have hsmall_card : 2 * ({i} : Finset (Fin n)).card < Fintype.card (Fin n) := by
    simp; omega
  have hsmall : HasSmallSupport (C.gateStab ⊤ hsym hrig (Sum.inl i)) :=
    hasSmallSupport_iff.mpr ⟨{i}, hsup, hsmall_card⟩
  have hsub : gateSupport C hsym hrig (Sum.inl i) ⊆ {i} :=
    minSupport_subset_of_isSupport hsup hsmall_card
  have hne : (gateSupport C hsym hrig (Sum.inl i)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0sup : IsSupport (C.gateStab ⊤ hsym hrig (Sum.inl i)) ∅ := by
      have hmin : IsSupport (C.gateStab ⊤ hsym hrig (Sum.inl i))
          (gateSupport C hsym hrig (Sum.inl i)) :=
        (isUniqueMinSupport_iff.mp (minSupport_isUniqueMinSupport hsmall)).1
      rwa [hempty] at hmin
    let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [j] at hval
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hi_eq : i.val + 1 = n := by omega
        rw [hi_eq, Nat.mod_self] at hval; omega
    have hsw : Equiv.swap i j ∈ C.gateStab ⊤ hsym hrig (Sum.inl i) :=
      (isSupport_iff.mp h0sup) (mem_pointwiseStab.mpr (by simp))
    rcases (C.mem_gateStab_iff ⊤ hsym hrig (Sum.inl i) (Equiv.swap i j)).mp hsw with ⟨_, hact⟩
    rw [C.actGate_inl, Equiv.swap_apply_left] at hact
    exact hij (Sum.inl.inj hact).symm
  exact Finset.subset_singleton_iff.mp hsub |>.resolve_left (Finset.nonempty_iff_ne_empty.mp hne)

/-- For `n ≥ 3`, `1 ≤ maxSup C`. -/
theorem one_le_maxSup {m n : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (hn : 3 ≤ n) :
    1 ≤ maxSup C hsym hrig := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have h1 : (gateSupport C hsym hrig (Sum.inl i₀)).card = 1 := by
    rw [gateSupport_inl C hsym hrig hn i₀, Finset.card_singleton]
  have hle : (gateSupport C hsym hrig (Sum.inl i₀)).card ≤ maxSup C hsym hrig :=
    Finset.le_sup (f := fun g : C.Gate ↦ (gateSupport C hsym hrig g).card)
      (Finset.mem_univ (Sum.inl i₀))
  omega

/-- Public Case-1 counterexample to the literal non-strict bound `maxOrb ≤ C(n, k)` in
`lem:supportSizes` (1) (`arxiv_version.tex:460`): for every `m ≥ 1` and `n > 8`, taking `k = 1`
(which satisfies `1 ≤ k ≤ n / 4`), there exists a rigid `Sym_n`-symmetric `MOD_m`-circuit `C`
with `maxOrb(C) = C(n, 1) ≤ C(n, 1)`, yet its input gate `Sum.inl 0` has NO support of size `< 1`.
-/
theorem lem_supportSizes_sym_le_counterexample (m n : ℕ) (hn : 8 < n) :
    ∃ (C : ModCircuit m n) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid),
      C.maxOrb ⊤ hsym hrig ≤ Nat.choose n 1 ∧
      ∃ g : C.Gate, ∀ S : Finset (Fin n),
        IsSupport (C.gateStab ⊤ hsym hrig g) S → ¬ S.card < 1 := by
  let C : ModCircuit m n :=
    { numInternal := 1
      root := Sum.inr 0
      accept := fun _ ↦ ∅
      mult := fun u _ ↦ match u with | Sum.inl _ => 1 | Sum.inr _ => 0
      acyclic := by
        let rk : Fin n ⊕ Fin 1 → ℕ | Sum.inl _ => 0 | Sum.inr _ => 1
        refine Subrelation.wf ?_ (InvImage.wf rk wellFounded_lt)
        intro u v h
        cases v with
        | inl _ => exact False.elim h
        | inr j =>
          cases u with
          | inl _ => change 0 < 1; omega
          | inr _ => simp at h }
  have hsym : C.IsSymmetric ⊤ := by
    rw [ModCircuit.isSymmetric_iff]
    intro π _
    let σ : Equiv.Perm C.Gate :=
      { toFun := fun u ↦ match u with | Sum.inl i => Sum.inl (π i) | Sum.inr j => Sum.inr j
        invFun := fun u ↦ match u with | Sum.inl i => Sum.inl (π⁻¹ i) | Sum.inr j => Sum.inr j
        left_inv := fun u ↦ by cases u <;> simp
        right_inv := fun u ↦ by cases u <;> simp }
    have hAut : C.IsAut σ :=
      { map_root := rfl
        map_inl := fun i ↦ ⟨π i, rfl⟩
        map_inr := fun j ↦ ⟨j, rfl⟩
        map_accept := fun j j' h ↦ by cases Sum.inr.inj h; rfl
        map_mult := fun u j j' h ↦ by cases Sum.inr.inj h; cases u <;> rfl }
    refine ⟨⟨σ, ModCircuit.mem_autGroup_iff.mpr hAut⟩, Equiv.Perm.ext fun i ↦ ?_⟩
    have h1 := C.restrictInputs_spec ⟨σ, ModCircuit.mem_autGroup_iff.mpr hAut⟩ i
    exact (Sum.inl.inj h1).symm
  have hrig : C.IsRigid := by
    rw [ModCircuit.isRigid_iff]
    intro σ₁ σ₂ hres
    apply Subtype.ext
    apply Equiv.Perm.ext
    rintro (i | j)
    · have h1 := C.restrictInputs_spec σ₁ i
      have h2 := C.restrictInputs_spec σ₂ i
      rw [h1, h2, hres]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact ((ModCircuit.isAut_of_mem_autGroup σ₁.2).map_root).trans
        ((ModCircuit.isAut_of_mem_autGroup σ₂.2).map_root).symm
  refine ⟨C, hsym, hrig, ?_, Sum.inl ⟨0, by omega⟩, ?_⟩
  · rw [Nat.choose_one_right, C.maxOrb_le_iff]
    intro g
    cases g with
    | inl i =>
      have hsub : C.gateOrbit ⊤ hsym hrig (Sum.inl i) ⊆ Finset.univ.image Sum.inl := by
        intro u hu
        rcases (C.mem_gateOrbit_iff ⊤ hsym hrig (Sum.inl i) u).mp hu with ⟨π, rfl⟩
        rw [C.actGate_inl]
        exact Finset.mem_image_of_mem Sum.inl (Finset.mem_univ _)
      calc (C.gateOrbit ⊤ hsym hrig (Sum.inl i)).card
          ≤ (Finset.univ.image Sum.inl).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    | inr j =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have hsub : C.gateOrbit ⊤ hsym hrig (Sum.inr 0) ⊆ {Sum.inr 0} := by
        intro u hu
        rcases (C.mem_gateOrbit_iff ⊤ hsym hrig (Sum.inr 0) u).mp hu with ⟨π, rfl⟩
        rw [C.actGate_eq, Finset.mem_singleton]
        exact (ModCircuit.isAut_of_mem_autGroup (C.liftAut ⊤ hsym hrig π).2).map_root
      calc (C.gateOrbit ⊤ hsym hrig (Sum.inr 0)).card
          ≤ ({Sum.inr 0} : Finset C.Gate).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ n := by omega
  · intro S hS hlt
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hSe
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only [i₀, i₁] at hval
      omega
    have hsw : Equiv.swap i₀ i₁ ∈ C.gateStab ⊤ hsym hrig (Sum.inl i₀) :=
      (isSupport_iff.mp hS) (mem_pointwiseStab.mpr (by simp))
    rcases (C.mem_gateStab_iff ⊤ hsym hrig (Sum.inl i₀) (Equiv.swap i₀ i₁)).mp hsw with ⟨_, hact⟩
    rw [C.actGate_inl, Equiv.swap_apply_left] at hact
    exact hne (Sum.inl.inj hact).symm

end SymCircuitSupport

/-! ### Blockwise Supports in `Aut(T_n^k)`-Symmetric Circuits (`lem:supportSizes` (2)) -/

section NestedCircuitSupport

variable {h : ℕ} {k : Fin h → ℕ}

/-- The homomorphism `treeAut k →* treeAutSubgroup k` embedding tree automorphisms into the leaf
symmetry group `treeAutSubgroup k ≤ Sym(Fin (treeLeafCount k))`. -/
noncomputable def treeAutSubgroupHom (k : Fin h → ℕ) :
    treeAut k →* treeAutSubgroup k where
  toFun σ := ⟨treeAutToPerm k σ, mem_treeAutSubgroup_iff.mpr ⟨σ, rfl⟩⟩
  map_one' := Subtype.ext (map_one (treeAutToPerm k))
  map_mul' σ₁ σ₂ := Subtype.ext (map_mul (treeAutToPerm k) σ₁ σ₂)

/-- Underlying leaf permutation of `treeAutSubgroupHom`. -/
theorem treeAutSubgroupHom_val (k : Fin h → ℕ) (σ : treeAut k) :
    (treeAutSubgroupHom k σ).1 = treeAutToPerm k σ := by rfl

/-- The leaf-action subgroup `Stab_{Aut(T_n^k)}(B) ≤ Sym(Fin (treeLeafCount k))` fixing block `B`
setwise. -/
noncomputable def treeBlockStabSubgroup (B : TreeBlock k) :
    Subgroup (Equiv.Perm (Fin (treeLeafCount k))) :=
  (treeBlockStab B).map (treeAutToPerm k)

theorem treeBlockStabSubgroup_le_treeAutSubgroup (B : TreeBlock k) :
    treeBlockStabSubgroup B ≤ treeAutSubgroup k := by
  rintro _ ⟨σ, _, rfl⟩
  exact mem_treeAutSubgroup_iff.mpr ⟨σ, rfl⟩

/-- The tree-automorphism stabiliser `Stab_{Aut(T_n^k)}(g) ≤ treeAut k` of a gate `g` in a rigid
`Aut(T_n^k)`-symmetric circuit `C`. -/
noncomputable def gateTreeStab {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid) (g : C.Gate) :
    Subgroup (treeAut k) :=
  (C.gateStab (treeAutSubgroup k) hsym hrig g).comap (treeAutToPerm k)

theorem mem_gateTreeStab_iff {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid) (g : C.Gate) (σ : treeAut k) :
    σ ∈ gateTreeStab C hsym hrig g ↔
      C.actGate (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k σ) g = g := by
  change treeAutToPerm k σ ∈ C.gateStab (treeAutSubgroup k) hsym hrig g ↔ _
  rw [C.mem_gateStab_iff]
  constructor
  · rintro ⟨hmem, hact⟩
    have heq : (⟨treeAutToPerm k σ, hmem⟩ : treeAutSubgroup k) = treeAutSubgroupHom k σ := rfl
    rwa [heq] at hact
  · intro hact
    exact ⟨mem_treeAutSubgroup_iff.mpr ⟨σ, rfl⟩, hact⟩

/-- The block-restricted stabiliser `Stab_{Aut(T_n^k)}(g)|_B ≤ Sym(Fin (k B.level))` of gate `g`
on block `B` (`def:support`, line 389). -/
noncomputable def gateBlockStab {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (g : C.Gate) : Subgroup (Equiv.Perm (Fin (k B.level))) :=
  blockRestriction B (gateTreeStab C hsym hrig g)

/-- Unfolding identity for `gateBlockStab`. -/
theorem gateBlockStab_eq {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (g : C.Gate) :
    gateBlockStab C hsym hrig B g = blockRestriction B (gateTreeStab C hsym hrig g) := by rfl

/-- The canonical minimal `B`-support `supp_B(g) ⊆ Fin (k B.level)` of gate `g` in a rigid
`Aut(T_n^k)`-symmetric circuit `C` (`def:support`). -/
noncomputable def gateBlockSupport {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (g : C.Gate) : Finset (Fin (k B.level)) :=
  minSupport (gateBlockStab C hsym hrig B g)

/-- Unfolding identity for `gateBlockSupport`. -/
theorem gateBlockSupport_eq {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (g : C.Gate) :
    gateBlockSupport C hsym hrig B g = minSupport (gateBlockStab C hsym hrig B g) := by rfl

/-- The maximum minimal `B`-support size `maxSup_B(C)` over all gates `g ∈ V(C)`. -/
noncomputable def maxSupBlock {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid) (B : TreeBlock k) : ℕ :=
  Finset.univ.sup (fun g : C.Gate ↦ (gateBlockSupport C hsym hrig B g).card)

/-- Each gate's minimal `B`-support size is at most `maxSupBlock C B`. -/
theorem card_gateBlockSupport_le_maxSupBlock {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (g : C.Gate) :
    (gateBlockSupport C hsym hrig B g).card ≤ maxSupBlock C hsym hrig B :=
  Finset.le_sup (f := fun v : C.Gate ↦ (gateBlockSupport C hsym hrig B v).card) (Finset.mem_univ g)

/-- A `treeAutSubgroup k`-symmetric circuit is automatically `treeBlockStabSubgroup B`-symmetric. -/
theorem isSymmetric_treeBlockStabSubgroup {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (B : TreeBlock k) :
    C.IsSymmetric (treeBlockStabSubgroup B) := by
  rw [ModCircuit.isSymmetric_iff]
  intro π hπ
  exact (C.isSymmetric_iff.mp hsym) π (treeBlockStabSubgroup_le_treeAutSubgroup B hπ)

/-- `lem:supportSizes` (2) (sharpened with strict inequality `<`): for any block `B` with
`|B| > 8` and `1 ≤ kB` with `4 * kB ≤ |B| + 3` (in particular `1 ≤ kB ≤ |B| / 4`), if a rigid
`Aut(T_n^k)`-symmetric circuit `C` satisfies `maxOrb_{Stab(B)}(C) < C(|B|, kB)`, then every gate
`g` has a unique minimal `B`-support `supp_B(g)` of size `< kB`. -/
theorem supportSizes_nested {m kB : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid) (B : TreeBlock k)
    (hB : 8 < k B.level) (hk1 : 1 ≤ kB) (hk4 : 4 * kB ≤ k B.level + 3)
    (hmax : C.maxOrb (treeBlockStabSubgroup B) (isSymmetric_treeBlockStabSubgroup C hsym B) hrig <
      Nat.choose (k B.level) kB) :
    (∀ g : C.Gate, HasSmallSupport (gateBlockStab C hsym hrig B g) ∧
      IsBlockSupport B (gateTreeStab C hsym hrig g) (gateBlockSupport C hsym hrig B g) ∧
      (gateBlockSupport C hsym hrig B g).card < kB) ∧
    maxSupBlock C hsym hrig B < kB := by
  let ΓB := treeBlockStabSubgroup B
  have hsymB : C.IsSymmetric ΓB := isSymmetric_treeBlockStabSubgroup C hsym B
  let ι : Equiv.Perm (Fin (k B.level)) →* ΓB :=
    { toFun := fun π ↦ ⟨treeAutToPerm k (treeBlockLift B π).1,
        ⟨(treeBlockLift B π).1, (treeBlockLift B π).2, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun π₁ π₂ ↦ Subtype.ext (by simp) }
  -- Input gates have supports of size `≤ 1` under `treeBlockLift B`.
  have hin : ∀ i : Fin (treeLeafCount k), ∃ S₀ : Finset (Fin (k B.level)), S₀.card ≤ 1 ∧
      IsSupport ((C.gateStab ΓB hsymB hrig (Sum.inl i)).comap (ΓB.subtype.comp ι)) S₀ := by
    intro i
    by_cases hi : i ∈ blockLeaves B
    · rcases mem_blockLeaves_iff.mp hi with ⟨c, hc⟩
      refine ⟨{c}, by simp, ?_⟩
      rw [isSupport_iff]
      intro π hπ
      change (ΓB.subtype.comp ι) π ∈ C.gateStab ΓB hsymB hrig (Sum.inl i)
      rw [C.mem_gateStab_iff]
      refine ⟨(ι π).2, ?_⟩
      rw [C.actGate_inl]
      apply congrArg Sum.inl
      exact (treeAutToPerm_treeBlockLift_fix_iff B π hc).mpr
        (mem_pointwiseStab.mp hπ c (Finset.mem_singleton_self c))
    · refine ⟨∅, by simp, ?_⟩
      rw [isSupport_iff]
      intro π _
      change (ΓB.subtype.comp ι) π ∈ C.gateStab ΓB hsymB hrig (Sum.inl i)
      rw [C.mem_gateStab_iff]
      refine ⟨(ι π).2, ?_⟩
      rw [C.actGate_inl]
      exact congrArg Sum.inl (treeAutToPerm_treeBlockLift_of_not_mem B π hi)
  have hup := pointwiseStab_le_of_alt_rigid C ΓB hsymB hrig ι (by simpa using hB) hk1
    (by simpa using hk4) (by simpa using hmax) hin
  -- `actGate` for `ΓB` coincides with `actGate` for `treeAutSubgroup k` by rigidity.
  have hact_eq : ∀ (σ : treeBlockStab B) (g : C.Gate),
      C.actGate ΓB hsymB hrig ⟨treeAutToPerm k σ.1, ⟨σ.1, σ.2, rfl⟩⟩ g =
        C.actGate (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k σ.1) g := by
    intro σ g
    rw [C.actGate_eq, C.actGate_eq]
    have hlift_eq : C.liftAut ΓB hsymB hrig ⟨treeAutToPerm k σ.1, ⟨σ.1, σ.2, rfl⟩⟩ =
        C.liftAut (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k σ.1) := by
      apply C.isRigid_iff.mp hrig
      rw [C.restrictInputs_liftAut, C.restrictInputs_liftAut]
      rfl
    rw [hlift_eq]
  have hall : ∀ g : C.Gate, HasSmallSupport (gateBlockStab C hsym hrig B g) ∧
      IsBlockSupport B (gateTreeStab C hsym hrig g) (gateBlockSupport C hsym hrig B g) ∧
      (gateBlockSupport C hsym hrig B g).card < kB := by
    intro g
    rcases hup g with ⟨S, hSc, hSsup⟩
    have hS_block : IsSupport (gateBlockStab C hsym hrig B g) S := by
      rw [isSupport_iff]
      intro π hπ
      have hmem := (isSupport_iff.mp hSsup) hπ
      rcases (C.mem_gateStab_iff ΓB hsymB hrig g _).mp hmem with ⟨_, hact⟩
      have hact' : C.actGate (treeAutSubgroup k) hsym hrig
          (treeAutSubgroupHom k (treeBlockLift B π).1) g = g := by
        rw [← hact_eq (treeBlockLift B π) g]
        exact hact
      rw [gateBlockStab, mem_blockRestriction_iff]
      refine ⟨treeBlockLift B π, ?_, treeBlockRestrict_treeBlockLift B π⟩
      exact (mem_gateTreeStab_iff C hsym hrig g _).mpr hact'
    have h2S : 2 * S.card < Fintype.card (Fin (k B.level)) := by simp; omega
    have hsmall : HasSmallSupport (gateBlockStab C hsym hrig B g) :=
      hasSmallSupport_iff.mpr ⟨S, hS_block, h2S⟩
    have hmin_sup : IsSupport (gateBlockStab C hsym hrig B g) (gateBlockSupport C hsym hrig B g) :=
      (isUniqueMinSupport_iff.mp (minSupport_isUniqueMinSupport hsmall)).1
    have hsub : gateBlockSupport C hsym hrig B g ⊆ S := minSupport_subset_of_isSupport hS_block h2S
    exact ⟨hsmall, (isBlockSupport_iff B _ _).mpr hmin_sup,
      lt_of_le_of_lt (Finset.card_le_card hsub) hSc⟩
  refine ⟨hall, ?_⟩
  unfold maxSupBlock
  rw [Finset.sup_lt_iff (by omega : 0 < kB)]
  intro g _
  exact (hall g).2.2

/-- Conjugation formula for `gateBlockStab` under any `σ ∈ treeBlockStab B`. -/
theorem gateBlockStab_actGate {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (σ : treeBlockStab B) (g : C.Gate) :
    gateBlockStab C hsym hrig B (C.actGate (treeAutSubgroup k) hsym hrig
        (treeAutSubgroupHom k σ.1) g) =
      (gateBlockStab C hsym hrig B g).map (MulAut.conj (treeBlockRestrict B σ)).toMonoidHom := by
  ext π
  simp only [gateBlockStab, mem_blockRestriction_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨treeBlockRestrict B (σ⁻¹ * τ * σ), ⟨σ⁻¹ * τ * σ, ?_, rfl⟩, ?_⟩
    · rw [mem_gateTreeStab_iff]
      have hτg : C.actGate (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k τ.1)
          (C.actGate (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k σ.1) g) =
          C.actGate (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k σ.1) g :=
        (mem_gateTreeStab_iff C hsym hrig _ τ.1).mp hτ
      have hmul : treeAutSubgroupHom k (σ⁻¹ * τ * σ).1 =
          (treeAutSubgroupHom k σ.1)⁻¹ * treeAutSubgroupHom k τ.1 *
            treeAutSubgroupHom k σ.1 := by
        simp [map_mul, map_inv]
      rw [hmul, C.actGate_mul, C.actGate_mul, hτg, ← C.actGate_mul, inv_mul_cancel,
        C.actGate_one]
    · change treeBlockRestrict B σ * treeBlockRestrict B (σ⁻¹ * τ * σ) *
        (treeBlockRestrict B σ)⁻¹ = treeBlockRestrict B τ
      rw [map_mul, map_mul, map_inv]
      group
  · rintro ⟨ρ, ⟨τ, hτ, rfl⟩, rfl⟩
    refine ⟨σ * τ * σ⁻¹, ?_, ?_⟩
    · rw [mem_gateTreeStab_iff]
      have hτg : C.actGate (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k τ.1) g = g :=
        (mem_gateTreeStab_iff C hsym hrig g τ.1).mp hτ
      have hmul : treeAutSubgroupHom k (σ * τ * σ⁻¹).1 =
          treeAutSubgroupHom k σ.1 * treeAutSubgroupHom k τ.1 *
            (treeAutSubgroupHom k σ.1)⁻¹ := by
        simp [map_mul, map_inv]
      rw [hmul, ← C.actGate_mul]
      have hcancel : treeAutSubgroupHom k σ.1 * treeAutSubgroupHom k τ.1 *
          (treeAutSubgroupHom k σ.1)⁻¹ * treeAutSubgroupHom k σ.1 =
          treeAutSubgroupHom k σ.1 * treeAutSubgroupHom k τ.1 := by group
      rw [hcancel, C.actGate_mul, hτg]
    · change treeBlockRestrict B (σ * τ * σ⁻¹) =
        treeBlockRestrict B σ * treeBlockRestrict B τ * (treeBlockRestrict B σ)⁻¹
      rw [map_mul, map_mul, map_inv]

/-- `lem:supportsMoveWithPermutation` (`Aut(T_n^k)` block-stabiliser case): for any
`σ ∈ Stab_{Aut(T_n^k)}(B)` and gate `g` having a small `B`-support,
`supp_B(σ(g)) = (σ|_B)(supp_B(g))`. -/
theorem supportsMoveWithPermutation_nested {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) {g : C.Gate} (hsmall : HasSmallSupport (gateBlockStab C hsym hrig B g))
    (σ : treeBlockStab B) :
    gateBlockSupport C hsym hrig B
        (C.actGate (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k σ.1) g) =
      (gateBlockSupport C hsym hrig B g).image (treeBlockRestrict B σ) := by
  unfold gateBlockSupport
  rw [gateBlockStab_actGate C hsym hrig B σ g]
  exact minSupport_conj hsmall (treeBlockRestrict B σ)

/-- For any block `B` with `|B| ≥ 3` and any leaf `i ∈ L_0(B.node c)`, the unique minimal
`B`-support of the input gate `Sum.inl i` is `{c}`. -/
theorem gateBlockSupport_inl {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hB3 : 3 ≤ k B.level) {c : Fin (k B.level)}
    {i : Fin (treeLeafCount k)} (hi : i ∈ subtreeLeaves (B.node c)) :
    gateBlockSupport C hsym hrig B (Sum.inl i) = {c} := by
  have hsup : IsSupport (gateBlockStab C hsym hrig B (Sum.inl i)) {c} := by
    rw [isSupport_iff]
    intro π hπ
    rw [gateBlockStab, mem_blockRestriction_iff]
    refine ⟨treeBlockLift B π, ?_, treeBlockRestrict_treeBlockLift B π⟩
    rw [mem_gateTreeStab_iff, C.actGate_inl]
    apply congrArg Sum.inl
    exact (treeAutToPerm_treeBlockLift_fix_iff B π hi).mpr
      (mem_pointwiseStab.mp hπ c (Finset.mem_singleton_self c))
  have hsmall_card : 2 * ({c} : Finset (Fin (k B.level))).card <
      Fintype.card (Fin (k B.level)) := by simp; omega
  have hsmall : HasSmallSupport (gateBlockStab C hsym hrig B (Sum.inl i)) :=
    hasSmallSupport_iff.mpr ⟨{c}, hsup, hsmall_card⟩
  have hsub : gateBlockSupport C hsym hrig B (Sum.inl i) ⊆ {c} :=
    minSupport_subset_of_isSupport hsup hsmall_card
  have hne : (gateBlockSupport C hsym hrig B (Sum.inl i)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0sup : IsSupport (gateBlockStab C hsym hrig B (Sum.inl i)) ∅ := by
      have hmin : IsSupport (gateBlockStab C hsym hrig B (Sum.inl i))
          (gateBlockSupport C hsym hrig B (Sum.inl i)) :=
        (isUniqueMinSupport_iff.mp (minSupport_isUniqueMinSupport hsmall)).1
      rwa [hempty] at hmin
    let d : Fin (k B.level) := ⟨(c.val + 1) % k B.level, Nat.mod_lt _ (by omega)⟩
    have hcd : c ≠ d := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [d] at hval
      by_cases hlt : c.val + 1 < k B.level
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hc_eq : c.val + 1 = k B.level := by omega
        rw [hc_eq, Nat.mod_self] at hval; omega
    have hsw : Equiv.swap c d ∈ gateBlockStab C hsym hrig B (Sum.inl i) :=
      (isSupport_iff.mp h0sup) (mem_pointwiseStab.mpr (by simp))
    rw [gateBlockStab, mem_blockRestriction_iff] at hsw
    rcases hsw with ⟨σ, hσ, hσres⟩
    have hact : C.actGate (treeAutSubgroup k) hsym hrig (treeAutSubgroupHom k σ.1) (Sum.inl i) =
        Sum.inl i := (mem_gateTreeStab_iff C hsym hrig (Sum.inl i) σ.1).mp hσ
    rw [C.actGate_inl] at hact
    have hfix : treeAutToPerm k σ.1 i = i := Sum.inl.inj hact
    have hm : i ∈ subtreeLeaves (B.node d) := by
      have h1 := (mem_subtreeLeaves_map_iff B σ c i).mpr hi
      rw [hfix, hσres, Equiv.swap_apply_left] at h1
      exact h1
    exact Finset.disjoint_left.mp (subtreeLeaves_disjoint B hcd) hi hm
  exact (Finset.subset_singleton_iff.mp hsub).resolve_left (Finset.nonempty_iff_ne_empty.mp hne)

/-- If all branching factors are positive and `|B| ≥ 3`, then `1 ≤ maxSupBlock C B`. -/
theorem one_le_maxSupBlock {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (hkpos : ∀ j : Fin h, 0 < k j) (B : TreeBlock k) (hB3 : 3 ≤ k B.level) :
    1 ≤ maxSupBlock C hsym hrig B := by
  let c₀ : Fin (k B.level) := ⟨0, by omega⟩
  rcases subtreeLeaves_nonempty hkpos (B.node c₀) with ⟨i, hi⟩
  have h1 : (gateBlockSupport C hsym hrig B (Sum.inl i)).card = 1 := by
    rw [gateBlockSupport_inl C hsym hrig B hB3 hi, Finset.card_singleton]
  have hle : (gateBlockSupport C hsym hrig B (Sum.inl i)).card ≤ maxSupBlock C hsym hrig B :=
    Finset.le_sup (f := fun g : C.Gate ↦ (gateBlockSupport C hsym hrig B g).card)
      (Finset.mem_univ (Sum.inl i))
  omega

/-- Public Case-1 counterexample to the literal non-strict bound `maxOrb_{Stab(B)}(C) ≤ C(|B|, k_B)`
in `lem:supportSizes` (2) (`arxiv_version.tex:462`): for every `m ≥ 1` and `n > 8`, taking `h = 1`,
`k = fun _ ↦ n`, `kB = 1` (`1 ≤ kB ≤ n / 4`), and the unique block `B`, there exists a rigid
`Aut(T_n^k)`-symmetric `MOD_m`-circuit `C` with `maxOrb_{Stab(B)}(C) ≤ C(|B|, 1)`, yet its input
gate `Sum.inl 0` has NO `B`-support of size `< 1`. -/
theorem lem_supportSizes_nested_le_counterexample (m n : ℕ) (hn : 8 < n) :
    let k : Fin 1 → ℕ := fun _ ↦ n
    let B : TreeBlock k := ⟨0, fun r ↦ absurd r.2 (by have := r.1.isLt; omega)⟩
    ∃ (C : ModCircuit m (treeLeafCount k))
      (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid),
      C.maxOrb (treeBlockStabSubgroup B) (isSymmetric_treeBlockStabSubgroup C hsym B) hrig ≤
        Nat.choose (k B.level) 1 ∧
      ∃ g : C.Gate, ∀ S : Finset (Fin (k B.level)),
        IsBlockSupport B (gateTreeStab C hsym hrig g) S → ¬ S.card < 1 := by
  intro k B
  let C : ModCircuit m (treeLeafCount k) :=
    { numInternal := 1
      root := Sum.inr 0
      accept := fun _ ↦ ∅
      mult := fun u _ ↦ match u with | Sum.inl _ => 1 | Sum.inr _ => 0
      acyclic := by
        let rk : Fin (treeLeafCount k) ⊕ Fin 1 → ℕ | Sum.inl _ => 0 | Sum.inr _ => 1
        refine Subrelation.wf ?_ (InvImage.wf rk wellFounded_lt)
        intro u v h
        cases v with
        | inl _ => exact False.elim h
        | inr j =>
          cases u with
          | inl _ => change 0 < 1; omega
          | inr _ => simp at h }
  have hsym : C.IsSymmetric (treeAutSubgroup k) := by
    rw [ModCircuit.isSymmetric_iff]
    intro π _
    let σ : Equiv.Perm C.Gate :=
      { toFun := fun u ↦ match u with | Sum.inl i => Sum.inl (π i) | Sum.inr j => Sum.inr j
        invFun := fun u ↦ match u with | Sum.inl i => Sum.inl (π⁻¹ i) | Sum.inr j => Sum.inr j
        left_inv := fun u ↦ by cases u <;> simp
        right_inv := fun u ↦ by cases u <;> simp }
    have hAut : C.IsAut σ :=
      { map_root := rfl
        map_inl := fun i ↦ ⟨π i, rfl⟩
        map_inr := fun j ↦ ⟨j, rfl⟩
        map_accept := fun j j' h ↦ by cases Sum.inr.inj h; rfl
        map_mult := fun u j j' h ↦ by cases Sum.inr.inj h; cases u <;> rfl }
    refine ⟨⟨σ, ModCircuit.mem_autGroup_iff.mpr hAut⟩, Equiv.Perm.ext fun i ↦ ?_⟩
    have h1 := C.restrictInputs_spec ⟨σ, ModCircuit.mem_autGroup_iff.mpr hAut⟩ i
    exact (Sum.inl.inj h1).symm
  have hrig : C.IsRigid := by
    rw [ModCircuit.isRigid_iff]
    intro σ₁ σ₂ hres
    apply Subtype.ext
    apply Equiv.Perm.ext
    rintro (i | j)
    · have h1 := C.restrictInputs_spec σ₁ i
      have h2 := C.restrictInputs_spec σ₂ i
      rw [h1, h2, hres]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact ((ModCircuit.isAut_of_mem_autGroup σ₁.2).map_root).trans
        ((ModCircuit.isAut_of_mem_autGroup σ₂.2).map_root).symm
  have hleaf : treeLeafCount k = n := by rw [treeLeafCount_eq_prod]; simp [k]
  let c₀ : Fin (k B.level) := ⟨0, by simp [k, B]; omega⟩
  have hkpos : ∀ j : Fin 1, 0 < k j := fun _ ↦ by simp [k]; omega
  rcases subtreeLeaves_nonempty hkpos (B.node c₀) with ⟨i₀, hi₀⟩
  refine ⟨C, hsym, hrig, ?_, Sum.inl i₀, ?_⟩
  · rw [Nat.choose_one_right, C.maxOrb_le_iff]
    intro g
    cases g with
    | inl i =>
      have hsub : C.gateOrbit (treeBlockStabSubgroup B)
          (isSymmetric_treeBlockStabSubgroup C hsym B) hrig (Sum.inl i) ⊆
          Finset.univ.image Sum.inl := by
        intro u hu
        rcases (C.mem_gateOrbit_iff _ _ hrig (Sum.inl i) u).mp hu with ⟨π, rfl⟩
        rw [C.actGate_inl]
        exact Finset.mem_image_of_mem Sum.inl (Finset.mem_univ _)
      calc (C.gateOrbit _ _ hrig (Sum.inl i)).card
          ≤ (Finset.univ.image Sum.inl).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (treeLeafCount k))).card := Finset.card_image_le
        _ = k B.level := by simp [hleaf, k, B]
    | inr j =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have hsub : C.gateOrbit (treeBlockStabSubgroup B)
          (isSymmetric_treeBlockStabSubgroup C hsym B) hrig (Sum.inr 0) ⊆ {Sum.inr 0} := by
        intro u hu
        rcases (C.mem_gateOrbit_iff _ _ hrig (Sum.inr 0) u).mp hu with ⟨π, rfl⟩
        rw [C.actGate_eq, Finset.mem_singleton]
        exact (ModCircuit.isAut_of_mem_autGroup (C.liftAut _ _ hrig π).2).map_root
      calc (C.gateOrbit _ _ hrig (Sum.inr 0)).card
          ≤ ({Sum.inr 0} : Finset C.Gate).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ k B.level := by simp [k, B]; omega
  · intro S hS hlt
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsupp := gateBlockSupport_inl C hsym hrig B (by simp [k, B]; omega) hi₀
    have hsub : gateBlockSupport C hsym hrig B (Sum.inl i₀) ⊆ S :=
      minSupport_subset_of_isSupport ((isBlockSupport_iff B _ _).mp hS)
        (by rw [hSe]; simp [k, B]; omega)
    rw [hsupp, hSe] at hsub
    exact Finset.notMem_empty c₀ (hsub (Finset.mem_singleton_self c₀))

end NestedCircuitSupport

end Papers.arxiv_2604_04760

end
