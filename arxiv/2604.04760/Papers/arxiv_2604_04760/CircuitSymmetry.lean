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

public import Papers.arxiv_2604_04760.BinomialPeriod
public import Papers.arxiv_2604_04760.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Quotient

/-!
# Symmetric Circuit Semantics, Rigidification, and Nested Tree Automorphisms

Formalizes:
- Lemma `lem:symmetricCircuitSemantics` (Section 2.2 / Appendix A): equivariance of gate
  evaluation under circuit automorphisms.
- Lemma `lem:rigidification` (Appendix A) together with its three constituent claims: quotienting
  by `Stab_in` yields a rigid `Γ`-symmetric `MOD_m`-circuit computing the same function with
  `|C'| ≤ |C|`.
- Properties of `Aut(T_n^k)`: faithfulness of the leaf action, rigid block-permutation lifting
  `treeBlockLift`, and equivariance of `liftBlockAssign` under `treeBlockStab B`.
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Symmetric circuit semantics (`lem:symmetricCircuitSemantics`) -/

section Semantics

variable {m n : ℕ}

/-- Every circuit automorphism preserves `gateDepth`. -/
theorem ModCircuit.gateDepth_aut (C : ModCircuit m n) (σ : C.autGroup) (g : C.Gate) :
    C.gateDepth (σ.1 g) = C.gateDepth g := by
  induction g using C.acyclic.induction with
  | h g ih =>
    cases g with
    | inl i =>
      rw [C.restrictInputs_spec σ i, C.gateDepth_inl, C.gateDepth_inl]
    | inr j =>
      rcases (ModCircuit.isAut_of_mem_autGroup σ.2).map_inr j with ⟨j', hj'⟩
      rw [hj', C.gateDepth_inr, C.gateDepth_inr]
      apply le_antisymm
      · apply Finset.sup_le
        intro u' _
        by_cases hpos : 0 < C.mult u' j'
        · simp only [hpos, ↓reduceIte]
          set u := σ.1⁻¹ u'
          have hu' : σ.1 u = u' := σ.1.apply_symm_apply u'
          have hmult : C.mult u j = C.mult u' j' := by
            have := (ModCircuit.isAut_of_mem_autGroup σ.2).map_mult u j j' hj'
            rw [hu'] at this
            exact this.symm
          have hpos_u : 0 < C.mult u j := by omega
          have hih : C.gateDepth u' = C.gateDepth u := by
            rw [← hu']
            exact ih u hpos_u
          rw [hih]
          have hle := Finset.le_sup (f := fun w : C.Gate ↦
            if 0 < C.mult w j then C.gateDepth w + 1 else 0) (Finset.mem_univ u)
          simpa [hpos_u] using hle
        · simp [hpos]
      · apply Finset.sup_le
        intro u _
        by_cases hpos : 0 < C.mult u j
        · simp only [hpos, ↓reduceIte]
          have hmult : C.mult (σ.1 u) j' = C.mult u j :=
            (ModCircuit.isAut_of_mem_autGroup σ.2).map_mult u j j' hj'
          have hpos' : 0 < C.mult (σ.1 u) j' := by omega
          have hih : C.gateDepth (σ.1 u) = C.gateDepth u := ih u hpos
          rw [← hih]
          have hle := Finset.le_sup (f := fun w : C.Gate ↦
            if 0 < C.mult w j' then C.gateDepth w + 1 else 0) (Finset.mem_univ (σ.1 u))
          simpa [hpos'] using hle
        · simp [hpos]

/-- Equivariance of gate evaluation under any circuit automorphism `σ ∈ Aut(C)`. -/
theorem ModCircuit.evalGate_aut (C : ModCircuit m n) (σ : C.autGroup)
    (x : Fin n → Bool) (g : C.Gate) :
    C.evalGate x g = C.evalGate (fun i ↦ x ((C.restrictInputs σ)⁻¹ i)) (σ.1 g) := by
  induction g using C.acyclic.induction with
  | h g ih =>
    cases g with
    | inl i =>
      rw [C.restrictInputs_spec σ i, C.evalGate_inl, C.evalGate_inl]
      simp
    | inr j =>
      rcases (ModCircuit.isAut_of_mem_autGroup σ.2).map_inr j with ⟨j', hj'⟩
      rw [hj', C.evalGate_inr, C.evalGate_inr]
      rw [(ModCircuit.isAut_of_mem_autGroup σ.2).map_accept j j' hj']
      congr 3
      conv_rhs => rw [← Equiv.sum_comp σ.1]
      apply Finset.sum_congr rfl
      intro u _
      have hmult : C.mult (σ.1 u) j' = C.mult u j :=
        (ModCircuit.isAut_of_mem_autGroup σ.2).map_mult u j j' hj'
      rw [hmult]
      by_cases hpos : 0 < C.mult u j
      · rw [ih u hpos]
      · have hz : C.mult u j = 0 := Nat.eq_zero_of_not_pos hpos
        simp [hz]

/-- Lemma `lem:symmetricCircuitSemantics`: in a rigid `Γ`-symmetric circuit `C`, for every
assignment `x`, gate `g`, and `π ∈ Γ`,
`g(x_1, ..., x_n) = (π g)(x_{π⁻¹(1)}, ..., x_{π⁻¹(n)})`. -/
theorem symmetricCircuitSemantics (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (x : Fin n → Bool) (g : C.Gate) (π : Γ) :
    C.evalGate x g = C.evalGate (fun i ↦ x (π.1⁻¹ i)) (C.actGate Γ hsym hrig π g) := by
  have h := C.evalGate_aut (C.liftAut Γ hsym hrig π) x g
  rw [C.restrictInputs_liftAut, ← C.actGate_eq] at h
  exact h

/-- Corollary: a `Γ`-symmetric circuit computes a `Γ`-symmetric Boolean function. -/
theorem ModCircuit.eval_isFunSymmetric (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) : IsFunSymmetric Γ C.eval := by
  rw [isFunSymmetric_iff]
  intro π hπ x
  rcases (C.isSymmetric_iff.mp hsym) π hπ with ⟨σ, hσ⟩
  have h := C.evalGate_aut σ x C.root
  rw [hσ, (ModCircuit.isAut_of_mem_autGroup σ.2).map_root] at h
  rw [C.eval_eq, C.eval_eq]
  exact h.symm

/-- Corollary: in a rigid `Γ`-symmetric circuit, the function computed by gate `g` is
`Stab_Γ(g)`-symmetric. -/
theorem ModCircuit.evalGate_isFunSymmetric_stab (C : ModCircuit m n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (g : C.Gate) :
    IsFunSymmetric (C.gateStab Γ hsym hrig g) (fun x ↦ C.evalGate x g) := by
  rw [isFunSymmetric_iff]
  intro π hπ_stab x
  rcases (C.mem_gateStab_iff Γ hsym hrig g π).mp hπ_stab with ⟨hπ, hg⟩
  have h := symmetricCircuitSemantics C Γ hsym hrig x g ⟨π, hπ⟩
  rw [hg] at h
  exact h.symm

end Semantics

/-! ### Rigidification (`lem:rigidification`, Appendix A) -/

section Rigidification

variable {m n : ℕ}

/-- The input-fixing automorphism subgroup `Stab_in ≤ Aut(C)` of circuit `C`. -/
noncomputable def ModCircuit.stabIn (C : ModCircuit m n) : Subgroup C.autGroup :=
  C.restrictInputs.ker

theorem ModCircuit.mem_stabIn_iff (C : ModCircuit m n) {σ : C.autGroup} :
    σ ∈ C.stabIn ↔ C.restrictInputs σ = 1 :=
  Iff.rfl

theorem ModCircuit.stabIn_fixes_inl (C : ModCircuit m n) {σ : C.autGroup}
    (hσ : σ ∈ C.stabIn) (i : Fin n) : σ.1 (Sum.inl i) = Sum.inl i := by
  rw [C.restrictInputs_spec σ i, hσ]
  rfl

theorem ModCircuit.evalGate_stabIn (C : ModCircuit m n) {σ : C.autGroup}
    (hσ : σ ∈ C.stabIn) (x : Fin n → Bool) (g : C.Gate) :
    C.evalGate x (σ.1 g) = C.evalGate x g := by
  have h := C.evalGate_aut σ x g
  rw [hσ] at h
  simpa using h.symm

/-- Appendix A, Claim 1 in the proof of `lem:rigidification`: if `g, g'` are in the same
`Stab_in`-orbit, then there is a bijection `γ : children g ≃ children g'` preserving
`Stab_in`-orbits and edge multiplicities. -/
theorem rigidification_claim_children_bij (C : ModCircuit m n) {g g' : C.Gate}
    (horb : ∃ π ∈ C.stabIn, π.1 g = g') :
    ∃ γ : { u : C.Gate // u ∈ C.children g } ≃ { u : C.Gate // u ∈ C.children g' },
      ∀ u, (∃ π ∈ C.stabIn, π.1 u.1 = (γ u).1) ∧
        C.edgeMult (γ u).1 g' = C.edgeMult u.1 g := by
  rcases horb with ⟨π, hπ, hgg'⟩
  have hmem : ∀ u : C.Gate, u ∈ C.children g ↔ π.1 u ∈ C.children g' := by
    intro u
    rw [C.mem_children_iff, C.mem_children_iff, ← hgg',
      (ModCircuit.isAut_of_mem_autGroup π.2).map_edgeMult u g]
  refine ⟨
    { toFun := fun u ↦ ⟨π.1 u.1, (hmem u.1).mp u.2⟩
      invFun := fun v ↦ ⟨π.1⁻¹ v.1, (hmem (π.1⁻¹ v.1)).mpr (by simp [v.2])⟩
      left_inv := fun u ↦ Subtype.ext (π.1.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (π.1.apply_symm_apply v.1) }, ?_⟩
  intro u
  refine ⟨⟨π, hπ, rfl⟩, ?_⟩
  change C.edgeMult (π.1 u.1) g' = C.edgeMult u.1 g
  rw [← hgg', (ModCircuit.isAut_of_mem_autGroup π.2).map_edgeMult u.1 g]

/-- The `Stab_in`-orbit equivalence relation on internal gates of `C`. -/
def stabInSetoid (C : ModCircuit m n) : Setoid (Fin C.numInternal) where
  r j₁ j₂ := ∃ π ∈ C.stabIn, π.1 (Sum.inr j₁) = Sum.inr j₂
  iseqv :=
    { refl := fun j ↦ ⟨1, C.stabIn.one_mem, rfl⟩
      symm := fun ⟨π, hπ, h⟩ ↦ ⟨π⁻¹, C.stabIn.inv_mem hπ, by
        calc (π⁻¹).1 (Sum.inr _) = π.1⁻¹ (π.1 (Sum.inr _)) := congrArg (fun u ↦ π.1⁻¹ u) h.symm
          _ = Sum.inr _ := π.1.symm_apply_apply _⟩
      trans := fun ⟨π₁, h₁, he₁⟩ ⟨π₂, h₂, he₂⟩ ↦
        ⟨π₂ * π₁, C.stabIn.mul_mem h₂ h₁, by
          change π₂.1 (π₁.1 (Sum.inr _)) = _
          rw [he₁, he₂]⟩ }

/-- Finite instance on the quotient of internal gates by `C.stabIn`-orbits. -/
private noncomputable local instance instFintypeQuotientStabIn (C : ModCircuit m n) :
    Fintype (Quotient (stabInSetoid C)) := by
  classical
  exact Quotient.fintype (stabInSetoid C)

private noncomputable def quotEquiv (C : ModCircuit m n) :
    Quotient (stabInSetoid C) ≃ Fin (Fintype.card (Quotient (stabInSetoid C))) :=
  Fintype.equivFin (Quotient (stabInSetoid C))

private noncomputable def quotRep (C : ModCircuit m n)
    (q : Fin (Fintype.card (Quotient (stabInSetoid C)))) : Fin C.numInternal :=
  Quotient.out ((quotEquiv C).symm q)

private noncomputable def quotMapRaw (C : ModCircuit m n) :
    C.Gate → Fin n ⊕ Fin (Fintype.card (Quotient (stabInSetoid C)))
  | Sum.inl i => Sum.inl i
  | Sum.inr j => Sum.inr (quotEquiv C (Quotient.mk (stabInSetoid C) j))

/-- One rigidification quotient step `C / Stab_in` merging every `Stab_in`-orbit of internal
gates. -/
noncomputable def ModCircuit.quotStep (C : ModCircuit m n) : ModCircuit m n where
  numInternal := Fintype.card (Quotient (stabInSetoid C))
  root := quotMapRaw C C.root
  accept q := C.accept (quotRep C q)
  mult u' q := ∑ u ∈ Finset.univ.filter (fun u : C.Gate ↦ quotMapRaw C u = u'),
    C.mult u (quotRep C q)
  acyclic := by
    let rk : Fin n ⊕ Fin (Fintype.card (Quotient (stabInSetoid C))) → ℕ
      | Sum.inl _ => 0
      | Sum.inr q => C.gateDepth (Sum.inr (quotRep C q))
    refine Subrelation.wf ?_ (InvImage.wf rk wellFounded_lt)
    intro u' v' h
    cases v' with
    | inl _ => exact False.elim h
    | inr q =>
      rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h) with
        ⟨u, hu_mem, hu_ne⟩
      have hu_pos : 0 < C.mult u (quotRep C q) := Nat.pos_of_ne_zero hu_ne
      have hu_map : quotMapRaw C u = u' := (Finset.mem_filter.mp hu_mem).2
      have hdepth_u : rk u' = C.gateDepth u := by
        rw [← hu_map]
        cases u with
        | inl i => simp [quotMapRaw, rk]
        | inr j =>
          dsimp only [quotMapRaw, rk]
          have hq_eq : Quotient.mk (stabInSetoid C) j =
              Quotient.mk (stabInSetoid C)
                (quotRep C (quotEquiv C (Quotient.mk (stabInSetoid C) j))) := by
            simp [quotRep]
          rcases Quotient.exact hq_eq with ⟨π, _, hπ⟩
          rw [← hπ, C.gateDepth_aut]
      change rk u' < rk (Sum.inr q)
      rw [hdepth_u]
      exact C.gateDepth_lt_of_mult_pos hu_pos

/-- The canonical surjection `δ : V(C) → V(C.quotStep)` identifying `Stab_in`-equivalent gates. -/
noncomputable def ModCircuit.quotMap (C : ModCircuit m n) : C.Gate → C.quotStep.Gate
  | Sum.inl i => Sum.inl i
  | Sum.inr j => Sum.inr (quotEquiv C (Quotient.mk (stabInSetoid C) j))

private theorem quotMap_eq_iff (C : ModCircuit m n) (u v : C.Gate) :
    C.quotMap u = C.quotMap v ↔ ∃ π ∈ C.stabIn, π.1 u = v := by
  cases u with
  | inl i₁ =>
    cases v with
    | inl i₂ =>
      simp only [ModCircuit.quotMap, Sum.inl.injEq]
      constructor
      · intro h; subst h; exact ⟨1, C.stabIn.one_mem, rfl⟩
      · rintro ⟨π, hπ, heq⟩
        rw [C.stabIn_fixes_inl hπ i₁] at heq
        exact Sum.inl.inj heq
    | inr j₂ =>
      simp only [ModCircuit.quotMap, reduceCtorEq, false_iff]
      rintro ⟨π, hπ, heq⟩
      rw [C.stabIn_fixes_inl hπ i₁] at heq
      cases heq
  | inr j₁ =>
    cases v with
    | inl i₂ =>
      simp only [ModCircuit.quotMap, reduceCtorEq, false_iff]
      rintro ⟨π, hπ, heq⟩
      rcases (ModCircuit.isAut_of_mem_autGroup π.2).map_inr j₁ with ⟨j', hj'⟩
      rw [hj'] at heq
      cases heq
    | inr j₂ =>
      change (Sum.inr (quotEquiv C (Quotient.mk (stabInSetoid C) j₁)) :
          Fin n ⊕ Fin (Fintype.card (Quotient (stabInSetoid C)))) =
        Sum.inr (quotEquiv C (Quotient.mk (stabInSetoid C) j₂)) ↔ _
      rw [Sum.inr.injEq, (quotEquiv C).apply_eq_iff_eq, Quotient.eq]
      rfl

private theorem quotMap_rep (C : ModCircuit m n)
    (q : Fin C.quotStep.numInternal) :
    C.quotMap (Sum.inr (quotRep C q)) = Sum.inr q := by
  change (Sum.inr (quotEquiv C (Quotient.mk (stabInSetoid C) (quotRep C q))) :
    Fin n ⊕ Fin (Fintype.card (Quotient (stabInSetoid C)))) = Sum.inr q
  congr 1
  dsimp only [quotRep]
  rw [Quotient.out_eq]
  exact (quotEquiv C).apply_symm_apply q

private theorem quotMap_surjective (C : ModCircuit m n) :
    Function.Surjective C.quotMap := by
  rintro (i | q)
  · exact ⟨Sum.inl i, rfl⟩
  · exact ⟨Sum.inr (quotRep C q), quotMap_rep C q⟩

private theorem quotMap_invariant (C : ModCircuit m n) {π : C.autGroup}
    (hπ : π ∈ C.stabIn) (u : C.Gate) :
    C.quotMap (π.1 u) = C.quotMap u := by
  rw [quotMap_eq_iff]
  exact ⟨π⁻¹, C.stabIn.inv_mem hπ, π.1.symm_apply_apply u⟩

private theorem quotStep_mult_wellDef (C : ModCircuit m n)
    (u' : C.quotStep.Gate)
    {j₁ j₂ : Fin C.numInternal} (heq : C.quotMap (Sum.inr j₁) = C.quotMap (Sum.inr j₂)) :
    (∑ u ∈ Finset.univ.filter (fun u : C.Gate ↦ C.quotMap u = u'), C.mult u j₁) =
      ∑ u ∈ Finset.univ.filter (fun u : C.Gate ↦ C.quotMap u = u'), C.mult u j₂ := by
  rcases (quotMap_eq_iff C (Sum.inr j₁) (Sum.inr j₂)).mp heq with ⟨π, hπ, hπj⟩
  refine Finset.sum_bij (fun u _ ↦ π.1 u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [quotMap_invariant C hπ u, hu]
  · intro u₁ _ u₂ _ h
    exact π.1.injective h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨π.1⁻¹ v, ?_, π.1.apply_symm_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hinv := quotMap_invariant C hπ (π.1⁻¹ v)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hinv
    rw [Equiv.Perm.inv_def, ← hinv, hv]
  · intro u _
    exact ((ModCircuit.isAut_of_mem_autGroup π.2).map_mult u j₁ j₂ hπj).symm

private theorem quotStep_numInternal_le (C : ModCircuit m n) :
    C.quotStep.numInternal ≤ C.numInternal := by
  change Fintype.card (Quotient (stabInSetoid C)) ≤ C.numInternal
  calc Fintype.card (Quotient (stabInSetoid C))
      ≤ Fintype.card (Fin C.numInternal) :=
        Fintype.card_le_of_surjective (Quotient.mk (stabInSetoid C)) Quotient.mk_surjective
    _ = C.numInternal := Fintype.card_fin C.numInternal

private theorem quotStep_numInternal_lt_of_not_rigid (C : ModCircuit m n)
    (hnot : ¬ C.IsRigid) : C.quotStep.numInternal < C.numInternal := by
  classical
  have hker : ∃ σ : C.autGroup, σ ∈ C.stabIn ∧ σ ≠ 1 := by
    by_contra h
    push Not at h
    apply hnot
    rw [C.isRigid_iff]
    intro σ₁ σ₂ h12
    have hmem : σ₁⁻¹ * σ₂ ∈ C.stabIn := by
      rw [ModCircuit.mem_stabIn_iff, map_mul, map_inv, h12, inv_mul_cancel]
    have h1 := h (σ₁⁻¹ * σ₂) hmem
    exact inv_mul_eq_one.mp h1
  rcases hker with ⟨σ, hσ_in, hσ_ne⟩
  have hex_j : ∃ j : Fin C.numInternal, σ.1 (Sum.inr j) ≠ Sum.inr j := by
    by_contra hall
    push Not at hall
    apply hσ_ne
    apply Subtype.ext
    apply Equiv.Perm.ext
    rintro (i | j)
    · exact C.stabIn_fixes_inl hσ_in i
    · exact hall j
  rcases hex_j with ⟨j₁, hj₁⟩
  rcases (ModCircuit.isAut_of_mem_autGroup σ.2).map_inr j₁ with ⟨j₂, hj₂⟩
  have hne : j₁ ≠ j₂ := fun h ↦ hj₁ (h ▸ hj₂)
  have hrel : (stabInSetoid C).r j₁ j₂ := ⟨σ, hσ_in, hj₂⟩
  have hqeq : Quotient.mk (stabInSetoid C) j₁ = Quotient.mk (stabInSetoid C) j₂ :=
    Quotient.sound hrel
  change Fintype.card (Quotient (stabInSetoid C)) < C.numInternal
  have himg : (Finset.univ.image (Quotient.mk (stabInSetoid C))).card =
      Fintype.card (Quotient (stabInSetoid C)) := by
    rw [Finset.image_univ_of_surjective Quotient.mk_surjective, Finset.card_univ]
  rw [← himg]
  have hsub : Finset.univ.image (Quotient.mk (stabInSetoid C)) =
      (Finset.univ.erase j₂).image (Quotient.mk (stabInSetoid C)) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = j₂
      · subst hj; exact ⟨j₁, hne, hqeq⟩
      · exact ⟨j, hj, rfl⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  rw [hsub]
  calc ((Finset.univ.erase j₂).image (Quotient.mk (stabInSetoid C))).card
      ≤ (Finset.univ.erase j₂).card := Finset.card_image_le
    _ = C.numInternal - 1 := by simp [Finset.card_erase_of_mem]
    _ < C.numInternal := Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos j₁).ne') Nat.one_pos

private theorem quotStep_edgeCount_le (C : ModCircuit m n) :
    C.quotStep.edgeCount ≤ C.edgeCount := by
  rw [ModCircuit.edgeCount_eq_sum, ModCircuit.edgeCount_eq_sum]
  have hcomm : (∑ u' : C.quotStep.Gate, ∑ q : Fin C.quotStep.numInternal, C.quotStep.mult u' q) =
      ∑ q : Fin C.quotStep.numInternal, ∑ u' : C.quotStep.Gate, C.quotStep.mult u' q :=
    Finset.sum_comm
  rw [hcomm]
  have hinner : ∀ q : Fin C.quotStep.numInternal,
      (∑ u' : C.quotStep.Gate, C.quotStep.mult u' q) =
        ∑ u : C.Gate, C.mult u (quotRep C q) := by
    intro q
    change (∑ u' : C.quotStep.Gate,
      ∑ u ∈ Finset.univ.filter (fun u : C.Gate ↦ C.quotMap u = u'), C.mult u (quotRep C q)) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := C.quotMap)
      (fun u _ ↦ Finset.mem_univ (C.quotMap u))]
  simp_rw [hinner]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (u : C.Gate) (j : Fin C.numInternal) ↦ C.mult u j)]
  have hinj : Function.Injective (quotRep C) := by
    intro q₁ q₂ h
    have h1 : C.quotMap (Sum.inr (quotRep C q₁)) = C.quotMap (Sum.inr (quotRep C q₂)) :=
      congrArg (fun j ↦ C.quotMap (Sum.inr j)) h
    rw [quotMap_rep C q₁, quotMap_rep C q₂] at h1
    exact Sum.inr.inj h1
  calc ∑ q : Fin C.quotStep.numInternal, ∑ u : C.Gate, C.mult u (quotRep C q)
      = ∑ j ∈ Finset.univ.image (quotRep C), ∑ u : C.Gate, C.mult u j :=
        (Finset.sum_image (f := fun j ↦ ∑ u : C.Gate, C.mult u j)
          (fun a _ b _ h ↦ hinj h)).symm
    _ ≤ ∑ j : Fin C.numInternal, ∑ u : C.Gate, C.mult u j :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

private theorem quotStep_depth_le (C : ModCircuit m n) (g : C.Gate) :
    C.quotStep.gateDepth (C.quotMap g) ≤ C.gateDepth g := by
  induction g using C.acyclic.induction with
  | h g ih =>
    cases g with
    | inl i =>
      change C.quotStep.gateDepth (Sum.inl i) ≤ C.gateDepth (Sum.inl i)
      simp
    | inr j =>
      set q : Fin C.quotStep.numInternal := quotEquiv C (Quotient.mk (stabInSetoid C) j)
      change C.quotStep.gateDepth (Sum.inr q) ≤ C.gateDepth (Sum.inr j)
      rw [C.quotStep.gateDepth_inr]
      apply Finset.sup_le
      intro u' _
      by_cases hpos : 0 < C.quotStep.mult u' q
      · simp only [hpos, ↓reduceIte]
        have hmult_eq : C.quotStep.mult u' q =
            ∑ u ∈ Finset.univ.filter (fun u : C.Gate ↦ C.quotMap u = u'), C.mult u j :=
          quotStep_mult_wellDef C u' (by rw [quotMap_rep]; rfl)
        rw [hmult_eq] at hpos
        rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos) with
          ⟨u, hu_mem, hu_ne⟩
        have hu_pos : 0 < C.mult u j := Nat.pos_of_ne_zero hu_ne
        have hu_map : C.quotMap u = u' := (Finset.mem_filter.mp hu_mem).2
        have hih := ih u hu_pos
        rw [hu_map] at hih
        have hlt := C.gateDepth_lt_of_mult_pos hu_pos
        omega
      · simp [hpos]

/-- Appendix A, Claim 2 in the proof of `lem:rigidification`: `C / Stab_in` computes the exact
same function at every gate image `δ(g)`. -/
theorem quotStep_evalGate (C : ModCircuit m n) (x : Fin n → Bool) (g : C.Gate) :
    C.quotStep.evalGate x (C.quotMap g) = C.evalGate x g := by
  induction g using C.acyclic.induction with
  | h g ih =>
    cases g with
    | inl i =>
      change C.quotStep.evalGate x (Sum.inl i) = C.evalGate x (Sum.inl i)
      simp
    | inr j =>
      set q : Fin C.quotStep.numInternal := quotEquiv C (Quotient.mk (stabInSetoid C) j)
      change C.quotStep.evalGate x (Sum.inr q) = C.evalGate x (Sum.inr j)
      rw [C.quotStep.evalGate_inr, C.evalGate_inr]
      have hq_rel : C.quotMap (Sum.inr (quotRep C q)) = C.quotMap (Sum.inr j) := by
        rw [quotMap_rep]; rfl
      rcases (quotMap_eq_iff C _ _).mp hq_rel with ⟨π₀, _, hπ₀⟩
      have hacc : C.quotStep.accept q = C.accept j :=
        ((ModCircuit.isAut_of_mem_autGroup π₀.2).map_accept _ _ hπ₀).symm
      rw [hacc]
      congr 3
      have hmult_eq : ∀ u', C.quotStep.mult u' q =
          ∑ u ∈ Finset.univ.filter (fun u : C.Gate ↦ C.quotMap u = u'), C.mult u j :=
        fun u' ↦ quotStep_mult_wellDef C u' hq_rel
      simp_rw [hmult_eq, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := C.quotMap)
        (fun u _ ↦ Finset.mem_univ (C.quotMap u))
        (f := fun u ↦ C.mult u j * (C.evalGate x u).toNat)]
      apply Finset.sum_congr rfl
      intro u' _
      apply Finset.sum_congr rfl
      intro u hu
      have hu_map : C.quotMap u = u' := (Finset.mem_filter.mp hu).2
      by_cases hpos : 0 < C.mult u j
      · rw [← hu_map, ih u hpos]
      · have hz : C.mult u j = 0 := Nat.eq_zero_of_not_pos hpos
        simp [hz]

/-- Appendix A, Claim 3 in the proof of `lem:rigidification`: if `C` is `Γ`-symmetric, then
`C / Stab_in` is also `Γ`-symmetric. -/
theorem quotStep_isSymmetric (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) : C.quotStep.IsSymmetric Γ := by
  rw [ModCircuit.isSymmetric_iff]
  intro π hπ
  rcases (C.isSymmetric_iff.mp hsym) π hπ with ⟨σ, hσ⟩
  have hnorm : ∀ τ ∈ C.stabIn, σ * τ * σ⁻¹ ∈ C.stabIn := by
    intro τ hτ
    rw [ModCircuit.mem_stabIn_iff] at hτ ⊢
    rw [map_mul, map_mul, map_inv, hτ, mul_one, mul_inv_cancel]
  have hnorm_inv : ∀ τ ∈ C.stabIn, σ⁻¹ * τ * σ ∈ C.stabIn := by
    intro τ hτ
    rw [ModCircuit.mem_stabIn_iff] at hτ ⊢
    rw [map_mul, map_mul, map_inv, hτ, mul_one, inv_mul_cancel]
  have hrespect : ∀ u v : C.Gate, C.quotMap u = C.quotMap v →
      C.quotMap (σ.1 u) = C.quotMap (σ.1 v) := by
    intro u v huv
    rw [quotMap_eq_iff] at huv ⊢
    rcases huv with ⟨τ, hτ, hτu⟩
    refine ⟨σ * τ * σ⁻¹, hnorm τ hτ, ?_⟩
    change σ.1 (τ.1 (σ.1⁻¹ (σ.1 u))) = σ.1 v
    simp [hτu]
  have hrespect_inv : ∀ u v : C.Gate, C.quotMap u = C.quotMap v →
      C.quotMap (σ.1⁻¹ u) = C.quotMap (σ.1⁻¹ v) := by
    intro u v huv
    rw [quotMap_eq_iff] at huv ⊢
    rcases huv with ⟨τ, hτ, hτu⟩
    refine ⟨σ⁻¹ * τ * σ, hnorm_inv τ hτ, ?_⟩
    change σ.1⁻¹ (τ.1 (σ.1 (σ.1⁻¹ u))) = σ.1⁻¹ v
    simp [hτu]
  let f : C.quotStep.Gate → C.quotStep.Gate := fun u' ↦
    C.quotMap (σ.1 (quotMap_surjective C u').choose)
  let g : C.quotStep.Gate → C.quotStep.Gate := fun u' ↦
    C.quotMap (σ.1⁻¹ (quotMap_surjective C u').choose)
  have hf_eq : ∀ u : C.Gate, f (C.quotMap u) = C.quotMap (σ.1 u) := fun u ↦
    hrespect _ _ (quotMap_surjective C (C.quotMap u)).choose_spec
  have hg_eq : ∀ u : C.Gate, g (C.quotMap u) = C.quotMap (σ.1⁻¹ u) := fun u ↦
    hrespect_inv _ _ (quotMap_surjective C (C.quotMap u)).choose_spec
  let σ' : Equiv.Perm C.quotStep.Gate :=
    { toFun := f
      invFun := g
      left_inv := fun u' ↦ by
        rcases quotMap_surjective C u' with ⟨u, rfl⟩
        rw [hf_eq, hg_eq]
        simp
      right_inv := fun u' ↦ by
        rcases quotMap_surjective C u' with ⟨u, rfl⟩
        rw [hg_eq, hf_eq]
        simp }
  have hAut : C.quotStep.IsAut σ' :=
    { map_root := by
        change f (C.quotMap C.root) = C.quotMap C.root
        rw [hf_eq, (ModCircuit.isAut_of_mem_autGroup σ.2).map_root]
      map_inl := fun i ↦ by
        refine ⟨π i, ?_⟩
        change f (C.quotMap (Sum.inl i)) = Sum.inl (π i)
        rw [hf_eq, C.restrictInputs_spec σ i, hσ]
        rfl
      map_inr := fun q ↦ by
        rcases (ModCircuit.isAut_of_mem_autGroup σ.2).map_inr (quotRep C q) with ⟨j', hj'⟩
        refine ⟨(quotEquiv C (Quotient.mk (stabInSetoid C) j') : Fin C.quotStep.numInternal), ?_⟩
        change f (Sum.inr q) = C.quotMap (Sum.inr j')
        rw [← quotMap_rep C q, hf_eq, hj']
      map_accept := fun q q' hqq' ↦ by
        have h1 : C.quotMap (σ.1 (Sum.inr (quotRep C q))) =
            C.quotMap (Sum.inr (quotRep C q')) := by
          rw [quotMap_rep C q', ← hf_eq, quotMap_rep C q]
          exact hqq'
        rcases (ModCircuit.isAut_of_mem_autGroup σ.2).map_inr (quotRep C q) with ⟨j', hj'⟩
        rw [hj'] at h1
        rcases (quotMap_eq_iff C _ _).mp h1 with ⟨τ, _, hτ⟩
        have hacc1 := (ModCircuit.isAut_of_mem_autGroup σ.2).map_accept (quotRep C q) j' hj'
        have hacc2 := (ModCircuit.isAut_of_mem_autGroup τ.2).map_accept j' (quotRep C q') hτ
        exact hacc2.trans hacc1
      map_mult := fun u' q q' hqq' ↦ by
        rcases quotMap_surjective C u' with ⟨u₀, rfl⟩
        have h1 : C.quotMap (σ.1 (Sum.inr (quotRep C q))) =
            C.quotMap (Sum.inr (quotRep C q')) := by
          rw [quotMap_rep C q', ← hf_eq, quotMap_rep C q]
          exact hqq'
        rcases (ModCircuit.isAut_of_mem_autGroup σ.2).map_inr (quotRep C q) with ⟨j', hj'⟩
        rw [hj'] at h1
        change C.quotStep.mult (f (C.quotMap u₀)) q' = C.quotStep.mult (C.quotMap u₀) q
        rw [hf_eq]
        change (∑ v ∈ Finset.univ.filter (fun v : C.Gate ↦ C.quotMap v = C.quotMap (σ.1 u₀)),
          C.mult v (quotRep C q')) =
          ∑ u ∈ Finset.univ.filter (fun u : C.Gate ↦ C.quotMap u = C.quotMap u₀),
            C.mult u (quotRep C q)
        rw [← quotStep_mult_wellDef C (C.quotMap (σ.1 u₀)) h1]
        refine Finset.sum_bij (fun v _ ↦ σ.1⁻¹ v) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have := hrespect_inv v (σ.1 u₀) hv
          simpa using this
        · intro v₁ _ v₂ _ h
          exact σ.1⁻¹.injective h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨σ.1 u, ?_, σ.1.symm_apply_apply u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hrespect u u₀ hu
        · intro v _
          have hm := (ModCircuit.isAut_of_mem_autGroup σ.2).map_mult (σ.1⁻¹ v)
            (quotRep C q) j' hj'
          simpa using hm }
  refine ⟨⟨σ', (ModCircuit.mem_autGroup_iff).mpr hAut⟩, Equiv.Perm.ext fun i ↦ ?_⟩
  have h1 := C.quotStep.restrictInputs_spec ⟨σ', (ModCircuit.mem_autGroup_iff).mpr hAut⟩ i
  have h2 : σ' (Sum.inl i) = Sum.inl (π i) := by
    change f (C.quotMap (Sum.inl i)) = Sum.inl (π i)
    rw [hf_eq, C.restrictInputs_spec σ i, hσ]
    rfl
  exact Sum.inl.inj (h1.symm.trans h2)

private theorem rigidification_aux : ∀ k : ℕ, ∀ (C : ModCircuit m n),
    C.numInternal ≤ k → ∀ (Γ : Subgroup (Equiv.Perm (Fin n))),
    C.IsSymmetric Γ →
    ∃ C' : ModCircuit m n, C'.IsRigid ∧ C'.IsSymmetric Γ ∧ C'.Computes C.eval ∧
      C'.size ≤ C.size ∧ C'.vertexCount ≤ C.vertexCount ∧ C'.depth ≤ C.depth := by
  intro k
  induction k with
  | zero =>
    intro C hle Γ hsym
    refine ⟨C, ?_, hsym, (C.computes_iff).mpr (fun _ ↦ rfl), le_rfl, le_rfl, le_rfl⟩
    rw [C.isRigid_iff]
    intro σ₁ σ₂ h12
    apply Subtype.ext
    apply Equiv.Perm.ext
    rintro (i | j)
    · rw [C.restrictInputs_spec σ₁ i, C.restrictInputs_spec σ₂ i, h12]
    · exact absurd j.isLt (by omega)
  | succ k ih =>
    intro C hle Γ hsym
    by_cases hrig : C.IsRigid
    · exact ⟨C, hrig, hsym, (C.computes_iff).mpr (fun _ ↦ rfl), le_rfl, le_rfl, le_rfl⟩
    · have hlt : C.quotStep.numInternal < C.numInternal :=
        quotStep_numInternal_lt_of_not_rigid C hrig
      have hsym' : C.quotStep.IsSymmetric Γ := quotStep_isSymmetric C Γ hsym
      rcases ih C.quotStep (by omega) Γ hsym' with
        ⟨C', hrig', hsym'', hcomp', hsize', hv', hd'⟩
      refine ⟨C', hrig', hsym'', ?_, ?_, ?_, ?_⟩
      · rw [C'.computes_iff]
        intro x
        rw [(C'.computes_iff.mp hcomp') x, C.quotStep.eval_eq, C.eval_eq]
        exact quotStep_evalGate C x C.root
      · have hvc : C.quotStep.vertexCount ≤ C.vertexCount :=
          Nat.add_le_add_left (quotStep_numInternal_le C) n
        have hec : C.quotStep.edgeCount ≤ C.edgeCount := quotStep_edgeCount_le C
        exact le_trans hsize' (Nat.add_le_add hvc hec)
      · exact le_trans hv' (Nat.add_le_add_left (quotStep_numInternal_le C) n)
      · rw [C.quotStep.depth_eq] at hd'
        rw [C.depth_eq]
        exact le_trans hd' (quotStep_depth_le C C.root)

/-- Lemma `lem:rigidification` (Appendix A): every `Γ`-symmetric `MOD_m`-circuit `C` admits a
rigid `Γ`-symmetric `MOD_m`-circuit `C'` computing the same function with `|C'| ≤ |C|`,
`|V(C')| ≤ |V(C)|`, and `depth(C') ≤ depth(C)`. -/
theorem rigidification (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) :
    ∃ C' : ModCircuit m n, C'.IsRigid ∧ C'.IsSymmetric Γ ∧ C'.Computes C.eval ∧
      C'.size ≤ C.size ∧ C'.vertexCount ≤ C.vertexCount ∧ C'.depth ≤ C.depth :=
  rigidification_aux C.numInternal C le_rfl Γ hsym

end Rigidification

/-! ### Nested tree automorphisms, faithfulness, and rigid block lifts -/

section NestedTreeAut

variable {h : ℕ} {k : Fin h → ℕ}

/-- Every tree automorphism commutes with taking ancestors of leaves. -/
theorem treeAut_treeAnc (σ : treeAut k) (w : TreeLeaf k) (ℓ : Fin (h + 1)) :
    σ.1 (treeAnc w ℓ) = treeAnc (treeAutActLeaf σ w) ℓ := by
  rcases ℓ with ⟨d, hd⟩
  induction d with
  | zero =>
    exact (treeNodeOfLeaf_treeAutActLeaf σ w).symm
  | succ d ih =>
    have hd' : d < h := Nat.lt_of_succ_lt_succ hd
    have hpar := (isTreeAut_of_mem σ.2).map_parent (treeAnc w ⟨d, Nat.lt_succ_of_lt hd'⟩) hd'
    rw [treeParent_treeAnc w d hd'] at hpar
    rw [← hpar]
    have hih := ih (Nat.lt_succ_of_lt hd')
    have hEq : treeParent (σ.1 (treeAnc w ⟨d, Nat.lt_succ_of_lt hd'⟩))
        (by rw [(isTreeAut_of_mem σ.2).map_level]; exact hd') =
        treeParent (treeAnc (treeAutActLeaf σ w) ⟨d, Nat.lt_succ_of_lt hd'⟩) hd' := by
      congr 1
    exact hEq.trans (treeParent_treeAnc (treeAutActLeaf σ w) d hd')

/-- A tree automorphism preserves the ancestor-descendant relation on all nodes. -/
theorem treeAut_leafInSubtree_iff (σ : treeAut k) (v : TreeNode k) (w : TreeLeaf k) :
    leafInSubtree (σ.1 v) (treeAutActLeaf σ w) ↔ leafInSubtree v w := by
  rw [leafInSubtree_iff_treeAnc, leafInSubtree_iff_treeAnc]
  rw [(isTreeAut_of_mem σ.2).map_level v, ← treeAut_treeAnc σ w v.1]
  exact σ.1.injective.eq_iff

/-- When all branching factors are positive, every tree node is an ancestor of some leaf. -/
theorem exists_leaf_treeAnc (hk : ∀ j : Fin h, 0 < k j) (v : TreeNode k) :
    ∃ w : TreeLeaf k, treeAnc w v.1 = v := by
  rcases subtreeLeaves_nonempty hk v with ⟨i, hi⟩
  refine ⟨(treeLeafEquiv k).symm i, ?_⟩
  exact (leafInSubtree_iff_treeAnc v _).mp (mem_subtreeLeaves_iff.mp hi)

/-- Faithfulness of the leaf action `treeAutToPerm k : Aut(T_n^k) →* Sym_n` when all branching
factors are positive. -/
theorem treeAutToPerm_injective (hk : ∀ j : Fin h, 0 < k j) :
    Function.Injective (treeAutToPerm k) := by
  intro σ τ hστ
  rw [treeAutToPerm_eq, treeAutToPerm_eq] at hστ
  have hleaf : treeAutActLeaf σ = treeAutActLeaf τ :=
    (treeLeafEquiv k).permCongr.injective hστ
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro v
  rcases exists_leaf_treeAnc hk v with ⟨w, hw⟩
  rw [← hw, treeAut_treeAnc, treeAut_treeAnc, hleaf]

/-- Action of a block-stabilising tree automorphism on `subtreeLeaves`. -/
theorem mem_subtreeLeaves_map_iff (B : TreeBlock k) (σ : treeBlockStab B)
    (c : Fin (k B.level)) (i : Fin (treeLeafCount k)) :
    treeAutToPerm k σ.1 i ∈ subtreeLeaves (B.node (treeBlockRestrict B σ c)) ↔
      i ∈ subtreeLeaves (B.node c) := by
  rw [mem_subtreeLeaves_iff, mem_subtreeLeaves_iff]
  rw [← treeBlockRestrict_spec B σ c]
  have hact : (treeLeafEquiv k).symm (treeAutToPerm k σ.1 i) =
      treeAutActLeaf σ.1 ((treeLeafEquiv k).symm i) := by
    rw [treeAutToPerm_apply]
    exact (treeLeafEquiv k).symm_apply_apply _
  rw [hact]
  exact treeAut_leafInSubtree_iff σ.1 (B.node c) ((treeLeafEquiv k).symm i)

/-- Every block-stabilising tree automorphism preserves `blockLeaves B` setwise. -/
theorem mem_blockLeaves_map_iff (B : TreeBlock k) (σ : treeBlockStab B)
    (i : Fin (treeLeafCount k)) :
    treeAutToPerm k σ.1 i ∈ blockLeaves B ↔ i ∈ blockLeaves B := by
  rw [mem_blockLeaves_iff, mem_blockLeaves_iff]
  constructor
  · rintro ⟨c', hc'⟩
    refine ⟨(treeBlockRestrict B σ)⁻¹ c', ?_⟩
    rw [← mem_subtreeLeaves_map_iff B σ]
    simpa using hc'
  · rintro ⟨c, hc⟩
    exact ⟨treeBlockRestrict B σ c, (mem_subtreeLeaves_map_iff B σ c i).mpr hc⟩

/-- Equivariance of `liftBlockAssign B c₀ w` under any `σ ∈ Stab_{Aut(T_n^k)}(B)`. -/
theorem liftBlockAssign_comp_treeBlockStab (B : TreeBlock k) (σ : treeBlockStab B)
    (c₀ : Bool) (w : Fin (k B.level) → Bool) (i : Fin (treeLeafCount k)) :
    liftBlockAssign B c₀ w ((treeAutToPerm k σ.1)⁻¹ i) =
      liftBlockAssign B c₀ (fun c ↦ w ((treeBlockRestrict B σ)⁻¹ c)) i := by
  by_cases hi : i ∈ blockLeaves B
  · rcases mem_blockLeaves_iff.mp hi with ⟨c, hc⟩
    have hprev : (treeAutToPerm k σ.1)⁻¹ i ∈
        subtreeLeaves (B.node ((treeBlockRestrict B σ)⁻¹ c)) := by
      rw [← mem_subtreeLeaves_map_iff B σ]
      simpa using hc
    rw [liftBlockAssign_eq_of_mem B c₀ w hprev (fun _ _ hne ↦ subtreeLeaves_disjoint B hne),
      liftBlockAssign_eq_of_mem B c₀ _ hc (fun _ _ hne ↦ subtreeLeaves_disjoint B hne)]
  · have hprev : (treeAutToPerm k σ.1)⁻¹ i ∉ blockLeaves B := by
      intro hmem
      have h1 := (mem_blockLeaves_map_iff B σ ((treeAutToPerm k σ.1)⁻¹ i)).mpr hmem
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact hi h1
    rw [liftBlockAssign_eq_of_not_mem B c₀ w hprev,
      liftBlockAssign_eq_of_not_mem B c₀ _ hi]

private def inBlockSubtree (B : TreeBlock k) (v : TreeNode k) : Prop :=
  ∃ hle : v.1.val ≤ B.level.val,
    ∀ r : { r : Fin h // B.level.val + 1 ≤ r.val },
      v.2 ⟨r.1, le_trans hle (Nat.le_of_succ_le r.2)⟩ = B.parentPath r

private noncomputable def blockLiftFun (B : TreeBlock k)
    (π : Equiv.Perm (Fin (k B.level))) (v : TreeNode k) : TreeNode k := by
  classical
  exact ⟨v.1, fun j ↦
    if inBlockSubtree B v then
      if hj : j.1 = B.level then
        hj ▸ π (hj.symm ▸ v.2 j)
      else v.2 j
    else v.2 j⟩

private theorem inBlockSubtree_blockLiftFun (B : TreeBlock k)
    (π : Equiv.Perm (Fin (k B.level))) (v : TreeNode k) :
    inBlockSubtree B (blockLiftFun B π v) ↔ inBlockSubtree B v := by
  classical
  constructor
  · rintro ⟨hle, hpar⟩
    refine ⟨hle, fun r ↦ ?_⟩
    have hr := hpar r
    have hrne : r.1 ≠ B.level := fun h ↦ by have := r.2; rw [h] at this; omega
    dsimp only [blockLiftFun] at hr
    split_ifs at hr with hin
    · exact hr
    · exact hr
  · intro hin
    rcases hin with ⟨hle, hpar⟩
    refine ⟨hle, fun r ↦ ?_⟩
    have hrne : r.1 ≠ B.level := fun h ↦ by have := r.2; rw [h] at this; omega
    dsimp only [blockLiftFun]
    simp only [show inBlockSubtree B v from ⟨hle, hpar⟩, ↓reduceIte, hrne, ↓reduceDIte]
    exact hpar r

private theorem blockLiftFun_comp (B : TreeBlock k)
    (π₁ π₂ : Equiv.Perm (Fin (k B.level))) (v : TreeNode k) :
    blockLiftFun B π₁ (blockLiftFun B π₂ v) = blockLiftFun B (π₁ * π₂) v := by
  classical
  have hiff := inBlockSubtree_blockLiftFun B π₂ v
  set u := blockLiftFun B π₂ v with hu_def
  have hu1 : u.1 = v.1 := rfl
  rcases v with ⟨ℓ, f⟩
  have hu_mk : u = ⟨ℓ, u.2⟩ := rfl
  rw [hu_mk]
  dsimp only [blockLiftFun]
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  funext ⟨j, hjle⟩
  by_cases hin : inBlockSubtree B ⟨ℓ, f⟩
  · have hin' : inBlockSubtree B ⟨ℓ, u.2⟩ := hiff.mpr hin
    simp only [hin, hin', ↓reduceIte]
    by_cases hj : j = B.level
    · subst hj
      simp [u, blockLiftFun, hin]
    · simp [u, blockLiftFun, hin, hj]
  · have hin' : ¬ inBlockSubtree B ⟨ℓ, u.2⟩ := fun h ↦ hin (hiff.mp h)
    simp only [hin, hin', ↓reduceIte]
    simp [u, blockLiftFun, hin]

private theorem blockLiftFun_one (B : TreeBlock k) (v : TreeNode k) :
    blockLiftFun B 1 v = v := by
  classical
  rcases v with ⟨ℓ, f⟩
  simp only [blockLiftFun, Sigma.mk.injEq, heq_eq_eq, true_and]
  funext ⟨j, hjle⟩
  by_cases hin : inBlockSubtree B ⟨ℓ, f⟩
  · simp only [hin, ↓reduceIte]
    by_cases hj : j = B.level
    · subst hj; simp
    · simp [hj]
  · simp [hin]

private noncomputable def blockLiftPerm (B : TreeBlock k)
    (π : Equiv.Perm (Fin (k B.level))) : Equiv.Perm (TreeNode k) where
  toFun := blockLiftFun B π
  invFun := blockLiftFun B π⁻¹
  left_inv v := by rw [blockLiftFun_comp, inv_mul_cancel, blockLiftFun_one]
  right_inv v := by rw [blockLiftFun_comp, mul_inv_cancel, blockLiftFun_one]

private theorem blockLiftPerm_isTreeAut (B : TreeBlock k)
    (π : Equiv.Perm (Fin (k B.level))) :
    IsTreeAut k (blockLiftPerm B π) where
  map_level _ := rfl
  map_parent v hv := by
    classical
    change treeParent (blockLiftFun B π v) hv = blockLiftFun B π (treeParent v hv)
    refine Sigma.ext rfl (heq_of_eq (funext fun ⟨j, hjle⟩ ↦ ?_))
    rw [treeParent_snd (blockLiftFun B π v) hv ⟨j, hjle⟩]
    dsimp only [blockLiftFun]
    by_cases hin_p : inBlockSubtree B (treeParent v hv)
    · have hin_v : inBlockSubtree B v := by
        rcases hin_p with ⟨hle, hpar⟩
        exact ⟨Nat.le_of_succ_le hle, hpar⟩
      simp only [hin_p, hin_v, ↓reduceIte]
      rfl
    · simp only [hin_p, ↓reduceIte]
      by_cases hin_v : inBlockSubtree B v
      · have hle_eq : v.1.val = B.level.val := by
          rcases hin_v with ⟨hle, hpar⟩
          by_contra hne
          apply hin_p
          have hpfst : (treeParent v hv).1.val = v.1.val + 1 :=
            congrArg Fin.val (treeParent_fst v hv)
          exact ⟨by omega, hpar⟩
        have hjne : j ≠ B.level := fun h ↦ by
          have hpfst : (treeParent (blockLiftFun B π v) hv).1.val = v.1.val + 1 :=
            congrArg Fin.val (treeParent_fst (blockLiftFun B π v) hv)
          rw [h] at hjle; omega
        simp only [hin_v, ↓reduceIte, hjne, ↓reduceDIte]
        rfl
      · simp only [hin_v, ↓reduceIte]
        rfl

private theorem blockLiftPerm_node (B : TreeBlock k)
    (π : Equiv.Perm (Fin (k B.level))) (c : Fin (k B.level)) :
    blockLiftPerm B π (B.node c) = B.node (π c) := by
  classical
  have hin : inBlockSubtree B (B.node c) := by
    refine ⟨le_rfl, fun r ↦ ?_⟩
    have hlt : B.level.val < r.1.val := r.2
    exact treeBlock_node_snd_of_lt B c ⟨r.1, Nat.le_of_lt hlt⟩ hlt
  change blockLiftFun B π (B.node c) = B.node (π c)
  refine Sigma.ext rfl (heq_of_eq (funext fun ⟨j, hjle⟩ ↦ ?_))
  dsimp only [blockLiftFun]
  simp only [hin, ↓reduceIte]
  by_cases hlt : B.level.val < j.val
  · have hjne : j ≠ B.level := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    simp only [hjne, ↓reduceDIte]
    exact (treeBlock_node_snd_of_lt B c ⟨j, hjle⟩ hlt).trans
      (treeBlock_node_snd_of_lt B (π c) ⟨j, hjle⟩ hlt).symm
  · have hjeq : j = B.level := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hlt) hjle)
    subst hjeq
    simp only [↓reduceDIte]
    rw [treeBlock_node_snd_self B c hjle]
    exact (treeBlock_node_snd_self B (π c) hjle).symm

/-- The rigid subtree-permuting lift `Sym(Fin (k B.level)) →* Stab_{Aut(T_n^k)}(B)`, permuting
subtrees below `B` rigidly according to `π` while acting as the identity outside `L_0(B)`. -/
noncomputable def treeBlockLift (B : TreeBlock k) :
    Equiv.Perm (Fin (k B.level)) →* treeBlockStab B where
  toFun π := ⟨⟨blockLiftPerm B π, mem_treeAut_iff.mpr (blockLiftPerm_isTreeAut B π)⟩,
    mem_treeBlockStab_iff.mpr (fun c ↦ ⟨π c, blockLiftPerm_node B π c⟩)⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext
    intro v; exact blockLiftFun_one B v
  map_mul' π₁ π₂ := by
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext
    intro v; exact (blockLiftFun_comp B π₁ π₂ v).symm

/-- `treeBlockLift B` is a right inverse (section) of `treeBlockRestrict B`. -/
theorem treeBlockRestrict_treeBlockLift (B : TreeBlock k)
    (π : Equiv.Perm (Fin (k B.level))) :
    treeBlockRestrict B (treeBlockLift B π) = π := by
  apply Equiv.Perm.ext
  intro c
  apply B.node_injective
  rw [← treeBlockRestrict_spec B (treeBlockLift B π) c]
  exact blockLiftPerm_node B π c

/-- Outside `L_0(B)`, `treeBlockLift B π` fixes every leaf pointwise. -/
theorem treeAutToPerm_treeBlockLift_of_not_mem (B : TreeBlock k)
    (π : Equiv.Perm (Fin (k B.level))) {i : Fin (treeLeafCount k)} (hi : i ∉ blockLeaves B) :
    treeAutToPerm k (treeBlockLift B π).1 i = i := by
  classical
  rw [treeAutToPerm_apply]
  suffices h : treeAutActLeaf (treeBlockLift B π).1 ((treeLeafEquiv k).symm i) =
      (treeLeafEquiv k).symm i by
    rw [h, Equiv.apply_symm_apply]
  set w := (treeLeafEquiv k).symm i
  apply treeNodeOfLeaf_injective k
  rw [treeNodeOfLeaf_treeAutActLeaf]
  change blockLiftFun B π (treeNodeOfLeaf k w) = treeNodeOfLeaf k w
  have hnotin : ¬ inBlockSubtree B (treeNodeOfLeaf k w) := by
    rintro ⟨_, hpar⟩
    apply hi
    rw [mem_blockLeaves_iff]
    refine ⟨w B.level, ?_⟩
    rw [mem_subtreeLeaves_iff, leafInSubtree_iff]
    intro ⟨j, hjle⟩
    by_cases hlt : B.level.val < j.val
    · have h1 := hpar ⟨j, hlt⟩
      rw [treeNodeOfLeaf_snd] at h1
      rw [treeBlock_node_snd_of_lt B (w B.level) ⟨j, hjle⟩ hlt]
      exact h1
    · have hjeq : j = B.level := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hlt) hjle)
      subst hjeq
      rw [treeBlock_node_snd_self B (w B.level) hjle]
  refine Sigma.ext rfl (heq_of_eq (funext fun ⟨j, hjle⟩ ↦ ?_))
  dsimp only [blockLiftFun]
  simp only [hnotin, ↓reduceIte]

/-- Inside `L_0(B.node c)`, `treeBlockLift B π` fixes leaf `i` iff `π c = c`. -/
theorem treeAutToPerm_treeBlockLift_fix_iff (B : TreeBlock k)
    (π : Equiv.Perm (Fin (k B.level))) {c : Fin (k B.level)}
    {i : Fin (treeLeafCount k)} (hi : i ∈ subtreeLeaves (B.node c)) :
    treeAutToPerm k (treeBlockLift B π).1 i = i ↔ π c = c := by
  classical
  constructor
  · intro hfix
    have hm : i ∈ subtreeLeaves (B.node (π c)) := by
      have h1 := (mem_subtreeLeaves_map_iff B (treeBlockLift B π) c i).mpr hi
      rw [hfix, treeBlockRestrict_treeBlockLift] at h1
      exact h1
    by_contra hne
    exact Finset.disjoint_left.mp (subtreeLeaves_disjoint B hne) hm hi
  · intro hπc
    rw [treeAutToPerm_apply]
    suffices h : treeAutActLeaf (treeBlockLift B π).1 ((treeLeafEquiv k).symm i) =
        (treeLeafEquiv k).symm i by
      rw [h, Equiv.apply_symm_apply]
    set w := (treeLeafEquiv k).symm i
    have hsub := leafInSubtree_iff.mp (mem_subtreeLeaves_iff.mp hi)
    have hwc : w B.level = c :=
      (hsub ⟨B.level, le_rfl⟩).trans (treeBlock_node_snd_self B c le_rfl)
    apply treeNodeOfLeaf_injective k
    rw [treeNodeOfLeaf_treeAutActLeaf]
    change blockLiftFun B π (treeNodeOfLeaf k w) = treeNodeOfLeaf k w
    refine Sigma.ext rfl (heq_of_eq (funext fun ⟨j, hjle⟩ ↦ ?_))
    dsimp only [blockLiftFun]
    rw [treeNodeOfLeaf_snd]
    by_cases hin : inBlockSubtree B (treeNodeOfLeaf k w)
    · simp only [hin, ↓reduceIte]
      by_cases hj : j = B.level
      · subst hj
        simp only [↓reduceDIte]
        simpa [hwc] using hπc
      · simp [hj]
    · simp [hin]

end NestedTreeAut

end Papers.arxiv_2604_04760

end
