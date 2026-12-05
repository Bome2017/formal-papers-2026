module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2602_09965.PrefixInvolution
public import Papers.arxiv_2602_09965.StarChain
public import Papers.arxiv_2602_09965.SchreierCoset

/-!
# Multiset Pancake Permutation Graphs $PC_k^\ell$, $\Sigma E$-Chains, and Section 9 Obstructions

Formalizes Section 9 (`\label{panqueque}`, lines 443–459) of Italo J. Dejter, *"List and total
colorings of multiset permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`) on canonical
carriers (`PrefixInvolution`, `StarChain`, `SchreierCoset`), under standard Lean axioms.

## Main declarations

- **Generation and connectivity**: `prefixAction_injective`,
  `subgroup_closure_prefixAction_eq_top`, `connected_mulCayley_prefixAction`,
  `involutionPermGraphOneEquivCayley`, `connected_involutionPermGraph`,
  `connected_pancakePermGraph`.
- **Prefix-coherence and `κ_k^j` embeddings**: `IsPrefixCoherent`, `isPrefixCoherent_one`,
  `isPrefixCoherent_pancakePrefixPerm`, `kappaMap_involution_adj_iff`, `involutionKappaEmb`,
  `pairwiseDisjoint_range_involutionKappaEmb`, `pancakeKappaEmb`,
  `pairwiseDisjoint_range_pancakeKappaEmb`.
- **Perfect codes $\Sigma_{2k-1}^k$**: `isPerfectCode_sigmaSet_of_forall_fix`,
  `isPerfectCode_sigmaSet_iff_forall_fix`, `isPerfectCode_sigmaSet_last_involutionPermGraph`,
  `isPerfectCode_sigmaSet_last_pancake`, `isEllPerfectCode_one_sigmaSet_last_involutionPermGraph`,
  `isEllPerfectCode_one_sigmaSet_last_pancake`.
- **Disjoint neighborliness**: `extNeighbors_involutionKappaEmb_fst_eq`,
  `pairwiseDisjoint_extNeighbors_involutionKappaEmb`, `disjoint_sigmaSet_prefix_and_last`,
  `iUnion_extNeighbors_involutionKappaEmb`, `pancakePrefixPerm_last_pred`,
  `extNeighbors_pancakeKappaEmb_fst_eq`, `pairwiseDisjoint_extNeighbors_pancakeKappaEmb`,
  `disjoint_sigmaSet_one_and_last`, `iUnion_extNeighbors_pancakeKappaEmb`.
- **Thick local Schreier coset realization**: `localPrefixGenSet`, `localPrefixGenSet_loopless`,
  `ncard_localPrefixGenSet`, `ncard_localPrefixGenSet_two`,
  `schreierLocalCosetIsoInvolutionPermGraph`, `schreierLocalCosetIsoPancake`.
- **Section 9 obstructions and errata**: `not_isIndepSet_sigmaSet_lt_last_pancake`,
  `not_isIndepSet_sigmaSet_one_pancake`, `pancake_two_two_sigmaSet_dichotomy`,
  `pancake_three_two_sigmaSet_dichotomy`, `exists_not_isIndepSet_sigmaSet_of_ne_one`,
  `swapTwoThreePrefix`, `isPerfectCode_sigmaSet_one_swapTwoThreePrefix`,
  `not_isIndepSet_sigmaSet_two_swapTwoThreePrefix`, `not_fragEmb_pancake_adj`,
  `involutionLastEdgeClass`, `pancakeLastEdgeClass`,
  `isRegularOfDegree_pancakeTwo_induce_compl_last`,
  `isRegularOfDegree_pancakeTwo_deleteLast_induce_compl`, `card_neighborSet_pancakeTwo_last`,
  `not_pancakeTwo_openNeighborhood_iso`, `not_pancakeThree_openNeighborhood_iso`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`), Section 9
(`\label{panqueque}`, lines 443–459).

-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. Symmetric Group Generation and Connectivity -/

section GenerationAndConnectivity

/-- Under `IsPrefixInvolution n π`, `i ↦ prefixAction hpos π i` is injective. -/
theorem prefixAction_injective {n : ℕ} (hpos : 0 < n) {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) : Function.Injective (prefixAction hpos π) := by
  intro i₁ i₂ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨0, hpos⟩) h
  rwa [prefixAction_zero hπ i₁, prefixAction_zero hπ i₂] at h0

/-- Generalization of `[D73, Lemma 2]` (`te021026.tex`, line 445): for `0 < n` and any
`IsPrefixInvolution n π`, `{ (0 i) * π_i | 0 < i < n }` generates `Sym_n`. -/
theorem subgroup_closure_prefixAction_eq_top {n : ℕ} (hpos : 0 < n)
    {π : Fin n → Equiv.Perm (Fin n)} (hπ : IsPrefixInvolution n π) :
    Subgroup.closure
      {σ : Equiv.Perm (Fin n) | ∃ i : Fin n, 0 < i.val ∧ σ = prefixAction hpos π i} = ⊤ := by
  let K : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure
    {σ : Equiv.Perm (Fin n) | ∃ i : Fin n, 0 < i.val ∧ σ = prefixAction hpos π i}
  have hmem : ∀ i : Fin n, 0 < i.val → prefixAction hpos π i ∈ K :=
    fun i hi ↦ Subgroup.subset_closure ⟨i, hi, rfl⟩
  have hind : ∀ m : ℕ, ∀ σ : Equiv.Perm (Fin n),
      (∀ j : Fin n, m ≤ j.val → σ j = j) → σ ∈ K := by
    intro m; induction m with
    | zero =>
      intro σ hσ
      have h1 : σ = 1 := Equiv.Perm.ext fun j ↦ hσ j (Nat.zero_le _)
      exact h1 ▸ K.one_mem
    | succ m ih =>
      intro σ hσ
      by_cases hm_ge : n ≤ m
      · exact ih σ fun j hj ↦ absurd (le_trans hm_ge hj) (not_le_of_gt j.isLt)
      · have hm_lt : m < n := Nat.lt_of_not_ge hm_ge
        by_cases hm0 : m = 0
        · subst hm0; suffices σ = 1 from this ▸ K.one_mem
          refine Equiv.Perm.ext fun j ↦ ?_
          by_cases hj0 : j.val = 0
          · rw [show j = ⟨0, hpos⟩ from Fin.ext hj0]; by_contra hne
            exact hne (σ.injective (hσ (σ ⟨0, hpos⟩)
              (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h))))
          · exact hσ j (Nat.pos_of_ne_zero hj0)
        · let i₀ : Fin n := ⟨m, hm_lt⟩; let a : Fin n := σ i₀
          have ha_le : a.val ≤ m := by
            by_contra hgt
            have hv := congrArg Fin.val (σ.injective (hσ a (Nat.lt_of_not_ge hgt)))
            change a.val = m at hv; omega
          rcases Nat.eq_or_lt_of_le ha_le with ha_eq | ha_lt
          · refine ih σ fun j hj ↦ ?_
            rcases Nat.eq_or_lt_of_le hj with hj_eq | hj_gt
            · exact (show j = i₀ from Fin.ext hj_eq.symm) ▸ Fin.ext ha_eq
            · exact hσ j hj_gt
          · let g := prefixAction hpos π i₀
            have hgK := hmem i₀ (Nat.pos_of_ne_zero hm0)
            by_cases ha0 : a.val = 0
            · have haz : a = ⟨0, hpos⟩ := Fin.ext ha0
              have htau : g * σ ∈ K := ih (g * σ) fun j hj ↦ by
                rw [Equiv.Perm.mul_apply]
                rcases Nat.eq_or_lt_of_le hj with hj_eq | hj_gt
                · rw [show j = i₀ from Fin.ext hj_eq.symm]; change g a = i₀
                  rw [haz, prefixAction_zero hπ i₀]
                · rw [hσ j hj_gt]
                  exact prefixAction_of_lt hπ (Fin.lt_def.mpr (by change m < j.val; omega))
              exact (show σ = g⁻¹ * (g * σ) by simp) ▸ K.mul_mem (K.inv_mem hgK) htau
            · let hₐ := prefixAction hpos π a; have hₐK := hmem a (Nat.pos_of_ne_zero ha0)
              have htau : g * (hₐ * σ) ∈ K := ih (g * (hₐ * σ)) fun j hj ↦ by
                simp only [Equiv.Perm.mul_apply]
                rcases Nat.eq_or_lt_of_le hj with hj_eq | hj_gt
                · rw [show j = i₀ from Fin.ext hj_eq.symm]; change g (hₐ a) = i₀
                  rw [prefixAction_self hπ a, prefixAction_zero hπ i₀]
                · rw [hσ j hj_gt,
                    prefixAction_of_lt hπ (i := a) (Fin.lt_def.mpr (by dsimp [a]; omega)),
                    prefixAction_of_lt hπ (Fin.lt_def.mpr (by change m < j.val; omega))]
              exact (show σ = hₐ⁻¹ * (g⁻¹ * (g * (hₐ * σ))) by simp) ▸
                K.mul_mem (K.inv_mem hₐK) (K.mul_mem (K.inv_mem hgK) htau)
  rw [eq_top_iff]; exact fun σ _ ↦ hind n σ fun j hj ↦ absurd hj (not_le_of_gt j.isLt)

/-- Connectedness of the right-multiplication Cayley graph on `Sym_n` generated by
`prefixAction` (`0 < n`, `IsPrefixInvolution n π`). -/
theorem connected_mulCayley_prefixAction {n : ℕ} (hpos : 0 < n)
    {π : Fin n → Equiv.Perm (Fin n)} (hπ : IsPrefixInvolution n π) :
    (SimpleGraph.mulCayley
      {σ : Equiv.Perm (Fin n) | ∃ i : Fin n, 0 < i.val ∧ σ = prefixAction hpos π i}).Connected :=
  (SimpleGraph.rightCayleyInvIso _).connected_iff.mp
    (SimpleGraph.connected_rightCayley_of_closure_eq_top
      (subgroup_closure_prefixAction_eq_top hpos hπ))

private noncomputable def multisetPermOneFun (k : ℕ) (w : MultisetPerm k 1) :
    Equiv.Perm (Fin (k * 1)) :=
  Equiv.ofBijective (fun i ↦ ⟨(w i).val, Nat.lt_of_lt_of_eq (w i).isLt (Nat.mul_one k).symm⟩)
    (by
      have hs : Function.Surjective (fun i : Fin (k * 1) ↦
          (⟨(w i).val, Nat.lt_of_lt_of_eq (w i).isLt (Nat.mul_one k).symm⟩ : Fin (k * 1))) :=
        fun c ↦ by
          let c' : Fin k := ⟨c.val, Nat.lt_of_lt_of_eq c.isLt (Nat.mul_one k)⟩
          have hf : (Finset.univ.filter fun j ↦ (⟨(w j).val,
                Nat.lt_of_lt_of_eq (w j).isLt (Nat.mul_one k).symm⟩ : Fin (k * 1)) = c) =
              Finset.univ.filter fun j ↦ w j = c' := by ext j; simp [Fin.ext_iff, c']
          have hpos : 0 < (Finset.univ.filter fun j ↦ w j = c').card := by
            rw [w.card_filter_coe_eq c']; exact Nat.one_pos
          rw [← hf] at hpos
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩)

private lemma multisetPermOneFun_apply (k : ℕ) (w : MultisetPerm k 1) (j : Fin (k * 1)) :
    (multisetPermOneFun k w j).val = (w j).val := rfl

/-- When `ℓ = 1` and `0 < k`, `involutionPermGraph k 1 π` is isomorphic to the Cayley graph on
`Sym_{k * 1}` generated by `prefixAction` (`0 < i.val`). -/
noncomputable def involutionPermGraphOneEquivCayley {k : ℕ} (hk : 0 < k)
    {π : Fin (k * 1) → Equiv.Perm (Fin (k * 1))} (hπ : IsPrefixInvolution (k * 1) π) :
    involutionPermGraph k 1 π ≃g
      SimpleGraph.mulCayley
        {σ : Equiv.Perm (Fin (k * 1)) |
          ∃ i : Fin (k * 1), 0 < i.val ∧ σ = prefixAction (Nat.mul_pos hk Nat.one_pos) π i} where
  toFun := multisetPermOneFun k
  invFun σ :=
    { toFun := fun j ↦ ⟨(σ j).val, Nat.lt_of_lt_of_eq (σ j).isLt (Nat.mul_one k)⟩
      card_filter_eq := fun c ↦ by
        let c1 : Fin (k * 1) := ⟨c.val, Nat.lt_of_lt_of_eq c.isLt (Nat.mul_one k).symm⟩
        have heq : (Finset.univ.filter fun j : Fin (k * 1) ↦
            (⟨(σ j).val, Nat.lt_of_lt_of_eq (σ j).isLt (Nat.mul_one k)⟩ : Fin k) = c) =
            {σ.symm c1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ σ.eq_symm_apply.mpr (Fin.ext (by simpa [c1] using congrArg Fin.val h)),
            fun h ↦ Fin.ext (by subst h; simp [c1])⟩
        rw [heq, Finset.card_singleton] }
  left_inv w := MultisetPerm.ext fun j ↦ Fin.ext (multisetPermOneFun_apply k w j)
  right_inv σ := Equiv.Perm.ext fun j ↦ Fin.ext (multisetPermOneFun_apply k _ j)
  map_rel_iff' {u v} := by
    let hpos : 0 < k * 1 := Nat.mul_pos hk Nat.one_pos; let φ := multisetPermOneFun k
    have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦ MultisetPerm.ext fun j ↦ Fin.ext <| by
      have hj := congrArg (fun τ : Equiv.Perm (Fin (k * 1)) ↦ (τ j).val) h
      rwa [multisetPermOneFun_apply, multisetPermOneFun_apply] at hj
    have hmul : ∀ w i, φ w * prefixAction hpos π i = φ (w.permAct (prefixAction hpos π i)) :=
      fun w i ↦ Equiv.Perm.ext fun j ↦ Fin.ext <| by
        rw [Equiv.Perm.mul_apply, multisetPermOneFun_apply, multisetPermOneFun_apply,
          MultisetPerm.permAct_apply]
    change (mulCayley _).Adj (φ u) (φ v) ↔ (involutionPermGraph k 1 π).Adj u v
    rw [mulCayley_adj', involutionPermGraph_adj_iff hπ]
    constructor
    · rintro ⟨_, _, ⟨i, hi0, rfl⟩, hmul'⟩
      have hmul'' : φ v = φ u * prefixAction hpos π i := by
        rcases hmul' with h | h
        · exact h.symm
        · have hi := prefixAction_mul_self (hpos := hpos) hπ i
          calc
            φ v = (φ v * prefixAction hpos π i) * prefixAction hpos π i := by
              rw [mul_assoc, hi, mul_one (φ v)]
            _ = φ u * prefixAction hpos π i := by rw [← h]
      have hi0' : (⟨0, hpos⟩ : Fin (k * 1)) ≠ i := Fin.ne_of_val_ne (by change 0 ≠ i.val; omega)
      refine ⟨hpos, i, Nat.ne_of_gt hi0, fun heq ↦ hi0' ((φ u).injective (Fin.ext ?_)),
        hφ_inj (hmul''.trans (hmul u i))⟩
      rw [multisetPermOneFun_apply, multisetPermOneFun_apply, heq]
    · rintro ⟨hpos', i, hi0, hne, rfl⟩
      have hh : hpos' = hpos := Subsingleton.elim _ _; subst hh
      have hne_act : u ≠ u.permAct (prefixAction hpos π i) := fun h ↦
        hne (by have h0 := congrArg (· ⟨0, hpos⟩) h
                rwa [MultisetPerm.permAct_apply, prefixAction_zero hπ i] at h0)
      exact ⟨fun heq ↦ hne_act (hφ_inj heq), prefixAction hpos π i,
        ⟨i, Nat.pos_of_ne_zero hi0, rfl⟩, Or.inl (hmul u i)⟩

private lemma exists_lt_eq_symbol {k ℓ : ℕ} (hℓ : 0 < ℓ)
    {u c : MultisetPerm k ℓ} {m : ℕ} (hm : m < k * ℓ)
    (hagree : ∀ j : Fin (k * ℓ), m + 1 ≤ j.val → u j = c j)
    (hne : u ⟨m, hm⟩ ≠ c ⟨m, hm⟩) :
    ∃ q : Fin (k * ℓ), q.val < m ∧ u q = c ⟨m, hm⟩ := by
  let p : Fin (k * ℓ) := ⟨m, hm⟩; let s := c p
  by_contra hnone; push Not at hnone
  have hsub : (Finset.univ.filter fun j : Fin (k * ℓ) ↦ u j = s) ⊆
      (Finset.univ.filter fun j : Fin (k * ℓ) ↦ c j = s).erase p := fun j hj ↦ by
    have huj : u j = s := (Finset.mem_filter.mp hj).2
    have hjp : j ≠ p := fun h ↦ hne (by subst h; exact huj)
    have hj_ge : m + 1 ≤ j.val := by
      have : j.val ≠ m := fun h ↦ hjp (Fin.ext h)
      have : ¬ j.val < m := fun hlt ↦ hnone j hlt huj
      omega
    exact Finset.mem_erase.mpr ⟨hjp, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hagree j hj_ge).symm.trans huj⟩⟩
  have hmem : p ∈ Finset.univ.filter fun j : Fin (k * ℓ) ↦ c j = s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem, u.card_filter_coe_eq s, c.card_filter_coe_eq s] at hle; omega

private lemma reachable_involution_canonicalWord_of_agree {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π) :
    ∀ m : ℕ, m ≤ k * ℓ → ∀ u : MultisetPerm k ℓ,
      (∀ j : Fin (k * ℓ), m ≤ j.val → u j = MultisetPerm.canonicalWord k ℓ hℓ j) →
      (involutionPermGraph k ℓ π).Reachable u (MultisetPerm.canonicalWord k ℓ hℓ) := by
  let hpos : 0 < k * ℓ := Nat.mul_pos hk hℓ; let c := MultisetPerm.canonicalWord k ℓ hℓ
  intro m; induction m with
  | zero => exact fun _ u hu ↦ (MultisetPerm.ext fun j ↦ hu j (Nat.zero_le _)) ▸ Reachable.refl _
  | succ m ih =>
    intro hm u hu
    by_cases hm0 : m = 0
    · subst hm0; suffices u = c from this ▸ Reachable.refl _
      refine MultisetPerm.ext fun j ↦ ?_
      by_cases hj0 : j.val = 0
      · rw [show j = ⟨0, hpos⟩ from Fin.ext hj0]; by_contra hne
        obtain ⟨q, hq, _⟩ := exists_lt_eq_symbol hℓ hpos hu hne; omega
      · exact hu j (Nat.pos_of_ne_zero hj0)
    · have hm_lt : m < k * ℓ := by omega
      let p : Fin (k * ℓ) := ⟨m, hm_lt⟩
      by_cases hup : u p = c p
      · refine ih (by omega) u fun j hj ↦ ?_
        rcases Nat.eq_or_lt_of_le hj with hj_eq | hj_gt
        · exact (show j = p from Fin.ext hj_eq.symm) ▸ hup
        · exact hu j hj_gt
      · obtain ⟨q, hqm, huq⟩ := exists_lt_eq_symbol hℓ hm_lt hu hup
        have hstep : ∀ w : MultisetPerm k ℓ,
            (∀ j : Fin (k * ℓ), m + 1 ≤ j.val → w j = c j) →
            w ⟨0, hpos⟩ = c p → w p ≠ c p → (involutionPermGraph k ℓ π).Reachable w c := by
          intro w hw_agree hw0 hwp
          have hadj : (involutionPermGraph k ℓ π).Adj w (w.permAct (prefixAction hpos π p)) :=
            (involutionPermGraph_adj_iff hπ).mpr ⟨hpos, p, hm0, by rw [hw0]; exact hwp.symm, rfl⟩
          refine hadj.reachable.trans (ih (by omega) _ fun j hj ↦ ?_)
          rcases Nat.eq_or_lt_of_le hj with hj_eq | hj_gt
          · rw [show j = p from Fin.ext hj_eq.symm, MultisetPerm.permAct_apply,
              prefixAction_self hπ p]; exact hw0
          · rw [MultisetPerm.permAct_apply,
              prefixAction_of_lt hπ (Fin.lt_def.mpr (by change m < j.val; omega))]
            exact hw_agree j hj_gt
        by_cases hu0 : u ⟨0, hpos⟩ = c p
        · exact hstep u hu hu0 hup
        · have hq0 : q.val ≠ 0 := fun h ↦ hu0 (by rw [← huq]; congr 1; exact Fin.ext h.symm)
          let u₁ := u.permAct (prefixAction hpos π q)
          have hadj₁ : (involutionPermGraph k ℓ π).Adj u u₁ :=
            (involutionPermGraph_adj_iff hπ).mpr ⟨hpos, q, hq0, by rw [huq]; exact hu0, rfl⟩
          exact hadj₁.reachable.trans (hstep u₁
            (fun j hj ↦ by
              rw [MultisetPerm.permAct_apply, prefixAction_of_lt hπ (Fin.lt_def.mpr (by omega))]
              exact hu j hj)
            (by rw [MultisetPerm.permAct_apply, prefixAction_zero hπ q]; exact huq)
            (by rw [MultisetPerm.permAct_apply, prefixAction_of_lt hπ (Fin.lt_def.mpr hqm)]
                exact hup))

/-- For all `0 < k`, `0 < ℓ`, and `IsPrefixInvolution (k * ℓ) π`, `involutionPermGraph k ℓ π`
is connected. -/
theorem connected_involutionPermGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π) :
    (involutionPermGraph k ℓ π).Connected :=
  (connected_iff_exists_forall_reachable (involutionPermGraph k ℓ π)).mpr
    ⟨MultisetPerm.canonicalWord k ℓ hℓ, fun u ↦
      (reachable_involution_canonicalWord_of_agree hk hℓ hπ (k * ℓ) le_rfl u
        fun j hj ↦ absurd hj (not_le_of_gt j.isLt)).symm⟩

/-- Every multiset pancake permutation graph `pancakePermGraph k ℓ` (`0 < k`, `0 < ℓ`) is
connected. -/
theorem connected_pancakePermGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (pancakePermGraph k ℓ).Connected :=
  connected_involutionPermGraph hk hℓ (isPrefixInvolution_pancakePrefixPerm (k * ℓ))

end GenerationAndConnectivity

/-! ### 2. Prefix-Coherence and Embeddings $PC_k^2 \hookrightarrow PC_{k+1}^2$ -/

section PrefixCoherenceAndEmbeddings

/-- Two families `π₁` (on `Fin m`) and `π₂` (on `Fin n`, `m ≤ n`) are **prefix-coherent** if
every `π₂ i` (`i < m`) agrees with `π₁ i` on `{0, ..., m - 1}`. -/
@[expose] def IsPrefixCoherent (m n : ℕ) (h : m ≤ n)
    (π₁ : Fin m → Equiv.Perm (Fin m)) (π₂ : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ (i r : Fin m),
    (π₂ ⟨i.val, lt_of_lt_of_le i.isLt h⟩ ⟨r.val, lt_of_lt_of_le r.isLt h⟩).val = (π₁ i r).val

theorem isPrefixCoherent_def (m n : ℕ) (h : m ≤ n)
    (π₁ : Fin m → Equiv.Perm (Fin m)) (π₂ : Fin n → Equiv.Perm (Fin n)) :
    IsPrefixCoherent m n h π₁ π₂ =
      (∀ (i r : Fin m),
        (π₂ ⟨i.val, lt_of_lt_of_le i.isLt h⟩ ⟨r.val, lt_of_lt_of_le r.isLt h⟩).val =
          (π₁ i r).val) := rfl

@[simp, grind =]
theorem isPrefixCoherent_iff {m n : ℕ} {h : m ≤ n}
    {π₁ : Fin m → Equiv.Perm (Fin m)} {π₂ : Fin n → Equiv.Perm (Fin n)} :
    IsPrefixCoherent m n h π₁ π₂ ↔
      ∀ (i r : Fin m),
        (π₂ ⟨i.val, lt_of_lt_of_le i.isLt h⟩ ⟨r.val, lt_of_lt_of_le r.isLt h⟩).val =
          (π₁ i r).val := Iff.rfl

/-- The trivial families `fun _ ↦ 1` are prefix-coherent for every `m ≤ n`. -/
theorem isPrefixCoherent_one {m n : ℕ} (h : m ≤ n) :
    IsPrefixCoherent m n h (fun _ : Fin m ↦ 1) (fun _ : Fin n ↦ 1) := fun _ _ ↦ rfl

/-- The concentric pancake prefix reversals `pancakePrefixPerm` are prefix-coherent for
`m ≤ n`. -/
theorem isPrefixCoherent_pancakePrefixPerm {m n : ℕ} (h : m ≤ n) :
    IsPrefixCoherent m n h (pancakePrefixPerm m) (pancakePrefixPerm n) := by
  intro i r; simp only [pancakePrefixPerm_apply]; split_ifs <;> rfl

private lemma prefixAction_val_of_isPrefixCoherent {m n : ℕ} (hm : 0 < m) (h : m ≤ n)
    {π₁ : Fin m → Equiv.Perm (Fin m)} {π₂ : Fin n → Equiv.Perm (Fin n)}
    (hcoh : IsPrefixCoherent m n h π₁ π₂) (i r : Fin m) :
    (prefixAction (lt_of_lt_of_le hm h) π₂ ⟨i.val, lt_of_lt_of_le i.isLt h⟩
        ⟨r.val, lt_of_lt_of_le r.isLt h⟩).val = (prefixAction hm π₁ i r).val := by
  have hpi : π₂ ⟨i.val, lt_of_lt_of_le i.isLt h⟩ ⟨r.val, lt_of_lt_of_le r.isLt h⟩ =
      ⟨(π₁ i r).val, lt_of_lt_of_le (π₁ i r).isLt h⟩ := Fin.ext (hcoh i r)
  simp only [prefixAction_apply, hpi, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all

/-- Under prefix coherence, `kappaMap k j` preserves and reflects adjacency between
`involutionPermGraph k 2 π₁` and `involutionPermGraph (k + 1) 2 π₂`. -/
theorem kappaMap_involution_adj_iff (k : ℕ) (j : Fin (k + 1))
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂)
    (u v : MultisetPerm k 2) :
    (involutionPermGraph (k + 1) 2 π₂).Adj (kappaMap k j u) (kappaMap k j v) ↔
      (involutionPermGraph k 2 π₁).Adj u v := by
  cases k with
  | zero =>
    constructor
    · intro hadj; obtain ⟨_, i, _, hne, _⟩ := (involutionPermGraph_adj_iff hπ₂).mp hadj
      exact absurd ((kappaMap_apply_ge 0 j u (Nat.zero_le _)).trans
        (kappaMap_apply_ge 0 j u (Nat.zero_le _)).symm) hne
    · intro hadj; obtain ⟨hpos, _⟩ := (involutionPermGraph_adj_iff hπ₁).mp hadj; omega
  | succ m =>
    let k := m + 1
    have hpos₁ : 0 < k * 2 := by omega
    have hpos₂ : 0 < (k + 1) * 2 := by omega
    rw [involutionPermGraph_adj_iff hπ₁, involutionPermGraph_adj_iff hπ₂]
    constructor
    · rintro ⟨_, i, hi0, hne, heq⟩
      have hi_lt : i.val < 2 * k := by
        by_contra hge
        have hu0 : kappaMap k j u ⟨0, hpos₂⟩ ≠ j := fun h ↦ by
          rw [kappaMap_apply_lt k j u (by change 0 < 2 * k; omega)] at h
          exact Fin.ne_of_val_ne (by change (u ⟨0, _⟩).val ≠ k; omega)
            ((shiftSym k j).injective (h.trans (shiftSym_last k j).symm))
        have heqi := congrArg (fun w : MultisetPerm (k + 1) 2 ↦ w i) heq
        rw [kappaMap_apply_ge k j v (Nat.le_of_not_lt hge), MultisetPerm.permAct_apply,
          prefixAction_self hπ₂ i] at heqi
        exact hu0 heqi.symm
      let i' : Fin (k * 2) := ⟨i.val, by omega⟩
      refine ⟨hpos₁, i', hi0, fun h ↦ hne ?_, MultisetPerm.ext fun r ↦ ?_⟩
      · rw [kappaMap_apply_lt k j u (by change 0 < 2 * k; omega), kappaMap_apply_lt k j u hi_lt]
        exact congrArg (fun x : Fin k ↦ shiftSym k j ⟨x.val, by omega⟩) h
      · have hr := congrArg (fun w : MultisetPerm (k + 1) 2 ↦ w ⟨r.val, by omega⟩) heq
        have hpa := prefixAction_val_of_isPrefixCoherent hpos₁ (by omega : k * 2 ≤ (k + 1) * 2)
          hcoh i' r
        have hpa_lt : (prefixAction hpos₂ π₂ i ⟨r.val, by omega⟩).val < 2 * k := by
          change (prefixAction hpos₂ π₂ ⟨i'.val, _⟩ ⟨r.val, _⟩).val < 2 * k; rw [hpa]; omega
        rw [kappaMap_apply_lt k j v (by change r.val < 2 * k; omega),
          MultisetPerm.permAct_apply, kappaMap_apply_lt k j u hpa_lt] at hr
        have hval := congrArg Fin.val ((shiftSym k j).injective hr)
        change (v ⟨r.val, _⟩).val =
          (u ⟨(prefixAction hpos₂ π₂ i ⟨r.val, _⟩).val, _⟩).val at hval
        rw [MultisetPerm.permAct_apply]
        exact Fin.ext (hval.trans (congrArg (fun p : Fin (k * 2) ↦ (u p).val) (Fin.ext hpa)))
    · rintro ⟨_, i, hi0, hne, heq⟩; let i' : Fin ((k + 1) * 2) := ⟨i.val, by omega⟩
      refine ⟨hpos₂, i', hi0, fun h ↦ hne ?_, MultisetPerm.ext fun r ↦ ?_⟩
      · rw [kappaMap_apply_lt k j u (by change 0 < 2 * k; omega),
          kappaMap_apply_lt k j u (by change i.val < 2 * k; omega)] at h
        have hval := congrArg Fin.val ((shiftSym k j).injective h)
        exact Fin.ext (by change (u ⟨0, hpos₁⟩).val = (u i).val; simpa using hval)
      · rw [MultisetPerm.permAct_apply]
        by_cases hr_lt : r.val < 2 * k
        · let r' : Fin (k * 2) := ⟨r.val, by omega⟩
          have hpa := prefixAction_val_of_isPrefixCoherent hpos₁ (by omega : k * 2 ≤ (k + 1) * 2)
            hcoh i r'
          have hpa_lt : (prefixAction hpos₂ π₂ i' r).val < 2 * k := by
            change (prefixAction hpos₂ π₂ ⟨i.val, _⟩ ⟨r'.val, _⟩).val < 2 * k; rw [hpa]; omega
          rw [kappaMap_apply_lt k j v hr_lt, kappaMap_apply_lt k j u hpa_lt]
          have hv := congrArg (fun w : MultisetPerm k 2 ↦ w r') heq
          rw [MultisetPerm.permAct_apply] at hv
          exact congrArg (fun x : Fin k ↦ shiftSym k j ⟨x.val, by omega⟩)
            (hv.trans (congrArg u (Fin.ext hpa.symm)))
        · rw [prefixAction_of_lt hπ₂ (Fin.lt_def.mpr (by change i.val < r.val; omega)),
            kappaMap_apply_ge k j v (Nat.le_of_not_lt hr_lt),
            kappaMap_apply_ge k j u (Nat.le_of_not_lt hr_lt)]

/-- Induced subgraph embedding
`κ_k^j : involutionPermGraph k 2 π₁ ↪g involutionPermGraph (k + 1) 2 π₂`. -/
@[expose] def involutionKappaEmb (k : ℕ) (j : Fin (k + 1))
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂) :
    involutionPermGraph k 2 π₁ ↪g involutionPermGraph (k + 1) 2 π₂ where
  toFun := kappaMap k j
  inj' := (kappaEmb k j).injective
  map_rel_iff' {u v} := kappaMap_involution_adj_iff k j hπ₁ hπ₂ hcoh u v

theorem involutionKappaEmb_def (k : ℕ) (j : Fin (k + 1))
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂) :
    (involutionKappaEmb k j hπ₁ hπ₂ hcoh : MultisetPerm k 2 → MultisetPerm (k + 1) 2) =
      kappaMap k j := rfl

@[simp, grind =]
theorem involutionKappaEmb_apply (k : ℕ) (j : Fin (k + 1))
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂) (v : MultisetPerm k 2) :
    involutionKappaEmb k j hπ₁ hπ₂ hcoh v = kappaMap k j v := rfl

/-- The range of `involutionKappaEmb k j` equals `Set.range (kappaEmb k j)`. -/
theorem range_involutionKappaEmb_eq (k : ℕ) (j : Fin (k + 1))
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂) :
    Set.range (involutionKappaEmb k j hπ₁ hπ₂ hcoh) = Set.range (kappaEmb k j) := rfl

/-- Pairwise disjointness of `Set.range (involutionKappaEmb k j)` across `j : Fin (k + 1)`. -/
theorem pairwiseDisjoint_range_involutionKappaEmb (k : ℕ)
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂) :
    (Set.univ : Set (Fin (k + 1))).PairwiseDisjoint
      (fun j ↦ Set.range (involutionKappaEmb k j hπ₁ hπ₂ hcoh)) :=
  pairwiseDisjoint_range_kappaEmb k

/-- Induced subgraph embedding `κ_k^j : pancakePermGraph k 2 ↪g pancakePermGraph (k + 1) 2`. -/
@[expose] def pancakeKappaEmb (k : ℕ) (j : Fin (k + 1)) :
    pancakePermGraph k 2 ↪g pancakePermGraph (k + 1) 2 :=
  involutionKappaEmb k j (isPrefixInvolution_pancakePrefixPerm (k * 2))
    (isPrefixInvolution_pancakePrefixPerm ((k + 1) * 2))
    (isPrefixCoherent_pancakePrefixPerm (by omega))

theorem pancakeKappaEmb_def (k : ℕ) (j : Fin (k + 1)) :
    (pancakeKappaEmb k j : MultisetPerm k 2 → MultisetPerm (k + 1) 2) = kappaMap k j := rfl

@[simp, grind =]
theorem pancakeKappaEmb_apply (k : ℕ) (j : Fin (k + 1)) (v : MultisetPerm k 2) :
    pancakeKappaEmb k j v = kappaMap k j v := rfl

/-- The range of `pancakeKappaEmb k j` equals `Set.range (kappaEmb k j)`. -/
theorem range_pancakeKappaEmb_eq (k : ℕ) (j : Fin (k + 1)) :
    Set.range (pancakeKappaEmb k j) = Set.range (kappaEmb k j) := rfl

/-- Pairwise disjointness of `Set.range (pancakeKappaEmb k j)` across `j : Fin (k + 1)`. -/
theorem pairwiseDisjoint_range_pancakeKappaEmb (k : ℕ) :
    (Set.univ : Set (Fin (k + 1))).PairwiseDisjoint (fun j ↦ Set.range (pancakeKappaEmb k j)) :=
  pairwiseDisjoint_range_kappaEmb k

end PrefixCoherenceAndEmbeddings

/-! ### 3. `1`-Perfect Codes $\Sigma_{2k-1}^k$ and Surviving $\Sigma_a^k$ -/

section SigmaPerfectCodes

private lemma exists_multisetPerm_two_four {k : ℕ} (hk : 1 < k)
    {p₁ p₂ p₃ p₄ : Fin (k * 2)} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    ∃ w : MultisetPerm k 2,
      w p₁ = ⟨0, by omega⟩ ∧ w p₂ = ⟨0, by omega⟩ ∧
      w p₃ = ⟨1, by omega⟩ ∧ w p₄ = ⟨1, by omega⟩ := by
  let a₁ : Fin (k * 2) := ⟨0, by omega⟩; let a₂ : Fin (k * 2) := ⟨1, by omega⟩
  let a₃ : Fin (k * 2) := ⟨2, by omega⟩; let a₄ : Fin (k * 2) := ⟨3, by omega⟩
  have ha12 : a₁ ≠ a₂ := Fin.ne_of_val_ne (by change 0 ≠ 1; omega)
  have ha13 : a₁ ≠ a₃ := Fin.ne_of_val_ne (by change 0 ≠ 2; omega)
  have ha14 : a₁ ≠ a₄ := Fin.ne_of_val_ne (by change 0 ≠ 3; omega)
  have ha23 : a₂ ≠ a₃ := Fin.ne_of_val_ne (by change 1 ≠ 2; omega)
  have ha24 : a₂ ≠ a₄ := Fin.ne_of_val_ne (by change 1 ≠ 3; omega)
  have ha34 : a₃ ≠ a₄ := Fin.ne_of_val_ne (by change 2 ≠ 3; omega)
  let f : ({a₁, a₂, a₃, a₄} : Finset (Fin (k * 2))) ≃
      ({p₁, p₂, p₃, p₄} : Finset (Fin (k * 2))) :=
    { toFun := fun x ↦ if x.1 = a₁ then ⟨p₁, by simp⟩ else if x.1 = a₂ then ⟨p₂, by simp⟩
        else if x.1 = a₃ then ⟨p₃, by simp⟩ else ⟨p₄, by simp⟩
      invFun := fun y ↦ if y.1 = p₁ then ⟨a₁, by simp⟩ else if y.1 = p₂ then ⟨a₂, by simp⟩
        else if y.1 = p₃ then ⟨a₃, by simp⟩ else ⟨a₄, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [ha12.symm, ha13.symm, ha23.symm, ha14.symm, ha24.symm, ha34.symm,
            h12.symm, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
      right_inv := fun ⟨y, hy⟩ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          simp [h12.symm, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm,
            ha12.symm, ha13.symm, ha23.symm, ha14.symm, ha24.symm, ha34.symm] }
  let σ := f.extendSubtype; let c := MultisetPerm.canonicalWord k 2 two_pos
  have hσ : ∀ (x y : Fin (k * 2)) (hx : x ∈ ({a₁, a₂, a₃, a₄} : Finset (Fin (k * 2)))),
      (f ⟨x, hx⟩).1 = y → (c.permAct σ⁻¹) y = c x := fun x y hx hxy ↦ by
    rw [MultisetPerm.permAct_apply, Equiv.Perm.inv_def,
      (σ.symm_apply_eq).mpr ((Equiv.extendSubtype_apply_of_mem f x hx).trans hxy).symm]
  refine ⟨c.permAct σ⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [hσ a₁ p₁ (by simp) (by simp [f])]; exact Fin.ext (by simp [c, a₁])
  · rw [hσ a₂ p₂ (by simp) (by simp [f, ha12.symm])]; exact Fin.ext (by simp [c, a₂])
  · rw [hσ a₃ p₃ (by simp) (by simp [f, ha13.symm, ha23.symm])]; exact Fin.ext (by simp [c, a₃])
  · rw [hσ a₄ p₄ (by simp) (by simp [f, ha14.symm, ha24.symm, ha34.symm])]
    exact Fin.ext (by simp [c, a₄])

private lemma not_isIndepSet_sigmaSet_of_apply_ne {k : ℕ} (hk : 1 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π)
    {a : Fin (2 * k)} (ha : a ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩)
    {r : Fin (k * 2)} (hne : π r (a.cast (Nat.mul_comm 2 k)) ≠ a.cast (Nat.mul_comm 2 k)) :
    ¬ (involutionPermGraph k 2 π).IsIndepSet (MultisetPerm.sigmaSet k (by omega) a) := by
  have hpos : 0 < k * 2 := by omega
  let z : Fin (k * 2) := ⟨0, hpos⟩
  let a' : Fin (k * 2) := a.cast (Nat.mul_comm 2 k); let b := π r a'
  have haz : z ≠ a' := fun h ↦ ha (Fin.ext (by simpa [z, a'] using (congrArg Fin.val h).symm))
  have hbz : z ≠ b := fun h ↦ haz ((π r).injective (by rw [hπ.apply_zero hpos r]; exact h))
  have har : a' < r := by by_contra hle; exact hne (hπ.apply_of_le (not_lt.mp hle))
  have hbr : b < r := by
    by_contra hle; have hfix := hπ.apply_of_le (not_lt.mp hle)
    rw [show π r b = a' from hπ.apply_apply r a'] at hfix; exact hne hfix.symm
  have hzr : z ≠ r := Fin.ne_of_val_ne (by change 0 ≠ r.val; rw [Fin.lt_def] at har; omega)
  obtain ⟨v, hvz, hva, hvb, hvr⟩ :=
    exists_multisetPerm_two_four hk haz hbz hzr (Ne.symm hne) (ne_of_lt har) (ne_of_lt hbr)
  let w := v.permAct (prefixAction hpos π r)
  have hv_mem : v ∈ MultisetPerm.sigmaSet k (by omega) a := by
    rw [MultisetPerm.mem_sigmaSet_iff]; change v z = v a'; rw [hvz, hva]
  have hw_mem : w ∈ MultisetPerm.sigmaSet k (by omega) a := by
    rw [MultisetPerm.mem_sigmaSet_iff]; change w z = w a'
    rw [MultisetPerm.permAct_apply, prefixAction_zero hπ r, MultisetPerm.permAct_apply,
      prefixAction_apply, Equiv.swap_apply_of_ne_of_ne hbz.symm (ne_of_lt hbr), hvr, hvb]
  have hadj : (involutionPermGraph k 2 π).Adj v w :=
    (involutionPermGraph_adj_iff hπ).mpr ⟨hpos, r, Fin.val_ne_of_ne hzr.symm,
      by change v z ≠ v r; rw [hvz, hvr]; exact Fin.ne_of_val_ne Nat.zero_ne_one, rfl⟩
  exact fun hind ↦ hind hv_mem hw_mem hadj.ne hadj

private lemma existsUnique_other_pos_two_pancake {k : ℕ} {v : MultisetPerm k 2} {p : Fin (k * 2)}
    {a : Fin k} (hvp : v p = a) : ∃! q : Fin (k * 2), q ≠ p ∧ v q = a := by
  let S := Finset.univ.filter fun j : Fin (k * 2) ↦ v j = a
  have hp_mem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
  have hcard : (S.erase p).card = 1 := by
    rw [Finset.card_erase_of_mem hp_mem, v.card_filter_coe_eq a]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hqP := Finset.mem_erase.mp (hq ▸ Finset.mem_singleton_self q)
  refine ⟨q, ⟨hqP.1, (Finset.mem_filter.mp hqP.2).2⟩, fun q' ⟨hq'ne, hq'eq⟩ ↦ ?_⟩
  have hm : q' ∈ S.erase p :=
    Finset.mem_erase.mpr ⟨hq'ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'eq⟩⟩
  rwa [hq, Finset.mem_singleton] at hm

/-- If every `π r` fixes `a` (`0 < a.val`), then `Σ_a^k` is a `1`-perfect code in
`involutionPermGraph k 2 π`. -/
theorem isPerfectCode_sigmaSet_of_forall_fix {k : ℕ} (hk : 0 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π)
    {a : Fin (2 * k)} (ha : a ≠ ⟨0, Nat.mul_pos two_pos hk⟩)
    (hfix : ∀ r : Fin (k * 2), π r (a.cast (Nat.mul_comm 2 k)) = a.cast (Nat.mul_comm 2 k)) :
    (involutionPermGraph k 2 π).IsPerfectCode (MultisetPerm.sigmaSet k hk a) := by
  let hpos : 0 < k * 2 := Nat.mul_pos hk two_pos; let z : Fin (k * 2) := ⟨0, hpos⟩
  let a' : Fin (k * 2) := a.cast (Nat.mul_comm 2 k)
  have ha'z : a' ≠ z := fun h ↦ ha (Fin.ext (by simpa [a', z] using congrArg Fin.val h))
  have hact_a : ∀ r : Fin (k * 2), r ≠ a' → prefixAction hpos π r a' = a' := fun r hra ↦ by
    rw [prefixAction_apply, hfix r, Equiv.swap_apply_of_ne_of_ne ha'z hra.symm]
  rw [isPerfectCode_iff]; refine ⟨?_, fun v hv ↦ ?_⟩
  · intro u hu w hw _ hadj
    obtain ⟨hpos', i, _, huj, rfl⟩ := (involutionPermGraph_adj_iff hπ).mp hadj
    have hh : hpos' = hpos := Subsingleton.elim _ _; subst hh
    have hua : u z = u a' := hu; have hwa : u.permAct _ z = u.permAct _ a' := hw
    by_cases hia : i = a'
    · exact huj (hia ▸ hua)
    · rw [MultisetPerm.permAct_apply, prefixAction_zero hπ i, MultisetPerm.permAct_apply,
        hact_a i hia] at hwa; exact huj (hua.trans hwa.symm)
  · have hva : v z ≠ v a' := hv
    obtain ⟨q, ⟨hqa', hvq⟩, hquniq⟩ :=
      existsUnique_other_pos_two_pancake (p := a') (a := v a') rfl
    have hqz : q ≠ z := fun h ↦ hva (h ▸ hvq)
    refine ⟨v.permAct (prefixAction hpos π q), ⟨?_, ?_⟩, fun w ⟨hwS, hadj⟩ ↦ ?_⟩
    · rw [MultisetPerm.mem_sigmaSet_iff]
      change v.permAct (prefixAction hpos π q) z = v.permAct (prefixAction hpos π q) a'
      rw [MultisetPerm.permAct_apply, prefixAction_zero hπ q, MultisetPerm.permAct_apply,
        hact_a q hqa']; exact hvq
    · exact (involutionPermGraph_adj_iff hπ).mpr
        ⟨hpos, q, fun h ↦ hqz (Fin.ext h), fun h ↦ hva (h.trans hvq), rfl⟩
    · obtain ⟨hpos', m, _, _, rfl⟩ := (involutionPermGraph_adj_iff hπ).mp hadj
      have hh : hpos' = hpos := Subsingleton.elim _ _; subst hh
      have hwa : v.permAct (prefixAction hpos π m) z = v.permAct (prefixAction hpos π m) a' := hwS
      have hma : m ≠ a' := fun h ↦ by
        rw [h, MultisetPerm.permAct_apply, prefixAction_zero hπ a', MultisetPerm.permAct_apply,
          prefixAction_self hπ a'] at hwa
        exact hva hwa.symm
      rw [MultisetPerm.permAct_apply, prefixAction_zero hπ m, MultisetPerm.permAct_apply,
        hact_a m hma] at hwa
      rw [hquniq m ⟨hma, hwa⟩]

/-- Complete characterization (`1 < k`, `a ≠ 0`): `Σ_a^k` is a `1`-perfect code in
`involutionPermGraph k 2 π` iff every component `π r` fixes position `a`. -/
theorem isPerfectCode_sigmaSet_iff_forall_fix {k : ℕ} (hk : 1 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π)
    {a : Fin (2 * k)} (ha : a ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    (involutionPermGraph k 2 π).IsPerfectCode (MultisetPerm.sigmaSet k (by omega) a) ↔
      ∀ r : Fin (k * 2), π r (a.cast (Nat.mul_comm 2 k)) = a.cast (Nat.mul_comm 2 k) :=
  ⟨fun hpc r ↦ by
    by_contra hne; exact not_isIndepSet_sigmaSet_of_apply_ne hk hπ ha hne hpc.isIndepSet,
   isPerfectCode_sigmaSet_of_forall_fix (by omega) hπ ha⟩

/-- For every `0 < k` and `IsPrefixInvolution (k * 2) π`, `Σ_{2k-1}^k` is a `1`-perfect code in
`involutionPermGraph k 2 π`. -/
theorem isPerfectCode_sigmaSet_last_involutionPermGraph {k : ℕ} (hk : 0 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π) :
    (involutionPermGraph k 2 π).IsPerfectCode
      (MultisetPerm.sigmaSet k hk ⟨2 * k - 1, by omega⟩) :=
  isPerfectCode_sigmaSet_of_forall_fix hk hπ (Fin.ne_of_val_ne (by change 2 * k - 1 ≠ 0; omega))
    fun r ↦ hπ.apply_of_le (by have := r.isLt; simp only [Fin.val_cast]; omega)

/-- For every `0 < k`, `Σ_{2k-1}^k` is a `1`-perfect code in `PC_k^2`. -/
theorem isPerfectCode_sigmaSet_last_pancake {k : ℕ} (hk : 0 < k) :
    (pancakePermGraph k 2).IsPerfectCode (MultisetPerm.sigmaSet k hk ⟨2 * k - 1, by omega⟩) :=
  isPerfectCode_sigmaSet_last_involutionPermGraph hk
    (isPrefixInvolution_pancakePrefixPerm (k * 2))

/-- `Σ_{2k-1}^k` is an `IsEllPerfectCode _ 1` in every `involutionPermGraph k 2 π` (`0 < k`). -/
theorem isEllPerfectCode_one_sigmaSet_last_involutionPermGraph {k : ℕ} (hk : 0 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π) :
    IsEllPerfectCode (involutionPermGraph k 2 π) 1
      (MultisetPerm.sigmaSet k hk ⟨2 * k - 1, by omega⟩) :=
  (isEllPerfectCode_one_iff_isPerfectCode_of_isIndepSet (three_lt_egirth_involutionPermGraph hπ)
    (isPerfectCode_sigmaSet_last_involutionPermGraph hk hπ).isIndepSet).mpr
    (isPerfectCode_sigmaSet_last_involutionPermGraph hk hπ)

/-- `Σ_{2k-1}^k` is an `IsEllPerfectCode _ 1` in `PC_k^2` (`0 < k`). -/
theorem isEllPerfectCode_one_sigmaSet_last_pancake {k : ℕ} (hk : 0 < k) :
    IsEllPerfectCode (pancakePermGraph k 2) 1
      (MultisetPerm.sigmaSet k hk ⟨2 * k - 1, by omega⟩) :=
  isEllPerfectCode_one_sigmaSet_last_involutionPermGraph hk
    (isPrefixInvolution_pancakePrefixPerm (k * 2))

end SigmaPerfectCodes

/-! ### 4. Disjoint Neighborliness of `involutionPermGraph` and $PC_k^2$ -/

section DisjointNeighborliness

/-- Every vertex in `N(κ_k^j(V_k^2))` inside `involutionPermGraph (k + 1) 2 π₂` has initial entry
`w 0 = j`. -/
theorem extNeighbors_involutionKappaEmb_fst_eq {k : ℕ} (hk : 0 < k) (j : Fin (k + 1))
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂)
    {w : MultisetPerm (k + 1) 2}
    (hw : w ∈ extNeighbors (involutionPermGraph (k + 1) 2 π₂)
      (Set.range (involutionKappaEmb k j hπ₁ hπ₂ hcoh))) :
    w ⟨0, by omega⟩ = j := by
  rw [mem_extNeighbors_iff, range_involutionKappaEmb_eq] at hw
  obtain ⟨hw_not, u, hu, hadj⟩ := hw; rw [mem_range_kappaEmb_iff] at hu hw_not
  obtain ⟨_, i, _, _, rfl⟩ := (involutionPermGraph_adj_iff hπ₂).mp hadj
  have hi_ge : 2 * k ≤ i.val := by
    by_contra hi_lt; apply hw_not
    exact ⟨by rw [MultisetPerm.permAct_apply, prefixAction_of_lt hπ₂
              (Fin.lt_def.mpr (by change i.val < 2 * k; omega)), hu.1],
      by rw [MultisetPerm.permAct_apply, prefixAction_of_lt hπ₂
              (Fin.lt_def.mpr (by change i.val < 2 * k + 1; omega)), hu.2]⟩
  rw [MultisetPerm.permAct_apply, prefixAction_zero hπ₂ i]
  rcases Nat.eq_or_lt_of_le hi_ge with hi2k | hi2k1
  · exact (show i = ⟨2 * k, by omega⟩ from Fin.ext hi2k.symm) ▸ hu.1
  · exact (show i = ⟨2 * k + 1, by omega⟩ from
      Fin.ext (by have := i.isLt; change i.val = 2 * k + 1; omega)) ▸ hu.2

/-- Pairwise disjointness of `N(κ_k^j(V_k^2))` across `j : Fin (k + 1)`. -/
theorem pairwiseDisjoint_extNeighbors_involutionKappaEmb {k : ℕ} (hk : 0 < k)
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂) :
    (Set.univ : Set (Fin (k + 1))).PairwiseDisjoint
      (fun j ↦ extNeighbors (involutionPermGraph (k + 1) 2 π₂)
        (Set.range (involutionKappaEmb k j hπ₁ hπ₂ hcoh))) :=
  fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    hne ((extNeighbors_involutionKappaEmb_fst_eq hk j₁ hπ₁ hπ₂ hcoh hw₁).symm.trans
      (extNeighbors_involutionKappaEmb_fst_eq hk j₂ hπ₁ hπ₂ hcoh hw₂))

private lemma prefix_last_pred_bounds {k : ℕ} (hk : 0 < k)
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂) :
    0 < (π₂ ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩).val ∧
      (π₂ ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩).val < 2 * k + 1 := by
  let p := π₂ ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩
  have hp0 : p ≠ ⟨0, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val ((π₂ ⟨2 * k + 1, by omega⟩).injective
      (h.trans (hπ₂.apply_zero (by omega) ⟨2 * k + 1, by omega⟩).symm))
    change 2 * k = 0 at hv; omega
  have hp_last : p ≠ ⟨2 * k + 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val ((π₂ ⟨2 * k + 1, by omega⟩).injective
      (h.trans (hπ₂.apply_self ⟨2 * k + 1, by omega⟩).symm))
    change 2 * k = 2 * k + 1 at hv; omega
  have hp0' : p.val ≠ 0 := fun h ↦ hp0 (Fin.ext h)
  have hp_last' : p.val ≠ 2 * k + 1 := fun h ↦ hp_last (Fin.ext h)
  have := p.isLt; omega

/-- Disjointness of `Σ_{π₂ (2k+1) (2k)}^{k+1}` and `Σ_{2k+1}^{k+1}` for `0 < k`. -/
theorem disjoint_sigmaSet_prefix_and_last {k : ℕ} (hk : 0 < k)
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂) :
    Disjoint
      (MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k)
        ⟨(π₂ ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩).val, by omega⟩)
      (MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨2 * k + 1, by omega⟩) := by
  let p := π₂ ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩
  obtain ⟨hp_pos, hp_lt⟩ := prefix_last_pred_bounds hk hπ₂
  exact MultisetPerm.pairwiseDisjoint_sigmaSet (k + 1) (Nat.succ_pos k)
    (Fin.ne_of_val_ne (by change p.val ≠ 0; omega))
    (Fin.ne_of_val_ne (by change 2 * k + 1 ≠ 0; omega))
    (Fin.ne_of_val_ne (by change p.val ≠ 2 * k + 1; omega))

private lemma ne_zero_of_mem_sigmaSet {k : ℕ} (hk : 0 < k) {a b : Fin (2 * k)}
    (ha : a.val ≠ 0) (hb : b.val ≠ 0) (hab : a ≠ b) {w : MultisetPerm k 2}
    (hw : w ∈ MultisetPerm.sigmaSet k hk a) :
    w (b.cast (Nat.mul_comm 2 k)) ≠ w ⟨0, Nat.mul_pos hk two_pos⟩ := fun h ↦ hab <| by
  obtain ⟨_, _, hu⟩ := MultisetPerm.existsUnique_eq_zero_of_two hk w
  exact (hu a ⟨Fin.ne_of_val_ne ha, hw⟩).trans (hu b ⟨Fin.ne_of_val_ne hb, h.symm⟩).symm

/-- Disjoint neighborliness for general prefix-involution chains (`0 < k`):
`⋃ j, N(κ_k^j(V_k^2)) = Σ_{π₂ (2k+1) (2k)}^{k+1} ∪ Σ_{2k+1}^{k+1}`. -/
theorem iUnion_extNeighbors_involutionKappaEmb {k : ℕ} (hk : 0 < k)
    {π₁ : Fin (k * 2) → Equiv.Perm (Fin (k * 2))}
    {π₂ : Fin ((k + 1) * 2) → Equiv.Perm (Fin ((k + 1) * 2))}
    (hπ₁ : IsPrefixInvolution (k * 2) π₁) (hπ₂ : IsPrefixInvolution ((k + 1) * 2) π₂)
    (hcoh : IsPrefixCoherent (k * 2) ((k + 1) * 2) (by omega) π₁ π₂) :
    (⋃ j : Fin (k + 1),
      extNeighbors (involutionPermGraph (k + 1) 2 π₂)
        (Set.range (involutionKappaEmb k j hπ₁ hπ₂ hcoh))) =
      MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k)
          ⟨(π₂ ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩).val, by omega⟩ ∪
        MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨2 * k + 1, by omega⟩ := by
  let p := π₂ ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩
  obtain ⟨hp_pos, hp_lt⟩ := prefix_last_pred_bounds hk hπ₂
  have hpa_p : prefixAction (by omega : 0 < (k + 1) * 2) π₂ ⟨2 * k + 1, by omega⟩ p =
      ⟨2 * k, by omega⟩ := by
    rw [prefixAction_apply, hπ₂.apply_apply]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by change 2 * k ≠ 0; omega))
      (Fin.ne_of_val_ne (by change 2 * k ≠ 2 * k + 1; omega))
  have hpa_2k : prefixAction (by omega : 0 < (k + 1) * 2) π₂ ⟨2 * k + 1, by omega⟩
      ⟨2 * k, by omega⟩ = p := by
    rw [prefixAction_apply]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by change p.val ≠ 0; omega))
      (Fin.ne_of_val_ne (by change p.val ≠ 2 * k + 1; omega))
  ext w; simp only [Set.mem_iUnion, mem_extNeighbors_iff, range_involutionKappaEmb_eq,
    Set.mem_union]
  constructor
  · rintro ⟨j, hw_not, u, hu, hadj⟩
    have hw0 := extNeighbors_involutionKappaEmb_fst_eq hk j hπ₁ hπ₂ hcoh
      (mem_extNeighbors_iff.mpr ⟨hw_not, u, hu, hadj⟩)
    rw [mem_range_kappaEmb_iff] at hu hw_not
    obtain ⟨_, i, _, _, heq_w⟩ := (involutionPermGraph_adj_iff hπ₂).mp hadj
    have hi_ge : 2 * k ≤ i.val := by
      by_contra hi_lt; apply hw_not
      exact ⟨by rw [heq_w, MultisetPerm.permAct_apply, prefixAction_of_lt hπ₂
                (Fin.lt_def.mpr (by change i.val < 2 * k; omega)), hu.1],
        by rw [heq_w, MultisetPerm.permAct_apply, prefixAction_of_lt hπ₂
                (Fin.lt_def.mpr (by change i.val < 2 * k + 1; omega)), hu.2]⟩
    rcases Nat.eq_or_lt_of_le hi_ge with hi2k | hi2k1
    · right; rw [MultisetPerm.mem_sigmaSet_iff]
      have hw_last : w ⟨2 * k + 1, by omega⟩ = j := by
        rw [heq_w, MultisetPerm.permAct_apply, show i = ⟨2 * k, by omega⟩ from Fin.ext hi2k.symm,
          prefixAction_of_lt hπ₂ (Fin.lt_def.mpr (by change 2 * k < 2 * k + 1; omega)), hu.2]
      exact hw0.trans hw_last.symm
    · left; rw [MultisetPerm.mem_sigmaSet_iff]
      have hwp : w p = j := by
        rw [heq_w, MultisetPerm.permAct_apply,
          show i = ⟨2 * k + 1, by omega⟩ from
            Fin.ext (by have := i.isLt; change i.val = 2 * k + 1; omega), hpa_p, hu.1]
      exact hw0.trans hwp.symm
  · rintro (hp_mem | hlast_mem)
    · let j := w ⟨0, by omega⟩
      have hne_last : w ⟨2 * k + 1, by omega⟩ ≠ j :=
        ne_zero_of_mem_sigmaSet (Nat.succ_pos k) (a := ⟨p.val, by omega⟩)
          (b := ⟨2 * k + 1, by omega⟩) (by change p.val ≠ 0; omega)
          (by change 2 * k + 1 ≠ 0; omega)
          (Fin.ne_of_val_ne (by change p.val ≠ 2 * k + 1; omega)) hp_mem
      let u := w.permAct (prefixAction (by omega : 0 < (k + 1) * 2) π₂ ⟨2 * k + 1, by omega⟩)
      refine ⟨j, fun hmem ↦ hne_last ((mem_range_kappaEmb_iff k j w).mp hmem).2, u, ?_,
        ((involutionPermGraph_adj_iff hπ₂).mpr
          ⟨by omega, ⟨2 * k + 1, by omega⟩, by change 2 * k + 1 ≠ 0; omega,
            hne_last.symm, rfl⟩).symm⟩
      rw [mem_range_kappaEmb_iff]
      exact ⟨by rw [MultisetPerm.permAct_apply, hpa_2k]; exact hp_mem.symm,
        by rw [MultisetPerm.permAct_apply, prefixAction_self hπ₂ ⟨2 * k + 1, by omega⟩]⟩
    · let j := w ⟨0, by omega⟩
      have hne_prev : w ⟨2 * k, by omega⟩ ≠ j :=
        ne_zero_of_mem_sigmaSet (Nat.succ_pos k) (a := ⟨2 * k + 1, by omega⟩)
          (b := ⟨2 * k, by omega⟩) (by change 2 * k + 1 ≠ 0; omega)
          (by change 2 * k ≠ 0; omega)
          (Fin.ne_of_val_ne (by change 2 * k + 1 ≠ 2 * k; omega)) hlast_mem
      let u := w.permAct (prefixAction (by omega : 0 < (k + 1) * 2) π₂ ⟨2 * k, by omega⟩)
      refine ⟨j, fun hmem ↦ hne_prev ((mem_range_kappaEmb_iff k j w).mp hmem).1, u, ?_,
        ((involutionPermGraph_adj_iff hπ₂).mpr
          ⟨by omega, ⟨2 * k, by omega⟩, by change 2 * k ≠ 0; omega,
            hne_prev.symm, rfl⟩).symm⟩
      rw [mem_range_kappaEmb_iff]
      exact ⟨by rw [MultisetPerm.permAct_apply, prefixAction_self hπ₂ ⟨2 * k, by omega⟩],
        by rw [MultisetPerm.permAct_apply,
          prefixAction_of_lt hπ₂ (Fin.lt_def.mpr (by change 2 * k < 2 * k + 1; omega))]
           exact hlast_mem.symm⟩

/-- `pancakePrefixPerm ((k + 1) * 2) ⟨2 * k + 1, _⟩ ⟨2 * k, _⟩ = ⟨1, _⟩` for `0 < k`. -/
theorem pancakePrefixPerm_last_pred {k : ℕ} (hk : 0 < k) :
    pancakePrefixPerm ((k + 1) * 2) ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩ = ⟨1, by omega⟩ :=
  Fin.ext <| by
    rw [pancakePrefixPerm_apply]
    split_ifs with h <;> dsimp only at h ⊢ <;> omega

/-- Every vertex in `N(κ_k^j(V_k^2))` inside `PC_{k+1}^2` has initial entry `w 0 = j`. -/
theorem extNeighbors_pancakeKappaEmb_fst_eq {k : ℕ} (hk : 0 < k) (j : Fin (k + 1))
    {w : MultisetPerm (k + 1) 2}
    (hw : w ∈ extNeighbors (pancakePermGraph (k + 1) 2) (Set.range (pancakeKappaEmb k j))) :
    w ⟨0, by omega⟩ = j :=
  extNeighbors_involutionKappaEmb_fst_eq hk j (isPrefixInvolution_pancakePrefixPerm (k * 2))
    (isPrefixInvolution_pancakePrefixPerm ((k + 1) * 2))
    (isPrefixCoherent_pancakePrefixPerm (by omega)) hw

/-- Pairwise disjointness of `N(κ_k^j(V_k^2))` across `j : Fin (k + 1)` in `PC_{k+1}^2`. -/
theorem pairwiseDisjoint_extNeighbors_pancakeKappaEmb {k : ℕ} (hk : 0 < k) :
    (Set.univ : Set (Fin (k + 1))).PairwiseDisjoint
      (fun j ↦ extNeighbors (pancakePermGraph (k + 1) 2) (Set.range (pancakeKappaEmb k j))) :=
  pairwiseDisjoint_extNeighbors_involutionKappaEmb hk
    (isPrefixInvolution_pancakePrefixPerm (k * 2))
    (isPrefixInvolution_pancakePrefixPerm ((k + 1) * 2))
    (isPrefixCoherent_pancakePrefixPerm (by omega))

/-- Disjointness of `Σ_1^{k+1}` and `Σ_{2k+1}^{k+1}` for `0 < k`. -/
theorem disjoint_sigmaSet_one_and_last {k : ℕ} (hk : 0 < k) :
    Disjoint
      (MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨1, by omega⟩)
      (MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨2 * k + 1, by omega⟩) :=
  MultisetPerm.pairwiseDisjoint_sigmaSet (k + 1) (Nat.succ_pos k)
    (Fin.ne_of_val_ne (by change 1 ≠ 0; omega))
    (Fin.ne_of_val_ne (by change 2 * k + 1 ≠ 0; omega))
    (Fin.ne_of_val_ne (by change 1 ≠ 2 * k + 1; omega))

/-- Disjoint neighborliness for $PC_k^2 \hookrightarrow PC_{k+1}^2$ (`0 < k`):
`⋃ j, N(κ_k^j(V_k^2)) = Σ_1^{k+1} ∪ Σ_{2k+1}^{k+1}`. -/
theorem iUnion_extNeighbors_pancakeKappaEmb {k : ℕ} (hk : 0 < k) :
    (⋃ j : Fin (k + 1),
      extNeighbors (pancakePermGraph (k + 1) 2) (Set.range (pancakeKappaEmb k j))) =
      MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨1, by omega⟩ ∪
        MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨2 * k + 1, by omega⟩ := by
  have h := iUnion_extNeighbors_involutionKappaEmb hk
    (isPrefixInvolution_pancakePrefixPerm (k * 2))
    (isPrefixInvolution_pancakePrefixPerm ((k + 1) * 2))
    (isPrefixCoherent_pancakePrefixPerm (by omega))
  have hset :
      MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k)
          ⟨(pancakePrefixPerm ((k + 1) * 2) ⟨2 * k + 1, by omega⟩ ⟨2 * k, by omega⟩).val,
            by omega⟩ =
        MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨1, by omega⟩ :=
    congrArg (MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k))
      (Fin.ext (by simpa using congrArg Fin.val (pancakePrefixPerm_last_pred hk)))
  rwa [hset] at h

end DisjointNeighborliness

/-! ### 5. Thick Local Schreier Coset Realization -/

section ThickLocalSchreier

/-- Local generator set `S(Hg) = { (0 i) * π_i | v_i ≠ v_0 }` assigned to right coset `q`
representing `v = rightQuotientEquivMultisetPerm k ℓ hℓ q`. -/
@[expose] noncomputable def localPrefixGenSet (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ)
    (π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ)))
    (q : Quotient (QuotientGroup.rightRel (MultisetPerm.blockStabilizer k ℓ hℓ))) :
    Set (Equiv.Perm (Fin (k * ℓ))) :=
  let v := rightQuotientEquivMultisetPerm k ℓ hℓ q
  {σ | ∃ i : Fin (k * ℓ),
    v i ≠ v (MultisetPerm.zeroFin hk hℓ) ∧ σ = prefixAction (Nat.mul_pos hk hℓ) π i}

theorem localPrefixGenSet_def (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ)
    (π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ)))
    (q : Quotient (QuotientGroup.rightRel (MultisetPerm.blockStabilizer k ℓ hℓ))) :
    localPrefixGenSet k ℓ hk hℓ π q =
      {σ | ∃ i : Fin (k * ℓ),
        rightQuotientEquivMultisetPerm k ℓ hℓ q i ≠
          rightQuotientEquivMultisetPerm k ℓ hℓ q (MultisetPerm.zeroFin hk hℓ) ∧
          σ = prefixAction (Nat.mul_pos hk hℓ) π i} := rfl

@[simp, grind =]
theorem mem_localPrefixGenSet_iff (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ)
    (π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ)))
    (q : Quotient (QuotientGroup.rightRel (MultisetPerm.blockStabilizer k ℓ hℓ)))
    (σ : Equiv.Perm (Fin (k * ℓ))) :
    σ ∈ localPrefixGenSet k ℓ hk hℓ π q ↔
      ∃ i : Fin (k * ℓ),
        rightQuotientEquivMultisetPerm k ℓ hℓ q i ≠
          rightQuotientEquivMultisetPerm k ℓ hℓ q (MultisetPerm.zeroFin hk hℓ) ∧
          σ = prefixAction (Nat.mul_pos hk hℓ) π i := Iff.rfl

/-- Loop-freedom of `localPrefixGenSet`: no local generator fixes its own coset `q`. -/
theorem localPrefixGenSet_loopless {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π)
    (q : Quotient (QuotientGroup.rightRel (MultisetPerm.blockStabilizer k ℓ hℓ)))
    {s : Equiv.Perm (Fin (k * ℓ))} (hs : s ∈ localPrefixGenSet k ℓ hk hℓ π q) :
    MulOpposite.op s • q ≠ q := by
  obtain ⟨i, hne, rfl⟩ := (mem_localPrefixGenSet_iff k ℓ hk hℓ π q s).mp hs
  intro hfix
  have h0 := congrArg (fun w : MultisetPerm k ℓ ↦ w (MultisetPerm.zeroFin hk hℓ))
    ((rightQuotientEquivMultisetPerm_op_smul k ℓ hℓ q _).symm.trans
      (congrArg (rightQuotientEquivMultisetPerm k ℓ hℓ) hfix))
  rw [MultisetPerm.permAct_apply,
    show MultisetPerm.zeroFin hk hℓ = ⟨0, Nat.mul_pos hk hℓ⟩ from rfl,
    prefixAction_zero hπ i] at h0
  exact hne h0

/-- Exact local generator cardinality (`thickness`): `(localPrefixGenSet k ℓ hk hℓ π q).ncard =
(k - 1) * ℓ`. -/
theorem ncard_localPrefixGenSet {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π)
    (q : Quotient (QuotientGroup.rightRel (MultisetPerm.blockStabilizer k ℓ hℓ))) :
    (localPrefixGenSet k ℓ hk hℓ π q).ncard = (k - 1) * ℓ := by
  let v := rightQuotientEquivMultisetPerm k ℓ hℓ q; let z := MultisetPerm.zeroFin hk hℓ
  have heq : localPrefixGenSet k ℓ hk hℓ π q =
      prefixAction (Nat.mul_pos hk hℓ) π ''
        ↑(Finset.univ.filter fun i : Fin (k * ℓ) ↦ v i ≠ v z) := by
    ext s; rw [mem_localPrefixGenSet_iff, Set.mem_image]; simp [v, z, eq_comm]
  have hcompl : (Finset.univ.filter fun i : Fin (k * ℓ) ↦ v i ≠ v z).card = (k - 1) * ℓ := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k * ℓ)))) (p := fun i : Fin (k * ℓ) ↦ v i = v z)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    rw [v.card_filter_coe_eq (v z), Nat.sub_mul, one_mul] at *
    change (Finset.univ.filter fun i : Fin (k * ℓ) ↦ ¬v i = v z).card = k * ℓ - ℓ; omega
  rw [heq, Set.ncard_image_of_injective _ (prefixAction_injective (Nat.mul_pos hk hℓ) hπ),
    Set.ncard_coe_finset, hcompl]

/-- Local generator cardinality for `ℓ = 2`: `2 * k - 2`. -/
theorem ncard_localPrefixGenSet_two {k : ℕ} (hk : 0 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π)
    (q : Quotient (QuotientGroup.rightRel (MultisetPerm.blockStabilizer k 2 two_pos))) :
    (localPrefixGenSet k 2 hk two_pos π q).ncard = 2 * k - 2 :=
  (ncard_localPrefixGenSet hk two_pos hπ q).trans (by omega)

/-- Loop-free Schreier local coset graph isomorphism onto `involutionPermGraph k ℓ π`. -/
noncomputable def schreierLocalCosetIsoInvolutionPermGraph (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ)
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π) :
    schreierLocalCosetGraph (MultisetPerm.blockStabilizer k ℓ hℓ)
      (localPrefixGenSet k ℓ hk hℓ π) ≃g involutionPermGraph k ℓ π where
  toEquiv := rightQuotientEquivMultisetPerm k ℓ hℓ
  map_rel_iff' {q₁ q₂} := by
    let hpos : 0 < k * ℓ := Nat.mul_pos hk hℓ; let e := rightQuotientEquivMultisetPerm k ℓ hℓ
    change (involutionPermGraph k ℓ π).Adj (e q₁) (e q₂) ↔
      (schreierLocalCosetGraph (MultisetPerm.blockStabilizer k ℓ hℓ)
        (localPrefixGenSet k ℓ hk hℓ π)).Adj q₁ q₂
    rw [schreierLocalCosetGraph_adj, involutionPermGraph_adj_iff hπ]
    constructor
    · rintro ⟨hpos', i, _, hne, heq⟩
      have hh : hpos' = hpos := Subsingleton.elim _ _; subst hh
      have hne_q : q₁ ≠ q₂ := fun h ↦ by
        have h0 := congrArg (fun w : MultisetPerm k ℓ ↦ w ⟨0, hpos⟩) ((congrArg e h).trans heq)
        rw [MultisetPerm.permAct_apply, prefixAction_zero hπ i] at h0; exact hne h0
      exact ⟨hne_q, Or.inl ⟨prefixAction hpos π i,
        (mem_localPrefixGenSet_iff k ℓ hk hℓ π q₁ _).mpr ⟨i, hne.symm, rfl⟩,
        e.injective ((rightQuotientEquivMultisetPerm_op_smul k ℓ hℓ q₁ _).symm ▸ heq)⟩⟩
    · rintro ⟨_, ⟨s, hs, hmul⟩ | ⟨s, hs, hmul⟩⟩
      · obtain ⟨i, hne, rfl⟩ := (mem_localPrefixGenSet_iff k ℓ hk hℓ π q₁ s).mp hs
        exact ⟨hpos, i, fun h ↦ hne (congrArg (e q₁) (Fin.ext h)), hne.symm,
          (congrArg e hmul).trans (rightQuotientEquivMultisetPerm_op_smul k ℓ hℓ q₁ _)⟩
      · obtain ⟨i, hne, rfl⟩ := (mem_localPrefixGenSet_iff k ℓ hk hℓ π q₂ s).mp hs
        have hact : e q₁ = (e q₂).permAct (prefixAction hpos π i) :=
          (congrArg e hmul).trans (rightQuotientEquivMultisetPerm_op_smul k ℓ hℓ q₂ _)
        refine ⟨hpos, i, fun h ↦ hne (congrArg (e q₂) (Fin.ext h)), ?_, ?_⟩
        · rw [hact, MultisetPerm.permAct_apply, MultisetPerm.permAct_apply,
            prefixAction_zero hπ i, prefixAction_self hπ i]; exact hne
        · rw [hact, ← MultisetPerm.permAct_mul, prefixAction_mul_self hπ i,
            MultisetPerm.permAct_one]

/-- Loop-free Schreier local coset graph isomorphism onto `pancakePermGraph k ℓ`. -/
noncomputable def schreierLocalCosetIsoPancake (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) :
    schreierLocalCosetGraph (MultisetPerm.blockStabilizer k ℓ hℓ)
      (localPrefixGenSet k ℓ hk hℓ (pancakePrefixPerm (k * ℓ))) ≃g pancakePermGraph k ℓ :=
  schreierLocalCosetIsoInvolutionPermGraph k ℓ hk hℓ
    (isPrefixInvolution_pancakePrefixPerm (k * ℓ))

end ThickLocalSchreier

/-! ### 6. Section 9 Obstructions and Errata Refutations -/

section SectionNineObstructions

/-- For every `1 < k` and `0 < a.val < 2 * k - 1`, `Σ_a^k` is not independent in `PC_k^2`
because `pancakePrefixPerm (k * 2) ⟨2 * k - 1, _⟩` moves `a` (`(2k - 1) - a ≠ a`). -/
theorem not_isIndepSet_sigmaSet_lt_last_pancake {k : ℕ} (hk : 1 < k)
    {a : Fin (2 * k)} (ha0 : 0 < a.val) (halast : a.val < 2 * k - 1) :
    ¬ (pancakePermGraph k 2).IsIndepSet (MultisetPerm.sigmaSet k (by omega) a) := by
  refine not_isIndepSet_sigmaSet_of_apply_ne hk (isPrefixInvolution_pancakePrefixPerm (k * 2))
    (Fin.ne_of_val_ne (by change a.val ≠ 0; omega)) (r := ⟨2 * k - 1, by omega⟩) fun h ↦ ?_
  have hval := congrArg Fin.val h; rw [pancakePrefixPerm_apply] at hval
  simp only [Fin.val_cast, ha0, halast, and_self, ↓reduceIte, Fin.val_mk] at hval; omega

/-- For every `1 < k` and `0 < a.val < 2 * k - 1`, `Σ_a^k` is not a `1`-perfect code in
`PC_k^2`. -/
theorem not_isPerfectCode_sigmaSet_lt_last_pancake {k : ℕ} (hk : 1 < k)
    {a : Fin (2 * k)} (ha0 : 0 < a.val) (halast : a.val < 2 * k - 1) :
    ¬ (pancakePermGraph k 2).IsPerfectCode (MultisetPerm.sigmaSet k (by omega) a) :=
  fun h ↦ not_isIndepSet_sigmaSet_lt_last_pancake hk ha0 halast h.isIndepSet

/-- For every `1 < k`, `Σ_1^k` is not an independent set in `PC_k^2`. -/
theorem not_isIndepSet_sigmaSet_one_pancake {k : ℕ} (hk : 1 < k) :
    ¬ (pancakePermGraph k 2).IsIndepSet (MultisetPerm.sigmaSet k (by omega) ⟨1, by omega⟩) :=
  not_isIndepSet_sigmaSet_lt_last_pancake hk (by simp) (by change 1 < 2 * k - 1; omega)

/-- For every `1 < k`, `Σ_1^k` is not a `1`-perfect code in `PC_k^2`. -/
theorem not_isPerfectCode_sigmaSet_one_pancake {k : ℕ} (hk : 1 < k) :
    ¬ (pancakePermGraph k 2).IsPerfectCode (MultisetPerm.sigmaSet k (by omega) ⟨1, by omega⟩) :=
  fun h ↦ not_isIndepSet_sigmaSet_one_pancake hk h.isIndepSet

/-- Concrete `PC_2^2` dichotomy: `Σ_1^2` and `Σ_2^2` fail to be `1`-perfect codes, whereas
`Σ_3^2` is a `1`-perfect code. -/
theorem pancake_two_two_sigmaSet_dichotomy :
    ¬ (pancakePermGraph 2 2).IsPerfectCode (MultisetPerm.sigmaSet 2 two_pos ⟨1, by decide⟩) ∧
    ¬ (pancakePermGraph 2 2).IsPerfectCode (MultisetPerm.sigmaSet 2 two_pos ⟨2, by decide⟩) ∧
    (pancakePermGraph 2 2).IsPerfectCode (MultisetPerm.sigmaSet 2 two_pos ⟨3, by decide⟩) :=
  ⟨not_isPerfectCode_sigmaSet_lt_last_pancake (by omega) (by decide) (by decide),
   not_isPerfectCode_sigmaSet_lt_last_pancake (by omega) (by decide) (by decide),
   isPerfectCode_sigmaSet_last_pancake two_pos⟩

/-- Concrete `PC_3^2` dichotomy: `Σ_1^3, ..., Σ_4^3` fail to be `1`-perfect codes, whereas
`Σ_5^3` is a `1`-perfect code. -/
theorem pancake_three_two_sigmaSet_dichotomy :
    (¬ (pancakePermGraph 3 2).IsPerfectCode (MultisetPerm.sigmaSet 3 (by omega) ⟨1, by decide⟩) ∧
     ¬ (pancakePermGraph 3 2).IsPerfectCode (MultisetPerm.sigmaSet 3 (by omega) ⟨2, by decide⟩) ∧
     ¬ (pancakePermGraph 3 2).IsPerfectCode (MultisetPerm.sigmaSet 3 (by omega) ⟨3, by decide⟩) ∧
     ¬ (pancakePermGraph 3 2).IsPerfectCode (MultisetPerm.sigmaSet 3 (by omega) ⟨4, by decide⟩)) ∧
    (pancakePermGraph 3 2).IsPerfectCode (MultisetPerm.sigmaSet 3 (by omega) ⟨5, by decide⟩) :=
  ⟨⟨not_isPerfectCode_sigmaSet_lt_last_pancake (by omega) (by decide) (by decide),
    not_isPerfectCode_sigmaSet_lt_last_pancake (by omega) (by decide) (by decide),
    not_isPerfectCode_sigmaSet_lt_last_pancake (by omega) (by decide) (by decide),
    not_isPerfectCode_sigmaSet_lt_last_pancake (by omega) (by decide) (by decide)⟩,
   isPerfectCode_sigmaSet_last_pancake (by omega)⟩

/-- If `1 < k` and `π` is not identically `1`, then at least one `Σ_a^k` (`a ≠ 0`) fails to be
independent in `involutionPermGraph k 2 π`. -/
theorem exists_not_isIndepSet_sigmaSet_of_ne_one {k : ℕ} (hk : 1 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π)
    (hne : ∃ r : Fin (k * 2), π r ≠ 1) :
    ∃ a : Fin (2 * k), a ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩ ∧
      ¬ (involutionPermGraph k 2 π).IsIndepSet (MultisetPerm.sigmaSet k (by omega) a) := by
  obtain ⟨r, hr⟩ := hne
  have hex : ∃ p : Fin (k * 2), π r p ≠ p := by
    by_contra hall; push Not at hall; exact hr (Equiv.Perm.ext hall)
  obtain ⟨p, hp⟩ := hex
  have hp0 : p.val ≠ 0 := fun h0 ↦
    hp ((show p = ⟨0, by omega⟩ from Fin.ext h0) ▸ hπ.apply_zero (by omega) r)
  let a : Fin (2 * k) := p.cast (Nat.mul_comm k 2)
  exact ⟨a, Fin.ne_of_val_ne (by simp only [Fin.val_cast, a]; exact hp0),
    not_isIndepSet_sigmaSet_of_apply_ne hk hπ
      (Fin.ne_of_val_ne (by simp only [Fin.val_cast, a]; exact hp0))
      (r := r) (by simpa [a] using hp)⟩

/-- Prefix-involution family on `Fin 6` (`k = 3`) with `π_5 = (2 3)` and `π_i = 1` (`i ≠ 5`). -/
@[expose] def swapTwoThreePrefix : Fin (3 * 2) → Equiv.Perm (Fin (3 * 2)) :=
  fun i ↦ if i.val = 5 then Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩ else 1

/-- `swapTwoThreePrefix` is a prefix-involution family. -/
theorem isPrefixInvolution_swapTwoThreePrefix :
    IsPrefixInvolution (3 * 2) swapTwoThreePrefix := by
  rw [isPrefixInvolution_iff]; refine ⟨fun i ↦ ?_, fun hpos i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> decide
  · rw [show hpos = (by decide : 0 < 3 * 2) from Subsingleton.elim _ _]; fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | decide

/-- Counterexample to lines 455–458 of `te021026.tex`: `Σ_1^3` remains a `1`-perfect code under
`swapTwoThreePrefix` (`π_5 = (2 3)`). -/
theorem isPerfectCode_sigmaSet_one_swapTwoThreePrefix :
    (involutionPermGraph 3 2 swapTwoThreePrefix).IsPerfectCode
      (MultisetPerm.sigmaSet 3 (by omega) ⟨1, by decide⟩) :=
  isPerfectCode_sigmaSet_of_forall_fix (by omega) isPrefixInvolution_swapTwoThreePrefix
    (by decide) fun r ↦ by fin_cases r <;> decide

/-- Meanwhile `Σ_2^3` fails to be independent under `swapTwoThreePrefix` because `π_5` moves
`2`. -/
theorem not_isIndepSet_sigmaSet_two_swapTwoThreePrefix :
    ¬ (involutionPermGraph 3 2 swapTwoThreePrefix).IsIndepSet
      (MultisetPerm.sigmaSet 3 (by omega) ⟨2, by decide⟩) :=
  not_isIndepSet_sigmaSet_of_apply_ne (k := 3) (by omega) isPrefixInvolution_swapTwoThreePrefix
    (by decide) (r := ⟨5, by decide⟩) (by decide)

/-- Failure of disjoint segmentality via `fragEmb`: `0011` and `1100` are adjacent in `PC_2^2`,
whereas `fragEmb 2 _ 2 ⟨1, _⟩` sends them to `021102` and `120012`, which are nonadjacent in
`PC_3^2`. -/
theorem not_fragEmb_pancake_adj :
    let u := MultisetPerm.canonicalWord 2 2 two_pos
    let v := u.permAct (prefixAction (by omega) (pancakePrefixPerm (2 * 2)) ⟨3, by decide⟩)
    let f := fragEmb 2 two_pos ⟨2, by decide⟩ ⟨⟨1, by decide⟩, by decide⟩
    (pancakePermGraph 2 2).Adj u v ∧ ¬ (pancakePermGraph 3 2).Adj (f u) (f v) := by
  intro u v f
  refine ⟨pancakePermGraph_adj_iff.mpr ⟨by omega, ⟨3, by decide⟩, by decide, by decide, rfl⟩,
    fun hadj ↦ ?_⟩
  obtain ⟨_, i, _, _, heq⟩ := pancakePermGraph_adj_iff.mp hadj
  have h1 : ∀ j : Fin 6, f v j = ((f u).permAct
      (prefixAction (by decide) (pancakePrefixPerm (3 * 2)) i)) j :=
    fun j ↦ by simpa [u, v, f] using congrArg (· j) heq
  fin_cases i <;> exact absurd h1 (by decide)

/-- Computable decidability of membership in `MultisetPerm.sigmaSet k hk a`. -/
local instance instDecidableMemSigmaSetPancake (k : ℕ) (hk : 0 < k) (a : Fin (2 * k)) :
    DecidablePred (· ∈ MultisetPerm.sigmaSet k hk a) := fun v ↦
  decidable_of_iff (v ⟨0, Nat.mul_pos hk two_pos⟩ = v (a.cast (Nat.mul_comm 2 k)))
    (MultisetPerm.mem_sigmaSet_iff k hk a v).symm

/-- Edge class `E_{2k-1}^k` consisting of edges induced by `prefixAction` at the last index
`2 * k - 1`. -/
@[expose] def involutionLastEdgeClass (k : ℕ) (hk : 0 < k)
    (π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))) : Set (Sym2 (MultisetPerm k 2)) :=
  {e | ∃ u v : MultisetPerm k 2,
    e = s(u, v) ∧ u ⟨0, Nat.mul_pos hk two_pos⟩ ≠ u ⟨2 * k - 1, by omega⟩ ∧
      v = u.permAct (prefixAction (Nat.mul_pos hk two_pos) π ⟨2 * k - 1, by omega⟩)}

theorem involutionLastEdgeClass_def (k : ℕ) (hk : 0 < k)
    (π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))) :
    involutionLastEdgeClass k hk π =
      {e | ∃ u v : MultisetPerm k 2,
        e = s(u, v) ∧ u ⟨0, Nat.mul_pos hk two_pos⟩ ≠ u ⟨2 * k - 1, by omega⟩ ∧
          v = u.permAct (prefixAction (Nat.mul_pos hk two_pos) π ⟨2 * k - 1, by omega⟩)} := rfl

@[simp, grind =]
theorem mem_involutionLastEdgeClass_iff {k : ℕ} (hk : 0 < k)
    (π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))) (e : Sym2 (MultisetPerm k 2)) :
    e ∈ involutionLastEdgeClass k hk π ↔
      ∃ u v : MultisetPerm k 2,
        e = s(u, v) ∧ u ⟨0, Nat.mul_pos hk two_pos⟩ ≠ u ⟨2 * k - 1, by omega⟩ ∧
          v = u.permAct (prefixAction (Nat.mul_pos hk two_pos) π ⟨2 * k - 1, by omega⟩) :=
  Iff.rfl

/-- Computable decidability of membership in `involutionLastEdgeClass k hk π`. -/
local instance instDecidableMemInvolutionLastEdgeClass (k : ℕ) (hk : 0 < k)
    (π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))) :
    DecidablePred (· ∈ involutionLastEdgeClass k hk π) := fun e ↦
  inferInstanceAs (Decidable (∃ u v : MultisetPerm k 2,
    e = s(u, v) ∧ u ⟨0, Nat.mul_pos hk two_pos⟩ ≠ u ⟨2 * k - 1, by omega⟩ ∧
      v = u.permAct (prefixAction (Nat.mul_pos hk two_pos) π ⟨2 * k - 1, by omega⟩)))

/-- Edge class `E_{2k-1}^k` of `PC_k^2` induced by full prefix reversals at `2 * k - 1`. -/
@[expose] def pancakeLastEdgeClass (k : ℕ) (hk : 0 < k) : Set (Sym2 (MultisetPerm k 2)) :=
  involutionLastEdgeClass k hk (pancakePrefixPerm (k * 2))

theorem pancakeLastEdgeClass_def (k : ℕ) (hk : 0 < k) :
    pancakeLastEdgeClass k hk = involutionLastEdgeClass k hk (pancakePrefixPerm (k * 2)) := rfl

@[simp, grind =]
theorem mem_pancakeLastEdgeClass_iff {k : ℕ} (hk : 0 < k) (e : Sym2 (MultisetPerm k 2)) :
    e ∈ pancakeLastEdgeClass k hk ↔
      e ∈ involutionLastEdgeClass k hk (pancakePrefixPerm (k * 2)) := Iff.rfl

/-- Computable decidability of membership in `pancakeLastEdgeClass k hk`. -/
local instance instDecidableMemPancakeLastEdgeClass (k : ℕ) (hk : 0 < k) :
    DecidablePred (· ∈ pancakeLastEdgeClass k hk) :=
  instDecidableMemInvolutionLastEdgeClass k hk (pancakePrefixPerm (k * 2))

private lemma existsUnique_adj_sigmaSet_last {k : ℕ} (hk : 1 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π)
    {u : MultisetPerm k 2}
    (hu : u ∈ (MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩)ᶜ) :
    ∃! w : MultisetPerm k 2,
      (involutionPermGraph k 2 π).Adj u w ∧
        w ∈ MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩ := by
  have hpos : 0 < k * 2 := by omega
  let z : Fin (k * 2) := ⟨0, hpos⟩
  let last : Fin (k * 2) := ⟨2 * k - 1, by omega⟩; have huz : u z ≠ u last := hu
  obtain ⟨q, ⟨hq_ne, huq⟩, hquniq⟩ :=
    existsUnique_other_pos_two_pancake (p := last) (a := u last) rfl
  have hqz : q ≠ z := fun h ↦ huz (by subst h; exact huq)
  have hq_ne_val : q.val ≠ 2 * k - 1 := fun h ↦ hq_ne (Fin.ext h)
  have hq_lt : q < last := Fin.lt_def.mpr (by have := q.isLt; change q.val < 2 * k - 1; omega)
  refine ⟨u.permAct (prefixAction hpos π q), ⟨?_, ?_⟩, fun w ⟨hadj, hwS⟩ ↦ ?_⟩
  · exact (involutionPermGraph_adj_iff hπ).mpr
      ⟨hpos, q, Fin.val_ne_of_ne hqz, fun h ↦ huz (h.trans huq), rfl⟩
  · rw [MultisetPerm.mem_sigmaSet_iff]
    change u.permAct (prefixAction hpos π q) z = u.permAct (prefixAction hpos π q) last
    rw [MultisetPerm.permAct_apply, prefixAction_zero hπ q, MultisetPerm.permAct_apply,
      prefixAction_of_lt hπ hq_lt, huq]
  · obtain ⟨hpos', i, _, _, rfl⟩ := (involutionPermGraph_adj_iff hπ).mp hadj
    have hwa : u.permAct (prefixAction hpos' π i) z =
        u.permAct (prefixAction hpos' π i) last := hwS
    have hi_ne : i ≠ last := fun h ↦ by
      rw [h, MultisetPerm.permAct_apply, prefixAction_zero hπ last, MultisetPerm.permAct_apply,
        prefixAction_self hπ last] at hwa; exact huz hwa.symm
    have hi_ne_val : i.val ≠ 2 * k - 1 := fun h ↦ hi_ne (Fin.ext h)
    have hi_lt : i < last := Fin.lt_def.mpr (by have := i.isLt; change i.val < 2 * k - 1; omega)
    rw [MultisetPerm.permAct_apply, prefixAction_zero hπ i, MultisetPerm.permAct_apply,
      prefixAction_of_lt hπ hi_lt] at hwa
    rw [hquniq i ⟨hi_ne, hwa⟩]

/-- Deleting `Σ_{2k-1}^k` from `involutionPermGraph k 2 π` (`1 < k`) leaves a
`(2 * k - 3)`-regular graph. -/
theorem isRegularOfDegree_involution_induce_compl_last {k : ℕ} (hk : 1 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π) :
    ((involutionPermGraph k 2 π).induce
      (MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩)ᶜ).IsRegularOfDegree
        (2 * k - 3) := by
  let S := MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩
  let G := involutionPermGraph k 2 π; intro ⟨u, hu⟩
  obtain ⟨w₀, ⟨hadj₀, hw₀S⟩, hw₀uniq⟩ := existsUnique_adj_sigmaSet_last hk hπ hu
  have hcard : ((G.neighborFinset u).erase w₀).card = 2 * k - 3 := by
    have hreg : (G.neighborFinset u).card = (k - 1) * 2 := by
      rw [card_neighborFinset_eq_degree,
        isRegularOfDegree_involutionPermGraph (by omega) two_pos hπ u]
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G u w₀).mpr hadj₀), hreg]; omega
  rw [← card_neighborFinset_eq_degree, ← hcard]
  refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  · rw [mem_neighborFinset, induce_adj] at hy
    exact Finset.mem_erase.mpr ⟨fun h ↦ y.2 (h ▸ hw₀S), (mem_neighborFinset G u y.1).mpr hy⟩
  · obtain ⟨hw_ne, hw_adj⟩ := Finset.mem_erase.mp hw
    have hw_adj' : G.Adj u w := (mem_neighborFinset G u w).mp hw_adj
    have hw_compl : w ∈ Sᶜ := fun hS ↦ hw_ne (hw₀uniq w ⟨hw_adj', hS⟩)
    exact ⟨⟨w, hw_compl⟩,
      (mem_neighborFinset (G.induce Sᶜ) ⟨u, hu⟩ ⟨w, hw_compl⟩).mpr hw_adj', rfl⟩

/-- Deleting `Σ_{2k-1}^k` from `PC_k^2` (`1 < k`) leaves a `(2 * k - 3)`-regular graph, refuting
the `(2 * k - 2)`-regularity claim of `te021026.tex` line 458. -/
theorem isRegularOfDegree_pancakeTwo_induce_compl_last {k : ℕ} (hk : 1 < k) :
    ((pancakePermGraph k 2).induce
      (MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩)ᶜ).IsRegularOfDegree
        (2 * k - 3) :=
  isRegularOfDegree_involution_induce_compl_last hk (isPrefixInvolution_pancakePrefixPerm (k * 2))

/-- Deleting `involutionLastEdgeClass` and inducing on `(Σ_{2k-1}^k)ᶜ` (`1 < k`) leaves a
`(2 * k - 4)`-regular graph. -/
theorem isRegularOfDegree_involution_deleteLast_induce_compl {k : ℕ} (hk : 1 < k)
    {π : Fin (k * 2) → Equiv.Perm (Fin (k * 2))} (hπ : IsPrefixInvolution (k * 2) π) :
    (((involutionPermGraph k 2 π).deleteEdges (involutionLastEdgeClass k (by omega) π)).induce
      (MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩)ᶜ).IsRegularOfDegree
        (2 * k - 4) := by
  let S := MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩
  let E := involutionLastEdgeClass k (by omega) π; let G := involutionPermGraph k 2 π
  have hpos : 0 < k * 2 := by omega
  let z : Fin (k * 2) := ⟨0, hpos⟩
  let last : Fin (k * 2) := ⟨2 * k - 1, by omega⟩; intro ⟨u, hu⟩
  have huz : u z ≠ u last := hu; let v₀ := u.permAct (prefixAction hpos π last)
  have hv₀_compl : v₀ ∈ Sᶜ := fun hS ↦ by
    have h0 : v₀ z = v₀ last := hS
    rw [MultisetPerm.permAct_apply, prefixAction_zero hπ last, MultisetPerm.permAct_apply,
      prefixAction_self hπ last] at h0; exact huz h0.symm
  have hv₀_adj : (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v₀, hv₀_compl⟩ :=
    (involutionPermGraph_adj_iff hπ).mpr ⟨hpos, last, by change (2 * k - 1) ≠ 0; omega, huz, rfl⟩
  have hE_iff : ∀ y : ↑Sᶜ, s(u, y.1) ∈ E ↔ y = ⟨v₀, hv₀_compl⟩ := fun y ↦ by
    constructor
    · rintro ⟨a, b, hsym, _, rfl⟩
      rcases Sym2.eq_iff.mp hsym with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
      · exact Subtype.ext (hyb.trans (hxa ▸ rfl))
      · subst hxb; apply Subtype.ext; rw [hya]
        change a = (a.permAct (prefixAction hpos π last)).permAct (prefixAction hpos π last)
        rw [← MultisetPerm.permAct_mul, prefixAction_mul_self hπ last, MultisetPerm.permAct_one]
    · rintro rfl; exact ⟨u, v₀, rfl, huz, rfl⟩
  have hnf : ((G.deleteEdges E).induce Sᶜ).neighborFinset ⟨u, hu⟩ =
      ((G.induce Sᶜ).neighborFinset ⟨u, hu⟩).erase ⟨v₀, hv₀_compl⟩ := by
    ext y; simp only [mem_neighborFinset, induce_adj, deleteEdges_adj, Finset.mem_erase, ne_eq,
      hE_iff]
    exact ⟨fun ⟨hadj, hne⟩ ↦ ⟨hne, hadj⟩, fun ⟨hne, hadj⟩ ↦ ⟨hadj, hne⟩⟩
  rw [← card_neighborFinset_eq_degree, hnf,
    Finset.card_erase_of_mem
      ((mem_neighborFinset (G.induce Sᶜ) ⟨u, hu⟩ ⟨v₀, hv₀_compl⟩).mpr hv₀_adj),
    card_neighborFinset_eq_degree, isRegularOfDegree_involution_induce_compl_last hk hπ ⟨u, hu⟩]
  omega

/-- Deleting `pancakeLastEdgeClass` from `PC_k^2` and inducing on `(Σ_{2k-1}^k)ᶜ` (`1 < k`)
leaves a `(2 * k - 4)`-regular graph (`2`-regular at `k = 3`). -/
theorem isRegularOfDegree_pancakeTwo_deleteLast_induce_compl {k : ℕ} (hk : 1 < k) :
    (((pancakePermGraph k 2).deleteEdges (pancakeLastEdgeClass k (by omega))).induce
      (MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩)ᶜ).IsRegularOfDegree
        (2 * k - 4) :=
  isRegularOfDegree_involution_deleteLast_induce_compl hk
    (isPrefixInvolution_pancakePrefixPerm (k * 2))

/-- In any triangle-free graph (`3 < G.egirth`), every open neighborhood
`G.induce (G.neighborSet v)` is edgeless (`⊥`). -/
theorem induce_neighborSet_eq_bot_of_three_lt_egirth {V : Type*} {G : SimpleGraph V}
    (hg : (3 : ℕ∞) < G.egirth) (v : V) : G.induce (G.neighborSet v) = ⊥ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [induce_adj, bot_adj, iff_false]
  exact fun hxy ↦ three_lt_egirth_iff_forall_adj.mp hg v x y hx hxy hy.symm

/-- Computable decidability of adjacency in `sigmaGraph G`. -/
local instance instDecidableRelSigmaGraphAdj {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (sigmaGraph G).Adj := fun x y ↦
  if h : x.1 = y.1 then
    decidable_of_iff ((G x.1).Adj x.2 (h ▸ y.2)) ⟨fun hadj ↦ ⟨h, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
  else isFalse fun ⟨h', _⟩ ↦ h h'

/-- For any triangle-free graph `G` (`3 < G.egirth`), the disjoint union of open neighborhoods
`sigmaGraph fun v : S ↦ G.induce (G.neighborSet v.1)` is edgeless (`⊥`). -/
theorem sigmaGraph_openNeighborhoods_eq_bot {V : Type*} {G : SimpleGraph V}
    (hg : (3 : ℕ∞) < G.egirth) (S : Set V) :
    (sigmaGraph fun v : S ↦ G.induce (G.neighborSet v.1)) = ⊥ := by
  ext x y; simp only [bot_adj, iff_false]; intro hadj
  obtain ⟨_, hadj'⟩ := (sigmaGraph_adj_iff _ x y).mp hadj
  rw [induce_neighborSet_eq_bot_of_three_lt_egirth hg x.1] at hadj'; exact hadj'

/-- Every open neighborhood `N(v)` in `PC_k^2` (`0 < k`) has cardinality `2 * k - 2`. -/
theorem card_neighborSet_pancakeTwo_last {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2) :
    Fintype.card ((pancakePermGraph k 2).neighborSet v) = 2 * k - 2 := by
  have hcard : Fintype.card ((pancakePermGraph k 2).neighborSet v) =
      ((pancakePermGraph k 2).neighborFinset v).card :=
    Fintype.card_of_subtype ((pancakePermGraph k 2).neighborFinset v)
      (fun _ ↦ mem_neighborFinset _ _ _)
  rw [hcard, card_neighborFinset_eq_degree, isRegularOfDegree_pancakePermGraph hk two_pos v]
  omega

/-- For every `2 < k`, deleting `Σ_{2k-1}^k` and `E_{2k-1}^k` from `PC_k^2` is not isomorphic to
the disjoint union of open neighborhoods `N(v)` (`v ∈ Σ_{2k-1}^k`), refuting `te021026.tex`
line 458. -/
theorem not_pancakeTwo_openNeighborhood_iso {k : ℕ} (hk : 2 < k) :
    IsEmpty
      (((pancakePermGraph k 2).deleteEdges (pancakeLastEdgeClass k (by omega))).induce
          (MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩)ᶜ ≃g
        sigmaGraph fun v : MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩ ↦
          (pancakePermGraph k 2).induce ((pancakePermGraph k 2).neighborSet v.1)) := by
  refine ⟨fun e ↦ ?_⟩
  let S := MultisetPerm.sigmaSet k (by omega) ⟨2 * k - 1, by omega⟩
  let x₀ : MultisetPerm k 2 := MultisetPerm.canonicalWord k 2 two_pos
  have hx₀ : x₀ ∈ Sᶜ := fun h ↦ by
    rw [MultisetPerm.mem_sigmaSet_iff] at h
    have hval := congrArg Fin.val h
    simp only [x₀, MultisetPerm.canonicalWord_apply, Fin.val_mk, Fin.val_cast,
      Nat.zero_div] at hval
    have h1 : (2 * k - 1) / 2 = k - 1 := by omega
    rw [h1] at hval; omega
  let H := ((pancakePermGraph k 2).deleteEdges (pancakeLastEdgeClass k (by omega))).induce Sᶜ
  have hpos : 0 < (H.neighborFinset ⟨x₀, hx₀⟩).card := by
    rw [card_neighborFinset_eq_degree,
      isRegularOfDegree_pancakeTwo_deleteLast_induce_compl (by omega) ⟨x₀, hx₀⟩]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hadj := e.map_rel_iff.mpr ((mem_neighborFinset H ⟨x₀, hx₀⟩ y).mp hy)
  have hbot := congrArg (fun G : SimpleGraph _ ↦ G.Adj (e ⟨x₀, hx₀⟩) (e y))
    (sigmaGraph_openNeighborhoods_eq_bot (three_lt_egirth_pancakePermGraph k 2) S)
  rw [hbot] at hadj; exact hadj

/-- Explicit `k = 3` refutation of `te021026.tex` line 458: deleting `Σ_5^3` and `E_5^3` from
`PC_3^2` produces a `2`-regular graph, whereas the disjoint union of open neighborhoods `N(v)`
(`v ∈ Σ_5^3`) is `0`-regular with independent `4`-element components. -/
theorem not_pancakeThree_openNeighborhood_iso :
    let S := MultisetPerm.sigmaSet 3 (by omega) ⟨5, by decide⟩
    let H := ((pancakePermGraph 3 2).deleteEdges (pancakeLastEdgeClass 3 (by omega))).induce Sᶜ
    let U := sigmaGraph fun v : S ↦
      (pancakePermGraph 3 2).induce ((pancakePermGraph 3 2).neighborSet v.1)
    H.IsRegularOfDegree 2 ∧ U.IsRegularOfDegree 0 ∧
      (∀ v : MultisetPerm 3 2, Fintype.card ((pancakePermGraph 3 2).neighborSet v) = 4) ∧
      IsEmpty (H ≃g U) := by
  intro S H U
  refine ⟨isRegularOfDegree_pancakeTwo_deleteLast_induce_compl (k := 3) (by omega), fun x ↦ ?_,
    fun v ↦ card_neighborSet_pancakeTwo_last (k := 3) (by omega) v,
    not_pancakeTwo_openNeighborhood_iso (k := 3) (by omega)⟩
  rw [← card_neighborFinset_eq_degree]; convert Finset.card_empty
  rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; rw [mem_neighborFinset] at hy
  have hbot := congrArg (fun G : SimpleGraph _ ↦ G.Adj x y)
    (sigmaGraph_openNeighborhoods_eq_bot (three_lt_egirth_pancakePermGraph 3 2) S)
  rw [hbot] at hy; exact hy

end SectionNineObstructions

end Papers.arxiv_2602_09965
