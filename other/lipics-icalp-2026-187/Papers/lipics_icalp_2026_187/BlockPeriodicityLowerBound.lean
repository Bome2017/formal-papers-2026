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

public import Papers.lipics_icalp_2026_187.PeriodicityLowerBound
import Mathlib.Data.Fintype.BigOperators

/-!
# Nested Block-Symmetric Periodicity and Lower Bounds (Section 4)

Formalizes block-periodic Boolean functions (Definition 16), aperiodicity of `AND_n` with respect
to any block `B` (Lemma 17), gate-level block-periodicity (Lemma 18), output block-periodicity
(Corollary 19), the block support lower bound (Theorem 14), and the block size lower bound
(Corollary 15).
-/

namespace Papers.lipics_icalp_2026_187

open scoped BigOperators

public section

section BlockPeriodicity

/-- An assignment `x` on the tree leaves is `B`-block-constant if it is constant on the leaves of
each child subtree `v ∈ Fin (k B.level)` of `B`. -/
@[expose] def IsBlockConst {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (x : TreeLeaves k → Bool) : Prop :=
  ∀ t₁ ∈ blockLeaves B, ∀ t₂ ∈ blockLeaves B, t₁ B.level = t₂ B.level → x t₁ = x t₂

/-- The representative Boolean value of `x` on the `v`-th child subtree of block `B`. -/
@[expose] def blockVal {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i) (B : TreeBlock k)
    (x : TreeLeaves k → Bool) (v : Fin (k B.level)) : Bool :=
  x (sampleLeaf hk B v)

/-- `|x|_1^B`: number of child subtrees `v ∈ B` on which `x` takes value `true`. -/
@[expose] def blockOneCount {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i) (B : TreeBlock k)
    (x : TreeLeaves k → Bool) : ℕ :=
  (Finset.univ.filter fun v : Fin (k B.level) => blockVal hk B x v = true).card

theorem blockVal_eq_of_mem {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i) (B : TreeBlock k)
    {x : TreeLeaves k → Bool} (hx : IsBlockConst B x) {t : TreeLeaves k}
    (ht : t ∈ blockLeaves B) :
    x t = blockVal hk B x (t B.level) :=
  hx t ht (sampleLeaf hk B (t B.level))
    (mem_blockLeaves.2 (sampleLeaf_ancestor hk B _)) (sampleLeaf_level hk B _).symm

/-- **Definition 16**: `B`-periodicity of length `ℓ` for functions on tree leaves. -/
@[expose] def IsBlockPeriodic {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i) (B : TreeBlock k)
    (f : (TreeLeaves k → Bool) → Bool) (ℓ : ℕ) : Prop :=
  ∀ x y : TreeLeaves k → Bool,
    IsBlockConst B x → IsBlockConst B y →
    (∀ t₁ ∉ blockLeaves B, ∀ t₂ ∉ blockLeaves B, x t₁ = x t₂) →
    (∀ t ∉ blockLeaves B, x t = y t) →
    blockOneCount hk B y = blockOneCount hk B x + ℓ →
    f x = f y

/-- **Lemma 17**: A function with a `B`-period of length `1 ≤ ℓ ≤ k B.level` cannot equal
`AND_n`. -/
theorem lemma_17_block_periodic_ne_and {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) {f : (TreeLeaves k → Bool) → Bool} {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓB : ℓ ≤ k B.level) (hper : IsBlockPeriodic hk B f ℓ) :
    f ≠ (andFn : (TreeLeaves k → Bool) → Bool) := by
  classical
  intro heq
  let x : TreeLeaves k → Bool := fun t =>
    if t ∈ blockLeaves B then decide (ℓ ≤ (t B.level).val) else true
  let y : TreeLeaves k → Bool := fun _ => true
  have hx_const : IsBlockConst B x := by
    intro t₁ ht₁ t₂ ht₂ hlev
    simp only [x, ht₁, ht₂, ↓reduceIte, hlev]
  have hy_const : IsBlockConst B y := fun _ _ _ _ _ => rfl
  have hx_ext : ∀ t₁ ∉ blockLeaves B, ∀ t₂ ∉ blockLeaves B, x t₁ = x t₂ := by
    intro t₁ ht₁ t₂ ht₂
    simp only [x, ht₁, ht₂, ↓reduceIte]
  have hxy_ext : ∀ t ∉ blockLeaves B, x t = y t := by
    intro t ht
    simp only [x, y, ht, ↓reduceIte]
  have hx_w : blockOneCount hk B x = k B.level - ℓ := by
    unfold blockOneCount blockVal
    have himg : (Finset.univ.filter fun v : Fin (k B.level) =>
        x (sampleLeaf hk B v) = true).card = (Finset.Ico ℓ (k B.level)).card := by
      refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x] at hv
        have hs_mem : sampleLeaf hk B v ∈ blockLeaves B :=
          mem_blockLeaves.2 (sampleLeaf_ancestor hk B v)
        simp only [hs_mem, ↓reduceIte, sampleLeaf_level, decide_eq_true_eq] at hv
        exact Finset.mem_Ico.2 ⟨hv, v.isLt⟩
      · intro v₁ _ v₂ _ hv; exact Fin.ext hv
      · intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.1 ha
        refine ⟨⟨a, ha2⟩, ?_, rfl⟩
        have hs_mem : sampleLeaf hk B ⟨a, ha2⟩ ∈ blockLeaves B :=
          mem_blockLeaves.2 (sampleLeaf_ancestor hk B ⟨a, ha2⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, hs_mem, ↓reduceIte,
          sampleLeaf_level, decide_eq_true_eq]
        exact ha1
    rw [himg, Nat.card_Ico]
  have hy_w : blockOneCount hk B y = k B.level := by
    unfold blockOneCount blockVal
    simp [y]
  have hwc : blockOneCount hk B y = blockOneCount hk B x + ℓ := by
    rw [hy_w, hx_w]
    omega
  have hf_eq := hper x y hx_const hy_const hx_ext hxy_ext hwc
  rw [heq] at hf_eq
  have hand_y : andFn y = true := by simp [andFn, y]
  have hand_x : andFn x = false := by
    rw [andFn, decide_eq_false_iff_not]
    intro hall
    let t₀ := sampleLeaf hk B ⟨0, by omega⟩
    have h0 := hall t₀
    have ht₀_mem : t₀ ∈ blockLeaves B := mem_blockLeaves.2 (sampleLeaf_ancestor hk B _)
    simp only [x, ht₀_mem, ↓reduceIte, decide_eq_true_eq, t₀, sampleLeaf_level] at h0
    omega
  rw [hand_x, hand_y] at hf_eq
  exact Bool.noConfusion hf_eq

/-- Gate-level `B`-periodicity modulo `Stab•_{Aut|_B}(S)` (`Lemma 18` invariant). -/
@[expose] def gateBlockStabBulletPeriodic {m h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (B : TreeBlock k)
    (S : Finset (Fin (k B.level))) (g : Fin C.numGates) (ℓ : ℕ) : Prop :=
  ∀ x y : TreeLeaves k → Bool,
    IsBlockConst B x → IsBlockConst B y →
    (∀ t₁ ∉ blockLeaves B, ∀ t₂ ∉ blockLeaves B, x t₁ = x t₂) →
    (∀ t ∉ blockLeaves B, x t = y t) →
    (∀ v ∈ S, blockVal hk B x v = blockVal hk B y v) →
    ((Finset.univ \ S).filter fun v => blockVal hk B y v = true).card =
      ((Finset.univ \ S).filter fun v => blockVal hk B x v = true).card + ℓ →
    C.evalGate x g = C.evalGate y g

private lemma actBlock_parent_eq_of_mem_blockStab {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) :
    (actBlock hk π.1 B).parent = B.parent :=
  (π.2 (sampleLeaf hk B ⟨0, hk B.level⟩)).2
    (sampleLeaf_ancestor hk B ⟨0, hk B.level⟩)

private lemma blockRestrictHom_apply_of_mem {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) {x : TreeLeaves k}
    (hx : ancestor k ⟨B.level.val + 1, by omega⟩ x = B.parent) :
    (π.1.1 x) B.level = blockRestrictHom hk B π (x B.level) := by
  have h1 := blockRestrictPerm_apply_of_mem hk B π hx
  have h2 : blockRestrictHom hk B π (x B.level) = blockRestrictPerm hk B π (x B.level) := by
    rw [blockRestrictHom_apply]
    have h3 := blockRestrictPerm_apply_of_mem hk B π (sampleLeaf_ancestor hk B (x B.level))
    rwa [sampleLeaf_level] at h3
  exact h1.trans h2.symm

private lemma actBlockElem_eq_blockRestrictHom {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) :
    actBlockElem hk π.1 B = blockRestrictHom hk B π := by
  ext v
  have h1 := actBlockElem_apply_of_mem hk π.1 B (sampleLeaf_ancestor hk B v)
  rw [sampleLeaf_level] at h1
  rw [← h1, blockRestrictHom_apply]

private lemma blockLeaves_mem_iff_of_blockStab {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (π : blockStab B) (t : TreeLeaves k) :
    π.1.1 t ∈ blockLeaves B ↔ t ∈ blockLeaves B := by
  simpa [mem_blockLeaves] using π.2 t

private lemma blockConst_comp_blockStab {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) {z : TreeLeaves k → Bool}
    (hz : IsBlockConst B z) :
    IsBlockConst B (fun t => z (π.1.1 t)) := by
  intro t₁ ht₁ t₂ ht₂ hlev
  have ht₁' := (blockLeaves_mem_iff_of_blockStab B π t₁).2 ht₁
  have ht₂' := (blockLeaves_mem_iff_of_blockStab B π t₂).2 ht₂
  have h1 : (π.1.1 t₁) B.level = blockRestrictHom hk B π (t₁ B.level) :=
    blockRestrictHom_apply_of_mem hk B π (mem_blockLeaves.1 ht₁)
  have h2 : (π.1.1 t₂) B.level = blockRestrictHom hk B π (t₂ B.level) :=
    blockRestrictHom_apply_of_mem hk B π (mem_blockLeaves.1 ht₂)
  exact hz (π.1.1 t₁) ht₁' (π.1.1 t₂) ht₂' (by rw [h1, h2, hlev])

private lemma blockVal_comp_blockStab {h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (B : TreeBlock k) (π : blockStab B) {z : TreeLeaves k → Bool}
    (hz : IsBlockConst B z) (v : Fin (k B.level)) :
    blockVal hk B (fun t => z (π.1.1 t)) v = blockVal hk B z (blockRestrictHom hk B π v) := by
  have hs_mem : sampleLeaf hk B v ∈ blockLeaves B :=
    mem_blockLeaves.2 (sampleLeaf_ancestor hk B v)
  have hπs_mem : π.1.1 (sampleLeaf hk B v) ∈ blockLeaves B :=
    (blockLeaves_mem_iff_of_blockStab B π _).2 hs_mem
  have hlev : (π.1.1 (sampleLeaf hk B v)) B.level = blockRestrictHom hk B π v := by
    simpa [sampleLeaf_level] using
      blockRestrictHom_apply_of_mem hk B π (sampleLeaf_ancestor hk B v)
  change z (π.1.1 (sampleLeaf hk B v)) = blockVal hk B z (blockRestrictHom hk B π v)
  rw [blockVal_eq_of_mem hk B hz hπs_mem, hlev]

private lemma evalGate_block_eq_of_eqOn_support {m h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (u : Fin C.numGates) (S_u : Finset (Fin (k B.level)))
    (hsupp : IsBlockSupport hk B (C.gateStab hsym hrig u) S_u)
    {x₁ x₂ : TreeLeaves k → Bool}
    (hx₁_const : IsBlockConst B x₁) (hx₂_const : IsBlockConst B x₂)
    (hx₂_ext : ∀ t₁ ∉ blockLeaves B, ∀ t₂ ∉ blockLeaves B, x₂ t₁ = x₂ t₂)
    (heq_ext : ∀ t ∉ blockLeaves B, x₁ t = x₂ t)
    (heq_S : ∀ v ∈ S_u, blockVal hk B x₁ v = blockVal hk B x₂ v)
    (hcard : ((Finset.univ \ S_u).filter fun v => blockVal hk B x₁ v = true).card =
      ((Finset.univ \ S_u).filter fun v => blockVal hk B x₂ v = true).card) :
    C.evalGate x₁ u = C.evalGate x₂ u := by
  classical
  let W := Finset.univ \ S_u
  let A := W.filter fun v => blockVal hk B x₁ v = true
  let Bset := W.filter fun v => blockVal hk B x₂ v = true
  obtain ⟨τ, hτ_stab, hτAB, _⟩ := exists_perm_fixing_compl_mapping_pair
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.Subset.refl A) (Finset.Subset.refl Bset) hcard hcard
  have hτ_pt : τ ∈ pointwiseStab S_u := by
    rw [mem_pointwiseStab]
    intro s hs
    have hs' : s ∈ Wᶜ := by simpa [W] using hs
    exact (mem_pointwiseStab.1 hτ_stab) s hs'
  have hτ_blk : τ ∈ blockRestrictSubgroup hk B (C.gateStab hsym hrig u) := hsupp hτ_pt
  rw [mem_blockRestrictSubgroup] at hτ_blk
  obtain ⟨σ, hσ_gate, hσ_res⟩ := hτ_blk
  have hfix : (C.symAutHom hsym hrig σ.1).1 u = u := hσ_gate
  have hact_eq : C.actionHom (C.symAutHom hsym hrig σ.1) = σ.1.1 := by
    rw [C.actionHom_symAutHom]
  have hcomp : (fun t => x₂ (C.actionHom (C.symAutHom hsym hrig σ.1) t)) = x₁ := by
    rw [hact_eq]
    funext t
    by_cases ht : t ∈ blockLeaves B
    · have ht_anc : ancestor k ⟨B.level.val + 1, by omega⟩ t = B.parent :=
        mem_blockLeaves.1 ht
      have hσt_anc : ancestor k ⟨B.level.val + 1, by omega⟩ (σ.1.1 t) = B.parent :=
        (σ.2 t).2 ht_anc
      have hσt_mem : σ.1.1 t ∈ blockLeaves B := mem_blockLeaves.2 hσt_anc
      have hσt_lev : (σ.1.1 t) B.level = τ (t B.level) := by
        rw [← hσ_res]
        exact blockRestrictHom_apply_of_mem hk B σ ht_anc
      have hval2 : x₂ (σ.1.1 t) = blockVal hk B x₂ (τ (t B.level)) := by
        rw [blockVal_eq_of_mem hk B hx₂_const hσt_mem, hσt_lev]
      have hval1 : x₁ t = blockVal hk B x₁ (t B.level) :=
        blockVal_eq_of_mem hk B hx₁_const ht
      rw [hval2, hval1]
      by_cases hvS : t B.level ∈ S_u
      · rw [(mem_pointwiseStab.1 hτ_pt) (t B.level) hvS, heq_S _ hvS]
      · have hvW : t B.level ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvS⟩
        have hτvW : τ (t B.level) ∈ W := by
          by_contra hnot
          have hmem : τ (t B.level) ∈ S_u := by simpa [W] using hnot
          have hfix_τ := (mem_pointwiseStab.1 hτ_pt) (τ (t B.level)) hmem
          exact hvS ((τ.injective hfix_τ.symm) ▸ hmem)
        have hmem_iff : t B.level ∈ A ↔ τ (t B.level) ∈ Bset := by
          dsimp only [A, Bset]
          rw [← hτAB, Finset.mem_image]
          exact ⟨fun h => ⟨t B.level, h, rfl⟩,
            fun ⟨j, hj, hj_eq⟩ => (τ.injective hj_eq) ▸ hj⟩
        simp only [A, Bset, Finset.mem_filter, hvW, hτvW, true_and] at hmem_iff
        exact Bool.eq_iff_iff.2 hmem_iff.symm
    · have hσt_not : σ.1.1 t ∉ blockLeaves B := by
        intro hmem
        exact ht ((blockLeaves_mem_iff_of_blockStab B σ t).1 hmem)
      exact (hx₂_ext (σ.1.1 t) hσt_not t ht).trans (heq_ext t ht).symm
  calc C.evalGate x₁ u = C.evalGate (fun t => x₂ (C.actionHom (C.symAutHom hsym hrig σ.1) t)) u :=
        by rw [hcomp]
    _ = C.evalGate x₂ ((C.symAutHom hsym hrig σ.1).1 u) :=
        (evalGate_aut_apply C (C.symAutHom hsym hrig σ.1) x₂ u).symm
    _ = C.evalGate x₂ u := by rw [hfix]

private lemma input_blockSupport_eq {m h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k))
    (hrig : C.IsRigid) (B : TreeBlock k) (hkB2 : 2 ≤ k B.level) (t : TreeLeaves k)
    (hsmall : HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig (C.inputGate t))))
    (ht : t ∈ blockLeaves B) :
    t B.level ∈ C.gateBlockSupport hk hsym hrig B (C.inputGate t) := by
  classical
  let S := C.gateBlockSupport hk hsym hrig B (C.inputGate t)
  have hsupp : IsBlockSupport hk B (C.gateStab hsym hrig (C.inputGate t)) S :=
    minSupport_isSupport hsmall
  have h2S : 2 * S.card < k B.level := by
    have h0 := minSupport_card_lt hsmall
    rw [Fintype.card_fin] at h0
    dsimp only [S]
    rw [C.gateBlockSupport_eq, minBlockSupport_eq]
    exact h0
  by_contra hv_not
  let v := t B.level
  have hne_exists : ∃ w : Fin (k B.level), w ≠ v ∧ w ∉ S := by
    have hcard : (insert v S).card < k B.level := by
      rw [Finset.card_insert_of_notMem hv_not]
      change S.card + 1 < k B.level
      omega
    have hne : (Finset.univ \ insert v S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have huniv : Finset.univ ⊆ insert v S := Finset.sdiff_eq_empty_iff_subset.1 hempty
      have hle := Finset.card_le_card huniv
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨w, hw⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or, true_and] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hwv, hwS⟩ := hne_exists
  have hswap_pt : Equiv.swap v w ∈ pointwiseStab S := by
    rw [mem_pointwiseStab]
    intro s hs
    have hsv : s ≠ v := fun h1 => hv_not (by subst h1; exact hs)
    have hsw : s ≠ w := fun h1 => hwS (by subst h1; exact hs)
    exact Equiv.swap_apply_of_ne_of_ne hsv hsw
  have hswap_blk := hsupp hswap_pt
  rw [mem_blockRestrictSubgroup] at hswap_blk
  obtain ⟨σ, hσ_gate, hσ_res⟩ := hswap_blk
  have hfix : (C.symAutHom hsym hrig σ.1).1 (C.inputGate t) = C.inputGate t := hσ_gate
  have hact := C.actionHom_inputGate (C.symAutHom hsym hrig σ.1) t
  have hact_eq : C.actionHom (C.symAutHom hsym hrig σ.1) = σ.1.1 := by
    rw [C.actionHom_symAutHom]
  rw [hact_eq, hfix] at hact
  have ht_fix : σ.1.1 t = t := C.inputGate_injective hact.symm
  have ht_anc : ancestor k ⟨B.level.val + 1, by omega⟩ t = B.parent :=
    mem_blockLeaves.1 ht
  have hlev_eq : (σ.1.1 t) B.level = Equiv.swap v w v := by
    rw [← hσ_res]
    exact blockRestrictHom_apply_of_mem hk B σ ht_anc
  rw [ht_fix, Equiv.swap_apply_left] at hlev_eq
  exact hwv hlev_eq.symm

@[instance_reducible]
private def homBlockAction {G α : Type*} [Group G] (φ : G →* Equiv.Perm α) : MulAction G α where
  smul g a := (φ g) a
  one_smul a := by change (φ 1) a = a; simp
  mul_smul g h a := by change (φ (g * h)) a = (φ g) ((φ h) a); simp

/-- **Lemma 18**: In an `Aut(T_n^k)`-symmetric rigid `MOD_m`-circuit where `k B.level ≥ 2` and
all `B`-supports exist and have size `≤ s`, every gate `g` is `Stab•(sup_B(g))`-block-periodic
with period `choosePeriod m s`. -/
theorem lemma_18_block_periodic {m s h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hkB2 : 2 ≤ k B.level)
    (hsmall : ∀ v, HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig v)))
    (hsup : ∀ v, (C.gateBlockSupport hk hsym hrig B v).card ≤ s) (g : Fin C.numGates) :
    gateBlockStabBulletPeriodic hk C B (C.gateBlockSupport hk hsym hrig B g) g
      (choosePeriod m s) := by
  classical
  let P := choosePeriod m s
  let fullAut : treeAut k →* C.Aut := C.symAutHom hsym hrig
  have hfull_act : ∀ π : treeAut k, C.actionHom (fullAut π) = π.1 := fun π => by
    change C.actionHom (C.symAutHom hsym hrig π) = π.1
    rw [C.actionHom_symAutHom]
  suffices hmain : ∀ (r : ℕ) (g : Fin C.numGates), C.rank g ≤ r →
      gateBlockStabBulletPeriodic hk C B (C.gateBlockSupport hk hsym hrig B g) g P from
    hmain (C.rank g) g le_rfl
  intro r
  induction r with
  | zero =>
    intro g hrank x y hx_const hy_const hx_ext hxy_ext heq_S hcard
    cases hlab : C.label g with
    | input t =>
      have hg_eq : g = C.inputGate t := C.eq_inputGate_of_label hlab
      rw [C.evalGate_input x hlab, C.evalGate_input y hlab]
      by_cases ht : t ∈ blockLeaves B
      · have hv_mem : t B.level ∈ C.gateBlockSupport hk hsym hrig B g := by
          rw [hg_eq]
          exact input_blockSupport_eq hk C hsym hrig B hkB2 t (hsmall (C.inputGate t)) ht
        have h1 := blockVal_eq_of_mem hk B hx_const ht
        have h2 := blockVal_eq_of_mem hk B hy_const ht
        rw [h1, h2, heq_S _ hv_mem]
      · exact hxy_ext t ht
    | mod R =>
      have hzero : ∀ u, C.wireMult u g = 0 := fun u => by
        by_contra hne
        have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hne)
        omega
      rw [C.evalGate_mod x hlab, C.evalGate_mod y hlab]
      simp [hzero]
  | succ r ih =>
    intro g hrank x y hx_const hy_const hx_ext hxy_ext heq_S hcard
    have hy_ext : ∀ t₁ ∉ blockLeaves B, ∀ t₂ ∉ blockLeaves B, y t₁ = y t₂ := fun t₁ ht₁ t₂ ht₂ =>
      (hxy_ext t₁ ht₁).symm.trans ((hx_ext t₁ ht₁ t₂ ht₂).trans (hxy_ext t₂ ht₂))
    cases hlab : C.label g with
    | input t =>
      have hg_eq : g = C.inputGate t := C.eq_inputGate_of_label hlab
      rw [C.evalGate_input x hlab, C.evalGate_input y hlab]
      by_cases ht : t ∈ blockLeaves B
      · have hv_mem : t B.level ∈ C.gateBlockSupport hk hsym hrig B g := by
          rw [hg_eq]
          exact input_blockSupport_eq hk C hsym hrig B hkB2 t (hsmall (C.inputGate t)) ht
        have h1 := blockVal_eq_of_mem hk B hx_const ht
        have h2 := blockVal_eq_of_mem hk B hy_const ht
        rw [h1, h2, heq_S _ hv_mem]
      · exact hxy_ext t ht
    | mod R =>
      rw [C.evalGate_mod x hlab, C.evalGate_mod y hlab]
      congr 1; congr 1
      rw [ZMod.natCast_eq_natCast_iff]
      let S_g := C.gateBlockSupport hk hsym hrig B g
      let H_B : Subgroup (Equiv.Perm (Fin (k B.level))) := pointwiseStab S_g
      let H_sub : Subgroup (blockStab B) :=
        (C.gateStab hsym hrig g).comap (blockStab B).subtype ⊓ H_B.comap (blockRestrictHom hk B)
      let H : Subgroup (treeAut k) := H_sub.map (blockStab B).subtype
      have hH_mem : ∀ π : treeAut k, π ∈ H ↔
          ∃ πB : blockStab B, πB.1 = π ∧ π ∈ C.gateStab hsym hrig g ∧
            blockRestrictHom hk B πB ∈ H_B := by
        intro π
        simp only [H, H_sub, Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_comap,
          Subgroup.coe_subtype]
        constructor
        · rintro ⟨πB, ⟨h1, h2⟩, rfl⟩
          exact ⟨πB, rfl, h1, h2⟩
        · rintro ⟨πB, rfl, h1, h2⟩
          exact ⟨πB, ⟨h1, h2⟩, rfl⟩
      have hH_surj : ∀ τ ∈ H_B, ∃ πB : blockStab B, πB.1 ∈ H ∧
          blockRestrictHom hk B πB = τ := by
        intro τ hτ
        have hsupp_g : IsBlockSupport hk B (C.gateStab hsym hrig g) S_g :=
          minSupport_isSupport (hsmall g)
        have hres_mem : τ ∈ blockRestrictSubgroup hk B (C.gateStab hsym hrig g) :=
          hsupp_g hτ
        rw [mem_blockRestrictSubgroup] at hres_mem
        obtain ⟨πB, hπB_gate, hπB_eq⟩ := hres_mem
        refine ⟨πB, (hH_mem πB.1).2 ⟨πB, rfl, hπB_gate, hπB_eq.symm ▸ hτ⟩, hπB_eq⟩
      let rel : Setoid (Fin C.numGates) :=
        @MulAction.orbitRel _ _ _
          (homBlockAction ((Subgroup.subtype C.Aut).comp (fullAut.comp H.subtype)))
      let Q := Quotient rel
      let : Fintype Q := Fintype.ofFinite Q
      rw [← Finset.sum_fiberwise (f := fun u => C.wireMult u g * if C.evalGate x u then 1 else 0)
        Finset.univ (Quotient.mk rel),
        ← Finset.sum_fiberwise (f := fun u => C.wireMult u g * if C.evalGate y u then 1 else 0)
        Finset.univ (Quotient.mk rel)]
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [ZMod.natCast_eq_natCast_iff]
      let O := Finset.univ.filter fun u : Fin C.numGates => Quotient.mk rel u = q
      let u₀ := Quotient.out q
      have hH_fix_g : ∀ π : H, (fullAut π.1).1 g = g := fun π => by
        obtain ⟨_, _, hπ_gate, _⟩ := (hH_mem π.1).1 π.2
        exact hπ_gate
      have hO_const_wire : ∀ u ∈ O, C.wireMult u g = C.wireMult u₀ g := fun u hu => by
        have hqu : Quotient.mk rel u = q := (Finset.mem_filter.1 hu).2
        have heq_q : Quotient.mk rel u = Quotient.mk rel u₀ := hqu.trans (Quotient.out_eq q).symm
        obtain ⟨π, hπ⟩ := Quotient.exact heq_q
        change (fullAut π.1).1 u₀ = u at hπ
        conv_lhs => rw [← hπ, ← hH_fix_g π]
        exact (C.mem_Aut.1 (fullAut π.1).2).2.1 u₀ g
      have hsumO : ∀ z : TreeLeaves k → Bool,
          (∑ u ∈ O, C.wireMult u g * if C.evalGate z u then 1 else 0) =
          C.wireMult u₀ g * ∑ u ∈ O, (if C.evalGate z u then 1 else 0) := fun z => by
        calc ∑ u ∈ O, C.wireMult u g * (if C.evalGate z u then 1 else 0)
            = ∑ u ∈ O, C.wireMult u₀ g * (if C.evalGate z u then 1 else 0) :=
              Finset.sum_congr rfl fun u hu => by rw [hO_const_wire u hu]
          _ = C.wireMult u₀ g * ∑ u ∈ O, (if C.evalGate z u then 1 else 0) :=
              (Finset.mul_sum O _ _).symm
      rw [hsumO x, hsumO y]
      by_cases hw0 : C.wireMult u₀ g = 0
      · rw [hw0, zero_mul, zero_mul]
      refine Nat.ModEq.mul_left (C.wireMult u₀ g) ?_
      have hO_rank : ∀ u ∈ O, C.rank u < C.rank g := fun u hu =>
        C.rank_lt_of_wire u g (by rw [hO_const_wire u hu]; exact Nat.pos_of_ne_zero hw0)
      have hO_ih : ∀ u ∈ O,
          gateBlockStabBulletPeriodic hk C B (C.gateBlockSupport hk hsym hrig B u) u P :=
        fun u hu => ih u (by have := hO_rank u hu; omega)
      let W := Finset.univ \ S_g
      let W₁ := W.filter fun v => blockVal hk B x v = true
      let W'₁ := W.filter fun v => blockVal hk B y v = true
      have hW₁_sub : W₁ ⊆ W := Finset.filter_subset _ _
      have hW'₁_sub : W'₁ ⊆ W := Finset.filter_subset _ _
      let T₀ := C.gateBlockSupport hk hsym hrig B u₀ \ S_g
      let t := T₀.card
      have hts : t ≤ s := (Finset.card_le_card Finset.sdiff_subset).trans (hsup u₀)
      have hsupp_conj_πB : ∀ (πB : blockStab B) (u : Fin C.numGates),
          C.gateBlockSupport hk hsym hrig B ((fullAut πB.1).1 u) =
            (C.gateBlockSupport hk hsym hrig B u).image (blockRestrictHom hk B πB) := by
        intro πB u
        have h1 := lemma_7_gateBlockSupport_act hk C hsym hrig πB.1 B u (hsmall u)
        have hpar : (actBlock hk πB.1 B).parent = B.parent :=
          actBlock_parent_eq_of_mem_blockStab hk B πB
        change C.gateBlockSupport hk hsym hrig
            ⟨B.level, (actBlock hk πB.1 B).parent⟩ ((fullAut πB.1).1 u) = _ at h1
        rw [hpar, actBlockElem_eq_blockRestrictHom hk B πB] at h1
        exact h1
      have hO_card_T : ∀ u ∈ O, (C.gateBlockSupport hk hsym hrig B u \ S_g).card = t := by
        intro u hu
        have hqu : Quotient.mk rel u = q := (Finset.mem_filter.1 hu).2
        have heq_q : Quotient.mk rel u = Quotient.mk rel u₀ := hqu.trans (Quotient.out_eq q).symm
        obtain ⟨π, hπ⟩ := Quotient.exact heq_q
        obtain ⟨πB, hπB, _, hπB_HB⟩ := (hH_mem π.1).1 π.2
        have hu_eq : u = (fullAut πB.1).1 u₀ := hπB ▸ hπ.symm
        have hsupp_act := hsupp_conj_πB πB u₀
        rw [← hu_eq] at hsupp_act
        let τ := blockRestrictHom hk B πB
        have hdiff_act : C.gateBlockSupport hk hsym hrig B u \ S_g = T₀.image τ := by
          rw [hsupp_act]
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_image, T₀]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hvS⟩
            refine ⟨w, ⟨hw, fun hwS => hvS ?_⟩, rfl⟩
            rw [(mem_pointwiseStab.1 hπB_HB) w hwS]
            exact hwS
          · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
            refine ⟨⟨w, hw, rfl⟩, fun hτwS => ?_⟩
            have hinv_mem : τ⁻¹ ∈ H_B := H_B.inv_mem hπB_HB
            have hfix_inv := (mem_pointwiseStab.1 hinv_mem) (τ w) hτwS
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hfix_inv
            exact hwS (by rw [hfix_inv]; exact hτwS)
        rw [hdiff_act, Finset.card_image_of_injective _ τ.injective]
      let f_orb : Finset (Fin (k B.level)) → ℕ := fun T =>
        ∑ u ∈ O.filter (fun u => C.gateBlockSupport hk hsym hrig B u \ S_g = T),
          if C.evalGate x u then 1 else 0
      let g_orb : Finset (Fin (k B.level)) → ℕ := fun T =>
        ∑ u ∈ O.filter (fun u => C.gateBlockSupport hk hsym hrig B u \ S_g = T),
          if C.evalGate y u then 1 else 0
      have hfib_orb : ∀ (z : TreeLeaves k → Bool) (F : Finset (Fin (k B.level)) → ℕ),
          (∀ T, F T = ∑ u ∈ O.filter (fun u => C.gateBlockSupport hk hsym hrig B u \ S_g = T),
            if C.evalGate z u then 1 else 0) →
          (∑ u ∈ O, if C.evalGate z u then 1 else 0) =
            ∑ T ∈ W.powersetCard t, F T := fun z F hF => by
        simp_rw [hF]
        symm
        refine Finset.sum_fiberwise_of_maps_to (s := O) (t := W.powersetCard t)
          (g := fun u => C.gateBlockSupport hk hsym hrig B u \ S_g) (fun u hu => ?_)
          (fun u => if C.evalGate z u then 1 else 0)
        exact Finset.mem_powersetCard.2 ⟨fun v hv => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, W] at hv ⊢
          exact hv.2, hO_card_T u hu⟩
      rw [hfib_orb x f_orb (fun _ => rfl), hfib_orb y g_orb (fun _ => rfl)]
      have hlift_bij : ∀ (z₁ z₂ : TreeLeaves k → Bool)
          (T₁ T₂ : Finset (Fin (k B.level))) (πB : blockStab B),
          πB.1 ∈ H → T₁.image (blockRestrictHom hk B πB) = T₂ →
          (∀ u ∈ O, C.gateBlockSupport hk hsym hrig B u \ S_g = T₁ →
            C.evalGate z₁ u = C.evalGate z₂ ((fullAut πB.1).1 u)) →
          (∑ u ∈ O.filter (fun u => C.gateBlockSupport hk hsym hrig B u \ S_g = T₁),
            if C.evalGate z₁ u then 1 else 0) =
          (∑ v ∈ O.filter (fun v => C.gateBlockSupport hk hsym hrig B v \ S_g = T₂),
            if C.evalGate z₂ v then 1 else 0) := by
        intro z₁ z₂ T₁ T₂ πB hπH hπT hev
        let τ := blockRestrictHom hk B πB
        have hπB_HB : τ ∈ H_B := by
          obtain ⟨w, hw, _, hwHB⟩ := (hH_mem πB.1).1 hπH
          have hweq : w = πB := Subtype.ext hw
          subst hweq
          exact hwHB
        have hπB_inv_HB : τ⁻¹ ∈ H_B := H_B.inv_mem hπB_HB
        refine Finset.sum_bij (fun u _ => (fullAut πB.1).1 u) ?_ ?_ ?_ ?_
        · intro u hu
          have h1 := Finset.mem_filter.1 hu
          have huO : u ∈ O := h1.1
          have hqu : Quotient.mk rel u = q := (Finset.mem_filter.1 huO).2
          have hmemO : (fullAut πB.1).1 u ∈ O := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [← hqu]
            exact @Quotient.sound _ rel _ _ ⟨⟨πB.1, hπH⟩, rfl⟩
          refine Finset.mem_filter.2 ⟨hmemO, ?_⟩
          have hdiff : C.gateBlockSupport hk hsym hrig B ((fullAut πB.1).1 u) \ S_g =
              (C.gateBlockSupport hk hsym hrig B u \ S_g).image τ := by
            rw [hsupp_conj_πB πB u]
            ext w
            simp only [Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨v, hv, rfl⟩, hwS⟩
              refine ⟨v, ⟨hv, fun hvS => hwS ?_⟩, rfl⟩
              rw [(mem_pointwiseStab.1 hπB_HB) v hvS]
              exact hvS
            · rintro ⟨v, ⟨hv, hvS⟩, rfl⟩
              refine ⟨⟨v, hv, rfl⟩, fun hτvS => ?_⟩
              have hfix_inv := (mem_pointwiseStab.1 hπB_inv_HB) (τ v) hτvS
              rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hfix_inv
              exact hvS (by rw [hfix_inv]; exact hτvS)
          rw [hdiff, h1.2, hπT]
        · intro u₁ _ u₂ _ h
          exact (fullAut πB.1).1.injective h
        · intro v hv
          have h1 := Finset.mem_filter.1 hv
          have hvO : v ∈ O := h1.1
          have hqv : Quotient.mk rel v = q := (Finset.mem_filter.1 hvO).2
          let u := (fullAut πB⁻¹.1).1 v
          have huO : u ∈ O := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [← hqv]
            exact @Quotient.sound _ rel _ _ ⟨⟨πB⁻¹.1, H.inv_mem hπH⟩, rfl⟩
          have hvu : (fullAut πB.1).1 u = v := by
            dsimp only [u]
            change (fullAut πB.1).1 ((fullAut (πB.1)⁻¹).1 v) = v
            rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]
            rfl
          have hdiff : C.gateBlockSupport hk hsym hrig B u \ S_g =
              (C.gateBlockSupport hk hsym hrig B v \ S_g).image (⇑τ⁻¹) := by
            dsimp only [u]
            rw [hsupp_conj_πB πB⁻¹ v, map_inv]
            ext w
            simp only [Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hwS⟩
              refine ⟨a, ⟨ha, fun haS => hwS ?_⟩, rfl⟩
              rw [(mem_pointwiseStab.1 hπB_inv_HB) a haS]
              exact haS
            · rintro ⟨a, ⟨ha, haS⟩, rfl⟩
              refine ⟨⟨a, ha, rfl⟩, fun hτaS => ?_⟩
              have hfix_p := (mem_pointwiseStab.1 hπB_HB) (τ⁻¹ a) hτaS
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hfix_p
              exact haS (by rw [hfix_p]; exact hτaS)
          refine ⟨u, Finset.mem_filter.2 ⟨huO, ?_⟩, hvu⟩
          rw [hdiff, h1.2, ← hπT]
          ext w
          simp only [Finset.mem_image]
          exact ⟨fun ⟨a, ⟨b, hb, hba⟩, haw⟩ => by
              rw [← haw, ← hba, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
              exact hb,
            fun hw => ⟨τ w, ⟨w, hw, rfl⟩, by
              rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩⟩
        · intro u hu
          have h1 := Finset.mem_filter.1 hu
          have hev_u := hev u h1.1 h1.2
          simp [hev_u]
      have hagree : ∀ (z₁ z₂ : TreeLeaves k → Bool)
          (Z₁ Z₂ T₁ T₂ : Finset (Fin (k B.level))) (πB : blockStab B),
          (∀ v ∈ S_g, blockVal hk B z₁ v = blockVal hk B z₂ v) →
          IsBlockConst B z₂ →
          blockRestrictHom hk B πB ∈ H_B → T₁ ⊆ W → T₂ ⊆ W →
          Z₁ = (W.filter fun v => blockVal hk B z₁ v = true) →
          Z₂ = (W.filter fun v => blockVal hk B z₂ v = true) →
          T₁.image (blockRestrictHom hk B πB) = T₂ →
          (T₁ ∩ Z₁).image (blockRestrictHom hk B πB) = T₂ ∩ Z₂ →
          ∀ (u : Fin C.numGates), C.gateBlockSupport hk hsym hrig B u \ S_g = T₁ →
            ∀ v ∈ C.gateBlockSupport hk hsym hrig B u,
              blockVal hk B z₁ v = blockVal hk B (fun t => z₂ (πB.1.1 t)) v := by
        intro z₁ z₂ Z₁ Z₂ T₁ T₂ πB heqz hz₂_const hτH hT₁W hT₂W hZ₁ hZ₂ hπT hπT₁ u huT v hv
        rw [blockVal_comp_blockStab hk B πB hz₂_const v]
        let τ := blockRestrictHom hk B πB
        change blockVal hk B z₁ v = blockVal hk B z₂ (τ v)
        by_cases hvS : v ∈ S_g
        · rw [(mem_pointwiseStab.1 hτH) v hvS, heqz v hvS]
        · have hvT : v ∈ T₁ := by rw [← huT]; exact Finset.mem_sdiff.2 ⟨hv, hvS⟩
          have hvW : v ∈ W := hT₁W hvT
          have hτvT : τ v ∈ T₂ := hπT ▸ Finset.mem_image_of_mem τ hvT
          have hτvW : τ v ∈ W := hT₂W hτvT
          have hmem_iff : v ∈ T₁ ∩ Z₁ ↔ τ v ∈ T₂ ∩ Z₂ := by
            rw [← hπT₁, Finset.mem_image]
            exact ⟨fun h => ⟨v, h, rfl⟩,
              fun ⟨j, hj, hj_eq⟩ => (τ.injective hj_eq) ▸ hj⟩
          rw [hZ₁, hZ₂] at hmem_iff
          simp only [Finset.mem_inter, Finset.mem_filter, hvT, hvW, hτvT, hτvW,
            true_and] at hmem_iff
          exact Bool.eq_iff_iff.2 hmem_iff
      refine periodic_orbit_sum_modEq hts hW₁_sub hW'₁_sub hcard ?_ ?_ ?_
      · intro T₁ hT₁ T₂ hT₂ hcard₁₂
        have hT₁W : T₁ ⊆ W := (Finset.mem_powersetCard.1 hT₁).1
        have hT₂W : T₂ ⊆ W := (Finset.mem_powersetCard.1 hT₂).1
        have hT_card : T₁.card = T₂.card :=
          (Finset.mem_powersetCard.1 hT₁).2.trans (Finset.mem_powersetCard.1 hT₂).2.symm
        obtain ⟨τ, hτW, hτT, hτT₁⟩ := exists_perm_fixing_compl_mapping_pair hT₁W hT₂W
          Finset.inter_subset_left Finset.inter_subset_left hT_card hcard₁₂
        have hτH : τ ∈ H_B := by
          rw [mem_pointwiseStab]
          intro s hs
          exact (mem_pointwiseStab.1 hτW) s (by simpa [W] using hs)
        obtain ⟨πB, hπH, hπ_res⟩ := hH_surj τ hτH
        have hτT' : T₁.image (blockRestrictHom hk B πB) = T₂ := by rwa [hπ_res]
        have hτT₁' : (T₁ ∩ W₁).image (blockRestrictHom hk B πB) = T₂ ∩ W₁ := by rwa [hπ_res]
        refine hlift_bij x x T₁ T₂ πB hπH hτT' fun u hu huT => ?_
        rw [evalGate_aut_apply, hfull_act]
        have harg := hagree x x W₁ W₁ T₁ T₂ πB (fun _ _ => rfl) hx_const (hπ_res ▸ hτH)
          hT₁W hT₂W rfl rfl hτT' hτT₁' u huT
        have hsupp_u : IsBlockSupport hk B (C.gateStab hsym hrig u)
            (C.gateBlockSupport hk hsym hrig B u) :=
          minSupport_isSupport (hsmall u)
        refine evalGate_block_eq_of_eqOn_support hk C hsym hrig B u
          (C.gateBlockSupport hk hsym hrig B u) hsupp_u hx_const
          (blockConst_comp_blockStab hk B πB hx_const) ?_ ?_ harg ?_
        · intro t₁ ht₁ t₂ ht₂
          have h1 : πB.1.1 t₁ ∉ blockLeaves B := fun h =>
            ht₁ ((blockLeaves_mem_iff_of_blockStab B πB t₁).1 h)
          have h2 : πB.1.1 t₂ ∉ blockLeaves B := fun h =>
            ht₂ ((blockLeaves_mem_iff_of_blockStab B πB t₂).1 h)
          exact hx_ext _ h1 _ h2
        · intro t ht
          have ht' : πB.1.1 t ∉ blockLeaves B := fun h =>
            ht ((blockLeaves_mem_iff_of_blockStab B πB t).1 h)
          exact hx_ext t ht (πB.1.1 t) ht'
        · have htot : (Finset.univ.filter fun v =>
                blockVal hk B (fun t => x (πB.1.1 t)) v = true).card =
              (Finset.univ.filter fun v => blockVal hk B x v = true).card + 0 := by
            have hbij : (Finset.univ.filter fun v =>
                  blockVal hk B (fun t => x (πB.1.1 t)) v = true).card =
                (Finset.univ.filter fun v => blockVal hk B x v = true).card := by
              refine Finset.card_bij (fun v _ => blockRestrictHom hk B πB v) ?_ ?_ ?_
              · intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                rwa [← blockVal_comp_blockStab hk B πB hx_const v]
              · intro v₁ _ v₂ _ hv
                exact (blockRestrictHom hk B πB).injective hv
              · intro w hw
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                refine ⟨(blockRestrictHom hk B πB)⁻¹ w, ?_, by
                  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]⟩
                rw [blockVal_comp_blockStab hk B πB hx_const,
                  ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
                exact hw
            omega
          have hres := filter_true_card_add_of_agree (C.gateBlockSupport hk hsym hrig B u)
            (x₁ := blockVal hk B x) (x₂ := blockVal hk B (fun t => x (πB.1.1 t))) harg htot
          exact hres.symm.trans (by omega)
      · intro T'₁ hT'₁ T'₂ hT'₂ hcard₁₂
        have hT₁W : T'₁ ⊆ W := (Finset.mem_powersetCard.1 hT'₁).1
        have hT₂W : T'₂ ⊆ W := (Finset.mem_powersetCard.1 hT'₂).1
        have hT_card : T'₁.card = T'₂.card :=
          (Finset.mem_powersetCard.1 hT'₁).2.trans (Finset.mem_powersetCard.1 hT'₂).2.symm
        obtain ⟨τ, hτW, hτT, hτT₁⟩ := exists_perm_fixing_compl_mapping_pair hT₁W hT₂W
          Finset.inter_subset_left Finset.inter_subset_left hT_card hcard₁₂
        have hτH : τ ∈ H_B := by
          rw [mem_pointwiseStab]
          intro s hs
          exact (mem_pointwiseStab.1 hτW) s (by simpa [W] using hs)
        obtain ⟨πB, hπH, hπ_res⟩ := hH_surj τ hτH
        have hτT' : T'₁.image (blockRestrictHom hk B πB) = T'₂ := by rwa [hπ_res]
        have hτT₁' : (T'₁ ∩ W'₁).image (blockRestrictHom hk B πB) = T'₂ ∩ W'₁ := by rwa [hπ_res]
        refine hlift_bij y y T'₁ T'₂ πB hπH hτT' fun u hu huT => ?_
        rw [evalGate_aut_apply, hfull_act]
        have harg := hagree y y W'₁ W'₁ T'₁ T'₂ πB (fun _ _ => rfl) hy_const (hπ_res ▸ hτH)
          hT₁W hT₂W rfl rfl hτT' hτT₁' u huT
        have hsupp_u : IsBlockSupport hk B (C.gateStab hsym hrig u)
            (C.gateBlockSupport hk hsym hrig B u) :=
          minSupport_isSupport (hsmall u)
        refine evalGate_block_eq_of_eqOn_support hk C hsym hrig B u
          (C.gateBlockSupport hk hsym hrig B u) hsupp_u hy_const
          (blockConst_comp_blockStab hk B πB hy_const) ?_ ?_ harg ?_
        · intro t₁ ht₁ t₂ ht₂
          have h1 : πB.1.1 t₁ ∉ blockLeaves B := fun h =>
            ht₁ ((blockLeaves_mem_iff_of_blockStab B πB t₁).1 h)
          have h2 : πB.1.1 t₂ ∉ blockLeaves B := fun h =>
            ht₂ ((blockLeaves_mem_iff_of_blockStab B πB t₂).1 h)
          exact hy_ext _ h1 _ h2
        · intro t ht
          have ht' : πB.1.1 t ∉ blockLeaves B := fun h =>
            ht ((blockLeaves_mem_iff_of_blockStab B πB t).1 h)
          exact hy_ext t ht (πB.1.1 t) ht'
        · have htot : (Finset.univ.filter fun v =>
                blockVal hk B (fun t => y (πB.1.1 t)) v = true).card =
              (Finset.univ.filter fun v => blockVal hk B y v = true).card + 0 := by
            have hbij : (Finset.univ.filter fun v =>
                  blockVal hk B (fun t => y (πB.1.1 t)) v = true).card =
                (Finset.univ.filter fun v => blockVal hk B y v = true).card := by
              refine Finset.card_bij (fun v _ => blockRestrictHom hk B πB v) ?_ ?_ ?_
              · intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                rwa [← blockVal_comp_blockStab hk B πB hy_const v]
              · intro v₁ _ v₂ _ hv
                exact (blockRestrictHom hk B πB).injective hv
              · intro w hw
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                refine ⟨(blockRestrictHom hk B πB)⁻¹ w, ?_, by
                  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]⟩
                rw [blockVal_comp_blockStab hk B πB hy_const,
                  ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
                exact hw
            omega
          have hres := filter_true_card_add_of_agree (C.gateBlockSupport hk hsym hrig B u)
            (x₁ := blockVal hk B y) (x₂ := blockVal hk B (fun t => y (πB.1.1 t))) harg htot
          exact hres.symm.trans (by omega)
      · intro T hT T' hT' hcard_tt'
        have hTW : T ⊆ W := (Finset.mem_powersetCard.1 hT).1
        have hT'W : T' ⊆ W := (Finset.mem_powersetCard.1 hT').1
        have hT_card : T.card = T'.card :=
          (Finset.mem_powersetCard.1 hT).2.trans (Finset.mem_powersetCard.1 hT').2.symm
        obtain ⟨τ, hτW, hτT, hτT₁⟩ := exists_perm_fixing_compl_mapping_pair hTW hT'W
          Finset.inter_subset_left Finset.inter_subset_left hT_card hcard_tt'
        have hτH : τ ∈ H_B := by
          rw [mem_pointwiseStab]
          intro s hs
          exact (mem_pointwiseStab.1 hτW) s (by simpa [W] using hs)
        obtain ⟨πB, hπH, hπ_res⟩ := hH_surj τ hτH
        have hτT' : T.image (blockRestrictHom hk B πB) = T' := by rwa [hπ_res]
        have hτT₁' : (T ∩ W₁).image (blockRestrictHom hk B πB) = T' ∩ W'₁ := by rwa [hπ_res]
        refine hlift_bij x y T T' πB hπH hτT' fun u hu huT => ?_
        rw [evalGate_aut_apply, hfull_act]
        have harg := hagree x y W₁ W'₁ T T' πB heq_S hy_const (hπ_res ▸ hτH)
          hTW hT'W rfl rfl hτT' hτT₁' u huT
        refine hO_ih u hu x (fun t => y (πB.1.1 t)) hx_const
          (blockConst_comp_blockStab hk B πB hy_const) hx_ext ?_ harg ?_
        · intro t ht
          have ht' : πB.1.1 t ∉ blockLeaves B := fun h =>
            ht ((blockLeaves_mem_iff_of_blockStab B πB t).1 h)
          exact (hxy_ext t ht).trans (hy_ext t ht (πB.1.1 t) ht')
        · have htot_y : (Finset.univ.filter fun v =>
                blockVal hk B (fun t => y (πB.1.1 t)) v = true).card =
              (Finset.univ.filter fun v => blockVal hk B y v = true).card := by
            refine Finset.card_bij (fun v _ => blockRestrictHom hk B πB v) ?_ ?_ ?_
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              rwa [← blockVal_comp_blockStab hk B πB hy_const v]
            · intro v₁ _ v₂ _ hv
              exact (blockRestrictHom hk B πB).injective hv
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              refine ⟨(blockRestrictHom hk B πB)⁻¹ w, ?_, by
                rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]⟩
              rw [blockVal_comp_blockStab hk B πB hy_const,
                ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
              exact hw
          have htot_xy : (Finset.univ.filter fun v => blockVal hk B y v = true).card =
              (Finset.univ.filter fun v => blockVal hk B x v = true).card + P := by
            have hsplit : ∀ (z : TreeLeaves k → Bool),
                (Finset.univ.filter fun v => blockVal hk B z v = true).card =
                  (S_g.filter fun v => blockVal hk B z v = true).card +
                    ((Finset.univ \ S_g).filter fun v => blockVal hk B z v = true).card := by
              intro z
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext v
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff,
                  true_and]
                constructor
                · intro hzv; by_cases hv : v ∈ S_g <;> simp [hv, hzv]
                · rintro (⟨_, hzv⟩ | ⟨_, hzv⟩) <;> exact hzv
              · exact Finset.disjoint_left.2 fun v h1 h2 =>
                  (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
            have hSg : (S_g.filter fun v => blockVal hk B y v = true).card =
                (S_g.filter fun v => blockVal hk B x v = true).card :=
              congrArg Finset.card (Finset.filter_congr fun v hv => by rw [heq_S v hv])
            rw [hsplit y, hsplit x, hSg]
            have hc' : ((Finset.univ \ S_g).filter fun v => blockVal hk B y v = true).card =
                ((Finset.univ \ S_g).filter fun v => blockVal hk B x v = true).card + P := hcard
            omega
          exact filter_true_card_add_of_agree (C.gateBlockSupport hk hsym hrig B u) harg
            (htot_y.trans htot_xy)

/-- **Corollary 19**: In the setting of Lemma 18, the function computed at the output gate of `C`
is `B`-periodic with period `choosePeriod m s` (at most `m * s ^ r`). -/
theorem corollary_19_block_output_periodic {m s h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hkB2 : 2 ≤ k B.level)
    (hsmall : ∀ v, HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig v)))
    (hsup : ∀ v, (C.gateBlockSupport hk hsym hrig B v).card ≤ s) :
    IsBlockPeriodic hk B C.eval (choosePeriod m s) := by
  classical
  have hout_supp : C.gateBlockSupport hk hsym hrig B C.outputGate = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have hfull : blockRestrictSubgroup hk B (C.gateStab hsym hrig C.outputGate) = ⊤ := by
      rw [eq_top_iff]
      intro τ _
      rw [mem_blockRestrictSubgroup]
      refine ⟨blockLiftHom B τ, ?_, blockRestrictHom_blockLiftHom hk B τ⟩
      exact (C.mem_Aut.1 (C.symAutHom hsym hrig (blockLiftHom B τ).1).2).1
    have hpt : IsBlockSupport hk B (C.gateStab hsym hrig C.outputGate) ∅ := by
      change IsSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig C.outputGate)) ∅
      rw [hfull]
      exact fun _ _ => Subgroup.mem_top _
    have hsub := minSupport_subset hpt (by simp only [Finset.card_empty, Fintype.card_fin]; omega)
    exact Finset.notMem_empty v (hsub hv)
  have hper := lemma_18_block_periodic hk C hsym hrig B hkB2 hsmall hsup C.outputGate
  intro x y hx_const hy_const hx_ext hxy_ext hwc
  refine hper x y hx_const hy_const hx_ext hxy_ext
    (fun v hv => by rw [hout_supp] at hv; exact absurd hv (Finset.notMem_empty v)) ?_
  rw [hout_supp, Finset.sdiff_empty]
  exact hwc

/-- **Theorem 14**: Let `m > 0`, and let `B` be a block of size `|B| = k B.level ≥ 2` in an
`Aut(T_n^k)`-symmetric rigid `MOD_m`-circuit `C`. If all `B`-supports exist and have size `≤ s`
with `choosePeriod m s ≤ k B.level` (in particular `s ≥ 1` and `m * s ^ r ≤ k B.level`, i.e.,
`maxSup_B(C) < (|B| / m) ^ (1 / r)`), then `C` cannot compute `AND_n`. -/
theorem theorem_14_block_support_lower_bound {m s h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hkB2 : 2 ≤ k B.level) (hm : 0 < m)
    (hsmall : ∀ v, HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig v)))
    (hsup : ∀ v, (C.gateBlockSupport hk hsym hrig B v).card ≤ s)
    (hle : choosePeriod m s ≤ k B.level) :
    ¬ C.Computes (andFn : (TreeLeaves k → Bool) → Bool) := by
  intro hcomp
  have hper := corollary_19_block_output_periodic hk C hsym hrig B hkB2 hsmall hsup
  have hne := lemma_17_block_periodic_ne_and hk B (choosePeriod_pos hm s) hle hper
  exact hne (funext hcomp)

/-- Numeric version of Theorem 14 matching `maxSup_B(C) < (|B| / m) ^ (1 / r)`. -/
theorem theorem_14_block_pow_lower_bound {m s h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hkB2 : 2 ≤ k B.level) (hm : 0 < m) (hs1 : 1 ≤ s)
    (hsmall : ∀ v, HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig v)))
    (hsup : ∀ v, (C.gateBlockSupport hk hsym hrig B v).card ≤ s)
    (hlt : m * s ^ m.primeFactors.card ≤ k B.level) :
    ¬ C.Computes (andFn : (TreeLeaves k → Bool) → Bool) :=
  theorem_14_block_support_lower_bound hk C hsym hrig B hkB2 hm hsmall hsup
    ((choosePeriod_le_mul_pow hs1).trans hlt)

/-- **Corollary 15**: For `k B.level > 8`, `1 ≤ kB ≤ k B.level / 4`, and
`choosePeriod m (kB - 1) ≤ k B.level` (e.g., `kB = ⌊(|B| / m) ^ (1 / r)⌋`), any
`Aut(T_n^k)`-symmetric rigid `MOD_m`-circuit computing `AND_n` has at least
`(k B.level).choose kB` gates. -/
theorem corollary_15_block_size_lower_bound {m kB h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (hm : 0 < m) (B : TreeBlock k) (hk8 : ∀ i, 8 < k i) (hkB1 : 1 ≤ kB)
    (hkB4 : 4 * kB ≤ k B.level) (hperiod : choosePeriod m (kB - 1) ≤ k B.level)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (hcomp : C.Computes (andFn : (TreeLeaves k → Bool) → Bool)) :
    (k B.level).choose kB ≤ C.numGates := by
  by_contra hlt
  push Not at hlt
  have horb : C.maxSubOrb hsym hrig (blockStab B) < (k B.level).choose kB :=
    (C.maxSubOrb_le_numGates hsym hrig (blockStab B)).trans_lt hlt
  have hsup_all := fun v => lemma_6_part_2 hk hk8 C hsym hrig B hkB1 hkB4 horb v
  have hsmall : ∀ v, HasSmallSupport (blockRestrictSubgroup hk B (C.gateStab hsym hrig v)) :=
    fun v => (hsup_all v).2.2
  have hsup : ∀ v, (C.gateBlockSupport hk hsym hrig B v).card ≤ kB - 1 := fun v => by
    have hv := (hsup_all v).1
    omega
  have hkB2 : 2 ≤ k B.level := by
    have := hk8 B.level
    omega
  exact theorem_14_block_support_lower_bound hk C hsym hrig B hkB2 hm hsmall hsup hperiod
    hcomp

end BlockPeriodicity

end

end Papers.lipics_icalp_2026_187
