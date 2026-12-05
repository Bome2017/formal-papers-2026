module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.VertexCoverPresburger

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Parameter Algorithm for Small Vertex Cover

Second half of Section 5.3 (, `\eqref{rec:presburger}`, lines 1534–1558) of
Jiang, Jiang, Li, Wang, and Zhang (`arXiv:2610.13556`): proving semantic equivalence between the
parameterized Presburger formula `coverParamFormula` (and its quantifier-free image under
`PresburgerFormula.cooperQE`) and the repair thresholds `villainy G ≤ ℓ` and `weakVillainy G ≤ ℓ`,
constructing the uniform FPT algorithms `computeVillainyCover` and `computeWeakVillainyCover`,
and proving **Proposition 5.5** unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_13556.eval_coverParamFormula_iff_le`: semantic equivalence between
  `coverParamFormula` at `coverParamEnv G U ell` and `villainy G ≤ ell` / `weakVillainy G ≤ ell`.
- `Papers.arxiv_2610_13556.computeVillainyCover`,
  `Papers.arxiv_2610_13556.computeWeakVillainyCover`,
  `Papers.arxiv_2610_13556.computeVillainyCover_eq`: exactness of the quantifier-elimination
  FPT algorithms for `villainy G` and `weakVillainy G` given a vertex cover `U`.
- `Papers.arxiv_2610_13556.coverFptBound`,
  `Papers.arxiv_2610_13556.coverAlgorithmSteps_le`: explicit FPT running-time bound
  $g(|U|)(n + 1)^{O(1)}$ (**Proposition 5.5**).

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - Section 5.3 (, `\eqref{rec:presburger}`, lines 1534–1558):
    `eval_coverParamFormula_iff_le`, `computeVillainyCover`, `computeWeakVillainyCover`,
    `computeVillainyCover_eq`, `coverFptBound`, `coverAlgorithmSteps_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset PresburgerFormula

/-! ### Correspondence between type descriptions and Presburger integer arrays -/

section CoverRealization

/-- Lifts a subset `τ ⊆ Fin (#U)` to a subset of `V` inside `U` via `U.equivFin.symm`. -/
noncomputable def liftCoverType {V : Type*} [DecidableEq V] (U : Finset V)
    (τ : Finset (Fin (#U))) : Finset V :=
  τ.image fun u ↦ (U.equivFin.symm u).1

lemma liftCoverType_subset {V : Type*} [DecidableEq V] (U : Finset V)
    (τ : Finset (Fin (#U))) : liftCoverType U τ ⊆ U := by
  intro v hv
  rcases mem_image.mp hv with ⟨u, _, rfl⟩
  exact (U.equivFin.symm u).2

lemma liftCoverType_injective {V : Type*} [DecidableEq V] (U : Finset V) :
    Function.Injective (liftCoverType U) := by
  intro τ₁ τ₂ h
  ext u
  have hmem : (U.equivFin.symm u).1 ∈ liftCoverType U τ₁ ↔
      (U.equivFin.symm u).1 ∈ liftCoverType U τ₂ := by rw [h]
  simp only [liftCoverType, mem_image] at hmem
  constructor
  · intro hu
    obtain ⟨u', hu', heq⟩ := hmem.mp ⟨u, hu, rfl⟩
    exact (U.equivFin.symm.injective (Subtype.ext heq)) ▸ hu'
  · intro hu
    obtain ⟨u', hu', heq⟩ := hmem.mpr ⟨u, hu, rfl⟩
    exact (U.equivFin.symm.injective (Subtype.ext heq)) ▸ hu'

lemma exists_liftCoverType_eq_of_subset {V : Type*} [DecidableEq V] (U T : Finset V)
    (hT : T ⊆ U) : ∃ τ : Finset (Fin (#U)), liftCoverType U τ = T := by
  refine ⟨univ.filter fun u : Fin (#U) ↦ (U.equivFin.symm u).1 ∈ T, ?_⟩
  ext v
  simp only [liftCoverType, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hv ↦ ⟨U.equivFin ⟨v, hT hv⟩, by simp [hv], by simp⟩⟩

private lemma sum_nonemptyTypes_eq_sum_coverTypes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (g : Finset V → ℕ)
    (hg0 : ∀ T : Finset V, typeClass G U T = ∅ → g T = 0) :
    ∑ T ∈ nonemptyTypes G U, g T = ∑ τ : Finset (Fin (#U)), g (liftCoverType U τ) := by
  have himg : ∑ T ∈ (univ : Finset (Finset (Fin (#U)))).image (liftCoverType U), g T =
      ∑ τ : Finset (Fin (#U)), g (liftCoverType U τ) :=
    Finset.sum_image (fun _ _ _ _ h ↦ liftCoverType_injective U h)
  rw [← himg]
  refine Finset.sum_subset (fun T hT ↦ ?_) (fun T _ hnot ↦ ?_)
  · obtain ⟨τ, rfl⟩ := exists_liftCoverType_eq_of_subset U T (mem_powerset.mp (mem_filter.mp hT).1)
    exact mem_image.mpr ⟨τ, mem_univ _, rfl⟩
  · refine hg0 T ?_
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hT_sub : T ⊆ U := ((mem_typeClass_iff G U T v).mp hv).2 ▸ Finset.inter_subset_right
    exact hnot (mem_filter.mpr ⟨mem_powerset.mpr hT_sub, ⟨v, hv⟩⟩)

/-- Boolean adjacency matrix of the induced subgraph `G[U]`. -/
noncomputable def coverAdjMatrix {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Fin (#U) → Fin (#U) → Bool :=
  fun u v ↦ decide (G.Adj (U.equivFin.symm u).1 (U.equivFin.symm v).1)

/-- Parameter assignment `(N_τ)_{τ ⊆ Fin (#U)}` and threshold `ℓ` for graph `G` and vertex
cover `U`. -/
noncomputable def coverParamEnv {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (ell : ℕ) : Fin (coverNumParams (#U)) → ℤ :=
  Fin.lastCases (ell : ℤ) fun tidx ↦
    (typeSize G U (liftCoverType U (coverTypeEquiv (#U) tidx)) : ℤ)

private lemma mem_vertexType_iff_fpt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (u v : V) :
    u ∈ vertexType G U v ↔ G.Adj v u ∧ u ∈ U :=
  Finset.mem_inter.trans (and_congr_left' (mem_neighborFinset G v u))

private lemma descriptionOf_core_eq {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V → L) (u : U) :
    (descriptionOf G U w).core u = w u.1 := rfl

private lemma descriptionOf_counts_eq {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V → L) (τ : Finset V) (i : L) :
    (descriptionOf G U w).counts τ i = #((typeClass G U τ).filter fun v ↦ w v = i) := rfl

private lemma descriptionDist_eq {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (A C : WordDescription U L) :
    descriptionDist G U A C =
      #(univ.filter fun u : U ↦ A.core u ≠ C.core u) +
        ∑ τ ∈ nonemptyTypes G U,
          (typeSize G U τ - ∑ i : L, min (A.counts τ i) (C.counts τ i)) := rfl

private lemma typeSize_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (τ : Finset V) :
    typeSize G U τ = #(typeClass G U τ) := rfl

private lemma weakVillainy_eq_zero_of_isEmpty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : IsEmpty V) : weakVillainy G = 0 := by
  classical
  change (if IsEmpty V then 0 else _) = 0
  simp [hV]

private lemma villainy_eq_zero_of_isEmpty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : IsEmpty V) : villainy G = 0 := by
  classical
  change (if IsEmpty V then 0 else _) = 0
  simp [hV]

private lemma paletteRadius_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (a : Fin k → ℕ) :
    paletteRadius G k a = (wordClass G k a).sup (minProperDist G k) := rfl

private lemma repairRadiusOf_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (m : Fin k → ℕ) :
    repairRadiusOf G k m = (wordClass G k m).sup (minProperDistWithProfile G k m) := rfl

private lemma word_to_array_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} (hU : G.IsVertexCover (U : Set V)) {k : ℕ}
    (w : V → Fin k) :
    let s := #U
    let e := U.equivFin.symm
    let eArr := coverArrayEquiv s k
    let a : Fin s → Fin k := fun u ↦ w (e u).1
    let x : Fin (coverNumArray s k) → ℤ := fun idx ↦
      let p := eArr idx
      ((descriptionOf G U w).counts (liftCoverType U p.1) p.2 : ℤ)
    (∀ τ i, 0 ≤ x (eArr.symm (τ, i))) ∧
    (∀ τ : Finset (Fin s), ∑ i : Fin k, x (eArr.symm (τ, i)) =
      (typeSize G U (liftCoverType U τ) : ℤ)) ∧
    ((∀ u v : Fin s, coverAdjMatrix G U u v = true → a u ≠ a v) ∧
     (∀ (τ : Finset (Fin s)) (i : Fin k), (∃ u ∈ τ, a u = i) → x (eArr.symm (τ, i)) = 0) ↔
      ∀ u v : V, G.Adj u v → w u ≠ w v) ∧
    (∀ i : Fin k,
      (#(univ.filter fun u : Fin s ↦ a u = i) : ℤ) +
        ∑ τ : Finset (Fin s), x (eArr.symm (τ, i)) = (profile w i : ℤ)) := by
  intro s e eArr a x
  refine ⟨fun τ i ↦ Nat.cast_nonneg _, fun τ ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hsum := sum_descriptionOf_counts G U w (liftCoverType U τ)
    have hrew : ∀ i : Fin k, x (eArr.symm (τ, i)) =
        ((descriptionOf G U w).counts (liftCoverType U τ) i : ℤ) := fun i ↦ by
      dsimp [x]; rw [eArr.apply_symm_apply]
    simp_rw [hrew]
    exact_mod_cast hsum
  · constructor
    · rintro ⟨hpropU, hzero⟩ u v hadj
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
      · have hne := hpropU (U.equivFin ⟨u, hu⟩) (U.equivFin ⟨v, hv⟩) (by
          simp [coverAdjMatrix, hadj])
        simpa [a, e] using hne
      · have hv_sub : vertexType G U v ⊆ U := Finset.inter_subset_right
        obtain ⟨τ, hτ⟩ := exists_liftCoverType_eq_of_subset U (vertexType G U v) hv_sub
        let uIdx : Fin s := U.equivFin ⟨u, hu⟩
        have heq_u : (e uIdx).1 = u :=
          congrArg Subtype.val (U.equivFin.symm_apply_apply ⟨u, hu⟩)
        have hu_mem : uIdx ∈ τ := by
          have hmem : (e uIdx).1 ∈ liftCoverType U τ := by
            rw [hτ, mem_vertexType_iff_fpt, heq_u]
            exact ⟨hadj.symm, hu⟩
          rcases mem_image.mp hmem with ⟨u', hu', heq⟩
          exact (e.injective (Subtype.ext heq)) ▸ hu'
        have hz0 := hzero τ (a uIdx) ⟨uIdx, hu_mem, rfl⟩
        dsimp [x] at hz0
        rw [eArr.apply_symm_apply] at hz0
        have hcnt0 : #((typeClass G U (liftCoverType U τ)).filter fun z ↦ w z = a uIdx) = 0 :=
          Int.ofNat_eq_zero.mp hz0
        intro heq
        have hv_mem : v ∈ (typeClass G U (liftCoverType U τ)).filter fun z ↦ w z = a uIdx :=
          mem_filter.mpr ⟨(mem_typeClass_iff G U _ v).mpr ⟨hv, hτ.symm⟩, by
            simpa [a, e, uIdx] using heq.symm⟩
        rw [Finset.card_eq_zero.mp hcnt0] at hv_mem
        exact notMem_empty v hv_mem
      · have hu_sub : vertexType G U u ⊆ U := Finset.inter_subset_right
        obtain ⟨τ, hτ⟩ := exists_liftCoverType_eq_of_subset U (vertexType G U u) hu_sub
        let vIdx : Fin s := U.equivFin ⟨v, hv⟩
        have heq_v : (e vIdx).1 = v :=
          congrArg Subtype.val (U.equivFin.symm_apply_apply ⟨v, hv⟩)
        have hv_mem : vIdx ∈ τ := by
          have hmem : (e vIdx).1 ∈ liftCoverType U τ := by
            rw [hτ, mem_vertexType_iff_fpt, heq_v]
            exact ⟨hadj, hv⟩
          rcases mem_image.mp hmem with ⟨v', hv', heq⟩
          exact (e.injective (Subtype.ext heq)) ▸ hv'
        have hz0 := hzero τ (a vIdx) ⟨vIdx, hv_mem, rfl⟩
        dsimp [x] at hz0
        rw [eArr.apply_symm_apply] at hz0
        have hcnt0 : #((typeClass G U (liftCoverType U τ)).filter fun z ↦ w z = a vIdx) = 0 :=
          Int.ofNat_eq_zero.mp hz0
        intro heq
        have hu_mem : u ∈ (typeClass G U (liftCoverType U τ)).filter fun z ↦ w z = a vIdx :=
          mem_filter.mpr ⟨(mem_typeClass_iff G U _ u).mpr ⟨hu, hτ.symm⟩, by
            simpa [a, e, vIdx] using heq⟩
        rw [Finset.card_eq_zero.mp hcnt0] at hu_mem
        exact notMem_empty u hu_mem
      · rcases hU hadj with hx | hy
        · exact (hu hx).elim
        · exact (hv hy).elim
    · intro hprop
      refine ⟨fun u v hadj ↦ ?_, fun τ i ⟨u, hu, hau⟩ ↦ ?_⟩
      · simp only [coverAdjMatrix, decide_eq_true_eq] at hadj
        exact hprop _ _ hadj
      · dsimp [x]; rw [eArr.apply_symm_apply]
        have hemp : (typeClass G U (liftCoverType U τ)).filter (fun v ↦ w v = i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rcases mem_filter.mp hv with ⟨hvτ, hwi⟩
          have hv_type : vertexType G U v = liftCoverType U τ :=
            ((mem_typeClass_iff G U _ v).mp hvτ).2
          have hadj : G.Adj (e u).1 v := by
            have hmem : (e u).1 ∈ vertexType G U v :=
              hv_type.symm ▸ mem_image.mpr ⟨u, hu, rfl⟩
            exact ((mem_neighborFinset G v (e u).1).mp (mem_inter.mp hmem).1).symm
          exact hprop _ _ hadj (hau.trans hwi.symm)
        rw [descriptionOf_counts_eq, hemp, Finset.card_empty, Nat.cast_zero]
  · have hpart : (univ : Finset V) = U ∪ (nonemptyTypes G U).biUnion (typeClass G U) := by
      rw [biUnion_nonemptyTypes]; ext v; simp
    have hdisj_U : Disjoint U ((nonemptyTypes G U).biUnion (typeClass G U)) := by
      rw [biUnion_nonemptyTypes]; exact disjoint_sdiff
    have hdisj_T : ((nonemptyTypes G U : Set (Finset V))).PairwiseDisjoint (typeClass G U) :=
      fun τ₁ _ τ₂ _ hne ↦ typeClass_disjoint G U hne
    have hprof_split : profile w i = #(U.filter fun v ↦ w v = i) +
        ∑ T ∈ nonemptyTypes G U, #((typeClass G U T).filter fun v ↦ w v = i) := by
      rw [profile_def, hpart, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj_U.mono (filter_subset _ _) (filter_subset _ _)),
        Finset.filter_biUnion, Finset.card_biUnion (fun τ₁ h1 τ₂ h2 hne ↦
          (hdisj_T h1 h2 hne).mono (filter_subset _ _) (filter_subset _ _))]
    have hU_eq : #(univ.filter fun u : Fin s ↦ a u = i) = #(U.filter fun v ↦ w v = i) := by
      refine Finset.card_bij (fun u _ ↦ (e u).1) ?_ ?_ ?_
      · intro u hu; exact mem_filter.mpr ⟨(e u).2, (mem_filter.mp hu).2⟩
      · intro u₁ _ u₂ _ h; exact e.injective (Subtype.ext h)
      · intro v hv; rcases mem_filter.mp hv with ⟨hvU, hwi⟩
        exact ⟨U.equivFin ⟨v, hvU⟩, mem_filter.mpr ⟨mem_univ _, by simpa [a, e] using hwi⟩, by
          simp [e]⟩
    have hT_eq : (∑ τ : Finset (Fin s), (x (eArr.symm (τ, i))).toNat) =
        ∑ T ∈ nonemptyTypes G U, #((typeClass G U T).filter fun v ↦ w v = i) := by
      have hterm : ∀ τ : Finset (Fin s), (x (eArr.symm (τ, i))).toNat =
          #((typeClass G U (liftCoverType U τ)).filter fun v ↦ w v = i) := fun τ ↦ by
        dsimp [x]; rw [eArr.apply_symm_apply]; rfl
      simp_rw [hterm]
      exact (sum_nonemptyTypes_eq_sum_coverTypes G U
        (fun T ↦ #((typeClass G U T).filter fun v ↦ w v = i))
        (fun T hT ↦ by simp [hT])).symm
    have hnat : #(univ.filter fun u : Fin s ↦ a u = i) +
        ∑ τ : Finset (Fin s), (x (eArr.symm (τ, i))).toNat = profile w i := by
      rw [hU_eq, hT_eq, hprof_split]
    have hcast_sum : ((∑ τ : Finset (Fin s), (x (eArr.symm (τ, i))).toNat : ℕ) : ℤ) =
        ∑ τ : Finset (Fin s), x (eArr.symm (τ, i)) := by
      push_cast
      refine Finset.sum_congr rfl fun τ _ ↦ Int.toNat_of_nonneg ?_
      dsimp [x]; rw [eArr.apply_symm_apply]; exact Nat.cast_nonneg _
    rw [← hcast_sum]
    exact_mod_cast hnat

private lemma array_to_word_exists {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (a : Fin (#U) → Fin k)
    (x : Fin (coverNumArray (#U) k) → ℤ)
    (hx0 : ∀ τ i, 0 ≤ x ((coverArrayEquiv (#U) k).symm (τ, i)))
    (hxsum : ∀ τ : Finset (Fin (#U)),
      ∑ i : Fin k, x ((coverArrayEquiv (#U) k).symm (τ, i)) =
        (typeSize G U (liftCoverType U τ) : ℤ)) :
    ∃ w : V → Fin k,
      (∀ u : Fin (#U), w (U.equivFin.symm u).1 = a u) ∧
      (∀ (τ : Finset (Fin (#U))) (i : Fin k),
        ((descriptionOf G U w).counts (liftCoverType U τ) i : ℤ) =
          x ((coverArrayEquiv (#U) k).symm (τ, i))) := by
  let s := #U
  let e := U.equivFin.symm
  let eArr := coverArrayEquiv s k
  let cnt : Finset (Fin s) → Fin k → ℕ := fun τ i ↦ (x (eArr.symm (τ, i))).toNat
  have hcnt_cast : ∀ τ i, (cnt τ i : ℤ) = x (eArr.symm (τ, i)) := fun τ i ↦
    Int.toNat_of_nonneg (hx0 τ i)
  have hcard_eq : ∀ τ : Finset (Fin s),
      Fintype.card (typeClass G U (liftCoverType U τ)) =
        Fintype.card (Σ i : Fin k, Fin (cnt τ i)) := by
    intro τ
    rw [Fintype.card_coe, ← typeSize_eq]
    simp only [Fintype.card_sigma, Fintype.card_fin]
    have h1 := hxsum τ
    have hsum_cast : (∑ i : Fin k, (cnt τ i : ℤ)) = ∑ i : Fin k, x (eArr.symm (τ, i)) :=
      Finset.sum_congr rfl fun i _ ↦ hcnt_cast τ i
    rw [← hsum_cast] at h1
    exact Nat.cast_injective
      (h1.symm.trans (Nat.cast_sum univ fun i ↦ cnt τ i).symm)
  let φ_tau : ∀ τ : Finset (Fin s),
      typeClass G U (liftCoverType U τ) ≃ Σ i : Fin k, Fin (cnt τ i) :=
    fun τ ↦ Fintype.equivOfCardEq (hcard_eq τ)
  let w : V → Fin k := fun v ↦
    if hvU : v ∈ U then a (U.equivFin ⟨v, hvU⟩)
    else
      let τ : Finset (Fin s) := univ.filter fun u : Fin s ↦ (e u).1 ∈ vertexType G U v
      have hτ : liftCoverType U τ = vertexType G U v := by
        obtain ⟨τ', hτ'⟩ := exists_liftCoverType_eq_of_subset U (vertexType G U v)
          Finset.inter_subset_right
        have heq : τ = τ' := liftCoverType_injective U (by
          ext z
          simp only [τ, liftCoverType, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩
            rw [← hτ'] at hu
            exact mem_image.mp hu
          · rintro ⟨u, hu, rfl⟩
            have hmem : (e u).1 ∈ liftCoverType U τ' := mem_image.mpr ⟨u, hu, rfl⟩
            rw [hτ'] at hmem
            exact ⟨u, hmem, rfl⟩)
        rw [heq, hτ']
      have hv_mem : v ∈ typeClass G U (liftCoverType U τ) :=
        (mem_typeClass_iff G U _ v).mpr ⟨hvU, hτ.symm⟩
      (φ_tau τ ⟨v, hv_mem⟩).1
  refine ⟨w, fun u ↦ ?_, fun τ i ↦ ?_⟩
  · have huU : (e u).1 ∈ U := (e u).2
    simp [w, huU, e]
  · rw [← hcnt_cast]
    congr 1
    rw [descriptionOf_counts_eq]
    have hw_tau : ∀ (v : V) (hvτ : v ∈ typeClass G U (liftCoverType U τ)),
        w v = (φ_tau τ ⟨v, hvτ⟩).1 := by
      intro v hvτ
      obtain ⟨hvU, htype⟩ := (mem_typeClass_iff G U _ v).mp hvτ
      simp only [w, hvU, ↓reduceDIte]
      have hτ_eq : (univ.filter fun u : Fin s ↦ (e u).1 ∈ vertexType G U v) = τ := by
        apply liftCoverType_injective U
        ext z
        simp only [liftCoverType, mem_image, mem_filter, mem_univ, true_and, htype]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rcases hu with ⟨a, ha, heq⟩
          have ha_eq : a = u := e.injective (Subtype.ext heq)
          exact ⟨u, ha_eq ▸ ha, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, ⟨u, hu, rfl⟩, rfl⟩
      subst hτ_eq
      rfl
    refine (Finset.card_bij
      (t := (univ : Finset (Fin (cnt τ i))))
      (fun v hv ↦ ⟨(φ_tau τ ⟨v, (mem_filter.mp hv).1⟩).2.1, by
        have h1 : (φ_tau τ ⟨v, (mem_filter.mp hv).1⟩).1 = i :=
          (hw_tau v (mem_filter.mp hv).1).symm.trans (mem_filter.mp hv).2
        simpa [h1] using (φ_tau τ ⟨v, (mem_filter.mp hv).1⟩).2.2⟩)
      (fun _ _ ↦ mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        have h1 : (φ_tau τ ⟨v₁, (mem_filter.mp hv₁).1⟩).1 = i :=
          (hw_tau v₁ (mem_filter.mp hv₁).1).symm.trans (mem_filter.mp hv₁).2
        have h2 : (φ_tau τ ⟨v₂, (mem_filter.mp hv₂).1⟩).1 = i :=
          (hw_tau v₂ (mem_filter.mp hv₂).1).symm.trans (mem_filter.mp hv₂).2
        have hval : ((φ_tau τ ⟨v₁, (mem_filter.mp hv₁).1⟩).2.1 : ℕ) =
            ((φ_tau τ ⟨v₂, (mem_filter.mp hv₂).1⟩).2.1 : ℕ) := congrArg Fin.val h
        have heq_sig : φ_tau τ ⟨v₁, (mem_filter.mp hv₁).1⟩ =
            φ_tau τ ⟨v₂, (mem_filter.mp hv₂).1⟩ := by
          rcases hs1 : φ_tau τ ⟨v₁, (mem_filter.mp hv₁).1⟩ with ⟨c₁, j₁⟩
          rcases hs2 : φ_tau τ ⟨v₂, (mem_filter.mp hv₂).1⟩ with ⟨c₂, j₂⟩
          rw [hs1] at h1 hval; rw [hs2] at h2 hval
          subst h1 h2; congr 1; ext; exact hval
        exact congrArg Subtype.val ((φ_tau τ).injective heq_sig))
      (fun j _ ↦ by
        let v_sub := (φ_tau τ).symm ⟨i, j⟩
        have hwi : w v_sub.1 = i := by
          rw [hw_tau v_sub.1 v_sub.2]
          exact congrArg Sigma.fst ((φ_tau τ).apply_symm_apply ⟨i, j⟩)
        refine ⟨v_sub.1, mem_filter.mpr ⟨v_sub.2, hwi⟩, ?_⟩
        ext
        have happ : φ_tau τ ⟨v_sub.1, v_sub.2⟩ = ⟨i, j⟩ := (φ_tau τ).apply_symm_apply ⟨i, j⟩
        exact congrArg (fun p : Σ c : Fin k, Fin (cnt τ c) ↦ p.2.1) happ)).trans (by simp)

private lemma cover_descriptionDist_cast_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ}
    (w y : V → Fin k) :
    let s := #U
    let e := U.equivFin.symm
    let eArr := coverArrayEquiv s k
    let a : Fin s → Fin k := fun u ↦ w (e u).1
    let b : Fin s → Fin k := fun u ↦ y (e u).1
    let z : Fin (coverNumArray s k) → ℤ := fun idx ↦
      let p := eArr idx; ((descriptionOf G U w).counts (liftCoverType U p.1) p.2 : ℤ)
    let yArr : Fin (coverNumArray s k) → ℤ := fun idx ↦
      let p := eArr idx; ((descriptionOf G U y).counts (liftCoverType U p.1) p.2 : ℤ)
    (descriptionDist G U (descriptionOf G U w) (descriptionOf G U y) : ℤ) =
      (#(univ.filter fun u : Fin s ↦ a u ≠ b u) : ℤ) +
        (∑ τ : Finset (Fin s), (typeSize G U (liftCoverType U τ) : ℤ)) -
        (∑ τ : Finset (Fin s), ∑ i : Fin k,
          min (z (eArr.symm (τ, i))) (yArr (eArr.symm (τ, i)))) := by
  intro s e eArr a b z yArr
  rw [descriptionDist_eq]
  have hcore_d : #(univ.filter fun u : U ↦ (descriptionOf G U w).core u ≠
      (descriptionOf G U y).core u) = #(univ.filter fun u : Fin s ↦ a u ≠ b u) := by
    refine Finset.card_bij (fun u _ ↦ U.equivFin u) ?_ ?_ ?_
    · intro u hu
      refine mem_filter.mpr ⟨mem_univ _, fun heq ↦ (mem_filter.mp hu).2 ?_⟩
      rw [descriptionOf_core_eq, descriptionOf_core_eq]
      dsimp only [a, b] at heq
      simpa [e] using heq
    · intro u₁ _ u₂ _ h; exact U.equivFin.injective h
    · intro u hu
      refine ⟨e u, mem_filter.mpr ⟨mem_univ _, fun heq ↦ (mem_filter.mp hu).2 ?_⟩,
        U.equivFin.apply_symm_apply u⟩
      exact heq
  have hsum_T : (∑ T ∈ nonemptyTypes G U,
      (typeSize G U T - ∑ i : Fin k,
        min ((descriptionOf G U w).counts T i) ((descriptionOf G U y).counts T i))) =
      ∑ τ : Finset (Fin s),
        (typeSize G U (liftCoverType U τ) - ∑ i : Fin k,
          min ((descriptionOf G U w).counts (liftCoverType U τ) i)
            ((descriptionOf G U y).counts (liftCoverType U τ) i)) :=
    sum_nonemptyTypes_eq_sum_coverTypes G U
      (fun T ↦ typeSize G U T - ∑ i : Fin k,
        min ((descriptionOf G U w).counts T i) ((descriptionOf G U y).counts T i))
      (fun T hT ↦ by simp [typeSize_eq, hT])
  rw [hcore_d, hsum_T]
  have hle_T : ∀ τ : Finset (Fin s),
      (∑ i : Fin k,
        min ((descriptionOf G U w).counts (liftCoverType U τ) i)
          ((descriptionOf G U y).counts (liftCoverType U τ) i)) ≤
        typeSize G U (liftCoverType U τ) := fun τ ↦ by
    calc ∑ i : Fin k, min ((descriptionOf G U w).counts (liftCoverType U τ) i)
            ((descriptionOf G U y).counts (liftCoverType U τ) i)
        ≤ ∑ i : Fin k, (descriptionOf G U w).counts (liftCoverType U τ) i :=
          Finset.sum_le_sum fun i _ ↦ Nat.min_le_left _ _
      _ = typeSize G U (liftCoverType U τ) := sum_descriptionOf_counts G U w _
  push_cast
  have hcast_sub : ∀ τ : Finset (Fin s),
      (((typeSize G U (liftCoverType U τ) - ∑ i : Fin k,
        min ((descriptionOf G U w).counts (liftCoverType U τ) i)
          ((descriptionOf G U y).counts (liftCoverType U τ) i)) : ℕ) : ℤ) =
      (typeSize G U (liftCoverType U τ) : ℤ) -
        ∑ i : Fin k, min (z (eArr.symm (τ, i))) (yArr (eArr.symm (τ, i))) := fun τ ↦ by
    rw [Nat.cast_sub (hle_T τ)]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz_eq : ((descriptionOf G U w).counts (liftCoverType U τ) i : ℤ) =
        z (eArr.symm (τ, i)) := by dsimp [z]; rw [eArr.apply_symm_apply]
    have hy_eq : ((descriptionOf G U y).counts (liftCoverType U τ) i : ℤ) =
        yArr (eArr.symm (τ, i)) := by dsimp [yArr]; rw [eArr.apply_symm_apply]
    rw [hz_eq, hy_eq]
  simp_rw [hcast_sub, Finset.sum_sub_distrib]
  ring

end CoverRealization

/-! ### Semantic correctness and Proposition 5.5 -/

section CoverAlgorithm

/-- **Semantic correctness of `\eqref{rec:presburger}`**: for any vertex cover `U` and
`k = G.chromaticNumber.toNat`, evaluating `coverParamFormula` (or its quantifier-free image under
`cooperQE`) at `coverParamEnv G U ell` holds if and only if `villainy G ≤ ell` (when
`sameProf = true`) or `weakVillainy G ≤ ell` (when `sameProf = false`). -/
theorem eval_coverParamFormula_iff_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    (hU : G.IsVertexCover (U : Set V)) (sameProf : Bool) (ell : ℕ) :
    let k := G.chromaticNumber.toNat
    PresburgerFormula.eval (coverParamFormula (#U) k (coverAdjMatrix G U) sameProf)
      (coverParamEnv G U ell) ↔
      if sameProf then villainy G ≤ ell else weakVillainy G ≤ ell := by
  intro k
  have hcol : G.Colorable k :=
    colorable_of_chromaticNumber_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card)
  let s := #U
  let e := U.equivFin.symm
  let eArr := coverArrayEquiv s k
  let penv : Fin (coverNumParams s) → ℤ := Fin.lastCases (ell : ℤ) fun tidx ↦
    (typeSize G U (liftCoverType U (coverTypeEquiv s tidx)) : ℤ)
  unfold coverParamEnv
  rw [eval_coverParamFormula_iff (#U) k (coverAdjMatrix G U) sameProf
    (fun τ ↦ (typeSize G U (liftCoverType U τ) : ℤ)) (ell : ℤ)]
  have hchar : (if sameProf then villainy G ≤ ell else weakVillainy G ≤ ell) ↔
      ∀ (y₀ : G.Coloring (Fin k)) (w : V → Fin k),
        profile w = profile y₀ →
        ∃ y' : G.Coloring (Fin k),
          (sameProf = true → profile y' = profile w) ∧ hammingDist w y' ≤ ell := by
    by_cases hV : IsEmpty V
    · have h0 : (if sameProf then villainy G ≤ ell else weakVillainy G ≤ ell) := by
        cases sameProf
        · simp [weakVillainy_eq_zero_of_isEmpty G hV]
        · simp [villainy_eq_zero_of_isEmpty G hV]
      simp only [h0, true_iff]
      intro y₀ w _
      have hw_eq : w = y₀ := funext fun v ↦ IsEmpty.elim hV v
      refine ⟨y₀, fun _ ↦ by rw [hw_eq], ?_⟩
      simp [hw_eq]
    · have : Nonempty V := not_isEmpty_iff.mp hV
      cases sameProf
      · simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, true_and,
          weakVillainy_eq_sup_of_chromaticNumber_toNat G rfl, Finset.sup_le_iff]
        constructor
        · intro h y₀ w hprof
          have hp : profile y₀ ∈ feasibleProfilesOf G k :=
            (mem_feasibleProfilesOf_iff G k _).mpr ⟨y₀, rfl⟩
          have hw : w ∈ wordClass G k (profile y₀) := (mem_wordClass_iff G k _ w).mpr hprof
          have hle := (Finset.le_sup hw).trans (h (profile y₀) hp)
          obtain ⟨y', hdist⟩ := exists_coloring_hammingDist_eq_minProperDist hcol w
          exact ⟨y', by linarith⟩
        · intro h p hp
          rw [paletteRadius_eq, Finset.sup_le_iff]
          intro w hw
          obtain ⟨y₀, rfl⟩ := (mem_feasibleProfilesOf_iff G k p).mp hp
          obtain ⟨y', hdist⟩ := h y₀ w ((mem_wordClass_iff G k _ w).mp hw)
          exact (minProperDist_le w y').trans hdist
      · simp only [↓reduceIte, forall_true_left,
          villainy_eq_sup_of_chromaticNumber_toNat G rfl, Finset.sup_le_iff]
        constructor
        · intro h y₀ w hprof
          have hp : profile y₀ ∈ feasibleProfilesOf G k :=
            (mem_feasibleProfilesOf_iff G k _).mpr ⟨y₀, rfl⟩
          have hw : w ∈ wordClass G k (profile y₀) := (mem_wordClass_iff G k _ w).mpr hprof
          have hle := (Finset.le_sup hw).trans (h (profile y₀) hp)
          obtain ⟨y', hy', hdist⟩ := exists_properClassOf_hammingDist_eq hp w
          exact ⟨y', ((mem_properClassOf_iff G k _ y').mp hy').trans hprof.symm, by linarith⟩
        · intro h p hp
          rw [repairRadiusOf_eq, Finset.sup_le_iff]
          intro w hw
          obtain ⟨y₀, rfl⟩ := (mem_feasibleProfilesOf_iff G k p).mp hp
          obtain ⟨y', hy', hdist⟩ := h y₀ w ((mem_wordClass_iff G k _ w).mp hw)
          have hy'_mem : y' ∈ properClassOf G k (profile y₀) :=
            (mem_properClassOf_iff G k _ y').mpr (hy'.trans ((mem_wordClass_iff G k _ w).mp hw))
          exact (minProperDistWithProfile_le w hy'_mem).trans hdist
  rw [hchar]
  constructor
  · intro hall y₀ w hprof
    let c : Fin s → Fin k := fun u ↦ y₀ (e u).1
    let a : Fin s → Fin k := fun u ↦ w (e u).1
    let x : Fin (coverNumArray s k) → ℤ := fun idx ↦
      let p := eArr idx; ((descriptionOf G U y₀).counts (liftCoverType U p.1) p.2 : ℤ)
    let z : Fin (coverNumArray s k) → ℤ := fun idx ↦
      let p := eArr idx; ((descriptionOf G U w).counts (liftCoverType U p.1) p.2 : ℤ)
    have hy₀_sp := word_to_array_spec hU (y₀ : V → Fin k)
    have hw_sp := word_to_array_spec hU w
    have hsrc : eval (coverSourceFeasFormula s k (coverAdjMatrix G U) c a)
        (Fin.append x (Fin.append z penv)) := by
      have hiff := eval_coverSourceFeasFormula_iff s k (coverAdjMatrix G U) c a x z
        (fun τ ↦ (typeSize G U (liftCoverType U τ) : ℤ)) (ell : ℤ)
      dsimp only at hiff
      rw [hiff]
      refine ⟨⟨hy₀_sp.1, hy₀_sp.2.1⟩, hy₀_sp.2.2.1.mpr fun _ _ hadj ↦ y₀.valid hadj,
        ⟨hw_sp.1, hw_sp.2.1⟩, fun i ↦ ?_⟩
      rw [hy₀_sp.2.2.2 i, hw_sp.2.2.2 i, hprof]
    obtain ⟨b, y, h, htgt⟩ := hall c a x z hsrc
    have htgt_iff := eval_coverTargetFormula_iff s k (coverAdjMatrix G U) sameProf a b h y x z
      (fun τ ↦ (typeSize G U (liftCoverType U τ) : ℤ)) (ell : ℤ)
    dsimp only at htgt_iff
    rw [htgt_iff] at htgt
    rcases htgt with ⟨⟨hy0, hysum⟩, ⟨hb_prop, hy_zero⟩, hb_prof, hh_bounds, hdist_le⟩
    obtain ⟨y_raw, hy_core, hy_cnt⟩ := array_to_word_exists G U b y hy0 hysum
    have hy_valid : ∀ u v : V, G.Adj u v → y_raw u ≠ y_raw v := by
      refine (word_to_array_spec hU y_raw).2.2.1.mp ⟨fun u v hadj ↦ ?_, fun τ i hmem ↦ ?_⟩
      · dsimp only
        rw [hy_core u, hy_core v]
        exact hb_prop u v hadj
      · have h1 : ((descriptionOf G U y_raw).counts (liftCoverType U τ) i : ℤ) =
            y (eArr.symm (τ, i)) := hy_cnt τ i
        simp only [hy_core] at hmem
        dsimp only
        rw [eArr.apply_symm_apply, h1]
        exact hy_zero τ i hmem
    let y₀' : G.Coloring (Fin k) := Coloring.mk y_raw fun {_ _} hadj ↦ hy_valid _ _ hadj
    obtain ⟨y', hy'_desc, hy'_dist⟩ := exists_realization_hammingDist_eq_descriptionDist G U
      (rfl : descriptionOf G U w = descriptionOf G U w)
      (rfl : descriptionOf G U y₀' = descriptionOf G U y₀')
    have hy'_valid : ∀ u v : V, G.Adj u v → y' u ≠ y' v := by
      obtain ⟨γ, hγ, rfl⟩ :=
        (descriptionOf_eq_iff_exists_typeAutomorphism G U y₀' y').mp hy'_desc.symm
      have hcompl_ind : G.IsIndepSet (U : Set V)ᶜ :=
        fun u hu v hv _ hadj ↦ (hU hadj).elim hu hv
      let hγ_iso := typeAutomorphisms.toGraphIso (Or.inl hcompl_ind) ⟨γ, hγ⟩
      intro u v hadj
      dsimp only [y₀']
      exact hy_valid (γ u) (γ v) (hγ_iso.map_rel_iff.mpr hadj)
    let y_sol : G.Coloring (Fin k) := Coloring.mk y' fun {_ _} hadj ↦ hy'_valid _ _ hadj
    have hy_sol_prof : ∀ i : Fin k, (profile (y_sol : V → Fin k) i : ℤ) =
        (#(univ.filter fun u : Fin s ↦ b u = i) : ℤ) +
          ∑ τ : Finset (Fin s), y (eArr.symm (τ, i)) := by
      intro i
      change (profile y' i : ℤ) = _
      have hsp := (word_to_array_spec hU y').2.2.2 i
      have hcore_eq : ∀ u : Fin s, y' (U.equivFin.symm u).1 = b u := fun u ↦ by
        have h1 := congrFun (congrArg WordDescription.core hy'_desc) (U.equivFin.symm u)
        exact h1.trans (hy_core u)
      have hcnt_eq : ∀ τ : Finset (Fin s),
          ((descriptionOf G U y').counts (liftCoverType U τ) i : ℤ) =
            y (eArr.symm (τ, i)) := fun τ ↦ by
        have h1 := congrFun (congrFun (congrArg WordDescription.counts hy'_desc)
          (liftCoverType U τ)) i
        exact (congrArg Nat.cast h1).trans (hy_cnt τ i)
      dsimp only at hsp
      simp only [Equiv.apply_symm_apply] at hsp
      rw [← hsp]
      simp only [hcore_eq, hcnt_eq]
      rfl
    refine ⟨y_sol, fun hsp ↦ ?_, ?_⟩
    · ext i
      apply Int.ofNat.inj
      change (profile (y_sol : V → Fin k) i : ℤ) = (profile w i : ℤ)
      have hw_p := hw_sp.2.2.2 i
      dsimp only [a, z, e, eArr] at hw_p
      simp only [Equiv.apply_symm_apply] at hw_p
      rw [hy_sol_prof i, hb_prof hsp i]
      dsimp only [a, z, e, eArr]
      simp only [Equiv.apply_symm_apply]
      rw [hw_p]
    · have hmin_bound : ∀ τ i, h (eArr.symm (τ, i)) ≤
          min (z (eArr.symm (τ, i))) (y (eArr.symm (τ, i))) := fun τ i ↦
        le_min (hh_bounds τ i).2.1 (hh_bounds τ i).2.2
      have hdist_eq := cover_descriptionDist_cast_eq G U w y_raw
      dsimp only at hdist_eq
      simp only [Equiv.apply_symm_apply, hy_core, hy_cnt] at hdist_eq
      have hsum_h_le : (∑ τ : Finset (Fin s), ∑ i : Fin k, h (eArr.symm (τ, i))) ≤
          ∑ τ : Finset (Fin s), ∑ i : Fin k,
            min (z (eArr.symm (τ, i))) (y (eArr.symm (τ, i))) :=
        Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun i _ ↦ hmin_bound τ i
      dsimp only [a, z, e, eArr] at hdist_le hsum_h_le
      simp only [Equiv.apply_symm_apply] at hdist_le hsum_h_le
      have hcast_dist : ((hammingDist w y_sol : ℕ) : ℤ) ≤ (ell : ℤ) := by
        change ((hammingDist w y' : ℕ) : ℤ) ≤ (ell : ℤ)
        rw [hy'_dist]
        change (descriptionDist G U (descriptionOf G U w) (descriptionOf G U y_raw) : ℤ) ≤ (ell : ℤ)
        rw [hdist_eq]
        linarith
      exact Int.ofNat_le.mp hcast_dist
  · intro hall c a x z hsrc
    have hsrc_iff := eval_coverSourceFeasFormula_iff s k (coverAdjMatrix G U) c a x z
      (fun τ ↦ (typeSize G U (liftCoverType U τ) : ℤ)) (ell : ℤ)
    dsimp only at hsrc_iff
    rw [hsrc_iff] at hsrc
    rcases hsrc with ⟨⟨hx0, hxsum⟩, ⟨hc_prop, hx_zero⟩, ⟨hz0, hzsum⟩, hca_prof⟩
    obtain ⟨y₀_raw, hy₀_core, hy₀_cnt⟩ := array_to_word_exists G U c x hx0 hxsum
    obtain ⟨w, hw_core, hw_cnt⟩ := array_to_word_exists G U a z hz0 hzsum
    have hy₀_valid : ∀ u v : V, G.Adj u v → y₀_raw u ≠ y₀_raw v := by
      refine (word_to_array_spec hU y₀_raw).2.2.1.mp ⟨fun u v hadj ↦ ?_, fun τ i hmem ↦ ?_⟩
      · dsimp only
        rw [hy₀_core u, hy₀_core v]
        exact hc_prop u v hadj
      · have h1 : ((descriptionOf G U y₀_raw).counts (liftCoverType U τ) i : ℤ) =
            x (eArr.symm (τ, i)) := hy₀_cnt τ i
        simp only [hy₀_core] at hmem
        dsimp only
        rw [eArr.apply_symm_apply, h1]
        exact hx_zero τ i hmem
    let y₀ : G.Coloring (Fin k) := Coloring.mk y₀_raw fun {_ _} hadj ↦ hy₀_valid _ _ hadj
    have hprof_eq : profile w = profile y₀ := by
      ext i
      apply Int.ofNat.inj
      change (profile w i : ℤ) = (profile y₀_raw i : ℤ)
      have hw_p := (word_to_array_spec hU w).2.2.2 i
      have hy₀_p := (word_to_array_spec hU y₀_raw).2.2.2 i
      dsimp only at hw_p hy₀_p
      simp only [Equiv.apply_symm_apply] at hw_p hy₀_p
      rw [← hw_p, ← hy₀_p]
      simp only [hw_core, hy₀_core, hw_cnt, hy₀_cnt]
      exact (hca_prof i).symm
    obtain ⟨y', hy'_prof, hy'_dist⟩ := hall y₀ w hprof_eq
    let b : Fin s → Fin k := fun u ↦ y' (e u).1
    let y : Fin (coverNumArray s k) → ℤ := fun idx ↦
      let p := eArr idx; ((descriptionOf G U (y' : V → Fin k)).counts (liftCoverType U p.1) p.2 : ℤ)
    let h : Fin (coverNumArray s k) → ℤ := fun idx ↦ min (z idx) (y idx)
    have hy'_sp := word_to_array_spec hU (y' : V → Fin k)
    refine ⟨b, y, h, ?_⟩
    have htgt_iff := eval_coverTargetFormula_iff s k (coverAdjMatrix G U) sameProf a b h y x z
      (fun τ ↦ (typeSize G U (liftCoverType U τ) : ℤ)) (ell : ℤ)
    dsimp only at htgt_iff
    rw [htgt_iff]
    refine ⟨⟨hy'_sp.1, hy'_sp.2.1⟩, hy'_sp.2.2.1.mpr fun _ _ hadj ↦ y'.valid hadj,
      fun hsp i ↦ ?_,
      fun τ i ↦ ⟨le_min (hz0 τ i) (hy'_sp.1 τ i), min_le_left _ _, min_le_right _ _⟩, ?_⟩
    · have hy'_p := hy'_sp.2.2.2 i
      have hw_p := (word_to_array_spec hU w).2.2.2 i
      dsimp only [b, y, e, eArr] at hy'_p hw_p ⊢
      simp only [Equiv.apply_symm_apply] at hy'_p hw_p ⊢
      rw [hy'_p, congrArg Nat.cast (congrFun (hy'_prof hsp) i), ← hw_p]
      simp only [hw_core, hw_cnt]
      rfl
    · have hdist_le : (descriptionDist G U (descriptionOf G U w)
          (descriptionOf G U (y' : V → Fin k)) : ℤ) ≤ (ell : ℤ) :=
        Int.ofNat_le.mpr ((descriptionDist_le_hammingDist G U rfl rfl).trans hy'_dist)
      have hdist_eq := cover_descriptionDist_cast_eq G U w (y' : V → Fin k)
      dsimp only [b, y, h, e, eArr] at hdist_eq ⊢
      simp only [Equiv.apply_symm_apply] at hdist_eq ⊢
      simp only [hw_core, hw_cnt] at hdist_eq
      linarith

/-- FPT algorithm computing `villainy G` given a vertex cover `U`: computes `k = χ(G) ≤ #U + 1`,
runs `cooperQE` once on the parameterized Presburger formula (depending only on `#U`), and finds
the least `ℓ ∈ {0, ..., n}` satisfying the quantifier-free formula. -/
noncomputable def computeVillainyCover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  let k := computeChromaticNumberCover G U
  let qf := cooperQE (coverParamFormula (#U) k (coverAdjMatrix G U) true)
  ((List.range (Fintype.card V + 1)).find? fun ell ↦ evalQF qf (coverParamEnv G U ell)).getD
    (Fintype.card V)

/-- FPT algorithm computing `weakVillainy G` given a vertex cover `U`. -/
noncomputable def computeWeakVillainyCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  let k := computeChromaticNumberCover G U
  let qf := cooperQE (coverParamFormula (#U) k (coverAdjMatrix G U) false)
  ((List.range (Fintype.card V + 1)).find? fun ell ↦ evalQF qf (coverParamEnv G U ell)).getD
    (Fintype.card V)

private lemma find_least_threshold_eq {B n : ℕ} (hB_le : B ≤ n) (p : ℕ → Bool)
    (hp : ∀ ell : ℕ, p ell = true ↔ B ≤ ell) :
    ((List.range (n + 1)).find? p).getD n = B := by
  obtain ⟨j, _, hj_find, hpj, hj_min⟩ :=
    find_range_min_spec (n + 1) p ⟨B, by omega, (hp B).mpr le_rfl⟩
  rw [hj_find]
  dsimp
  have hBj : B ≤ j := (hp j).mp hpj
  have hjB : j ≤ B := by
    by_contra hgt; push Not at hgt
    have := hj_min B hgt
    rw [(hp B).mpr le_rfl] at this
    cases this
  omega

/-- **Proposition 5.5** (exactness): for any graph `G` and vertex cover `U`,
`computeVillainyCover G U = villainy G` and `computeWeakVillainyCover G U = weakVillainy G`. -/
theorem computeVillainyCover_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    (hU : G.IsVertexCover (U : Set V)) :
    computeVillainyCover G U = villainy G ∧ computeWeakVillainyCover G U = weakVillainy G := by
  have hk_eq : computeChromaticNumberCover G U = G.chromaticNumber.toNat :=
    computeChromaticNumberCover_eq hU
  refine ⟨?_, ?_⟩
  · dsimp [computeVillainyCover]
    rw [hk_eq]
    refine find_least_threshold_eq (villainy_le_card G) _ fun ell ↦ ?_
    have hiff := eval_coverParamFormula_iff_le hU true ell
    dsimp only at hiff
    rw [evalQF_eq_true_iff (cooperQE_isQuantifierFree _), eval_cooperQE, hiff]
    simp
  · dsimp [computeWeakVillainyCover]
    rw [hk_eq]
    refine find_least_threshold_eq (weakVillainy_le_card G) _ fun ell ↦ ?_
    have hiff := eval_coverParamFormula_iff_le hU false ell
    dsimp only at hiff
    rw [evalQF_eq_true_iff (cooperQE_isQuantifierFree _), eval_cooperQE, hiff]
    simp

/-- Syntactic size of a Presburger formula. -/
def formulaSize {n : ℕ} : PresburgerFormula n → ℕ
  | leAtom _ _ => 1
  | dvdAtom _ _ _ _ => 1
  | top => 1
  | bot => 1
  | PresburgerFormula.not φ => formulaSize φ + 1
  | PresburgerFormula.and φ ψ => formulaSize φ + formulaSize ψ + 1
  | PresburgerFormula.or φ ψ => formulaSize φ + formulaSize ψ + 1
  | existsVar φ => formulaSize φ + 1
  | forallVar φ => formulaSize φ + 1

/-- Enumerates all Boolean adjacency matrices `Fin s → Fin s → Bool`. -/
def allAdjMatrices (s : ℕ) : List (Fin s → Fin s → Bool) :=
  (allFinFuncs (s * s) 2).map fun f u v ↦ decide (f (finProdFinEquiv (u, v)) = 1)

lemma mem_allAdjMatrices {s : ℕ} (adj : Fin s → Fin s → Bool) :
    adj ∈ allAdjMatrices s := by
  dsimp [allAdjMatrices]
  refine List.mem_map.mpr ⟨fun idx ↦
    if adj (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 then 1 else 0,
    mem_allFinFuncs _, ?_⟩
  ext u v
  simp only [finProdFinEquiv.symm_apply_apply]
  cases adj u v <;> simp

private lemma le_foldl_of_increasing {α : Type*} (l : List α) (step : ℕ → α → ℕ)
    (hinc : ∀ (u : ℕ) (x : α), u ≤ step u x) :
    ∀ (init : ℕ), init ≤ l.foldl step init := by
  induction l with
  | nil => intro _; exact le_rfl
  | cons x t ih => intro init; exact le_trans (hinc init x) (ih _)

private lemma foldl_nat_mono {α : Type*} (l : List α) (step : ℕ → α → ℕ)
    (hmono : ∀ {a b : ℕ} (x : α), a ≤ b → step a x ≤ step b x) :
    ∀ {a b : ℕ}, a ≤ b → l.foldl step a ≤ l.foldl step b := by
  induction l with
  | nil => intro _ _ hab; exact hab
  | cons x t ih => intro _ _ hab; exact ih (hmono x hab)

private lemma le_foldl_max {α : Type*} (l : List α) (f : α → ℕ) :
    ∀ (init : ℕ) {x : α}, x ∈ l → f x ≤ l.foldl (fun acc y ↦ max acc (f y)) init := by
  induction l with
  | nil => intro _ _ hx; cases hx
  | cons a t ih =>
    intro init x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_trans (le_max_right init (f x))
        (le_foldl_of_increasing t _ (fun u y ↦ le_max_left u (f y)) _)
    · exact ih _ hxt

private lemma le_foldl_nested_max {α β : Type*} (L : List α) (M : List β) (g : α → β → ℕ) :
    ∀ (init : ℕ) {a : α} {b : β}, a ∈ L → b ∈ M →
      g a b ≤ L.foldl (fun acc x ↦ M.foldl (fun acc2 y ↦ max acc2 (g x y)) acc) init := by
  induction L with
  | nil => intro _ _ _ ha; cases ha
  | cons x t ih =>
    intro init a b ha hb
    simp only [List.foldl_cons]
    have hstep : init ≤ M.foldl (fun acc2 y ↦ max acc2 (g x y)) init :=
      le_foldl_of_increasing M _ (fun u y ↦ le_max_left u (g x y)) init
    have houter : ∀ {u v : ℕ}, u ≤ v →
        t.foldl (fun acc z ↦ M.foldl (fun acc2 y ↦ max acc2 (g z y)) acc) u ≤
        t.foldl (fun acc z ↦ M.foldl (fun acc2 y ↦ max acc2 (g z y)) acc) v :=
      foldl_nat_mono t (fun acc z ↦ M.foldl (fun acc2 y ↦ max acc2 (g z y)) acc) fun z hab ↦
        foldl_nat_mono M (fun acc2 y ↦ max acc2 (g z y))
          (fun y hcd ↦ max_le_max_right (g z y) hcd) hab
    rcases List.mem_cons.mp ha with rfl | hat
    · exact le_trans (le_foldl_max M (g a) init hb)
        (le_foldl_of_increasing t _
          (fun u z ↦ le_foldl_of_increasing M _ (fun w y ↦ le_max_left w (g z y)) u) _)
    · exact le_trans (ih init hat hb) (houter hstep)

/-- Explicit computable upper bound depending only on `s = #U` for the quantifier-free Presburger
formula size over all induced subgraphs on `Fin s` and `k ≤ s + 1`. -/
noncomputable def coverFptBound (s : ℕ) : ℕ :=
  let maxQfSize := (List.range (s + 2)).foldl (fun acc k ↦
    (allAdjMatrices s).foldl (fun acc2 adj ↦
      max acc2
        (max (formulaSize (cooperQE (coverParamFormula s k adj true)))
             (formulaSize (cooperQE (coverParamFormula s k adj false))))) acc) 1
  chromaticNumberCoverSteps s 1 + maxQfSize * (2 ^ s + 2) + 1

/-- **Proposition 5.5** (FPT running-time bound): the total work of
`computeVillainyCover` and `computeWeakVillainyCover` on an `n`-vertex graph with vertex cover
size `s = #U` is bounded by `g(s) * (n + 1) ^ 2` for a computable function `g` of `s` alone. -/
theorem coverAlgorithmSteps_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (sameProf : Bool) :
    let k := computeChromaticNumberCover G U
    let qf := cooperQE (coverParamFormula (#U) k (coverAdjMatrix G U) sameProf)
    chromaticNumberCoverSteps (#U) (Fintype.card V) +
      (Fintype.card V + 1) * (formulaSize qf * (coverNumParams (#U) + 1)) ≤
      coverFptBound (#U) * (Fintype.card V + 1) ^ 2 := by
  intro k qf
  have hk_lt : k < #U + 2 := by
    dsimp [k]
    rw [computeChromaticNumberCover_def]
    cases h : (List.range (#U + 2)).find? _ with
    | none => simp
    | some j =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some h)
      simp [this]
  let inner : ℕ → (Fin (#U) → Fin (#U) → Bool) → ℕ := fun k' adj ↦
    max (formulaSize (cooperQE (coverParamFormula (#U) k' adj true)))
        (formulaSize (cooperQE (coverParamFormula (#U) k' adj false)))
  let maxQfSize := (List.range (#U + 2)).foldl (fun acc k' ↦
    (allAdjMatrices (#U)).foldl (fun acc2 adj ↦ max acc2 (inner k' adj)) acc) 1
  have h12 : inner k (coverAdjMatrix G U) ≤ maxQfSize :=
    le_foldl_nested_max (List.range (#U + 2)) (allAdjMatrices (#U)) inner 1
      (List.mem_range.mpr hk_lt) (mem_allAdjMatrices _)
  have hqf_inner : formulaSize qf ≤ inner k (coverAdjMatrix G U) := by
    cases sameProf
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hqf_max : formulaSize qf ≤ maxQfSize := hqf_inner.trans h12
  have hchr : chromaticNumberCoverSteps (#U) (Fintype.card V) ≤
      chromaticNumberCoverSteps (#U) 1 * (Fintype.card V + 1) := by
    rw [chromaticNumberCoverSteps_def, chromaticNumberCoverSteps_def]
    let S := ((List.range (#U + 2)).map fun j ↦
      j ^ (#U) * ((#U + 1) ^ 2 + 2 ^ (#U) * (j * (#U) + 1) + 1) + 1).sum
    change (S + 1) * (Fintype.card V + 1) ≤ (S + 1) * (1 + 1) * (Fintype.card V + 1)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have hparam : coverNumParams (#U) + 1 ≤ 2 ^ (#U) + 2 := by
    rw [coverNumParams_def, Fintype.card_finset, Fintype.card_fin]
  have hbound_def : coverFptBound (#U) =
      chromaticNumberCoverSteps (#U) 1 + maxQfSize * (2 ^ (#U) + 2) + 1 := rfl
  have hn1_sq : Fintype.card V + 1 ≤ (Fintype.card V + 1) ^ 2 := by nlinarith
  have hstep1 : chromaticNumberCoverSteps (#U) (Fintype.card V) ≤
      chromaticNumberCoverSteps (#U) 1 * (Fintype.card V + 1) ^ 2 := by
    nlinarith [hchr, hn1_sq]
  have hprod_le : formulaSize qf * (coverNumParams (#U) + 1) ≤
      maxQfSize * (2 ^ (#U) + 2) := Nat.mul_le_mul hqf_max hparam
  have hstep2 : (Fintype.card V + 1) * (formulaSize qf * (coverNumParams (#U) + 1)) ≤
      maxQfSize * (2 ^ (#U) + 2) * (Fintype.card V + 1) ^ 2 := by
    calc (Fintype.card V + 1) * (formulaSize qf * (coverNumParams (#U) + 1))
        ≤ (Fintype.card V + 1) * (maxQfSize * (2 ^ (#U) + 2)) :=
          Nat.mul_le_mul_left _ hprod_le
      _ = maxQfSize * (2 ^ (#U) + 2) * (Fintype.card V + 1) := Nat.mul_comm _ _
      _ ≤ maxQfSize * (2 ^ (#U) + 2) * (Fintype.card V + 1) ^ 2 :=
          Nat.mul_le_mul_left _ hn1_sq
  have hpos_sq : 1 ≤ (Fintype.card V + 1) ^ 2 := by nlinarith
  calc chromaticNumberCoverSteps (#U) (Fintype.card V) +
        (Fintype.card V + 1) * (formulaSize qf * (coverNumParams (#U) + 1))
      ≤ (chromaticNumberCoverSteps (#U) 1 + maxQfSize * (2 ^ (#U) + 2)) *
          (Fintype.card V + 1) ^ 2 := by linarith
    _ ≤ coverFptBound (#U) * (Fintype.card V + 1) ^ 2 := by
        rw [hbound_def]
        nlinarith

end CoverAlgorithm

end Papers.arxiv_2610_13556
