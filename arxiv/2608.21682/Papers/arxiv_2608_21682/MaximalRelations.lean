module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.ExemptSimRel

/-!
# Maximal Regular Graph Relations and Negative Answer to Question 2

This module formalizes Section 5 (Question 2, Definitions 5–7, and Theorems 6, 7, 8, and 10) of
Daheng Ju, *A new kind of anti-foundation axioms* (`arXiv:2608.21682`), building on
`StarGraphs`, `MaximalConditions`, and `ExemptSimRel`:

1. **Question 2 and Minimality of $\cong^*$**: `Question2`, `Question2Sem`,
   `hasSetProperty_starIso`, and `isMin_starIso_hasSetProperty`.
2. **Definition 5 ($\sim_{\mathrm{M}}$) and Theorem 6**: `simMaxRel`, `simMaxRelB`, and
   `not_trans_simMaxRel` via $G_\varnothing$, $Q_1$, and $J_1$.
3. **Definition 6 ($\sim_{\mathrm{m}}$) and Theorem 7**: `simSmallRel`, `trans_simSmallRel`,
   `hasSetProperty_simSmallRel`, `simSmallRel_maximal`, and `simSmallRelB`.
4. **Definition 7 ($\sim_{\mathrm{m}_Q}$), Theorem 8, and Theorem 10**: `simSmallQRel`,
   `simSmallQRel_maximal`, `simSmallQRelB`, `not_question2`, and `not_question2Sem`.

## Main declarations

* `Papers.arxiv_2608_21682.Question2`, `Papers.arxiv_2608_21682.Question2Sem`,
  `Papers.arxiv_2608_21682.hasSetProperty_starIso`,
  `Papers.arxiv_2608_21682.isMin_starIso_hasSetProperty`
* `Papers.arxiv_2608_21682.simMaxRel`, `Papers.arxiv_2608_21682.not_trans_simMaxRel`,
  `Papers.arxiv_2608_21682.simMaxRelB`, `Papers.arxiv_2608_21682.UniformFODef.simMaxRel`
* `Papers.arxiv_2608_21682.simSmallRel`,
  `Papers.arxiv_2608_21682.isRegularGraphRel_simSmallRel`,
  `Papers.arxiv_2608_21682.hasSetProperty_simSmallRel`,
  `Papers.arxiv_2608_21682.simSmallRel_maximal`,
  `Papers.arxiv_2608_21682.simSmallRelB`, `Papers.arxiv_2608_21682.UniformFODef.simSmallRel`
* `Papers.arxiv_2608_21682.simSmallQRel`,
  `Papers.arxiv_2608_21682.hasSetProperty_simSmallQRel`,
  `Papers.arxiv_2608_21682.simSmallQRel_maximal`, `Papers.arxiv_2608_21682.simSmallQRelB`,
  `Papers.arxiv_2608_21682.not_question2`, `Papers.arxiv_2608_21682.not_question2Sem`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`): Section 5 (`406–512`, `561–572`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Question 2 and Minimality of $\cong^*$ -/

section Question2Section

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- **Question 2** (`main.tex:410-412`, first-order definable formulation): Does there exist a
maximum first-order definable regular graph relation having the set property? -/
def Question2 : Prop :=
  ∃ φ : Language.set.BoundedFormula Empty 2,
    IsRegularGraphRel hV (semGraphRel hV φ) ∧ HasSetProperty hV (semGraphRel hV φ) ∧
      ∀ ψ : Language.set.BoundedFormula Empty 2, IsRegularGraphRel hV (semGraphRel hV ψ) →
        HasSetProperty hV (semGraphRel hV ψ) →
        ∀ g g' : V, semGraphRel hV ψ g g' → semGraphRel hV φ g g'

@[simp] theorem question2_iff : Question2 hV ↔
    ∃ φ : Language.set.BoundedFormula Empty 2,
      IsRegularGraphRel hV (semGraphRel hV φ) ∧ HasSetProperty hV (semGraphRel hV φ) ∧
        ∀ ψ : Language.set.BoundedFormula Empty 2, IsRegularGraphRel hV (semGraphRel hV ψ) →
          HasSetProperty hV (semGraphRel hV ψ) →
          ∀ g g' : V, semGraphRel hV ψ g g' → semGraphRel hV φ g g' := Iff.rfl

/-- **Question 2** (`main.tex:410-412`, semantic formulation over arbitrary binary relations
`V → V → Prop`). -/
def Question2Sem : Prop :=
  ∃ sim : V → V → Prop, IsRegularGraphRel hV sim ∧ HasSetProperty hV sim ∧
    ∀ sim' : V → V → Prop, IsRegularGraphRel hV sim' → HasSetProperty hV sim' →
      ∀ g g' : V, sim' g g' → sim g g'

@[simp] theorem question2Sem_iff : Question2Sem hV ↔
    ∃ sim : V → V → Prop, IsRegularGraphRel hV sim ∧ HasSetProperty hV sim ∧
      ∀ sim' : V → V → Prop, IsRegularGraphRel hV sim' → HasSetProperty hV sim' →
        ∀ g g' : V, sim' g g' → sim g g' := Iff.rfl

/-- $\cong^*$ (`starIso hV`) has the set property (`main.tex:414`). -/
theorem hasSetProperty_starIso : HasSetProperty hV (starIso hV) :=
  hasSetProperty_of_isBisimGraphRel hV ((UniformFODef.starIso (n := 2) 0 1).foDefOn V hV)
    (isRegularGraphRel_starIso hV) (isBisimGraphRel_starIso hV)

/-- $\cong^*$ (`starIso hV`) is the minimum regular graph relation having the set property
(`main.tex:414`). -/
theorem isMin_starIso_hasSetProperty {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    (_hsp : HasSetProperty hV sim) {g g' : V} (h : starIso hV g g') : sim g g' :=
  starIso_le_of_isRegularGraphRel hV hreg h

end Question2Section

/-! ### 2. Definition 5 ($\sim_{\mathrm{M}}$) and Theorem 6 (`main.tex:427-454`) -/

section SimMaxSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- **Definition 5** (`main.tex:427-429`): $G \sim_{\mathrm{M}} G'$ holds iff `G, G'` are APGs
related by an internal regular graph relation `B` on `G[G] ∪ G'[G']` satisfying `(i)(ii)`. -/
def simMaxRel (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧
    ∃ b : V,
      IsRegularRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        RelSetPropCond1On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        RelSetPropCond2On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        kuratowskiPair hV g g' ∈ₛ b

@[simp] theorem simMaxRel_iff {g g' : V} : simMaxRel hV g g' ↔
    IsAPG hV g ∧ IsAPG hV g' ∧
      ∃ b : V,
        IsRegularRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          RelSetPropCond1On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          RelSetPropCond2On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          kuratowskiPair hV g g' ∈ₛ b := Iff.rfl

theorem simMaxRel_symm {g g' : V} (h : simMaxRel hV g g') : simMaxRel hV g' g := by
  obtain ⟨hg, hg', b, hreg, h1, h2, hmem⟩ := h
  refine ⟨hg', hg, b, ?_, ?_, ?_, hreg.2.1.symm hmem⟩ <;> rwa [unionSet_comm hV]

private lemma isRegularRelOn_cartProd_of_all_isAPG {s : V} (hs : ∀ g : V, g ∈ₛ s → IsAPG hV g) :
    IsRegularRelOn hV (cartProd hV s s) s := by
  have hrel : IsRelOn hV (cartProd hV s s) s :=
    (isRelOn_iff hV).mpr fun p hp ↦ (setMem_cartProd_iff hV).mp hp
  exact ⟨hs, (isEquivOnRel_iff hV).mpr
    ⟨(isReflOnRel_iff hV).mpr ⟨hrel, fun x hx ↦ (setMem_cartProd_iff hV).mpr ⟨x, x, hx, hx, rfl⟩⟩,
     (isSymmOnRel_iff hV).mpr ⟨hrel, fun x y hx hy _ ↦
       (setMem_cartProd_iff hV).mpr ⟨y, x, hy, hx, rfl⟩⟩,
     (isTransOnRel_iff hV).mpr ⟨hrel, fun x y z hx _ hz _ _ ↦
       (setMem_cartProd_iff hV).mpr ⟨x, z, hx, hz, rfl⟩⟩⟩,
    fun x y hx hy _ ↦ (setMem_cartProd_iff hV).mpr ⟨x, y, hx, hy, rfl⟩,
    fun x y hx hy _ ↦ (setMem_cartProd_iff hV).mpr ⟨x, y, hx, hy, rfl⟩⟩

private lemma not_isRelSimExtOn_cartProd_descSubgraph_j1Graph {s a : V}
    (ha : a ∈ₛ graphVert hV (j1Graph hV))
    (hj0 : descSubgraph hV (j1Graph hV) (natEmbed hV 0) ∈ₛ s)
    (hj1 : descSubgraph hV (j1Graph hV) (natEmbed hV 1) ∈ₛ s) :
    ¬ IsRelSimExtOn hV (cartProd hV s s) (descSubgraph hV (j1Graph hV) a) := by
  intro hext
  have h0 : natEmbed hV 0 ∈ₛ graphVert hV (descSubgraph hV (j1Graph hV) a) := by
    rw [graphVert_descSubgraph_j1Graph hV ha]; exact (natEmbed_mem_iff_lt hV).mpr (by decide)
  have h1 : natEmbed hV 1 ∈ₛ graphVert hV (descSubgraph hV (j1Graph hV) a) := by
    rw [graphVert_descSubgraph_j1Graph hV ha]; exact (natEmbed_mem_iff_lt hV).mpr (by decide)
  have hmem : kuratowskiPair hV (descSubgraph hV (descSubgraph hV (j1Graph hV) a) (natEmbed hV 0))
      (descSubgraph hV (descSubgraph hV (j1Graph hV) a) (natEmbed hV 1)) ∈ₛ cartProd hV s s := by
    rw [descSubgraph_descSubgraph hV (isAPG_j1Graph hV).isDirectedGraph ha h0,
      descSubgraph_descSubgraph hV (isAPG_j1Graph hV).isDirectedGraph ha h1]
    exact (setMem_cartProd_iff hV).mpr ⟨_, _, hj0, hj1, rfl⟩
  exact (by decide : 0 ≠ 1) (natEmbed_injective hV (hext.2 _ _ h0 h1 hmem))

/-- Internal witness showing that `s × s` on `q[q] ∪ J₁[J₁]` is a regular relation satisfying
`(i_q^+)(ii)` for any singleton-vertex APG `q`. -/
theorem cartProd_j1Graph_witness {q : V} (hq : IsAPG hV q)
    (hq_vert : graphVert hV q = singletonSet hV (graphPoint hV q)) :
    let s := unionSet hV (descSubgraphSet hV q) (descSubgraphSet hV (j1Graph hV))
    IsRegularRelOn hV (cartProd hV s s) s ∧ RelCondIQPlusOn hV q (cartProd hV s s) s ∧
      RelSetPropCond2On hV (cartProd hV s s) s ∧
      kuratowskiPair hV q (j1Graph hV) ∈ₛ cartProd hV s s := by
  intro s
  have hds_q : descSubgraphSet hV q = singletonSet hV q := ext_of_model hV fun _ ↦ by
    rw [setMem_descSubgraphSet_iff, setMem_singletonSet_iff, hq_vert]
    exact ⟨fun ⟨a, ha, hx⟩ ↦ by rw [setMem_singletonSet_iff] at ha; rw [hx, ha,
        descSubgraph_point hV hq],
      fun hx ↦ ⟨graphPoint hV q, (setMem_singletonSet_iff hV).mpr rfl,
        hx ▸ (descSubgraph_point hV hq).symm⟩⟩
  have hs_closed := (isDescClosedAPGSet_iff hV).mp
    (isDescClosedAPGSet_union_descSubgraphSet hV hq (isAPG_j1Graph hV))
  have hj_s : ∀ i : ℕ, i < 2 → descSubgraph hV (j1Graph hV) (natEmbed hV i) ∈ₛ s := fun i hi ↦
    (setMem_unionSet_iff hV).mpr (Or.inr ((setMem_descSubgraphSet_iff hV).mpr
      ⟨_, by rw [graphVert_j1Graph]; exact (natEmbed_mem_iff_lt hV).mpr hi, rfl⟩))
  have hcond_pt : ∀ x : V, x ∈ₛ s → IsGraphIso hV x q ∨ ¬ IsRelSimExtOn hV (cartProd hV s s) x :=
    fun x hx ↦ ((setMem_unionSet_iff hV).mp hx).elim
      (fun hx_q ↦ Or.inl ((by rwa [hds_q, setMem_singletonSet_iff] at hx_q : x = q).symm ▸
        isGraphIso_refl hV hq))
      (fun hx_j ↦ let ⟨_, ha, heq⟩ := (setMem_descSubgraphSet_iff hV).mp hx_j
        Or.inr (heq ▸ not_isRelSimExtOn_cartProd_descSubgraph_j1Graph hV ha
          (hj_s 0 (by decide)) (hj_s 1 (by decide))))
  refine ⟨isRegularRelOn_cartProd_of_all_isAPG hV (fun x hx ↦ (hs_closed x hx).1),
    (relCondIQPlusOn_iff hV).mpr fun x y hx hy _ _ _ _ ↦ ⟨hcond_pt x hx, hcond_pt y hy⟩,
    (relSetPropCond2On_iff hV).mpr fun x a hx hpp ha hane _ _ ↦ ?_,
    (setMem_cartProd_iff hV).mpr ⟨q, j1Graph hV,
      (setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hq)),
      (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV (isAPG_j1Graph hV))),
      rfl⟩⟩
  rcases (setMem_unionSet_iff hV).mp hx with hx_q | hx_j
  · rw [hds_q, setMem_singletonSet_iff] at hx_q
    rw [hx_q, hq_vert, setMem_singletonSet_iff] at ha
    exact (hane (ha.trans (hx_q ▸ rfl))).elim
  · obtain ⟨_, hc, rfl⟩ := (setMem_descSubgraphSet_iff hV).mp hx_j
    exact (not_hasParentlessPoint_descSubgraph_j1Graph hV hc hpp).elim

theorem simMaxRel_gEmpty_j1Graph : simMaxRel hV (gEmpty hV) (j1Graph hV) := by
  have hw := cartProd_j1Graph_witness hV (isAPG_gEmpty hV)
    (by rw [graphVert_gEmpty, graphPoint_gEmpty])
  exact ⟨isAPG_gEmpty hV, isAPG_j1Graph hV, _, hw.1, relSetPropCond1On_of_relCondIQPlusOn hV
    (isDescClosedAPGSet_union_descSubgraphSet hV (isAPG_gEmpty hV) (isAPG_j1Graph hV))
    hw.1 hw.2.1, hw.2.2.1, hw.2.2.2⟩

theorem simMaxRel_qNat_one_j1Graph : simMaxRel hV (qNat hV 1) (j1Graph hV) := by
  have hw := cartProd_j1Graph_witness hV (isAPG_qNat hV (le_refl 1))
    (by rw [graphVert_qNat_one, graphPoint_qNat])
  exact ⟨isAPG_qNat hV (le_refl 1), isAPG_j1Graph hV, _, hw.1, relSetPropCond1On_of_relCondIQPlusOn
    hV (isDescClosedAPGSet_union_descSubgraphSet hV (isAPG_qNat hV (le_refl 1))
      (isAPG_j1Graph hV)) hw.1 hw.2.1, hw.2.2.1, hw.2.2.2⟩

theorem not_simMaxRel_gEmpty_qNat_one : ¬ simMaxRel hV (gEmpty hV) (qNat hV 1) := by
  rintro ⟨_, _, b, _, h1, _, hmem⟩
  exact ((relSetPropCond1On_iff hV).mp h1 _ _
    ((setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV (isAPG_gEmpty hV))))
    ((setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV
      (isAPG_qNat hV (le_refl 1)))))
    (not_isGraphIso_gEmpty_qNat hV (le_refl 1)) hmem).elim
    (· (isRelSimExtOn_of_vert_singleton hV (isAPG_gEmpty hV)
        (by rw [graphVert_gEmpty, graphPoint_gEmpty])))
    (· (isRelSimExtOn_of_vert_singleton hV (isAPG_qNat hV (le_refl 1))
        (by rw [graphVert_qNat_one, graphPoint_qNat])))

/-- **Theorem 6** (`main.tex:433-454`): $\sim_{\mathrm{M}}$ is not transitive. -/
theorem not_trans_simMaxRel :
    ¬ (∀ g₁ g₂ g₃ : V, simMaxRel hV g₁ g₂ → simMaxRel hV g₂ g₃ → simMaxRel hV g₁ g₃) :=
  fun htrans ↦ not_simMaxRel_gEmpty_qNat_one hV
    (htrans _ _ _ (simMaxRel_gEmpty_j1Graph hV) (simMaxRel_symm hV (simMaxRel_qNat_one_j1Graph hV)))

end SimMaxSection

section SimMaxFormula

/-- Syntactic `Language.set.BoundedFormula` asserting `simMaxRel hV (xs g) (xs g')`. -/
def simMaxRelB {n : ℕ} (g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  relExistB g g' (relSetPropCond1OnB (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc)

@[simp] theorem realize_simMaxRelB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (simMaxRelB g g').Realize v xs ↔ simMaxRel hV (xs g) (xs g') :=
  (realize_relExistB hV g g' (relSetPropCond1OnB (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc)
    (fun _ b s ↦ RelSetPropCond1On hV b s) (fun _ _ _ _ _ _ ↦ by
      simp only [realize_relSetPropCond1OnB hV, Fin.snoc_last, Fin.snoc_castSucc]) v xs).trans
    (simMaxRel_iff hV).symm

theorem UniformFODef.simMaxRel {n : ℕ} (g g' : Fin n) :
    FirstOrder.Language.UniformFODef
      (fun V _ hV (xs : Fin n → V) ↦ simMaxRel hV (xs g) (xs g')) :=
  (FirstOrder.Language.UniformFODef.of_formula (simMaxRelB g g')).congr
    fun _ _ hV _ ↦ realize_simMaxRelB hV g g' _ _

end SimMaxFormula

/-! ### 3. Definition 6 ($\sim_{\mathrm{m}}$) and Theorem 7 (`main.tex:458-491`) -/

section SimSmallSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- **Definition 6** (`main.tex:458-460`): $G \sim_{\mathrm{m}} G'$ holds iff `G, G'` are APGs
related by an internal regular graph relation `B` on `G[G] ∪ G'[G']` satisfying `(i^+)(ii)`. -/
def simSmallRel (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧
    ∃ b : V,
      IsRegularRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        RelCondIPlusOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        RelSetPropCond2On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        kuratowskiPair hV g g' ∈ₛ b

@[simp] theorem simSmallRel_iff {g g' : V} : simSmallRel hV g g' ↔
    IsAPG hV g ∧ IsAPG hV g' ∧
      ∃ b : V,
        IsRegularRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          RelCondIPlusOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          RelSetPropCond2On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          kuratowskiPair hV g g' ∈ₛ b := Iff.rfl

private lemma simSmallRel_eq_simExRel : simSmallRel hV = simExRel hV (fun _ ↦ False) :=
  funext fun _ ↦ funext fun _ ↦ propext (by
    simp only [simSmallRel_iff, simExRel_iff, relCondExPlusOn_iff, relCondIPlusOn_iff, false_or])

theorem trans_simSmallRel {g₁ g₂ g₃ : V} (h₁₂ : simSmallRel hV g₁ g₂)
    (h₂₃ : simSmallRel hV g₂ g₃) : simSmallRel hV g₁ g₃ := by
  rw [simSmallRel_eq_simExRel hV] at h₁₂ h₂₃ ⊢
  exact trans_simExRel hV (fun _ h ↦ h) (fun _ ⟨h, _⟩ ↦ h) h₁₂ h₂₃

/-- **Theorem 7**: $\sim_{\mathrm{m}}$ is a regular graph relation. -/
theorem isRegularGraphRel_simSmallRel : IsRegularGraphRel hV (simSmallRel hV) := by
  rw [simSmallRel_eq_simExRel hV]
  exact isRegularGraphRel_simExRel hV (fun _ h ↦ h) (fun _ ⟨h, _⟩ ↦ h)

theorem condIPlus_simSmallRel : CondIPlus hV (simSmallRel hV) := by
  rw [condIPlus_iff]
  intro g g' hng hng' hni hsim
  rw [simSmallRel_eq_simExRel hV] at hsim ⊢
  have h := (condExPlus_iff hV).mp (condExPlus_simExRel hV (Ex := fun _ ↦ False))
    g g' hng hng' hni hsim
  exact ⟨h.1.resolve_left id, h.2.resolve_left id⟩

theorem setPropCond2_simSmallRel : SetPropCond2 hV (simSmallRel hV) := by
  rw [simSmallRel_eq_simExRel hV]
  exact setPropCond2_simExRel hV (fun _ h ↦ h) (fun _ ⟨h, _⟩ ↦ h)

/-- **Theorem 7**: $\sim_{\mathrm{m}}$ has the set property. -/
theorem hasSetProperty_simSmallRel : HasSetProperty hV (simSmallRel hV) := by
  rw [simSmallRel_eq_simExRel hV]
  exact hasSetProperty_simExRel hV (fun _ h ↦ h) (fun _ ⟨h, _⟩ ↦ h)

/-- **Theorem 7** (`main.tex:464-491`): $\sim_{\mathrm{m}}$ is the maximum definable regular graph
relation satisfying `(i^+)(ii)`. -/
theorem simSmallRel_maximal {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (hcond1 : CondIPlus hV sim) (hcond2 : SetPropCond2 hV sim)
    {g g' : V} (h : sim g g') : simSmallRel hV g g' := by
  rw [simSmallRel_eq_simExRel hV]
  exact simExRel_of_condExPlus hV hdef hreg
    ((condExPlus_iff hV).mpr fun g g' hng hng' hni hs ↦
      let ⟨h₁, h₂⟩ := (condIPlus_iff hV).mp hcond1 g g' hng hng' hni hs
      ⟨Or.inr h₁, Or.inr h₂⟩)
    hcond2 h

theorem simSmallRel_of_condIPlus {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (hcond1 : CondIPlus hV sim) {g g' : V} (h : sim g g') :
    simSmallRel hV g g' :=
  simSmallRel_maximal hV hdef hreg hcond1 (condII_of_condIPlus hV hreg hcond1) h

end SimSmallSection

section SimSmallFormula

/-- Syntactic `Language.set.BoundedFormula` asserting `simSmallRel hV (xs g) (xs g')`. -/
def simSmallRelB {n : ℕ} (g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  relExistB g g' (relCondIPlusOnB (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc)

@[simp] theorem realize_simSmallRelB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (simSmallRelB g g').Realize v xs ↔ simSmallRel hV (xs g) (xs g') :=
  (realize_relExistB hV g g' (relCondIPlusOnB (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc)
    (fun _ b s ↦ RelCondIPlusOn hV b s) (fun _ _ _ _ _ _ ↦ by
      simp only [realize_relCondIPlusOnB hV, Fin.snoc_last, Fin.snoc_castSucc]) v xs).trans
    (simSmallRel_iff hV).symm

theorem UniformFODef.simSmallRel {n : ℕ} (g g' : Fin n) :
    FirstOrder.Language.UniformFODef
      (fun V _ hV (xs : Fin n → V) ↦ simSmallRel hV (xs g) (xs g')) :=
  (FirstOrder.Language.UniformFODef.of_formula (simSmallRelB g g')).congr
    fun _ _ hV _ ↦ realize_simSmallRelB hV g g' _ _

end SimSmallFormula

/-! ### 4. Definition 7 ($\sim_{\mathrm{m}_Q}$), Theorem 8, and Theorem 10 -/

section SimSmallQSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- **Definition 7** (`main.tex:501-503`): $G \sim_{\mathrm{m}_Q} G'$ holds iff `G, G'` are APGs
related by an internal regular graph relation `B` on `G[G] ∪ G'[G']` satisfying `(i_Q^+)(ii)`. -/
def simSmallQRel (q g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧
    ∃ b : V,
      IsRegularRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        RelCondIQPlusOn hV q b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        RelSetPropCond2On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        kuratowskiPair hV g g' ∈ₛ b

@[simp] theorem simSmallQRel_iff {q g g' : V} : simSmallQRel hV q g g' ↔
    IsAPG hV g ∧ IsAPG hV g' ∧
      ∃ b : V,
        IsRegularRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          RelCondIQPlusOn hV q b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          RelSetPropCond2On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          kuratowskiPair hV g g' ∈ₛ b := Iff.rfl

private lemma simSmallQRel_eq_simExRel (q : V) :
    simSmallQRel hV q = simExRel hV (fun x ↦ IsGraphIso hV x q) :=
  funext fun _ ↦ funext fun _ ↦ propext (by
    simp only [simSmallQRel_iff, simExRel_iff, relCondExPlusOn_iff, relCondIQPlusOn_iff])

private lemma exIso_iso {q x y : V} (hxy : IsGraphIso hV x y) (hxq : IsGraphIso hV x q) :
    IsGraphIso hV y q := isGraphIso_trans hV (isGraphIso_symm hV hxy) hxq

private lemma exIso_ne {q x y : V} (hnxy : ¬ IsGraphIso hV x y) :
    ¬ (IsGraphIso hV x q ∧ IsGraphIso hV y q) := fun ⟨hxq, hyq⟩ ↦
  hnxy (isGraphIso_trans hV hxq (isGraphIso_symm hV hyq))

/-- **Theorem 8**: $\sim_{\mathrm{m}_Q}$ is a regular graph relation. -/
theorem isRegularGraphRel_simSmallQRel (q : V) :
    IsRegularGraphRel hV (simSmallQRel hV q) := by
  rw [simSmallQRel_eq_simExRel hV]
  exact isRegularGraphRel_simExRel hV (exIso_iso hV) (exIso_ne hV)

theorem condIQPlus_simSmallQRel (q : V) : CondIQPlus hV q (simSmallQRel hV q) := by
  rw [simSmallQRel_eq_simExRel hV, condIQPlus_iff]
  exact (condExPlus_iff hV).mp (condExPlus_simExRel hV)

theorem setPropCond2_simSmallQRel (q : V) : SetPropCond2 hV (simSmallQRel hV q) := by
  rw [simSmallQRel_eq_simExRel hV]
  exact setPropCond2_simExRel hV (exIso_iso hV) (exIso_ne hV)

/-- **Theorem 8**: $\sim_{\mathrm{m}_Q}$ has the set property. -/
theorem hasSetProperty_simSmallQRel (q : V) : HasSetProperty hV (simSmallQRel hV q) := by
  rw [simSmallQRel_eq_simExRel hV]
  exact hasSetProperty_simExRel hV (exIso_iso hV) (exIso_ne hV)

/-- **Theorem 8** (`main.tex:507-512`): $\sim_{\mathrm{m}_Q}$ is the maximum definable regular graph
relation satisfying `(i_Q^+)(ii)`. -/
theorem simSmallQRel_maximal {q : V} {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (hcond1 : CondIQPlus hV q sim)
    (hcond2 : SetPropCond2 hV sim) {g g' : V} (h : sim g g') : simSmallQRel hV q g g' := by
  rw [simSmallQRel_eq_simExRel hV]
  exact simExRel_of_condExPlus hV hdef hreg
    ((condExPlus_iff hV).mpr ((condIQPlus_iff hV).mp hcond1)) hcond2 h

end SimSmallQSection

section SimSmallQFormula

/-- Syntactic `Language.set.BoundedFormula` asserting `simSmallQRel hV q (xs g) (xs g')` when
`eqQ` uniquely defines `q`. -/
def simSmallQRelB (eqQ : Language.set.BoundedFormula Empty 1) {n : ℕ} (g g' : Fin n) :
    Language.set.BoundedFormula Empty n :=
  BoundedFormula.letExistsB (BoundedFormula.plug1 eqQ (Fin.last n))
    (relExistB g.castSucc g'.castSucc
      (relCondIQPlusOnB (Fin.last n).castSucc.castSucc.castSucc.castSucc
        (Fin.last (n + 4)) (Fin.last (n + 3)).castSucc))

@[simp] theorem realize_simSmallQRelB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (eqQ : Language.set.BoundedFormula Empty 1) (q : V)
    (hq : ∀ x : V, eqQ.Realize Empty.elim ![x] ↔ x = q) {n : ℕ} (g g' : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (simSmallQRelB eqQ g g').Realize v xs ↔ simSmallQRel hV q (xs g) (xs g') := by
  have hv : v = Empty.elim := Subsingleton.elim _ _; subst hv
  simp only [simSmallQRelB, BoundedFormula.realize_letExistsB, BoundedFormula.realize_plug1,
    Fin.snoc_last]
  have hre := fun x : V ↦ realize_relExistB hV g.castSucc g'.castSucc
    (relCondIQPlusOnB (Fin.last n).castSucc.castSucc.castSucc.castSucc
      (Fin.last (n + 4)) (Fin.last (n + 3)).castSucc)
    (fun xs' b s ↦ RelCondIQPlusOn hV (xs' (Fin.last n)) b s)
    (fun xs' sg sg' s b _ ↦ by
      simp only [realize_relCondIQPlusOnB hV, Fin.snoc_last, Fin.snoc_castSucc])
    Empty.elim (Fin.snoc xs x)
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hre
  exact ⟨fun ⟨x, hx, hr⟩ ↦ by
      rw [hq x] at hx; subst hx; exact (simSmallQRel_iff hV).mpr ((hre x).mp hr),
    fun h ↦ ⟨q, (hq q).mpr rfl, (hre q).mpr ((simSmallQRel_iff hV).mp h)⟩⟩

theorem UniformFODef.simSmallQRel_gEmpty {n : ℕ} (g g' : Fin n) :
    FirstOrder.Language.UniformFODef
      (fun V _ hV (xs : Fin n → V) ↦ simSmallQRel hV (gEmpty hV) (xs g) (xs g')) :=
  (FirstOrder.Language.UniformFODef.of_formula (simSmallQRelB (eqGEmptyB 0) g g')).congr
    fun _ _ hV _ ↦ realize_simSmallQRelB hV (eqGEmptyB 0) _
      (fun x ↦ (realize_eqGEmptyB hV (0 : Fin 1) Empty.elim ![x]).trans Iff.rfl) g g' _ _

theorem UniformFODef.simSmallQRel_qNat_one {n : ℕ} (g g' : Fin n) :
    FirstOrder.Language.UniformFODef
      (fun V _ hV (xs : Fin n → V) ↦ simSmallQRel hV (qNat hV 1) (xs g) (xs g')) :=
  (FirstOrder.Language.UniformFODef.of_formula (simSmallQRelB (eqQNatB 1 0) g g')).congr
    fun _ _ hV _ ↦ realize_simSmallQRelB hV (eqQNatB 1 0) _
      (fun x ↦ (realize_eqQNatB hV 1 (0 : Fin 1) Empty.elim ![x]).trans Iff.rfl) g g' _ _

end SimSmallQFormula

section Theorem10Section

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

theorem simSmallQRel_gEmpty_j1Graph : simSmallQRel hV (gEmpty hV) (gEmpty hV) (j1Graph hV) :=
  let hw := cartProd_j1Graph_witness hV (isAPG_gEmpty hV)
    (by rw [graphVert_gEmpty, graphPoint_gEmpty])
  ⟨isAPG_gEmpty hV, isAPG_j1Graph hV, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

theorem simSmallQRel_qNat_one_j1Graph : simSmallQRel hV (qNat hV 1) (qNat hV 1) (j1Graph hV) :=
  let hw := cartProd_j1Graph_witness hV (isAPG_qNat hV (le_refl 1))
    (by rw [graphVert_qNat_one, graphPoint_qNat])
  ⟨isAPG_qNat hV (le_refl 1), isAPG_j1Graph hV, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- **Theorem 10** (`main.tex:563-572`, first-order definable formulation): there does not exist
a maximum first-order definable regular graph relation having the set property. -/
theorem not_question2 : ¬ Question2 hV := by
  rintro ⟨φ, hreg, hsp, hmax⟩
  let ψ₁ := simSmallQRelB (eqGEmptyB (0 : Fin 1)) (0 : Fin 2) 1
  let ψ₂ := simSmallQRelB (eqQNatB 1 (0 : Fin 1)) (0 : Fin 2) 1
  have h₁ : semGraphRel hV ψ₁ = simSmallQRel hV (gEmpty hV) :=
    funext fun x ↦ funext fun y ↦ propext <|
      (semGraphRel_iff hV _).trans <|
        realize_simSmallQRelB hV (eqGEmptyB 0) (gEmpty hV)
          (fun z ↦ (realize_eqGEmptyB hV (0 : Fin 1) Empty.elim ![z]).trans Iff.rfl)
          (0 : Fin 2) 1 Empty.elim ![x, y]
  have h₂ : semGraphRel hV ψ₂ = simSmallQRel hV (qNat hV 1) :=
    funext fun x ↦ funext fun y ↦ propext <|
      (semGraphRel_iff hV _).trans <|
        realize_simSmallQRelB hV (eqQNatB 1 0) (qNat hV 1)
          (fun z ↦ (realize_eqQNatB hV 1 (0 : Fin 1) Empty.elim ![z]).trans Iff.rfl)
          (0 : Fin 2) 1 Empty.elim ![x, y]
  have hg_j := hmax ψ₁ (h₁ ▸ isRegularGraphRel_simSmallQRel hV _)
    (h₁ ▸ hasSetProperty_simSmallQRel hV _) _ _
    (h₁ ▸ simSmallQRel_gEmpty_j1Graph hV)
  have hq_j := hmax ψ₂ (h₂ ▸ isRegularGraphRel_simSmallQRel hV _)
    (h₂ ▸ hasSetProperty_simSmallQRel hV _) _ _
    (h₂ ▸ simSmallQRel_qNat_one_j1Graph hV)
  exact (setPropCond1_iff hV).mp ((hasSetProperty_iff_condIII hV hreg).mp hsp).1 _ _
    (isGraphSimExt_of_vert_singleton hV (isAPG_gEmpty hV)
      (by rw [graphVert_gEmpty, graphPoint_gEmpty]))
    (isGraphSimExt_of_vert_singleton hV (isAPG_qNat hV (le_refl 1))
      (by rw [graphVert_qNat_one, graphPoint_qNat]))
    (not_isGraphIso_gEmpty_qNat hV (le_refl 1)) (hreg.trans hg_j (hreg.symm hq_j))

/-- **Theorem 10** (`main.tex:563-572`, semantic formulation): there does not exist a maximum
regular graph relation having the set property. -/
theorem not_question2Sem : ¬ Question2Sem hV := by
  rintro ⟨sim, hreg, hsp, hmax⟩
  have hg_j := hmax _ (isRegularGraphRel_simSmallQRel hV (gEmpty hV))
    (hasSetProperty_simSmallQRel hV (gEmpty hV)) _ _ (simSmallQRel_gEmpty_j1Graph hV)
  have hq_j := hmax _ (isRegularGraphRel_simSmallQRel hV (qNat hV 1))
    (hasSetProperty_simSmallQRel hV (qNat hV 1)) _ _ (simSmallQRel_qNat_one_j1Graph hV)
  exact (setPropCond1_iff hV).mp ((hasSetProperty_iff_condIII hV hreg).mp hsp).1 _ _
    (isGraphSimExt_of_vert_singleton hV (isAPG_gEmpty hV)
      (by rw [graphVert_gEmpty, graphPoint_gEmpty]))
    (isGraphSimExt_of_vert_singleton hV (isAPG_qNat hV (le_refl 1))
      (by rw [graphVert_qNat_one, graphPoint_qNat]))
    (not_isGraphIso_gEmpty_qNat hV (le_refl 1)) (hreg.trans hg_j (hreg.symm hq_j))

end Theorem10Section

end Papers.arxiv_2608_21682
