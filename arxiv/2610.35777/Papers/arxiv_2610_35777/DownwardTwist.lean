/-
Formalization of "P-stable degree sequence regions for bipartite and directed graphs"
by Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Source: https://arxiv.org/abs/2610.35777
Copyright (c) 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Modifications: adapted and formalized in Lean 4 (AI-generated formalization).
This formalization is provided without warranties of any kind, and no endorsement
by the original authors or copyright holders is implied.
-/

module

public import Papers.arxiv_2610_35777.AlternatingTrails
public import Papers.arxiv_2610_35777.LegCharacterization

/-!
# Downward-Twist Construction and Short Witness Paths (`\label{tm:main-tree}`)

Proof of the short-witness-path theorem from Section 4 of
`paper2-arXiv.tex`: if an `F`-free bipartite realization `G` of a
unit-perturbed bidegree `(C + e_{u_p}, D + e_{w_q})` for `(C, D)` in a basic region has no
edge-abundant alternating path of length at most `9` from `u_p` to `w_q`, then repeated admissible
downward twists produce a terminal `F`-free bipartite graph `G_L` with a bipartite blocking
configuration whose unperturbed bidegree `(C_L, D_L)` stays in the basic region, certifying that
the region is not fully `F`-free graphic.

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:
- `leftNeighbors`, `rightNeighbors`, `neighborFinsetU`, `neighborFinsetW`, `antiNeighborsU`,
  `antiNeighborsW`, `hingeFlipRight`
- `layerXU1`, `layerXW1`, `layerYU1`, `layerYW1`, `layerXU2`, `layerXW2`, `layerXU12`, `layerXW12`,
  `layerSU`, `layerSW`, `layerYU2`, `layerYW2`, `layerZU`, `layerZW`
- `claim1_not_adj_YU1_YW1`, `claim1_not_adj_YU1_SW`, `claim1_not_adj_SU_YW1`,
  `claim2_adj_XU12_XW12`, `claim2_adj_XU1_SW`, `claim2_adj_SU_XW1`, `claim3_not_adj_YU2_YW2`,
  `claim3_adj_ZU_XW12`, `claim3_adj_XU12_ZW`
- `IsAdmissibleTwistLeft`, `IsAdmissibleTwistRight`, `HasAdmissibleTwist`, `TwistPreserved`,
  `exists_terminal_downwardTwist`, `unperturbLeft`, `unperturbRight`,
  `claim4_unperturbed_mem_basicRegion`
- `layerXU3`, `layerXW3`, `layerRU`, `layerRW`, `finalBlockingConfig`,
  `hasBipartiteBlocking_of_terminal_downwardTwist`,
  `not_isFullyFFreeGraphicOn_basicRegion_of_no_witnessPath9`,
  `exists_witnessPath9_of_isFullyFFreeGraphicOn_basicRegion`,
  `not_isFullyFFreeGraphicOn_basicFFreeRegion_of_no_witnessPath9`,
  `exists_witnessPath9_of_isFullyFFreeGraphicOn_basicFFreeRegion`,
  `not_isFullyBipartiteGraphic_basicBipartiteRegion_of_no_witnessPath9`,
  `exists_witnessPath9_of_isFullyBipartiteGraphic_basicBipartiteRegion`

## Source correspondence

- `paper2-arXiv.tex`, `\label{sec:forbid}`:
  - `\Gamma_G(A)` and `\mathrm{Nec}_G(A)` (`L725-731`): `leftNeighbors`, `rightNeighbors`,
    `neighborFinsetU`, `neighborFinsetW`, `antiNeighborsU`, `antiNeighborsW`.
  - Layers (`L934-967`, `\label{fig:bipartite-layers}`) and `\label{claim1}`--`\label{claim3}`
    (`L1097-1198`): `layerXU1`--`layerZW`, `claim1_*`, `claim2_*`, `claim3_*`.
  - Downward twists, `\label{claim:twist-preservation}`, and `\label{claim4}` (`L1205-1415`):
    `hingeFlipRight`, `IsAdmissibleTwistLeft`, `IsAdmissibleTwistRight`, `TwistPreserved`,
    `exists_terminal_downwardTwist`, `claim4_unperturbed_mem_basicRegion`.
  - Final split and `\label{tm:main-tree}` (`L710-721`, `L1417-1684`): `layerXU3`--`layerRW`,
    `finalBlockingConfig`, `exists_witnessPath9_of_isFullyFFreeGraphicOn_basicFFreeRegion`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph

/-! ### 1. Neighborhoods, Anti-Neighborhoods, and Right Hinge-Flip -/

/-- Left-class neighborhood `Γ_G(w)` in `U` of a right-class vertex `w: W`. -/
noncomputable def leftNeighbors {U W : Type*} [Fintype U] (G : SimpleGraph (U ⊕ W))
    (w : W) : Finset U := by classical exact univ.filter fun u ↦ G.Adj (.inl u) (.inr w)
/-- Right-class neighborhood `Γ_G(u)` in `W` of a left-class vertex `u: U`. -/
noncomputable def rightNeighbors {U W : Type*} [Fintype W] (G : SimpleGraph (U ⊕ W))
    (u : U) : Finset W := by classical exact univ.filter fun w ↦ G.Adj (.inl u) (.inr w)
/-- Left-class neighborhood `Γ_G(SW)` in `U` of a right-class subset `SW: Finset W`. -/
noncomputable def neighborFinsetU {U W : Type*} [Fintype U] (G : SimpleGraph (U ⊕ W))
    (SW : Finset W) : Finset U := by
  classical exact univ.filter fun u ↦ ∃ w ∈ SW, G.Adj (.inl u) (.inr w)
/-- Right-class neighborhood `Γ_G(SU)` in `W` of a left-class subset `SU: Finset U`. -/
noncomputable def neighborFinsetW {U W : Type*} [Fintype W] (G : SimpleGraph (U ⊕ W))
    (SU : Finset U) : Finset W := by
  classical exact univ.filter fun w ↦ ∃ u ∈ SU, G.Adj (.inl u) (.inr w)
/-- Left-class anti-neighborhood `Nec_G(SW)` in `U` through non-edges of `(G, F)`. -/
noncomputable def antiNeighborsU {U W : Type*} [Fintype U] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (SW : Finset W) : Finset U := by
  classical exact univ.filter fun u ↦ ∃ w ∈ SW, IsNonEdge G F u w
/-- Right-class anti-neighborhood `Nec_G(SU)` in `W` through non-edges of `(G, F)`. -/
noncomputable def antiNeighborsW {U W : Type*} [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (SU : Finset U) : Finset W := by
  classical exact univ.filter fun w ↦ ∃ u ∈ SU, IsNonEdge G F u w

@[simp] theorem mem_leftNeighbors_iff {U W : Type*} [Fintype U] {G : SimpleGraph (U ⊕ W)}
    {w : W} {u : U} : u ∈ leftNeighbors G w ↔ G.Adj (.inl u) (.inr w) := by
  classical simp [leftNeighbors]
@[simp] theorem mem_rightNeighbors_iff {U W : Type*} [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {u : U} {w : W} : w ∈ rightNeighbors G u ↔ G.Adj (.inl u) (.inr w) := by
  classical simp [rightNeighbors]
theorem card_leftNeighbors {U W : Type*} [Fintype U] (G : SimpleGraph (U ⊕ W)) (w : W) :
    #(leftNeighbors G w) = rightDeg G w := by classical rw [rightDeg_eq_card_filter]; rfl
theorem card_rightNeighbors {U W : Type*} [Fintype W] (G : SimpleGraph (U ⊕ W)) (u : U) :
    #(rightNeighbors G u) = leftDeg G u := by classical rw [leftDeg_eq_card_filter]; rfl
@[simp] theorem mem_neighborFinsetU_iff {U W : Type*} [Fintype U] {G : SimpleGraph (U ⊕ W)}
    {SW : Finset W} {u : U} :
    u ∈ neighborFinsetU G SW ↔ ∃ w ∈ SW, G.Adj (.inl u) (.inr w) := by
  classical simp [neighborFinsetU]
@[simp] theorem mem_neighborFinsetW_iff {U W : Type*} [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {SU : Finset U} {w : W} :
    w ∈ neighborFinsetW G SU ↔ ∃ u ∈ SU, G.Adj (.inl u) (.inr w) := by
  classical simp [neighborFinsetW]
@[simp] theorem mem_antiNeighborsU_iff {U W : Type*} [Fintype U] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {SW : Finset W} {u : U} :
    u ∈ antiNeighborsU G F SW ↔ ∃ w ∈ SW, IsNonEdge G F u w := by
  classical simp [antiNeighborsU]
@[simp] theorem mem_antiNeighborsW_iff {U W : Type*} [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {SU : Finset U} {w : W} :
    w ∈ antiNeighborsW G F SU ↔ ∃ u ∈ SU, IsNonEdge G F u w := by
  classical simp [antiNeighborsW]

/-- Right-class hinge-flip replacing an edge `(.inl u, .inr w₁)` by `(.inl u, .inr w₂)`. -/
def hingeFlipRight {U W : Type*} (G : SimpleGraph (U ⊕ W)) (u : U) (w₁ w₂ : W) :
    SimpleGraph (U ⊕ W) where
  Adj x y := (G.Adj x y ∧ s(x, y) ≠ s(.inl u, .inr w₁)) ∨ s(x, y) = s(.inl u, .inr w₂)
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨ha, hs⟩ ↦ ⟨ha.symm, by simpa only [Sym2.eq_swap] using hs⟩)
    fun hs ↦ by simpa only [Sym2.eq_swap] using hs⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨hadj, _⟩ ↦ G.loopless.irrefl x hadj) fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2⟩
lemma hingeFlipRight_def {U W : Type*} (G : SimpleGraph (U ⊕ W)) (u : U) (w₁ w₂ : W)
    (x y : U ⊕ W) : (hingeFlipRight G u w₁ w₂).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(.inl u, .inr w₁)) ∨ s(x, y) = s(.inl u, .inr w₂) := Iff.rfl
@[simp, grind =] theorem hingeFlipRight_adj {U W : Type*} (G : SimpleGraph (U ⊕ W)) (u : U)
    (w₁ w₂ : W) (x y : U ⊕ W) : (hingeFlipRight G u w₁ w₂).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(.inl u, .inr w₁)) ∨ s(x, y) = s(.inl u, .inr w₂) := Iff.rfl
theorem hingeFlipRight_adj_inl_inr {U W : Type*} (G : SimpleGraph (U ⊕ W)) (u : U)
    (w₁ w₂ : W) (u' : U) (w' : W) : (hingeFlipRight G u w₁ w₂).Adj (.inl u') (.inr w') ↔
      (G.Adj (.inl u') (.inr w') ∧ ¬ (u' = u ∧ w' = w₁)) ∨ (u' = u ∧ w' = w₂) := by
  simp only [hingeFlipRight_adj, ne_eq, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    false_and, or_false]

/-- `hingeFlipRight` preserves bipartiteness on `(U, W)`. -/
theorem isBipartiteOn_hingeFlipRight {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    (hG : IsBipartiteOn G) (u : U) (w₁ w₂ : W) : IsBipartiteOn (hingeFlipRight G u w₁ w₂) := by
  rw [isBipartiteOn_iff]; refine ⟨fun u₁ u₂ hadj ↦ ?_, fun v₁ v₂ hadj ↦ ?_⟩
  · rcases (hingeFlipRight_adj G u w₁ w₂ _ _).mp hadj with ⟨h, _⟩ | heq
    · exact hG.not_adj_inl u₁ u₂ h
    · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · rcases (hingeFlipRight_adj G u w₁ w₂ _ _).mp hadj with ⟨h, _⟩ | heq
    · exact hG.not_adj_inr v₁ v₂ h
    · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

/-- `hingeFlipRight` preserves `IsFFreeBipartite G F` whenever `(u, w₂) ∉ F`. -/
theorem isFFreeBipartite_hingeFlipRight {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} (hGF : IsFFreeBipartite G F) {u : U} {w₁ w₂ : W} (huw₂ : (u, w₂) ∉ F) :
    IsFFreeBipartite (hingeFlipRight G u w₁ w₂) F := by
  rw [isFFreeBipartite_iff]
  refine ⟨isBipartiteOn_hingeFlipRight hGF.isBipartiteOn u w₁ w₂, hGF.isPartialMatching,
    fun u' w' huw' hadj ↦ ((hingeFlipRight_adj_inl_inr G u w₁ w₂ u' w').mp hadj).elim
      (fun ⟨h, _⟩ ↦ hGF.not_adj_of_mem huw' h) fun ⟨rfl, rfl⟩ ↦ huw₂ huw'⟩

/-- Performing a valid right hinge-flip leaves all left-class degrees unchanged. -/
theorem leftDeg_hingeFlipRight {U W : Type*} [Finite W] {G : SimpleGraph (U ⊕ W)}
    {u : U} {w₁ w₂ : W} (h1 : G.Adj (.inl u) (.inr w₁)) (h2 : ¬ G.Adj (.inl u) (.inr w₂)) :
    leftDeg (hingeFlipRight G u w₁ w₂) = leftDeg G := by
  ext u'; by_cases hu' : u' = u
  · rcases hu' with rfl
    let S : Set W := {w : W | G.Adj (.inl u') (.inr w)}
    have heq : {w : W | (hingeFlipRight G u' w₁ w₂).Adj (.inl u') (.inr w)} =
        insert w₂ (S \ {w₁}) := by
      ext w; simp only [S, Set.mem_ofPred_eq, hingeFlipRight_adj_inl_inr, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff, true_and]; tauto
    rw [leftDeg_def, leftDeg_def, heq,
      Set.ncard_insert_of_notMem (fun (h : w₂ ∈ S \ {w₁}) ↦ h2 h.1) (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem h1]
    have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨w₁, h1⟩
    dsimp only [S] at hpos ⊢; omega
  · rw [leftDeg_def, leftDeg_def]; congr 1; ext w; simp [hu']

/-- Performing a right hinge-flip preserves `rightDeg` at all vertices other than `w₁` and `w₂`. -/
theorem rightDeg_hingeFlipRight_of_ne {U W : Type*} (G : SimpleGraph (U ⊕ W))
    (u : U) {w₁ w₂ w : W} (hnw₁ : w ≠ w₁) (hnw₂ : w ≠ w₂) :
    rightDeg (hingeFlipRight G u w₁ w₂) w = rightDeg G w := by
  simp only [rightDeg_def, hingeFlipRight_adj_inl_inr, hnw₁, hnw₂, and_false, not_false_eq_true,
    and_true, or_false]

/-! ### 2. Initial Layer Partition and Claims 1--3 -/

/-- First left layer `X^U_1 = Γ_G(w_q)`. -/
noncomputable def layerXU1 {U W : Type*} [Fintype U] (G : SimpleGraph (U ⊕ W))
    (w_q : W) : Finset U := leftNeighbors G w_q
/-- First right layer `X^W_1 = Γ_G(u_p)`. -/
noncomputable def layerXW1 {U W : Type*} [Fintype W] (G : SimpleGraph (U ⊕ W))
    (u_p : U) : Finset W := rightNeighbors G u_p
/-- First left non-edge layer `Y^U_1 = Nec_G(X^W_1)`. -/
noncomputable def layerYU1 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) : Finset U := antiNeighborsU G F (layerXW1 G u_p)
/-- First right non-edge layer `Y^W_1 = Nec_G(X^U_1)`. -/
noncomputable def layerYW1 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (w_q : W) : Finset W := antiNeighborsW G F (layerXU1 G w_q)
/-- Second left neighbor layer `X^U_2 = Γ_G(Y^W_1) \ X^U_1`. -/
noncomputable def layerXU2 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (w_q : W) : Finset U := by
  classical exact neighborFinsetU G (layerYW1 G F w_q) \ layerXU1 G w_q
/-- Second right neighbor layer `X^W_2 = Γ_G(Y^U_1) \ X^W_1`. -/
noncomputable def layerXW2 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) : Finset W := by
  classical exact neighborFinsetW G (layerYU1 G F u_p) \ layerXW1 G u_p
/-- Combined left `X`-layer `X^U_{1,2} = X^U_1 ∪ X^U_2`. -/
noncomputable def layerXU12 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (w_q : W) : Finset U := by classical exact layerXU1 G w_q ∪ layerXU2 G F w_q
/-- Combined right `X`-layer `X^W_{1,2} = X^W_1 ∪ X^W_2`. -/
noncomputable def layerXW12 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) : Finset W := by classical exact layerXW1 G u_p ∪ layerXW2 G F u_p
/-- Remaining left vertices `S^U = U \ ({u_p} ∪ X^U_{1,2} ∪ Y^U_1)`. -/
noncomputable def layerSU {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) : Finset U := by
  classical exact univ \ ({u_p} ∪ layerXU12 G F w_q ∪ layerYU1 G F u_p)
/-- Remaining right vertices `S^W = W \ ({w_q} ∪ X^W_{1,2} ∪ Y^W_1)`. -/
noncomputable def layerSW {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) : Finset W := by
  classical exact univ \ ({w_q} ∪ layerXW12 G F u_p ∪ layerYW1 G F w_q)
/-- Second left non-edge layer `Y^U_2 = S^U ∩ Nec_G(X^W_{1,2})`. -/
noncomputable def layerYU2 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) : Finset U := by
  classical exact layerSU G F u_p w_q ∩ antiNeighborsU G F (layerXW12 G F u_p)
/-- Second right non-edge layer `Y^W_2 = S^W ∩ Nec_G(X^U_{1,2})`. -/
noncomputable def layerYW2 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) : Finset W := by
  classical exact layerSW G F u_p w_q ∩ antiNeighborsW G F (layerXU12 G F w_q)
/-- Left residual layer `Z^U = S^U \ Y^U_2`. -/
noncomputable def layerZU {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) : Finset U := by
  classical exact layerSU G F u_p w_q \ layerYU2 G F u_p w_q
/-- Right residual layer `Z^W = S^W \ Y^W_2`. -/
noncomputable def layerZW {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) : Finset W := by
  classical exact layerSW G F u_p w_q \ layerYW2 G F u_p w_q

@[simp] theorem mem_layerXU1_iff {U W : Type*} [Fintype U] {G : SimpleGraph (U ⊕ W)}
    {w_q : W} {u : U} : u ∈ layerXU1 G w_q ↔ G.Adj (.inl u) (.inr w_q) := mem_leftNeighbors_iff
@[simp] theorem mem_layerXW1_iff {U W : Type*} [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {u_p : U} {w : W} : w ∈ layerXW1 G u_p ↔ G.Adj (.inl u_p) (.inr w) := mem_rightNeighbors_iff
@[simp] theorem mem_layerYU1_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} :
    u ∈ layerYU1 G F u_p ↔ ∃ w ∈ layerXW1 G u_p, IsNonEdge G F u w := mem_antiNeighborsU_iff
@[simp] theorem mem_layerYW1_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {w_q w : W} :
    w ∈ layerYW1 G F w_q ↔ ∃ u ∈ layerXU1 G w_q, IsNonEdge G F u w := mem_antiNeighborsW_iff
@[simp] theorem mem_layerXU2_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {w_q : W} {u : U} :
    u ∈ layerXU2 G F w_q ↔
      (∃ w ∈ layerYW1 G F w_q, G.Adj (.inl u) (.inr w)) ∧ u ∉ layerXU1 G w_q := by
  classical simp [layerXU2]
@[simp] theorem mem_layerXW2_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w : W} :
    w ∈ layerXW2 G F u_p ↔
      (∃ u ∈ layerYU1 G F u_p, G.Adj (.inl u) (.inr w)) ∧ w ∉ layerXW1 G u_p := by
  classical simp [layerXW2]
@[simp] theorem mem_layerXU12_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {w_q : W} {u : U} :
    u ∈ layerXU12 G F w_q ↔ u ∈ layerXU1 G w_q ∨ u ∈ layerXU2 G F w_q := by
  classical simp [layerXU12]
@[simp] theorem mem_layerXW12_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w : W} :
    w ∈ layerXW12 G F u_p ↔ w ∈ layerXW1 G u_p ∨ w ∈ layerXW2 G F u_p := by
  classical simp [layerXW12]
@[simp] theorem mem_layerSU_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q : W} :
    u ∈ layerSU G F u_p w_q ↔ u ≠ u_p ∧ u ∉ layerXU12 G F w_q ∧ u ∉ layerYU1 G F u_p := by
  classical simp [layerSU, and_assoc]
@[simp] theorem mem_layerSW_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q w : W} :
    w ∈ layerSW G F u_p w_q ↔ w ≠ w_q ∧ w ∉ layerXW12 G F u_p ∧ w ∉ layerYW1 G F w_q := by
  classical simp [layerSW, and_assoc]
@[simp] theorem mem_layerYU2_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q : W} :
    u ∈ layerYU2 G F u_p w_q ↔
      u ∈ layerSU G F u_p w_q ∧ ∃ w ∈ layerXW12 G F u_p, IsNonEdge G F u w := by
  classical simp [layerYU2]
@[simp] theorem mem_layerYW2_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q w : W} :
    w ∈ layerYW2 G F u_p w_q ↔
      w ∈ layerSW G F u_p w_q ∧ ∃ u ∈ layerXU12 G F w_q, IsNonEdge G F u w := by
  classical simp [layerYW2]
@[simp] theorem mem_layerZU_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q : W} :
    u ∈ layerZU G F u_p w_q ↔ u ∈ layerSU G F u_p w_q ∧ u ∉ layerYU2 G F u_p w_q := by
  classical simp [layerZU]
@[simp] theorem mem_layerZW_iff {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q w : W} :
    w ∈ layerZW G F u_p w_q ↔ w ∈ layerSW G F u_p w_q ∧ w ∉ layerYW2 G F u_p w_q := by
  classical simp [layerZW]

/-! #### Direct consequences of excluding `9`-witness paths (`\label{claim1}`--`\label{claim3}`) -/

/-- Excluding `9`-witness paths from `u_p` to `w_q` rules out the direct edge `(u_p, w_q)`. -/
theorem not_adj_up_wq_of_no_witnessPath9 {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W}
    (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) : ¬ G.Adj (.inl u_p) (.inr w_q) :=
  fun hadj ↦ hno9 [(u_p, w_q)]
    ⟨(isEdgeAbundantAltPath_singleton_iff G F u_p w_q (u_p, w_q)).mpr ⟨rfl, rfl, hadj⟩, by simp⟩

/-- Every chord in `X^U_1 × X^W_1` is an edge of `G` (`3`-step witness path). -/
private theorem claim2_adj_XU1_XW1 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs)
    {u : U} {w : W} (hu : u ∈ layerXU1 G w_q) (hw : w ∈ layerXW1 G u_p) (hc : (u, w) ∈ chords F) :
    G.Adj (.inl u) (.inr w) := by
  by_contra hnadj
  have hadj_w := mem_layerXW1_iff.mp hw
  have hadj_u := mem_layerXU1_iff.mp hu
  refine hno9 [(u_p, w), (u, w_q)] ⟨⟨by simp, rfl, rfl, ?_, ?_, ?_, ?_⟩, by simp⟩
  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact hadj_w
    · rw [List.mem_singleton.mp hp']; exact hadj_u
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hc, hnadj⟩
  · simp [show u_p ≠ u from fun h ↦ hnadj (h ▸ hadj_w)]
  · simp [show w ≠ w_q from fun h ↦ hnadj (h ▸ hadj_u)]

theorem up_notMem_layerYU1 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) : u_p ∉ layerYU1 G F u_p := fun hmem ↦ by
  obtain ⟨w, hw1, hne⟩ := mem_layerYU1_iff.mp hmem
  exact hne.not_adj (mem_layerXW1_iff.mp hw1)

theorem wq_notMem_layerYW1 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (w_q : W) : w_q ∉ layerYW1 G F w_q := fun hmem ↦ by
  obtain ⟨u, hu1, hne⟩ := mem_layerYW1_iff.mp hmem
  exact hne.not_adj (mem_layerXU1_iff.mp hu1)

theorem disjoint_layerXU1_layerYU1 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    Disjoint (layerXU1 G w_q) (layerYU1 G F u_p) :=
  Finset.disjoint_left.mpr fun _ hu1 huY ↦ by
    obtain ⟨_, hw1, hne⟩ := mem_layerYU1_iff.mp huY
    exact hne.not_adj (claim2_adj_XU1_XW1 hno9 hu1 hw1 hne.mem_chords)

theorem disjoint_layerXW1_layerYW1 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    Disjoint (layerXW1 G u_p) (layerYW1 G F w_q) :=
  Finset.disjoint_left.mpr fun _ hw1 hwY ↦ by
    obtain ⟨_, hu1, hne⟩ := mem_layerYW1_iff.mp hwY
    exact hne.not_adj (claim2_adj_XU1_XW1 hno9 hu1 hw1 hne.mem_chords)

/-- **First layer-incidence property, part 1**: there are no edges of `G` in `Y^U_1 × Y^W_1`. -/
theorem claim1_not_adj_YU1_YW1 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs)
    {u : U} {w : W} (hu : u ∈ layerYU1 G F u_p) (hw : w ∈ layerYW1 G F w_q) :
    ¬ G.Adj (.inl u) (.inr w) := by
  intro hadj
  obtain ⟨xW1, hxW1, hne1⟩ := mem_layerYU1_iff.mp hu
  obtain ⟨xU1, hxU1, hne2⟩ := mem_layerYW1_iff.mp hw
  have hadj_w1 := mem_layerXW1_iff.mp hxW1
  have hadj_u1 := mem_layerXU1_iff.mp hxU1
  have hup_u : u_p ≠ u := fun h ↦ up_notMem_layerYU1 G F u_p (h ▸ hu)
  have hup_u1 : u_p ≠ xU1 := fun h ↦ not_adj_up_wq_of_no_witnessPath9 hno9 (h ▸ hadj_u1)
  have hu_u1 : u ≠ xU1 :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_layerXU1_layerYU1 hno9) hxU1 (h ▸ hu)
  have hw1_w : xW1 ≠ w :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_layerXW1_layerYW1 hno9) hxW1 (h ▸ hw)
  have hw1_wq : xW1 ≠ w_q := fun h ↦ not_adj_up_wq_of_no_witnessPath9 hno9 (h ▸ hadj_w1)
  have hw_wq : w ≠ w_q := fun h ↦ wq_notMem_layerYW1 G F w_q (h ▸ hw)
  refine hno9 [(u_p, xW1), (u, w), (xU1, w_q)] ⟨⟨by simp, rfl, rfl, ?_, ?_, ?_, ?_⟩, by simp⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hne1, hne2⟩
  · simp [hup_u, hup_u1, hu_u1]
  · simp [hw1_w, hw1_wq, hw_wq]

/-- **First layer-incidence property, part 2**: there are no edges of `G` in `Y^U_1 × S^W`. -/
theorem claim1_not_adj_YU1_SW {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hu : u ∈ layerYU1 G F u_p) (hw : w ∈ layerSW G F u_p w_q) : ¬ G.Adj (.inl u) (.inr w) := by
  intro hadj
  have hw_not_XW12 : w ∉ layerXW12 G F u_p := (mem_layerSW_iff.mp hw).2.1
  by_cases hw1 : w ∈ layerXW1 G u_p
  · exact hw_not_XW12 (mem_layerXW12_iff.mpr (.inl hw1))
  · exact hw_not_XW12 (mem_layerXW12_iff.mpr (.inr (mem_layerXW2_iff.mpr ⟨⟨u, hu, hadj⟩, hw1⟩)))

/-- **First layer-incidence property, part 3**: there are no edges of `G` in `S^U × Y^W_1`. -/
theorem claim1_not_adj_SU_YW1 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hu : u ∈ layerSU G F u_p w_q) (hw : w ∈ layerYW1 G F w_q) : ¬ G.Adj (.inl u) (.inr w) := by
  intro hadj
  have hu_not_XU12 : u ∉ layerXU12 G F w_q := (mem_layerSU_iff.mp hu).2.1
  by_cases hu1 : u ∈ layerXU1 G w_q
  · exact hu_not_XU12 (mem_layerXU12_iff.mpr (.inl hu1))
  · exact hu_not_XU12 (mem_layerXU12_iff.mpr (.inr (mem_layerXU2_iff.mpr ⟨⟨w, hw, hadj⟩, hu1⟩)))

theorem disjoint_layerYU1_layerXU2 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    Disjoint (layerYU1 G F u_p) (layerXU2 G F w_q) :=
  Finset.disjoint_left.mpr fun _ huY hu2 ↦ by
    obtain ⟨⟨_, hwY, hadj⟩, _⟩ := mem_layerXU2_iff.mp hu2
    exact claim1_not_adj_YU1_YW1 hno9 huY hwY hadj

theorem disjoint_layerYW1_layerXW2 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    Disjoint (layerYW1 G F w_q) (layerXW2 G F u_p) :=
  Finset.disjoint_left.mpr fun _ hwY hw2 ↦ by
    obtain ⟨⟨_, huY, hadj⟩, _⟩ := mem_layerXW2_iff.mp hw2
    exact claim1_not_adj_YU1_YW1 hno9 huY hwY hadj

theorem disjoint_layerXU12_layerYU1 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    Disjoint (layerXU12 G F w_q) (layerYU1 G F u_p) := by
  classical
  exact Finset.disjoint_union_left.mpr
    ⟨disjoint_layerXU1_layerYU1 hno9, (disjoint_layerYU1_layerXU2 hno9).symm⟩

theorem disjoint_layerXW12_layerYW1 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    Disjoint (layerXW12 G F u_p) (layerYW1 G F w_q) := by
  classical
  exact Finset.disjoint_union_left.mpr
    ⟨disjoint_layerXW1_layerYW1 hno9, (disjoint_layerYW1_layerXW2 hno9).symm⟩

theorem up_notMem_layerXU12 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    u_p ∉ layerXU12 G F w_q := fun hmem ↦ by
  rcases mem_layerXU12_iff.mp hmem with hu1 | hu2
  · exact not_adj_up_wq_of_no_witnessPath9 hno9 (mem_layerXU1_iff.mp hu1)
  · obtain ⟨⟨_, hwY, hadj⟩, _⟩ := mem_layerXU2_iff.mp hu2
    exact Finset.disjoint_left.mp (disjoint_layerXW1_layerYW1 hno9) (mem_layerXW1_iff.mpr hadj) hwY

theorem wq_notMem_layerXW12 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    w_q ∉ layerXW12 G F u_p := fun hmem ↦ by
  rcases mem_layerXW12_iff.mp hmem with hw1 | hw2
  · exact not_adj_up_wq_of_no_witnessPath9 hno9 (mem_layerXW1_iff.mp hw1)
  · obtain ⟨⟨_, huY, hadj⟩, _⟩ := mem_layerXW2_iff.mp hw2
    exact Finset.disjoint_left.mp (disjoint_layerXU1_layerYU1 hno9) (mem_layerXU1_iff.mpr hadj) huY

private lemma nodup_four {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]
private lemma nodup_five {α : Type*} {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : [a, b, c, d, e].Nodup := by
  simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

/-- **Second layer-incidence property, part 1**: every chord in `X^U_{1,2} × X^W_{1,2}` is an edge
of `G`. -/
theorem claim2_adj_XU12_XW12 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs)
    {u : U} {w : W} (hu : u ∈ layerXU12 G F w_q) (hw : w ∈ layerXW12 G F u_p)
    (hc : (u, w) ∈ chords F) : G.Adj (.inl u) (.inr w) := by
  by_contra hnadj
  have hne : IsNonEdge G F u w := ⟨hc, hnadj⟩
  rcases mem_layerXU12_iff.mp hu with hu1 | hu2
  · rcases mem_layerXW12_iff.mp hw with hw1 | hw2
    · exact hnadj (claim2_adj_XU1_XW1 hno9 hu1 hw1 hc)
    · obtain ⟨⟨yU1, hyU1, hadj_y⟩, _⟩ := mem_layerXW2_iff.mp hw2
      exact claim1_not_adj_YU1_YW1 hno9 hyU1 (mem_layerYW1_iff.mpr ⟨u, hu1, hne⟩) hadj_y
  · rcases mem_layerXW12_iff.mp hw with hw1 | hw2
    · obtain ⟨⟨yW1, hyW1, hadj_y⟩, _⟩ := mem_layerXU2_iff.mp hu2
      exact claim1_not_adj_YU1_YW1 hno9 (mem_layerYU1_iff.mpr ⟨w, hw1, hne⟩) hyW1 hadj_y
    · obtain ⟨⟨yW1, hyW1, hadj_u2⟩, hu_not_1⟩ := mem_layerXU2_iff.mp hu2
      obtain ⟨xU1, hxU1, hne_u1⟩ := mem_layerYW1_iff.mp hyW1
      obtain ⟨⟨yU1, hyU1, hadj_w2⟩, hw_not_1⟩ := mem_layerXW2_iff.mp hw2
      obtain ⟨xW1, hxW1, hne_w1⟩ := mem_layerYU1_iff.mp hyU1
      have hadj_w1 := mem_layerXW1_iff.mp hxW1; have hadj_u1 := mem_layerXU1_iff.mp hxU1
      have hU_nodup : [u_p, yU1, u, xU1].Nodup := nodup_four
        (fun h ↦ up_notMem_layerYU1 G F u_p (h ▸ hyU1)) (fun h ↦ up_notMem_layerXU12 hno9 (h ▸ hu))
        (fun h ↦ up_notMem_layerXU12 hno9 (h ▸ mem_layerXU12_iff.mpr (.inl hxU1)))
        (fun h ↦ Finset.disjoint_left.mp (disjoint_layerYU1_layerXU2 hno9) hyU1 (h ▸ hu2))
        (fun h ↦ Finset.disjoint_left.mp (disjoint_layerXU1_layerYU1 hno9) hxU1 (h ▸ hyU1))
        (fun h ↦ hu_not_1 (h ▸ hxU1))
      have hW_nodup : [xW1, w, yW1, w_q].Nodup := nodup_four (fun h ↦ hw_not_1 (h ▸ hxW1))
        (fun h ↦ Finset.disjoint_left.mp (disjoint_layerXW1_layerYW1 hno9) hxW1 (h ▸ hyW1))
        (fun h ↦ wq_notMem_layerXW12 hno9 (h ▸ mem_layerXW12_iff.mpr (.inl hxW1)))
        (fun h ↦ Finset.disjoint_left.mp (disjoint_layerYW1_layerXW2 hno9) hyW1 (h ▸ hw2))
        (fun h ↦ wq_notMem_layerXW12 hno9 (h ▸ hw)) (fun h ↦ wq_notMem_layerYW1 G F w_q (h ▸ hyW1))
      refine hno9 [(u_p, xW1), (yU1, w), (u, yW1), (xU1, w_q)]
        ⟨⟨by simp, rfl, rfl, ?_, ?_, hU_nodup, hW_nodup⟩, by simp⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hne_w1, hne, hne_u1⟩

/-- **Second layer-incidence property, part 2**: every chord in `X^U_1 × S^W` is an edge of `G`. -/
theorem claim2_adj_XU1_SW {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hu : u ∈ layerXU1 G w_q) (hw : w ∈ layerSW G F u_p w_q) (hc : (u, w) ∈ chords F) :
    G.Adj (.inl u) (.inr w) := by
  by_contra hnadj; exact (mem_layerSW_iff.mp hw).2.2 (mem_layerYW1_iff.mpr ⟨u, hu, ⟨hc, hnadj⟩⟩)

/-- **Second layer-incidence property, part 3**: every chord in `S^U × X^W_1` is an edge of `G`. -/
theorem claim2_adj_SU_XW1 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hu : u ∈ layerSU G F u_p w_q) (hw : w ∈ layerXW1 G u_p) (hc : (u, w) ∈ chords F) :
    G.Adj (.inl u) (.inr w) := by
  by_contra hnadj; exact (mem_layerSU_iff.mp hu).2.2 (mem_layerYU1_iff.mpr ⟨w, hw, ⟨hc, hnadj⟩⟩)

/-- **Third layer-incidence property, part 1**: there are no edges of `G` in `Y^U_2 × Y^W_2`. -/
theorem claim3_not_adj_YU2_YW2 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p : U} {w_q : W} (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs)
    {u : U} {w : W} (hu : u ∈ layerYU2 G F u_p w_q) (hw : w ∈ layerYW2 G F u_p w_q) :
    ¬ G.Adj (.inl u) (.inr w) := by
  intro hadj
  obtain ⟨hu_SU, xW, hxW12, hne_u⟩ := mem_layerYU2_iff.mp hu
  obtain ⟨hw_SW, xU, hxU12, hne_w⟩ := mem_layerYW2_iff.mp hw
  have hxW2 : xW ∈ layerXW2 G F u_p := (mem_layerXW12_iff.mp hxW12).resolve_left fun hxW1 ↦
    hne_u.not_adj (claim2_adj_SU_XW1 hu_SU hxW1 hne_u.mem_chords)
  have hxU2 : xU ∈ layerXU2 G F w_q := (mem_layerXU12_iff.mp hxU12).resolve_left fun hxU1 ↦
    hne_w.not_adj (claim2_adj_XU1_SW hxU1 hw_SW hne_w.mem_chords)
  obtain ⟨⟨yU1, hyU1, hadj_w2⟩, hxW_not_1⟩ := mem_layerXW2_iff.mp hxW2
  obtain ⟨xW1, hxW1, hne_w1⟩ := mem_layerYU1_iff.mp hyU1
  obtain ⟨⟨yW1, hyW1, hadj_u2⟩, hxU_not_1⟩ := mem_layerXU2_iff.mp hxU2
  obtain ⟨xU1, hxU1, hne_u1⟩ := mem_layerYW1_iff.mp hyW1
  have hadj_w1 := mem_layerXW1_iff.mp hxW1; have hadj_u1 := mem_layerXU1_iff.mp hxU1
  obtain ⟨hu_ne_up, hu_not_12, hu_not_Y1⟩ := mem_layerSU_iff.mp hu_SU
  obtain ⟨hw_ne_wq, hw_not_12, hw_not_Y1⟩ := mem_layerSW_iff.mp hw_SW
  have hU_nodup : [u_p, yU1, u, xU, xU1].Nodup := nodup_five
    (fun h ↦ up_notMem_layerYU1 G F u_p (h ▸ hyU1)) hu_ne_up.symm
    (fun h ↦ up_notMem_layerXU12 hno9 (h ▸ hxU12))
    (fun h ↦ up_notMem_layerXU12 hno9 (h ▸ mem_layerXU12_iff.mpr (.inl hxU1)))
    (fun h ↦ hu_not_Y1 (h ▸ hyU1))
    (fun h ↦ Finset.disjoint_left.mp (disjoint_layerYU1_layerXU2 hno9) hyU1 (h ▸ hxU2))
    (fun h ↦ Finset.disjoint_left.mp (disjoint_layerXU1_layerYU1 hno9) hxU1 (h ▸ hyU1))
    (fun h ↦ hu_not_12 (h ▸ hxU12))
    (fun h ↦ hu_not_12 (h ▸ mem_layerXU12_iff.mpr (.inl hxU1))) (fun h ↦ hxU_not_1 (h ▸ hxU1))
  have hW_nodup : [xW1, xW, w, yW1, w_q].Nodup := nodup_five (fun h ↦ hxW_not_1 (h ▸ hxW1))
    (fun h ↦ hw_not_12 (h ▸ mem_layerXW12_iff.mpr (.inl hxW1)))
    (fun h ↦ Finset.disjoint_left.mp (disjoint_layerXW1_layerYW1 hno9) hxW1 (h ▸ hyW1))
    (fun h ↦ wq_notMem_layerXW12 hno9 (h ▸ mem_layerXW12_iff.mpr (.inl hxW1)))
    (fun h ↦ hw_not_12 (h ▸ hxW12))
    (fun h ↦ Finset.disjoint_left.mp (disjoint_layerYW1_layerXW2 hno9) hyW1 (h ▸ hxW2))
    (fun h ↦ wq_notMem_layerXW12 hno9 (h ▸ hxW12)) (fun h ↦ hw_not_Y1 (h ▸ hyW1)) hw_ne_wq
    (fun h ↦ wq_notMem_layerYW1 G F w_q (h ▸ hyW1))
  refine hno9 [(u_p, xW1), (yU1, xW), (u, w), (xU, yW1), (xU1, w_q)]
    ⟨⟨by simp, rfl, rfl, ?_, ?_, hU_nodup, hW_nodup⟩, by simp⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hne_w1, hne_u, hne_w, hne_u1⟩

/-- **Third layer-incidence property, part 2a**: every chord in `Z^U × X^W_{1,2}` is an edge of
`G`. -/
theorem claim3_adj_ZU_XW12 {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hu : u ∈ layerZU G F u_p w_q) (hw : w ∈ layerXW12 G F u_p) (hc : (u, w) ∈ chords F) :
    G.Adj (.inl u) (.inr w) := by
  by_contra hnadj; obtain ⟨hu_SU, hu_not_YU2⟩ := mem_layerZU_iff.mp hu
  exact hu_not_YU2 (mem_layerYU2_iff.mpr ⟨hu_SU, w, hw, ⟨hc, hnadj⟩⟩)

/-- **Third layer-incidence property, part 2b**: every chord in `X^U_{1,2} × Z^W` is an edge of
`G`. -/
theorem claim3_adj_XU12_ZW {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hu : u ∈ layerXU12 G F w_q) (hw : w ∈ layerZW G F u_p w_q) (hc : (u, w) ∈ chords F) :
    G.Adj (.inl u) (.inr w) := by
  by_contra hnadj; obtain ⟨hw_SW, hw_not_YW2⟩ := mem_layerZW_iff.mp hw
  exact hw_not_YW2 (mem_layerYW2_iff.mpr ⟨hw_SW, u, hu, ⟨hc, hnadj⟩⟩)

/-! ### 3. Admissible Downward Twists, Preservation, and Claim 4 -/

/-- Pairs `(u, w)` in `(Z^U × Y^W_2) ∪ (Y^U_2 × Z^W) ∪ (Z^U × Z^W)`, the sole vertex pairs whose
adjacency can be modified by admissible downward twists. -/
def IsTwistModifyZone {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (u : U) (w : W) : Prop :=
  (u ∈ layerZU G F u_p w_q ∧ w ∈ layerYW2 G F u_p w_q) ∨
    (u ∈ layerYU2 G F u_p w_q ∧ w ∈ layerZW G F u_p w_q) ∨
    (u ∈ layerZU G F u_p w_q ∧ w ∈ layerZW G F u_p w_q)

private lemma mem_SU_and_SW_of_isTwistModifyZone {U W : Type*} [Fintype U] [Fintype W]
    {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (h : IsTwistModifyZone G F u_p w_q u w) : u ∈ layerSU G F u_p w_q ∧ w ∈ layerSW G F u_p w_q :=
  h.elim (fun ⟨hu, hw⟩ ↦ ⟨(mem_layerZU_iff.mp hu).1, (mem_layerYW2_iff.mp hw).1⟩) fun h' ↦
    h'.elim (fun ⟨hu, hw⟩ ↦ ⟨(mem_layerYU2_iff.mp hu).1, (mem_layerZW_iff.mp hw).1⟩)
      fun ⟨hu, hw⟩ ↦ ⟨(mem_layerZU_iff.mp hu).1, (mem_layerZW_iff.mp hw).1⟩

/-- Left-hinged admissible downward twist:
`a ∈ Z^U`, `b ∈ Y^W_2`, `c ∈ Z^W` with `ab ∈ E(G')` and `ac ∈ aE_{G'}`. -/
def IsAdmissibleTwistLeft {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (G' : SimpleGraph (U ⊕ W)) (a : U) (b c : W) : Prop :=
  a ∈ layerZU G F u_p w_q ∧ b ∈ layerYW2 G F u_p w_q ∧ c ∈ layerZW G F u_p w_q ∧
    G'.Adj (.inl a) (.inr b) ∧ IsNonEdge G' F a c

/-- Right-hinged admissible downward twist (interchanging `U` and `W`):
`a ∈ Z^W`, `b ∈ Y^U_2`, `c ∈ Z^U` with `ba ∈ E(G')` and `ca ∈ aE_{G'}`. -/
def IsAdmissibleTwistRight {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (G' : SimpleGraph (U ⊕ W)) (a : W) (b c : U) : Prop :=
  a ∈ layerZW G F u_p w_q ∧ b ∈ layerYU2 G F u_p w_q ∧ c ∈ layerZU G F u_p w_q ∧
    G'.Adj (.inl b) (.inr a) ∧ IsNonEdge G' F c a

/-- Existence of an admissible downward twist from `G'`. -/
def HasAdmissibleTwist {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (G' : SimpleGraph (U ⊕ W)) : Prop :=
  (∃ a b c, IsAdmissibleTwistLeft G F u_p w_q G' a b c) ∨
    ∃ a b c, IsAdmissibleTwistRight G F u_p w_q G' a b c

/-- Invariant package preserved across all admissible downward twists from `(G, F)`. -/
structure TwistPreserved {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (G' : SimpleGraph (U ⊕ W)) : Prop where
  isFFreeBipartite : IsFFreeBipartite G' F
  leftDeg_eq_of_notMem_SU : ∀ ⦃u : U⦄, u ∉ layerSU G F u_p w_q → leftDeg G' u = leftDeg G u
  rightDeg_eq_of_notMem_SW : ∀ ⦃w : W⦄, w ∉ layerSW G F u_p w_q → rightDeg G' w = rightDeg G w
  sum_leftDeg_eq : (∑ u : U, leftDeg G' u) = ∑ u : U, leftDeg G u
  adj_iff_of_not_zone : ∀ ⦃u : U⦄ ⦃w : W⦄,
    ¬ IsTwistModifyZone G F u_p w_q u w → (G'.Adj (.inl u) (.inr w) ↔ G.Adj (.inl u) (.inr w))

theorem twistPreserved_refl {U W : Type*} [Fintype U] [Fintype W] {G : SimpleGraph (U ⊕ W)}
    {F : Set (U × W)} (hG : IsFFreeBipartite G F) (u_p : U) (w_q : W) :
    TwistPreserved G F u_p w_q G := ⟨hG, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

/-- **Downward-twist invariance, neighborhood part**:
under `TwistPreserved`, `Γ_{G'}(u_p) = X^W_1` and `Γ_{G'}(w_q) = X^U_1`. -/
theorem TwistPreserved.neighbors_up_wq {U W : Type*} [Fintype U] [Fintype W]
    {G G' : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}
    (hp : TwistPreserved G F u_p w_q G') :
    rightNeighbors G' u_p = layerXW1 G u_p ∧ leftNeighbors G' w_q = layerXU1 G w_q := by
  refine ⟨?_, ?_⟩
  · ext w; simp only [mem_rightNeighbors_iff, mem_layerXW1_iff]
    exact hp.adj_iff_of_not_zone fun hz ↦
      (mem_layerSU_iff.mp (mem_SU_and_SW_of_isTwistModifyZone hz).1).1 rfl
  · ext u; simp only [mem_leftNeighbors_iff, mem_layerXU1_iff]
    exact hp.adj_iff_of_not_zone fun hz ↦
      (mem_layerSW_iff.mp (mem_SU_and_SW_of_isTwistModifyZone hz).2).1 rfl
theorem TwistPreserved.adj_iff_of_notMem_SU {U W : Type*} [Fintype U] [Fintype W]
    {G G' : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q : W}
    (hp : TwistPreserved G F u_p w_q G') (hu : u ∉ layerSU G F u_p w_q) (w : W) :
    G'.Adj (.inl u) (.inr w) ↔ G.Adj (.inl u) (.inr w) :=
  hp.adj_iff_of_not_zone fun hz ↦ hu (mem_SU_and_SW_of_isTwistModifyZone hz).1
theorem TwistPreserved.adj_iff_of_notMem_SW {U W : Type*} [Fintype U] [Fintype W]
    {G G' : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q w : W}
    (hp : TwistPreserved G F u_p w_q G') (u : U) (hw : w ∉ layerSW G F u_p w_q) :
    G'.Adj (.inl u) (.inr w) ↔ G.Adj (.inl u) (.inr w) :=
  hp.adj_iff_of_not_zone fun hz ↦ hw (mem_SU_and_SW_of_isTwistModifyZone hz).2
theorem TwistPreserved.adj_iff_on_YU2_YW2 {U W : Type*} [Fintype U] [Fintype W]
    {G G' : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hp : TwistPreserved G F u_p w_q G')
    (hu : u ∈ layerYU2 G F u_p w_q) (hw : w ∈ layerYW2 G F u_p w_q) :
    G'.Adj (.inl u) (.inr w) ↔ G.Adj (.inl u) (.inr w) :=
  hp.adj_iff_of_not_zone fun hz ↦ hz.elim (fun ⟨h, _⟩ ↦ (mem_layerZU_iff.mp h).2 hu) fun h' ↦
    h'.elim (fun ⟨_, h⟩ ↦ (mem_layerZW_iff.mp h).2 hw) fun ⟨h, _⟩ ↦ (mem_layerZU_iff.mp h).2 hu
private noncomputable def twistScore {U W : Type*} [Fintype U] [Fintype W]
    (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (u_p : U) (w_q : W)
    (G' : SimpleGraph (U ⊕ W)) : ℕ := by
  classical exact #((layerZU G F u_p w_q ×ˢ layerZW G F u_p w_q).filter
    fun p ↦ G'.Adj (.inl p.1) (.inr p.2))
private lemma twistScore_le_card_product {U W : Type*} [Fintype U] [Fintype W]
    (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (u_p : U) (w_q : W) (G' : SimpleGraph (U ⊕ W)) :
    twistScore G F u_p w_q G' ≤ #(layerZU G F u_p w_q ×ˢ layerZW G F u_p w_q) := by
  classical exact Finset.card_filter_le _ _

private lemma exists_step_of_hasAdmissibleTwist {U W : Type*} [Fintype U] [Fintype W]
    {G G' : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}
    (hpres : TwistPreserved G F u_p w_q G') (htw : HasAdmissibleTwist G F u_p w_q G') :
    ∃ G'' : SimpleGraph (U ⊕ W),
      TwistPreserved G F u_p w_q G'' ∧ twistScore G F u_p w_q G' < twistScore G F u_p w_q G'' := by
  classical
  rcases htw with ⟨a, b, c, ha, hb, hc, hadj, hne⟩ | ⟨a, b, c, ha, hb, hc, hadj, hne⟩
  · let G'' := hingeFlipRight G' a b c
    have hleft_eq : leftDeg G'' = leftDeg G' := leftDeg_hingeFlipRight hadj hne.not_adj
    refine ⟨G'', ⟨isFFreeBipartite_hingeFlipRight hpres.isFFreeBipartite hne.not_mem,
      fun u hu ↦ (congrFun hleft_eq u).trans (hpres.leftDeg_eq_of_notMem_SU hu),
      fun w hw ↦ ?_, (congrArg (fun f ↦ ∑ u, f u) hleft_eq).trans hpres.sum_leftDeg_eq,
      fun u w hnz ↦ ?_⟩, ?_⟩
    · exact (rightDeg_hingeFlipRight_of_ne G' a
        (fun h : w = b ↦ hw (h ▸ (mem_layerYW2_iff.mp hb).1))
        (fun h : w = c ↦ hw (h ▸ (mem_layerZW_iff.mp hc).1))).trans
        (hpres.rightDeg_eq_of_notMem_SW hw)
    · have hnab : ¬ (u = a ∧ w = b) := fun ⟨rfl, rfl⟩ ↦ hnz (.inl ⟨ha, hb⟩)
      have hnac : ¬ (u = a ∧ w = c) := fun ⟨rfl, rfl⟩ ↦ hnz (.inr (.inr ⟨ha, hc⟩))
      rw [hingeFlipRight_adj_inl_inr]; simp only [hnab, not_false_eq_true, and_true, hnac, or_false]
      exact hpres.adj_iff_of_not_zone hnz
    · simp only [twistScore, G'']
      refine Finset.card_lt_card ⟨fun ⟨u, w⟩ hp ↦ ?_, fun hsub ↦ hne.not_adj
        (mem_filter.mp (@hsub (a, c) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hc⟩,
          (hingeFlipRight_adj_inl_inr G' a b c a c).mpr (.inr ⟨rfl, rfl⟩)⟩))).2⟩
      obtain ⟨huw, hG'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨huw, (hingeFlipRight_adj_inl_inr G' a b c u w).mpr
        (.inl ⟨hG', fun ⟨_, h⟩ ↦ (mem_layerZW_iff.mp (mem_product.mp huw).2).2 (h ▸ hb)⟩)⟩
  · let G'' := hingeFlipLeft G' b c a
    have hright_eq : rightDeg G'' = rightDeg G' := rightDeg_hingeFlipLeft hadj hne.not_adj
    have hsum_eq : (∑ u : U, leftDeg G'' u) = ∑ u : U, leftDeg G' u := by
      rw [sum_leftDeg_eq_sum_rightDeg G'', hright_eq, ← sum_leftDeg_eq_sum_rightDeg G']
    refine ⟨G'', ⟨isFFreeBipartite_hingeFlipLeft hpres.isFFreeBipartite hne.not_mem, fun u hu ↦ ?_,
      fun w hw ↦ (congrFun hright_eq w).trans (hpres.rightDeg_eq_of_notMem_SW hw),
      hsum_eq.trans hpres.sum_leftDeg_eq, fun u w hnz ↦ ?_⟩, ?_⟩
    · exact (leftDeg_hingeFlipLeft_of_ne G'
        (fun h : u = b ↦ hu (h ▸ (mem_layerYU2_iff.mp hb).1))
        (fun h : u = c ↦ hu (h ▸ (mem_layerZU_iff.mp hc).1)) a).trans
        (hpres.leftDeg_eq_of_notMem_SU hu)
    · have hnba : ¬ (u = b ∧ w = a) := fun ⟨rfl, rfl⟩ ↦ hnz (.inr (.inl ⟨hb, ha⟩))
      have hnca : ¬ (u = c ∧ w = a) := fun ⟨rfl, rfl⟩ ↦ hnz (.inr (.inr ⟨hc, ha⟩))
      rw [hingeFlipLeft_adj_inl_inr]; simp only [hnba, not_false_eq_true, and_true, hnca, or_false]
      exact hpres.adj_iff_of_not_zone hnz
    · simp only [twistScore, G'']
      refine Finset.card_lt_card ⟨fun ⟨u, w⟩ hp ↦ ?_, fun hsub ↦ hne.not_adj
        (mem_filter.mp (@hsub (c, a) (mem_filter.mpr ⟨mem_product.mpr ⟨hc, ha⟩,
          (hingeFlipLeft_adj_inl_inr G' b c a c a).mpr (.inr ⟨rfl, rfl⟩)⟩))).2⟩
      obtain ⟨huw, hG'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨huw, (hingeFlipLeft_adj_inl_inr G' b c a u w).mpr
        (.inl ⟨hG', fun ⟨h, _⟩ ↦ (mem_layerZU_iff.mp (mem_product.mp huw).1).2 (h ▸ hb)⟩)⟩

/-- **Termination of admissible downward twists**: starting from any `F`-free
bipartite graph `G`, repeated admissible downward twists terminate in an `F`-free bipartite graph
`G_L` satisfying `TwistPreserved G F u_p w_q G_L` with no remaining admissible downward twist. -/
theorem exists_terminal_downwardTwist {U W : Type*} [Fintype U] [Fintype W]
    {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (hG : IsFFreeBipartite G F) (u_p : U) (w_q : W) :
    ∃ G_L : SimpleGraph (U ⊕ W),
      TwistPreserved G F u_p w_q G_L ∧ ¬ HasAdmissibleTwist G F u_p w_q G_L := by
  classical
  have hex : ∀ (k : ℕ) (G' : SimpleGraph (U ⊕ W)),
      #(layerZU G F u_p w_q ×ˢ layerZW G F u_p w_q) - twistScore G F u_p w_q G' = k →
      TwistPreserved G F u_p w_q G' →
      ∃ G_L : SimpleGraph (U ⊕ W),
        TwistPreserved G F u_p w_q G_L ∧ ¬ HasAdmissibleTwist G F u_p w_q G_L := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro G' hk hpres
      by_cases htw : HasAdmissibleTwist G F u_p w_q G'
      · obtain ⟨G'', hpres'', hlt⟩ := exists_step_of_hasAdmissibleTwist hpres htw
        have hle := twistScore_le_card_product G F u_p w_q G''
        exact ih _ (by omega) G'' rfl hpres''
      · exact ⟨G', hpres, htw⟩
  exact hex _ G rfl (twistPreserved_refl hG u_p w_q)

/-- Left unperturbed degree sequence `C_L = deg_{G_L} - e_{u_p}`. -/
noncomputable def unperturbLeft {U W : Type*} [DecidableEq U] (C : U → ℕ) (u_p : U)
    (G_L : SimpleGraph (U ⊕ W)) : U → ℕ := fun u ↦ if u = u_p then C u_p else leftDeg G_L u
/-- Right unperturbed degree sequence `D_L = deg_{G_L} - e_{w_q}`. -/
noncomputable def unperturbRight {U W : Type*} [DecidableEq W] (D : W → ℕ) (w_q : W)
    (G_L : SimpleGraph (U ⊕ W)) : W → ℕ := fun w ↦ if w = w_q then D w_q else rightDeg G_L w

theorem leftDeg_eq_perturbSeq_unperturbLeft {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {C : U → ℕ} {u_p : U} {w_q : W}
    (hleft : leftDeg G = perturbSeq C u_p) (hpres : TwistPreserved G F u_p w_q G_L) :
    leftDeg G_L = perturbSeq (unperturbLeft C u_p G_L) u_p := by
  ext u; by_cases hu : u = u_p
  · rcases hu with rfl
    rw [hpres.leftDeg_eq_of_notMem_SU fun h ↦ (mem_layerSU_iff.mp h).1 rfl, hleft]
    simp [unperturbLeft]
  · rw [perturbSeq_of_ne _ hu]; simp [unperturbLeft, hu]

theorem rightDeg_eq_perturbSeq_unperturbRight {U W : Type*} [Fintype U] [Fintype W] [DecidableEq W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {D : W → ℕ} {u_p : U} {w_q : W}
    (hright : rightDeg G = perturbSeq D w_q) (hpres : TwistPreserved G F u_p w_q G_L) :
    rightDeg G_L = perturbSeq (unperturbRight D w_q G_L) w_q := by
  ext w; by_cases hw : w = w_q
  · rcases hw with rfl
    rw [hpres.rightDeg_eq_of_notMem_SW fun h ↦ (mem_layerSW_iff.mp h).1 rfl, hright]
    simp [unperturbRight]
  · rw [perturbSeq_of_ne _ hw]; simp [unperturbRight, hw]

private lemma card_le_sdiff_add {α : Type*} [DecidableEq α] (S T : Finset α) :
    S.card ≤ (S \ T).card + T.card :=
  (Finset.card_le_card fun x hx ↦ by
    by_cases h : x ∈ T
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)).trans (Finset.card_union_le _ _)

/-- **Region preservation under downward twists**: for any `G_L`
satisfying `TwistPreserved G F u_p w_q G_L`, the unperturbed bidegree
`(unperturbLeft C u_p G_L, unperturbRight D w_q G_L)` belongs to `basicRegion s γ₁ γ₂ δ₁ δ₂`. -/
theorem claim4_unperturbed_mem_basicRegion {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {s γ₁ γ₂ δ₁ δ₂ : ℕ} {C : U → ℕ} {D : W → ℕ}
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}
    (hmem : (C, D) ∈ basicRegion s γ₁ γ₂ δ₁ δ₂) (hG : IsFFreeBipartite G F)
    (hleft : leftDeg G = perturbSeq C u_p) (hright : rightDeg G = perturbSeq D w_q)
    (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs)
    (hpres : TwistPreserved G F u_p w_q G_L) :
    (unperturbLeft C u_p G_L, unperturbRight D w_q G_L) ∈ basicRegion s γ₁ γ₂ δ₁ δ₂ := by
  classical
  rcases mem_basicRegion_iff.mp hmem with ⟨hC_bd, hD_bd, hC_sum, hD_sum⟩
  dsimp only at hC_bd hD_bd hC_sum hD_sum
  have hPM := hG.isPartialMatching
  have hl_pert := leftDeg_eq_perturbSeq_unperturbLeft hleft hpres
  have hr_pert := rightDeg_eq_perturbSeq_unperturbRight hright hpres
  have hsum_G : ∑ u : U, leftDeg G u = s + 1 := by rw [hleft, sum_perturbSeq, hC_sum]
  have hsum_L : ∑ u : U, unperturbLeft C u_p G_L u = s := by
    have h1 : ∑ u : U, leftDeg G_L u = (∑ u : U, unperturbLeft C u_p G_L u) + 1 := by
      rw [hl_pert, sum_perturbSeq]
    linarith [hpres.sum_leftDeg_eq]
  have hsum_R : ∑ w : W, unperturbRight D w_q G_L w = s := by
    have h1 : ∑ w : W, rightDeg G_L w = (∑ w : W, unperturbRight D w_q G_L w) + 1 := by
      rw [hr_pert, sum_perturbSeq]
    linarith [hpres.sum_leftDeg_eq, sum_leftDeg_eq_sum_rightDeg G_L]
  refine mem_basicRegion_iff.mpr ⟨fun u ↦ ?_, fun w ↦ ?_, hsum_L, hsum_R⟩
  · by_cases hu_p : u = u_p
    · rcases hu_p with rfl; simpa [unperturbLeft] using hC_bd u
    · simp only [unperturbLeft, hu_p, ↓reduceIte]
      by_cases hu_SU : u ∈ layerSU G F u_p w_q
      · let Fu : Finset W := univ.filter fun w : W ↦ (u, w) ∈ F
        have hFu : Fu.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦
          hPM.1 (mem_filter.mp hw₁).2 (mem_filter.mp hw₂).2
        have hsub_lo : layerXW1 G u_p \ Fu ⊆ rightNeighbors G_L u := fun w hw ↦ by
          obtain ⟨hw1, hwnF⟩ := mem_sdiff.mp hw
          have hc : (u, w) ∈ chords F := fun hF ↦ hwnF (mem_filter.mpr ⟨mem_univ w, hF⟩)
          have hw_nSW : w ∉ layerSW G F u_p w_q := fun hwSW ↦
            (mem_layerSW_iff.mp hwSW).2.1 (mem_layerXW12_iff.mpr (.inl hw1))
          exact mem_rightNeighbors_iff.mpr
            ((hpres.adj_iff_of_notMem_SW u hw_nSW).mpr (claim2_adj_SU_XW1 hu_SU hw1 hc))
        have hXW1_card : (layerXW1 G u_p).card = C u_p + 1 := by
          rw [layerXW1, card_rightNeighbors, hleft, perturbSeq_self]
        have hlo : γ₂ ≤ leftDeg G_L u := by
          have := (Finset.card_le_card hsub_lo).trans_eq (card_rightNeighbors G_L u)
          have := card_le_sdiff_add (layerXW1 G u_p) Fu; have := (hC_bd u_p).1; omega
        let A : Finset W := layerXW12 G F u_p ∪ layerSW G F u_p w_q
        have hsub_hi : rightNeighbors G_L u ⊆ A := fun w hw ↦ by
          by_cases hw_SW : w ∈ layerSW G F u_p w_q
          · exact mem_union_right _ hw_SW
          · have hadj_G := (hpres.adj_iff_of_notMem_SW u hw_SW).mp (mem_rightNeighbors_iff.mp hw)
            have hnw_q : w ≠ w_q := fun h ↦ (mem_layerSU_iff.mp hu_SU).2.1
              (mem_layerXU12_iff.mpr (.inl (mem_layerXU1_iff.mpr (h ▸ hadj_G))))
            by_cases hw_XW12 : w ∈ layerXW12 G F u_p
            · exact mem_union_left _ hw_XW12
            · exact absurd (mem_layerSW_iff.mpr
                ⟨hnw_q, hw_XW12, fun hwY ↦ claim1_not_adj_SU_YW1 hu_SU hwY hadj_G⟩) hw_SW
        have hXU1_ne : (layerXU1 G w_q).Nonempty := by
          rw [← Finset.card_pos, layerXU1, card_leftNeighbors, hright, perturbSeq_self]; omega
        obtain ⟨xU1, hxU1⟩ := hXU1_ne
        have hxU1_ne : xU1 ≠ u_p :=
          fun h ↦ not_adj_up_wq_of_no_witnessPath9 hno9 (h ▸ mem_layerXU1_iff.mp hxU1)
        let Fx : Finset W := univ.filter fun w : W ↦ (xU1, w) ∈ F
        have hFx : Fx.card ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦
          hPM.1 (mem_filter.mp hw₁).2 (mem_filter.mp hw₂).2
        have hwq_not_A : w_q ∉ A := fun hwq ↦ (mem_union.mp hwq).elim
          (wq_notMem_layerXW12 hno9) fun hwqSW ↦ (mem_layerSW_iff.mp hwqSW).1 rfl
        have hins_sub : insert w_q (A \ Fx) ⊆ rightNeighbors G xU1 := fun w hw ↦ by
          rw [mem_rightNeighbors_iff]
          rcases mem_insert.mp hw with rfl | hw'
          · exact mem_layerXU1_iff.mp hxU1
          · obtain ⟨hwA, hwnFx⟩ := mem_sdiff.mp hw'
            have hc : (xU1, w) ∈ chords F := fun hF ↦ hwnFx (mem_filter.mpr ⟨mem_univ w, hF⟩)
            exact (mem_union.mp hwA).elim
              (fun hw12 ↦ claim2_adj_XU12_XW12 hno9 (mem_layerXU12_iff.mpr (.inl hxU1)) hw12 hc)
              fun hwSW ↦ claim2_adj_XU1_SW hxU1 hwSW hc
        have hcard_ins : (insert w_q (A \ Fx)).card = (A \ Fx).card + 1 :=
          Finset.card_insert_of_notMem fun h ↦ hwq_not_A (mem_sdiff.mp h).1
        have hxU1_deg : leftDeg G xU1 = C xU1 := by rw [hleft, perturbSeq_of_ne _ hxU1_ne]
        have hA_le : A.card ≤ γ₁ := by
          have := (Finset.card_le_card hins_sub).trans_eq (card_rightNeighbors G xU1)
          have := card_le_sdiff_add A Fx; have := (hC_bd xU1).2; omega
        exact ⟨hlo, card_rightNeighbors G_L u ▸ (Finset.card_le_card hsub_hi).trans hA_le⟩
      · rw [hpres.leftDeg_eq_of_notMem_SU hu_SU, hleft, perturbSeq_of_ne _ hu_p]; exact hC_bd u
  · by_cases hw_q : w = w_q
    · rcases hw_q with rfl; simpa [unperturbRight] using hD_bd w
    · simp only [unperturbRight, hw_q, ↓reduceIte]
      by_cases hw_SW : w ∈ layerSW G F u_p w_q
      · let Fw : Finset U := univ.filter fun u : U ↦ (u, w) ∈ F
        have hFw : Fw.card ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦
          hPM.2 (mem_filter.mp hu₁).2 (mem_filter.mp hu₂).2
        have hsub_lo : layerXU1 G w_q \ Fw ⊆ leftNeighbors G_L w := fun u hu ↦ by
          obtain ⟨hu1, hunF⟩ := mem_sdiff.mp hu
          have hc : (u, w) ∈ chords F := fun hF ↦ hunF (mem_filter.mpr ⟨mem_univ u, hF⟩)
          have hu_nSU : u ∉ layerSU G F u_p w_q := fun huSU ↦
            (mem_layerSU_iff.mp huSU).2.1 (mem_layerXU12_iff.mpr (.inl hu1))
          exact mem_leftNeighbors_iff.mpr
            ((hpres.adj_iff_of_notMem_SU hu_nSU w).mpr (claim2_adj_XU1_SW hu1 hw_SW hc))
        have hXU1_card : (layerXU1 G w_q).card = D w_q + 1 := by
          rw [layerXU1, card_leftNeighbors, hright, perturbSeq_self]
        have hlo : δ₂ ≤ rightDeg G_L w := by
          have := (Finset.card_le_card hsub_lo).trans_eq (card_leftNeighbors G_L w)
          have := card_le_sdiff_add (layerXU1 G w_q) Fw; have := (hD_bd w_q).1; omega
        let B : Finset U := layerXU12 G F w_q ∪ layerSU G F u_p w_q
        have hsub_hi : leftNeighbors G_L w ⊆ B := fun u hu ↦ by
          by_cases hu_SU : u ∈ layerSU G F u_p w_q
          · exact mem_union_right _ hu_SU
          · have hadj_G := (hpres.adj_iff_of_notMem_SU hu_SU w).mp (mem_leftNeighbors_iff.mp hu)
            have hnu_p : u ≠ u_p := fun h ↦ (mem_layerSW_iff.mp hw_SW).2.1
              (mem_layerXW12_iff.mpr (.inl (mem_layerXW1_iff.mpr (h ▸ hadj_G))))
            by_cases hu_XU12 : u ∈ layerXU12 G F w_q
            · exact mem_union_left _ hu_XU12
            · exact absurd (mem_layerSU_iff.mpr
                ⟨hnu_p, hu_XU12, fun huY ↦ claim1_not_adj_YU1_SW huY hw_SW hadj_G⟩) hu_SU
        have hXW1_ne : (layerXW1 G u_p).Nonempty := by
          rw [← Finset.card_pos, layerXW1, card_rightNeighbors, hleft, perturbSeq_self]; omega
        obtain ⟨xW1, hxW1⟩ := hXW1_ne
        have hxW1_ne : xW1 ≠ w_q :=
          fun h ↦ not_adj_up_wq_of_no_witnessPath9 hno9 (h ▸ mem_layerXW1_iff.mp hxW1)
        let Fy : Finset U := univ.filter fun u : U ↦ (u, xW1) ∈ F
        have hFy : Fy.card ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦
          hPM.2 (mem_filter.mp hu₁).2 (mem_filter.mp hu₂).2
        have hup_not_B : u_p ∉ B := fun hup ↦ (mem_union.mp hup).elim
          (up_notMem_layerXU12 hno9) fun hupSU ↦ (mem_layerSU_iff.mp hupSU).1 rfl
        have hins_sub : insert u_p (B \ Fy) ⊆ leftNeighbors G xW1 := fun u hu ↦ by
          rw [mem_leftNeighbors_iff]
          rcases mem_insert.mp hu with rfl | hu'
          · exact mem_layerXW1_iff.mp hxW1
          · obtain ⟨huB, hunFy⟩ := mem_sdiff.mp hu'
            have hc : (u, xW1) ∈ chords F := fun hF ↦ hunFy (mem_filter.mpr ⟨mem_univ u, hF⟩)
            exact (mem_union.mp huB).elim
              (fun hu12 ↦ claim2_adj_XU12_XW12 hno9 hu12 (mem_layerXW12_iff.mpr (.inl hxW1)) hc)
              fun huSU ↦ claim2_adj_SU_XW1 huSU hxW1 hc
        have hcard_ins : (insert u_p (B \ Fy)).card = (B \ Fy).card + 1 :=
          Finset.card_insert_of_notMem fun h ↦ hup_not_B (mem_sdiff.mp h).1
        have hxW1_deg : rightDeg G xW1 = D xW1 := by rw [hright, perturbSeq_of_ne _ hxW1_ne]
        have hB_le : B.card ≤ δ₁ := by
          have := (Finset.card_le_card hins_sub).trans_eq (card_leftNeighbors G xW1)
          have := card_le_sdiff_add B Fy; have := (hD_bd xW1).2; omega
        exact ⟨hlo, card_leftNeighbors G_L w ▸ (Finset.card_le_card hsub_hi).trans hB_le⟩
      · rw [hpres.rightDeg_eq_of_notMem_SW hw_SW, hright, perturbSeq_of_ne _ hw_q]; exact hD_bd w

/-! ### 4. Final Blocking Partition and Theorem `tm:main-tree` -/

/-- Third left neighbor layer `X^U_3 = Γ_{G_L}(Y^W_2) ∩ Z^U`. -/
noncomputable def layerXU3 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (G_L : SimpleGraph (U ⊕ W)) : Finset U := by
  classical exact neighborFinsetU G_L (layerYW2 G F u_p w_q) ∩ layerZU G F u_p w_q
/-- Third right neighbor layer `X^W_3 = Γ_{G_L}(Y^U_2) ∩ Z^W`. -/
noncomputable def layerXW3 {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (G_L : SimpleGraph (U ⊕ W)) : Finset W := by
  classical exact neighborFinsetW G_L (layerYU2 G F u_p w_q) ∩ layerZW G F u_p w_q
/-- Final left remainder block `R^U = Z^U \ X^U_3`. -/
noncomputable def layerRU {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (G_L : SimpleGraph (U ⊕ W)) : Finset U := by
  classical exact layerZU G F u_p w_q \ layerXU3 G F u_p w_q G_L
/-- Final right remainder block `R^W = Z^W \ X^W_3`. -/
noncomputable def layerRW {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) (u_p : U) (w_q : W) (G_L : SimpleGraph (U ⊕ W)) : Finset W := by
  classical exact layerZW G F u_p w_q \ layerXW3 G F u_p w_q G_L

@[simp] theorem mem_layerXU3_iff {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q : W} :
    u ∈ layerXU3 G F u_p w_q G_L ↔
      (∃ w ∈ layerYW2 G F u_p w_q, G_L.Adj (.inl u) (.inr w)) ∧ u ∈ layerZU G F u_p w_q := by
  classical simp [layerXU3]
@[simp] theorem mem_layerXW3_iff {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q w : W} :
    w ∈ layerXW3 G F u_p w_q G_L ↔
      (∃ u ∈ layerYU2 G F u_p w_q, G_L.Adj (.inl u) (.inr w)) ∧ w ∈ layerZW G F u_p w_q := by
  classical simp [layerXW3]
@[simp] theorem mem_layerRU_iff {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q : W} :
    u ∈ layerRU G F u_p w_q G_L ↔ u ∈ layerZU G F u_p w_q ∧ u ∉ layerXU3 G F u_p w_q G_L := by
  classical simp [layerRU]
@[simp] theorem mem_layerRW_iff {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q w : W} :
    w ∈ layerRW G F u_p w_q G_L ↔ w ∈ layerZW G F u_p w_q ∧ w ∉ layerXW3 G F u_p w_q G_L := by
  classical simp [layerRW]

/-- Maximality after downward twists, first part: when no admissible downward twist remains,
every chord in `Z^U × X^W_3` is an edge of `G_L`. -/
theorem adj_layerZU_layerXW3_of_not_hasAdmissibleTwist {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hterm : ¬ HasAdmissibleTwist G F u_p w_q G_L) (hu : u ∈ layerZU G F u_p w_q)
    (hw : w ∈ layerXW3 G F u_p w_q G_L) (hc : (u, w) ∈ chords F) : G_L.Adj (.inl u) (.inr w) := by
  by_contra hnadj; obtain ⟨⟨b, hb, hadj⟩, hwZ⟩ := mem_layerXW3_iff.mp hw
  exact hterm (.inr ⟨w, b, u, hwZ, hb, hu, hadj, ⟨hc, hnadj⟩⟩)

/-- Maximality after downward twists, second part: when no admissible downward twist remains,
every chord in `X^U_3 × Z^W` is an edge of `G_L`. -/
theorem adj_layerXU3_layerZW_of_not_hasAdmissibleTwist {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hterm : ¬ HasAdmissibleTwist G F u_p w_q G_L) (hu : u ∈ layerXU3 G F u_p w_q G_L)
    (hw : w ∈ layerZW G F u_p w_q) (hc : (u, w) ∈ chords F) : G_L.Adj (.inl u) (.inr w) := by
  by_contra hnadj; obtain ⟨⟨b, hb, hadj⟩, huZ⟩ := mem_layerXU3_iff.mp hu
  exact hterm (.inl ⟨u, b, w, huZ, hb, hw, hadj, ⟨hc, hnadj⟩⟩)

/-- Disjointness of terminal remainder, first part: `[Y^U_2 × R^W] ∩ E(G_L) = ∅`. -/
theorem not_adj_layerYU2_layerRW {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hu : u ∈ layerYU2 G F u_p w_q) (hw : w ∈ layerRW G F u_p w_q G_L) :
    ¬ G_L.Adj (.inl u) (.inr w) := fun hadj ↦
  (mem_layerRW_iff.mp hw).2 (mem_layerXW3_iff.mpr ⟨⟨u, hu, hadj⟩, (mem_layerRW_iff.mp hw).1⟩)

/-- Disjointness of terminal remainder, second part: `[R^U × Y^W_2] ∩ E(G_L) = ∅`. -/
theorem not_adj_layerRU_layerYW2 {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p u : U} {w_q w : W}
    (hu : u ∈ layerRU G F u_p w_q G_L) (hw : w ∈ layerYW2 G F u_p w_q) :
    ¬ G_L.Adj (.inl u) (.inr w) := fun hadj ↦
  (mem_layerRU_iff.mp hu).2 (mem_layerXU3_iff.mpr ⟨⟨w, hw, hadj⟩, (mem_layerRU_iff.mp hu).1⟩)

/-- Explicit `BipartiteBlockingConfig` on a terminal downward-twist graph `G_L`. -/
noncomputable def finalBlockingConfig {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}
    (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs)
    (hpres : TwistPreserved G F u_p w_q G_L) (hterm : ¬ HasAdmissibleTwist G F u_p w_q G_L) :
    BipartiteBlockingConfig G_L F u_p w_q := by
  classical exact
  { XU := layerXU12 G F w_q ∪ layerXU3 G F u_p w_q G_L
    YU := layerYU1 G F u_p ∪ layerYU2 G F u_p w_q
    RU := layerRU G F u_p w_q G_L
    XW := layerXW12 G F u_p ∪ layerXW3 G F u_p w_q G_L
    YW := layerYW1 G F w_q ∪ layerYW2 G F u_p w_q
    RW := layerRW G F u_p w_q G_L
    up_notMem_XU := fun h ↦ (mem_union.mp h).elim (up_notMem_layerXU12 hno9)
      fun h3 ↦ (mem_layerSU_iff.mp (mem_layerZU_iff.mp (mem_layerXU3_iff.mp h3).2).1).1 rfl
    up_notMem_YU := fun h ↦ (mem_union.mp h).elim (up_notMem_layerYU1 G F u_p)
      fun h2 ↦ (mem_layerSU_iff.mp (mem_layerYU2_iff.mp h2).1).1 rfl
    up_notMem_RU := fun h ↦
      (mem_layerSU_iff.mp (mem_layerZU_iff.mp (mem_layerRU_iff.mp h).1).1).1 rfl
    disjoint_XU_YU := Finset.disjoint_left.mpr fun u huX huY ↦ by
      rcases mem_union.mp huX with hu12 | hu3
      · exact (mem_union.mp huY).elim (Finset.disjoint_left.mp (disjoint_layerXU12_layerYU1 hno9)
          hu12) fun huY2 ↦ (mem_layerSU_iff.mp (mem_layerYU2_iff.mp huY2).1).2.1 hu12
      · have huZ := (mem_layerXU3_iff.mp hu3).2
        exact (mem_union.mp huY).elim (fun huY1 ↦ (mem_layerSU_iff.mp (mem_layerZU_iff.mp huZ).1
          ).2.2 huY1) (mem_layerZU_iff.mp huZ).2
    disjoint_XU_RU := Finset.disjoint_left.mpr fun u huX huR ↦ by
      obtain ⟨huZ, hun3⟩ := mem_layerRU_iff.mp huR
      exact (mem_union.mp huX).elim (mem_layerSU_iff.mp (mem_layerZU_iff.mp huZ).1).2.1 hun3
    disjoint_YU_RU := Finset.disjoint_left.mpr fun u huY huR ↦ by
      have huZ := (mem_layerRU_iff.mp huR).1
      exact (mem_union.mp huY).elim
        (mem_layerSU_iff.mp (mem_layerZU_iff.mp huZ).1).2.2 (mem_layerZU_iff.mp huZ).2
    cover_U := fun u ↦ by
      if hup : u = u_p then exact .inl hup else
      if hu12 : u ∈ layerXU12 G F w_q then exact .inr (.inl (mem_union_left _ hu12)) else
      if huY1 : u ∈ layerYU1 G F u_p then exact .inr (.inr (.inl (mem_union_left _ huY1))) else
      if huY2 : u ∈ layerYU2 G F u_p w_q then exact .inr (.inr (.inl (mem_union_right _ huY2))) else
      if hu3 : u ∈ layerXU3 G F u_p w_q G_L then exact .inr (.inl (mem_union_right _ hu3)) else
      exact .inr (.inr (.inr (mem_layerRU_iff.mpr
        ⟨mem_layerZU_iff.mpr ⟨mem_layerSU_iff.mpr ⟨hup, hu12, huY1⟩, huY2⟩, hu3⟩)))
    wq_notMem_XW := fun h ↦ (mem_union.mp h).elim (wq_notMem_layerXW12 hno9)
      fun h3 ↦ (mem_layerSW_iff.mp (mem_layerZW_iff.mp (mem_layerXW3_iff.mp h3).2).1).1 rfl
    wq_notMem_YW := fun h ↦ (mem_union.mp h).elim (wq_notMem_layerYW1 G F w_q)
      fun h2 ↦ (mem_layerSW_iff.mp (mem_layerYW2_iff.mp h2).1).1 rfl
    wq_notMem_RW := fun h ↦
      (mem_layerSW_iff.mp (mem_layerZW_iff.mp (mem_layerRW_iff.mp h).1).1).1 rfl
    disjoint_XW_YW := Finset.disjoint_left.mpr fun w hwX hwY ↦ by
      rcases mem_union.mp hwX with hw12 | hw3
      · exact (mem_union.mp hwY).elim (Finset.disjoint_left.mp (disjoint_layerXW12_layerYW1 hno9)
          hw12) fun hwY2 ↦ (mem_layerSW_iff.mp (mem_layerYW2_iff.mp hwY2).1).2.1 hw12
      · have hwZ := (mem_layerXW3_iff.mp hw3).2
        exact (mem_union.mp hwY).elim (fun hwY1 ↦ (mem_layerSW_iff.mp (mem_layerZW_iff.mp hwZ).1
          ).2.2 hwY1) (mem_layerZW_iff.mp hwZ).2
    disjoint_XW_RW := Finset.disjoint_left.mpr fun w hwX hwR ↦ by
      obtain ⟨hwZ, hwn3⟩ := mem_layerRW_iff.mp hwR
      exact (mem_union.mp hwX).elim (mem_layerSW_iff.mp (mem_layerZW_iff.mp hwZ).1).2.1 hwn3
    disjoint_YW_RW := Finset.disjoint_left.mpr fun w hwY hwR ↦ by
      have hwZ := (mem_layerRW_iff.mp hwR).1
      exact (mem_union.mp hwY).elim
        (mem_layerSW_iff.mp (mem_layerZW_iff.mp hwZ).1).2.2 (mem_layerZW_iff.mp hwZ).2
    cover_W := fun w ↦ by
      if hwq : w = w_q then exact .inl hwq else
      if hw12 : w ∈ layerXW12 G F u_p then exact .inr (.inl (mem_union_left _ hw12)) else
      if hwY1 : w ∈ layerYW1 G F w_q then exact .inr (.inr (.inl (mem_union_left _ hwY1))) else
      if hwY2 : w ∈ layerYW2 G F u_p w_q then exact .inr (.inr (.inl (mem_union_right _ hwY2))) else
      if hw3 : w ∈ layerXW3 G F u_p w_q G_L then exact .inr (.inl (mem_union_right _ hw3)) else
      exact .inr (.inr (.inr (mem_layerRW_iff.mpr
        ⟨mem_layerZW_iff.mpr ⟨mem_layerSW_iff.mpr ⟨hwq, hw12, hwY1⟩, hwY2⟩, hw3⟩)))
    adj_XU_XW := fun u w hu hw hc ↦ by
      rcases mem_union.mp hu with hu12 | hu3
      · have hu_nSU : u ∉ layerSU G F u_p w_q := fun h ↦ (mem_layerSU_iff.mp h).2.1 hu12
        exact (hpres.adj_iff_of_notMem_SU hu_nSU w).mpr <| (mem_union.mp hw).elim
          (fun hw12 ↦ claim2_adj_XU12_XW12 hno9 hu12 hw12 hc)
          fun hw3 ↦ claim3_adj_XU12_ZW hu12 (mem_layerXW3_iff.mp hw3).2 hc
      · rcases mem_union.mp hw with hw12 | hw3
        · exact (hpres.adj_iff_of_notMem_SW u fun h ↦ (mem_layerSW_iff.mp h).2.1 hw12).mpr
            (claim3_adj_ZU_XW12 (mem_layerXU3_iff.mp hu3).2 hw12 hc)
        · exact adj_layerZU_layerXW3_of_not_hasAdmissibleTwist hterm (mem_layerXU3_iff.mp hu3).2
            hw3 hc
    adj_XU_RW := fun u w hu hw hc ↦ by
      have hwZ := (mem_layerRW_iff.mp hw).1
      exact (mem_union.mp hu).elim
        (fun hu12 ↦ (hpres.adj_iff_of_notMem_SU (fun h ↦ (mem_layerSU_iff.mp h).2.1 hu12) w).mpr
          (claim3_adj_XU12_ZW hu12 hwZ hc))
        fun hu3 ↦ adj_layerXU3_layerZW_of_not_hasAdmissibleTwist hterm hu3 hwZ hc
    adj_RU_XW := fun u w hu hw hc ↦ by
      have huZ := (mem_layerRU_iff.mp hu).1
      exact (mem_union.mp hw).elim
        (fun hw12 ↦ (hpres.adj_iff_of_notMem_SW u fun h ↦ (mem_layerSW_iff.mp h).2.1 hw12).mpr
          (claim3_adj_ZU_XW12 huZ hw12 hc))
        fun hw3 ↦ adj_layerZU_layerXW3_of_not_hasAdmissibleTwist hterm huZ hw3 hc
    nonEdge_YU_YW := fun u w hu hw hc ↦ ⟨hc, by
      rcases mem_union.mp hu with huY1 | huY2
      · rw [hpres.adj_iff_of_notMem_SU (fun h ↦ (mem_layerSU_iff.mp h).2.2 huY1) w]
        exact (mem_union.mp hw).elim (claim1_not_adj_YU1_YW1 hno9 huY1)
          fun hwY2 ↦ claim1_not_adj_YU1_SW huY1 (mem_layerYW2_iff.mp hwY2).1
      · rcases mem_union.mp hw with hwY1 | hwY2
        · rw [hpres.adj_iff_of_notMem_SW u fun h ↦ (mem_layerSW_iff.mp h).2.2 hwY1]
          exact claim1_not_adj_SU_YW1 (mem_layerYU2_iff.mp huY2).1 hwY1
        · rw [hpres.adj_iff_on_YU2_YW2 huY2 hwY2]; exact claim3_not_adj_YU2_YW2 hno9 huY2 hwY2⟩
    nonEdge_YU_RW := fun u w hu hw hc ↦ ⟨hc, by
      rcases mem_union.mp hu with huY1 | huY2
      · rw [hpres.adj_iff_of_notMem_SU (fun h ↦ (mem_layerSU_iff.mp h).2.2 huY1) w]
        exact claim1_not_adj_YU1_SW huY1 (mem_layerZW_iff.mp (mem_layerRW_iff.mp hw).1).1
      · exact not_adj_layerYU2_layerRW huY2 hw⟩
    nonEdge_RU_YW := fun u w hu hw hc ↦ ⟨hc, by
      rcases mem_union.mp hw with hwY1 | hwY2
      · rw [hpres.adj_iff_of_notMem_SW u fun h ↦ (mem_layerSW_iff.mp h).2.2 hwY1]
        exact claim1_not_adj_SU_YW1 (mem_layerZU_iff.mp (mem_layerRU_iff.mp hu).1).1 hwY1
      · exact not_adj_layerRU_layerYW2 hu hwY2⟩
    neighbor_up_subset_XW := fun w hadj ↦ mem_union_left _ (mem_layerXW12_iff.mpr (.inl
      (mem_layerXW1_iff.mpr ((hpres.adj_iff_of_notMem_SU (fun h ↦ (mem_layerSU_iff.mp h).1 rfl)
        w).mp hadj))))
    neighbor_wq_subset_XU := fun u hadj ↦ mem_union_left _ (mem_layerXU12_iff.mpr (.inl
      (mem_layerXU1_iff.mpr ((hpres.adj_iff_of_notMem_SW u fun h ↦ (mem_layerSW_iff.mp h).1 rfl
        ).mp hadj)))) }

/-- Any terminal downward-twist graph `G_L` admits a bipartite blocking configuration with respect
to `(u_p, w_q)`. -/
theorem hasBipartiteBlocking_of_terminal_downwardTwist {U W : Type*} [Fintype U] [Fintype W]
    {G G_L : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}
    (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs)
    (hpres : TwistPreserved G F u_p w_q G_L) (hterm : ¬ HasAdmissibleTwist G F u_p w_q G_L) :
    HasBipartiteBlocking G_L F u_p w_q := ⟨finalBlockingConfig hno9 hpres hterm⟩

/-- **The short-witness-path theorem (polymorphic `basicRegion` form)**: if `(C, D)` belongs to
`basicRegion s γ₁ γ₂ δ₁ δ₂`, `G` is an `F`-free bipartite realization of
`(perturbSeq C u_p, perturbSeq D w_q)`, and `(G, F)` has no `9`-witness path from `u_p` to `w_q`,
then `basicRegion s γ₁ γ₂ δ₁ δ₂` is not fully `F`-free graphic. -/
theorem not_isFullyFFreeGraphicOn_basicRegion_of_no_witnessPath9 {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {s γ₁ γ₂ δ₁ δ₂ : ℕ}
    {C : U → ℕ} {D : W → ℕ} {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}
    (hmem : (C, D) ∈ basicRegion s γ₁ γ₂ δ₁ δ₂) (hG : IsFFreeBipartite G F)
    (hleft : leftDeg G = perturbSeq C u_p) (hright : rightDeg G = perturbSeq D w_q)
    (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    ¬ IsFullyFFreeGraphicOn (basicRegion s γ₁ γ₂ δ₁ δ₂) F := by
  obtain ⟨G_L, hpres, hterm⟩ := exists_terminal_downwardTwist hG u_p w_q
  have hmem_L := claim4_unperturbed_mem_basicRegion hmem hG hleft hright hno9 hpres
  have hnot_graphic := not_isFFreeGraphic_of_hasBipartiteBlocking hpres.isFFreeBipartite
    (hasBipartiteBlocking_of_terminal_downwardTwist hno9 hpres hterm)
    (leftDeg_eq_perturbSeq_unperturbLeft hleft hpres)
    (rightDeg_eq_perturbSeq_unperturbRight hright hpres)
  exact fun hfull ↦ hnot_graphic (hfull _ hmem_L)

/-- **Positive contrapositive of the short-witness-path theorem (polymorphic `basicRegion` form)**:
when `basicRegion s γ₁ γ₂ δ₁ δ₂` is fully `F`-free graphic and `(C, D)` lies in that region, every
`G ∈ fFreeRealizations (perturbSeq C u_p) (perturbSeq D w_q) F` admits an edge-abundant alternating
path of length at most `9` from `u_p` to `w_q`. -/
theorem exists_witnessPath9_of_isFullyFFreeGraphicOn_basicRegion {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {s γ₁ γ₂ δ₁ δ₂ : ℕ}
    {C : U → ℕ} {D : W → ℕ} {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}
    (hfull : IsFullyFFreeGraphicOn (basicRegion s γ₁ γ₂ δ₁ δ₂) F)
    (hmem : (C, D) ∈ basicRegion s γ₁ γ₂ δ₁ δ₂)
    (hG : G ∈ fFreeRealizations (perturbSeq C u_p) (perturbSeq D w_q) F) :
    ∃ pairs : List (U × W), IsWitnessPath G F 9 u_p w_q pairs := by
  by_contra hno; obtain ⟨hGF, hleft, hright⟩ := mem_fFreeRealizations_iff.mp hG
  exact not_isFullyFFreeGraphicOn_basicRegion_of_no_witnessPath9
    hmem hGF hleft hright (fun pairs hp ↦ hno ⟨pairs, hp⟩) hfull

/-- **The short-witness-path theorem (`basicFFreeRegion` form on `Fin n` and `Fin m`)**: if `(C, D)`
lies in `basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F`, `G` is an `F`-free bipartite graph with bidegree
`(perturbSeq C u_p, perturbSeq D w_q)`, and there is no edge-abundant alternating path of length at
most `9` from `u_p` to `w_q`, then `basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F` is not fully `F`-free
graphic. -/
theorem not_isFullyFFreeGraphicOn_basicFFreeRegion_of_no_witnessPath9
    {s n γ₁ γ₂ m δ₁ δ₂ : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin m)} {F : Set (Fin n × Fin m)} {u_p : Fin n} {w_q : Fin m}
    (hmem : (C, D) ∈ basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F) (hG : IsFFreeBipartite G F)
    (hleft : leftDeg G = perturbSeq C u_p) (hright : rightDeg G = perturbSeq D w_q)
    (hno9 : ∀ pairs, ¬ IsWitnessPath G F 9 u_p w_q pairs) :
    ¬ IsFullyFFreeGraphicOn (basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F) F := by
  obtain ⟨hγ, hδ, hbip⟩ := hmem
  rw [basicFFreeRegion_eq_basicBipartiteRegion hγ hδ F, basicBipartiteRegion_eq_basicRegion]
  exact not_isFullyFFreeGraphicOn_basicRegion_of_no_witnessPath9 hbip hG hleft hright hno9

/-- **Positive contrapositive of the short-witness-path theorem (`basicFFreeRegion` form)**: when
`basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F` is fully `F`-free graphic and `(C, D)` belongs to it, every
`G ∈ fFreeRealizations (perturbSeq C u_p) (perturbSeq D w_q) F` contains a `9`-witness path from
`u_p` to `w_q`. -/
theorem exists_witnessPath9_of_isFullyFFreeGraphicOn_basicFFreeRegion
    {s n γ₁ γ₂ m δ₁ δ₂ : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin m)} {F : Set (Fin n × Fin m)} {u_p : Fin n} {w_q : Fin m}
    (hfull : IsFullyFFreeGraphicOn (basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F) F)
    (hmem : (C, D) ∈ basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F)
    (hG : G ∈ fFreeRealizations (perturbSeq C u_p) (perturbSeq D w_q) F) :
    ∃ pairs : List (Fin n × Fin m), IsWitnessPath G F 9 u_p w_q pairs := by
  by_contra hno; obtain ⟨hGF, hleft, hright⟩ := mem_fFreeRealizations_iff.mp hG
  exact not_isFullyFFreeGraphicOn_basicFFreeRegion_of_no_witnessPath9
    hmem hGF hleft hright (fun pairs hp ↦ hno ⟨pairs, hp⟩) hfull

/-- **Bipartite specialization (`F = ∅`) of the short-witness-path theorem**: if `(C, D)` belongs to
`basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` and `G` is a bipartite realization of
`(perturbSeq C u_p, perturbSeq D w_q)` with no `9`-witness path from `u_p` to `w_q`, then
`basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` is not fully bipartite graphic. -/
theorem not_isFullyBipartiteGraphic_basicBipartiteRegion_of_no_witnessPath9
    {s n γ₁ γ₂ m δ₁ δ₂ : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin m)} {u_p : Fin n} {w_q : Fin m}
    (hmem : (C, D) ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) (hG : IsBipartiteOn G)
    (hleft : leftDeg G = perturbSeq C u_p) (hright : rightDeg G = perturbSeq D w_q)
    (hno9 : ∀ pairs, ¬ IsWitnessPath G ∅ 9 u_p w_q pairs) :
    ¬ IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) := by
  rw [← isFullyFFreeGraphicOn_empty_right, basicBipartiteRegion_eq_basicRegion]
  exact not_isFullyFFreeGraphicOn_basicRegion_of_no_witnessPath9 hmem
    ((isFFreeBipartite_empty_iff G).mpr hG) hleft hright hno9

/-- **Positive bipartite specialization (`F = ∅`) of the short-witness-path theorem**: when
`basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` is fully bipartite graphic and `(C, D)` belongs to it,
every `G ∈ bipartiteRealizations (perturbSeq C u_p) (perturbSeq D w_q)` contains a `9`-witness path
from `u_p` to `w_q`. -/
theorem exists_witnessPath9_of_isFullyBipartiteGraphic_basicBipartiteRegion
    {s n γ₁ γ₂ m δ₁ δ₂ : ℕ} {C : Fin n → ℕ} {D : Fin m → ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin m)} {u_p : Fin n} {w_q : Fin m}
    (hfull : IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂))
    (hmem : (C, D) ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂)
    (hG : G ∈ bipartiteRealizations (perturbSeq C u_p) (perturbSeq D w_q)) :
    ∃ pairs : List (Fin n × Fin m), IsWitnessPath G ∅ 9 u_p w_q pairs := by
  rw [← isFullyFFreeGraphicOn_empty_right, basicBipartiteRegion_eq_basicRegion] at hfull
  rw [← fFreeRealizations_empty] at hG
  exact exists_witnessPath9_of_isFullyFFreeGraphicOn_basicRegion hfull hmem hG

end Papers.arxiv_2610_35777
