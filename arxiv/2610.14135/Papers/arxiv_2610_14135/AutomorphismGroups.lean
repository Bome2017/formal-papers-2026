module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.EdgePreservation
public import Papers.arxiv_2610_14135.KernelClassification
public import Papers.arxiv_2610_14135.OrderedCuts
public import Papers.arxiv_2610_14135.Reconstruction
public import PaperLib.Combinatorics.SimpleGraph.BoxProductAut
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Automorphism Groups, Isomorphism Normal Form, and Paper Recalls

Formalization under standard Lean axioms of Section 10 ("Automorphism groups and isomorphism normal
form"), Theorems `\label{thm:all}`, and `\label{thm:groups}`, the `C_4`
order-`4` sharpness example, and 1-to-1 paper-namespace recalls of theorems proved directly in
`PaperLib/` for Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs*
(`arXiv:2610.14135v1`, `Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- **Paper recalls from `PaperLib/`**:
  `tokenGraph_degree_eq`, `tokenGraph_codeg_shared_eq`, `tokenGraph_codeg_disjoint_eq`,
  `tokenGraph_edist_tokenEdgeStar_eq`, `tokenGraph_dist_tokenEdgeStar_eq`,
  `tokenGraph_connected_iff`, `tokenGraph_fourCycle_dichotomy`, `pairMap_faithfulness`,
  `iso_boxProd_of_affineParallelogram`, `twoTokenGraph_reconstruction_thm`.
- **Factorization & intersection (Section 10)**:
  `twoTokenGraph_aut_factorization`, `setwiseEdgeStabilizer_eq_top`, `edgeStateKernel_normal`,
  `edgeStateKernel_inf_induced`.
- **Mutual exclusivity & subgroup decompositions**:
  `switchSubgroup_normal`, `aut_twoTokenGraph_cut_decomposition`,
  `aut_twoTokenGraph_product_decomposition`, `aut_twoTokenGraph_rigid_decomposition`,
  `aut_twoTokenGraph_cut_mulEquiv`, `natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty`,
  `natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty_sum`,
  `aut_twoTokenGraph_product_mulEquiv`, `natCard_aut_twoTokenGraph_of_piBoxProd`,
  `aut_twoTokenGraph_rigid_mulEquiv`, `natCard_aut_twoTokenGraph_of_rigid`,
  `aut_twoTokenGraph_classification`.
- **Isomorphism normal form**:
  `twoTokenGraph_iso_normal_form`, `twoTokenGraph_iso_normal_form_unique_of_rigid`.
- **Order-`4` `C_4` sharpness**:
  `cycleGraph_four_twoTokenGraph_iso_completeBipartite`,
  `natCard_aut_twoTokenGraph_cycleGraph_four`, `natCard_aut_cycleGraph_four`,
  `cycleGraph_four_componentSwitch_not_commute`.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

universe u

/-! ### 1. Paper-Namespace Recalls of `PaperLib` Results -/

section Recalls

/-- Recall of `\eqref{eq:degrees}`: degree of `tokenPair hxy` in `G.twoTokenGraph`. -/
theorem tokenGraph_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.twoTokenGraph.Adj] {x y : V} (hxy : x ≠ y) :
    G.twoTokenGraph.degree (tokenPair hxy) =
      G.degree x + G.degree y - if G.Adj x y then 2 else 0 :=
  degree_twoTokenGraph_tokenPair G hxy

/-- Recall of `\eqref{eq:degrees}`: shared-vertex codegree identity in `G.twoTokenGraph`. -/
theorem tokenGraph_codeg_shared_eq {V : Type*} (G : SimpleGraph V) {x y s : V} (hxy : x ≠ y)
    (hxs : x ≠ s) (hys : y ≠ s) :
    (G.twoTokenGraph.commonNeighbors (tokenPair hxs) (tokenPair hys)).ncard =
      (G.commonNeighbors x y).ncard :=
  ncard_commonNeighbors_twoTokenGraph_tokenPair_shared G hxy hxs hys

/-- Recall of `\eqref{eq:disjoint}`: disjoint-pair codegree identity in `G.twoTokenGraph`. -/
theorem tokenGraph_codeg_disjoint_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) :
    (G.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard =
      2 * ((if G.Adj a c ∧ G.Adj b d then 1 else 0) +
        (if G.Adj a d ∧ G.Adj b c then 1 else 0)) :=
  ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hab hcd hac had hbc hbd

/-- Recall of `\label{lem:connectivity}`: extended distance from `xy` to the edge star
`G.tokenEdgeStar t`. -/
theorem tokenGraph_edist_tokenEdgeStar_eq {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {x y : V} (hxy : x ≠ y) (t : V) :
    (⨅ w ∈ G.tokenEdgeStar t, G.twoTokenGraph.edist (tokenPair hxy) w) =
      ((G.dist x t + G.dist y t - 1 : ℕ) : ℕ∞) :=
  hG.iInf_edist_tokenPair_tokenEdgeStar hxy t

/-- Recall of `\label{lem:connectivity}`: shortest-path distance from `xy` to
`G.tokenEdgeStar t`. -/
theorem tokenGraph_dist_tokenEdgeStar_eq {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {x y : V} (hxy : x ≠ y) (t : V) :
    sInf (G.twoTokenGraph.dist (tokenPair hxy) '' G.tokenEdgeStar t) =
      G.dist x t + G.dist y t - 1 :=
  hG.sInf_dist_tokenPair_tokenEdgeStar hxy t

/-- Recall of `\label{lem:connectivity}`: `G.twoTokenGraph` is connected iff `G` is connected
for finite graphs of order at least `3`. -/
theorem tokenGraph_connected_iff {V : Type*} (G : SimpleGraph V) (hcard : 3 ≤ Nat.card V) :
    G.twoTokenGraph.Connected ↔ G.Connected :=
  G.twoTokenGraph_connected_iff hcard

/-- Recall of `\label{lem:token-square-types}`: codegree-two four-cycle dichotomy in
`G.twoTokenGraph`. -/
theorem tokenGraph_fourCycle_dichotomy {V : Type*} (G : SimpleGraph V)
    {P₀ P₁ P₂ P₃ : {s : Finset V // s.card = 2}}
    (h₀₂ : P₀ ≠ P₂) (h₁₃ : P₁ ≠ P₃)
    (h₀₁ : G.twoTokenGraph.Adj P₀ P₁) (h₁₂ : G.twoTokenGraph.Adj P₁ P₂)
    (h₂₃ : G.twoTokenGraph.Adj P₂ P₃) (h₃₀ : G.twoTokenGraph.Adj P₃ P₀)
    (hc₀₂ : (G.twoTokenGraph.commonNeighbors P₀ P₂).ncard = 2)
    (hc₁₃ : (G.twoTokenGraph.commonNeighbors P₁ P₃).ncard = 2) :
    (∃ r : V, r ∈ P₀.1 ∧ r ∈ P₁.1 ∧ r ∈ P₂.1 ∧ r ∈ P₃.1) ∨
      (∃ (x y r s : V) (hxr : x ≠ r) (hxs : x ≠ s) (hyr : y ≠ r) (hys : y ≠ s),
        x ≠ y ∧ r ≠ s ∧ G.Adj x y ∧ G.Adj r s ∧
          P₀ = tokenPair hxr ∧ P₁ = tokenPair hxs ∧
          P₂ = tokenPair hys ∧ P₃ = tokenPair hyr) :=
  G.twoTokenGraph_fourCycle_dichotomy h₀₂ h₁₃ h₀₁ h₁₂ h₂₃ h₃₀ hc₀₂ hc₁₃

/-- Recall of `\eqref{eq:pair-map-faithfulness}`: `σ.twoToken (vx) ∩ σ.twoToken (vy) = {σ v}`. -/
theorem pairMap_faithfulness {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    {v x y : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    (((σ.twoToken (tokenPair hvx)).1 : Set W) ∩ ((σ.twoToken (tokenPair hvy)).1 : Set W)) =
      {σ v} :=
  coe_twoToken_inter_eq_singleton σ hvx hvy hxy

/-- Recall of `\label{lem:distance-product}`: affine Cartesian-product criterion. -/
theorem iso_boxProd_of_affineParallelogram {V : Type u} {Γ : SimpleGraph V} [Finite V]
    (hconn : Γ.Connected)
    (r : ∀ v : V, Γ.neighborSet v → Γ.neighborSet v → Prop)
    (hr_equiv : ∀ v, Equivalence (r v))
    (hr_two : ∀ v (a b c : Γ.neighborSet v), r v a b ∨ r v a c ∨ r v b c)
    (hr_nontriv : ∃ (v : V) (a b : Γ.neighborSet v), ¬ r v a b)
    {Λ : Type*} [AddCommGroup Λ] [IsAddTorsionFree Λ]
    (F : V → Λ) (hF : Function.Injective F)
    (hr_para : ∀ (v : V) (x y : Γ.neighborSet v), ¬ r v x y →
      ∃ (z : V) (hx : Γ.Adj x.1 z) (hy : Γ.Adj y.1 z), z ≠ v ∧
        ¬ r x.1 ⟨v, x.2.symm⟩ ⟨z, hx⟩ ∧ ¬ r z ⟨x.1, hx.symm⟩ ⟨y.1, hy.symm⟩ ∧
        ¬ r y.1 ⟨z, hy⟩ ⟨v, y.2.symm⟩ ∧ F v + F z = F x.1 + F y.1) :
    ∃ (color : Γ.edgeSet → Bool) (A B : Type u)
      (GA : SimpleGraph A) (GB : SimpleGraph B) (ψ : GA □ GB ≃g Γ),
      (GA.Connected ∧ Nontrivial A ∧ GB.Connected ∧ Nontrivial B) ∧
      (∀ (v : V) (x y : Γ.neighborSet v),
        r v x y ↔ color ⟨s(v, x.1), x.2⟩ = color ⟨s(v, y.1), y.2⟩) ∧
      (∀ e : (GA □ GB).edgeSet,
        (color (ψ.mapEdgeSet e) = false ↔
          ∃ a₁ a₂ b, GA.Adj a₁ a₂ ∧ e.1 = s((a₁, b), (a₂, b))) ∧
        (color (ψ.mapEdgeSet e) = true ↔
          ∃ a b₁ b₂, GB.Adj b₁ b₂ ∧ e.1 = s((a, b₁), (a, b₂)))) ∧
      (∀ (v : V) (x y : Γ.neighborSet v), ¬ r v x y →
        ¬ Γ.Adj x.1 y.1 ∧ (∃! z : V, z ≠ v ∧ Γ.Adj x.1 z ∧ Γ.Adj y.1 z) ∧
        (∀ (z : V) (hx : Γ.Adj x.1 z) (hy : Γ.Adj y.1 z), z ≠ v →
          ¬ Γ.Adj v z ∧ color ⟨s(v, x.1), x.2⟩ = color ⟨s(y.1, z), hy⟩ ∧
          color ⟨s(v, y.1), y.2⟩ = color ⟨s(x.1, z), hx⟩)) :=
  exists_iso_boxProd_of_affineParallelogram hconn r hr_equiv hr_two hr_nontriv F hF hr_para

/-- Recall of `\label{thm:all}`: general two-token graph reconstruction theorem for finite simple
graphs of order at least `3`. -/
theorem twoTokenGraph_reconstruction_thm {U V : Type*} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V}
    (hU : 3 ≤ Nat.card U) (hV : 3 ≤ Nat.card V)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) : Nonempty (G ≃g H) :=
  twoTokenGraph_reconstruction hU hV hiso

end Recalls

/-! ### 2. Factorization, Normality of `K_E(G)`, and Intersection with `Aut(G)^(2)` -/

section Factorization

variable {V : Type*}

private lemma finite_cutComponentPair_local [Finite V] (G : SimpleGraph V) :
    Finite (CutComponentPair G) := by
  have _ : Finite (Sym2 V) := Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2))
    (Sym2.ind fun x y ↦ ⟨(x, y), rfl⟩)
  have _ : Finite {s : Finset V // s.card = 2} := Finite.of_equiv _ (offDiagSym2EquivTokenTwo V)
  have _ : Finite (twinTwoCuts G) := Subtype.finite
  have _ : ∀ S : twinTwoCuts G, Finite (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent := fun _ ↦
    Finite.of_surjective _ fun C ↦ by obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨v, rfl⟩
  exact Finite.instSigma

/-- Equation `\eqref{eq:automorphism-factorization}`: for a connected finite simple graph `G` of
order at least `5`, every `α : G.twoTokenGraph ≃g G.twoTokenGraph` decomposes as
`α = σ.twoToken * β * θ` with `σ : G ≃g G`, `β ∈ edgeStateKernel G`, and
`θ ∈ switchSubgroup G hG hcard`. -/
theorem twoTokenGraph_aut_factorization {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (α : G.twoTokenGraph ≃g G.twoTokenGraph) :
    ∃ (σ : G ≃g G) (β : G.twoTokenGraph ≃g G.twoTokenGraph)
      (θ : G.twoTokenGraph ≃g G.twoTokenGraph),
      β ∈ edgeStateKernel G ∧ θ ∈ switchSubgroup G hG hcard ∧
      α = σ.twoToken * β * θ := by
  obtain ⟨σ, θ, hθ, hnorm⟩ := marked_map_normalization_of_connected hG hcard α
  let β : G.twoTokenGraph ≃g G.twoTokenGraph := (σ.twoToken)⁻¹ * α * θ⁻¹
  have hβ : β ∈ edgeStateKernel G := by
    rw [mem_edgeStateKernel_iff]
    intro P hP
    have hnormP : α (θ⁻¹ P) = σ.twoToken P := hnorm P hP
    simp only [β, RelIso.mul_apply]
    change (σ.twoToken)⁻¹ (α (θ⁻¹ P)) = P
    rw [hnormP]
    exact σ.twoToken.symm_apply_apply P
  refine ⟨σ, β, θ, hβ, hθ, ?_⟩
  dsimp only [β]
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- Every automorphism of `G.twoTokenGraph` preserves `G.tokenEdgeSet` when `G` is connected and
`5 ≤ Nat.card V`, so `setwiseEdgeStabilizer G = ⊤`. -/
theorem setwiseEdgeStabilizer_eq_top {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) :
    setwiseEdgeStabilizer G = ⊤ := by
  rw [eq_top_iff]
  intro α _
  rw [mem_setwiseEdgeStabilizer_iff]
  exact image_tokenEdgeSet_eq hG hcard α

/-- Normality of `edgeStateKernel G` in `Aut(F_2(G))` when `G` is connected of order at least `5`
(Section 10). -/
theorem edgeStateKernel_normal {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) :
    (edgeStateKernel G).Normal where
  conj_mem β hβ γ := by
    rw [mem_edgeStateKernel_iff] at hβ ⊢
    intro P hP
    have hγinv : γ⁻¹ P ∈ G.tokenEdgeSet := by
      have himg := image_tokenEdgeSet_eq hG hcard γ⁻¹
      exact himg ▸ ⟨P, hP, rfl⟩
    change γ (β (γ⁻¹ P)) = P
    rw [hβ (γ⁻¹ P) hγinv]
    exact γ.apply_symm_apply P

private lemma exists_twoPath_from_edge {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c := by
  classical
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite V
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hw : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra hnot; push Not at hnot
    have hsub : Finset.univ ⊆ ({u, v} : Finset V) := fun z _ ↦ by
      by_cases hzu : z = u
      · simp [hzu]
      · simp [hnot z hzu]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
    have hle2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w, hwu, hwv⟩ := hw
  obtain ⟨p⟩ := hG u v
  have hx_ex : ∃ x : V, G.Adj u x := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨x, hux⟩ := hx_ex
  have hy_ex : ∃ y : V, y ≠ u ∧ y ≠ x := by
    by_cases hxv : x = v
    · subst hxv; exact ⟨w, hwu, hwv⟩
    · exact ⟨v, huv.symm, fun h ↦ hxv h.symm⟩
  obtain ⟨y, hyu, hyx⟩ := hy_ex
  obtain ⟨r⟩ := hG y u
  let rec walkPath : ∀ {s t : V}, G.Walk s t → t = u → s ≠ u → s ≠ x →
      ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c
    | _, _, .nil, htu, hsu, _ => (hsu htu).elim
    | s', t', .cons (v := m') hst q', htu, hsu, hsx =>
      if hmu : m' = u then
        ⟨s', u, x, hmu ▸ hst.ne, hux.ne, hsx, hmu ▸ hst, hux⟩
      else if hmx : m' = x then
        ⟨s', x, u, hmx ▸ hst.ne, hux.ne.symm, hsu, hmx ▸ hst, hux.symm⟩
      else walkPath q' htu hmu hmx
  exact walkPath r rfl hyu hyx

private lemma eq_of_adj_of_eq_left_of_edgeStateKernel {G : SimpleGraph V} {ρ : G ≃g G}
    (hρ : ρ.twoToken ∈ edgeStateKernel G) {u v : V} (huv : G.Adj u v) (hu : ρ u = u) :
    ρ v = v := by
  have hmem : tokenPair huv.ne ∈ G.tokenEdgeSet :=
    (tokenPair_mem_tokenEdgeSet_iff G huv.ne).mpr huv
  have hfix := mem_edgeStateKernel_iff.mp hρ (tokenPair huv.ne) hmem
  rw [tokenGraph_two_apply_tokenPair, tokenPair_eq_iff, hu] at hfix
  rcases hfix with ⟨_, hv⟩ | ⟨huv', _⟩
  · exact hv
  · exact (huv.ne huv').elim

private lemma eq_id_of_twoToken_mem_edgeStateKernel {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) {ρ : G ≃g G}
    (hρ : ρ.twoToken ∈ edgeStateKernel G) : ρ = 1 := by
  obtain ⟨a, b, c, hab, hbc, hac, hGab, hGbc⟩ := exists_twoPath_from_edge hG hcard
  have hfix_b : ρ b = b := by
    have hmem1 : tokenPair hab.symm ∈ G.tokenEdgeSet :=
      (tokenPair_mem_tokenEdgeSet_iff G hab.symm).mpr hGab.symm
    have hmem2 : tokenPair hbc ∈ G.tokenEdgeSet :=
      (tokenPair_mem_tokenEdgeSet_iff G hbc).mpr hGbc
    have h1 := mem_edgeStateKernel_iff.mp hρ (tokenPair hab.symm) hmem1
    have h2 := mem_edgeStateKernel_iff.mp hρ (tokenPair hbc) hmem2
    rw [tokenGraph_two_apply_tokenPair, tokenPair_eq_iff] at h1 h2
    rcases h1 with ⟨hb, _⟩ | ⟨hb, _⟩
    · exact hb
    · rcases h2 with ⟨hb', _⟩ | ⟨hb', _⟩
      · exact hb'
      · exact (hac (hb.symm.trans hb')).elim
  have hfix_all : ∀ x : V, ρ x = x := fun x ↦ by
    obtain ⟨w⟩ := hG b x
    suffices h : ∀ {u y : V}, G.Walk u y → ρ u = u → ρ y = y from h w hfix_b
    intro u y p hu
    induction p with
    | nil => exact hu
    | @cons _ z _ huz _ ih =>
      exact ih (eq_of_adj_of_eq_left_of_edgeStateKernel hρ huz hu)
  exact RelIso.ext hfix_all

/-- Equation `\eqref{eq:kernel-induced-intersection}`: for a connected graph `G` of order at least
`3`, `edgeStateKernel G ⊓ (twoTokenAutHom G).range = ⊥`. -/
theorem edgeStateKernel_inf_induced {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    edgeStateKernel G ⊓ (twoTokenAutHom G).range = ⊥ := by
  rw [eq_bot_iff]
  rintro α ⟨hK, ρ, rfl⟩
  have hρ : ρ = 1 := eq_id_of_twoToken_mem_edgeStateKernel hG hcard hK
  rw [Subgroup.mem_bot, hρ, map_one]

end Factorization

/-! ### 3. Subgroup Decompositions & Group Classification -/

section Classification

variable {V : Type*}

private lemma switchSubgroup_normal_of_isCartesianPrime {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hprime : G.IsCartesianPrime) :
    (switchSubgroup G hG hcard).Normal := by
  have hKbot : edgeStateKernel G = ⊥ :=
    (edgeStateKernel_eq_bot_iff_isCartesianPrime hG (by omega)).mpr hprime
  have hsup : switchSubgroup G hG hcard ⊔ (twoTokenAutHom G).range = ⊤ := by
    rw [eq_top_iff]
    intro α _
    obtain ⟨σ, β, θ, hβ, hθ, rfl⟩ := twoTokenGraph_aut_factorization hG hcard α
    rw [hKbot, Subgroup.mem_bot] at hβ
    subst hβ
    rw [mul_one]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨σ, rfl⟩) (Subgroup.mem_sup_left hθ)
  have hle : (⊤ : Subgroup (G.twoTokenGraph ≃g G.twoTokenGraph)) ≤
      Subgroup.normalizer (switchSubgroup G hG hcard : Set _) := by
    rw [← hsup]
    exact sup_le Subgroup.le_normalizer (switchSubgroup_normal_in_induced G hG hcard)
  rw [← Subgroup.normalizer_eq_top_iff]
  exact eq_top_iff.mpr hle

/-- Normality of `switchSubgroup G hG hcard` in `Aut(F_2(G))` whenever `(twinTwoCuts G).Nonempty`
(Section 10). -/
theorem switchSubgroup_normal {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (hne : (twinTwoCuts G).Nonempty) :
    (switchSubgroup G hG hcard).Normal :=
  switchSubgroup_normal_of_isCartesianPrime hG hcard
    (isCartesianPrime_of_twinTwoCuts_nonempty hG hcard hne)

/-- Cut-case subgroup decomposition `\eqref{eq:cut-aut-decomposition}`: when
`(twinTwoCuts G).Nonempty`, `switchSubgroup G hG hcard` and
`(orderedCutAutSubgroup G O).map (twoTokenAutHom G)` are complementary subgroups of
`Aut(F_2(G))`. -/
theorem aut_twoTokenGraph_cut_decomposition {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hne : (twinTwoCuts G).Nonempty)
    (O : CutOrdering G) :
    (switchSubgroup G hG hcard).IsComplement'
      ((orderedCutAutSubgroup G O).map (twoTokenAutHom G)) := by
  have _ : (switchSubgroup G hG hcard).Normal := switchSubgroup_normal hG hcard hne
  have hKbot : edgeStateKernel G = ⊥ :=
    (edgeStateKernel_eq_bot_iff_isCartesianPrime hG (by omega)).mpr
      (isCartesianPrime_of_twinTwoCuts_nonempty hG hcard hne)
  have hsup : switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G) =
      ⊤ := by
    rw [switchSubgroup_sup_orderedCut_eq_sup_induced hG hcard O, eq_top_iff]
    intro α _
    obtain ⟨σ, β, θ, hβ, hθ, rfl⟩ := twoTokenGraph_aut_factorization hG hcard α
    rw [hKbot, Subgroup.mem_bot] at hβ
    subst hβ
    rw [mul_one]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨σ, rfl⟩) (Subgroup.mem_sup_left hθ)
  have hdisj : Disjoint (switchSubgroup G hG hcard)
      ((orderedCutAutSubgroup G O).map (twoTokenAutHom G)) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro α ⟨hS, ⟨k, hkO, rfl⟩⟩
    have hinf : twoTokenAutHom G k ∈ switchSubgroup G hG hcard ⊓ (twoTokenAutHom G).range :=
      ⟨hS, ⟨k, rfl⟩⟩
    rw [switchSubgroup_inf_induced G hG hcard, Subgroup.mem_map] at hinf
    obtain ⟨t, htT, htk⟩ := hinf
    have heq : t = k := twoToken_injective (by omega) htk
    subst heq
    have hd : t ∈ twinTranspositionSubgroup G ⊓ orderedCutAutSubgroup G O := ⟨htT, hkO⟩
    rw [(isComplement'_twinTransposition_orderedCutAut hG O).disjoint.eq_bot,
      Subgroup.mem_bot] at hd
    rw [Subgroup.mem_bot, hd, map_one]
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj ?_
  rw [Set.eq_univ_iff_forall]
  intro α
  have hmem : α ∈ (switchSubgroup G hG hcard ⊔
      (orderedCutAutSubgroup G O).map (twoTokenAutHom G) : Subgroup _) := hsup ▸ trivial
  change α ∈ ((switchSubgroup G hG hcard ⊔
    (orderedCutAutSubgroup G O).map (twoTokenAutHom G) : Subgroup _) : Set _) at hmem
  rwa [Subgroup.normal_mul] at hmem

/-- Cut-case group isomorphism (`\label{thm:groups}`, case 1):
`Multiplicative (CutComponentPair G → ZMod 2) ⋊[quotientSwitchActionHom G hG hcard]
((G ≃g G) ⧸ twinTranspositionSubgroup G) ≃* (G.twoTokenGraph ≃g G.twoTokenGraph)`
whenever `(twinTwoCuts G).Nonempty`. -/
noncomputable def aut_twoTokenGraph_cut_mulEquiv {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hne : (twinTwoCuts G).Nonempty)
    (O : CutOrdering G) :
    Multiplicative (CutComponentPair G → ZMod 2) ⋊[quotientSwitchActionHom G hG hcard]
        ((G ≃g G) ⧸ twinTranspositionSubgroup G) ≃*
      (G.twoTokenGraph ≃g G.twoTokenGraph) :=
  have hsup : switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G) = ⊤ :=
    (aut_twoTokenGraph_cut_decomposition hG hcard hne O).sup_eq_top
  (switch_sup_orderedCut_mulEquiv_semidirect hG hcard O).trans
    ((MulEquiv.subgroupCongr hsup).trans Subgroup.topEquiv)

/-- Exact order formula in the cut case (`\label{thm:groups}`, Section 10):
`|Aut(F_2(G))| = 2 ^ (|I_G| - |Q_2(G)|) * |Aut(G)|`. -/
theorem natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hne : (twinTwoCuts G).Nonempty) :
    Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) =
      2 ^ (Nat.card (CutComponentPair G) - Nat.card (twinTwoCuts G)) * Nat.card (G ≃g G) := by
  let _ := finite_cutComponentPair_local G
  let _ : Finite (twinTwoCuts G) := by
    have _ : Finite (Sym2 V) := Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2))
      (Sym2.ind fun x y ↦ ⟨(x, y), rfl⟩)
    have _ : Finite {s : Finset V // s.card = 2} := Finite.of_equiv _ (offDiagSym2EquivTokenTwo V)
    exact Subtype.finite
  let _ := Fintype.ofFinite (CutComponentPair G)
  let _ := Fintype.ofFinite (twinTwoCuts G)
  have _ : ∀ S : twinTwoCuts G, Fintype (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent := fun _ ↦
    Fintype.ofFinite _
  obtain ⟨O⟩ := nonempty_cutOrdering G
  have hcut : Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) =
      Nat.card (Multiplicative (CutComponentPair G → ZMod 2)) *
        Nat.card ((G ≃g G) ⧸ twinTranspositionSubgroup G) := by
    rw [← Nat.card_congr (aut_twoTokenGraph_cut_mulEquiv hG hcard hne O).toEquiv,
      SemidirectProduct.card]
  have hcomp := (isComplement'_twinTransposition_orderedCutAut hG O).card_mul_card
  have hquot : Nat.card ((G ≃g G) ⧸ twinTranspositionSubgroup G) =
      Nat.card (orderedCutAutSubgroup G O) :=
    (Nat.card_congr (orderedCutAut_mulEquiv_quotient hG O).toEquiv).symm
  have hT := natCard_twinTranspositionSubgroup hG
  have hle : Nat.card (twinTwoCuts G) ≤ Nat.card (CutComponentPair G) := by
    have hfin_comp : ∀ S : twinTwoCuts G,
        1 ≤ Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent := fun S ↦ by
      let _ : Nonempty (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
        ((mem_twinTwoCuts_iff G S.1).mp S.2).nontrivial.to_nonempty
      exact Nat.card_pos
    have hsum : Nat.card (CutComponentPair G) =
        ∑ S : twinTwoCuts G, Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent := by
      change Nat.card (Σ S : twinTwoCuts G,
        (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) = _
      exact Nat.card_sigma
    rw [hsum, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
    exact Finset.sum_le_sum fun S _ ↦ hfin_comp S
  have hI : Nat.card (Multiplicative (CutComponentPair G → ZMod 2)) =
      2 ^ Nat.card (CutComponentPair G) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod]
  rw [hI, hquot] at hcut
  have hpow : 2 ^ Nat.card (CutComponentPair G) =
      2 ^ (Nat.card (CutComponentPair G) - Nat.card (twinTwoCuts G)) *
        2 ^ Nat.card (twinTwoCuts G) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hcut, hpow, mul_assoc, ← hT, hcomp]

/-- Sum-over-cuts order formula in the cut case. -/
theorem natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty_sum {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hne : (twinTwoCuts G).Nonempty)
    [Fintype (twinTwoCuts G)] :
    Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) =
      2 ^ (∑ S : twinTwoCuts G,
        (Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent - 1)) *
        Nat.card (G ≃g G) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := finite_cutComponentPair_local G
  have hfr1 := finrank_switchQuotient G
  have hfr2 := finrank_switchQuotient_eq_sub G
  rw [natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty hG hcard hne, ← hfr2, hfr1]

private lemma switchSubgroup_eq_bot_of_twinTwoCuts_eq_empty {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (he : twinTwoCuts G = ∅) :
    switchSubgroup G hG hcard = ⊥ := by
  rw [eq_bot_iff]
  rintro α hα
  obtain ⟨x, rfl⟩ := (mem_switchSubgroup_iff G hG hcard α).mp hα
  have hpair_empty : IsEmpty (CutComponentPair G) :=
    ⟨fun ⟨S, _⟩ ↦ Set.eq_empty_iff_forall_notMem.mp he S.1 S.2⟩
  have hx1 : x = 1 := Multiplicative.ext (funext fun p ↦ (hpair_empty.false p).elim)
  rw [hx1, map_one, Subgroup.mem_bot]

/-- Product-case subgroup decomposition `\eqref{eq:product-aut-decomposition}`: when `G` is
connected of order at least `5` and not Cartesian-prime, `edgeStateKernel G` and
`(twoTokenAutHom G).range` are complementary normal-and-complement subgroups of `Aut(F_2(G))`. -/
theorem aut_twoTokenGraph_product_decomposition {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hnp : ¬ G.IsCartesianPrime) :
    (edgeStateKernel G).IsComplement' (twoTokenAutHom G).range := by
  have _ : (edgeStateKernel G).Normal := edgeStateKernel_normal hG hcard
  have he : twinTwoCuts G = ∅ := twinTwoCuts_eq_empty_of_not_isCartesianPrime hG hcard hnp
  have hSbot := switchSubgroup_eq_bot_of_twinTwoCuts_eq_empty hG hcard he
  have hdisj : Disjoint (edgeStateKernel G) (twoTokenAutHom G).range :=
    disjoint_iff.mpr (edgeStateKernel_inf_induced hG (by omega))
  have hsup : edgeStateKernel G ⊔ (twoTokenAutHom G).range = ⊤ := by
    rw [eq_top_iff]
    intro α _
    obtain ⟨σ, β, θ, hβ, hθ, rfl⟩ := twoTokenGraph_aut_factorization hG hcard α
    rw [hSbot, Subgroup.mem_bot] at hθ
    subst hθ
    rw [mul_one]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨σ, rfl⟩) (Subgroup.mem_sup_left hβ)
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj ?_
  rw [Set.eq_univ_iff_forall]
  intro α
  have hmem : α ∈ (edgeStateKernel G ⊔ (twoTokenAutHom G).range : Subgroup _) := hsup ▸ trivial
  change α ∈ ((edgeStateKernel G ⊔ (twoTokenAutHom G).range : Subgroup _) : Set _) at hmem
  rwa [Subgroup.normal_mul] at hmem

/-- Product-case semidirect product isomorphism (`\label{thm:groups}`, case 2):
for `φ : G ≃g piBoxProd F` into at least `2` connected Cartesian-prime factors,
`Aut(F_2(G)) ≃* Multiplicative ((ι → ZMod 2) ⧸ ⟨1⟩) ⋊[edgeStateKernelActionHom ...] Aut(G)`. -/
noncomputable def aut_twoTokenGraph_product_mulEquiv {V : Type u} {ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (hnp : ¬ G.IsCartesianPrime) [Finite ι] [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) :
    Multiplicative ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)})
        ⋊[edgeStateKernelActionHom hFconn hF φ] (G ≃g G) ≃*
      (G.twoTokenGraph ≃g G.twoTokenGraph) :=
  let Q := Multiplicative ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)})
  have _ : (edgeStateKernel G).Normal := edgeStateKernel_normal hG hcard
  have hcomp := aut_twoTokenGraph_product_decomposition hG hcard hnp
  let e1 : Q ≃* edgeStateKernel G := edgeStateKernelMulEquiv hG hFconn hF φ
  let e2 : (G ≃g G) ≃* (twoTokenAutHom G).range :=
    MulEquiv.ofBijective ((twoTokenAutHom G).rangeRestrict)
      ⟨fun σ₁ σ₂ h ↦ twoToken_injective (by omega) (congrArg Subtype.val h),
        fun ⟨_, σ, rfl⟩ ↦ ⟨σ, rfl⟩⟩
  let eSemi : ↥(edgeStateKernel G) ⋊[(edgeStateKernel G).normalizerMonoidHom.comp
      (Subgroup.inclusion ((edgeStateKernel G).normalizer_eq_top ▸ le_top))]
      ↥(twoTokenAutHom G).range ≃* (G.twoTokenGraph ≃g G.twoTokenGraph) :=
    SemidirectProduct.mulEquivSubgroup hcomp
  have hconj : ∀ σ : G ≃g G,
      MulEquiv.trans (edgeStateKernelActionHom hFconn hF φ σ) e1 =
        e1.trans ((edgeStateKernel G).normalizerMonoidHom.comp
          (Subgroup.inclusion ((edgeStateKernel G).normalizer_eq_top ▸ le_top))
          (e2 σ)) := fun σ ↦ MulEquiv.ext fun q ↦ Subtype.ext <| by
    change (edgeStateKernelMulEquiv hG hFconn hF φ (edgeStateKernelActionHom hFconn hF φ σ q) :
        G.twoTokenGraph ≃g G.twoTokenGraph) =
      σ.twoToken * (edgeStateKernelMulEquiv hG hFconn hF φ q : G.twoTokenGraph ≃g G.twoTokenGraph) *
        (σ.twoToken)⁻¹
    exact (edgeStateKernelMulEquiv_conj hG hFconn hF φ σ q).symm
  (SemidirectProduct.congr e1 e2 hconj).trans eSemi

/-- Exact order formula in the product case (`\label{thm:groups}`, case 2):
`|Aut(F_2(G))| = 2 ^ (|ι| - 1) * |Aut(G)|`. -/
theorem natCard_aut_twoTokenGraph_of_piBoxProd {V : Type u} {ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (hnp : ¬ G.IsCartesianPrime) [Finite ι] [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) :
    Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) =
      2 ^ (Nat.card ι - 1) * Nat.card (G ≃g G) := by
  have he : Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) =
      Nat.card (Multiplicative ((ι → ZMod 2) ⧸
        Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)})) * Nat.card (G ≃g G) := by
    rw [← Nat.card_congr
      (aut_twoTokenGraph_product_mulEquiv hG hcard hnp hFconn hF φ).toEquiv,
      SemidirectProduct.card]
  have hker := natCard_edgeStateKernel hG (by omega) hFconn hF φ
  have hkeq : Nat.card (edgeStateKernel G) =
      Nat.card (Multiplicative ((ι → ZMod 2) ⧸
        Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)})) :=
    (Nat.card_congr (edgeStateKernelMulEquiv hG hFconn hF φ).toEquiv).symm
  rw [he, ← hkeq, hker]

/-- Rigid-case decomposition `\eqref{eq:rigid-aut-decomposition}`: when `G` is connected,
Cartesian-prime, of order at least `5`, and has no twin `2`-cut, `twoTokenAutHom G` has range `⊤`.
-/
theorem aut_twoTokenGraph_rigid_decomposition {V : Type u} {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hprime : G.IsCartesianPrime)
    (he : twinTwoCuts G = ∅) :
    (twoTokenAutHom G).range = ⊤ := by
  have hKbot : edgeStateKernel G = ⊥ :=
    (edgeStateKernel_eq_bot_iff_isCartesianPrime hG (by omega)).mpr hprime
  have hSbot := switchSubgroup_eq_bot_of_twinTwoCuts_eq_empty hG hcard he
  rw [eq_top_iff]
  intro α _
  obtain ⟨σ, β, θ, hβ, hθ, rfl⟩ := twoTokenGraph_aut_factorization hG hcard α
  rw [hKbot, Subgroup.mem_bot] at hβ
  rw [hSbot, Subgroup.mem_bot] at hθ
  subst hβ hθ
  exact ⟨σ, by simp⟩

/-- Rigid-case group isomorphism (`\label{thm:groups}`, case 3):
`(G ≃g G) ≃* (G.twoTokenGraph ≃g G.twoTokenGraph)` given by `σ ↦ σ.twoToken`. -/
noncomputable def aut_twoTokenGraph_rigid_mulEquiv {V : Type u} {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hprime : G.IsCartesianPrime)
    (he : twinTwoCuts G = ∅) :
    (G ≃g G) ≃* (G.twoTokenGraph ≃g G.twoTokenGraph) :=
  MulEquiv.ofBijective (twoTokenAutHom G)
    ⟨twoToken_injective (by omega), fun α ↦ by
      have hmem : α ∈ (twoTokenAutHom G).range :=
        (aut_twoTokenGraph_rigid_decomposition hG hcard hprime he).symm ▸ trivial
      exact hmem⟩

/-- Exact order formula in the rigid case (`\label{thm:groups}`, case 3):
`|Aut(F_2(G))| = |Aut(G)|`. -/
theorem natCard_aut_twoTokenGraph_of_rigid {V : Type u} {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hprime : G.IsCartesianPrime)
    (he : twinTwoCuts G = ∅) :
    Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) = Nat.card (G ≃g G) :=
  (Nat.card_congr (aut_twoTokenGraph_rigid_mulEquiv hG hcard hprime he).toEquiv).symm

/-- Combined Theorem `\label{thm:groups}`: for any finite connected simple graph `G` of order at
least `5`, `(twinTranspositionSubgroup G).Normal`, the three structural cases
`(twinTwoCuts G).Nonempty`, `¬ G.IsCartesianPrime`, and `(G.IsCartesianPrime ∧ twinTwoCuts G = ∅)`
are mutually exclusive and exhaustive, and each case yields the stated semidirect product /
isomorphism and order formula. -/
theorem aut_twoTokenGraph_classification {V : Type u} {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) :
    (twinTranspositionSubgroup G).Normal ∧
      ¬ ((twinTwoCuts G).Nonempty ∧ ¬ G.IsCartesianPrime) ∧
      ((twinTwoCuts G).Nonempty →
        ∃ _ : CutOrdering G,
          Nonempty (Multiplicative (CutComponentPair G → ZMod 2)
              ⋊[quotientSwitchActionHom G hG hcard] ((G ≃g G) ⧸ twinTranspositionSubgroup G) ≃*
            (G.twoTokenGraph ≃g G.twoTokenGraph)) ∧
          Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) =
            2 ^ (Nat.card (CutComponentPair G) - Nat.card (twinTwoCuts G)) * Nat.card (G ≃g G)) ∧
      (¬ G.IsCartesianPrime →
        twinTwoCuts G = ∅ ∧
          ∃ (r : ℕ) (_ : 2 ≤ r) (W : Fin r → Type u) (F : ∀ i, SimpleGraph (W i))
            (_ : ∀ i, Finite (W i)) (hFconn : ∀ i, (F i).Connected)
            (hF : ∀ i, (F i).IsCartesianPrime) (φ : G ≃g piBoxProd F),
            Nonempty (Multiplicative ((Fin r → ZMod 2) ⧸
                Submodule.span (ZMod 2) {fun _ : Fin r ↦ (1 : ZMod 2)})
                ⋊[edgeStateKernelActionHom hFconn hF φ] (G ≃g G) ≃*
              (G.twoTokenGraph ≃g G.twoTokenGraph)) ∧
            Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) =
              2 ^ (r - 1) * Nat.card (G ≃g G)) ∧
      (G.IsCartesianPrime → twinTwoCuts G = ∅ →
        Nonempty ((G ≃g G) ≃* (G.twoTokenGraph ≃g G.twoTokenGraph)) ∧
          Nat.card (G.twoTokenGraph ≃g G.twoTokenGraph) = Nat.card (G ≃g G)) := by
  refine ⟨twinTranspositionSubgroup_normal G,
    fun ⟨hne, hnp⟩ ↦ hnp (isCartesianPrime_of_twinTwoCuts_nonempty hG hcard hne), ?_, ?_, ?_⟩
  · intro hne
    obtain ⟨O⟩ := nonempty_cutOrdering G
    exact ⟨O, ⟨aut_twoTokenGraph_cut_mulEquiv hG hcard hne O⟩,
      natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty hG hcard hne⟩
  · intro hnp
    have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r, hr, W, F, hW, hFconn, hF, ⟨φ⟩⟩ := exists_piBoxProd_isCartesianPrime G hG hnt
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      subst hr1
      exact hnp ((Iso.isCartesianPrime_iff (φ.trans (piBoxProdFinOneIso F))).mpr (hF 0))
    refine ⟨twinTwoCuts_eq_empty_of_not_isCartesianPrime hG hcard hnp,
      r, hr2, W, F, hW, hFconn, hF, φ,
      ⟨aut_twoTokenGraph_product_mulEquiv hG hcard hnp hFconn hF φ⟩, ?_⟩
    simpa [Nat.card_fin] using natCard_aut_twoTokenGraph_of_piBoxProd hG hcard hnp hFconn hF φ
  · intro hprime he
    exact ⟨⟨aut_twoTokenGraph_rigid_mulEquiv hG hcard hprime he⟩,
      natCard_aut_twoTokenGraph_of_rigid hG hcard hprime he⟩

end Classification

/-! ### 4. Isomorphism Normal Form -/

section Exhaustion

private lemma twoToken_trans_apply {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {K : SimpleGraph W} (σ : G ≃g H) (τ : H ≃g K) (P : {s : Finset U // s.card = 2}) :
    (Iso.twoToken (σ.trans τ)) P = τ.twoToken (σ.twoToken P) := by
  change (Iso.tokenGraph (σ.trans τ) 2) P = (τ.tokenGraph 2) ((σ.tokenGraph 2) P)
  rw [Iso.tokenGraph_trans]
  rfl

/-- Theorem `\label{thm:exhaustion}`: for connected finite simple graphs `G, H` of common order at
least `5` and any isomorphism `φ : G.twoTokenGraph ≃g H.twoTokenGraph`, there exist `σ : G ≃g H`
and `η : H.twoTokenGraph ≃g H.twoTokenGraph` such that `φ P = η (σ.twoToken P)` for all `P`:
- if `G.IsCartesianPrime`, then `η ∈ switchSubgroup H hH (hcard ▸ hU)`;
- if `¬ G.IsCartesianPrime`, then `η ∈ edgeStateKernel H` (and is a prime coordinate exchange in
  any Cartesian prime factorization of `H`);
- if `G.IsCartesianPrime` and `twinTwoCuts G = ∅`, then `η = 1` and `σ` is unique.
Moreover, for both `G` and `H`, `edgeStateKernel _ ⊓ (twoTokenAutHom _).range = ⊥`. -/
theorem twoTokenGraph_iso_normal_form {U V : Type u} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V}
    (hG : G.Connected) (hH : H.Connected) (hcard : Nat.card U = Nat.card V)
    (hU : 5 ≤ Nat.card U) (φ : G.twoTokenGraph ≃g H.twoTokenGraph) :
    ∃ (σ : G ≃g H) (η : H.twoTokenGraph ≃g H.twoTokenGraph),
      (∀ P, φ P = η (σ.twoToken P)) ∧
      (G.IsCartesianPrime → η ∈ switchSubgroup H hH (hcard ▸ hU)) ∧
      (¬ G.IsCartesianPrime →
        η ∈ edgeStateKernel H ∧
        ∀ {ι : Type u} {W : ι → Type u} {F : ∀ i, SimpleGraph (W i)} [Finite ι]
          [∀ i, Finite (W i)],
          (∀ i, (F i).Connected) → (∀ i, (F i).IsCartesianPrime) →
          ∀ (ψ : H ≃g piBoxProd F), ∃ J : Set ι, primeCoordExchange ψ J = η) ∧
      (G.IsCartesianPrime → twinTwoCuts G = ∅ →
        η = 1 ∧ ∀ σ' : G ≃g H, (∀ P, φ P = σ'.twoToken P) → σ' = σ) ∧
      edgeStateKernel G ⊓ (twoTokenAutHom G).range = ⊥ ∧
      edgeStateKernel H ⊓ (twoTokenAutHom H).range = ⊥ := by
  have hV : 5 ≤ Nat.card V := hcard ▸ hU
  obtain ⟨σ₀⟩ := nonempty_iso_of_twoTokenGraph_iso_of_connected hG (by omega) ⟨φ⟩
  let α : H.twoTokenGraph ≃g H.twoTokenGraph := σ₀.twoToken.symm.trans φ
  have hφ_eq_α : ∀ P, φ P = α (σ₀.twoToken P) := fun P ↦ by
    simp only [α, RelIso.trans_apply, RelIso.symm_apply_apply]
  have hprime_iff : G.IsCartesianPrime ↔ H.IsCartesianPrime := σ₀.isCartesianPrime_iff
  have hcut_empty_iff : twinTwoCuts G = ∅ ↔ twinTwoCuts H = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
    constructor
    · intro hG_empty T hT
      have hS := (isTwinTwoCut_twoToken_iff σ₀.symm T).mpr ((mem_twinTwoCuts_iff H T).mp hT)
      exact hG_empty (σ₀.symm.twoToken T) ((mem_twinTwoCuts_iff G _).mpr hS)
    · intro hH_empty S hS
      have hT := (isTwinTwoCut_twoToken_iff σ₀ S).mpr ((mem_twinTwoCuts_iff G S).mp hS)
      exact hH_empty (σ₀.twoToken S) ((mem_twinTwoCuts_iff H _).mpr hT)
  have hinfG := edgeStateKernel_inf_induced hG (by omega)
  have hinfH := edgeStateKernel_inf_induced hH (by omega)
  by_cases hGprime : G.IsCartesianPrime
  · have hHprime : H.IsCartesianPrime := hprime_iff.mp hGprime
    have hKbot : edgeStateKernel H = ⊥ :=
      (edgeStateKernel_eq_bot_iff_isCartesianPrime hH (by omega)).mpr hHprime
    obtain ⟨ρ, β, θ, hβ, hθ, hα_eq⟩ := twoTokenGraph_aut_factorization hH hV α
    rw [hKbot, Subgroup.mem_bot] at hβ
    subst hβ
    rw [mul_one] at hα_eq
    let η : H.twoTokenGraph ≃g H.twoTokenGraph := ρ.twoToken * θ * (ρ.twoToken)⁻¹
    have hη_mem : η ∈ switchSubgroup H hH hV :=
      (Subgroup.mem_normalizer_iff.mp
        (switchSubgroup_normal_in_induced H hH hV ⟨ρ, rfl⟩) θ).mp hθ
    have hα_rew : α = η * ρ.twoToken := by
      rw [hα_eq]
      dsimp only [η]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    by_cases hGcut : twinTwoCuts G = ∅
    · have hHcut : twinTwoCuts H = ∅ := hcut_empty_iff.mp hGcut
      have hSbot := switchSubgroup_eq_bot_of_twinTwoCuts_eq_empty hH hV hHcut
      rw [hSbot, Subgroup.mem_bot] at hη_mem
      refine ⟨σ₀.trans ρ, 1, fun P ↦ ?_, fun _ ↦ Subgroup.one_mem _, fun hn ↦ (hn hGprime).elim,
        fun _ _ ↦ ⟨rfl, fun σ' hσ' ↦ ?_⟩, hinfG, hinfH⟩
      · rw [hφ_eq_α, hα_rew, hη_mem, one_mul]
        exact (twoToken_trans_apply σ₀ ρ P).symm
      · apply twoToken_injective (G := G) (H := H) (by omega)
        refine RelIso.ext fun P ↦ ?_
        calc σ'.twoToken P
            = φ P := (hσ' P).symm
          _ = α (σ₀.twoToken P) := hφ_eq_α P
          _ = (η * ρ.twoToken) (σ₀.twoToken P) := by rw [hα_rew]
          _ = (Iso.twoToken (σ₀.trans ρ)) P := by
              rw [hη_mem, one_mul]
              exact (twoToken_trans_apply σ₀ ρ P).symm
    · refine ⟨σ₀.trans ρ, η, fun P ↦ ?_, fun _ ↦ hη_mem, fun hn ↦ (hn hGprime).elim,
        fun _ hGc ↦ (hGcut hGc).elim, hinfG, hinfH⟩
      rw [hφ_eq_α, hα_rew, RelIso.mul_apply, twoToken_trans_apply]
  · have hHnp : ¬ H.IsCartesianPrime := fun hHp ↦ hGprime (hprime_iff.mpr hHp)
    have hHcut : twinTwoCuts H = ∅ := twinTwoCuts_eq_empty_of_not_isCartesianPrime hH hV hHnp
    have hSbot := switchSubgroup_eq_bot_of_twinTwoCuts_eq_empty hH hV hHcut
    obtain ⟨ρ, β, θ, hβ, hθ, hα_eq⟩ := twoTokenGraph_aut_factorization hH hV α
    rw [hSbot, Subgroup.mem_bot] at hθ
    subst hθ
    rw [mul_one] at hα_eq
    let η : H.twoTokenGraph ≃g H.twoTokenGraph := ρ.twoToken * β * (ρ.twoToken)⁻¹
    have hη_mem : η ∈ edgeStateKernel H :=
      (edgeStateKernel_normal hH hV).conj_mem β hβ ρ.twoToken
    have hα_rew : α = η * ρ.twoToken := by
      rw [hα_eq]
      dsimp only [η]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    refine ⟨σ₀.trans ρ, η, fun P ↦ ?_, fun hGp ↦ (hGprime hGp).elim,
      fun _ ↦ ⟨hη_mem, fun hFconn hF ψ ↦
        exists_primeCoordExchange_of_mem_edgeStateKernel hH hFconn hF ψ hη_mem⟩,
      fun hGp _ ↦ (hGprime hGp).elim, hinfG, hinfH⟩
    rw [hφ_eq_α, hα_rew, RelIso.mul_apply, twoToken_trans_apply]

/-- Uniqueness clause of `\label{thm:exhaustion}` extracted as a standalone theorem: if `G` is
connected of order at least `5`, Cartesian-prime, and has no twin `2`-cut, then any two-token
isomorphism `φ : G.twoTokenGraph ≃g H.twoTokenGraph` equals `σ.twoToken` for a unique
`σ : G ≃g H`. -/
theorem twoTokenGraph_iso_normal_form_unique_of_rigid {U V : Type u} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V}
    (hG : G.Connected) (hH : H.Connected) (hcard : Nat.card U = Nat.card V)
    (hU : 5 ≤ Nat.card U) (hprime : G.IsCartesianPrime) (hcut : twinTwoCuts G = ∅)
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) :
    ∃! σ : G ≃g H, φ = σ.twoToken := by
  obtain ⟨σ, η, hcomp, _, _, huniq, _, _⟩ :=
    twoTokenGraph_iso_normal_form hG hH hcard hU φ
  obtain ⟨hη1, hσ_uniq⟩ := huniq hprime hcut
  refine ⟨σ, RelIso.ext fun P ↦ ?_, fun σ' hσ' ↦ hσ_uniq σ' fun P ↦ by rw [hσ']⟩
  rw [hcomp P, hη1, RelIso.coe_one, id_eq]

end Exhaustion

/-! ### 5. Order-4 `C_4` Sharpness Example (Section 10) -/

section CycleFourSharpness

private lemma cycleGraph_four_adj_iff (a b : Fin 4) :
    (cycleGraph 4).Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
  fin_cases a <;> fin_cases b <;> decide

private def c4TokenToSum (P : {s : Finset (Fin 4) // s.card = 2}) : Fin 4 ⊕ Fin 2 :=
  if 0 ∈ P.1 ∧ 1 ∈ P.1 then .inl 0
  else if 1 ∈ P.1 ∧ 2 ∈ P.1 then .inl 1
  else if 2 ∈ P.1 ∧ 3 ∈ P.1 then .inl 2
  else if 3 ∈ P.1 ∧ 0 ∈ P.1 then .inl 3
  else if 0 ∈ P.1 ∧ 2 ∈ P.1 then .inr 0
  else .inr 1

private def sumToC4Token : Fin 4 ⊕ Fin 2 → {s : Finset (Fin 4) // s.card = 2}
  | .inl 0 => tokenPair (by decide : (0 : Fin 4) ≠ 1)
  | .inl 1 => tokenPair (by decide : (1 : Fin 4) ≠ 2)
  | .inl 2 => tokenPair (by decide : (2 : Fin 4) ≠ 3)
  | .inl 3 => tokenPair (by decide : (3 : Fin 4) ≠ 0)
  | .inr 0 => tokenPair (by decide : (0 : Fin 4) ≠ 2)
  | .inr 1 => tokenPair (by decide : (1 : Fin 4) ≠ 3)

private lemma c4TokenToSum_tokenPair {x y : Fin 4} (hxy : x ≠ y) :
    c4TokenToSum (tokenPair hxy) =
      if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then .inl 0
      else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then .inl 1
      else if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then .inl 2
      else if (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) then .inl 3
      else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then .inr 0
      else .inr 1 := by
  simp only [c4TokenToSum, mem_tokenPair_iff]
  fin_cases x <;> fin_cases y <;> simp_all

private lemma sumToC4Token_c4TokenToSum_tokenPair {x y : Fin 4} (hxy : x ≠ y) :
    sumToC4Token (c4TokenToSum (tokenPair hxy)) = tokenPair hxy := by
  rw [c4TokenToSum_tokenPair hxy]
  fin_cases x <;> fin_cases y <;>
    first
    | exact (hxy rfl).elim
    | exact rfl
    | exact tokenPair_comm (by decide)

private def c4TokenVertEquiv : {s : Finset (Fin 4) // s.card = 2} ≃ Fin 4 ⊕ Fin 2 where
  toFun := c4TokenToSum
  invFun := sumToC4Token
  left_inv P := by
    obtain ⟨x, y, hxy, rfl⟩ := exists_tokenPair_eq P
    exact sumToC4Token_c4TokenToSum_tokenPair hxy
  right_inv q := by
    rcases q with i | j
    · fin_cases i <;> simp [sumToC4Token, c4TokenToSum_tokenPair]
    · fin_cases j <;> simp [sumToC4Token, c4TokenToSum_tokenPair]

private lemma c4_twoToken_adj_iff (q₁ q₂ : Fin 4 ⊕ Fin 2) :
    (cycleGraph 4).twoTokenGraph.Adj (sumToC4Token q₁) (sumToC4Token q₂) ↔
      (completeBipartiteGraph (Fin 4) (Fin 2)).Adj q₁ q₂ := by
  have hadj_iff : ∀ {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d),
      (cycleGraph 4).twoTokenGraph.Adj (tokenPair hab) (tokenPair hcd) ↔
        (a = c ∧ (cycleGraph 4).Adj b d) ∨ (a = d ∧ (cycleGraph 4).Adj b c) ∨
        (b = c ∧ (cycleGraph 4).Adj a d) ∨ (b = d ∧ (cycleGraph 4).Adj a c) := by
    intro a b c d hab hcd
    rw [twoTokenGraph_adj_iff]
    constructor
    · rintro ⟨z, u, v, hzu, hzv, huv, h1, h2⟩
      rw [tokenPair_eq_iff hab hzu] at h1
      rw [tokenPair_eq_iff hcd hzv] at h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, huv⟩
      · exact .inr (.inl ⟨rfl, huv⟩)
      · exact .inr (.inr (.inl ⟨rfl, huv⟩))
      · exact .inr (.inr (.inr ⟨rfl, huv⟩))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨a, b, d, hab, hcd, h, rfl, rfl⟩
      · exact ⟨a, b, c, hab, hcd.symm, h, rfl, tokenPair_comm hcd⟩
      · exact ⟨b, a, d, hab.symm, hcd, h, tokenPair_comm hab, rfl⟩
      · exact ⟨b, a, c, hab.symm, hcd.symm, h, tokenPair_comm hab, tokenPair_comm hcd⟩
  rcases q₁ with i₁ | j₁ <;> rcases q₂ with i₂ | j₂
  · fin_cases i₁ <;> fin_cases i₂ <;>
      simp [sumToC4Token, hadj_iff, completeBipartiteGraph_adj, cycleGraph_four_adj_iff]
  · fin_cases i₁ <;> fin_cases j₂ <;>
      simp [sumToC4Token, hadj_iff, completeBipartiteGraph_adj, cycleGraph_four_adj_iff]
  · fin_cases j₁ <;> fin_cases i₂ <;>
      simp [sumToC4Token, hadj_iff, completeBipartiteGraph_adj, cycleGraph_four_adj_iff]
  · fin_cases j₁ <;> fin_cases j₂ <;>
      simp [sumToC4Token, hadj_iff, completeBipartiteGraph_adj, cycleGraph_four_adj_iff]

/-- Explicit isomorphism `F₂(C_4) ≃g K_{4, 2}` (Section 10). -/
def cycleGraph_four_twoTokenGraph_iso_completeBipartite :
    (cycleGraph 4).twoTokenGraph ≃g completeBipartiteGraph (Fin 4) (Fin 2) where
  toEquiv := c4TokenVertEquiv
  map_rel_iff' {P Q} := by
    obtain ⟨q₁, hq₁⟩ := c4TokenVertEquiv.symm.surjective P
    obtain ⟨q₂, hq₂⟩ := c4TokenVertEquiv.symm.surjective Q
    rw [← hq₁, ← hq₂]
    change (completeBipartiteGraph (Fin 4) (Fin 2)).Adj
        (c4TokenVertEquiv (c4TokenVertEquiv.symm q₁))
        (c4TokenVertEquiv (c4TokenVertEquiv.symm q₂)) ↔
      (cycleGraph 4).twoTokenGraph.Adj (sumToC4Token q₁) (sumToC4Token q₂)
    rw [c4TokenVertEquiv.apply_symm_apply, c4TokenVertEquiv.apply_symm_apply]
    exact (c4_twoToken_adj_iff q₁ q₂).symm

private lemma completeBipartite_inl_degree_ne_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (hcard : Fintype.card V ≠ Fintype.card W)
    (v : V) (w : W) :
    (completeBipartiteGraph V W).degree (.inl v) ≠
      (completeBipartiteGraph V W).degree (.inr w) := by
  have hl : (completeBipartiteGraph V W).degree (.inl v) = Fintype.card W := by
    rw [← SimpleGraph.ncard_neighborSet]
    have hns : (completeBipartiteGraph V W).neighborSet (.inl v) = Set.range Sum.inr := by
      ext x; rcases x with a | b <;> simp [completeBipartiteGraph_adj]
    rw [hns, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]
  have hr : (completeBipartiteGraph V W).degree (.inr w) = Fintype.card V := by
    rw [← SimpleGraph.ncard_neighborSet]
    have hns : (completeBipartiteGraph V W).neighborSet (.inr w) = Set.range Sum.inl := by
      ext x; rcases x with a | b <;> simp [completeBipartiteGraph_adj]
    rw [hns, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]
  rw [hl, hr]
  exact hcard.symm

private lemma completeBipartite_aut_split {V W : Type*} [Fintype V] [Fintype W]
    (hcard : Fintype.card V ≠ Fintype.card W)
    (α : completeBipartiteGraph V W ≃g completeBipartiteGraph V W) :
    (∀ v : V, ∃ v' : V, α (Sum.inl v) = Sum.inl v') ∧
      (∀ w : W, ∃ w' : W, α (Sum.inr w) = Sum.inr w') := by
  classical
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · rcases h : α (Sum.inl v) with v' | w'
    · exact ⟨v', rfl⟩
    · have hdeg := α.degree_eq (Sum.inl v)
      rw [h] at hdeg
      exact (completeBipartite_inl_degree_ne_inr hcard v w' hdeg.symm).elim
  · rcases h : α (Sum.inr w) with v' | w'
    · have hdeg := α.degree_eq (Sum.inr w)
      rw [h] at hdeg
      exact (completeBipartite_inl_degree_ne_inr hcard v' w hdeg).elim
    · exact ⟨w', rfl⟩

private noncomputable def completeBipartiteAutMulEquivPermProd {V W : Type*}
    [Finite V] [Finite W] (hcard : Nat.card V ≠ Nat.card W) :
    (completeBipartiteGraph V W ≃g completeBipartiteGraph V W) ≃*
      Equiv.Perm V × Equiv.Perm W := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have hcard' : Fintype.card V ≠ Fintype.card W := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  let fstFun (α : completeBipartiteGraph V W ≃g completeBipartiteGraph V W) (v : V) : V :=
    ((completeBipartite_aut_split hcard' α).1 v).choose
  let sndFun (α : completeBipartiteGraph V W ≃g completeBipartiteGraph V W) (w : W) : W :=
    ((completeBipartite_aut_split hcard' α).2 w).choose
  have hfst_spec : ∀ α v, α (Sum.inl v) = Sum.inl (fstFun α v) :=
    fun α v ↦ ((completeBipartite_aut_split hcard' α).1 v).choose_spec
  have hsnd_spec : ∀ α w, α (Sum.inr w) = Sum.inr (sndFun α w) :=
    fun α w ↦ ((completeBipartite_aut_split hcard' α).2 w).choose_spec
  let toProd (α : completeBipartiteGraph V W ≃g completeBipartiteGraph V W) :
      Equiv.Perm V × Equiv.Perm W :=
    (Equiv.ofBijective (fstFun α)
        ⟨fun v₁ v₂ hv ↦ Sum.inl.inj (α.injective (by rw [hfst_spec α v₁, hfst_spec α v₂, hv])),
         fun v' ↦ by
           obtain ⟨v, hv⟩ := (completeBipartite_aut_split hcard' α.symm).1 v'
           refine ⟨v, Sum.inl.inj (α := V) (β := W) ?_⟩
           rw [← hfst_spec α v, ← hv, α.apply_symm_apply]⟩,
      Equiv.ofBijective (sndFun α)
        ⟨fun w₁ w₂ hw ↦ Sum.inr.inj (α.injective (by rw [hsnd_spec α w₁, hsnd_spec α w₂, hw])),
         fun w' ↦ by
           obtain ⟨w, hw⟩ := (completeBipartite_aut_split hcard' α.symm).2 w'
           refine ⟨w, Sum.inr.inj (α := V) (β := W) ?_⟩
           rw [← hsnd_spec α w, ← hw, α.apply_symm_apply]⟩)
  let fromProd (p : Equiv.Perm V × Equiv.Perm W) :
      completeBipartiteGraph V W ≃g completeBipartiteGraph V W :=
    completeBipartiteGraphCongr p.1 p.2
  refine
    { toFun := toProd
      invFun := fromProd
      left_inv := fun α ↦ RelIso.ext fun x ↦ by
        rcases x with v | w
        · exact (hfst_spec α v).symm
        · exact (hsnd_spec α w).symm
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext
        (Equiv.ext fun v ↦ Sum.inl.inj (hfst_spec (fromProd (p₁, p₂)) v).symm)
        (Equiv.ext fun w ↦ Sum.inr.inj (hsnd_spec (fromProd (p₁, p₂)) w).symm)
      map_mul' := fun α₁ α₂ ↦ Prod.ext
        (Equiv.ext fun v ↦ Sum.inl.inj <| by
          change Sum.inl (fstFun (α₁ * α₂) v) = Sum.inl (fstFun α₁ (fstFun α₂ v))
          rw [← hfst_spec (α₁ * α₂) v, ← hfst_spec α₁ (fstFun α₂ v), ← hfst_spec α₂ v]
          rfl)
        (Equiv.ext fun w ↦ Sum.inr.inj <| by
          change Sum.inr (sndFun (α₁ * α₂) w) = Sum.inr (sndFun α₁ (sndFun α₂ w))
          rw [← hsnd_spec (α₁ * α₂) w, ← hsnd_spec α₁ (sndFun α₂ w), ← hsnd_spec α₂ w]
          rfl) }

/-- Order-`4` sharpness: `|Aut(F_2(C_4))| = 48` (`4! * 2!`), strictly larger than the
product-case formula `2^(2 - 1) * |Aut(C_4)| = 2 * 8 = 16` (Section 10). -/
theorem natCard_aut_twoTokenGraph_cycleGraph_four :
    Nat.card ((cycleGraph 4).twoTokenGraph ≃g (cycleGraph 4).twoTokenGraph) = 48 := by
  let e : ((cycleGraph 4).twoTokenGraph ≃g (cycleGraph 4).twoTokenGraph) ≃*
      (completeBipartiteGraph (Fin 4) (Fin 2) ≃g completeBipartiteGraph (Fin 4) (Fin 2)) :=
    { toEquiv :=
        { toFun := fun α ↦ cycleGraph_four_twoTokenGraph_iso_completeBipartite.symm.trans
            (α.trans cycleGraph_four_twoTokenGraph_iso_completeBipartite)
          invFun := fun β ↦ cycleGraph_four_twoTokenGraph_iso_completeBipartite.trans
            (β.trans cycleGraph_four_twoTokenGraph_iso_completeBipartite.symm)
          left_inv := fun α ↦ RelIso.ext fun P ↦ by simp
          right_inv := fun β ↦ RelIso.ext fun x ↦ by simp }
      map_mul' := fun α₁ α₂ ↦ RelIso.ext fun x ↦ by
        simp [RelIso.mul_apply] }
  let ePerm := completeBipartiteAutMulEquivPermProd (V := Fin 4) (W := Fin 2)
    (by simp)
  rw [Nat.card_congr (e.trans ePerm).toEquiv, Nat.card_prod, Nat.card_perm, Nat.card_perm,
    Nat.card_fin, Nat.card_fin]
  decide

/-- The automorphism group of `cycleGraph 4` has order `8`, so `2 * |Aut(C_4)| = 16 ≠ 48`. -/
theorem natCard_aut_cycleGraph_four :
    Nat.card (cycleGraph 4 ≃g cycleGraph 4) = 8 := by
  classical
  let s : Finset (Fin 4 ≃ Fin 4) :=
    Finset.univ.filter fun e ↦ ∀ x y : Fin 4,
      (cycleGraph 4).Adj (e x) (e y) ↔ (cycleGraph 4).Adj x y
  have hs : s.card = 8 := by decide
  have heq : (cycleGraph 4 ≃g cycleGraph 4) ≃ s :=
    { toFun := fun σ ↦ ⟨σ.toEquiv, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun x y ↦ σ.map_rel_iff'⟩⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e, fun {x y} ↦ (Finset.mem_filter.mp he).2 x y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hs]

private lemma not_mem_tokenPair_of_ne {x a b : Fin 4} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    x ∈ ((tokenPair hab).1 : Set (Fin 4))ᶜ := by
  simp only [Set.mem_compl_iff, Finset.mem_coe, mem_tokenPair_iff]
  exact fun h ↦ h.elim hxa hxb

private lemma cycleGraph_four_not_connected_zero_two {a b : Fin 4}
    (ha : a ∈ ((tokenPair (by decide : (0 : Fin 4) ≠ 2)).1 : Set (Fin 4))ᶜ)
    (hb : b ∈ ((tokenPair (by decide : (0 : Fin 4) ≠ 2)).1 : Set (Fin 4))ᶜ)
    (hne : a ≠ b) :
    let S := ((tokenPair (by decide : (0 : Fin 4) ≠ 2)).1 : Set (Fin 4))ᶜ
    ((cycleGraph 4).induce S).connectedComponentMk ⟨a, ha⟩ ≠
      ((cycleGraph 4).induce S).connectedComponentMk ⟨b, hb⟩ := by
  intro S h
  obtain ⟨w⟩ := ConnectedComponent.exact h
  cases w with
  | nil => exact hne rfl
  | cons hadj _ =>
    rename_i z _
    have haz : (cycleGraph 4).Adj a z.1 := hadj
    have hz := z.2
    have ha' := ha
    simp only [Set.mem_compl_iff, Finset.mem_coe, mem_tokenPair_iff] at ha' hz
    fin_cases a <;> fin_cases z <;> simp_all [cycleGraph_four_adj_iff]

private lemma cycleGraph_four_not_connected_one_three {a b : Fin 4}
    (ha : a ∈ ((tokenPair (by decide : (1 : Fin 4) ≠ 3)).1 : Set (Fin 4))ᶜ)
    (hb : b ∈ ((tokenPair (by decide : (1 : Fin 4) ≠ 3)).1 : Set (Fin 4))ᶜ)
    (hne : a ≠ b) :
    let S := ((tokenPair (by decide : (1 : Fin 4) ≠ 3)).1 : Set (Fin 4))ᶜ
    ((cycleGraph 4).induce S).connectedComponentMk ⟨a, ha⟩ ≠
      ((cycleGraph 4).induce S).connectedComponentMk ⟨b, hb⟩ := by
  intro S h
  obtain ⟨w⟩ := ConnectedComponent.exact h
  cases w with
  | nil => exact hne rfl
  | cons hadj _ =>
    rename_i z _
    have haz : (cycleGraph 4).Adj a z.1 := hadj
    have hz := z.2
    have ha' := ha
    simp only [Set.mem_compl_iff, Finset.mem_coe, mem_tokenPair_iff] at ha' hz
    fin_cases a <;> fin_cases z <;> simp_all [cycleGraph_four_adj_iff]

private lemma cycleGraph_four_isTwinTwoCut_zero_two :
    tokenPair (by decide : (0 : Fin 4) ≠ 2) ∈ twinTwoCuts (cycleGraph 4) := by
  rw [mem_twinTwoCuts_iff, isTwinTwoCut_iff]
  refine ⟨0, 2, by decide, rfl, cycleGraph_four_isTwins_zero_two, ?_⟩
  refine ⟨⟨_, _, cycleGraph_four_not_connected_zero_two
    (not_mem_tokenPair_of_ne (by decide) (by decide) (by decide))
    (not_mem_tokenPair_of_ne (by decide) (by decide) (by decide)) (by decide : (1 : Fin 4) ≠ 3)⟩⟩

private lemma cycleGraph_four_isTwinTwoCut_one_three :
    tokenPair (by decide : (1 : Fin 4) ≠ 3) ∈ twinTwoCuts (cycleGraph 4) := by
  have htw : (cycleGraph 4).IsTwin 1 3 := by
    rw [isTwin_iff_neighborSet_sdiff_eq]
    refine ⟨by decide, Set.ext fun x ↦ ?_⟩
    fin_cases x <;> decide
  rw [mem_twinTwoCuts_iff, isTwinTwoCut_iff]
  refine ⟨1, 3, by decide, rfl, htw, ?_⟩
  refine ⟨⟨_, _, cycleGraph_four_not_connected_one_three
    (not_mem_tokenPair_of_ne (by decide) (by decide) (by decide))
    (not_mem_tokenPair_of_ne (by decide) (by decide) (by decide)) (by decide : (0 : Fin 4) ≠ 2)⟩⟩

/-- Order-`4` sharpness for component-switch commutation (Section 10): in `cycleGraph 4`, the
component switches `τ_{{0, 2}, {1}}` and `τ_{{1, 3}, {0}}` do not commute. -/
theorem cycleGraph_four_componentSwitch_not_commute :
    ∃ (S₁ S₂ : twinTwoCuts (cycleGraph 4))
      (C₁ : ((cycleGraph 4).induce (S₁.1.1 : Set (Fin 4))ᶜ).ConnectedComponent)
      (C₂ : ((cycleGraph 4).induce (S₂.1.1 : Set (Fin 4))ᶜ).ConnectedComponent),
      ¬ Commute (componentSwitch (cycleGraph 4) S₁ C₁) (componentSwitch (cycleGraph 4) S₂ C₂) := by
  let S₁ : twinTwoCuts (cycleGraph 4) := ⟨tokenPair (by decide : (0 : Fin 4) ≠ 2),
    cycleGraph_four_isTwinTwoCut_zero_two⟩
  let S₂ : twinTwoCuts (cycleGraph 4) := ⟨tokenPair (by decide : (1 : Fin 4) ≠ 3),
    cycleGraph_four_isTwinTwoCut_one_three⟩
  let h1S1 : (1 : Fin 4) ∉ S₁.1.1 := not_mem_tokenPair_of_ne (by decide) (by decide) (by decide)
  let h0S2 : (0 : Fin 4) ∉ S₂.1.1 := not_mem_tokenPair_of_ne (by decide) (by decide) (by decide)
  let h3S1 : (3 : Fin 4) ∉ S₁.1.1 := not_mem_tokenPair_of_ne (by decide) (by decide) (by decide)
  let h2S2 : (2 : Fin 4) ∉ S₂.1.1 := not_mem_tokenPair_of_ne (by decide) (by decide) (by decide)
  let C₁ : ((cycleGraph 4).induce (S₁.1.1 : Set (Fin 4))ᶜ).ConnectedComponent :=
    ((cycleGraph 4).induce (S₁.1.1 : Set (Fin 4))ᶜ).connectedComponentMk ⟨1, h1S1⟩
  let C₂ : ((cycleGraph 4).induce (S₂.1.1 : Set (Fin 4))ᶜ).ConnectedComponent :=
    ((cycleGraph 4).induce (S₂.1.1 : Set (Fin 4))ᶜ).connectedComponentMk ⟨0, h0S2⟩
  refine ⟨S₁, S₂, C₁, C₂, fun hcomm ↦ ?_⟩
  let P₀₁ : {s : Finset (Fin 4) // s.card = 2} := tokenPair (by decide : (0 : Fin 4) ≠ 1)
  let P₁₂ : {s : Finset (Fin 4) // s.card = 2} := tokenPair (by decide : (1 : Fin 4) ≠ 2)
  let P₀₃ : {s : Finset (Fin 4) // s.card = 2} := tokenPair (by decide : (0 : Fin 4) ≠ 3)
  let τ₁ := componentSwitch (cycleGraph 4) S₁ C₁
  let τ₂ := componentSwitch (cycleGraph 4) S₂ C₂
  have h1_01 : τ₁ P₀₁ = P₁₂ := by
    have h := componentSwitch_apply_tokenPair_mem (S := S₁) (C := C₁)
      (by decide : (0 : Fin 4) ≠ 2) rfl h1S1 rfl
      (by decide : (0 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 1)
    dsimp only [τ₁, P₀₁, P₁₂]
    rw [h, tokenPair_comm]
  have h2_01 : τ₂ P₀₁ = P₀₃ := by
    have h := componentSwitch_apply_tokenPair_mem (S := S₂) (C := C₂)
      (by decide : (1 : Fin 4) ≠ 3) rfl h0S2 rfl
      (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
    have hswap : P₀₁ = tokenPair (by decide : (1 : Fin 4) ≠ 0) := tokenPair_comm _
    dsimp only [τ₂]
    rw [hswap, h, tokenPair_comm]
  have h2_12 : τ₂ P₁₂ = P₁₂ := by
    refine componentSwitch_apply_of_mem_not_component S₂ C₂
      ((mem_tokenPair_iff (by decide : (1 : Fin 4) ≠ 2)).mpr (.inr rfl)) h2S2 ?_
    exact cycleGraph_four_not_connected_one_three h2S2 h0S2 (by decide)
  have h1_03 : τ₁ P₀₃ = P₀₃ := by
    refine componentSwitch_apply_of_mem_not_component S₁ C₁
      ((mem_tokenPair_iff (by decide : (0 : Fin 4) ≠ 3)).mpr (.inr rfl)) h3S1 ?_
    exact cycleGraph_four_not_connected_zero_two h3S1 h1S1 (by decide)
  have happ := congrArg
    (fun α : (cycleGraph 4).twoTokenGraph ≃g (cycleGraph 4).twoTokenGraph ↦ α P₀₁) hcomm.eq
  simp only [RelIso.mul_apply] at happ
  change τ₁ (τ₂ P₀₁) = τ₂ (τ₁ P₀₁) at happ
  rw [h2_01, h1_03, h1_01, h2_12] at happ
  have hne : P₀₃ ≠ P₁₂ := fun h ↦ by
    rw [tokenPair_eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  exact hne happ

end CycleFourSharpness

end Papers.arxiv_2610_14135
