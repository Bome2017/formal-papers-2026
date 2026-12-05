module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.IndependentSubU
import Mathlib.Tactic.Zify

/-!
# Independent Rooted Step Theorem and Step-1 Extraction (`arXiv:2610.09648`)

Proves `indepChildMinReturn_length_eq_candMinLen`, `indepSelected_case2_spec`,
`indepSelected_case3_subA_spec`, Lemma 3.7 (`lem_independent_root_step`), and the Case-1 /
Step-1 reduction theorems (`rootedOrient_otherRed_step`, `indepRootOrient_step1_to_C`) for
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.indepChildMinReturn_length_eq_candMinLen`: exact equality between
  `indepChildMinReturn` length and `candMinLen JC (rootedOrient false JC) R' 0 u`.
* `lem_independent_root_step`: Lemma 3.7, complete bounds for `indepSelectedInput` and
  `indepSelectedReturn`.
* `Papers.arxiv_2610_09648.rootedOrient_otherRed_step`: Case-1 / `ecc`-preserving step
  reducing a long minimum `CandValid` return in `rootedOrient isH J` to an `isOtherRedComp`
  child call.
* `Papers.arxiv_2610_09648.indepRootOrient_step1_to_C`: even-diameter Step-1 reduction from a
  long selected `Y` path in `indepRootOrient` to a `𝒞` call at eccentricity `≤ r - 1`.

## Source correspondence

* `new.tex`, Section 3.2 (`\label{lem:independent-root-step}`,
  lines 327–344) and Section 5 (`\label{lem:farthest-extraction}`, lines 449–459).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2 ArmedRootedGraph

section IndepCase2AndSubASpecs
variable {V : Type*}

/-- When `ChildReturnCand JC (rootedOrient false JC) R' g z' u` is nonempty, `indepChildMinReturn`
attains `candMinLen JC (rootedOrient false JC) R' 0 u`. -/
lemma indepChildMinReturn_length_eq_candMinLen {α β : Type*} (JC : ArmedRootedGraph α β)
    {R' g z' : ℕ} {u : α ⊕ ℕ} (hu : u ∈ JC.ordVerts)
    (hne : ∃ qC : JC.graph.Walk u JC.root,
      ChildReturnCand JC (rootedOrient false JC) R' g z' u qC) :
    (indepChildMinReturn JC R' g z' hu).length = candMinLen JC (rootedOrient false JC) R' 0 u := by
  obtain ⟨hcand, hmin⟩ := indepChildMinReturn_spec JC hu hne
  have hle : candMinLen JC (rootedOrient false JC) R' 0 u ≤
      (indepChildMinReturn JC R' g z' hu).length := candMinLen_le hcand.1
  obtain ⟨q₀, hq₀_cand, hq₀_len⟩ := exists_candValid_length_eq_candMinLen ⟨_, hcand.1⟩
  have hq₀_C : q₀.length ≤ boundC R' z' := (hq₀_len.symm ▸ hle).trans hcand.2.1
  have hq₀_A : (q₀.length : ℤ) ≤ (boundA R' : ℤ) - g := by
    have := hcand.2.2; omega
  have hge : (indepChildMinReturn JC R' g z' hu).length ≤ q₀.length :=
    hmin q₀ ⟨hq₀_cand, hq₀_C, hq₀_A⟩
  omega

private lemma case2_diag_bounds {α β : Type*} (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v u : α ⊕ ℕ} (huv : u = v)
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {e₁ e₂ : β ⊕ ℕ} (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v)
    (hne' : e₁ ≠ e₂) (harm : ∀ hs : v ∈ J.armTargets,
      J.mainArm v hs = h₁.toWalk ∧ J.secArm v hs = h₂.toWalk)
    (heq : indepRootOrient J = case2_glueOrientation J hconn hv huniq h₁ h₂
      (rootedOrient false (case2Child J hconn hv huniq)))
    {R g : ℕ} (hu : u ∈ J.ordVerts) (hzR : J.graph.dist J.root u ≤ R) (hg : g ≤ 2 * R - 7) :
    let p := h₁.toWalk.copy rfl huv.symm
    let q := h₂.symm.toWalk.copy huv.symm rfl
    (p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundC R (J.graph.dist J.root u) ∧ p.length ≤ boundA R - g ∧
      (p.length : ℤ) ≤ (boundF R : ℤ) - g ∧ p.length ≤ boundI R (J.graph.dist J.root u)) ∧
    (CandValid J (indepRootOrient J) R g u q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧ q.length ≤ boundA R - g ∧
      (q.length : ℤ) ≤ (boundF R : ℤ) - g ∧ q.length ≤ boundI R (J.graph.dist J.root u)) ∧
    p.length = 1 ∧ q.length = 1 := by
  subst huv
  dsimp only
  have hd1 : J.graph.dist J.root u = 1 := dist_eq_one_of_mem_rootNeighbors J hv
  have hR1 : 1 ≤ R := hd1 ▸ hzR
  have hlks := case2_glueOrientation_rootLinks J hconn hv huniq h₁ h₂ hne'
    (rootedOrient false (case2Child J hconn hv huniq))
  have hp_p : h₁.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₁).mpr h₁.ne
  have hq_p : h₂.symm.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₂.symm).mpr h₂.symm.ne
  have hp_len : h₁.toWalk.length = 1 := Graph.IsLink.length_toWalk h₁
  have hq_len : h₂.symm.toWalk.length = 1 := Graph.IsLink.length_toWalk h₂.symm
  have h1_I : 1 ≤ boundI R (J.graph.dist J.root u) := by rw [hd1, boundI_one]
  have h1_C : 1 ≤ boundC R (J.graph.dist J.root u) := by rw [hd1, boundC_one]; omega
  obtain ⟨h1_A, h1_F, h1_W⟩ := core_vertex_tail_bounds_of_le (w := 1) hR1 hg
  have h1_W' : 1 ≤ boundW R (J.graph.dist J.root u) := by rw [hd1, boundW_one hR1]; omega
  have hq_cand : CandValid J (indepRootOrient J) R g u h₂.symm.toWalk := by
    rw [heq, candValid_def]; refine ⟨hq_p, hlks.2, ?_⟩
    by_cases htar : u ∈ J.armTargets
    · right
      have hsec_rev : h₂.symm.toWalk = Graph.Walk.nil.append (J.secArm u htar).reverse := by
        rw [(harm htar).2, Graph.IsLink.reverse_toWalk, Graph.Walk.nil_append]
      have hpos := (isPosReturn_def J _ h₂.symm.toWalk u).mpr
        ⟨hq_p, hlks.2, htar, .nil, Or.inr hsec_rev, by simp, fun z hz ↦ by
          simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
      exact ⟨u, hpos, by omega, by omega, by omega⟩
    · left
      have he_ord : e₂ ∈ J.ordEdges := (mem_ordEdges_iff J).mpr ⟨h₂.edge_mem, fun hm ↦ by
        obtain ⟨s, hs, _⟩ := (mem_armEdges_iff J).mp hm
        exact htar ((mem_singleton_iff.mp (case2_targets_sub_step J hv huniq hs)) ▸ hs)⟩
      obtain ⟨e₀, rfl⟩ := J.ordEdges_eq_inl he_ord
      exact (isZeroReturn_def J _ h₂.symm.toWalk).mpr
        ⟨hq_p, hlks.2, e₀, u, h₂.symm, .nil, (Graph.Walk.nil_append _).symm, hu, fun z hz ↦ by
          simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
  rw [Graph.Walk.copy_rfl_rfl, Graph.Walk.copy_rfl_rfl]
  exact ⟨⟨hp_p, heq ▸ hlks.1, by omega, by omega, by omega, by omega⟩,
    ⟨hq_cand, by omega, by omega, by omega, by omega⟩, hp_len, hq_len⟩

/-- Case 2 specification for `indepSelectedInput` and `indepSelectedReturn`, including exact
`childMin + 1` length when `u ≠ v` and `length = 1` when `u = v`. -/
theorem indepSelected_case2_spec {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hnlt : ¬ J.graph.ecc J.root < R) (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (huniq : ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v)
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let v := huniq.choose; let hv := huniq.choose_spec.1; let hu_u := huniq.choose_spec.2
    let JC := case2Child J hconn hv hu_u
    let g := 2 * (ρ + R - D) - 9
    let p := indepSelectedInput J R g hu
    let q := indepSelectedReturn J R g hu
    (p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundC R (J.graph.dist J.root u) ∧ p.length ≤ boundA R - g ∧
      (p.length : ℤ) ≤ (boundF R : ℤ) - g ∧ p.length ≤ boundI R (J.graph.dist J.root u)) ∧
    (CandValid J (indepRootOrient J) R g u q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧ q.length ≤ boundA R - g ∧
      (q.length : ℤ) ≤ (boundF R : ℤ) - g ∧ q.length ≤ boundI R (J.graph.dist J.root u)) ∧
    ((u = v ∧ p.length = 1 ∧ q.length = 1) ∨
      (∃ (huv : u ≠ v),
        let huC := case2Child_ord_mem_step J hconn hv hu_u hu huv
        let qC := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huC
        q.length = qC.length + 1 ∧
        ChildReturnCand JC (rootedOrient false JC) (R - 1) g
          (J.graph.dist J.root u - 1) u qC)) := by
  classical
  dsimp only
  set v := huniq.choose; set hv := huniq.choose_spec.1; set hu_u := huniq.choose_spec.2
  set hl := case2_exists_two_root_links J hv hu_u
  set h₁ := hl.choose_spec.choose_spec.choose
  set h₂ := hl.choose_spec.choose_spec.choose_spec.choose
  have hne' := hl.choose_spec.choose_spec.choose_spec.choose_spec.1
  have harm := hl.choose_spec.choose_spec.choose_spec.choose_spec.2
  have _hρD : ρ ≤ D := rho_le_D_ord_step hD hρ hu
  have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist_step hu
  have hzR : J.graph.dist J.root u ≤ R :=
    (J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR
  have hR1 : 1 ≤ R := hz_pos.trans hzR
  have hg_le7 : 2 * (ρ + R - D) - 9 ≤ 2 * R - 7 := by omega
  have hFA := boundF_le_boundA_sub_step hR1 hg_le7
  have heq := indepRootOrient_case2_choose J hconn huniq
  dsimp only at heq
  have hsel := indepSelected_case2_eq J (R := R) (g := 2 * (ρ + R - D) - 9) hnlt hconn huniq hu
  by_cases huv : u = v
  · obtain ⟨hp_b, hq_b, hpl, hql⟩ :=
      case2_diag_bounds J hconn huv hv hu_u h₁ h₂ hne' harm heq hu hzR hg_le7
    rw [(hsel.1 huv).1, (hsel.1 huv).2]
    exact ⟨hp_b, hq_b, Or.inl ⟨huv, hpl, hql⟩⟩
  · obtain ⟨v₀, hv₀⟩ := case2_rootNeighbor_inl J hv hu_u
    let JC := case2Child J hconn hv hu_u
    have hAC := case2Child_isAmbientAux hA hconn hv hu_u hv₀
    have huC := case2Child_ord_mem_step J hconn hv hu_u hu huv
    have heccC : JC.graph.ecc JC.root ≤ R - 1 := by
      rw [case2Child_root]; have hcc := case2Child_ecc_add_one J hconn hv hu_u
      dsimp only [JC]; omega
    have hdC := case2Child_dist_pred_step J hconn hv hu_u hu
    obtain ⟨hne_in, hne_ret⟩ := ambient_childCand_nonempty hAC hG hD hρ heccC
      hR1 hR_lt hlam rfl huC hdC.le hzR
    obtain ⟨⟨hpC_p, hpC_fo, hpC_C, hpC_A⟩, -⟩ := indepChildMinInput_spec JC huC hne_in
    obtain ⟨⟨hqC_c, hqC_C, hqC_A⟩, -⟩ := indepChildMinReturn_spec JC huC hne_ret
    have hqCd := (candValid_def JC (rootedOrient false JC) (R - 1) 0 u _).mp hqC_c
    obtain ⟨hp_p, hp_fo, _, hp_I, hp_F⟩ := case2_restore_input J hconn hv hu_u h₁ h₂ hne'
      (rootedOrient false JC) u hu _ hpC_p hpC_fo hpC_C hpC_A hR1 hzR
    obtain ⟨hq_c, hq_len, hq_I, hq_F⟩ := case2_restore_return J hconn hv hu_u h₁ h₂ hne' harm
      (rootedOrient false JC) u hu _ hqCd.1 hqCd.2.1 hqC_C hqC_A hR1 hzR
    rw [(hsel.2 huv).1, (hsel.2 huv).2]
    exact ⟨⟨hp_p, heq ▸ hp_fo, hp_I.trans (boundI_le_boundC hz_pos hzR),
        (hp_I.trans (boundI_le_boundF hz_pos hzR)).trans hFA, hp_F, hp_I⟩,
      ⟨heq ▸ hq_c, hq_I.trans (boundI_le_boundC hz_pos hzR),
        (hq_I.trans (boundI_le_boundF hz_pos hzR)).trans hFA, hq_F, hq_I⟩,
      Or.inr ⟨huv, hq_len, hqC_c, hqC_C, hqC_A⟩⟩

/-- Case 3 `subA` specification for `indepSelectedInput` and `indepSelectedReturn`. -/
theorem indepSelected_case3_subA_spec {α β : Type*} {J : ArmedRootedGraph α β} {R g : ℕ}
    (hR : J.graph.ecc J.root ≤ R) (hg : g ≤ 2 * R - 7)
    (hnlt : ¬ J.graph.ecc J.root < R) (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (hnotu : ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v)
    {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts) (huA : u ∈ V(subA J)) :
    let p := indepSelectedInput J R g hu
    let q := indepSelectedReturn J R g hu
    (p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundC R (J.graph.dist J.root u) ∧ p.length ≤ boundA R - g ∧
      p.length ≤ 2 * R ∧ (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u))) ∧
    (CandValid J (indepRootOrient J) R g u q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧ q.length ≤ boundA R - g ∧
      q.length ≤ 2 * R ∧ (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u))) := by
  classical
  dsimp only
  have htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂ :=
    (unique_or_two_rootNeighbors J (exists_rootNeighbor_ord_step hu)).resolve_left hnotu
  have hrestA : (indepRootOrient J).restrict (subA_le J) = subA_orient J := by
    rw [indepRootOrient_case3 J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  have hR_all : ∀ w ∈ V(J.graph), J.graph.dist J.root w ≤ R := fun w hw ↦
    (J.connected.dist_le_ecc J.root_mem hw).trans hR
  have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist_step hu
  have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
  have hR1 : 1 ≤ R := hz_pos.trans hzR
  have h2R : 2 * R ≤ boundA R - g := two_mul_le_boundA_sub_step hR1 hg
  have hne_r : u ≠ J.root := ((mem_ordVerts_iff J).mp hu).2.1
  have hsel := indepSelected_case3_subA_eq J (R := R) (g := g) hnlt hconn hnotu hu huA
  rw [hsel.1, hsel.2]
  have hp_spec := subAFixedInput_length_le J huA hR_all
  have hplen : ((subAFixedInput J huA).mapLe (subA_le J)).length =
      (subAFixedInput J huA).length := Graph.Walk.length_mapLe ..
  have hp_2R : ((subAFixedInput J huA).mapLe (subA_le J)).length ≤ 2 * R := by
    have := hp_spec.2.2.1 hne_r; omega
  have hq_p : ((subAFixedReturn J huA).mapLe (subA_le J)).IsPath :=
    (Graph.Walk.isPath_mapLe ..).mpr (subAFixedReturn_isPath J huA)
  have hq_fo : ((subAFixedReturn J huA).mapLe (subA_le J)).FollowsOrientation
      (indepRootOrient J) :=
    followsOrientation_mapLe_of_restrict (subA_le J) hrestA
      (subAFixedReturn_followsOrientation J huA)
  have hqlen : ((subAFixedReturn J huA).mapLe (subA_le J)).length =
      (subAFixedReturn J huA).length := Graph.Walk.length_mapLe ..
  have hq_spec := subAFixedReturn_length_le J huA hR_all
  have hq_2R : ((subAFixedReturn J huA).mapLe (subA_le J)).length ≤ 2 * R := by
    have := hq_spec.2.2.1 hne_r; omega
  have hq_cand : CandValid J (indepRootOrient J) R g u
      ((subAFixedReturn J huA).mapLe (subA_le J)) := by
    rw [candValid_def]; refine ⟨hq_p, hq_fo, ?_⟩
    by_cases htar : u ∈ J.armTargets
    · right
      have hsec : (subAFixedReturn J huA).mapLe (subA_le J) = (J.secArm u htar).reverse := by
        rw [subAFixedReturn_armTarget J htar]; exact mapLe_transfer_step ..
      have hql_eq : ((subAFixedReturn J huA).mapLe (subA_le J)).length =
          J.graph.dist J.root u := hqlen.trans (hq_spec.2.1 (Or.inr htar))
      have hI := hqlen.symm ▸ hq_spec.2.2.2.2.1 (Or.inr (Or.inl htar))
      have hW := hqlen.symm ▸ hq_spec.2.2.2.2.2 htar
      have hcf := (core_vertex_tail_bounds_of_le hzR hg).2.1
      refine ⟨u, (isPosReturn_def J _ _ u).mpr ⟨hq_p, hq_fo, htar, .nil,
        Or.inr (by simpa using hsec), by simp, fun z hz ↦ by
          simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩,
        hI, hW, by omega⟩
    · left
      obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
        subAFixedReturn_ordRootEdge_ordVerts J huA hu htar
      refine (isZeroReturn_def J (indepRootOrient J) _).mpr
        ⟨hq_p, hq_fo, e₀, y₀, h₀.mono (subA_le J), rA.mapLe (subA_le J), ?_, hy₀, fun z hz ↦ by
          rw [Graph.Walk.support_mapLe_eq_support] at hz; exact hrA_ord z hz⟩
      apply Graph.Walk.ext_edges
      have he := congrArg Graph.Walk.edges hpr
      simp [Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, he]
  refine ⟨⟨(Graph.Walk.isPath_mapLe ..).mpr (subAFixedInput_isPath J huA),
      followsOrientation_mapLe_of_restrict (subA_le J) hrestA
        (subAFixedInput_followsOrientation J huA),
      hplen ▸ hp_spec.2.2.2.1, hp_2R.trans h2R, hp_2R, fun hpos ↦ hplen ▸ hp_spec.2.2.2.2
        (Or.inl ((isRedLabel_def J _).mpr
          (Or.inl ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos))))⟩,
    ⟨hq_cand, hqlen ▸ hq_spec.2.2.2.1, hq_2R.trans h2R, hq_2R, fun hpos ↦ by
      rw [hqlen]; apply hq_spec.2.2.2.2.1
      by_cases htar : u ∈ J.armTargets
      · exact Or.inr (Or.inl htar)
      · exact Or.inr (Or.inr (subAFixedReturn_isMainArm_not_armTarget_ge_two J hu htar
          ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hpos)))⟩⟩

/-- Lemma 3.7 (`\label{lem:independent-root-step}`, `new.tex` lines 323–344): for `R < ρ`,
`D ≤ ρ + R`, `g = (2(ρ + R - D) - 9)_+`, and `J.graph.ecc J.root ≤ R`, `indepSelectedInput` and
`indepSelectedReturn` follow `indepRootOrient J` and satisfy `boundC R z`, `boundA R - g`, and
`boundI R z` (when `HasPosGeodesic J u`), with `CandValid J (indepRootOrient J) R g u`. -/
theorem lem_independent_root_step {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) :
    let g := 2 * (ρ + R - D) - 9
    let oJ := indepRootOrient J
    let z := J.graph.dist J.root u
    let p := indepSelectedInput J R g hu
    let q := indepSelectedReturn J R g hu
    (p.IsPath ∧ p.FollowsOrientation oJ ∧ p.length ≤ boundC R z ∧ p.length ≤ boundA R - g ∧
      (HasPosGeodesic J u → p.length ≤ boundI R z)) ∧
    (CandValid J oJ R g u q ∧ q.length ≤ boundC R z ∧ q.length ≤ boundA R - g ∧
      (HasPosGeodesic J u → q.length ≤ boundI R z)) := by
  classical
  induction J using rooted_measure_induction generalizing C u with
  | h J ih =>
    dsimp only
    have _hρD : ρ ≤ D := rho_le_D_ord_step hD hρ hu
    have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist_step hu
    have hzR : J.graph.dist J.root u ≤ R :=
      (J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR
    have hR1 : 1 ≤ R := hz_pos.trans hzR
    have hg_le7 : 2 * (ρ + R - D) - 9 ≤ 2 * R - 7 := by omega
    by_cases hlt : J.graph.ecc J.root < R
    · obtain ⟨⟨hp_p, hp_fo, hp_C, hp_A, -, hp_I⟩, ⟨hq_c, -, hq_C, hq_A, -, hq_I⟩⟩ :=
        indepSelected_lt_ecc_spec J hlt hg_le7 hu
      exact ⟨⟨hp_p, hp_fo, hp_C, hp_A, hp_I⟩, ⟨hq_c, hq_C, hq_A, hq_I⟩⟩
    · have hne := exists_rootNeighbor_ord_step hu
      by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
      · by_cases huniq : ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v
        · obtain ⟨⟨hp_p, hp_fo, hp_C, hp_A, -, hp_I⟩,
            ⟨hq_c, hq_C, hq_A, -, hq_I⟩, -⟩ :=
            indepSelected_case2_spec hA hG hD hρ hR hR_lt hlam hlt hconn huniq hu
          exact ⟨⟨hp_p, hp_fo, hp_C, hp_A, fun _ ↦ hp_I⟩, ⟨hq_c, hq_C, hq_A, fun _ ↦ hq_I⟩⟩
        · by_cases huA : u ∈ V(subA J)
          · obtain ⟨⟨hp_p, hp_fo, hp_C, hp_A, -, hp_I⟩,
              ⟨hq_c, hq_C, hq_A, -, hq_I⟩⟩ :=
              indepSelected_case3_subA_spec hR hg_le7 hlt hconn huniq hu huA
            exact ⟨⟨hp_p, hp_fo, hp_C, hp_A, hp_I⟩, ⟨hq_c, hq_C, hq_A, hq_I⟩⟩
          · obtain ⟨hp_p, hp_fo, hp_C, hp_A, hp_I, -⟩ :=
              indepSelectedInput_case3_subU_spec hA hG hD hρ hR hR_lt hlam hlt hconn huniq hu huA
            obtain ⟨hq_c, hq_C, hq_A, hq_I, -⟩ :=
              indepSelectedReturn_case3_subU_spec hA hG hD hρ hR hR_lt hlam hlt hconn huniq hu huA
            exact ⟨⟨hp_p, hp_fo, hp_C, hp_A, hp_I⟩, ⟨hq_c, hq_C, hq_A, hq_I⟩⟩
      · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
          simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
        let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
        have huK := Graph.mem_vertexSet_connectedComponentOf_self huD
        have huC : u ∈ (case1Child J Comp.2).ordVerts :=
          (case1Child_ordVerts J Comp.2) ▸ ⟨hu, huK⟩
        have heccK : (case1Child J Comp.2).graph.ecc (case1Child J Comp.2).root ≤ R := by
          rw [case1Child_root]; exact (case1Child_ecc_le J Comp.2).trans hR
        obtain ⟨⟨hpK, hfoK, hC_pK, hA_pK, hI_pK⟩, ⟨hqK_c, hC_qK, hA_qK, hI_qK⟩⟩ :=
          ih (case1Child J Comp.2) (case1Child_rootedMeasure_lt J hconn Comp.2)
            (case1Child_isAmbientAux hA Comp.2) heccK huC
        have hrest : (indepRootOrient J).restrict (case1Child_le J Comp.2) =
            indepRootOrient (case1Child J Comp.2) := by
          rw [indepRootOrient_case1 J hne hconn]; exact case1_glueOrientation_restrict ..
        have hd_eq : (case1Child J Comp.2).graph.dist (case1Child J Comp.2).root u =
            J.graph.dist J.root u := by
          rw [case1Child_root, case1Child_dist J Comp.2 (by
            rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ huK)]
        have hpos_iff := case1_hasPosGeodesic_iff J Comp.2 huK
        have hsel := indepSelected_case1_eq J (R := R) (g := 2 * (ρ + R - D) - 9) hlt hconn hu
        rw [hsel.1, hsel.2]
        exact ⟨⟨(Graph.Walk.isPath_copy ..).mpr ((Graph.Walk.isPath_mapLe ..).mpr hpK),
            (followsOrientation_copy_step ..).mpr
              (followsOrientation_mapLe_of_restrict (case1Child_le J Comp.2) hrest hfoK),
            by simpa [hd_eq] using hC_pK, by simpa using hA_pK,
            fun hp ↦ by simpa [hd_eq] using hI_pK (hpos_iff.mpr hp)⟩,
          ⟨case1_candValid_mapLe J Comp.2 hrest huK hqK_c,
            by simpa [hd_eq] using hC_qK, by simpa using hA_qK,
            fun hp ↦ by simpa [hd_eq] using hI_qK (hpos_iff.mpr hp)⟩⟩

end IndepCase2AndSubASpecs

section Step1AndOtherRedDescent

/-- Chain of Case-1 component restrictions `J →* J'` retaining real subgraph containment, depths,
arm targets, and root-avoiding walks. -/
structure Case1Chain {α β : Type*} (J J' : ArmedRootedGraph α β) : Prop where
  le : J'.graph ≤ J.graph
  root_eq : J'.root = J.root
  ordVerts_sub : J'.ordVerts ⊆ J.ordVerts
  armTargets_sub : J'.armTargets ⊆ J.armTargets
  mem_armTargets_of_mem : ∀ s ∈ J.armTargets, s ∈ V(J'.graph) → s ∈ J'.armTargets
  dist_eq : ∀ v ∈ V(J'.graph), J'.graph.dist J'.root v = J.graph.dist J.root v
  lift_avoiding_root : ∀ {a b : α ⊕ ℕ} (w : J.graph.Walk a b),
    a ∈ V(J'.graph) → a ≠ J.root → (∀ z ∈ w.support, z ≠ J.root) →
    (∀ z ∈ w.support, z ∈ V(J'.graph)) ∧ (∀ e ∈ w.edges, e ∈ E(J'.graph))

lemma Case1Chain.refl {α β : Type*} (J : ArmedRootedGraph α β) : Case1Chain J J :=
  ⟨le_rfl, rfl, Subset.rfl, Subset.rfl, fun _ hs _ ↦ hs, fun _ _ ↦ rfl,
    fun {_ _} w ha _ _ ↦ ⟨fun z hz ↦ w.support_subset_vertexSet ha z hz,
      fun _ he ↦ w.edges_subset_edgeSet he⟩⟩

lemma Case1Chain.trans {α β : Type*} {J₁ J₂ J₃ : ArmedRootedGraph α β}
    (h₁₂ : Case1Chain J₁ J₂) (h₂₃ : Case1Chain J₂ J₃) : Case1Chain J₁ J₃ where
  le := h₂₃.le.trans h₁₂.le
  root_eq := h₂₃.root_eq.trans h₁₂.root_eq
  ordVerts_sub := h₂₃.ordVerts_sub.trans h₁₂.ordVerts_sub
  armTargets_sub := h₂₃.armTargets_sub.trans h₁₂.armTargets_sub
  mem_armTargets_of_mem s hs hmem := h₂₃.mem_armTargets_of_mem s
    (h₁₂.mem_armTargets_of_mem s hs (h₂₃.le.vertexSet_mono hmem)) hmem
  dist_eq v hv :=
    (h₂₃.dist_eq v hv).trans (h₁₂.dist_eq v (h₂₃.le.vertexSet_mono hv))
  lift_avoiding_root {a b} w ha hanr hroot := by
    obtain ⟨hv₂, he₂⟩ := h₁₂.lift_avoiding_root w (h₂₃.le.vertexSet_mono ha) hanr hroot
    let w₂ := w.transfer h₁₂.le he₂
    have ha₂ : a ≠ J₂.root := h₁₂.root_eq.symm ▸ hanr
    have hr₂ : ∀ z ∈ w₂.support, z ≠ J₂.root := fun z hz ↦ by
      rw [Graph.Walk.support_transfer] at hz; exact h₁₂.root_eq.symm ▸ hroot z hz
    obtain ⟨hv₃, he₃⟩ := h₂₃.lift_avoiding_root w₂ ha ha₂ hr₂
    exact ⟨fun z hz ↦ hv₃ z (by simpa [w₂, Graph.Walk.support_transfer] using hz),
      fun e he ↦ he₃ e (by simpa [w₂, Graph.Walk.edges_transfer] using he)⟩

private lemma case1Child_chain {α β : Type*} (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    Case1Chain J (case1Child J hK) where
  le := case1Child_le J hK
  root_eq := case1Child_root J hK
  ordVerts_sub := (case1Child_ordVerts J hK) ▸ inter_subset_left
  armTargets_sub := (case1Child_armTargets J hK) ▸ inter_subset_left
  mem_armTargets_of_mem s hs hsV := by
    rw [case1Child_graph, case1Graph_vertexSet, mem_insert_iff] at hsV
    rw [case1Child_armTargets]
    exact ⟨hs, hsV.resolve_left (J.armTargets_subset hs).2⟩
  dist_eq v hv := by rw [case1Child_root]; exact case1Child_dist J hK hv
  lift_avoiding_root {a b} w ha hanr hroot := by
    classical
    rw [case1Child_graph, case1Graph_vertexSet, mem_insert_iff] at ha
    have haK : a ∈ V(K) := ha.resolve_left hanr
    have hwK : ∀ z ∈ w.support, z ∈ V(K) := fun z hz ↦ by
      have hwD : ∀ u ∈ w.support, u ∉ ({J.root} : Set (α ⊕ ℕ)) :=
        fun u hu h0 ↦ hroot u hu (mem_singleton_iff.mp h0)
      have haD : a ∈ V(J.graph.deleteVerts {J.root}) := by
        rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
        exact ⟨w.support_subset_vertexSet ((case1Child_le J hK).vertexSet_mono
          (by rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ haK))
          a w.start_mem_support, hanr⟩
      have htake : (J.graph.deleteVerts {J.root}).Walk a z :=
        (w.takeUntil z hz).transfer Graph.deleteVerts_le fun f hf ↦ by
          obtain ⟨x, y, hxy, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
          have hx : x ∈ w.support := w.support_takeUntil_subset_support hz
            (hdp ▸ by simp [Graph.Walk.support_append])
          have hy : y ∈ w.support := w.support_takeUntil_subset_support hz
            (hdp ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons])
          exact ((J.graph.deleteVerts_isLink {J.root}).mpr
            ⟨hxy, hwD x hx, hwD y hy⟩).edge_mem
      exact hK.isClosedSubgraph.mem_vertexSet_of_reachable haK (htake.reachable haD)
    refine ⟨fun z hz ↦ ?_, fun e he ↦ ?_⟩
    · rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ (hwK z hz)
    · obtain ⟨x, y, hxy, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
      have hx : x ∈ w.support := hdp ▸ by simp [Graph.Walk.support_append]
      have hy : y ∈ w.support := hdp ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons]
      rw [case1Child_graph]
      exact ((case1Graph_isLink J K).mpr
        ⟨hxy, mem_insert_of_mem _ (hwK x hx), mem_insert_of_mem _ (hwK y hy)⟩).edge_mem

private lemma candMinLen_case1Child_ge {α β : Type*} (isH : Bool) (J : ArmedRootedGraph α β)
    (hne : (rootNeighbors J).Nonempty) (hdisc : ¬ (J.graph.deleteVerts {J.root}).Connected)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ} (huK : u ∈ V(K))
    (huC : u ∈ (case1Child J hK).ordVerts) :
    candMinLen J (rootedOrient isH J) R 0 u ≤
      candMinLen (case1Child J hK) (rootedOrient isH (case1Child J hK)) R 0 u := by
  have heccK : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ R := by
    rw [case1Child_root]; exact (case1Child_ecc_le J hK).trans hR
  obtain ⟨qC, hqC_c, _⟩ := (rootedOrient_spec isH (case1Child J hK) heccK huC).2
  obtain ⟨q₀, hq₀_c, hq₀_len⟩ := exists_candValid_length_eq_candMinLen ⟨qC, hqC_c⟩
  have hrest : (rootedOrient isH J).restrict (case1Child_le J hK) =
      rootedOrient isH (case1Child J hK) := by
    rw [rootedOrient_case1 isH J hne hdisc]; exact case1_glueOrientation_restrict ..
  have hqJ := case1_candValid_mapLe J hK hrest huK hq₀_c
  simpa [hq₀_len] using candMinLen_le hqJ

private lemma candValid_isZeroReturn_subU {α β : Type*} (isH : Bool)
    (J : ArmedRootedGraph α β) (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (ho : isOtherRedComp J U) {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ}
    (huU : u ∈ V(U)) :
    let rule := subU_ruleFor isH J U
    let JC := subUChild J hconn htwo hU rule
    candMinLen J (rootedOrient isH J) R 0 u ≤
      candMinLen JC (rootedOrient true JC) (R - 1) 0 u + 2 * R := by
  classical
  dsimp only
  let rule := subU_ruleFor isH J U
  let JC := subUChild J hconn htwo hU rule
  have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU rule) ▸ Or.inl huU
  have heccC : JC.graph.ecc JC.root ≤ R - 1 := by
    have := subUChild_ecc_add_one_le J hconn htwo hU rule; dsimp only [JC]; omega
  obtain ⟨q₀, hq₀_c, _⟩ := (rootedOrient_spec true JC heccC huJC).2
  obtain ⟨qU, hqU_c, hqU_len⟩ := exists_candValid_length_eq_candMinLen ⟨q₀, hq₀_c⟩
  have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU ho hb
  have hagree : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      (((rootedOrient true JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
       ((rootedOrient true JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
      (((rootedOrient isH J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
       ((rootedOrient isH J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := fun {_} he heJ heC {_ _} hl h ↦ by
    rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
    rw [rootedOrient_case3 isH J hconn htwo]
    exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor isH J)
      (subA_orient J) _ hU he heJ heC hl).mpr h
  have hrestA : (rootedOrient isH J).restrict (subA_le J) = subA_orient J := by
    rw [rootedOrient_case3 isH J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp ho
  obtain ⟨s, hsA, rJ, hrJ_fo, hrJ_ord, hrJ_le⟩ : ∃ s ∈ subUAtts J U, ∃ rJ : J.graph.Walk u s,
      rJ.FollowsOrientation (rootedOrient isH J) ∧ (∀ z ∈ rJ.support, z ∈ J.ordVerts) ∧
      rJ.length ≤ qU.length := by
    rcases subU_restore_candValid J hconn htwo hU rule (rootedOrient isH J)
        (rootedOrient true JC) hagree huU hqU_c with
      ⟨s, hs0, rJ, -, hfo, hord, hl⟩ | ⟨s, hsP, rJ, -, hfo, hord, hl, -⟩
    · exact ⟨s, subUZeroAtts_mem_att hs0, rJ, hfo, hord, hl.le⟩
    · exact ⟨s, subUPosAtts_mem_att hsP, rJ, hfo, hord, by omega⟩
  have hs_subA := subUAtts_mem_subA hsA
  have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
  have hs_ntar : s ∉ J.armTargets := fun htar ↦ main_not_otherRed_step J
    ((isMainArmLabel_def J _).mpr ⟨s, htar, (branchRoot_armTarget J htar).symm⟩)
    (hall s (Or.inr hsA) ▸ hv₀)
  obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
    subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord hs_ntar
  obtain ⟨h₀J, w, -, hwp, hwfo, hwlen, hword⟩ := subUChild_glue_zero_return J hrestA rJ hrJ_fo
    hrJ_ord h₀ rA (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
  have hzero : IsZeroReturn J (rootedOrient isH J) (w.append h₀J.toWalk) :=
    (isZeroReturn_def J (rootedOrient isH J) _).mpr ⟨hwp, hwfo, e₀, y₀, h₀J, w, rfl, hy₀, hword⟩
  have hR_all : ∀ x ∈ V(J.graph), J.graph.dist J.root x ≤ R := fun x hx ↦
    (J.connected.dist_le_ecc J.root_mem hx).trans hR
  have hu_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inl huU)
  have hR1 : 1 ≤ R := (ord_pos_dist_step hu_ord).trans (hR_all u (J.ordVerts_subset hu_ord))
  have hs1 : 1 ≤ J.graph.dist J.root s := ord_pos_dist_step hs_ord
  have hA_len := (subAFixedReturn_length_le J hs_subA hR_all).2.2.1
    ((mem_ordVerts_iff J).mp hs_ord).2.1
  have hpr_len := congrArg Graph.Walk.length hpr
  have hq_cand : CandValid J (rootedOrient isH J) R 0 u (w.append h₀J.toWalk) :=
    isZeroReturn_candValid_step J hzero
  have hle := candMinLen_le hq_cand
  dsimp only [JC, rule] at hqU_len ⊢
  omega

/-- Case-1 / `ecc`-invariant descent step for a long `candMinLen` in `rootedOrient isH J`:
excludes `ecc < R`, Case 2, `subA`, main-arm, and blue components, producing a Case-1 descendant
`J'` of exact eccentricity `R` and an `isOtherRedComp` component `U` whose child `JC` preserves
the lower bound `boundA R - δ - 2 * R ≤ candMinLen JC (rootedOrient true JC) (R - 1) 0 u`. -/
theorem rootedOrient_otherRed_step {α β : Type*} (isH : Bool) (J : ArmedRootedGraph α β)
    {R δ : ℕ} (hR : J.graph.ecc J.root ≤ R) (hR2 : 2 ≤ R)
    (hF_lt : boundF R < boundA R - δ) (hAp_lt : boundA (R - 1) < boundA R - δ)
    (h2R_lt : 2 * R < boundA R - δ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts)
    (hmin : boundA R - δ ≤ candMinLen J (rootedOrient isH J) R 0 u) :
    ∃ (J' : ArmedRootedGraph α β) (_ : Case1Chain J J')
      (hconn' : (J'.graph.deleteVerts {J'.root}).Connected)
      (htwo' : ∃ v₁ ∈ rootNeighbors J', ∃ v₂ ∈ rootNeighbors J', v₁ ≠ v₂)
      (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J'.graph.deleteVerts V(subA J'))),
      J'.graph.ecc J'.root = R ∧ u ∈ J'.ordVerts ∧ u ∈ V(U) ∧ isOtherRedComp J' U ∧
      let JC := subUChild J' hconn' htwo' hU (subU_ruleFor isH J' U)
      JC.graph.ecc JC.root ≤ R - 1 ∧
      boundA R - δ - 2 * R ≤ candMinLen JC (rootedOrient true JC) (R - 1) 0 u := by
  induction J using rooted_measure_induction generalizing u with
  | h J ih =>
    have hlt_ecc : ¬ J.graph.ecc J.root < R := fun hlt ↦ by
      obtain ⟨-, ⟨q, hq, hq_C, -⟩⟩ := rootedOrient_spec isH J le_rfl hu
      have hz_ecc := J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)
      have hq_A := (hq_C.trans (boundC_le_boundA hz_ecc)).trans (boundA_mono (by omega :
        J.graph.ecc J.root ≤ R - 1))
      have hle := candMinLen_le (candValid_of_lt_ecc hlt (g := 0) (by omega) hq)
      omega
    have hecc_eq : J.graph.ecc J.root = R := le_antisymm hR (Nat.le_of_not_lt hlt_ecc)
    have hne := exists_rootNeighbor_ord_step hu
    by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
    · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
      · exfalso
        obtain ⟨-, ⟨q, hq, hq_I, -⟩⟩ := rootedOrient_case2_extra isH J hconn hv huniq hR hu
        have hIF := hq_I.trans (boundI_le_boundF (ord_pos_dist_step hu)
          ((J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR))
        have hle := candMinLen_le hq
        omega
      · have huA : u ∉ V(subA J) := fun huA ↦ by
          obtain ⟨-, ⟨q, hq, hq_C, hq_I, -⟩⟩ := rootedOrient_case3_extra isH J hconn htwo hR hu
          have hle := candMinLen_le hq
          by_cases hz2 : 2 ≤ J.graph.dist J.root u
          · have hIF := (hq_I (Or.inr (Or.inr ⟨huA, hz2⟩))).trans
              (boundI_le_boundF (ord_pos_dist_step hu)
                ((J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR))
            omega
          · have hz1 : J.graph.dist J.root u = 1 := by
              have := ord_pos_dist_step hu; omega
            rw [hz1, boundC_one] at hq_C
            omega
        have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
          simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
        obtain ⟨U, hU, huU⟩ : ∃ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
            (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))), u ∈ V(U) :=
          ⟨_, ((J.graph.deleteVerts V(subA J)).connectedComponentOf u huD).2,
            Graph.mem_vertexSet_connectedComponentOf_self huD⟩
        have ho_U : isOtherRedComp J U := by
          rcases subU_comp_color_cases J hconn htwo hU with hm | ho | hb
          · exfalso
            obtain ⟨-, ⟨q, hq, -, hq_I, -⟩⟩ := rootedOrient_case3_extra isH J hconn htwo hR hu
            have hpos := (isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mp (hm u (Or.inl huU))
            have hIF := (hq_I (Or.inl hpos)).trans (boundI_le_boundF (ord_pos_dist_step hu)
              ((J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR))
            have hle := candMinLen_le hq
            omega
          · exact ho
          · exfalso
            obtain ⟨-, ⟨q, hq, -, hq_I, -⟩⟩ := rootedOrient_case3_extra isH J hconn htwo hR hu
            have hIF := (hq_I (Or.inr (Or.inl ((isBlueComp_def J U).mp hb u (Or.inl huU)).1))).trans
              (boundI_le_boundF (ord_pos_dist_step hu)
                ((J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR))
            have hle := candMinLen_le hq
            omega
        have hstep : boundA R - δ - 2 * R ≤ candMinLen
            (subUChild J hconn htwo hU (subU_ruleFor isH J U))
            (rootedOrient true (subUChild J hconn htwo hU (subU_ruleFor isH J U))) (R - 1) 0 u :=
          Nat.sub_le_of_le_add
            (hmin.trans (candValid_isZeroReturn_subU isH J hconn htwo hU ho_U hR huU))
        have heccC : (subUChild J hconn htwo hU (subU_ruleFor isH J U)).graph.ecc
            (subUChild J hconn htwo hU (subU_ruleFor isH J U)).root ≤ R - 1 := by
          have := subUChild_ecc_add_one_le J hconn htwo hU (subU_ruleFor isH J U); omega
        exact ⟨J, Case1Chain.refl J, hconn, htwo, U, hU, hecc_eq, hu, huU, ho_U, heccC, hstep⟩
    · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
      let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
      have huK := Graph.mem_vertexSet_connectedComponentOf_self huD
      have huC : u ∈ (case1Child J Comp.2).ordVerts :=
        (case1Child_ordVerts J Comp.2) ▸ ⟨hu, huK⟩
      have heccK : (case1Child J Comp.2).graph.ecc (case1Child J Comp.2).root ≤ R := by
        rw [case1Child_root]; exact (case1Child_ecc_le J Comp.2).trans hR
      have hminC := candMinLen_case1Child_ge isH J hne hconn Comp.2 hR huK huC
      obtain ⟨J', hC', hconn', htwo', U, hU, hecc', hu', huU, ho, heccC, hmin'⟩ :=
        ih (case1Child J Comp.2) (case1Child_rootedMeasure_lt J hconn Comp.2) heccK huC
          (hmin.trans hminC)
      exact ⟨J', (case1Child_chain J Comp.2).trans hC', hconn', htwo', U, hU, hecc', hu', huU, ho,
        heccC, hmin'⟩

private lemma case1_isZeroReturn_mapLe' {α β : Type*} (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {oJ : J.graph.Orientation} {oK : (case1Child J hK).graph.Orientation}
    (hrest : oJ.restrict (case1Child_le J hK) = oK) {u : α ⊕ ℕ}
    {qK : (case1Child J hK).graph.Walk u (case1Child J hK).root}
    (hz : IsZeroReturn (case1Child J hK) oK qK) :
    IsZeroReturn J oJ ((qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK)) := by
  set q := (qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK)
  rcases (isZeroReturn_def ..).mp hz with ⟨hqK_p, hqK_fo, e₀, y₀, h₀, r, hq_eq, hy₀, hr_sup⟩
  have hKord : (case1Child J hK).ordVerts ⊆ J.ordVerts :=
    (case1Child_ordVerts J hK) ▸ inter_subset_left
  have hp : q.IsPath :=
    (Graph.Walk.isPath_copy ..).mpr ((Graph.Walk.isPath_mapLe (case1Child_le J hK) qK).mpr hqK_p)
  have hfo : q.FollowsOrientation oJ := (followsOrientation_copy_step ..).mpr
    (followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest hqK_fo)
  have h₀' : J.graph.IsLink (Sum.inl e₀) y₀ J.root := by
    rw [← case1Child_root J hK]; exact h₀.mono (case1Child_le J hK)
  refine (isZeroReturn_def ..).mpr ⟨hp, hfo, e₀, y₀, h₀', r.mapLe (case1Child_le J hK), ?_,
    hKord hy₀, fun z hz' ↦ by
      rw [Graph.Walk.support_mapLe_eq_support] at hz'; exact hKord (hr_sup z hz')⟩
  apply Graph.Walk.ext_edges
  have heq := congrArg Graph.Walk.edges hq_eq
  simp [q, Graph.Walk.edges_mapLe_eq_edges, Graph.IsLink.edges_toWalk, heq]

private lemma case1_isPosReturn_mapLe' {α β : Type*} (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {oJ : J.graph.Orientation} {oK : (case1Child J hK).graph.Orientation}
    (hrest : oJ.restrict (case1Child_le J hK) = oK) {u s : α ⊕ ℕ}
    {qK : (case1Child J hK).graph.Walk u (case1Child J hK).root}
    (hpK : IsPosReturn (case1Child J hK) oK qK s) :
    IsPosReturn J oJ ((qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK)) s := by
  set q := (qK.mapLe (case1Child_le J hK)).copy rfl (case1Child_root J hK)
  rcases (isPosReturn_def ..).mp hpK with ⟨hqK_p, hqK_fo, hs, r, hqr, hr_p, hr_sup⟩
  have hKord : (case1Child J hK).ordVerts ⊆ J.ordVerts :=
    (case1Child_ordVerts J hK) ▸ inter_subset_left
  have hp : q.IsPath :=
    (Graph.Walk.isPath_copy ..).mpr ((Graph.Walk.isPath_mapLe (case1Child_le J hK) qK).mpr hqK_p)
  have hfo : q.FollowsOrientation oJ := (followsOrientation_copy_step ..).mpr
    (followsOrientation_mapLe_of_restrict (case1Child_le J hK) hrest hqK_fo)
  have hs' : s ∈ J.armTargets := by rw [case1Child_armTargets] at hs; exact hs.1
  refine (isPosReturn_def ..).mpr ⟨hp, hfo, hs', r.mapLe (case1Child_le J hK), ?_,
    (Graph.Walk.isPath_mapLe (case1Child_le J hK) r).mpr hr_p, fun z hz' ↦ by
      rw [Graph.Walk.support_mapLe_eq_support] at hz'; exact hKord (hr_sup z hz')⟩
  rcases hqr with hqr | hqr
  · left; apply Graph.Walk.ext_edges
    have h1 := congrArg Graph.Walk.edges (case1Child_mainArm_mapLe J hK hs)
    have h2 := congrArg Graph.Walk.edges hqr
    simp only [q, Graph.Walk.edges_copy, Graph.Walk.edges_mapLe_eq_edges,
      Graph.Walk.edges_append, Graph.Walk.edges_reverse] at h1 h2 ⊢
    rw [h2, h1]
  · right; apply Graph.Walk.ext_edges
    have h1 := congrArg Graph.Walk.edges (case1Child_secArm_mapLe J hK hs)
    have h2 := congrArg Graph.Walk.edges hqr
    simp only [q, Graph.Walk.edges_copy, Graph.Walk.edges_mapLe_eq_edges,
      Graph.Walk.edges_append, Graph.Walk.edges_reverse] at h1 h2 ⊢
    rw [h2, h1]

/-- Even-diameter Step-1 reduction (`new.tex` lines 451–453): any vertex `u ∈ J.ordVerts` attaining
a long selected `Y` input (`boundA r - δ ≤ p.length`), zero `Y` return (`boundA r - δ ≤ q.length`),
or positive `Y` return (`boundF r - δ ≤ q.length`) in `indepRootOrient J` reduces to a `𝒞` child
`JC` satisfying `IsAmbientAux G JC C'` (`C' ⊆ C`), `JC.graph.ecc JC.root ≤ r - 1`, ordinary depth
`J.graph.dist J.root x - 1`, and
`boundA (r - 1) - δ ≤ candMinLen JC (rootedOrient false JC) (r - 1) 0 u`. -/
theorem indepRootOrient_step1_to_C {V : Type*} {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {r ρ D δ : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ r) (hR_lt : r < ρ) (hlam : D ≤ ρ + r)
    (hr5 : 5 ≤ r) (hhi : δ + 9 ≤ 2 * r) {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts)
    (hlong :
      boundA r - δ ≤ (indepSelectedInput J r (2 * (ρ + r - D) - 9) hu).length ∨
      (IsZeroReturn J (indepRootOrient J) (indepSelectedReturn J r (2 * (ρ + r - D) - 9) hu) ∧
        boundA r - δ ≤ (indepSelectedReturn J r (2 * (ρ + r - D) - 9) hu).length) ∨
      ((∃ s, IsPosReturn J (indepRootOrient J)
          (indepSelectedReturn J r (2 * (ρ + r - D) - 9) hu) s) ∧
        boundF r - δ ≤ (indepSelectedReturn J r (2 * (ρ + r - D) - 9) hu).length)) :
    ∃ (JC : ArmedRootedGraph V (Sym2 V)) (C' : Set V), C' ⊆ C ∧ IsAmbientAux G JC C' ∧
      JC.graph.ecc JC.root ≤ r - 1 ∧ u ∈ JC.ordVerts ∧
      (∀ x ∈ JC.ordVerts, x ∈ J.ordVerts ∧ JC.graph.dist JC.root x = J.graph.dist J.root x - 1) ∧
      boundA (r - 1) - δ ≤ candMinLen JC (rootedOrient false JC) (r - 1) 0 u := by
  classical
  induction J using rooted_measure_induction generalizing C with
  | h J ih =>
    obtain ⟨hb_FA, hb_ApA, hb_2rA⟩ := odd_first_descent_bounds hr5 hhi
    obtain ⟨hb_rF, hb_WF, hb_FpF, hb_FA_eq, hb_FpAp, hb_A2Ap, hb_2rp⟩ :=
      even_first_descent_bounds hr5 hhi
    have hA_step := boundA_pred_add_two_mul (R := r) (by omega)
    have hF_2r : 2 * r < boundF r - δ := by
      have hW : (boundW r 2 : ℤ) = (r : ℤ) ^ 2 - 3 * (r : ℤ) + 4 := by
        rw [boundW_def]; zify [show 2 ≤ r by omega]; ring
      have hF : (boundF r : ℤ) = (r : ℤ) ^ 2 - (r : ℤ) + 1 := coe_boundF r
      have hsq : 5 * (r : ℤ) - 6 ≤ (r : ℤ) ^ 2 := by nlinarith
      omega
    have _hρD : ρ ≤ D := rho_le_D_ord_step hD hρ hu
    have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist_step hu
    have hzR : J.graph.dist J.root u ≤ r :=
      (J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR
    have hg_le7 : 2 * (ρ + r - D) - 9 ≤ 2 * r - 7 := by omega
    by_cases hlt : J.graph.ecc J.root < r
    · exfalso
      obtain ⟨⟨_, _, _, hp_A, hp_Ap, -⟩, ⟨_, hq_c0, _, hq_A, hq_Ap, -⟩⟩ :=
        indepSelected_lt_ecc_spec J hlt hg_le7 hu
      rcases hlong with hp | ⟨_, hq⟩ | ⟨⟨s, hpos⟩, hq⟩
      · omega
      · omega
      · rcases ((candValid_def _ _ _ _ _ _).mp hq_c0).2.2 with hz | ⟨_, _, _, _, hq_F⟩
        · exact isZeroReturn_not_isPosReturn J hz hpos
        · have hFm := boundF_mono (by omega : J.graph.ecc J.root ≤ r - 1)
          omega
    · have hne := exists_rootNeighbor_ord_step hu
      by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
      · by_cases huniq : ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v
        · obtain ⟨⟨_, _, _, _, hp_F, _⟩, ⟨_, _, _, hq_F, _⟩, hdiag⟩ :=
            indepSelected_case2_spec hA hG hD hρ hR hR_lt hlam hlt hconn huniq hu
          rcases hdiag with ⟨_, hp1, hq1⟩ | ⟨huv, hql, hcc⟩
          · exfalso
            rcases hlong with hp | ⟨_, hq⟩ | ⟨_, hq⟩ <;> omega
          · rcases hlong with hp | ⟨_, hq⟩ | ⟨_, hq⟩
            · exfalso; omega
            · exfalso; omega
            · set hv := huniq.choose_spec.1; set hu_u := huniq.choose_spec.2
              let JC := case2Child J hconn hv hu_u
              obtain ⟨v₀, hv₀⟩ := case2_rootNeighbor_inl J hv hu_u
              have huC := case2Child_ord_mem_step J hconn hv hu_u hu huv
              have heccC : JC.graph.ecc JC.root ≤ r - 1 := by
                rw [case2Child_root]; have hcc := case2Child_ecc_add_one J hconn hv hu_u
                dsimp only [JC]; omega
              have hmin := indepChildMinReturn_length_eq_candMinLen JC huC ⟨_, hcc⟩
              dsimp only [JC] at hmin
              refine ⟨JC, C \ {v₀}, sdiff_subset, case2Child_isAmbientAux hA hconn hv hu_u hv₀,
                heccC, huC, fun x hx ↦ ?_, by dsimp only [JC]; omega⟩
              have hxJ : x ∈ J.ordVerts := by
                have := (case2Child_isAmbientAux hA hconn hv hu_u hv₀).ordVerts_eq
                rw [this, case2Child_armTargets, union_empty] at hx
                rcases hx with ⟨y, hy, rfl⟩
                rw [hA.ordVerts_eq]; exact Or.inl ⟨y, hy.1, rfl⟩
              exact ⟨hxJ, case2Child_dist_pred_step J hconn hv hu_u hxJ⟩
        · by_cases huA : u ∈ V(subA J)
          · exfalso
            obtain ⟨⟨_, _, _, _, hp_2r, _⟩, ⟨_, _, _, hq_2r, _⟩⟩ :=
              indepSelected_case3_subA_spec hR hg_le7 hlt hconn huniq hu huA
            rcases hlong with hp | ⟨_, hq⟩ | ⟨_, hq⟩ <;> omega
          · have htwo := (unique_or_two_rootNeighbors J hne).resolve_left huniq
            have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
              rw [Graph.vertexSet_deleteVerts]; exact ⟨J.ordVerts_subset hu, huA⟩
            let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
            have huU := Graph.mem_vertexSet_connectedComponentOf_self huD
            let JC := subUChild J hconn htwo Comp.2 false
            have huJC : u ∈ JC.ordVerts :=
              (subUChild_ordVerts J hconn htwo Comp.2 false) ▸ Or.inl huU
            have heccC : JC.graph.ecc JC.root ≤ r - 1 := by
              have := subUChild_ecc_add_one_le J hconn htwo Comp.2 false; dsimp only [JC]; omega
            have hAC := subUChild_isAmbientAux hA hconn htwo Comp.2 false
            have hsubC : {x : V | Sum.inl x ∈ V(Comp.1)} ⊆ C := fun x hx ↦ by
              have hx_ord := mem_subU_subset_ordVerts J hconn htwo Comp.2 (Or.inl hx)
              rw [hA.ordVerts_eq] at hx_ord
              rcases hx_ord with ⟨y, hyC, hyx⟩ | htar
              · exact Sum.inl.inj hyx ▸ hyC
              · exact (notMem_subA_of_mem_subU Comp.2 hx (armTargets_subset_subA J htar)).elim
            have hdistC : ∀ x ∈ JC.ordVerts,
                x ∈ J.ordVerts ∧ JC.graph.dist JC.root x = J.graph.dist J.root x - 1 := by
              intro x hx
              rw [subUChild_ordVerts] at hx
              have hxA : x ∈ V(Comp.1) ∪ subUAtts J Comp.1 :=
                hx.elim Or.inl fun hxP ↦ Or.inr (subUPosAtts_mem_att hxP)
              exact ⟨mem_subU_subset_ordVerts J hconn htwo Comp.2 hxA,
                (subUChild_dist_le J hconn htwo Comp.2 false hx).2 rfl⟩
            rcases hlong with hp | ⟨hzJ, hq⟩ | ⟨⟨s, hpos⟩, hq⟩
            · obtain ⟨_, _, _, _, _, hp_cases⟩ :=
                indepSelectedInput_case3_subU_spec hA hG hD hρ hR hR_lt hlam hlt hconn huniq hu huA
              rcases hp_cases with ⟨_, hp_I⟩ | ⟨_, hp_2r, hcc⟩
              · exfalso
                have := hp_I.trans (boundI_le_boundF hz_pos hzR)
                omega
              · have hmin := indepChildMinReturn_length_eq_candMinLen JC huJC ⟨_, hcc⟩
                dsimp only [JC] at hmin
                exact ⟨JC, _, hsubC, hAC, heccC, huJC, hdistC, by dsimp only [JC]; omega⟩
            · obtain ⟨_, _, _, _, hq_cases⟩ :=
                indepSelectedReturn_case3_subU_spec hA hG hD hρ hR hR_lt hlam hlt hconn huniq hu huA
              rcases hq_cases with ⟨_, _, hq_2r, hcc⟩ | ⟨_, _, hq_I⟩ | ⟨_, hq_I, _⟩
              · have hmin := indepChildMinReturn_length_eq_candMinLen JC huJC ⟨_, hcc⟩
                dsimp only [JC] at hmin
                exact ⟨JC, _, hsubC, hAC, heccC, huJC, hdistC, by dsimp only [JC]; omega⟩
              · exfalso; have := hq_I.trans (boundI_le_boundF hz_pos hzR); omega
              · exfalso; have := hq_I.trans (boundI_le_boundF hz_pos hzR); omega
            · obtain ⟨_, _, _, _, hq_cases⟩ :=
                indepSelectedReturn_case3_subU_spec hA hG hD hρ hR hR_lt hlam hlt hconn huniq hu huA
              rcases hq_cases with ⟨_, hz, _⟩ | ⟨_, hz, _⟩ | ⟨_, _, hmain⟩
              · exfalso; exact isZeroReturn_not_isPosReturn J hz hpos
              · exfalso; exact isZeroReturn_not_isPosReturn J hz hpos
              · rcases hmain with ⟨_, hql, hcc, _⟩ | ⟨_, hz | ⟨_, _, _, hW⟩⟩
                · have hmin := indepChildMinReturn_length_eq_candMinLen JC huJC ⟨_, hcc⟩
                  dsimp only [JC] at hmin
                  exact ⟨JC, _, hsubC, hAC, heccC, huJC, hdistC, by dsimp only [JC]; omega⟩
                · exfalso; exact isZeroReturn_not_isPosReturn J hz hpos
                · exfalso; omega
      · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
          rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
          exact ⟨J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1⟩
        let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
        have huK := Graph.mem_vertexSet_connectedComponentOf_self huD
        have huC : u ∈ (case1Child J Comp.2).ordVerts :=
          (case1Child_ordVerts J Comp.2) ▸ ⟨hu, huK⟩
        have heccK : (case1Child J Comp.2).graph.ecc (case1Child J Comp.2).root ≤ r := by
          rw [case1Child_root]; exact (case1Child_ecc_le J Comp.2).trans hR
        have hrest : (indepRootOrient J).restrict (case1Child_le J Comp.2) =
            indepRootOrient (case1Child J Comp.2) := by
          rw [indepRootOrient_case1 J hne hconn]; exact case1_glueOrientation_restrict ..
        have hsel := indepSelected_case1_eq J (R := r) (g := 2 * (ρ + r - D) - 9) hlt hconn hu
        have hstepC := lem_independent_root_step (case1Child_isAmbientAux hA Comp.2) hG
          hD hρ heccK hR_lt hlam huC
        have hqd := (candValid_def ..).mp hstepC.2.1
        have hlongC :
            boundA r - δ ≤
              (indepSelectedInput (case1Child J Comp.2) r (2 * (ρ + r - D) - 9) huC).length ∨
            (IsZeroReturn (case1Child J Comp.2) (indepRootOrient (case1Child J Comp.2))
                (indepSelectedReturn (case1Child J Comp.2) r (2 * (ρ + r - D) - 9) huC) ∧
              boundA r - δ ≤
                (indepSelectedReturn (case1Child J Comp.2) r (2 * (ρ + r - D) - 9) huC).length) ∨
            ((∃ s, IsPosReturn (case1Child J Comp.2) (indepRootOrient (case1Child J Comp.2))
                (indepSelectedReturn (case1Child J Comp.2) r (2 * (ρ + r - D) - 9) huC) s) ∧
              boundF r - δ ≤
                (indepSelectedReturn
                  (case1Child J Comp.2) r (2 * (ρ + r - D) - 9) huC).length) := by
          rcases hlong with hp | ⟨hzJ, hq⟩ | ⟨⟨s, hpJ⟩, hq⟩
          · left; rw [hsel.1, Graph.Walk.length_copy, Graph.Walk.length_mapLe] at hp; exact hp
          · right; left
            rw [hsel.2, Graph.Walk.length_copy, Graph.Walk.length_mapLe] at hq
            rcases return_zero_or_pos (case1Child J Comp.2) huC hqd.1 hqd.2.1 with hzC | ⟨s, hpC⟩
            · exact ⟨hzC, hq⟩
            · exfalso
              rw [hsel.2] at hzJ
              exact isZeroReturn_not_isPosReturn J hzJ (case1_isPosReturn_mapLe' J Comp.2 hrest hpC)
          · right; right
            rw [hsel.2, Graph.Walk.length_copy, Graph.Walk.length_mapLe] at hq
            rcases return_zero_or_pos (case1Child J Comp.2) huC hqd.1 hqd.2.1 with hzC | ⟨s', hpC⟩
            · exfalso
              rw [hsel.2] at hpJ
              exact isZeroReturn_not_isPosReturn J
                (case1_isZeroReturn_mapLe' J Comp.2 hrest hzC) hpJ
            · exact ⟨⟨s', hpC⟩, hq⟩
        obtain ⟨JC, C', hsubC', hAC', hecc', huJC', hdist', hmin'⟩ :=
          ih (case1Child J Comp.2) (case1Child_rootedMeasure_lt J hconn Comp.2)
            (case1Child_isAmbientAux hA Comp.2) heccK huC hlongC
        refine ⟨JC, C', hsubC'.trans (sep_subset _ _), hAC', hecc', huJC', fun x hx ↦ ?_, hmin'⟩
        obtain ⟨hxC, hdx⟩ := hdist' x hx
        have hchain := case1Child_chain J Comp.2
        exact ⟨hchain.ordVerts_sub hxC, by
          rw [hdx, hchain.dist_eq x (case1Child J Comp.2 |>.ordVerts_subset hxC)]⟩

end Step1AndOtherRedDescent

end Papers.arxiv_2610_09648
