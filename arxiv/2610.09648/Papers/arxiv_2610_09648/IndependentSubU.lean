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

public import Papers.arxiv_2610_09648.IndependentSelection
import Mathlib.Tactic.Zify

/-!
# Case 3 Component Selection Specifications (`arXiv:2610.09648`)

Proves nonemptiness of eligible `𝒞` child candidates (`ambient_childCand_nonempty`) and the
complete Case 3 external-component bounds, child-minimum `+ 2R` comparisons, and length-one exact
equality (`indepSelectedInput_case3_subU_spec`, `indepSelectedReturn_case3_subU_spec`) for
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.ambient_childCand_nonempty`: nonemptiness of `ChildInputCand` and
  `ChildReturnCand` under `IsAmbientAux`.
* `Papers.arxiv_2610_09648.indepSelectedInput_case3_subU_spec`: Case 3 external-component input
  bounds and blue `+ 2R` child-minimum bound.
* `Papers.arxiv_2610_09648.indepSelectedReturn_case3_subU_spec`: Case 3 external-component return
  bounds, other-red `+ 2R` comparison, and main-arm length-one exactness.

## Source correspondence

* `new.tex`, Section 3.2 (`\label{lem:independent-root-step}`,
  lines 327–344).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2 ArmedRootedGraph

section SubUHelpers
variable {α β : Type*}

lemma boundF_le_boundA_sub_step {R g : ℕ} (hR : 1 ≤ R) (hg : g ≤ 2 * R - 7) :
    boundF R ≤ boundA R - g := by
  rw [boundF_def, boundA_def]
  rcases (by omega : R = 1 ∨ R = 2 ∨ R = 3 ∨ 4 ≤ R) with rfl | rfl | rfl | h4
  · simp_all
  · simp_all
  · simp_all
  · have hg_le : (g : ℤ) ≤ 2 * R - 7 := by omega
    have hgA : g ≤ R * (R + 1) := by nlinarith
    have hR2 : R ≤ R * R := by nlinarith
    zify [hgA, hR2]; nlinarith

lemma two_mul_le_boundA_sub_step {R g : ℕ} (hR : 1 ≤ R) (hg : g ≤ 2 * R - 7) :
    2 * R ≤ boundA R - g := by
  rw [boundA_def]
  rcases (by omega : R ≤ 3 ∨ 4 ≤ R) with h3 | h4
  · have hg0 : g = 0 := by omega
    rw [hg0, Nat.sub_zero]; nlinarith
  · have hg_le : (g : ℤ) ≤ 2 * R - 7 := by omega
    have hgA : g ≤ R * (R + 1) := by nlinarith
    zify [hgA]; nlinarith

lemma boundA_pred_sub_ge_zero_step {R g : ℕ} (hR : 1 ≤ R) (hg : g ≤ 2 * R - 7) :
    g ≤ boundA (R - 1) := by
  rw [boundA_def]
  rcases (by omega : R ≤ 3 ∨ 4 ≤ R) with h3 | h4
  · omega
  · have hg_le : (g : ℤ) ≤ 2 * R - 7 := by omega
    have hsq : 2 * (R : ℤ) - 7 ≤ ((R : ℤ) - 1) * ((R : ℤ) - 1 + 1) := by nlinarith
    exact Int.ofNat_le.mp (by zify [hR]; omega)

lemma boundW_two_le_boundF_sub_step {R g : ℕ} (hR : 2 ≤ R) (hg : g ≤ 2 * R - 7) :
    (boundW R 2 : ℤ) ≤ (boundF R : ℤ) - g := by
  rw [boundW_def, boundF_def]
  rcases (by omega : R ≤ 3 ∨ 4 ≤ R) with h3 | h4
  · have hg0 : g = 0 := by omega
    rw [hg0]; zify [hR, show R ≤ R * R by nlinarith]; nlinarith
  · have hg_le : (g : ℤ) ≤ 2 * R - 7 := by omega
    zify [hR, show R ≤ R * R by nlinarith]; nlinarith

lemma isZeroReturn_candValid_step (J : ArmedRootedGraph α β)
    {oJ : J.graph.Orientation} {R g : ℕ} {u : α ⊕ ℕ} {q : J.graph.Walk u J.root}
    (hz : IsZeroReturn J oJ q) : CandValid J oJ R g u q := by
  have hzd := (isZeroReturn_def J oJ q).mp hz
  exact (candValid_def J oJ R g u q).mpr ⟨hzd.1, hzd.2.1, Or.inl hz⟩

lemma followsOrientation_copy_step {γ δ : Type*} {G : Graph γ δ} {o : G.Orientation}
    {a a' b b' : γ} {w : G.Walk a b} (ha : a = a') (hb : b = b') :
    (w.copy ha hb).FollowsOrientation o ↔ w.FollowsOrientation o := by
  subst ha hb; simp

lemma mapLe_transfer_step {γ δ : Type*} {G H : Graph γ δ} (hle : G ≤ H) {a b : γ}
    (w : H.Walk a b) (he : ∀ e ∈ w.edges, e ∈ E(G)) : (w.transfer hle he).mapLe hle = w := by
  induction w with
  | nil =>
    cases hw : (Graph.Walk.nil.transfer hle he).mapLe hle with
    | nil => rfl
    | cons _ _ _ => have hl := congrArg Graph.Walk.length hw; simp at hl
  | @cons _ _ _ _ _ q ih =>
    simp only [Graph.Walk.transfer_cons, Graph.Walk.mapLe_cons]
    exact congrArg (Graph.Walk.cons _ _) (ih _)

end SubUHelpers

section ChildCandNonempty
variable {V : Type*}

lemma ambient_childCand_nonempty {G : SimpleGraph V} {C : Set V}
    {JC : ArmedRootedGraph V (Sym2 V)} (hAC : IsAmbientAux G JC C) (hG : G.Connected)
    {R ρ D g : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (heccC : JC.graph.ecc JC.root ≤ R - 1) (hR : 1 ≤ R) (hR_lt : R < ρ)
    (hlam : D ≤ ρ + R) (hg_eq : g = 2 * (ρ + R - D) - 9)
    {u : V ⊕ ℕ} (huC : u ∈ JC.ordVerts) {z : ℕ} (hdz : JC.graph.dist JC.root u ≤ z - 1)
    (hzR : z ≤ R) :
    (∃ pC : JC.graph.Walk JC.root u,
      ChildInputCand JC (rootedOrient false JC) (R - 1) g (z - 1) u pC) ∧
    (∃ qC : JC.graph.Walk u JC.root,
      ChildReturnCand JC (rootedOrient false JC) (R - 1) g (z - 1) u qC) := by
  have hzC1 : 1 ≤ JC.graph.dist JC.root u := ord_pos_dist_step huC
  have hz_le_R : z - 1 ≤ R - 1 := by omega
  have hρD : ρ ≤ D := rho_le_D_ord_step hD hρ huC
  by_cases hlamC : D ≤ ρ + (R - 1)
  · obtain ⟨⟨pC, hp, hfo_p, hC_p, hA_p, -⟩, ⟨qC, hq_c, hC_q, hA_q, -⟩⟩ :=
      lem_ambient_savings false hAC hG hD hρ heccC (by omega) hlamC huC
    have hg_eq' : 2 * (ρ + (R - 1) - D) - 7 = g := by omega
    rw [hg_eq'] at hA_p hA_q
    have hg_leA : g ≤ boundA (R - 1) := boundA_pred_sub_ge_zero_step hR (by rw [hg_eq]; omega)
    have hpA : (pC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - g := by
      have : pC.length ≤ boundA (R - 1) := hA_p.trans (Nat.sub_le _ _)
      omega
    have hqA : (qC.length : ℤ) ≤ (boundA (R - 1) : ℤ) - g := by
      have : qC.length ≤ boundA (R - 1) := hA_q.trans (Nat.sub_le _ _)
      omega
    have hCm := boundC_mono_right hdz hz_le_R
    exact ⟨⟨pC, hp, hfo_p, hC_p.trans hCm, hpA⟩,
      ⟨qC, candValid_mono le_rfl (Nat.zero_le _) hq_c, hC_q.trans hCm, hqA⟩⟩
  · have hg0 : g = 0 := by omega
    obtain ⟨⟨pC, hp, hfo_p, hC_p, -⟩, ⟨qC, hq_c, hC_q, -⟩⟩ := rootedOrient_spec false JC heccC huC
    have hCm := boundC_mono_right hdz hz_le_R
    have hpC := hC_p.trans hCm
    have hqC := hC_q.trans hCm
    have hpA := hpC.trans (boundC_le_boundA hz_le_R)
    have hqA := hqC.trans (boundC_le_boundA hz_le_R)
    refine ⟨⟨pC, hp, hfo_p, hpC, ?_⟩, ⟨qC, hq_c, hqC, ?_⟩⟩ <;> [rw [hg0]; rw [hg0]] <;> omega

end ChildCandNonempty

section SubUSpecs
variable {V : Type*}

private lemma subU_childCand_ctx {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D g : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hg_eq : g = 2 * (ρ + R - D) - 9)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) :
    (∀ w ∈ V(J.graph), J.graph.dist J.root w ≤ R) ∧
      1 ≤ J.graph.dist J.root u ∧ J.graph.dist J.root u ≤ R ∧ 1 ≤ R ∧ g ≤ 2 * R - 7 ∧
      (subUChild J hconn htwo hU false).graph.dist
        (subUChild J hconn htwo hU false).root u = J.graph.dist J.root u - 1 ∧
      (∃ pC : (subUChild J hconn htwo hU false).graph.Walk
          (subUChild J hconn htwo hU false).root u,
        ChildInputCand (subUChild J hconn htwo hU false)
          (rootedOrient false (subUChild J hconn htwo hU false))
          (R - 1) g (J.graph.dist J.root u - 1) u pC) ∧
      ChildReturnCand (subUChild J hconn htwo hU false)
        (rootedOrient false (subUChild J hconn htwo hU false))
        (R - 1) g (J.graph.dist J.root u - 1) u
        (indepChildMinReturn (subUChild J hconn htwo hU false) (R - 1) g
          (J.graph.dist J.root u - 1)
          ((subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU)) := by
  have _hρD : ρ ≤ D := rho_le_D_ord_step hD hρ hu
  have hR_all : ∀ w ∈ V(J.graph), J.graph.dist J.root w ≤ R := fun w hw ↦
    (J.connected.dist_le_ecc J.root_mem hw).trans hR
  have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist_step hu
  have hzR : J.graph.dist J.root u ≤ R := hR_all u (J.ordVerts_subset hu)
  have hR1 : 1 ≤ R := hz_pos.trans hzR
  have hg_le7 : g ≤ 2 * R - 7 := by rw [hg_eq]; omega
  let JC := subUChild J hconn htwo hU false
  have hAC := subUChild_isAmbientAux hA hconn htwo hU false
  have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU
  have heccC : JC.graph.ecc JC.root ≤ R - 1 := by
    have := subUChild_ecc_add_one_le J hconn htwo hU false; dsimp only [JC]; omega
  have hdC := (subUChild_dist_le J hconn htwo hU false (Or.inl huU)).2 rfl
  obtain ⟨hne_in, hne_ret⟩ := ambient_childCand_nonempty hAC hG hD hρ heccC
    hR1 hR_lt hlam hg_eq huJC hdC.le hzR
  exact ⟨hR_all, hz_pos, hzR, hR1, hg_le7, hdC, hne_in,
    (indepChildMinReturn_spec JC huJC hne_ret).1⟩

private lemma subUNonBlueInput_spec {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D g : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hg_eq : g = 2 * (ρ + R - D) - 9)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) (hnb : ¬ isBlueComp J U) :
    let p := subUNonBlueInput J hconn htwo hU R hu huU
    p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundI R (J.graph.dist J.root u) := by
  classical
  obtain ⟨hR_all, hz_pos, hzR, -, -, -, ⟨pU₀, hpU₀, hfoU₀, hCU₀, -⟩, -⟩ :=
    subU_childCand_ctx hA hG hD hρ hR hR_lt hlam hg_eq hconn htwo hU hu huU
  have hok : (∃ pU : (subUChild J hconn htwo hU false).graph.Walk
        (subUChild J hconn htwo hU false).root u,
      pU.IsPath ∧ pU.FollowsOrientation (rootedOrient false (subUChild J hconn htwo hU false)) ∧
      pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1)) ∧ ¬ isBlueComp J U :=
    ⟨⟨pU₀, hpU₀, hfoU₀, hCU₀⟩, hnb⟩
  dsimp only; rw [subUNonBlueInput_eq_choose J hconn htwo hU R hu huU hok]
  obtain ⟨hp, hfo, s, hsA, pU_len, hpU_len, hlen⟩ :=
    (subUNonBlueInput_exists J hconn htwo hU R huU hok).choose_spec
  have hred_s : isRedLabel J (branchRoot J s) := by
    rcases subU_comp_color_cases J hconn htwo hU with hm | ho | hb
    · exact (isRedLabel_def J _).mpr (Or.inl (hm s (Or.inr hsA)))
    · obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp ho
      exact (isRedLabel_def J _).mpr (Or.inr ((hall s (Or.inr hsA)).symm ▸ hv₀))
    · exact (hnb hb).elim
  have hA_len : (subAFixedInput J (subUAtts_mem_subA hsA)).length = J.graph.dist J.root s :=
    (subAFixedInput_length_le J (subUAtts_mem_subA hsA) hR_all).2.1 hred_s
  have hb1 := boundC_pred_add_one hz_pos hzR
  refine ⟨hp, hfo, ?_⟩
  rcases hlen with ⟨hs0, hl⟩ | ⟨hsP, hl⟩
  · have hs1 : J.graph.dist J.root s = 1 := subUZeroAtts_dist hs0
    omega
  · have hs2 : 2 ≤ J.graph.dist J.root s := subUPosAtts_dist hsP
    omega

private lemma subUBlueInput_spec {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D g : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hg_eq : g = 2 * (ρ + R - D) - 9)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) (hblue : isBlueComp J U) :
    let JC := subUChild J hconn htwo hU false
    let huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU
    let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
    let p := subUBlueInput J hconn htwo hU R g hu huU
    p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundC R (J.graph.dist J.root u) ∧ p.length ≤ boundA R - g ∧
      p.length ≤ qU.length + 2 * R ∧
      ChildReturnCand JC (rootedOrient false JC) (R - 1) g (J.graph.dist J.root u - 1) u qU := by
  classical
  dsimp only
  obtain ⟨hR_all, hz_pos, hzR, hR1, hg_le7, -, -, hq_spec⟩ :=
    subU_childCand_ctx hA hG hD hρ hR hR_lt hlam hg_eq hconn htwo hU hu huU
  have hqUd := (candValid_def _ _ (R - 1) 0 u _).mp hq_spec.1
  have hq_ok := And.intro hqUd.1 hqUd.2.1
  rw [subUBlueInput_eq_choose J hconn htwo hU R g hu huU hblue hq_ok]
  obtain ⟨hp, hfo, s, hsA, hlen⟩ :=
    (subUBlueInput_exists J hconn htwo hU huU hblue _ hq_ok).choose_spec
  have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
  have hs1 : 1 ≤ J.graph.dist J.root s := ord_pos_dist_step hs_ord
  have hA_len : (subAFixedInput J (subUAtts_mem_subA hsA)).length ≤
      2 * R + 1 - J.graph.dist J.root s :=
    (subAFixedInput_length_le J (subUAtts_mem_subA hsA) hR_all).2.2.1
      ((mem_ordVerts_iff J).mp hs_ord).2.1
  have hC_sum := boundC_pred_add_two_mul hz_pos hzR
  have hA_sum := boundA_pred_add_two_mul hR1
  have hgA := boundA_pred_sub_ge_zero_step hR1 hg_le7
  have hC_qU := hq_spec.2.1
  have hA_qU := hq_spec.2.2
  exact ⟨hp, hfo, by omega, by omega, by omega, hq_spec⟩

private lemma subUMainReturn_spec {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D g : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hg_eq : g = 2 * (ρ + R - D) - 9)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huA : u ∉ V(subA J)) (huU : u ∈ V(U))
    (hmain : ∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x)) :
    let JC := subUChild J hconn htwo hU false
    let huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU
    let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
    let q := subUMainReturn J hconn htwo hU R g hu huU
    CandValid J (indepRootOrient J) R g u q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧ q.length ≤ boundA R - g ∧
      q.length ≤ boundI R (J.graph.dist J.root u) ∧
      ((SubURestoreMainZero J (U := U) u qU.length ∧ q.length = qU.length + 1 ∧
          ChildReturnCand JC (rootedOrient false JC) (R - 1) g (J.graph.dist J.root u - 1) u qU ∧
          ∃ s, IsPosReturn J (indepRootOrient J) q s ∧ J.graph.dist J.root s = 1) ∨
        (¬ SubURestoreMainZero J (U := U) u qU.length ∧
          (IsZeroReturn J (indepRootOrient J) q ∨
            ∃ s, IsPosReturn J (indepRootOrient J) q s ∧ 2 ≤ J.graph.dist J.root s ∧
              q.length ≤ boundW R 2))) := by
  classical
  dsimp only
  obtain ⟨hR_all, hz_pos, hzR, hR1, hg_le7, hdC, -, hq_spec⟩ :=
    subU_childCand_ctx hA hG hD hρ hR hR_lt hlam hg_eq hconn htwo hU hu huU
  have hz2 : 2 ≤ J.graph.dist J.root u := notMem_subA_depth2_step J hconn htwo hu huA
  have hR2 : 2 ≤ R := hz2.trans hzR
  have hok : (∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x)) ∧
      CandValid (subUChild J hconn htwo hU false)
        (rootedOrient false (subUChild J hconn htwo hU false)) (R - 1) 0 u _ :=
    ⟨hmain, hq_spec.1⟩
  have hFA := boundF_le_boundA_sub_step hR1 hg_le7
  rw [subUMainReturn_eq_choose J hconn htwo hU R g hu huU hok]
  rcases (subUMainReturn_exists J hconn htwo hU R huU _ hok).choose_spec with
    ⟨hz0, hql, s, hpos, hs1⟩ | ⟨hnz0, hin⟩
  · have hC_qU := hq_spec.2.1; have hA_qU := hq_spec.2.2
    have hC1 := boundC_pred_add_one hz_pos hzR
    have hA1 := boundA_pred_add_one hR1
    have hgA := boundA_pred_sub_ge_zero_step hR1 hg_le7
    have hW1 := boundW_one hR1
    have hA_bd : (indepChildMinReturn (subUChild J hconn htwo hU false) (R - 1) g
        (J.graph.dist J.root u - 1) _).length ≤ boundA (R - 1) :=
      hC_qU.trans (boundC_le_boundA (by omega))
    have hq_I : (subUMainReturn_exists J hconn htwo hU R huU _ hok).choose.length ≤
        boundI R (J.graph.dist J.root u) := by omega
    have hq_W : (subUMainReturn_exists J hconn htwo hU R huU _ hok).choose.length ≤
        boundW R (J.graph.dist J.root s) := by rw [hs1]; omega
    have hq_F : ((subUMainReturn_exists J hconn htwo hU R huU _ hok).choose.length : ℤ) ≤
        (boundF R : ℤ) - g := by omega
    have hpos_d := (isPosReturn_def J (indepRootOrient J) _ s).mp hpos
    have hcand : CandValid J (indepRootOrient J) R g u
        (subUMainReturn_exists J hconn htwo hU R huU _ hok).choose :=
      (candValid_def J (indepRootOrient J) R g u _).mpr
        ⟨hpos_d.1, hpos_d.2.1, Or.inr ⟨s, hpos, hq_I, hq_W, hq_F⟩⟩
    exact ⟨hcand, hq_I.trans (boundI_le_boundC hz_pos hzR),
      (hq_I.trans (boundI_le_boundF hz_pos hzR)).trans hFA, hq_I,
      Or.inl ⟨hz0, hql, hq_spec, s, hpos, hs1⟩⟩
  · have hI_step := boundI_pred_add_two_mul_sub_two hz2 hzR
    rcases hin with ⟨s, hsP, _, hpos, hql, hI_U, hW_U⟩ | ⟨hzero, s, hsP, hql, hI_U⟩
    · have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hsP))
      have hw2 : 2 ≤ J.graph.dist J.root s := subUPosAtts_dist hsP
      have hwR : J.graph.dist J.root s ≤ R := hR_all s (J.ordVerts_subset hs_ord)
      have hdCs := (subUChild_dist_le J hconn htwo hU false (Or.inr hsP)).2 rfl
      rw [hdC] at hI_U; rw [hdCs] at hW_U
      have hWs := boundW_pred_add_one hw2 hwR
      have hW2 := boundW_anti_right (R := R) hw2
      have hWF := boundW_two_le_boundF_sub_step hR2 hg_le7
      have hq_I : (subUMainReturn_exists J hconn htwo hU R huU _ hok).choose.length ≤
          boundI R (J.graph.dist J.root u) := by omega
      have hq_W : (subUMainReturn_exists J hconn htwo hU R huU _ hok).choose.length ≤
          boundW R (J.graph.dist J.root s) := by omega
      have hq_F : ((subUMainReturn_exists J hconn htwo hU R huU _ hok).choose.length : ℤ) ≤
          (boundF R : ℤ) - g := by omega
      have hpos_d := (isPosReturn_def J (indepRootOrient J) _ s).mp hpos
      have hcand : CandValid J (indepRootOrient J) R g u
          (subUMainReturn_exists J hconn htwo hU R huU _ hok).choose :=
        (candValid_def J (indepRootOrient J) R g u _).mpr
          ⟨hpos_d.1, hpos_d.2.1, Or.inr ⟨s, hpos, hq_I, hq_W, hq_F⟩⟩
      exact ⟨hcand, hq_I.trans (boundI_le_boundC hz_pos hzR),
        (hq_I.trans (boundI_le_boundF hz_pos hzR)).trans hFA, hq_I,
        Or.inr ⟨hnz0, Or.inr ⟨s, hpos, hw2, hq_W.trans hW2⟩⟩⟩
    · have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr (subUPosAtts_mem_att hsP))
      have hw2 : 2 ≤ J.graph.dist J.root s := subUPosAtts_dist hsP
      have hA_len : (subAFixedReturn J (subUAtts_mem_subA (subUPosAtts_mem_att hsP))).length ≤
          2 * R + 1 - J.graph.dist J.root s :=
        (subAFixedReturn_length_le J _ hR_all).2.2.1 ((mem_ordVerts_iff J).mp hs_ord).2.1
      rw [hdC] at hI_U
      have hq_I : (subUMainReturn_exists J hconn htwo hU R huU _ hok).choose.length ≤
          boundI R (J.graph.dist J.root u) := by omega
      exact ⟨isZeroReturn_candValid_step J hzero, hq_I.trans (boundI_le_boundC hz_pos hzR),
        (hq_I.trans (boundI_le_boundF hz_pos hzR)).trans hFA, hq_I, Or.inr ⟨hnz0, Or.inl hzero⟩⟩

private lemma subUOtherRedReturn_spec {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D g : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hg_eq : g = 2 * (ρ + R - D) - 9)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) (hother : isOtherRedComp J U) :
    let JC := subUChild J hconn htwo hU false
    let huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU false) ▸ Or.inl huU
    let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
    let q := subUOtherRedReturn J hconn htwo hU R g hu huU
    CandValid J (indepRootOrient J) R g u q ∧ IsZeroReturn J (indepRootOrient J) q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧ q.length ≤ boundA R - g ∧
      q.length ≤ qU.length + 2 * R ∧
      ChildReturnCand JC (rootedOrient false JC) (R - 1) g (J.graph.dist J.root u - 1) u qU := by
  classical
  dsimp only
  obtain ⟨hR_all, hz_pos, hzR, hR1, hg_le7, -, -, hq_spec⟩ :=
    subU_childCand_ctx hA hG hD hρ hR hR_lt hlam hg_eq hconn htwo hU hu huU
  have hok : isOtherRedComp J U ∧ CandValid (subUChild J hconn htwo hU false)
      (rootedOrient false (subUChild J hconn htwo hU false)) (R - 1) 0 u _ :=
    ⟨hother, hq_spec.1⟩
  rw [subUOtherRedReturn_eq_choose J hconn htwo hU R g hu huU hok]
  obtain ⟨hzero, s, hsA, hlen⟩ :=
    (subUOtherRedReturn_exists J hconn htwo hU R huU _ hok).choose_spec
  have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
  have hs1 : 1 ≤ J.graph.dist J.root s := ord_pos_dist_step hs_ord
  have hA_len : (subAFixedReturn J (subUAtts_mem_subA hsA)).length ≤
      2 * R + 1 - J.graph.dist J.root s :=
    (subAFixedReturn_length_le J (subUAtts_mem_subA hsA) hR_all).2.2.1
      ((mem_ordVerts_iff J).mp hs_ord).2.1
  have hC_sum := boundC_pred_add_two_mul hz_pos hzR
  have hA_sum := boundA_pred_add_two_mul hR1
  have hgA := boundA_pred_sub_ge_zero_step hR1 hg_le7
  have hC_qU := hq_spec.2.1
  have hA_qU := hq_spec.2.2
  exact ⟨isZeroReturn_candValid_step J hzero, hzero, by omega, by omega, by omega, hq_spec⟩

private lemma subUBlueReturn_spec {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D g : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hg_eq : g = 2 * (ρ + R - D) - 9)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huU : u ∈ V(U)) (hblue : isBlueComp J U) :
    let q := subUBlueReturn J hconn htwo hU R hu huU
    CandValid J (indepRootOrient J) R g u q ∧ IsZeroReturn J (indepRootOrient J) q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧ q.length ≤ boundA R - g ∧
      q.length ≤ boundI R (J.graph.dist J.root u) := by
  classical
  obtain ⟨hR_all, hz_pos, hzR, hR1, hg_le7, -, ⟨pU₀, hpU₀, hfoU₀, hCU₀, -⟩, -⟩ :=
    subU_childCand_ctx hA hG hD hρ hR hR_lt hlam hg_eq hconn htwo hU hu huU
  let JC := subUChild J hconn htwo hU false
  have hok : (∃ pU : JC.graph.Walk JC.root u,
      pU.IsPath ∧ pU.FollowsOrientation (rootedOrient false JC) ∧
      pU.length ≤ boundC (R - 1) (J.graph.dist J.root u - 1)) ∧ isBlueComp J U :=
    ⟨⟨pU₀, hpU₀, hfoU₀, hCU₀⟩, hblue⟩
  dsimp only; rw [subUBlueReturn_eq_choose J hconn htwo hU R hu huU hok]
  obtain ⟨hzero, s, hsA, pU_len, hpU_len, hlen⟩ :=
    (subUBlueReturn_exists J hconn htwo hU R huU hok).choose_spec
  have hbs := ((isBlueComp_def J U).mp hblue s (Or.inr hsA)).1
  have hA_len : (subAFixedReturn J (subUAtts_mem_subA hsA)).length = J.graph.dist J.root s :=
    (subAFixedReturn_length_le J (subUAtts_mem_subA hsA) hR_all).2.1 (Or.inl hbs)
  have hb1 := boundC_pred_add_one hz_pos hzR
  have hFA := boundF_le_boundA_sub_step hR1 hg_le7
  have hq_I : (subUBlueReturn_exists J hconn htwo hU R huU hok).choose.length ≤
      boundI R (J.graph.dist J.root u) := by
    rcases hlen with ⟨hs0, hl⟩ | ⟨hsP, hl⟩
    · have hs1 : J.graph.dist J.root s = 1 := subUZeroAtts_dist hs0
      omega
    · have hs2 : 2 ≤ J.graph.dist J.root s := subUPosAtts_dist hsP
      omega
  exact ⟨isZeroReturn_candValid_step J hzero, hzero, hq_I.trans (boundI_le_boundC hz_pos hzR),
    (hq_I.trans (boundI_le_boundF hz_pos hzR)).trans hFA, hq_I⟩

theorem indepSelectedInput_case3_subU_spec {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hnlt : ¬ J.graph.ecc J.root < R) (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (hnotu : ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v)
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huA : u ∉ V(subA J)) :
    let g := 2 * (ρ + R - D) - 9
    let p := indepSelectedInput J R g hu
    let htwo := (unique_or_two_rootNeighbors J (exists_rootNeighbor_ord_step hu)).resolve_left hnotu
    let huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
      simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
    let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
    let huU := Graph.mem_vertexSet_connectedComponentOf_self huD
    let JC := subUChild J hconn htwo Comp.2 false
    let huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo Comp.2 false) ▸ Or.inl huU
    let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
    p.IsPath ∧ p.FollowsOrientation (indepRootOrient J) ∧
      p.length ≤ boundC R (J.graph.dist J.root u) ∧ p.length ≤ boundA R - g ∧
      (HasPosGeodesic J u → p.length ≤ boundI R (J.graph.dist J.root u)) ∧
      ((¬ isBlueComp J Comp.1 ∧ p.length ≤ boundI R (J.graph.dist J.root u)) ∨
        (isBlueComp J Comp.1 ∧ p.length ≤ qU.length + 2 * R ∧
          ChildReturnCand JC (rootedOrient false JC) (R - 1) g
            (J.graph.dist J.root u - 1) u qU)) := by
  classical
  dsimp only
  have hρD : ρ ≤ D := rho_le_D_ord_step hD hρ hu
  have hz_pos : 1 ≤ J.graph.dist J.root u := ord_pos_dist_step hu
  have hzR : J.graph.dist J.root u ≤ R :=
    (J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR
  have hR1 : 1 ≤ R := hz_pos.trans hzR
  have hg_le7 : 2 * (ρ + R - D) - 9 ≤ 2 * R - 7 := by omega
  have hFA := boundF_le_boundA_sub_step hR1 hg_le7
  set htwo := (unique_or_two_rootNeighbors J (exists_rootNeighbor_ord_step hu)).resolve_left hnotu
  set huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
    simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
  set Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
  set huU := Graph.mem_vertexSet_connectedComponentOf_self huD
  have hcase := indepSelected_case3_subU_eq J (R := R) (g := 2 * (ρ + R - D) - 9)
    hnlt hconn hnotu hu huA
  by_cases hb : isBlueComp J Comp.1
  · rw [hcase.1 hb]
    have hbu := ((isBlueComp_def J Comp.1).mp hb u (Or.inl huU)).1
    have hnpos : ¬ HasPosGeodesic J u := fun hp ↦ isRedLabel_disjoint_isBlueLabel J
      ⟨(isRedLabel_def J _).mpr (Or.inl ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hp)),
       hbu⟩
    obtain ⟨hp, hfo, hC, hA', h2R, hcand⟩ :=
      subUBlueInput_spec hA hG hD hρ hR hR_lt hlam rfl hconn htwo Comp.2 hu huU hb
    exact ⟨hp, hfo, hC, hA', fun h ↦ (hnpos h).elim, Or.inr ⟨hb, h2R, hcand⟩⟩
  · rw [hcase.2.1 hb]
    obtain ⟨hp, hfo, hI⟩ :=
      subUNonBlueInput_spec hA hG hD hρ hR hR_lt hlam rfl hconn htwo Comp.2 hu huU hb
    exact ⟨hp, hfo, hI.trans (boundI_le_boundC hz_pos hzR),
      (hI.trans (boundI_le_boundF hz_pos hzR)).trans hFA, fun _ ↦ hI, Or.inl ⟨hb, hI⟩⟩

theorem indepSelectedReturn_case3_subU_spec {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) (hG : G.Connected)
    {R ρ D : ℕ} (hD : ∀ x y : V, G.dist x y ≤ D) (hρ : ∀ a : V, ∃ Z : V, ρ ≤ G.dist a Z)
    (hR : J.graph.ecc J.root ≤ R) (hR_lt : R < ρ) (hlam : D ≤ ρ + R)
    (hnlt : ¬ J.graph.ecc J.root < R) (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (hnotu : ¬ ∃ v ∈ rootNeighbors J, ∀ w ∈ rootNeighbors J, w = v)
    {u : V ⊕ ℕ} (hu : u ∈ J.ordVerts) (huA : u ∉ V(subA J)) :
    let g := 2 * (ρ + R - D) - 9
    let q := indepSelectedReturn J R g hu
    let htwo := (unique_or_two_rootNeighbors J (exists_rootNeighbor_ord_step hu)).resolve_left hnotu
    let huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
      simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
    let Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
    let huU := Graph.mem_vertexSet_connectedComponentOf_self huD
    let JC := subUChild J hconn htwo Comp.2 false
    let huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo Comp.2 false) ▸ Or.inl huU
    let qU := indepChildMinReturn JC (R - 1) g (J.graph.dist J.root u - 1) huJC
    CandValid J (indepRootOrient J) R g u q ∧
      q.length ≤ boundC R (J.graph.dist J.root u) ∧ q.length ≤ boundA R - g ∧
      (HasPosGeodesic J u → q.length ≤ boundI R (J.graph.dist J.root u)) ∧
      ((isOtherRedComp J Comp.1 ∧ IsZeroReturn J (indepRootOrient J) q ∧
          q.length ≤ qU.length + 2 * R ∧
          ChildReturnCand JC (rootedOrient false JC) (R - 1) g (J.graph.dist J.root u - 1) u qU) ∨
        (isBlueComp J Comp.1 ∧ IsZeroReturn J (indepRootOrient J) q ∧
          q.length ≤ boundI R (J.graph.dist J.root u)) ∨
        ((∀ x ∈ V(Comp.1) ∪ subUAtts J Comp.1, isMainArmLabel J (branchRoot J x)) ∧
          q.length ≤ boundI R (J.graph.dist J.root u) ∧
          ((SubURestoreMainZero J (U := Comp.1) u qU.length ∧ q.length = qU.length + 1 ∧
              ChildReturnCand JC (rootedOrient false JC) (R - 1) g
                (J.graph.dist J.root u - 1) u qU ∧
              ∃ s, IsPosReturn J (indepRootOrient J) q s ∧ J.graph.dist J.root s = 1) ∨
            (¬ SubURestoreMainZero J (U := Comp.1) u qU.length ∧
              (IsZeroReturn J (indepRootOrient J) q ∨
                ∃ s, IsPosReturn J (indepRootOrient J) q s ∧ 2 ≤ J.graph.dist J.root s ∧
                  q.length ≤ boundW R 2))))) := by
  classical
  dsimp only
  have hρD : ρ ≤ D := rho_le_D_ord_step hD hρ hu
  set htwo := (unique_or_two_rootNeighbors J (exists_rootNeighbor_ord_step hu)).resolve_left hnotu
  set huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
    simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
  set Comp := (J.graph.deleteVerts V(subA J)).connectedComponentOf u huD
  set huU := Graph.mem_vertexSet_connectedComponentOf_self huD
  have hcase := indepSelected_case3_subU_eq J (R := R) (g := 2 * (ρ + R - D) - 9)
    hnlt hconn hnotu hu huA
  rcases subU_comp_color_cases J hconn htwo Comp.2 with hmain | hother | hblue
  · rw [hcase.2.2.1 hmain]
    obtain ⟨hcand, hC, hA', hI, hinfo⟩ :=
      subUMainReturn_spec hA hG hD hρ hR hR_lt hlam rfl hconn htwo Comp.2 hu huA huU hmain
    exact ⟨hcand, hC, hA', fun _ ↦ hI, Or.inr (Or.inr ⟨hmain, hI, hinfo⟩)⟩
  · have hnm : ¬ ∀ x ∈ V(Comp.1) ∪ subUAtts J Comp.1, isMainArmLabel J (branchRoot J x) :=
      fun hm ↦ isMainArmComp_not_isOtherRedComp J Comp.2 hm hother
    have hnb : ¬ isBlueComp J Comp.1 := fun hb ↦ isOtherRedComp_not_isBlueComp J Comp.2 hother hb
    rw [(hcase.2.2.2 hnm).2 hnb]
    obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J Comp.1).mp hother
    have hnpos : ¬ HasPosGeodesic J u := fun hp ↦ main_not_otherRed_step J
      ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hp) (hall u (Or.inl huU) ▸ hv₀)
    obtain ⟨hcand, hz, hC, hA', h2R, hccand⟩ :=
      subUOtherRedReturn_spec hA hG hD hρ hR hR_lt hlam rfl hconn htwo Comp.2 hu huU hother
    exact ⟨hcand, hC, hA', fun h ↦ (hnpos h).elim, Or.inl ⟨hother, hz, h2R, hccand⟩⟩
  · have hnm : ¬ ∀ x ∈ V(Comp.1) ∪ subUAtts J Comp.1, isMainArmLabel J (branchRoot J x) :=
      fun hm ↦ isMainArmComp_not_isBlueComp J Comp.2 hm hblue
    rw [(hcase.2.2.2 hnm).1 hblue]
    have hbu := ((isBlueComp_def J Comp.1).mp hblue u (Or.inl huU)).1
    have hnpos : ¬ HasPosGeodesic J u := fun hp ↦ isRedLabel_disjoint_isBlueLabel J
      ⟨(isRedLabel_def J _).mpr (Or.inl ((isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mpr hp)),
       hbu⟩
    obtain ⟨hcand, hz, hC, hA', hI⟩ :=
      subUBlueReturn_spec hA hG hD hρ hR hR_lt hlam rfl hconn htwo Comp.2 hu huU hblue
    exact ⟨hcand, hC, hA', fun h ↦ (hnpos h).elim, Or.inr (Or.inl ⟨hblue, hz, hI⟩)⟩

end SubUSpecs
end Papers.arxiv_2610_09648
