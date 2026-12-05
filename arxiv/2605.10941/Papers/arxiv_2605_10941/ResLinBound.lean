module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.ResLinSim
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 3): Reduction Lemma and Deterministic `Res(⊕)` Lower Bounds

This module proves Lemma 5.7 (`lemma:reduction`) and Theorem 5.2 (`thm:reslin-bound-bcn`) of
*Average-Case Hardness of Binary-Encoded Clique in Proof and Communication Complexity*
(`sec-binCliqueResLin.tex:133-158, 295-312`). The random-graph applications (Theorem 5.1 and
Theorem 1.2) live in `Papers.arxiv_2605_10941.ResLinRandom`.

## Main definitions

* `Papers.arxiv_2605_10941.AffineDAG.restrictAffine`: restricts an `AffineDAG` for
  `NonEdge_M^G` to `NonEdge_{M ∪ M'}^G` via an affine lifting map extracted by Lemma 5.11.

## Main results

* `Papers.arxiv_2605_10941.lemma_reduction_depth_gt`,
  `Papers.arxiv_2605_10941.lemma_reduction_step` (`lemma:reduction`): depth lower bound
  `8 * D + |M| > R` and single depth-reduction step reducing depth by `d` while growing `|M|`
  by at most `552 * log S`.
* `Papers.arxiv_2605_10941.thm_reslin_bound_bcn_block`,
  `Papers.arxiv_2605_10941.thm_reslin_bound_bcn` (`thm:reslin-bound-bcn`): deterministic
  size-depth tradeoff `D * √(log S) ≥ (1 / 5000) * R * min(√R, 1 / β)` for graphs with
  `(α, β, R)`-bounded common neighborhoods.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10941

open scoped BigOperators
open Filter

/-! ### Clean Simulation Cannot Reach a DAG Leaf -/

section NonLeafAndRestrict

/-- A clean state `st` from Algorithm 3 on `T := dag.truncateToPDT d dag.root` with
`M.card + st.chosen.card ≤ R` (and `1 ≤ R`) cannot land on a leaf `v` of `dag` (`dag.branch v =
none`). -/
private theorem not_branch_none_of_clean_simState {k b : ℕ}
    {G : SimpleGraph (Fin k × (Fin b → Bool))} {α β : ℝ} {R : ℕ}
    (hG : HasBoundedCommonNeighbors G α β (R : ℝ))
    (hα1 : α ≤ 1) (hβ : β < 1 / 300) (hRα : (R : ℝ) * (100 * (1 - α)) ≤ 1) (hR1 : 1 ≤ R)
    {M : Finset (Fin k × (Fin b → Bool))} (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (hM : IsBlockClique G M) {dag : AffineDAG (nonEdgeSearch G M hunsat hM)} {d : ℕ}
    {st : SimState (RemBlock M) (Fin b) (Fin dag.size)}
    (hinv : SimInv (remCommonNeighbors G M) (dag.truncateToPDT d dag.root) st)
    (hclean : IsCleanState G st) (hMR : M.card + st.chosen.card ≤ R)
    {v : Fin dag.size} (htree : st.tree = .leaf v) :
    dag.branch v ≠ none := by
  classical
  intro hbr
  obtain ⟨⟨i₁, i₂⟩, hleaf⟩ := dag.leaf_sound v hbr
  have hsys_all : ∀ z : RemVar M → ZMod 2, (dag.sys v).Holds (st.sub.eval z) := by
    intro z
    have hev := hinv.2.2.1 z
    rw [htree, PDT.eval_leaf] at hev
    have hroot : (dag.sys dag.root).Holds (st.sub.eval z) := by
      rw [dag.root_sys, LinearSystem.holds_iff]
      intro _ h; cases h
    have hh := (dag.truncateToPDT_eval_holds d dag.root (st.sub.eval z) hroot).1
    rwa [hev] at hh
  have hMC_card : (M ∪ chosenToVerts st.chosen).card ≤ R := by
    calc (M ∪ chosenToVerts st.chosen).card
        ≤ M.card + (chosenToVerts st.chosen).card := Finset.card_union_le _ _
      _ ≤ M.card + st.chosen.card := Nat.add_le_add_left (card_chosenToVerts_le _) _
      _ ≤ R := hMR
  have hnot_MC : ∀ i : RemBlock M, i ∈ st.sub.free →
      i.1 ∉ blockOfSet (M ∪ chosenToVerts st.chosen) := by
    intro i hiF hiS
    rw [mem_blockOfSet_iff] at hiS
    obtain ⟨u, huS, hu1⟩ := hiS
    rcases Finset.mem_union.1 huS with huM | huC
    · exact i.2 (Finset.mem_image.2 ⟨u, huM, hu1⟩)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 huC
      exact (hinv.1 w hw).1 ((Subtype.ext hu1 : w.1 = i) ▸ hiF)
  have hM_ne : ∀ i : RemBlock M, (commonNeighborhood G M i.1).Nonempty := fun i ↦ by
    rw [← Finset.card_pos]
    have hgt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα (by omega : M.card ≤ R) i.2
    have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
    omega
  -- Pick a valid free-block assignment `z` with adjacent vertices on `i₁, i₂` when `i₁ ≠ i₂`.
  have hex_z : ∃ z : RemVar M → ZMod 2,
      (∀ i : RemBlock M, i ∈ st.sub.free →
        zMod2ToBool (fun a ↦ z (i, a)) ∈ commonNeighborhood G M i.1) ∧
      (i₁ ≠ i₂ → G.Adj (i₁.1, zMod2ToBool (fun a ↦ st.sub.eval z (i₁, a)))
        (i₂.1, zMod2ToBool (fun a ↦ st.sub.eval z (i₂, a)))) := by
    by_cases h12 : i₁ = i₂
    · refine ⟨fun p ↦ boolToZMod2 (hM_ne p.1).choose p.2, fun i _ ↦ ?_,
        fun hne ↦ absurd h12 hne⟩
      have hfun : (fun a ↦ boolToZMod2 (hM_ne i).choose a) = boolToZMod2 (hM_ne i).choose := rfl
      rw [hfun, zMod2ToBool_boolToZMod2]
      exact (hM_ne i).choose_spec
    · by_cases hi1 : i₁ ∈ st.sub.free
      · by_cases hi2 : i₂ ∈ st.sub.free
        · -- Both `i₁, i₂` are free: pick `v₁ ∈ N^∩(M ∪ C, i₁)`, then by pigeonhole pick
          -- `v₂ ∈ N^∩(M ∪ C, i₂) ∩ N^∩({v₁}, i₂)`.
          have hS1_gt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα hMC_card
            (hnot_MC i₁ hi1)
          have hS2_gt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα hMC_card
            (hnot_MC i₂ hi2)
          have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
          obtain ⟨v₁, hv₁⟩ := Finset.card_pos.1
            (by omega : 0 < (commonNeighborhood G (M ∪ chosenToVerts st.chosen) i₁.1).card)
          have hi2_not_v1 : i₂.1 ∉ blockOfSet ({(i₁.1, v₁)} : Finset (Fin k × (Fin b → Bool))) := by
            simp only [blockOfSet_singleton, Finset.mem_singleton]
            exact fun h ↦ h12 (Subtype.ext h.symm)
          have hV1_gt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα
            (by simpa using hR1 : ({(i₁.1, v₁)} : Finset _).card ≤ R) hi2_not_v1
          have hinter_ne : (commonNeighborhood G (M ∪ chosenToVerts st.chosen) i₂.1 ∩
              commonNeighborhood G {(i₁.1, v₁)} i₂.1).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hdisj : Disjoint (commonNeighborhood G (M ∪ chosenToVerts st.chosen) i₂.1)
                (commonNeighborhood G {(i₁.1, v₁)} i₂.1) :=
              Finset.disjoint_iff_inter_eq_empty.2 hempty
            have hle : (commonNeighborhood G (M ∪ chosenToVerts st.chosen) i₂.1 ∪
                commonNeighborhood G {(i₁.1, v₁)} i₂.1).card ≤
                (Finset.univ : Finset (Fin b → Bool)).card := Finset.card_le_univ _
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_pi] at hle
            simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin] at hle
            omega
          obtain ⟨v₂, hv₂⟩ := hinter_ne
          rcases Finset.mem_inter.1 hv₂ with ⟨hv₂M, hv₂1⟩
          let z : RemVar M → ZMod 2 := fun p ↦
            if p.1 = i₁ then boolToZMod2 v₁ p.2
            else if p.1 = i₂ then boolToZMod2 v₂ p.2
            else boolToZMod2 (hM_ne p.1).choose p.2
          refine ⟨z, fun i _ ↦ ?_, fun _ ↦ ?_⟩
          · by_cases hi_1 : i = i₁
            · subst hi_1
              have hfun : (fun a ↦ z (i, a)) = boolToZMod2 v₁ := funext fun a ↦ by simp [z]
              rw [hfun, zMod2ToBool_boolToZMod2]
              exact commonNeighborhood_anti G Finset.subset_union_left i.1 hv₁
            · by_cases hi_2 : i = i₂
              · subst hi_2
                have hfun : (fun a ↦ z (i, a)) = boolToZMod2 v₂ :=
                  funext fun a ↦ by simp [z, Ne.symm h12]
                rw [hfun, zMod2ToBool_boolToZMod2]
                exact commonNeighborhood_anti G Finset.subset_union_left i.1 hv₂M
              · have hfun : (fun a ↦ z (i, a)) = boolToZMod2 (hM_ne i).choose :=
                  funext fun a ↦ by simp [z, hi_1, hi_2]
                rw [hfun, zMod2ToBool_boolToZMod2]
                exact (hM_ne i).choose_spec
          · have hev1 : (fun a ↦ st.sub.eval z (i₁, a)) = boolToZMod2 v₁ := by
              funext a; rw [st.sub.eval_free z (p := (i₁, a)) hi1]; simp [z]
            have hev2 : (fun a ↦ st.sub.eval z (i₂, a)) = boolToZMod2 v₂ := by
              funext a; rw [st.sub.eval_free z (p := (i₂, a)) hi2]; simp [z, Ne.symm h12]
            rw [hev1, hev2, zMod2ToBool_boolToZMod2, zMod2ToBool_boolToZMod2]
            exact (mem_commonNeighborhood.1 hv₂1) (i₁.1, v₁) (Finset.mem_singleton_self _)
        · -- `i₁` free, `i₂` fixed: pick `v₁ ∈ N^∩(M ∪ C, i₁)`.
          have hS1_gt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα hMC_card
            (hnot_MC i₁ hi1)
          have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
          obtain ⟨v₁, hv₁⟩ := Finset.card_pos.1
            (by omega : 0 < (commonNeighborhood G (M ∪ chosenToVerts st.chosen) i₁.1).card)
          let z : RemVar M → ZMod 2 := fun p ↦
            if p.1 = i₁ then boolToZMod2 v₁ p.2 else boolToZMod2 (hM_ne p.1).choose p.2
          refine ⟨z, fun i _ ↦ ?_, fun _ ↦ ?_⟩
          · by_cases hi_1 : i = i₁
            · subst hi_1
              have hfun : (fun a ↦ z (i, a)) = boolToZMod2 v₁ := funext fun a ↦ by simp [z]
              rw [hfun, zMod2ToBool_boolToZMod2]
              exact commonNeighborhood_anti G Finset.subset_union_left i.1 hv₁
            · have hfun : (fun a ↦ z (i, a)) = boolToZMod2 (hM_ne i).choose :=
                funext fun a ↦ by simp [z, hi_1]
              rw [hfun, zMod2ToBool_boolToZMod2]
              exact (hM_ne i).choose_spec
          · have hev1 : (fun a ↦ st.sub.eval z (i₁, a)) = boolToZMod2 v₁ := by
              funext a; rw [st.sub.eval_free z (p := (i₁, a)) hi1]; simp [z]
            rw [hev1, zMod2ToBool_boolToZMod2]
            have hmem2 : (i₂.1, zMod2ToBool (fun a ↦ st.sub.eval z (i₂, a))) ∈
                chosenToVerts st.chosen :=
              Finset.mem_image.2 ⟨(i₂, fun a ↦ st.sub.eval z (i₂, a)), hinv.2.1 z i₂ hi2, rfl⟩
            exact (G.adj_comm _ _).1
              ((mem_commonNeighborhood.1 hv₁) _ (Finset.mem_union_right _ hmem2))
      · by_cases hi2 : i₂ ∈ st.sub.free
        · -- `i₁` fixed, `i₂` free: symmetric.
          have hS2_gt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα hMC_card
            (hnot_MC i₂ hi2)
          have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
          obtain ⟨v₂, hv₂⟩ := Finset.card_pos.1
            (by omega : 0 < (commonNeighborhood G (M ∪ chosenToVerts st.chosen) i₂.1).card)
          let z : RemVar M → ZMod 2 := fun p ↦
            if p.1 = i₂ then boolToZMod2 v₂ p.2 else boolToZMod2 (hM_ne p.1).choose p.2
          refine ⟨z, fun i _ ↦ ?_, fun _ ↦ ?_⟩
          · by_cases hi_2 : i = i₂
            · subst hi_2
              have hfun : (fun a ↦ z (i, a)) = boolToZMod2 v₂ := funext fun a ↦ by simp [z]
              rw [hfun, zMod2ToBool_boolToZMod2]
              exact commonNeighborhood_anti G Finset.subset_union_left i.1 hv₂
            · have hfun : (fun a ↦ z (i, a)) = boolToZMod2 (hM_ne i).choose :=
                funext fun a ↦ by simp [z, hi_2]
              rw [hfun, zMod2ToBool_boolToZMod2]
              exact (hM_ne i).choose_spec
          · have hev2 : (fun a ↦ st.sub.eval z (i₂, a)) = boolToZMod2 v₂ := by
              funext a; rw [st.sub.eval_free z (p := (i₂, a)) hi2]; simp [z]
            rw [hev2, zMod2ToBool_boolToZMod2]
            have hmem1 : (i₁.1, zMod2ToBool (fun a ↦ st.sub.eval z (i₁, a))) ∈
                chosenToVerts st.chosen :=
              Finset.mem_image.2 ⟨(i₁, fun a ↦ st.sub.eval z (i₁, a)), hinv.2.1 z i₁ hi1, rfl⟩
            exact (mem_commonNeighborhood.1 hv₂) _ (Finset.mem_union_right _ hmem1)
        · -- Both `i₁, i₂` fixed: both lie in `chosenToVerts st.chosen`, which is a block-clique.
          let z : RemVar M → ZMod 2 := fun p ↦ boolToZMod2 (hM_ne p.1).choose p.2
          refine ⟨z, fun i _ ↦ ?_, fun _ ↦ ?_⟩
          · have hfun : (fun a ↦ z (i, a)) = boolToZMod2 (hM_ne i).choose := funext fun a ↦ rfl
            rw [hfun, zMod2ToBool_boolToZMod2]
            exact (hM_ne i).choose_spec
          · have hmem1 : (i₁.1, zMod2ToBool (fun a ↦ st.sub.eval z (i₁, a))) ∈
                chosenToVerts st.chosen :=
              Finset.mem_image.2 ⟨(i₁, fun a ↦ st.sub.eval z (i₁, a)), hinv.2.1 z i₁ hi1, rfl⟩
            have hmem2 : (i₂.1, zMod2ToBool (fun a ↦ st.sub.eval z (i₂, a))) ∈
                chosenToVerts st.chosen :=
              Finset.mem_image.2 ⟨(i₂, fun a ↦ st.sub.eval z (i₂, a)), hinv.2.1 z i₂ hi2, rfl⟩
            exact hclean _ hmem1 _ hmem2 (fun h ↦ h12 (Subtype.ext h))
  obtain ⟨z, hz_free, hz_adj⟩ := hex_z
  have hvalid : ∀ i : RemBlock M,
      zMod2ToBool (fun a ↦ st.sub.eval z (i, a)) ∈ commonNeighborhood G M i.1 := by
    intro i
    by_cases hi : i ∈ st.sub.free
    · have hev : (fun a ↦ st.sub.eval z (i, a)) = fun a ↦ z (i, a) :=
        funext fun a ↦ st.sub.eval_free z (p := (i, a)) hi
      rw [hev]
      exact hz_free i hi
    · have hch := hinv.2.1 z i hi
      exact mem_remCommonNeighbors_iff.1 (hinv.1 _ hch).2
  have hsol : st.sub.eval z ∈ (dag.sys v).solSet := hsys_all z
  have hrel := hleaf hsol hvalid
  exact hrel.2 (hz_adj hrel.1)

/-- Restrict an `AffineDAG` for `NonEdge_M^G` to `NonEdge_{M ∪ M'}^G` rooted at node `v` using
an affine lifting map `(cLift, aLift)` satisfying `dag.sys v`. -/
def AffineDAG.restrictAffine {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {M M' : Finset (Fin k × (Fin b → Bool))}
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (hM : IsBlockClique G M) (hMM' : IsBlockClique G (M ∪ M'))
    (dag : AffineDAG (nonEdgeSearch G M hunsat hM)) (v : Fin dag.size)
    (cLift : RemVar M → ZMod 2) (aLift : RemVar M → RemVar (M ∪ M') → ZMod 2)
    (hlift : ∀ w : RemVar (M ∪ M') → ZMod 2,
      let lift : RemVar M → ZMod 2 := fun p ↦
        cLift p + ∑ q : RemVar (M ∪ M'), aLift p q * w q
      (dag.sys v).Holds lift ∧
      (∀ (i : RemBlock (M ∪ M')) (a : Fin b),
        lift (⟨i.1, fun h ↦ i.2 (by
          simp only [blockOfSet, Finset.image_union, Finset.mem_union]; exact Or.inl h)⟩, a) =
          w (i, a)) ∧
      (∀ i : RemBlock M, i.1 ∈ blockOfSet M' →
        (i.1, zMod2ToBool (fun a ↦ lift (i, a))) ∈ M')) :
    AffineDAG (nonEdgeSearch G (M ∪ M') hunsat hMM') := by
  classical
  let substForm : LinearForm (RemVar M) → LinearForm (RemVar (M ∪ M')) × ZMod 2 := fun P ↦
    (fun q ↦ ∑ p : RemVar M, P p * aLift p q, ∑ p : RemVar M, P p * cLift p)
  have hsubst_eval : ∀ (P : LinearForm (RemVar M)) (w : RemVar (M ∪ M') → ZMod 2),
      P.eval (fun p ↦ cLift p + ∑ q : RemVar (M ∪ M'), aLift p q * w q) =
        (substForm P).1.eval w + (substForm P).2 := by
    intro P w
    rw [LinearForm.eval_eq_sum, LinearForm.eval_eq_sum]
    simp only [substForm]
    calc ∑ p : RemVar M, P p * (cLift p + ∑ q : RemVar (M ∪ M'), aLift p q * w q)
        = (∑ p : RemVar M, P p * cLift p) +
          ∑ p : RemVar M, ∑ q : RemVar (M ∪ M'), P p * (aLift p q * w q) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ q : RemVar (M ∪ M'), (∑ p : RemVar M, P p * aLift p q) * w q) +
          ∑ p : RemVar M, P p * cLift p := by
          rw [add_comm]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  let substSys : LinearSystem (RemVar M) → LinearSystem (RemVar (M ∪ M')) := fun Ψ ↦
    Ψ.map fun eq ↦ ((substForm eq.1).1, eq.2 + (substForm eq.1).2)
  have hsubstSys_holds : ∀ (Ψ : LinearSystem (RemVar M)) (w : RemVar (M ∪ M') → ZMod 2),
      (substSys Ψ).Holds w ↔
        Ψ.Holds (fun p ↦ cLift p + ∑ q : RemVar (M ∪ M'), aLift p q * w q) := by
    intro Ψ w
    rw [LinearSystem.holds_iff, LinearSystem.holds_iff]
    simp only [substSys, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      hsubst_eval]
    refine forall₂_congr fun eq _ ↦ ?_
    have h2 : ∀ a b c : ZMod 2, a = b + c ↔ a + c = b := by decide
    exact h2 _ _ _
  let falseSys : LinearSystem (RemVar (M ∪ M')) := [(0, 1)]
  have hfalseSys : ∀ w, ¬ falseSys.Holds w := by
    intro w h
    have h1 := (LinearSystem.holds_iff falseSys w).1 h (0, 1) (List.mem_singleton.2 rfl)
    rw [LinearForm.eval_eq_sum] at h1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h1
    exact absurd h1 (by decide)
  let sys' : Fin dag.size → LinearSystem (RemVar (M ∪ M')) := fun u ↦
    if u = v then []
    else if dag.nodeDepth u ≤ dag.nodeDepth v then substSys (dag.sys u)
    else falseSys
  have hsys'_holds : ∀ (u : Fin dag.size) (w : RemVar (M ∪ M') → ZMod 2),
      (sys' u).Holds w →
      dag.nodeDepth u ≤ dag.nodeDepth v ∧
      (dag.sys u).Holds (fun p ↦ cLift p + ∑ q : RemVar (M ∪ M'), aLift p q * w q) := by
    intro u w hu
    simp only [sys'] at hu
    split_ifs at hu with huv hle
    · subst huv; exact ⟨le_rfl, (hlift w).1⟩
    · exact ⟨hle, (hsubstSys_holds _ w).1 hu⟩
    · exact absurd hu (hfalseSys w)
  let branch' : Fin dag.size →
      Option (LinearForm (RemVar (M ∪ M')) × Fin dag.size × Fin dag.size) :=
    fun u ↦
      if dag.nodeDepth u ≤ dag.nodeDepth v then
        match dag.branch u with
        | none => none
        | some (P, u₀, u₁) =>
          let pair := substForm P
          if pair.2 = 0 then some (pair.1, u₀, u₁) else some (pair.1, u₁, u₀)
      else none
  exact {
    size := dag.size
    root := v
    depth := dag.nodeDepth v
    sys := sys'
    nodeDepth := fun u ↦ if dag.nodeDepth u ≤ dag.nodeDepth v then dag.nodeDepth u else 0
    nodeDepth_le := fun u ↦ by split_ifs with h <;> omega
    branch := branch'
    branch_depth := fun u P u₀ u₁ hbr ↦ by
      simp only [branch'] at hbr
      split_ifs at hbr with hle
      cases hdu : dag.branch u with
      | none => simp [hdu] at hbr
      | some t =>
        rcases t with ⟨P₀, w₀, w₁⟩
        have hdp := dag.branch_depth u P₀ w₀ w₁ hdu
        simp only [hdu] at hbr
        split_ifs at hbr with hc0
        · rcases Prod.mk.inj (Option.some.inj hbr) with ⟨_, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          have hw₀ : dag.nodeDepth w₀ ≤ dag.nodeDepth v := by omega
          have hw₁ : dag.nodeDepth w₁ ≤ dag.nodeDepth v := by omega
          simp only [hle, hw₀, hw₁, ↓reduceIte]
          exact hdp
        · rcases Prod.mk.inj (Option.some.inj hbr) with ⟨_, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          have hw₀ : dag.nodeDepth w₀ ≤ dag.nodeDepth v := by omega
          have hw₁ : dag.nodeDepth w₁ ≤ dag.nodeDepth v := by omega
          simp only [hle, hw₀, hw₁, ↓reduceIte]
          exact ⟨hdp.2, hdp.1⟩
    root_sys := by simp [sys']
    branch_sound := fun u P u₀ u₁ hbr ↦ by
      simp only [branch'] at hbr
      split_ifs at hbr with hle
      cases hdu : dag.branch u with
      | none => simp [hdu] at hbr
      | some t =>
        rcases t with ⟨P₀, w₀, w₁⟩
        have hsd := dag.branch_sound u P₀ w₀ w₁ hdu
        have hdp := dag.branch_depth u P₀ w₀ w₁ hdu
        have hw₀_le : dag.nodeDepth w₀ ≤ dag.nodeDepth v := by omega
        have hw₁_le : dag.nodeDepth w₁ ≤ dag.nodeDepth v := by omega
        have hw₀_ne : w₀ ≠ v := fun h ↦ by subst h; omega
        have hw₁_ne : w₁ ≠ v := fun h ↦ by subst h; omega
        simp only [hdu] at hbr
        split_ifs at hbr with hc0
        · rcases Prod.mk.inj (Option.some.inj hbr) with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          constructor
          · intro w hw hP0
            have huH := (hsys'_holds u w hw).2
            have hP0' : P₀.eval (fun p ↦ cLift p + ∑ q, aLift p q * w q) = 0 := by
              rw [hsubst_eval, hP0, hc0, add_zero]
            simp only [sys', hw₀_ne, hw₀_le, ↓reduceIte]
            exact (hsubstSys_holds _ w).2 (hsd.1 _ huH hP0')
          · intro w hw hP1
            have huH := (hsys'_holds u w hw).2
            have hP1' : P₀.eval (fun p ↦ cLift p + ∑ q, aLift p q * w q) = 1 := by
              rw [hsubst_eval, hP1, hc0, add_zero]
            simp only [sys', hw₁_ne, hw₁_le, ↓reduceIte]
            exact (hsubstSys_holds _ w).2 (hsd.2 _ huH hP1')
        · rcases Prod.mk.inj (Option.some.inj hbr) with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          have hc1 : (substForm P₀).2 = 1 := by
            have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
            exact h2 _ hc0
          constructor
          · intro w hw hP0
            have huH := (hsys'_holds u w hw).2
            have hP1' : P₀.eval (fun p ↦ cLift p + ∑ q, aLift p q * w q) = 1 := by
              rw [hsubst_eval, hP0, hc1, zero_add]
            simp only [sys', hw₁_ne, hw₁_le, ↓reduceIte]
            exact (hsubstSys_holds _ w).2 (hsd.2 _ huH hP1')
          · intro w hw hP1
            have huH := (hsys'_holds u w hw).2
            have hP0' : P₀.eval (fun p ↦ cLift p + ∑ q, aLift p q * w q) = 0 := by
              rw [hsubst_eval, hP1, hc1]; decide
            simp only [sys', hw₀_ne, hw₀_le, ↓reduceIte]
            exact (hsubstSys_holds _ w).2 (hsd.1 _ huH hP0')
    leaf_sound := fun u hbr ↦ by
      by_cases hle : dag.nodeDepth u ≤ dag.nodeDepth v
      · have hdu : dag.branch u = none := by
          simp only [branch', hle, ↓reduceIte] at hbr
          cases h : dag.branch u with
          | none => rfl
          | some t =>
            rcases t with ⟨P₀, w₀, w₁⟩
            simp only [h] at hbr
            split_ifs at hbr
        obtain ⟨⟨i₁, i₂⟩, hleaf⟩ := dag.leaf_sound u hdu
        by_cases hnot : i₁.1 ∉ blockOfSet M' ∧ i₂.1 ∉ blockOfSet M'
        · have hi₁MM' : i₁.1 ∉ blockOfSet (M ∪ M') := by
            simp only [blockOfSet_union, Finset.mem_union, not_or]
            exact ⟨i₁.2, hnot.1⟩
          have hi₂MM' : i₂.1 ∉ blockOfSet (M ∪ M') := by
            simp only [blockOfSet_union, Finset.mem_union, not_or]
            exact ⟨i₂.2, hnot.2⟩
          refine ⟨(⟨i₁.1, hi₁MM'⟩, ⟨i₂.1, hi₂MM'⟩), fun w hw hvalid ↦ ?_⟩
          let lift : RemVar M → ZMod 2 := fun p ↦ cLift p + ∑ q, aLift p q * w q
          have hlift_valid : ∀ i : RemBlock M,
              zMod2ToBool (fun a ↦ lift (i, a)) ∈ commonNeighborhood G M i.1 := by
            intro i
            by_cases hiM' : i.1 ∈ blockOfSet M'
            · have hmemM' := (hlift w).2.2 i hiM'
              rw [mem_commonNeighborhood]
              intro u' hu'
              exact hMM' u' (Finset.mem_union_left _ hu') _ (Finset.mem_union_right _ hmemM')
                (fun h ↦ i.2 (Finset.mem_image.2 ⟨u', hu', h⟩))
            · have hiMM' : i.1 ∉ blockOfSet (M ∪ M') := by
                simp only [blockOfSet_union, Finset.mem_union, not_or]
                exact ⟨i.2, hiM'⟩
              have heq : (fun a ↦ lift (i, a)) = fun a ↦ w (⟨i.1, hiMM'⟩, a) :=
                funext fun a ↦ (hlift w).2.1 ⟨i.1, hiMM'⟩ a
              rw [heq]
              exact commonNeighborhood_anti G Finset.subset_union_left i.1 (hvalid ⟨i.1, hiMM'⟩)
          have hrel := hleaf (hsys'_holds u w hw).2 hlift_valid
          have heq1 : (fun a ↦ lift (i₁, a)) = fun a ↦ w (⟨i₁.1, hi₁MM'⟩, a) :=
            funext fun a ↦ (hlift w).2.1 ⟨i₁.1, hi₁MM'⟩ a
          have heq2 : (fun a ↦ lift (i₂, a)) = fun a ↦ w (⟨i₂.1, hi₂MM'⟩, a) :=
            funext fun a ↦ (hlift w).2.1 ⟨i₂.1, hi₂MM'⟩ a
          refine ⟨fun h ↦ by
            dsimp only at h
            have hval : i₁.1 = i₂.1 := congrArg (fun x : RemBlock (M ∪ M') ↦ x.1) h
            exact hrel.1 (Subtype.ext hval), ?_⟩
          dsimp only
          rw [← heq1, ← heq2]
          exact hrel.2
        · -- At least one of `i₁, i₂` lies in `blockOfSet M'`: no valid `w` can satisfy `sys' u`.
          obtain ⟨o₀, _⟩ := (nonEdgeSearch G (M ∪ M') hunsat hMM').total (fun _ ↦ 0)
          refine ⟨o₀, fun w hw hvalid ↦ ?_⟩
          exfalso
          let lift : RemVar M → ZMod 2 := fun p ↦ cLift p + ∑ q, aLift p q * w q
          have hlift_valid : ∀ i : RemBlock M,
              zMod2ToBool (fun a ↦ lift (i, a)) ∈ commonNeighborhood G M i.1 := by
            intro i
            by_cases hiM' : i.1 ∈ blockOfSet M'
            · have hmemM' := (hlift w).2.2 i hiM'
              rw [mem_commonNeighborhood]
              intro u' hu'
              exact hMM' u' (Finset.mem_union_left _ hu') _ (Finset.mem_union_right _ hmemM')
                (fun h ↦ i.2 (Finset.mem_image.2 ⟨u', hu', h⟩))
            · have hiMM' : i.1 ∉ blockOfSet (M ∪ M') := by
                simp only [blockOfSet_union, Finset.mem_union, not_or]
                exact ⟨i.2, hiM'⟩
              have heq : (fun a ↦ lift (i, a)) = fun a ↦ w (⟨i.1, hiMM'⟩, a) :=
                funext fun a ↦ (hlift w).2.1 ⟨i.1, hiMM'⟩ a
              rw [heq]
              exact commonNeighborhood_anti G Finset.subset_union_left i.1 (hvalid ⟨i.1, hiMM'⟩)
          have hrel := hleaf (hsys'_holds u w hw).2 hlift_valid
          have hne_blk : i₁.1 ≠ i₂.1 := fun h ↦ hrel.1 (Subtype.ext h)
          by_cases h1M' : i₁.1 ∈ blockOfSet M'
          · have hm1 := (hlift w).2.2 i₁ h1M'
            by_cases h2M' : i₂.1 ∈ blockOfSet M'
            · have hm2 := (hlift w).2.2 i₂ h2M'
              exact hrel.2 (hMM' _ (Finset.mem_union_right _ hm1) _
                (Finset.mem_union_right _ hm2) hne_blk)
            · have hi₂MM' : i₂.1 ∉ blockOfSet (M ∪ M') := by
                simp only [blockOfSet_union, Finset.mem_union, not_or]
                exact ⟨i₂.2, h2M'⟩
              have heq2 : (fun a ↦ lift (i₂, a)) = fun a ↦ w (⟨i₂.1, hi₂MM'⟩, a) :=
                funext fun a ↦ (hlift w).2.1 ⟨i₂.1, hi₂MM'⟩ a
              rw [heq2] at hrel
              exact hrel.2 ((mem_commonNeighborhood.1 (hvalid ⟨i₂.1, hi₂MM'⟩)) _
                (Finset.mem_union_right _ hm1))
          · have h2M' : i₂.1 ∈ blockOfSet M' := by
              by_contra h2; exact hnot ⟨h1M', h2⟩
            have hm2 := (hlift w).2.2 i₂ h2M'
            have hi₁MM' : i₁.1 ∉ blockOfSet (M ∪ M') := by
              simp only [blockOfSet_union, Finset.mem_union, not_or]
              exact ⟨i₁.2, h1M'⟩
            have heq1 : (fun a ↦ lift (i₁, a)) = fun a ↦ w (⟨i₁.1, hi₁MM'⟩, a) :=
              funext fun a ↦ (hlift w).2.1 ⟨i₁.1, hi₁MM'⟩ a
            rw [heq1] at hrel
            exact hrel.2 ((G.adj_comm _ _).1
              ((mem_commonNeighborhood.1 (hvalid ⟨i₁.1, hi₁MM'⟩)) _
                (Finset.mem_union_right _ hm2)))
      · obtain ⟨o₀, _⟩ := (nonEdgeSearch G (M ∪ M') hunsat hMM').total (fun _ ↦ 0)
        refine ⟨o₀, fun w hw ↦ ?_⟩
        exact absurd (hsys'_holds u w hw).1 hle
  }

end NonLeafAndRestrict

/-! ### Lemma 5.7 (`lemma:reduction`) and Theorem 5.2 (`thm:reslin-bound-bcn`) -/

section ReductionAndBCN

/-- Elementary numerical bound: `1 / 2 < Real.log 2`. -/
private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 : ℝ) < 2 * Real.log 2 := by
    rw [← Real.log_exp 1, show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by
      rw [Real.log_pow]; norm_num]
    apply Real.log_lt_log (Real.exp_pos 1)
    have he := Real.exp_one_lt_d9
    norm_num at he ⊢
    linarith
  linarith

/-- Elementary numerical bound: `1 / 4 < Real.log (4 / 3)`. -/
private theorem quarter_lt_log_four_thirds : (1 / 4 : ℝ) < Real.log (4 / 3) := by
  have h1 : (1 : ℝ) < 4 * Real.log (4 / 3) := by
    rw [← Real.log_exp 1, show (4 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ 4) by
      rw [Real.log_pow]; norm_num]
    apply Real.log_lt_log (Real.exp_pos 1)
    have he := Real.exp_one_lt_d9
    norm_num at he ⊢
    linarith
  linarith

/-- **Lemma 5.7, Part 1 (`lemma:reduction`, `sec-binCliqueResLin.tex:133-138`)**:
Any `AffineDAG` solving `NonEdge_M^G` on a graph with `(α, β, R)`-bounded common neighborhoods
(`R ≥ 1`) satisfies `8 * dag.depth + M.card > R`. -/
theorem lemma_reduction_depth_gt {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {α β : ℝ} {R : ℕ} (hG : HasBoundedCommonNeighbors G α β (R : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ : β < 1 / 300)
    (hRα : (R : ℝ) * (100 * (1 - α)) ≤ 1) (hR1 : 1 ≤ R)
    {M : Finset (Fin k × (Fin b → Bool))} (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (hM : IsBlockClique G M) (dag : AffineDAG (nonEdgeSearch G M hunsat hM)) :
    R < M.card + 8 * dag.depth := by
  by_contra hle
  push Not at hle
  let T := dag.truncateToPDT dag.depth dag.root
  have hTd : T.depth ≤ dag.depth := dag.truncateToPDT_depth_le dag.depth dag.root
  have hprob := lemma_pdtSuccessProb hG hα0 hα1 hβ0 hβ hRα T hTd hle
  dsimp only at hprob
  set A := remCommonNeighbors G M
  have hAne : ∀ i : RemBlock M, (A i).Nonempty := fun i ↦ by
    rw [← Finset.card_pos, card_remCommonNeighbors]
    have hgt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα (by omega : M.card ≤ R) i.2
    have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
    omega
  have hpos : (0 : ℝ) < ((alg3Run A hAne T (4 * dag.depth)).toOuterMeasure
      {st | st.tree.depth = 0 ∧ IsCleanState G st}).toReal :=
    lt_of_lt_of_le (by positivity) hprob
  have hne0 : (alg3Run A hAne T (4 * dag.depth)).toOuterMeasure
      {st | st.tree.depth = 0 ∧ IsCleanState G st} ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  rw [PMF.toOuterMeasure_apply, ne_eq, tsum_eq_zero_iff] at hne0
  push Not at hne0
  obtain ⟨st, hst_ne⟩ := hne0
  have hmem : st ∈ {st | st.tree.depth = 0 ∧ IsCleanState G st} := by
    by_contra hnot; exact hst_ne (by simp [Set.indicator, hnot])
  have hsupp : st ∈ (alg3Run A hAne T (4 * dag.depth)).support := by
    rw [PMF.mem_support_iff]
    intro h0; exact hst_ne (by simp [Set.indicator, h0])
  obtain ⟨hinv, hcard⟩ := lemma_simulation_properties A hAne T (4 * dag.depth) hsupp
  cases htr : st.tree with
  | node _ _ _ => simp [htr] at hmem
  | leaf v =>
    have hbr_ne := not_branch_none_of_clean_simState hG hα1 hβ hRα hR1 hunsat hM
      hinv hmem.2 (by omega) htr
    have hroot : (dag.sys dag.root).Holds (st.sub.eval (fun _ ↦ 0)) := by
      rw [dag.root_sys, LinearSystem.holds_iff]; intro _ h; cases h
    have hev := hinv.2.2.1 (fun _ ↦ 0)
    rw [htr, PDT.eval_leaf] at hev
    have hnd := (dag.truncateToPDT_eval_holds dag.depth dag.root (st.sub.eval (fun _ ↦ 0)) hroot).2
    rw [hev] at hnd
    have hnd0 : dag.nodeDepth v = 0 := by
      rcases hnd with hnone | hle_d
      · exact absurd hnone hbr_ne
      · have hrt := dag.nodeDepth_le dag.root
        omega
    cases hbv : dag.branch v with
    | none => exact hbr_ne hbv
    | some t =>
      have hlt := (dag.branch_depth v t.1 t.2.1 t.2.2 hbv).1
      omega

/-- **Lemma 5.7, Part 2 (`lemma:reduction`, `sec-binCliqueResLin.tex:140-143`)**:
If `M.card + 8 * d ≤ R` and `(M.card : ℝ) + 552 * Real.log S ≤ R` where
`d = ⌊√(log S) * min(√R, 1/β)⌋` and `2 ≤ dag.size ≤ S`, then there exist a block-clique
`M* ⊇ M` with `(M*.card : ℝ) ≤ M.card + 552 * Real.log S` and an `AffineDAG` solving
`NonEdge_{M*}^G` of size at most `dag.size` and depth at most `dag.depth - d`. -/
theorem lemma_reduction_step {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {α β : ℝ} {R : ℕ} (hG : HasBoundedCommonNeighbors G α β (R : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ : β < 1 / 300)
    (hRα : (R : ℝ) * (100 * (1 - α)) ≤ 1) (hR1 : 1 ≤ R)
    {M : Finset (Fin k × (Fin b → Bool))} (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable)
    (hM : IsBlockClique G M) (dag : AffineDAG (nonEdgeSearch G M hunsat hM))
    {S : ℕ} (hS2 : 2 ≤ S) (hsize : dag.size ≤ S)
    {d : ℕ} (hd_le : (d : ℝ) ≤ Real.sqrt (Real.log (S : ℝ)) * min (Real.sqrt (R : ℝ)) (1 / β))
    (hdR : M.card + 8 * d ≤ R) (hMR : (M.card : ℝ) + 552 * Real.log (S : ℝ) ≤ (R : ℝ)) :
    ∃ (M' : Finset (Fin k × (Fin b → Bool))) (hMM' : IsBlockClique G (M ∪ M'))
      (dag' : AffineDAG (nonEdgeSearch G (M ∪ M') hunsat hMM')),
      ((M ∪ M').card : ℝ) ≤ (M.card : ℝ) + 552 * Real.log (S : ℝ) ∧
      dag'.size ≤ S ∧ dag'.depth + d ≤ dag.depth := by
  classical
  let T := dag.truncateToPDT d dag.root
  have hTd : T.depth ≤ d := dag.truncateToPDT_depth_le d dag.root
  set A := remCommonNeighbors G M
  have hAne : ∀ i : RemBlock M, (A i).Nonempty := fun i ↦ by
    rw [← Finset.card_pos, card_remCommonNeighbors]
    have hgt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα (by omega : M.card ≤ R) i.2
    have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
    omega
  have hprob := lemma_pdtSuccessProb hG hα0 hα1 hβ0 hβ hRα T hTd hdR
  dsimp only at hprob
  have hlogS_gt : (1 / 2 : ℝ) < Real.log (S : ℝ) := by
    have h2S : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS2
    exact half_lt_log_two.trans_le (Real.log_le_log (by norm_num) h2S)
  have hsqrt_le : Real.sqrt (Real.log (S : ℝ)) ≤ 2 * Real.log (S : ℝ) := by
    have h1 : Real.log (S : ℝ) ≤ (2 * Real.log (S : ℝ)) ^ 2 := by nlinarith
    calc Real.sqrt (Real.log (S : ℝ))
        ≤ Real.sqrt ((2 * Real.log (S : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.log (S : ℝ) := Real.sqrt_sq (by linarith)
  have hdβ : 32 * (d : ℝ) * β ≤ 64 * Real.log (S : ℝ) := by
    have hd1 : (d : ℝ) ≤ Real.sqrt (Real.log (S : ℝ)) * (1 / β) :=
      hd_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _))
    have hmul : (d : ℝ) * β ≤ Real.sqrt (Real.log (S : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hd1 hβ0.le
      rwa [mul_assoc, one_div_mul_cancel hβ0.ne', mul_one] at h
    linarith
  have hdα : 64 * (d : ℝ) ^ 2 * (1 - α) ≤ Real.log (S : ℝ) := by
    have hd1 : (d : ℝ) ≤ Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (R : ℝ) :=
      hd_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _))
    have hsq : (d : ℝ) ^ 2 ≤ Real.log (S : ℝ) * (R : ℝ) := by
      calc (d : ℝ) ^ 2 ≤ (Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (R : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg d) hd1 2
        _ = (Real.sqrt (Real.log (S : ℝ))) ^ 2 * (Real.sqrt (R : ℝ)) ^ 2 := mul_pow _ _ 2
        _ = Real.log (S : ℝ) * (R : ℝ) := by
            rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (Nat.cast_nonneg R)]
    have h1α_nn : 0 ≤ 1 - α := by linarith
    have h64 : 64 * ((R : ℝ) * (1 - α)) ≤ 1 := by linarith
    calc 64 * (d : ℝ) ^ 2 * (1 - α)
        ≤ 64 * (Real.log (S : ℝ) * (R : ℝ)) * (1 - α) := by
          have := mul_le_mul_of_nonneg_right hsq h1α_nn; linarith
      _ = Real.log (S : ℝ) * (64 * ((R : ℝ) * (1 - α))) := by ring
      _ ≤ Real.log (S : ℝ) * 1 := mul_le_mul_of_nonneg_left h64 (by linarith)
      _ = Real.log (S : ℝ) := mul_one _
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hq_lb : (1 / 5 : ℝ) * Real.exp (-65 * Real.log (S : ℝ)) ≤
      ((alg3Run A hAne T (4 * d)).toOuterMeasure
        {st | st.tree.depth = 0 ∧ IsCleanState G st}).toReal := by
    have hexp : Real.exp (-65 * Real.log (S : ℝ)) ≤
        Real.exp (-32 * (d : ℝ) * β - 64 * (d : ℝ) ^ 2 * (1 - α)) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  -- Pigeonhole over the `dag.size ≤ S` nodes `v : Fin dag.size`.
  set μ := alg3Run A hAne T (4 * d)
  have hsum_ge : (μ.toOuterMeasure {st | st.tree.depth = 0 ∧ IsCleanState G st}).toReal ≤
      ∑ v : Fin dag.size,
        (μ.toOuterMeasure {st | st.tree = .leaf v ∧ IsCleanState G st}).toReal := by
    have hcov : {st : SimState (RemBlock M) (Fin b) (Fin dag.size) |
        st.tree.depth = 0 ∧ IsCleanState G st} ⊆
        ⋃ v : Fin dag.size, {st | st.tree = .leaf v ∧ IsCleanState G st} := by
      intro st ⟨h0, hcl⟩
      cases htr : st.tree with
      | leaf v => exact Set.mem_iUnion.2 ⟨v, htr, hcl⟩
      | node _ _ _ => simp [htr] at h0
    have hle_enn : μ.toOuterMeasure {st | st.tree.depth = 0 ∧ IsCleanState G st} ≤
        ∑ v : Fin dag.size, μ.toOuterMeasure {st | st.tree = .leaf v ∧ IsCleanState G st} := by
      refine (μ.toOuterMeasure.mono hcov).trans ?_
      have hbi : (⋃ v : Fin dag.size,
            {st : SimState (RemBlock M) (Fin b) (Fin dag.size) |
              st.tree = .leaf v ∧ IsCleanState G st}) =
          ⋃ v ∈ (Finset.univ : Finset (Fin dag.size)),
            {st : SimState (RemBlock M) (Fin b) (Fin dag.size) |
              st.tree = .leaf v ∧ IsCleanState G st} := by simp
      rw [hbi]
      exact MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) _ _
    have hfin : ∀ v ∈ (Finset.univ : Finset (Fin dag.size)),
        μ.toOuterMeasure {st | st.tree = .leaf v ∧ IsCleanState G st} ≠ ⊤ :=
      fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hle_enn
    rwa [ENNReal.toReal_sum hfin] at hto
  have hex_v : ∃ v : Fin dag.size,
      (1 / 5 : ℝ) * Real.exp (-66 * Real.log (S : ℝ)) ≤
        (μ.toOuterMeasure {st | st.tree = .leaf v ∧ IsCleanState G st}).toReal := by
    by_contra hno
    push Not at hno
    have hlt_sum : ∑ v : Fin dag.size,
        (μ.toOuterMeasure {st | st.tree = .leaf v ∧ IsCleanState G st}).toReal <
        ∑ _v : Fin dag.size, (1 / 5 : ℝ) * Real.exp (-66 * Real.log (S : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨dag.root⟩) fun v _ ↦ hno v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
    have hds_le : (dag.size : ℝ) ≤ (S : ℝ) := by exact_mod_cast hsize
    have hcomb : (dag.size : ℝ) * ((1 / 5 : ℝ) * Real.exp (-66 * Real.log (S : ℝ))) ≤
        (1 / 5 : ℝ) * Real.exp (-65 * Real.log (S : ℝ)) := by
      have hS_exp : (S : ℝ) * Real.exp (-66 * Real.log (S : ℝ)) =
          Real.exp (-65 * Real.log (S : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.exp_log hSpos]
        rw [← Real.exp_add]
        congr 1; ring
      have h1 := mul_le_mul_of_nonneg_right hds_le
        (show (0 : ℝ) ≤ (1 / 5 : ℝ) * Real.exp (-66 * Real.log (S : ℝ)) by positivity)
      linarith
    linarith
  obtain ⟨v, hv_prob⟩ := hex_v
  -- Extract a clean support state reaching `v`.
  have hv_pos : (0 : ℝ) < (μ.toOuterMeasure {st | st.tree = .leaf v ∧ IsCleanState G st}).toReal :=
    lt_of_lt_of_le (by positivity) hv_prob
  have hv_ne0 : μ.toOuterMeasure {st | st.tree = .leaf v ∧ IsCleanState G st} ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hv_pos; exact lt_irrefl 0 hv_pos
  rw [PMF.toOuterMeasure_apply, ne_eq, tsum_eq_zero_iff] at hv_ne0
  push Not at hv_ne0
  obtain ⟨st, hst_ne⟩ := hv_ne0
  have hst_mem : st.tree = .leaf v ∧ IsCleanState G st := by
    by_contra hnot; exact hst_ne (by simp [Set.indicator, hnot])
  have hst_supp : st ∈ μ.support := by
    rw [PMF.mem_support_iff]; intro h0; exact hst_ne (by simp [Set.indicator, h0])
  obtain ⟨hinv, hst_card⟩ := lemma_simulation_properties A hAne T (4 * d) hst_supp
  -- Bound the rank of `dag.sys v` via Lemma 5.9 (`lemma_PDTwalkRelation_le`) and Lemma 5.5.
  have hrank_le : ((dag.sys v).rank : ℝ) ≤ 276 * Real.log (S : ℝ) := by
    have hprob_v : (1 / 5 : ℝ) * Real.exp (-66 * Real.log (S : ℝ)) ≤
        ((blockProductUniformPMF A hAne).toOuterMeasure {x | (dag.sys v).Holds x}).toReal := by
      have h1 : (μ.toOuterMeasure {st | st.tree = .leaf v ∧ IsCleanState G st}).toReal ≤
          (μ.toOuterMeasure {st | st.tree = .leaf v}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (μ.toOuterMeasure.mono fun _ h ↦ h.1)
      have h2 := lemma_PDTwalkRelation_le A hAne T (4 * d) v
      have h3 : (((blockProductUniformPMF A hAne).map (T.eval)).toOuterMeasure {v}).toReal ≤
          ((blockProductUniformPMF A hAne).toOuterMeasure {x | (dag.sys v).Holds x}).toReal := by
        rw [PMF.toOuterMeasure_map_apply]
        refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((blockProductUniformPMF A hAne).toOuterMeasure.mono ?_)
        intro x hx
        have hxv : T.eval x = v := hx
        have hroot : (dag.sys dag.root).Holds x := by
          rw [dag.root_sys, LinearSystem.holds_iff]; intro _ h; cases h
        have hh := (dag.truncateToPDT_eval_holds d dag.root x hroot).1
        rwa [hxv] at hh
      exact hv_prob.trans (h1.trans (h2.trans h3))
    have hA_card : ∀ i : RemBlock M, 2 * Fintype.card (Fin b → ZMod 2) ≤ 3 * (A i).card :=
      fun i ↦ by
        rw [card_remCommonNeighbors, Fintype.card_pi]
        simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα (by omega : M.card ≤ R) i.2).le
    have hrank_prob := lemma_rank_probability_relation (dag.sys v) A hA_card hAne
    have hcomb : (1 / 5 : ℝ) * Real.exp (-66 * Real.log (S : ℝ)) ≤
        (3 / 4 : ℝ) ^ (dag.sys v).rank := hprob_v.trans hrank_prob
    have h43 : ((4 / 3 : ℝ)) ^ (dag.sys v).rank ≤ 5 * Real.exp (66 * Real.log (S : ℝ)) := by
      have hpos34 : (0 : ℝ) < (3 / 4 : ℝ) ^ (dag.sys v).rank := by positivity
      have hinv_eq : (4 / 3 : ℝ) ^ (dag.sys v).rank = ((3 / 4 : ℝ) ^ (dag.sys v).rank)⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv_eq, inv_le_iff_one_le_mul₀ hpos34]
      have h5 := mul_le_mul_of_nonneg_left hcomb
        (show (0 : ℝ) ≤ 5 * Real.exp (66 * Real.log (S : ℝ)) by positivity)
      have hcancel : 5 * Real.exp (66 * Real.log (S : ℝ)) *
          ((1 / 5 : ℝ) * Real.exp (-66 * Real.log (S : ℝ))) = 1 := by
        calc 5 * Real.exp (66 * Real.log (S : ℝ)) *
              ((1 / 5 : ℝ) * Real.exp (-66 * Real.log (S : ℝ)))
            = (5 * (1 / 5 : ℝ)) * (Real.exp (66 * Real.log (S : ℝ)) *
                Real.exp (-66 * Real.log (S : ℝ))) := by ring
          _ = 1 * Real.exp (66 * Real.log (S : ℝ) + -66 * Real.log (S : ℝ)) := by
                rw [Real.exp_add]; norm_num
          _ = 1 := by simp
      linarith
    have h5S : (5 : ℝ) ≤ Real.exp (3 * Real.log (S : ℝ)) := by
      have h2S : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS2
      have h58 : (5 : ℝ) ≤ (S : ℝ) ^ (3 : ℕ) := by
        calc (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (S : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h2S 3
      calc (5 : ℝ) ≤ (S : ℝ) ^ (3 : ℕ) := h58
        _ = (Real.exp (Real.log (S : ℝ))) ^ (3 : ℕ) := by rw [Real.exp_log hSpos]
        _ = Real.exp (3 * Real.log (S : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
    have h43_exp : (4 / 3 : ℝ) ^ (dag.sys v).rank ≤ Real.exp (69 * Real.log (S : ℝ)) := by
      calc (4 / 3 : ℝ) ^ (dag.sys v).rank
          ≤ 5 * Real.exp (66 * Real.log (S : ℝ)) := h43
        _ ≤ Real.exp (3 * Real.log (S : ℝ)) * Real.exp (66 * Real.log (S : ℝ)) :=
            mul_le_mul_of_nonneg_right h5S (Real.exp_pos _).le
        _ = Real.exp (69 * Real.log (S : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hlog := Real.log_le_log (by positivity) h43_exp
    rw [Real.log_pow, Real.log_exp] at hlog
    have hq := quarter_lt_log_four_thirds
    have hr_nn : (0 : ℝ) ≤ ((dag.sys v).rank : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hrR : M.card + 2 * (dag.sys v).rank ≤ R := by
    have h1 : (M.card : ℝ) + 2 * ((dag.sys v).rank : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast h1
  have hsys_v : ∀ z : RemVar M → ZMod 2, (dag.sys v).Holds (st.sub.eval z) := by
    intro z
    have hev := hinv.2.2.1 z
    rw [hst_mem.1, PDT.eval_leaf] at hev
    have hroot : (dag.sys dag.root).Holds (st.sub.eval z) := by
      rw [dag.root_sys, LinearSystem.holds_iff]; intro _ h; cases h
    have hh := (dag.truncateToPDT_eval_holds d dag.root (st.sub.eval z) hroot).1
    rwa [hev] at hh
  obtain ⟨M', cLift, aLift, _, hblk_le, hM'_card, hMM'_clique, hlift⟩ :=
    lemma_assignment_extraction hG hα1 hβ hRα hM hinv hst_mem.2 (dag.sys v) hsys_v hrR
  have hbr_ne := not_branch_none_of_clean_simState hG hα1 hβ hRα hR1 hunsat hM
    hinv hst_mem.2 (by omega) hst_mem.1
  have hnd_v : dag.nodeDepth v + d ≤ dag.depth := by
    have hroot : (dag.sys dag.root).Holds (st.sub.eval (fun _ ↦ 0)) := by
      rw [dag.root_sys, LinearSystem.holds_iff]; intro _ h; cases h
    have hev := hinv.2.2.1 (fun _ ↦ 0)
    rw [hst_mem.1, PDT.eval_leaf] at hev
    have hnd := (dag.truncateToPDT_eval_holds d dag.root (st.sub.eval (fun _ ↦ 0)) hroot).2
    rw [hev] at hnd
    rcases hnd with hnone | hle_d
    · exact absurd hnone hbr_ne
    · exact hle_d.trans (dag.nodeDepth_le dag.root)
  let dag' := dag.restrictAffine hunsat hM hMM'_clique v cLift aLift hlift
  refine ⟨M', hMM'_clique, dag', ?_, ?_, ?_⟩
  · have hcard_u : (M ∪ M').card ≤ M.card + 2 * (dag.sys v).rank := by
      calc (M ∪ M').card ≤ M.card + M'.card := Finset.card_union_le _ _
        _ ≤ M.card + 2 * (blockOfSet M').card := Nat.add_le_add_left hM'_card _
        _ ≤ M.card + 2 * (dag.sys v).rank := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hblk_le) _
    have hcard_r : ((M ∪ M').card : ℝ) ≤ (M.card : ℝ) + 2 * ((dag.sys v).rank : ℝ) := by
      exact_mod_cast hcard_u
    linarith
  · exact hsize
  · exact hnd_v

/-- **Theorem 5.2 (block version, `thm:reslin-bound-bcn`, `sec-binCliqueResLin.tex:34-40`)**:
For any graph `G` with `(α, β, R)`-bounded common neighborhoods (`0 < α ≤ 1`, `0 < β < 1/300`,
`1 ≤ R`, `100 * R * (1 - α) ≤ 1`), every `Res(⊕)` refutation `π` of `bCliqueBlockCNF G` satisfies
`π.depth * √(log π.length) ≥ (1 / 5000) * R * min(√R, 1 / β)`. -/
theorem thm_reslin_bound_bcn_block {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {α β : ℝ} {R : ℕ} (hG : HasBoundedCommonNeighbors G α β (R : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ : β < 1 / 300)
    (hRα : (R : ℝ) * (100 * (1 - α)) ≤ 1) (hR1 : 1 ≤ R)
    (π : ResLinRefutation (bCliqueBlockCNF G)) :
    (1 / 5000 : ℝ) * (R : ℝ) * min (Real.sqrt (R : ℝ)) (1 / β) ≤
      (π.depth : ℝ) * Real.sqrt (Real.log (π.length : ℝ)) := by
  obtain ⟨dagC, hC_size, hC_depth⟩ := π.exists_affineDAG
  obtain ⟨dag₀, h0_size, h0_depth⟩ := exists_affineDAG_nonEdge_empty dagC
  have hD_gt := lemma_reduction_depth_gt hG hα0 hα1 hβ0 hβ hRα hR1 π.unsat
    (isBlockClique_empty G) dag₀
  simp only [Finset.card_empty, zero_add] at hD_gt
  have hD_ge : (R : ℝ) < 8 * (π.depth : ℝ) := by
    have : R < 8 * π.depth := by omega
    exact_mod_cast this
  have hS2 : 2 ≤ π.length := by
    by_contra hlt
    have h1 : dag₀.size = 1 := by
      have := dag₀.root.isLt; omega
    have hbr_none : dag₀.branch dag₀.root = none := by
      cases hbr : dag₀.branch dag₀.root with
      | none => rfl
      | some t =>
        have hlt_nd := (dag₀.branch_depth dag₀.root t.1 t.2.1 t.2.2 hbr).1
        have heq : t.2.1 = dag₀.root := Fin.ext (by omega)
        rw [heq] at hlt_nd
        exact absurd hlt_nd (lt_irrefl _)
    -- With 1 node, `dag₀` cannot solve `nonEdgeSearch G ∅` (contradicts depth 0 via `hD_gt`).
    let hD0_dag : AffineDAG (nonEdgeSearch G ∅ π.unsat (isBlockClique_empty G)) := {
      size := dag₀.size
      root := dag₀.root
      depth := 0
      sys := dag₀.sys
      nodeDepth := fun _ ↦ 0
      nodeDepth_le := fun _ ↦ le_rfl
      branch := fun _ ↦ none
      branch_depth := fun _ _ _ _ h ↦ by cases h
      root_sys := dag₀.root_sys
      branch_sound := fun _ _ _ _ h ↦ by cases h
      leaf_sound := fun u _ ↦ by
        have heq : u = dag₀.root := Fin.ext (by omega)
        subst heq
        exact dag₀.leaf_sound dag₀.root hbr_none
    }
    have h0_gt := lemma_reduction_depth_gt hG hα0 hα1 hβ0 hβ hRα hR1 π.unsat
      (isBlockClique_empty G) hD0_dag
    change R < (∅ : Finset (Fin k × (Fin b → Bool))).card + 8 * 0 at h0_gt
    simp only [Finset.card_empty] at h0_gt
    omega
  set S : ℕ := π.length
  set D : ℕ := π.depth
  have hlogS_gt : (1 / 2 : ℝ) < Real.log (S : ℝ) := by
    have h2S : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS2
    exact half_lt_log_two.trans_le (Real.log_le_log (by norm_num) h2S)
  have hsqrtS_gt : (1 / 2 : ℝ) < Real.sqrt (Real.log (S : ℝ)) := by
    have h1 : ((1 / 2 : ℝ)) ^ 2 < Real.log (S : ℝ) := by norm_num; linarith
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (Real.log (S : ℝ)) := Real.sqrt_lt_sqrt (by norm_num) h1
  set Mmin : ℝ := min (Real.sqrt (R : ℝ)) (1 / β)
  have hMmin_nn : 0 ≤ Mmin := le_min (Real.sqrt_nonneg _) (by positivity)
  have hMmin_le_sqrtR : Mmin ≤ Real.sqrt (R : ℝ) := min_le_left _ _
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set d : ℕ := Nat.floor (Real.sqrt (Real.log (S : ℝ)) * Mmin)
  have hd_le : (d : ℝ) ≤ Real.sqrt (Real.log (S : ℝ)) * Mmin :=
    Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) hMmin_nn)
  by_cases hd0 : d = 0
  · have hlt1 : Real.sqrt (Real.log (S : ℝ)) * Mmin < 1 := by
      have := Nat.lt_floor_add_one (Real.sqrt (Real.log (S : ℝ)) * Mmin)
      change Real.sqrt (Real.log (S : ℝ)) * Mmin < (d : ℝ) + 1 at this
      rw [hd0, Nat.cast_zero, zero_add] at this
      exact this
    have hMmin_lt2 : Mmin < 2 := by nlinarith
    nlinarith
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hd_ge_half : Real.sqrt (Real.log (S : ℝ)) * Mmin / 2 ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (Real.log (S : ℝ)) * Mmin)
    change Real.sqrt (Real.log (S : ℝ)) * Mmin < (d : ℝ) + 1 at hlt
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    linarith
  by_cases hcase2 : (R : ℝ) ≤ 16 * (d : ℝ)
  · have hR_le : (R : ℝ) ≤ 16 * Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (R : ℝ) := by
      have h1 : (d : ℝ) ≤ Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (R : ℝ) :=
        hd_le.trans (mul_le_mul_of_nonneg_left hMmin_le_sqrtR (Real.sqrt_nonneg _))
      linarith
    have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
    have hsqrtR_le : Real.sqrt (R : ℝ) ≤ 16 * Real.sqrt (Real.log (S : ℝ)) := by
      have hsq : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt hR_pos.le
      nlinarith
    nlinarith
  push Not at hcase2
  by_cases hcase3 : (R : ℝ) ≤ 1104 * Real.log (S : ℝ)
  · have hsqrtR_le : Real.sqrt (R : ℝ) ≤ 34 * Real.sqrt (Real.log (S : ℝ)) := by
      have hsq : (R : ℝ) ≤ (34 * Real.sqrt (Real.log (S : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      calc Real.sqrt (R : ℝ) ≤ Real.sqrt ((34 * Real.sqrt (Real.log (S : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = 34 * Real.sqrt (Real.log (S : ℝ)) := Real.sqrt_sq (by positivity)
    nlinarith
  push Not at hcase3
  -- Case 4: Iterative reduction loop for `Tsteps = ⌊R / (1104 * log S)⌋` steps.
  set Tsteps : ℕ := Nat.floor ((R : ℝ) / (1104 * Real.log (S : ℝ)))
  have hT_pos : 1 ≤ Tsteps := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ (by linarith)]
    linarith
  have hT_le : (Tsteps : ℝ) * (1104 * Real.log (S : ℝ)) ≤ (R : ℝ) := by
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ (R : ℝ) / (1104 * Real.log (S : ℝ)) by positivity)
    exact (le_div_iff₀ (by linarith)).1 h1
  have hiter : ∀ t ≤ Tsteps,
      ∃ (M : Finset (Fin k × (Fin b → Bool))) (hM : IsBlockClique G M)
        (dag : AffineDAG (nonEdgeSearch G M π.unsat hM)),
        (M.card : ℝ) ≤ (t : ℝ) * (552 * Real.log (S : ℝ)) ∧
        dag.size ≤ S ∧ dag.depth + t * d ≤ D := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, isBlockClique_empty G, dag₀, by simp, ?_, ?_⟩
      · omega
      · omega
    | succ t ih =>
      intro ht
      obtain ⟨M, hM, dag, hMcard, hdag_sz, hdag_d⟩ := ih (Nat.le_of_succ_le ht)
      have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (Tsteps : ℝ) := by exact_mod_cast ht
      have ht_half : ((t : ℝ) + 1) * (552 * Real.log (S : ℝ)) ≤ (R : ℝ) / 2 := by
        have h1 : ((t + 1 : ℕ) : ℝ) * (1104 * Real.log (S : ℝ)) ≤ (R : ℝ) :=
          (mul_le_mul_of_nonneg_right ht1_le (by linarith)).trans hT_le
        push_cast at h1; linarith
      have hdR : M.card + 8 * d ≤ R := by
        have h1 : (M.card : ℝ) + 8 * (d : ℝ) ≤ (R : ℝ) := by linarith
        exact_mod_cast h1
      have hMR : (M.card : ℝ) + 552 * Real.log (S : ℝ) ≤ (R : ℝ) := by linarith
      obtain ⟨M', hMM', dag', hcard', hsz', hd'⟩ :=
        lemma_reduction_step hG hα0 hα1 hβ0 hβ hRα hR1 π.unsat hM dag hS2 hdag_sz hd_le hdR hMR
      refine ⟨M ∪ M', hMM', dag', ?_, hsz', ?_⟩
      · push_cast; linarith
      · have : dag'.depth + (t + 1) * d = (dag'.depth + d) + t * d := by ring
        omega
  obtain ⟨_, _, _, _, _, hTd_le⟩ := hiter Tsteps le_rfl
  have hD_ge_Td : (Tsteps : ℝ) * (d : ℝ) ≤ (D : ℝ) := by
    have : Tsteps * d ≤ D := by omega
    exact_mod_cast this
  have hT_ge_half : (R : ℝ) / (2208 * Real.log (S : ℝ)) ≤ (Tsteps : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((R : ℝ) / (1104 * Real.log (S : ℝ)))
    change (R : ℝ) / (1104 * Real.log (S : ℝ)) < (Tsteps : ℝ) + 1 at hlt
    have hT1 : (1 : ℝ) ≤ (Tsteps : ℝ) := by exact_mod_cast hT_pos
    have hdiv2 : (R : ℝ) / (2208 * Real.log (S : ℝ)) =
        ((R : ℝ) / (1104 * Real.log (S : ℝ))) / 2 := by ring
    linarith
  have hprod : ((R : ℝ) / (2208 * Real.log (S : ℝ))) *
      (Real.sqrt (Real.log (S : ℝ)) * Mmin / 2) ≤ (D : ℝ) :=
    (mul_le_mul hT_ge_half hd_ge_half (by positivity) (by positivity)).trans hD_ge_Td
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg (Real.log (S : ℝ)))
  have hsimp : ((R : ℝ) / (2208 * Real.log (S : ℝ))) *
      (Real.sqrt (Real.log (S : ℝ)) * Mmin / 2) * Real.sqrt (Real.log (S : ℝ)) =
      (1 / 4416 : ℝ) * (R : ℝ) * Mmin := by
    have hlog_ne : Real.log (S : ℝ) ≠ 0 := by linarith
    calc ((R : ℝ) / (2208 * Real.log (S : ℝ))) *
          (Real.sqrt (Real.log (S : ℝ)) * Mmin / 2) * Real.sqrt (Real.log (S : ℝ))
        = (R : ℝ) * Mmin * (Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ))) /
            (4416 * Real.log (S : ℝ)) := by ring
      _ = (R : ℝ) * Mmin * Real.log (S : ℝ) / (4416 * Real.log (S : ℝ)) := by
            rw [Real.mul_self_sqrt (by linarith)]
      _ = (1 / 4416 : ℝ) * (R : ℝ) * Mmin := by field_simp [hlog_ne]
  rw [hsimp] at hmul
  have hRM_nn : 0 ≤ (R : ℝ) * Mmin := mul_nonneg hR_pos.le hMmin_nn
  linarith

/-- **Theorem 5.2 (full binary-encoded version, `thm:reslin-bound-bcn`)**:
Same size-depth tradeoff for `Res(⊕)` refutations of `bCliqueCNF G` via Lemma 2.5
(`ResLinRefutation.exists_bClique_to_block`). -/
theorem thm_reslin_bound_bcn {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {α β : ℝ} {R : ℕ} (hG : HasBoundedCommonNeighbors (G ⊓ completeKPartite k b) α β (R : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ : β < 1 / 300)
    (hRα : (R : ℝ) * (100 * (1 - α)) ≤ 1) (hR1 : 1 ≤ R)
    (π : ResLinRefutation (bCliqueCNF G)) :
    (1 / 5000 : ℝ) * (R : ℝ) * min (Real.sqrt (R : ℝ)) (1 / β) ≤
      (π.depth : ℝ) * Real.sqrt (Real.log (π.length : ℝ)) := by
  obtain ⟨πb, hlen, hdep⟩ := π.exists_bClique_to_block
  have hbd := thm_reslin_bound_bcn_block hG hα0 hα1 hβ0 hβ hRα hR1 πb
  rw [hdep] at hbd
  refine hbd.trans ?_
  have hpos : (0 : ℝ) < (πb.length : ℝ) := Nat.cast_pos.2 πb.length_pos
  have hle : (πb.length : ℝ) ≤ (π.length : ℝ) := by exact_mod_cast hlen
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log hpos hle))
    (Nat.cast_nonneg _)

end ReductionAndBCN

end Papers.arxiv_2605_10941
