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

public import Papers.arxiv_2605_10941.ResLinAlg
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StochasticDomination.Adapted
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 2): Simulator Success Probability and Assignment Extraction

This module proves **Lemma 5.10 (`lemma_pdtSuccessProb`)** and **Lemma 5.11
(`lemma_assignment_extraction`)** from Section 5.2 of *Average-Case Hardness of Binary-Encoded
Clique in Proof and Communication Complexity* (`sec-binCliqueResLin.tex:228-292`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10941

open scoped BigOperators

/-! ### Lemma 5.10 (`lemma:pdtSuccessProb`) -/

section PDTSuccessProb

/-- General Markov-step lower bound for `PMF.bind`: if every `a ∈ A` transitions into `B` with
probability at least `c`, then `(μ.bind f)(B) ≥ c * μ(A)`. -/
private theorem pmf_bind_toOuterMeasure_ge {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (A : Set α) (B : Set β) {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ a ∈ μ.support, a ∈ A → c ≤ ((f a).toOuterMeasure B).toReal) :
    c * (μ.toOuterMeasure A).toReal ≤ ((μ.bind f).toOuterMeasure B).toReal := by
  have he : ENNReal.ofReal c * μ.toOuterMeasure A ≤ (μ.bind f).toOuterMeasure B := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    have hbind : (∑' b : β, B.indicator (fun b ↦ (μ.bind f) b) b) =
        ∑' a : α, μ a * (f a).toOuterMeasure B := by
      simp_rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
      have h1 : ∀ b : β, B.indicator (fun b ↦ ∑' a : α, μ a * f a b) b =
          ∑' a : α, μ a * B.indicator (fun b ↦ f a b) b := by
        intro b
        by_cases hb : b ∈ B <;> simp [Set.indicator, hb]
      simp_rw [h1]
      rw [tsum_comm]
      refine tsum_congr fun a ↦ ?_
      rw [ENNReal.tsum_mul_left]
    rw [hbind]
    refine tsum_le_tsum fun a ↦ ?_
    by_cases hsupp : a ∈ μ.support
    · by_cases ha : a ∈ A
      · simp only [Set.indicator, ha, ↓reduceIte]
        rw [mul_comm]
        have h1 := ENNReal.ofReal_le_ofReal (hstep a hsupp ha)
        rw [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h1
        exact mul_le_mul_of_nonneg_left h1 bot_le
      · simp [Set.indicator, ha]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [Set.indicator, hsupp]
  have hreal := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hreal
  exact hreal

/-- Elementary exponential bound: `exp(-2x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have hinv : 1 / (1 - x) ≤ Real.exp (2 * x) := by
    have h1 : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ h1x]
      nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (2 * x)])
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, ← one_div]
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [div_le_iff₀ hexp_pos]
  have h2 := (div_le_iff₀ h1x).1 hinv
  linarith

/-- Triangular sum upper bound: `2 * ∑ t ∈ range m, t ≤ m * m`. -/
private theorem two_mul_sum_range_le_sq (m : ℕ) :
    2 * ∑ t ∈ Finset.range m, t ≤ m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    nlinarith

/-- Lift a chosen `SimState.chosen` finset on `RemBlock M` to vertices of `G`. -/
@[expose] def chosenToVerts {k b : ℕ} {M : Finset (Fin k × (Fin b → Bool))}
    (C : Finset (RemBlock M × (Fin b → ZMod 2))) : Finset (Fin k × (Fin b → Bool)) :=
  C.image fun u ↦ (u.1.1, zMod2ToBool u.2)

theorem card_chosenToVerts_le {k b : ℕ} {M : Finset (Fin k × (Fin b → Bool))}
    (C : Finset (RemBlock M × (Fin b → ZMod 2))) :
    (chosenToVerts C).card ≤ C.card :=
  Finset.card_image_le

/-- A state `st` of Algorithm 3 is *clean* if `chosenToVerts st.chosen` is a block-clique in `G`. -/
@[expose] def IsCleanState {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    {M : Finset (Fin k × (Fin b → Bool))} {O : Type*}
    (st : SimState (RemBlock M) (Fin b) O) : Prop :=
  IsBlockClique G (chosenToVerts st.chosen)

/-- **Lemma 5.10 (`lemma:pdtSuccessProb`, `sec-binCliqueResLin.tex:228-258`)**:
Let `G` have `(α, β, R)`-bounded common neighborhoods with `0 < α ≤ 1`, `0 < β < 1/300`, and
`100 * R * (1 - α) ≤ 1`. Let `T` be a parity decision tree of depth at most `d` over `RemVar M`,
with `M.card + 8 * d ≤ R`. Then the probability that Algorithm 3 terminates at a leaf within
`4 * d` iterations in a clean state is at least
`(1 / 5) * exp(-32 * d * β - 64 * d^2 * (1 - α))`. -/
theorem lemma_pdtSuccessProb {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {α β : ℝ} {R : ℕ} (hG : HasBoundedCommonNeighbors G α β (R : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ : β < 1 / 300)
    (hRα : (R : ℝ) * (100 * (1 - α)) ≤ 1)
    {M : Finset (Fin k × (Fin b → Bool))} {O : Type*} {d : ℕ}
    (T : PDT (RemVar M) O) (hTd : T.depth ≤ d) (hdR : M.card + 8 * d ≤ R) :
    let A := remCommonNeighbors G M
    have hAne : ∀ i : RemBlock M, (A i).Nonempty := fun i ↦ by
      rw [← Finset.card_pos, card_remCommonNeighbors]
      have hgt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα (by omega : M.card ≤ R) i.2
      have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
      omega
    (1 / 5 : ℝ) * Real.exp (-32 * (d : ℝ) * β - 64 * (d : ℝ) ^ 2 * (1 - α)) ≤
      ((alg3Run A hAne T (4 * d)).toOuterMeasure
        {st | st.tree.depth = 0 ∧ IsCleanState G st}).toReal := by
  intro A hAne
  by_cases hd0 : d = 0
  · subst hd0
    have hleaf : T.depth = 0 := Nat.eq_zero_of_le_zero hTd
    have hprob1 : ((alg3Run A hAne T 0).toOuterMeasure
        {st | st.tree.depth = 0 ∧ IsCleanState G st}).toReal = 1 := by
      have hmem : SimState.init T ∈ {st : SimState (RemBlock M) (Fin b) O |
          st.tree.depth = 0 ∧ IsCleanState G st} := by
        refine ⟨hleaf, ?_⟩
        simp [IsCleanState, chosenToVerts, isBlockClique_empty]
      simp [PMF.toOuterMeasure_pure_apply, hmem]
    rw [show 4 * 0 = 0 from rfl, hprob1]
    norm_num
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  -- Part 1: Probability of staying clean through all `4 * d` steps.
  have hclean_step : ∀ (t : ℕ), t < 4 * d →
      ∀ st ∈ (alg3Run A hAne T t).support, IsCleanState G st →
        Real.exp (-8 * β - 8 * (t : ℝ) * (1 - α)) ≤
          ((alg3Step A hAne st).toOuterMeasure {st' | IsCleanState G st'}).toReal := by
    intro t ht st hsupp hclean
    have hinv := (lemma_simulation_properties A hAne T t hsupp).1
    have hcard_le : st.chosen.card ≤ 2 * t := (lemma_simulation_properties A hAne T t hsupp).2
    have hexp_le1 : Real.exp (-8 * β - 8 * (t : ℝ) * (1 - α)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have : (0 : ℝ) ≤ (t : ℝ) * (1 - α) := mul_nonneg (Nat.cast_nonneg t) (by linarith)
      linarith
    cases htr : st.tree with
    | leaf o =>
      have hmem : ({ st with tree := PDT.leaf o, advanced := true } :
          SimState (RemBlock M) (Fin b) O) ∈ {st' | IsCleanState G st'} := hclean
      rw [alg3Step_leaf A hAne htr, PMF.toOuterMeasure_pure_apply]
      simpa [hmem] using hexp_le1
    | node P' l r =>
      rw [alg3Step_node A hAne htr]
      by_cases hnz : ∃ p : RemVar M, (st.sub.substForm P').1 p ≠ 0
      · simp only [hnz, ↓reduceDIte]
        set p₀ := hnz.choose
        set i₀ := p₀.1
        set j₀ := p₀.2
        have hi₀ : i₀ ∈ st.sub.free := by
          by_contra hnot
          exact hnz.choose_spec (st.sub.substForm_support P' hnot)
        let Cverts := chosenToVerts st.chosen
        let S := M ∪ Cverts
        have hi₀_notS : i₀.1 ∉ blockOfSet S := by
          intro hiS
          rw [mem_blockOfSet_iff] at hiS
          obtain ⟨u, huS, hu1⟩ := hiS
          rcases Finset.mem_union.1 huS with huM | huC
          · exact i₀.2 (Finset.mem_image.2 ⟨u, huM, hu1⟩)
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 huC
            have hwi : w.1 = i₀ := Subtype.ext hu1
            exact (hinv.1 w hw).1 (hwi ▸ hi₀)
        have hScard : S.card ≤ M.card + 2 * t := by
          calc S.card ≤ M.card + Cverts.card := Finset.card_union_le _ _
            _ ≤ M.card + st.chosen.card := Nat.add_le_add_left (card_chosenToVerts_le _) _
            _ ≤ M.card + 2 * t := Nat.add_le_add_left hcard_le _
        have hSR : S.card ≤ R := by omega
        let NB_S : Finset (Fin b → ZMod 2) := (commonNeighborhood G S i₀.1).image boolToZMod2
        have hNB_sub : NB_S ⊆ A i₀ := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨u, hu, rfl⟩ := hy
          rw [mem_remCommonNeighbors_iff, zMod2ToBool_boolToZMod2]
          exact commonNeighborhood_anti G Finset.subset_union_left i₀.1 hu
        have hNB_card : NB_S.card = (commonNeighborhood G S i₀.1).card :=
          Finset.card_image_of_injective _ boolToZMod2_injective
        let goodY := (A i₀).filter fun y ↦ y ∈ NB_S ∧ (flipBit y j₀ ∉ A i₀ ∨ flipBit y j₀ ∈ NB_S)
        have hgood_clean : ∀ y ∈ goodY,
            ((if flipBit y j₀ ∈ A i₀ then
              uniformBitPMF.map fun bit ↦
                (⟨if bit = 0 then l else r,
                  st.sub.fixBlock i₀ hi₀ j₀
                    (bit + (st.sub.substForm P').2 +
                      ∑ a ∈ Finset.univ.erase j₀, (st.sub.substForm P').1 (i₀, a) * y a) y
                    (fun q ↦ if q.1 ∈ st.sub.free.erase i₀ then (st.sub.substForm P').1 q else 0)
                    (fun _ hq ↦ by simp [hq]),
                  insert (i₀, y) (insert (i₀, flipBit y j₀) st.chosen), true⟩ :
                  SimState (RemBlock M) (Fin b) O)
            else
              PMF.pure (⟨.node P' l r,
                st.sub.fixBlock i₀ hi₀ j₀ (y j₀) y (fun _ ↦ 0) (fun _ _ ↦ rfl),
                insert (i₀, y) st.chosen, false⟩ : SimState (RemBlock M) (Fin b) O)).toOuterMeasure
              {st' | IsCleanState G st'}).toReal = 1 := by
          intro y hy
          rcases (Finset.mem_filter.1 hy).2 with ⟨hyNB, hflNB⟩
          have hy_adj : ∀ w ∈ Cverts, G.Adj w (i₀.1, zMod2ToBool y) := by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hyNB
            rw [zMod2ToBool_boolToZMod2]
            intro w hw
            exact (mem_commonNeighborhood.1 hu) w (Finset.mem_union_right _ hw)
          by_cases hfl : flipBit y j₀ ∈ A i₀
          · simp only [hfl, ↓reduceIte]
            have hfl_mem : flipBit y j₀ ∈ NB_S := hflNB.resolve_left (not_not.2 hfl)
            have hfl_adj : ∀ w ∈ Cverts, G.Adj w (i₀.1, zMod2ToBool (flipBit y j₀)) := by
              obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 hfl_mem
              rw [← heq, zMod2ToBool_boolToZMod2]
              intro w hw
              exact (mem_commonNeighborhood.1 hu) w (Finset.mem_union_right _ hw)
            have hcl : IsBlockClique G
                (chosenToVerts (insert (i₀, y) (insert (i₀, flipBit y j₀) st.chosen))) := by
              intro u hu v hv huv
              simp only [chosenToVerts, Finset.image_insert, Finset.mem_insert] at hu hv
              rcases hu with rfl | rfl | hu' <;> rcases hv with rfl | rfl | hv'
              · exact absurd rfl huv
              · exact absurd rfl huv
              · exact (G.adj_comm _ _).1 (hy_adj v hv')
              · exact absurd rfl huv
              · exact absurd rfl huv
              · exact (G.adj_comm _ _).1 (hfl_adj v hv')
              · exact hy_adj u hu'
              · exact hfl_adj u hu'
              · exact hclean u hu' v hv' huv
            rw [PMF.toOuterMeasure_map_apply]
            have h1 : (uniformBitPMF.toOuterMeasure Set.univ).toReal = 1 := by
              simp only [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe,
                ENNReal.toReal_one]
            rw [← h1]
            exact congrArg ENNReal.toReal (congrArg uniformBitPMF.toOuterMeasure
              (Set.eq_univ_of_forall fun _ ↦ hcl))
          · simp only [hfl, ↓reduceIte]
            have hcl : IsBlockClique G (chosenToVerts (insert (i₀, y) st.chosen)) := by
              intro u hu v hv huv
              simp only [chosenToVerts, Finset.image_insert, Finset.mem_insert] at hu hv
              rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
              · exact absurd rfl huv
              · exact (G.adj_comm _ _).1 (hy_adj v hv')
              · exact hy_adj u hu'
              · exact hclean u hu' v hv' huv
            have hmem : (⟨.node P' l r,
                st.sub.fixBlock i₀ hi₀ j₀ (y j₀) y (fun _ ↦ 0) (fun _ _ ↦ rfl),
                insert (i₀, y) st.chosen, false⟩ : SimState (RemBlock M) (Fin b) O) ∈
                {st' | IsCleanState G st'} := hcl
            simp [PMF.toOuterMeasure_pure_apply, hmem]
        have hgood_card : 2 * NB_S.card ≤ goodY.card + (A i₀).card := by
          let bad1 := A i₀ \ NB_S
          let bad2 := (A i₀).filter fun y ↦ flipBit y j₀ ∈ A i₀ ∧ flipBit y j₀ ∉ NB_S
          have hbad2_le : bad2.card ≤ bad1.card := by
            refine Finset.card_le_card_of_injOn (fun y ↦ flipBit y j₀) ?_ ?_
            · intro y hy
              rcases (Finset.mem_filter.1 hy).2 with ⟨h1, h2⟩
              exact Finset.mem_sdiff.2 ⟨h1, h2⟩
            · intro y₁ _ y₂ _ h; exact (flipBit_bijective j₀).1 h
          have hcover : A i₀ ⊆ goodY ∪ (bad1 ∪ bad2) := by
            intro y hy
            by_cases h1 : y ∈ NB_S
            · by_cases h2 : flipBit y j₀ ∉ A i₀ ∨ flipBit y j₀ ∈ NB_S
              · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, h1, h2⟩)
              · push Not at h2
                exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨hy, h2.1, h2.2⟩))
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hy, h1⟩))
          have hcardA : (A i₀).card ≤ goodY.card + bad1.card + bad2.card := by
            calc (A i₀).card ≤ (goodY ∪ (bad1 ∪ bad2)).card := Finset.card_le_card hcover
              _ ≤ goodY.card + (bad1 ∪ bad2).card := Finset.card_union_le _ _
              _ ≤ goodY.card + (bad1.card + bad2.card) :=
                Nat.add_le_add_left (Finset.card_union_le _ _) _
              _ = goodY.card + bad1.card + bad2.card := by omega
          have hbad1_eq : bad1.card + NB_S.card = (A i₀).card :=
            Finset.card_sdiff_add_card_eq_card hNB_sub
          omega
        have hA_pos : (0 : ℝ) < ((A i₀).card : ℝ) :=
          Nat.cast_pos.2 (Finset.Nonempty.card_pos (hAne i₀))
        have hNB_ge := hG.card_ge (by exact_mod_cast hSR) hi₀_notS
        have hA_le := hG.card_le (by exact_mod_cast (by omega : M.card ≤ R)) i₀.2
        have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
        have hαS_ge : α ^ (M.card + 2 * t) ≤ α ^ S.card :=
          pow_le_pow_of_le_one hα0.le hα1 hScard
        have hratio_ge : (1 - 2 * β) * α ^ (2 * t) ≤ (NB_S.card : ℝ) / ((A i₀).card : ℝ) := by
          rw [hNB_card, card_remCommonNeighbors, le_div_iff₀ (by rwa [← card_remCommonNeighbors])]
          have h1 : (1 - 2 * β) * (1 + β) ≤ 1 - β := by nlinarith
          have h2 : (1 - 2 * β) * α ^ (2 * t) * ((1 + β) * (α ^ M.card * (2 ^ b : ℝ))) ≤
              (1 - β) * (α ^ S.card * (2 ^ b : ℝ)) := by
            calc (1 - 2 * β) * α ^ (2 * t) * ((1 + β) * (α ^ M.card * (2 ^ b : ℝ)))
                = ((1 - 2 * β) * (1 + β)) * (α ^ (M.card + 2 * t) * (2 ^ b : ℝ)) := by
                  rw [pow_add]; ring
              _ ≤ (1 - β) * (α ^ S.card * (2 ^ b : ℝ)) := by
                  have hβ1 : 0 ≤ 1 - β := by linarith
                  have hp : α ^ (M.card + 2 * t) * (2 ^ b : ℝ) ≤ α ^ S.card * (2 ^ b : ℝ) :=
                    mul_le_mul_of_nonneg_right hαS_ge h2b_pos.le
                  nlinarith [mul_pos (pow_pos hα0 (M.card + 2 * t)) h2b_pos]
          have h3 : 0 ≤ (1 - 2 * β) * α ^ (2 * t) :=
            mul_nonneg (by linarith) (pow_nonneg hα0.le _)
          exact (mul_le_mul_of_nonneg_left hA_le h3).trans (h2.trans hNB_ge)
        have hgood_ratio : 2 * ((1 - 2 * β) * α ^ (2 * t)) - 1 ≤
            (goodY.card : ℝ) / ((A i₀).card : ℝ) := by
          have hgc : 2 * (NB_S.card : ℝ) - ((A i₀).card : ℝ) ≤ (goodY.card : ℝ) := by
            have : (2 * NB_S.card : ℝ) ≤ (goodY.card : ℝ) + ((A i₀).card : ℝ) := by
              exact_mod_cast hgood_card
            linarith
          have hdiv : 2 * ((NB_S.card : ℝ) / ((A i₀).card : ℝ)) - 1 ≤
              (goodY.card : ℝ) / ((A i₀).card : ℝ) := by
            rw [le_div_iff₀ hA_pos]
            have hmul : (2 * ((NB_S.card : ℝ) / ((A i₀).card : ℝ)) - 1) * ((A i₀).card : ℝ) =
                2 * (NB_S.card : ℝ) - ((A i₀).card : ℝ) := by
              field_simp [hA_pos.ne']
            linarith
          linarith
        have hbern : 1 - 2 * (t : ℝ) * (1 - α) ≤ α ^ (2 * t) := by
          have hb := bernoulli_one_sub_le_pow (a := 1 - α) (by linarith) (2 * t)
          have heq : 1 - (1 - α) = α := by ring
          rw [heq] at hb
          push_cast at hb
          linarith
        set x : ℝ := 4 * β + 4 * (t : ℝ) * (1 - α)
        have hx0 : 0 ≤ x := by
          have : 0 ≤ (t : ℝ) * (1 - α) := mul_nonneg (Nat.cast_nonneg t) (by linarith)
          linarith
        have hx1 : x ≤ 1 / 2 := by
          have htR : (2 * t : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ R)
          have h2t : 4 * (t : ℝ) * (1 - α) ≤ 2 / 100 := by nlinarith
          linarith
        have h1sub : 1 - x ≤ 2 * ((1 - 2 * β) * α ^ (2 * t)) - 1 := by
          have hβ_nn : 0 ≤ 1 - 2 * β := by linarith
          have hprod : (1 - 2 * β) * (1 - 2 * (t : ℝ) * (1 - α)) ≤ (1 - 2 * β) * α ^ (2 * t) :=
            mul_le_mul_of_nonneg_left hbern hβ_nn
          have hcross : 0 ≤ 2 * β * (2 * (t : ℝ) * (1 - α)) := by
            have : 0 ≤ (t : ℝ) * (1 - α) := mul_nonneg (Nat.cast_nonneg t) (by linarith)
            nlinarith
          nlinarith
        have hexp : Real.exp (-8 * β - 8 * (t : ℝ) * (1 - α)) ≤ 1 - x := by
          have heq : -8 * β - 8 * (t : ℝ) * (1 - α) = -2 * x := by simp [x]; ring
          rw [heq]
          exact exp_neg_two_mul_le_one_sub hx0 hx1
        refine hexp.trans (h1sub.trans (hgood_ratio.trans ?_))
        have hfilt : ((A i₀).filter (· ∈ (goodY : Set (Fin b → ZMod 2)))) = goodY := by
          ext y; simp [goodY]
        calc (goodY.card : ℝ) / ((A i₀).card : ℝ)
            = (1 : ℝ) * ((Cslib.Probability.PMF.uniformOfFinset (A i₀) (hAne i₀)).toOuterMeasure
                (goodY : Set _)).toReal := by
              rw [one_mul, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal, hfilt]
          _ ≤ _ := pmf_bind_toOuterMeasure_ge _ _ _ _ zero_le_one fun y _ hy ↦ by
              rw [hgood_clean y hy]
      · simp only [hnz, ↓reduceDIte]
        have hmem : (⟨if (st.sub.substForm P').2 = 0 then l else r, st.sub, st.chosen, true⟩ :
            SimState (RemBlock M) (Fin b) O) ∈ {st' | IsCleanState G st'} := hclean
        rw [PMF.toOuterMeasure_pure_apply]
        simpa [hmem] using hexp_le1
  have hclean_n : ∀ n ≤ 4 * d,
      Real.exp (∑ t ∈ Finset.range n, (-8 * β - 8 * (t : ℝ) * (1 - α))) ≤
        ((alg3Run A hAne T n).toOuterMeasure {st | IsCleanState G st}).toReal := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : SimState.init T ∈ {st : SimState (RemBlock M) (Fin b) O | IsCleanState G st} := by
        simp [IsCleanState, chosenToVerts, isBlockClique_empty]
      simp [PMF.toOuterMeasure_pure_apply, h0]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, Real.exp_add, mul_comm]
      have h1 := pmf_bind_toOuterMeasure_ge (alg3Run A hAne T n) (alg3Step A hAne)
        {st | IsCleanState G st} {st' | IsCleanState G st'} (Real.exp_pos _).le
        (hclean_step n (by omega))
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le).trans h1
  have hclean_4d : Real.exp (-32 * (d : ℝ) * β - 64 * (d : ℝ) ^ 2 * (1 - α)) ≤
      ((alg3Run A hAne T (4 * d)).toOuterMeasure {st | IsCleanState G st}).toReal := by
    refine (Real.exp_le_exp.2 ?_).trans (hclean_n (4 * d) le_rfl)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_t : ∑ t ∈ Finset.range (4 * d), 8 * (t : ℝ) * (1 - α) ≤
        64 * (d : ℝ) ^ 2 * (1 - α) := by
      have htri : (2 : ℝ) * ∑ t ∈ Finset.range (4 * d), (t : ℝ) ≤ (4 * d : ℝ) * (4 * d : ℝ) := by
        have hnat := two_mul_sum_range_le_sq (4 * d)
        have hcast : ((2 * ∑ t ∈ Finset.range (4 * d), t : ℕ) : ℝ) ≤
            (((4 * d) * (4 * d) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      have hle : ∑ t ∈ Finset.range (4 * d), (t : ℝ) ≤ 8 * (d : ℝ) ^ 2 := by nlinarith
      have hfac : ∑ t ∈ Finset.range (4 * d), 8 * (t : ℝ) * (1 - α) =
          8 * (1 - α) * ∑ t ∈ Finset.range (4 * d), (t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hfac]
      have h1α : 0 ≤ 8 * (1 - α) := by linarith
      have h2 := mul_le_mul_of_nonneg_left hle h1α
      linarith
    push_cast
    linarith
  -- Part 2: Probability of NOT reaching a leaf within `4 * d` steps is at most `exp(-d / 2)`.
  let seqStep : ∀ t : ℕ, (Fin t → SimState (RemBlock M) (Fin b) O) →
      PMF (SimState (RemBlock M) (Fin b) O)
    | 0, _ => alg3Step A hAne (SimState.init T)
    | t + 1, h => alg3Step A hAne (h ⟨t, Nat.lt_succ_self t⟩)
  have hseq_last : ∀ n : ℕ,
      (Cslib.Probability.PMF.seqProcess seqStep (n + 1)).map
        (fun h ↦ h ⟨n, Nat.lt_succ_self n⟩) = alg3Run A hAne T (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [Cslib.Probability.PMF.seqProcess, alg3Run_succ, alg3Run_zero, PMF.pure_bind,
        seqStep]
      rw [PMF.map_comp]
      have hid : ((fun h : Fin 1 → SimState (RemBlock M) (Fin b) O ↦ h ⟨0, Nat.zero_lt_one⟩) ∘
          fun a ↦ Fin.snoc Fin.elim0 a) = id := by
        funext a; simp [Fin.snoc]
      rw [hid, PMF.map_id]
    | succ n ih =>
      rw [Cslib.Probability.PMF.seqProcess, alg3Run_succ, ← ih]
      simp only [PMF.bind_map, PMF.map_bind, seqStep]
      congr 1; funext h
      rw [PMF.map_comp]
      have hid : ((fun h' : Fin (n + 2) → SimState (RemBlock M) (Fin b) O ↦
          h' ⟨n + 1, Nat.lt_succ_self _⟩) ∘ fun a ↦ Fin.snoc h a) = id := by
        funext a; simp [Fin.snoc]
      rw [hid, PMF.map_id]
      rfl
  have hadv_prob : ∀ st : SimState (RemBlock M) (Fin b) O,
      (1 / 2 : ℝ) ≤ ((alg3Step A hAne st).toOuterMeasure {st' | st'.advanced = true}).toReal := by
    intro st
    cases htr : st.tree with
    | leaf o =>
      have hmem : ({ st with tree := PDT.leaf o, advanced := true } :
          SimState (RemBlock M) (Fin b) O) ∈ {st' | st'.advanced = true} := rfl
      rw [alg3Step_leaf A hAne htr, PMF.toOuterMeasure_pure_apply]
      simp [hmem]; norm_num
    | node P' l r =>
      rw [alg3Step_node A hAne htr]
      by_cases hnz : ∃ p : RemVar M, (st.sub.substForm P').1 p ≠ 0
      · simp only [hnz, ↓reduceDIte]
        set p₀ := hnz.choose
        set i₀ := p₀.1
        set j₀ := p₀.2
        let pairedY := (A i₀).filter fun y ↦ flipBit y j₀ ∈ A i₀
        have hpaired_ge : (1 / 2 : ℝ) ≤ (pairedY.card : ℝ) / ((A i₀).card : ℝ) := by
          have hgt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα
            (by omega : M.card ≤ R) i₀.2
          rw [← card_remCommonNeighbors] at hgt
          have hunpaired_le : ((A i₀).filter fun y ↦ flipBit y j₀ ∉ A i₀).card ≤
              2 ^ b - (A i₀).card := by
            have hcard_univ : (Finset.univ : Finset (Fin b → ZMod 2)).card = 2 ^ b := by
              simp [Fintype.card_pi, ZMod.card]
            have hle_comp : ((A i₀).filter fun y ↦ flipBit y j₀ ∉ A i₀).card ≤
                (Finset.univ \ A i₀).card := by
              refine Finset.card_le_card_of_injOn (fun y ↦ flipBit y j₀) ?_ ?_
              · intro y hy
                exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩
              · intro y₁ _ y₂ _ h; exact (flipBit_bijective j₀).1 h
            have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A i₀))
            omega
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := A i₀) (p := fun y ↦ flipBit y j₀ ∈ A i₀)
          have h2p : (A i₀).card ≤ 2 * pairedY.card := by
            dsimp only [A, pairedY] at hgt hunpaired_le hsplit ⊢
            omega
          have hA_pos : (0 : ℝ) < ((A i₀).card : ℝ) :=
            Nat.cast_pos.2 (Finset.Nonempty.card_pos (hAne i₀))
          rw [le_div_iff₀ hA_pos]
          have h2p_r : ((A i₀).card : ℝ) ≤ 2 * (pairedY.card : ℝ) := by exact_mod_cast h2p
          linarith
        refine hpaired_ge.trans ?_
        calc (pairedY.card : ℝ) / ((A i₀).card : ℝ)
            = (1 : ℝ) * ((Cslib.Probability.PMF.uniformOfFinset (A i₀) (hAne i₀)).toOuterMeasure
                (pairedY : Set _)).toReal := by
              rw [one_mul, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
              have hfilt : ((A i₀).filter (· ∈ (pairedY : Set (Fin b → ZMod 2)))) = pairedY := by
                ext y; simp [pairedY]
              rw [hfilt]
          _ ≤ _ := pmf_bind_toOuterMeasure_ge _ _ _ _ zero_le_one fun y _ hy ↦ by
              split_ifs with hfl
              · rw [PMF.toOuterMeasure_map_apply]
                have h1 : (uniformBitPMF.toOuterMeasure Set.univ).toReal = 1 := by
                  simp only [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe,
                    ENNReal.toReal_one]
                rw [← h1]
                refine le_of_eq (congrArg ENNReal.toReal
                  (congrArg uniformBitPMF.toOuterMeasure (Set.eq_univ_of_forall fun _ ↦ ?_)).symm)
                rfl
              · exact absurd (Finset.mem_filter.1 hy).2 hfl
      · simp only [hnz, ↓reduceDIte]
        have hmem : (⟨if (st.sub.substForm P').2 = 0 then l else r, st.sub, st.chosen, true⟩ :
            SimState (RemBlock M) (Fin b) O) ∈ {st' | st'.advanced = true} := rfl
        rw [PMF.toOuterMeasure_pure_apply]
        simp [hmem]; norm_num
  have hnotleaf_le :
      ((alg3Run A hAne T (4 * d)).toOuterMeasure {st | st.tree.depth ≠ 0}).toReal ≤
        Real.exp (-(d : ℝ) / 2) := by
    let Eadv : ∀ t : ℕ, (Fin t → SimState (RemBlock M) (Fin b) O) →
        Set (SimState (RemBlock M) (Fin b) O) := fun _ _ ↦ {st' | st'.advanced = true}
    have htail := Cslib.Probability.PMF.seqCount_le_le seqStep Eadv (fun _ ↦ (1 / 2 : ℝ)) (4 * d)
      (fun t _ h _ ↦ by
        cases t with
        | zero => exact hadv_prob (SimState.init T)
        | succ t => exact hadv_prob (h ⟨t, Nat.lt_succ_self t⟩))
      (ε := (d : ℝ)) (Nat.cast_nonneg d)
    have h4d_pos : 0 < 4 * d := by omega
    have h4d_eq : 4 * d = (4 * d - 1) + 1 := (Nat.sub_add_cancel h4d_pos).symm
    have hmap : ∀ (m : ℕ), 4 * d = m + 1 →
        (Cslib.Probability.PMF.seqProcess seqStep (m + 1)).map
          (fun h ↦ h ⟨m, Nat.lt_succ_self m⟩) = alg3Run A hAne T (m + 1) :=
      fun m _ ↦ hseq_last m
    have hdepth_drop : ∀ (st st' : SimState (RemBlock M) (Fin b) O),
        st' ∈ (alg3Step A hAne st).support →
        st'.tree.depth ≤ st.tree.depth ∧
        (st'.advanced = true → st.tree.depth ≠ 0 → st'.tree.depth + 1 ≤ st.tree.depth) := by
      intro st st' hst'
      cases htr : st.tree with
      | leaf o =>
        rw [alg3Step_leaf A hAne htr] at hst'
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hst'
        subst hst'; simp
      | node P' l r =>
        rw [alg3Step_node A hAne htr] at hst'
        by_cases hnz : ∃ p : RemVar M, (st.sub.substForm P').1 p ≠ 0
        · simp only [hnz, ↓reduceDIte, PMF.mem_support_bind_iff] at hst'
          obtain ⟨y, _, hy⟩ := hst'
          by_cases hfl : flipBit y hnz.choose.2 ∈ A hnz.choose.1
          · simp only [hfl, ↓reduceIte, PMF.mem_support_map_iff] at hy
            obtain ⟨b, _, rfl⟩ := hy
            by_cases hb : b = 0 <;> simp [hb] <;> omega
          · simp only [hfl, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy; simp
        · simp only [hnz, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hst'
          subst hst'
          by_cases hc : (st.sub.substForm P').2 = 0 <;> simp [hc] <;> omega
    have htraj_bound : ∀ (m : ℕ) (h : Fin m → SimState (RemBlock M) (Fin b) O),
        h ∈ (Cslib.Probability.PMF.seqProcess seqStep m).support →
        ∀ (hm : 0 < m), (h ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).tree.depth ≠ 0 →
          (h ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).tree.depth +
            Cslib.Probability.PMF.seqCount Eadv m h ≤ T.depth := by
      intro m
      induction m with
      | zero => intro _ _ hm; exact absurd hm (Nat.lt_irrefl 0)
      | succ m ih =>
        intro h hsupp _ hne0
        rw [Cslib.Probability.PMF.seqProcess, PMF.mem_support_bind_iff] at hsupp
        obtain ⟨h₀, hh₀, hmap_mem⟩ := hsupp
        rw [PMF.mem_support_map_iff] at hmap_mem
        obtain ⟨st_last, hstep_mem, hpure⟩ := hmap_mem
        subst hpure
        have hlast_eq : (Fin.snoc h₀ st_last : Fin (m + 1) → SimState (RemBlock M) (Fin b) O)
            ⟨m, Nat.lt_succ_self m⟩ = st_last := by simp [Fin.snoc]
        have hfin : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
            ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.add_sub_cancel m 1)
        rw [hfin, hlast_eq] at hne0 ⊢
        rw [Cslib.Probability.PMF.seqCount_snoc]
        cases m with
        | zero =>
          have hstep' : st_last ∈ (alg3Step A hAne (SimState.init T)).support := hstep_mem
          obtain ⟨hle, hdrop⟩ := hdepth_drop (SimState.init T) st_last hstep'
          have hT0 : T.depth ≠ 0 := by intro h0; rw [SimState.init_tree, h0] at hle; omega
          rw [Cslib.Probability.PMF.seqCount_zero, zero_add]
          by_cases hadv : st_last.advanced = true
          · have hmem : st_last ∈ Eadv 0 h₀ := hadv
            simp only [hmem, ↓reduceIte]
            have := hdrop hadv hT0; simpa using this
          · have hmem : st_last ∉ Eadv 0 h₀ := hadv
            simp only [hmem, ↓reduceIte]
            simpa using hle
        | succ m' =>
          obtain ⟨hle, hdrop⟩ := hdepth_drop (h₀ ⟨m', Nat.lt_succ_self m'⟩) st_last hstep_mem
          have hprev_ne0 : (h₀ ⟨m', Nat.lt_succ_self m'⟩).tree.depth ≠ 0 := by omega
          have hih := ih h₀ hh₀ (Nat.succ_pos m') hprev_ne0
          have hfin' :
              (⟨m' + 1 - 1, Nat.sub_lt (Nat.succ_pos m') Nat.one_pos⟩ : Fin (m' + 1)) =
                ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext (Nat.add_sub_cancel m' 1)
          rw [hfin'] at hih
          by_cases hadv : st_last.advanced = true
          · have hmem : st_last ∈ Eadv (m' + 1) h₀ := hadv
            simp only [hmem, ↓reduceIte]
            have := hdrop hadv hprev_ne0; omega
          · have hmem : st_last ∉ Eadv (m' + 1) h₀ := hadv
            simp only [hmem, ↓reduceIte]; omega
    have hsub_meas :
        (alg3Run A hAne T (4 * d)).toOuterMeasure {st | st.tree.depth ≠ 0} ≤
        (Cslib.Probability.PMF.seqProcess seqStep (4 * d)).toOuterMeasure
          {h | (Cslib.Probability.PMF.seqCount Eadv (4 * d) h : ℝ) ≤
            (∑ _t ∈ Finset.range (4 * d), (1 / 2 : ℝ)) - (d : ℝ)} := by
      generalize hm : 4 * d - 1 = m at h4d_eq
      rw [h4d_eq] at h4d_pos ⊢
      rw [← hmap m h4d_eq, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
        PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun h ↦ ?_
      by_cases hsupp : h ∈ (Cslib.Probability.PMF.seqProcess seqStep (m + 1)).support
      · by_cases hmem : h ∈ (fun h : Fin (m + 1) → SimState (RemBlock M) (Fin b) O ↦
            h ⟨m, Nat.lt_succ_self m⟩) ⁻¹' {st | st.tree.depth ≠ 0}
        · have hne0 : (h ⟨m, Nat.lt_succ_self m⟩).tree.depth ≠ 0 := hmem
          have hcnt := htraj_bound (m + 1) h hsupp (Nat.succ_pos m) (by simpa using hne0)
          have hcnt_r : (Cslib.Probability.PMF.seqCount Eadv (m + 1) h : ℝ) ≤
              (∑ _t ∈ Finset.range (m + 1), (1 / 2 : ℝ)) - (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hm4d : ((m + 1 : ℕ) : ℝ) = (4 * d : ℝ) := by exact_mod_cast h4d_eq.symm
            have hle : (Cslib.Probability.PMF.seqCount Eadv (m + 1) h : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast (by omega : Cslib.Probability.PMF.seqCount Eadv (m + 1) h ≤ d)
            rw [hm4d]; linarith
          have hmem2 : h ∈ {h | (Cslib.Probability.PMF.seqCount Eadv (m + 1) h : ℝ) ≤
              (∑ _t ∈ Finset.range (m + 1), (1 / 2 : ℝ)) - (d : ℝ)} := hcnt_r
          simp only [Set.indicator, hmem, hmem2, ↓reduceIte, le_rfl]
        · simp only [Set.indicator, hmem, ↓reduceIte]; exact bot_le
      · rw [PMF.mem_support_iff, not_not] at hsupp
        simp [Set.indicator, hsupp]
    have h1 := (ENNReal.toReal_mono
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub_meas).trans htail
    refine h1.trans_eq ?_
    congr 1
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd0
    push_cast
    field_simp [hd_ne]
    ring
  -- Part 3: Combine `hclean_4d` and `hnotleaf_le` via union bound.
  have hunion :
      ((alg3Run A hAne T (4 * d)).toOuterMeasure {st | IsCleanState G st}).toReal -
        ((alg3Run A hAne T (4 * d)).toOuterMeasure {st | st.tree.depth ≠ 0}).toReal ≤
      ((alg3Run A hAne T (4 * d)).toOuterMeasure
        {st | st.tree.depth = 0 ∧ IsCleanState G st}).toReal := by
    have hmu : (alg3Run A hAne T (4 * d)).toOuterMeasure {st | IsCleanState G st} ≤
        (alg3Run A hAne T (4 * d)).toOuterMeasure {st | st.tree.depth = 0 ∧ IsCleanState G st} +
        (alg3Run A hAne T (4 * d)).toOuterMeasure {st | st.tree.depth ≠ 0} := by
      simp only [PMF.toOuterMeasure_apply, ← tsum_add]
      refine tsum_le_tsum fun st ↦ ?_
      by_cases hcl : IsCleanState G st <;> by_cases h0 : st.tree.depth = 0 <;>
        simp [Set.indicator, hcl, h0]
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hmu
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hreal
    linarith
  set E : ℝ := 32 * (d : ℝ) * β + 64 * (d : ℝ) ^ 2 * (1 - α)
  have hE_lt : E < (1 / 5 : ℝ) * (d : ℝ) := by
    have h8dR : (8 * d : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 8 * d ≤ R)
    have hdα : (d : ℝ) * (1 - α) ≤ 1 / 800 := by nlinarith
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have h1 : 32 * (d : ℝ) * β < (32 / 300 : ℝ) * (d : ℝ) := by nlinarith
    have h2 : 64 * (d : ℝ) ^ 2 * (1 - α) ≤ (64 / 800 : ℝ) * (d : ℝ) := by
      have : 64 * (d : ℝ) ^ 2 * (1 - α) = 64 * (d : ℝ) * ((d : ℝ) * (1 - α)) := by ring
      rw [this]; nlinarith
    dsimp only [E]
    linarith
  have hratio : Real.exp (-(d : ℝ) / 2) ≤ (4 / 5 : ℝ) * Real.exp (-E) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hexp_split : Real.exp (-(d : ℝ) / 2) = Real.exp (-E) * Real.exp (E - (d : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hle1 : Real.exp (E - (d : ℝ) / 2) ≤ Real.exp (-(3 / 10 : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    have hle2 : Real.exp (-(3 / 10 : ℝ)) ≤ 4 / 5 := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      have := Real.add_one_le_exp (3 / 10 : ℝ)
      linarith
    nlinarith [Real.exp_pos (-E)]
  have hnegE : -32 * (d : ℝ) * β - 64 * (d : ℝ) ^ 2 * (1 - α) = -E := by simp [E]; ring
  rw [hnegE] at hclean_4d ⊢
  linarith

end PDTSuccessProb

/-! ### Lemma 5.11 (`lemma:assignment-extraction`) -/

section AssignmentExtraction

/-- Pigeonhole on `b`-bit vectors: if `S : Finset (Fin b → ZMod 2)` has `2 * S.card > 2 ^ b`,
then for any coordinate `j : Fin b`, there exists `y ∈ S` such that `flipBit y j ∈ S`. -/
private theorem exists_flipBit_pair_mem {b : ℕ} {S : Finset (Fin b → ZMod 2)}
    (hS : 2 ^ b < 2 * S.card) (j : Fin b) :
    ∃ y ∈ S, flipBit y j ∈ S := by
  by_contra hno
  push Not at hno
  have hdisj : Disjoint S (S.image fun y ↦ flipBit y j) := by
    rw [Finset.disjoint_left]
    intro y hyS hyIm
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.1 hyIm
    exact hno w hwS (by simpa using hyS)
  have hcard_im : (S.image fun y ↦ flipBit y j).card = S.card :=
    Finset.card_image_of_injective S (flipBit_bijective j).1
  have hle : (S ∪ S.image fun y ↦ flipBit y j).card ≤
      (Finset.univ : Finset (Fin b → ZMod 2)).card :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcard_im, Finset.card_univ, Fintype.card_pi] at hle
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- **Lemma 5.11 (`lemma:assignment-extraction`, `sec-binCliqueResLin.tex:265-292`)**:
Given a clean state `st` from Algorithm 3 satisfying `SimInv (remCommonNeighbors G M) T st`,
and a linear system `Ψ` on `RemVar M` of rank `r` satisfied by `st.sub.eval z` for every `z`,
if `M.card + 2 * r ≤ R`, then there exist a vertex set `M'` disjoint from `M` (on blocks outside
`blockOfSet M`) and an affine lifting map `(cLift, aLift)` from `RemVar (M ∪ M') → ZMod 2` to
`RemVar M → ZMod 2` satisfying conditions (1)–(3) of Lemma 5.11. -/
theorem lemma_assignment_extraction {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {α β : ℝ} {R : ℕ} (hG : HasBoundedCommonNeighbors G α β (R : ℝ))
    (hα1 : α ≤ 1) (hβ : β < 1 / 300) (hRα : (R : ℝ) * (100 * (1 - α)) ≤ 1)
    {M : Finset (Fin k × (Fin b → Bool))} (hM : IsBlockClique G M)
    {O : Type*} {T : PDT (RemVar M) O} {st : SimState (RemBlock M) (Fin b) O}
    (hinv : SimInv (remCommonNeighbors G M) T st) (hclean : IsCleanState G st)
    (Ψ : LinearSystem (RemVar M)) (hΨ : ∀ z : RemVar M → ZMod 2, Ψ.Holds (st.sub.eval z))
    (hrR : M.card + 2 * Ψ.rank ≤ R) :
    ∃ (M' : Finset (Fin k × (Fin b → Bool)))
      (cLift : RemVar M → ZMod 2)
      (aLift : RemVar M → RemVar (M ∪ M') → ZMod 2),
      Disjoint (blockOfSet M') (blockOfSet M) ∧
      (blockOfSet M').card ≤ Ψ.rank ∧
      M'.card ≤ 2 * (blockOfSet M').card ∧
      IsBlockClique G (M ∪ M') ∧
      (∀ w : RemVar (M ∪ M') → ZMod 2,
        let lift : RemVar M → ZMod 2 := fun p ↦
          cLift p + ∑ q : RemVar (M ∪ M'), aLift p q * w q
        Ψ.Holds lift ∧
        (∀ (i : RemBlock (M ∪ M')) (a : Fin b),
          lift (⟨i.1, fun h ↦ i.2 (by
            simp only [blockOfSet_union, Finset.mem_union]; exact Or.inl h)⟩, a) =
            w (i, a)) ∧
        (∀ (i : RemBlock M), i.1 ∈ blockOfSet M' →
          (i.1, zMod2ToBool (fun a ↦ lift (i, a))) ∈ M')) := by
  classical
  let V := Ψ.formSpan
  let Cl : Finset (RemBlock M) := closureSubspace V
  have hdim_bound := lemma_safe_dimension_bound V
  let Mhat : Finset (Fin k × (Fin b → Bool)) :=
    chosenToVerts (st.chosen.filter fun u ↦ u.1 ∈ Cl \ st.sub.free)
  have hMhat_card : Mhat.card ≤ 2 * (Cl \ st.sub.free).card := by
    refine (card_chosenToVerts_le _).trans ?_
    have hsum : (st.chosen.filter fun u ↦ u.1 ∈ Cl \ st.sub.free).card =
        ∑ i ∈ Cl \ st.sub.free, (st.chosen.filter fun u ↦ u.1 = i).card := by
      have hbi : st.chosen.filter (fun u ↦ u.1 ∈ Cl \ st.sub.free) =
          (Cl \ st.sub.free).biUnion fun i ↦ st.chosen.filter fun u ↦ u.1 = i := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨u.1, h2, h1, rfl⟩, fun ⟨_, hi, h1, hEq⟩ ↦ ⟨h1, hEq ▸ hi⟩⟩
      rw [hbi, Finset.card_biUnion]
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro u _ h1 h2; exact hij (h1.symm.trans h2)
    rw [hsum]
    calc ∑ i ∈ Cl \ st.sub.free, (st.chosen.filter fun u ↦ u.1 = i).card
        ≤ ∑ _i ∈ Cl \ st.sub.free, 2 := Finset.sum_le_sum fun i _ ↦ hinv.2.2.2 i
      _ = 2 * (Cl \ st.sub.free).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hMhat_clique : IsBlockClique G (M ∪ Mhat) := by
    intro u hu v hv huv
    rcases Finset.mem_union.1 hu with huM | huC <;> rcases Finset.mem_union.1 hv with hvM | hvC
    · exact hM u huM v hvM huv
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hvC
      have hwA := (hinv.1 w (Finset.mem_filter.1 hw).1).2
      exact (mem_commonNeighborhood.1 (mem_remCommonNeighbors_iff.1 hwA)) u huM
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 huC
      have hwA := (hinv.1 w (Finset.mem_filter.1 hw).1).2
      exact (G.adj_comm _ _).1 ((mem_commonNeighborhood.1 (mem_remCommonNeighbors_iff.1 hwA)) v hvM)
    · exact hclean u
          (Finset.image_mono (f := fun u : RemBlock M × (Fin b → ZMod 2) ↦ (u.1.1, zMod2ToBool u.2))
            (Finset.filter_subset _ _) huC)
        v (Finset.image_mono (f := fun u : RemBlock M × (Fin b → ZMod 2) ↦ (u.1.1, zMod2ToBool u.2))
            (Finset.filter_subset _ _) hvC) huv
  have hgreedy1 : ∀ (Tset : Finset (RemBlock M)), Tset ⊆ Cl ∩ st.sub.free →
      ∃ f : RemBlock M → (Fin b → Bool),
        let picked : Finset (Fin k × (Fin b → Bool)) := Tset.image fun i ↦ (i.1, f i)
        IsBlockClique G ((M ∪ Mhat) ∪ picked) := by
    intro Tset
    induction Tset using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ _ ↦ false, by simpa using hMhat_clique⟩
    | insert i₀ T' hi₀ ih =>
      intro hsub
      obtain ⟨f', hf'⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      let picked' := T'.image fun i ↦ (i.1, f' i)
      let Sprev := (M ∪ Mhat) ∪ picked'
      have hi₀_mem : i₀ ∈ Cl ∩ st.sub.free := hsub (Finset.mem_insert_self _ _)
      have hi₀_notS : i₀.1 ∉ blockOfSet Sprev := by
        intro hiS
        obtain ⟨u, huS, hu1⟩ := Finset.mem_image.1 hiS
        rcases Finset.mem_union.1 huS with huMM | huP
        · rcases Finset.mem_union.1 huMM with huM | huC
          · exact i₀.2 (Finset.mem_image.2 ⟨u, huM, hu1⟩)
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 huC
            have hwf : w.1 ∈ Cl \ st.sub.free := (Finset.mem_filter.1 hw).2
            have heq : w.1 = i₀ := Subtype.ext hu1
            exact (Finset.mem_sdiff.1 hwf).2 (heq ▸ (Finset.mem_inter.1 hi₀_mem).2)
        · obtain ⟨j, hjT', rfl⟩ := Finset.mem_image.1 huP
          exact hi₀ ((Subtype.ext hu1 : j = i₀) ▸ hjT')
      have hSprev_card : Sprev.card ≤ R := by
        have hT'card : T'.card < (Cl ∩ st.sub.free).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.Subset.trans (Finset.subset_insert _ _) hsub, fun heq ↦
              hi₀ (heq ▸ hi₀_mem)⟩)
        have hpart : (Cl \ st.sub.free).card + (Cl ∩ st.sub.free).card = Cl.card := by
          rw [add_comm, Finset.card_inter_add_card_sdiff]
        have h1 : Sprev.card ≤ M.card + Mhat.card + picked'.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h2 : picked'.card ≤ T'.card := Finset.card_image_le
        have hCl_le : Cl.card ≤ Ψ.rank := by
          rw [LinearSystem.rank_eq_finrank]
          exact Nat.le_trans (Nat.le_add_right _ _) hdim_bound
        omega
      have hnb_pos : 0 < (commonNeighborhood G Sprev i₀.1).card := by
        have hgt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα hSprev_card hi₀_notS
        have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
        omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.1 hnb_pos
      refine ⟨Function.update f' i₀ u₀, ?_⟩
      have hpicked_eq : (insert i₀ T').image (fun i ↦ (i.1, Function.update f' i₀ u₀ i)) =
          insert (i₀.1, u₀) picked' := by
        ext v
        simp only [Finset.mem_image, Finset.mem_insert, picked']
        constructor
        · rintro ⟨i, rfl | hi', rfl⟩
          · left; simp
          · right
            have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi')
            exact ⟨i, hi', by simp [hne]⟩
        · rintro (rfl | ⟨i, hi', rfl⟩)
          · exact ⟨i₀, Or.inl rfl, by simp⟩
          · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi')
            exact ⟨i, Or.inr hi', by simp [hne]⟩
      dsimp only []
      rw [hpicked_eq]
      intro u hu v hv huv
      simp only [Finset.union_insert, Finset.mem_insert] at hu hv
      rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
      · exact absurd rfl huv
      · exact (G.adj_comm _ _).1 ((mem_commonNeighborhood.1 hu₀) v hv')
      · exact (mem_commonNeighborhood.1 hu₀) u hu'
      · exact hf' u hu' v hv' huv
  obtain ⟨fCl, hfCl⟩ := hgreedy1 (Cl ∩ st.sub.free) Finset.Subset.rfl
  let z₀ : RemVar M → ZMod 2 := fun p ↦
    if p.1 ∈ Cl ∩ st.sub.free then boolToZMod2 (fCl p.1) p.2 else 0
  let xCl : RemVar M → ZMod 2 := st.sub.eval z₀
  have hxCl_holds : Ψ.Holds xCl := hΨ z₀
  let M₁ : Finset (Fin k × (Fin b → Bool)) :=
    Cl.image fun i ↦ (i.1, zMod2ToBool (fun a ↦ xCl (i, a)))
  have hM₁_sub : M₁ ⊆ Mhat ∪ (Cl ∩ st.sub.free).image fun i ↦ (i.1, fCl i) := by
    intro v hv
    obtain ⟨i, hiCl, rfl⟩ := Finset.mem_image.1 hv
    by_cases hiF : i ∈ st.sub.free
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_inter.2 ⟨hiCl, hiF⟩, ?_⟩)
      congr 1
      have hev : (fun a ↦ xCl (i, a)) = boolToZMod2 (fCl i) := by
        funext a
        simp only [xCl]
        rw [st.sub.eval_free z₀ hiF]
        simp [z₀, hiCl, hiF]
      rw [hev, zMod2ToBool_boolToZMod2]
    · refine Finset.mem_union_left _ ?_
      have hch := hinv.2.1 z₀ i hiF
      exact Finset.mem_image.2 ⟨(i, fun a ↦ xCl (i, a)),
        Finset.mem_filter.2 ⟨hch, Finset.mem_sdiff.2 ⟨hiCl, hiF⟩⟩, rfl⟩
  have hM₁_clique : IsBlockClique G (M ∪ M₁) := by
    intro u hu v hv huv
    have hsub : M ∪ M₁ ⊆ (M ∪ Mhat) ∪ (Cl ∩ st.sub.free).image fun i ↦ (i.1, fCl i) := by
      intro w hw
      rcases Finset.mem_union.1 hw with hwM | hw1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwM)
      · rcases Finset.mem_union.1 (hM₁_sub hw1) with hwH | hwP
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwH)
        · exact Finset.mem_union_right _ hwP
    exact hfCl u (hsub hu) v (hsub hv) huv
  let Ψrem : LinearSystem (RemVar M) :=
    Ψ.map fun eq ↦ (zeroOutBlocks Cl eq.1, eq.2 + ∑ p : RemVar M,
      if p.1 ∈ Cl then eq.1 p * xCl p else 0)
  have hΨrem_span : Ψrem.formSpan = V.map (zeroOutBlocks (α := Fin b) Cl) :=
    LinearSystem.formSpan_map (zeroOutBlocks (α := Fin b) Cl) _ Ψ
  have hΨrem_holds_xCl : Ψrem.Holds xCl := by
    rw [LinearSystem.holds_iff]
    intro eq heq
    obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.1 heq
    have h0 := (LinearSystem.holds_iff Ψ xCl).1 hxCl_holds eq₀ heq₀
    rw [LinearForm.eval_eq_sum] at h0 ⊢
    have hsplit : (∑ p : RemVar M, zeroOutBlocks Cl eq₀.1 p * xCl p) +
        (∑ p : RemVar M, if p.1 ∈ Cl then eq₀.1 p * xCl p else 0) =
        ∑ p : RemVar M, eq₀.1 p * xCl p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 ∈ Cl <;> simp [zeroOutBlocks_apply, hp]
    have hself : ∀ w : ZMod 2, w + w = 0 := by decide
    set s := ∑ p : RemVar M, if p.1 ∈ Cl then eq₀.1 p * xCl p else 0
    calc ∑ p : RemVar M, zeroOutBlocks Cl eq₀.1 p * xCl p
        = (∑ p : RemVar M, zeroOutBlocks Cl eq₀.1 p * xCl p) + (s + s) := by
          rw [hself s, add_zero]
      _ = ((∑ p : RemVar M, zeroOutBlocks Cl eq₀.1 p * xCl p) + s) + s := by ring
      _ = eq₀.2 + s := by rw [hsplit, h0]
  have hΨrem_safe : IsSafeSubspace Ψrem.formSpan := by
    rw [hΨrem_span]
    exact isSafeSubspace_map_zeroOutBlocks_closureSubspace V
  obtain ⟨J, hJcard, hJinj, hJindep⟩ :=
    (lemma_safeSystem_charactarisation Ψrem.formSpan).1 hΨrem_safe
  have hJ_notCl : ∀ p ∈ J, p.1 ∉ Cl := by
    intro p hpJ hpCl
    have hcol0 : coeffCol Ψrem.formSpan p = 0 := by
      ext ⟨f, hf⟩
      rw [hΨrem_span] at hf
      obtain ⟨g, _, rfl⟩ := Submodule.mem_map.1 hf
      simp [coeffCol_apply, zeroOutBlocks_apply, hpCl]
    exact hJindep.ne_zero hpJ hcol0
  let B : Finset (RemBlock M) := J.image Prod.fst
  have hBcard : B.card = J.card := Finset.card_image_of_injOn hJinj
  have hClB_disj : Disjoint Cl B := by
    rw [Finset.disjoint_right]
    intro i hiB hiCl
    obtain ⟨p, hpJ, rfl⟩ := Finset.mem_image.1 hiB
    exact hJ_notCl p hpJ hiCl
  have hClB_le_r : Cl.card + B.card ≤ Ψ.rank := by
    rw [hBcard, hJcard, LinearSystem.rank_eq_finrank, hΨrem_span]
    exact hdim_bound
  have hgreedy2 : ∀ (J' : Finset (RemVar M)), J' ⊆ J →
      ∃ g : RemVar M → (Fin b → ZMod 2),
        let M₂ : Finset (Fin k × (Fin b → Bool)) :=
          J'.biUnion fun p ↦ {(p.1.1, zMod2ToBool (g p)), (p.1.1, zMod2ToBool (flipBit (g p) p.2))}
        IsBlockClique G ((M ∪ M₁) ∪ M₂) := by
    intro J'
    induction J' using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ _ ↦ 0, by simpa using hM₁_clique⟩
    | insert p₀ J₀ hp₀ ih =>
      intro hsub
      obtain ⟨g₀, hg₀⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      let M₂₀ := J₀.biUnion fun p ↦
        {(p.1.1, zMod2ToBool (g₀ p)), (p.1.1, zMod2ToBool (flipBit (g₀ p) p.2))}
      let Sprev := (M ∪ M₁) ∪ M₂₀
      have hp₀J : p₀ ∈ J := hsub (Finset.mem_insert_self _ _)
      have hp₀_notS : p₀.1.1 ∉ blockOfSet Sprev := by
        intro hiS
        obtain ⟨u, huS, hu1⟩ := Finset.mem_image.1 hiS
        rcases Finset.mem_union.1 huS with huMM₁ | hu2
        · rcases Finset.mem_union.1 huMM₁ with huM | hu1'
          · exact p₀.1.2 (Finset.mem_image.2 ⟨u, huM, hu1⟩)
          · obtain ⟨i, hiCl, rfl⟩ := Finset.mem_image.1 hu1'
            exact hJ_notCl p₀ hp₀J ((Subtype.ext hu1 : i = p₀.1) ▸ hiCl)
        · obtain ⟨p, hpJ₀, hup⟩ := Finset.mem_biUnion.1 hu2
          have hp1 : p.1 = p₀.1 := by
            rcases Finset.mem_insert.1 hup with rfl | hup2
            · exact Subtype.ext hu1
            · rw [Finset.mem_singleton] at hup2; subst hup2; exact Subtype.ext hu1
          have hpeq : p = p₀ := hJinj (hsub (Finset.mem_insert_of_mem hpJ₀)) hp₀J hp1
          exact hp₀ (hpeq ▸ hpJ₀)
      have hSprev_card : Sprev.card ≤ R := by
        have hJ₀_lt : J₀.card < J.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.Subset.trans (Finset.subset_insert _ _) hsub, fun heq ↦ hp₀ (heq ▸ hp₀J)⟩)
        have hM₁_card : M₁.card ≤ Cl.card := Finset.card_image_le
        have hM₂₀_card : M₂₀.card ≤ 2 * J₀.card := by
          calc M₂₀.card ≤ ∑ p ∈ J₀,
                ({(p.1.1, zMod2ToBool (g₀ p)), (p.1.1, zMod2ToBool (flipBit (g₀ p) p.2))} :
                  Finset _).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ J₀, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
            _ = 2 * J₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have h1 : Sprev.card ≤ M.card + M₁.card + M₂₀.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        omega
      have hgt := commonNeighborhood_card_gt_two_thirds hG hα1 hβ hRα hSprev_card hp₀_notS
      let NBz : Finset (Fin b → ZMod 2) := (commonNeighborhood G Sprev p₀.1.1).image boolToZMod2
      have hNBz_card : NBz.card = (commonNeighborhood G Sprev p₀.1.1).card :=
        Finset.card_image_of_injective _ boolToZMod2_injective
      have h2b_lt : 2 ^ b < 2 * NBz.card := by rw [hNBz_card]; omega
      obtain ⟨y₀, hy₀, hfl₀⟩ := exists_flipBit_pair_mem h2b_lt p₀.2
      refine ⟨Function.update g₀ p₀ y₀, ?_⟩
      have hM₂_eq : (insert p₀ J₀).biUnion (fun p ↦
          {(p.1.1, zMod2ToBool (Function.update g₀ p₀ y₀ p)),
           (p.1.1, zMod2ToBool (flipBit (Function.update g₀ p₀ y₀ p) p.2))}) =
          insert (p₀.1.1, zMod2ToBool y₀) (insert (p₀.1.1, zMod2ToBool (flipBit y₀ p₀.2)) M₂₀) := by
        rw [Finset.biUnion_insert]
        have hrest : J₀.biUnion (fun p ↦
            {(p.1.1, zMod2ToBool (Function.update g₀ p₀ y₀ p)),
             (p.1.1, zMod2ToBool (flipBit (Function.update g₀ p₀ y₀ p) p.2))}) = M₂₀ := by
          refine Finset.biUnion_congr rfl fun p hp ↦ ?_
          have hne : p ≠ p₀ := fun h ↦ hp₀ (h ▸ hp)
          simp [hne]
        rw [hrest]
        ext v; simp
      dsimp only []
      rw [hM₂_eq]
      have hy₀_adj : ∀ w ∈ Sprev, G.Adj w (p₀.1.1, zMod2ToBool y₀) := by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy₀
        rw [zMod2ToBool_boolToZMod2]
        exact mem_commonNeighborhood.1 hu
      have hfl₀_adj : ∀ w ∈ Sprev, G.Adj w (p₀.1.1, zMod2ToBool (flipBit y₀ p₀.2)) := by
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 hfl₀
        rw [← heq, zMod2ToBool_boolToZMod2]
        exact mem_commonNeighborhood.1 hu
      intro u hu v hv huv
      simp only [Finset.union_insert, Finset.mem_insert] at hu hv
      rcases hu with rfl | rfl | hu' <;> rcases hv with rfl | rfl | hv'
      · exact absurd rfl huv
      · exact absurd rfl huv
      · exact (G.adj_comm _ _).1 (hy₀_adj v hv')
      · exact absurd rfl huv
      · exact absurd rfl huv
      · exact (G.adj_comm _ _).1 (hfl₀_adj v hv')
      · exact hy₀_adj u hu'
      · exact hfl₀_adj u hu'
      · exact hg₀ u hu' v hv' huv
  obtain ⟨gJ, hgJ⟩ := hgreedy2 J Finset.Subset.rfl
  let M₂ : Finset (Fin k × (Fin b → Bool)) :=
    J.biUnion fun p ↦ {(p.1.1, zMod2ToBool (gJ p)), (p.1.1, zMod2ToBool (flipBit (gJ p) p.2))}
  let M' : Finset (Fin k × (Fin b → Bool)) := M₁ ∪ M₂
  have hblk_M' : blockOfSet M' = (Cl ∪ B).image Subtype.val := by
    ext i
    rw [mem_blockOfSet_iff, Finset.mem_image]
    simp only [M', M₁, M₂, B, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, ⟨j, hjCl, rfl⟩ | ⟨p, hpJ, hup⟩, rfl⟩
      · exact ⟨j, Or.inl hjCl, rfl⟩
      · rcases Finset.mem_insert.1 hup with rfl | hup2
        · exact ⟨p.1, Or.inr ⟨p, hpJ, rfl⟩, rfl⟩
        · rw [Finset.mem_singleton] at hup2; subst hup2
          exact ⟨p.1, Or.inr ⟨p, hpJ, rfl⟩, rfl⟩
    · rintro ⟨j, hjCl | ⟨p, hpJ, rfl⟩, rfl⟩
      · exact ⟨(j.1, zMod2ToBool (fun a ↦ xCl (j, a))), Or.inl ⟨j, hjCl, rfl⟩, rfl⟩
      · exact ⟨(p.1.1, zMod2ToBool (gJ p)), Or.inr ⟨p, hpJ, Finset.mem_insert_self _ _⟩, rfl⟩
  have hblk_disj : Disjoint (blockOfSet M') (blockOfSet M) := by
    rw [hblk_M', Finset.disjoint_left]
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
    exact j.2
  have hblk_card : (blockOfSet M').card = Cl.card + B.card := by
    rw [hblk_M', Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_union_of_disjoint hClB_disj]
  have hM'_card : M'.card ≤ 2 * (blockOfSet M').card := by
    have h1 : M₁.card ≤ Cl.card := Finset.card_image_le
    have h2 : M₂.card ≤ 2 * J.card := by
      calc M₂.card ≤ ∑ p ∈ J,
            ({(p.1.1, zMod2ToBool (gJ p)), (p.1.1, zMod2ToBool (flipBit (gJ p) p.2))} :
              Finset _).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ J, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ = 2 * J.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : M'.card ≤ M₁.card + M₂.card := Finset.card_union_le _ _
    rw [hblk_card, hBcard]; omega
  have hMM'_clique : IsBlockClique G (M ∪ M') := by
    simpa [M', Finset.union_assoc] using hgJ
  obtain ⟨cS, aS, _, hsolve⟩ :=
    exists_affine_solve_of_col_indep ⟨xCl, hΨrem_holds_xCl⟩
      (by rwa [LinearSystem.rank_eq_finrank]) hJindep
  have hB_unique : ∀ i ∈ B, ∃ j : Fin b, (i, j) ∈ J := by
    intro i hiB
    obtain ⟨p, hpJ, rfl⟩ := Finset.mem_image.1 hiB
    exact ⟨p.2, hpJ⟩
  let zConst : RemVar M → ZMod 2 := fun p ↦
    if p.1 ∈ Cl then xCl p
    else if hpB : p.1 ∈ B then gJ (p.1, (hB_unique p.1 hpB).choose) p.2
    else 0
  let embedRem : RemVar (M ∪ M') → RemVar M := fun q ↦
    (⟨q.1.1, fun h ↦ q.1.2 (by
      simp only [blockOfSet_union, Finset.mem_union]; exact Or.inl h)⟩, q.2)
  have hembed_notClB : ∀ q : RemVar (M ∪ M'), (embedRem q).1 ∉ Cl ∪ B := by
    intro q hmem
    apply q.1.2
    simp only [blockOfSet_union, Finset.mem_union]
    right
    change (embedRem q).1.1 ∈ blockOfSet M'
    rw [hblk_M']
    exact Finset.mem_image.2 ⟨(embedRem q).1, hmem, rfl⟩
  let cLift : RemVar M → ZMod 2 := fun p ↦
    if hpJ : p ∈ J then
      cS ⟨p, hpJ⟩ + ∑ r : RemVar M, aS ⟨p, hpJ⟩ r * zConst r
    else
      zConst p
  let aLift : RemVar M → RemVar (M ∪ M') → ZMod 2 := fun p q ↦
    if hpJ : p ∈ J then
      aS ⟨p, hpJ⟩ (embedRem q)
    else
      if embedRem q = p then 1 else 0
  refine ⟨M', cLift, aLift, hblk_disj, by omega, hM'_card, hMM'_clique, fun w ↦ ?_⟩
  let zW : RemVar M → ZMod 2 := fun p ↦
    if hpClB : p.1 ∈ Cl ∪ B then zConst p
    else w (⟨p.1.1, by
      simp only [blockOfSet_union, Finset.mem_union, not_or]
      refine ⟨p.1.2, ?_⟩
      rw [hblk_M', Finset.mem_image]
      rintro ⟨j, hj, hjeq⟩
      exact hpClB ((Subtype.ext hjeq : j = p.1) ▸ hj)⟩, p.2)
  let lift : RemVar M → ZMod 2 := fun p ↦ cLift p + ∑ q : RemVar (M ∪ M'), aLift p q * w q
  have hlift_eq : lift = fun p ↦
      if hpJ : p ∈ J then cS ⟨p, hpJ⟩ + ∑ r : RemVar M, aS ⟨p, hpJ⟩ r * zW r else zW p := by
    funext p
    have hembed_inj : Function.Injective embedRem := by
      intro q₁ q₂ h
      have h1 : q₁.1.1 = q₂.1.1 := congrArg (fun x : RemVar M ↦ x.1.1) h
      have h2 : q₁.2 = q₂.2 := congrArg (fun x : RemVar M ↦ x.2) h
      exact Prod.ext (Subtype.ext h1) h2
    by_cases hpJ : p ∈ J
    · simp only [lift, cLift, aLift, hpJ, ↓reduceDIte]
      rw [add_assoc]
      congr 1
      have hsum_split : ∑ r : RemVar M, aS ⟨p, hpJ⟩ r * zW r =
          (∑ r ∈ Finset.univ.filter (fun r : RemVar M ↦ r.1 ∈ Cl ∪ B),
            aS ⟨p, hpJ⟩ r * zConst r) +
          ∑ r ∈ Finset.univ.filter (fun r : RemVar M ↦ r.1 ∉ Cl ∪ B),
            aS ⟨p, hpJ⟩ r * zW r := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : RemVar M ↦ r.1 ∈ Cl ∪ B)]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : r.1 ∈ Cl ∪ B := (Finset.mem_filter.1 hr).2
        simp only [zW, hr1, ↓reduceDIte]
      have hconst_sum : ∑ r : RemVar M, aS ⟨p, hpJ⟩ r * zConst r =
          ∑ r ∈ Finset.univ.filter (fun r : RemVar M ↦ r.1 ∈ Cl ∪ B),
            aS ⟨p, hpJ⟩ r * zConst r := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro r _ hr
        have hr1 : r.1 ∉ Cl ∪ B := by simpa using hr
        have hcl : r.1 ∉ Cl := fun h ↦ hr1 (Finset.mem_union_left _ h)
        have hb : r.1 ∉ B := fun h ↦ hr1 (Finset.mem_union_right _ h)
        simp [zConst, hcl, hb]
      have hfree_sum : ∑ q : RemVar (M ∪ M'), aS ⟨p, hpJ⟩ (embedRem q) * w q =
          ∑ r ∈ Finset.univ.filter (fun r : RemVar M ↦ r.1 ∉ Cl ∪ B),
            aS ⟨p, hpJ⟩ r * zW r := by
        refine Finset.sum_bij (fun q _ ↦ embedRem q) ?_ ?_ ?_ ?_
        · intro q _
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hembed_notClB q⟩
        · intro q₁ _ q₂ _ h; exact hembed_inj h
        · intro r hr
          have hr1 : r.1 ∉ Cl ∪ B := (Finset.mem_filter.1 hr).2
          have hnotMM' : r.1.1 ∉ blockOfSet (M ∪ M') := by
            simp only [blockOfSet_union, Finset.mem_union, not_or]
            refine ⟨r.1.2, ?_⟩
            rw [hblk_M', Finset.mem_image]
            rintro ⟨j, hj, hjeq⟩
            exact hr1 ((Subtype.ext hjeq : j = r.1) ▸ hj)
          exact ⟨(⟨r.1.1, hnotMM'⟩, r.2), Finset.mem_univ _, rfl⟩
        · intro q _
          have hnot : (embedRem q).1 ∉ Cl ∪ B := hembed_notClB q
          simp only [zW, hnot, ↓reduceDIte]
          rfl
      rw [hsum_split, ← hconst_sum, ← hfree_sum]
    · simp only [lift, cLift, aLift, hpJ, ↓reduceDIte]
      by_cases hpClB : p.1 ∈ Cl ∪ B
      · have h0 : ∑ q : RemVar (M ∪ M'),
            (if embedRem q = p then (1 : ZMod 2) else 0) * w q = 0 := by
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hne : embedRem q ≠ p := fun h ↦ hembed_notClB q (h ▸ hpClB)
          simp [hne]
        rw [h0, add_zero]
        simp only [zW, hpClB, ↓reduceDIte]
      · have hcl : p.1 ∉ Cl := fun h ↦ hpClB (Finset.mem_union_left _ h)
        have hb : p.1 ∉ B := fun h ↦ hpClB (Finset.mem_union_right _ h)
        have hzc0 : zConst p = 0 := by simp [zConst, hcl, hb]
        have hnotMM' : p.1.1 ∉ blockOfSet (M ∪ M') := by
          simp only [blockOfSet_union, Finset.mem_union, not_or]
          refine ⟨p.1.2, ?_⟩
          rw [hblk_M', Finset.mem_image]
          rintro ⟨j, hj, hjeq⟩
          exact hpClB ((Subtype.ext hjeq : j = p.1) ▸ hj)
        let q₀ : RemVar (M ∪ M') := (⟨p.1.1, hnotMM'⟩, p.2)
        have hsum1 : ∑ q : RemVar (M ∪ M'),
            (if embedRem q = p then (1 : ZMod 2) else 0) * w q = w q₀ := by
          rw [Finset.sum_eq_single q₀]
          · simp [q₀, embedRem]
          · intro q _ hq
            have hne : embedRem q ≠ p := fun h ↦ hq (hembed_inj h)
            simp [hne]
          · intro hq; exact absurd (Finset.mem_univ q₀) hq
        rw [hzc0, zero_add, hsum1]
        simp only [zW, hpClB, ↓reduceDIte]
        rfl
  have hlift_holds_rem : Ψrem.Holds lift := by
    rw [hlift_eq]
    exact hsolve zW
  have hlift_Cl : ∀ p : RemVar M, p.1 ∈ Cl → lift p = xCl p := by
    intro p hpCl
    have hpnotJ : p ∉ J := fun h ↦ hJ_notCl p h hpCl
    have hpU : p.1 ∈ Cl ∪ B := Finset.mem_union_left _ hpCl
    rw [hlift_eq]
    simp only [hpnotJ, ↓reduceDIte, zW, hpU, zConst, hpCl, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearSystem.holds_iff]
    intro eq heq
    have hrem := (LinearSystem.holds_iff Ψrem lift).1 hlift_holds_rem
      (zeroOutBlocks Cl eq.1, eq.2 + ∑ p : RemVar M, if p.1 ∈ Cl then eq.1 p * xCl p else 0)
      (List.mem_map.2 ⟨eq, heq, rfl⟩)
    rw [LinearForm.eval_eq_sum] at hrem ⊢
    have hsplit : (∑ p : RemVar M, eq.1 p * lift p) =
        (∑ p : RemVar M, zeroOutBlocks Cl eq.1 p * lift p) +
        ∑ p : RemVar M, if p.1 ∈ Cl then eq.1 p * xCl p else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 ∈ Cl
      · simp [zeroOutBlocks_apply, hp, hlift_Cl p hp]
      · simp [zeroOutBlocks_apply, hp]
    have hself : ∀ s : ZMod 2, s + s = 0 := by decide
    rw [hsplit, hrem, add_assoc, hself, add_zero]
  · intro i a
    have hnotClB : (embedRem (i, a)).1 ∉ Cl ∪ B := hembed_notClB (i, a)
    have hnotJ : embedRem (i, a) ∉ J := fun h ↦
      hnotClB (Finset.mem_union_right _ (Finset.mem_image.2 ⟨embedRem (i, a), h, rfl⟩))
    change lift (embedRem (i, a)) = w (i, a)
    rw [hlift_eq]
    simp only [hnotJ, ↓reduceDIte, zW, hnotClB]
    rfl
  · intro i hiM'
    rw [hblk_M', Finset.mem_image] at hiM'
    obtain ⟨j, hjClB, hjEq⟩ := hiM'
    have hji : j = i := Subtype.ext hjEq
    subst hji
    rcases Finset.mem_union.1 hjClB with hiCl | hiB
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hiCl, ?_⟩)
      change (j.1, zMod2ToBool (fun a ↦ xCl (j, a))) = (j.1, zMod2ToBool (fun a ↦ lift (j, a)))
      congr 1; funext a
      exact congrArg (fun z : ZMod 2 ↦ decide (z = 1)) (hlift_Cl (j, a) hiCl).symm
    · obtain ⟨p₀, hp₀J, hp₀1⟩ := Finset.mem_image.1 hiB
      let j₀ : Fin b := (hB_unique j hiB).choose
      have hj₀J : (j, j₀) ∈ J := (hB_unique j hiB).choose_spec
      have huniq : ∀ a : Fin b, (j, a) ∈ J → a = j₀ := fun a ha ↦
        congrArg Prod.snd (hJinj ha hj₀J rfl)
      have hiNotCl : j ∉ Cl := fun h ↦ hJ_notCl (j, j₀) hj₀J h
      have hother : ∀ a ≠ j₀, lift (j, a) = gJ (j, j₀) a := by
        intro a ha
        have hnotJ : (j, a) ∉ J := fun h ↦ ha (huniq a h)
        have hjU : j ∈ Cl ∪ B := Finset.mem_union_right _ hiB
        rw [hlift_eq]
        simp only [hnotJ, ↓reduceDIte, zW, hjU, zConst, hiNotCl, ↓reduceIte, hiB, j₀]
      have h2bit : lift (j, j₀) = gJ (j, j₀) j₀ ∨ lift (j, j₀) = gJ (j, j₀) j₀ + 1 := by
        have h2 : ∀ x y : ZMod 2, x = y ∨ x = y + 1 := by decide
        exact h2 _ _
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, j₀), hj₀J, ?_⟩)
      rw [Finset.mem_insert, Finset.mem_singleton]
      change (j.1, zMod2ToBool (fun a ↦ lift (j, a))) = _ ∨
        (j.1, zMod2ToBool (fun a ↦ lift (j, a))) = _
      rcases h2bit with hsame | hdiff
      · left
        congr 1; funext a
        by_cases ha : a = j₀
        · subst ha; exact congrArg (fun z : ZMod 2 ↦ decide (z = 1)) hsame
        · exact congrArg (fun z : ZMod 2 ↦ decide (z = 1)) (hother a ha)
      · right
        congr 1; funext a
        by_cases ha : a = j₀
        · subst ha
          change decide (lift (j, j₀) = 1) = decide (flipBit (gJ (j, j₀)) j₀ j₀ = 1)
          rw [flipBit_apply_eq]
          exact congrArg (fun z : ZMod 2 ↦ decide (z = 1)) hdiff
        · change decide (lift (j, a) = 1) = decide (flipBit (gJ (j, j₀)) j₀ a = 1)
          rw [flipBit_apply_ne _ ha]
          exact congrArg (fun z : ZMod 2 ↦ decide (z = 1)) (hother a ha)

end AssignmentExtraction

end Papers.arxiv_2605_10941
