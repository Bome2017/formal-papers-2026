module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.GraphOperations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Exponents and Generalized Strassen Upper Bounds

Graph exponents `ω(G)`, exponents per edge `τ(G) = ω(G) / |E(G)|`, clique edge exponents
`τ(d) = τ(K_d)`, the sum rule `lem:power-mult` (`ω(k • G) = k · ω(G)`), monotonicity
`τ(d) ≤ τ(e)` for `3 ≤ e ≤ d`, `ω(K_3) = ω` (`τ(3) = ω / 3`), the generalized Strassen bound
`lem:strassen-generalized` (`R̃(T) ≤ n^{(d - 1) τ(d)}`), Strassen's theorem `thm:strassen`
(`R̃(T) ≤ n^{2ω/3}`), and the matching lower bound `τ(d) ≥ 1/2` (`rem:strassen`).
-/

public section

namespace Papers.arxiv_2602_11975

open Finset Filter

/-! ### Graph exponents `ω(G)` and `τ(G)` -/

/-- The rank exponent `ω(G) = inf {β ≥ 0 | R(T_{G, n}) = O(n^β)}` of a finite loopless
multigraph `G`. -/
@[expose] noncomputable def graphExponent (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E] (G : FinMultigraph V E) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (tensorRank (graphTensor F G n) : ℝ) ≤ C * (n : ℝ) ^ β}

theorem graphExponent_eq_sInf (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E] (G : FinMultigraph V E) :
    graphExponent F G = sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (tensorRank (graphTensor F G n) : ℝ) ≤ C * (n : ℝ) ^ β} := rfl

/-- The exponent per edge `τ(G) = ω(G) / |E(G)|`. -/
@[expose] noncomputable def graphEdgeExponent (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E] (G : FinMultigraph V E) : ℝ :=
  graphExponent F G / (Fintype.card E : ℝ)

theorem graphEdgeExponent_eq_div (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E] (G : FinMultigraph V E) :
    graphEdgeExponent F G = graphExponent F G / (Fintype.card E : ℝ) := rfl

/-- The clique exponent per edge `τ(d) = τ(K_d)`. -/
@[expose] noncomputable def cliqueEdgeExponent (F : Type*) [CommSemiring F] (d : ℕ) : ℝ :=
  graphEdgeExponent F (FinMultigraph.completeGraph d)

theorem cliqueEdgeExponent_eq_graphEdgeExponent (F : Type*) [CommSemiring F] (d : ℕ) :
    cliqueEdgeExponent F d = graphEdgeExponent F (FinMultigraph.completeGraph d) := rfl

/-- Elementary upper bound `R(T_{G, n}) ≤ n^{|E|}` directly from `eq:graph-tensor`. -/
theorem hasRankLe_graphTensor_pow (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E]
    (G : FinMultigraph V E) (n : ℕ) :
    HasRankLe (graphTensor F G n) (n ^ Fintype.card E) := by
  classical
  let eF : (E → Fin n) ≃ Fin (n ^ Fintype.card E) :=
    (Fintype.equivFin (E → Fin n)).trans (finCongr (by simp))
  refine ⟨fun _ => 1, fun a x g => if g = (fun e => eF.symm a e.1) then 1 else 0, ?_⟩
  funext idx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Tensor.rankOne_apply,
    graphTensor_apply]
  split_ifs with hvalid
  · let f : E → Fin n := fun e => idx (G.u e) (G.incU e)
    symm
    rw [Finset.sum_eq_single (eF f)]
    · refine Finset.prod_eq_one fun x _ => ?_
      have hEq : idx x = (fun e : G.Incident x => eF.symm (eF f) e.1) := by
        funext ⟨e, he⟩
        rw [Equiv.symm_apply_apply]
        rcases he with rfl | rfl
        · rfl
        · exact (hvalid e).symm
      exact ite_eq_left_iff.mpr fun h => absurd hEq h
    · intro a _ hne
      have hfne : eF.symm a ≠ f := fun h => hne ((Equiv.symm_apply_eq eF).mp h)
      have ⟨e, he⟩ : ∃ e : E, eF.symm a e ≠ f e := Function.ne_iff.mp hfne
      refine Finset.prod_eq_zero (Finset.mem_univ (G.u e)) ?_
      have hNe : idx (G.u e) ≠ (fun e' : G.Incident (G.u e) => eF.symm a e'.1) := fun hEq =>
        he (congrFun hEq (G.incU e)).symm
      exact ite_eq_right_iff.mpr fun h => absurd h hNe
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · symm
    refine Finset.sum_eq_zero fun a _ => ?_
    push Not at hvalid
    rcases hvalid with ⟨e, he⟩
    by_cases h1 : idx (G.u e) (G.incU e) = eF.symm a e
    · refine Finset.prod_eq_zero (Finset.mem_univ (G.v e)) ?_
      have hNe : idx (G.v e) ≠ (fun e' : G.Incident (G.v e) => eF.symm a e'.1) := fun hEq =>
        he (h1.trans (congrFun hEq (G.incV e)).symm)
      exact ite_eq_right_iff.mpr fun h => absurd h hNe
    · refine Finset.prod_eq_zero (Finset.mem_univ (G.u e)) ?_
      have hNe : idx (G.u e) ≠ (fun e' : G.Incident (G.u e) => eF.symm a e'.1) := fun hEq =>
        h1 (congrFun hEq (G.incU e))
      exact ite_eq_right_iff.mpr fun h => absurd h hNe

theorem graphExponent_set_nonempty (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E]
    (G : FinMultigraph V E) :
    {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (tensorRank (graphTensor F G n) : ℝ) ≤ C * (n : ℝ) ^ β}.Nonempty := by
  refine ⟨Fintype.card E, Nat.cast_nonneg _, 1, fun n _ => ?_⟩
  rw [one_mul, Real.rpow_natCast]
  exact_mod_cast tensorRank_le_of_hasRankLe (hasRankLe_graphTensor_pow F G n)

theorem graphExponent_nonneg (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E]
    (G : FinMultigraph V E) : 0 ≤ graphExponent F G :=
  le_csInf (graphExponent_set_nonempty F G) fun _ h => h.1

theorem graphExponent_le_card_edges (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E]
    (G : FinMultigraph V E) : graphExponent F G ≤ Fintype.card E := by
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨Nat.cast_nonneg _, 1, fun n _ => ?_⟩
  rw [one_mul, Real.rpow_natCast]
  exact_mod_cast tensorRank_le_of_hasRankLe (hasRankLe_graphTensor_pow F G n)

theorem graphExponent_iso (F : Type*) [CommSemiring F] {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁]
    [Fintype V₂] [Fintype E₂]
    {G : FinMultigraph V₁ E₁} {H : FinMultigraph V₂ E₂} (h : G.IsIso H) :
    graphExponent F G = graphExponent F H := by
  unfold graphExponent
  congr 1; ext β
  have hr : ∀ n : ℕ, tensorRank (graphTensor F G n) = tensorRank (graphTensor F H n) := fun n =>
    tensorRank_eq_of_isEquiv (lem_graph_tensor_iso F h n)
  simp_rw [hr]

/-- Embedding a multigraph into a larger vertex set (adding isolated vertices) preserves tensor
rank. -/
theorem tensorRank_graphTensor_embed (F : Type*) [CommSemiring F] {V₁ V₂ E : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype E]
    (f : V₁ ↪ V₂) (G : FinMultigraph V₁ E) (n : ℕ) :
    tensorRank (graphTensor F (G.embed f) n) = tensorRank (graphTensor F G n) := by
  classical
  have hmem : ∀ (x : V₁) (e : E),
      ((G.embed f).u e = f x ∨ (G.embed f).v e = f x) ↔ (G.u e = x ∨ G.v e = x) := by
    intro x e
    simp [f.injective.eq_iff]
  let incEq : ∀ x : V₁, (G.embed f).Incident (f x) ≃ G.Incident x := fun x =>
    { toFun := fun ⟨e, h⟩ => ⟨e, (hmem x e).mp h⟩
      invFun := fun ⟨e, h⟩ => ⟨e, (hmem x e).mpr h⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hEmptyOut : ∀ (y : V₂), (¬ ∃ x : V₁, f x = y) → IsEmpty ((G.embed f).Incident y) := by
    intro y hy
    refine ⟨fun ⟨e, he⟩ => ?_⟩
    rcases he with hu | hv
    · exact hy ⟨G.u e, hu⟩
    · exact hy ⟨G.v e, hv⟩
  apply le_antisymm
  · obtain ⟨c, v, hEq⟩ := hasRankLe_tensorRank (graphTensor F G n)
    refine tensorRank_le_of_hasRankLe ⟨c, fun a y g =>
      if hy : ∃ x : V₁, f x = y then
        let x := Classical.choose hy
        v a x fun e => g ⟨e.1, by
          rw [← Classical.choose_spec hy]
          exact (hmem x e.1).mpr e.2⟩
      else (1 : F), ?_⟩
    funext idx
    let idx₁ : ∀ x : V₁, G.Incident x → Fin n := fun x e => idx (f x) ((incEq x).symm e)
    have hT := congrFun hEq idx₁
    have hmatch : graphTensor F (G.embed f) n idx = graphTensor F G n idx₁ := by
      simp only [graphTensor_apply, idx₁]
      rfl
    rw [hmatch, hT]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.prod_image (fun x₁ _ x₂ _ h => f.injective h)]
      refine Finset.prod_congr rfl fun x _ => ?_
      have hy : ∃ x' : V₁, f x' = f x := ⟨x, rfl⟩
      have hch : Classical.choose hy = x := f.injective (Classical.choose_spec hy)
      simp only [hy, ↓reduceDIte]
      have hsub : ∀ (x' : V₁) (hx' : x' = x) (g' : G.Incident x' → Fin n),
          (∀ e : G.Incident x', g' e = idx (f x) ⟨e.1, by cases hx'; exact (hmem _ e.1).mpr e.2⟩) →
          v a x (idx₁ x) = v a x' g' := by
        intro x' hx'
        subst hx'
        intro g' hg'
        exact congrArg (v a x') (funext fun e => (hg' e).symm)
      exact hsub (Classical.choose hy) hch _ (fun _ => rfl)
    · intro y _ hy
      have hnot : ¬ ∃ x : V₁, f x = y := fun ⟨x, hx⟩ =>
        hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      simp [hnot]
  · obtain ⟨c, v, hEq⟩ := hasRankLe_tensorRank (graphTensor F (G.embed f) n)
    refine tensorRank_le_of_hasRankLe
      ⟨fun a => c a * ∏ y ∈ (Finset.univ.image f)ᶜ,
          if hy : ∃ x : V₁, f x = y then (1 : F)
          else v a y (fun e => (hEmptyOut y hy).elim e),
       fun a x g => v a (f x) fun e => g (incEq x e), ?_⟩
    funext idx
    let idx₂ : ∀ y : V₂, (G.embed f).Incident y → Fin n := fun y e =>
      if hy : ∃ x : V₁, f x = y then
        let x := Classical.choose hy
        idx x ⟨e.1, (hmem x e.1).mp (by rw [Classical.choose_spec hy]; exact e.2)⟩
      else (hEmptyOut y hy).elim e
    have hidx₂_img : ∀ (x : V₁) (e : (G.embed f).Incident (f x)),
        idx₂ (f x) e = idx x (incEq x e) := by
      intro x e
      have hy : ∃ x' : V₁, f x' = f x := ⟨x, rfl⟩
      have hch : Classical.choose hy = x := f.injective (Classical.choose_spec hy)
      have hsub : ∀ (x' : V₁) (hx' : x' = x) (he' : G.u e.1 = x' ∨ G.v e.1 = x'),
          idx x' ⟨e.1, he'⟩ = idx x (incEq x e) := by
        rintro _ rfl _
        rfl
      dsimp only [idx₂]
      simp only [hy, ↓reduceDIte]
      exact hsub (Classical.choose hy) hch _
    have hT := congrFun hEq idx₂
    have hmatch : graphTensor F G n idx = graphTensor F (G.embed f) n idx₂ := by
      simp only [graphTensor_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; intro e
        have hl := hidx₂_img (G.u e) ((G.embed f).incU e)
        have hr := hidx₂_img (G.v e) ((G.embed f).incV e)
        exact hl.trans ((h1 e).trans hr.symm)
      · exfalso; apply h1; intro e
        have hl := hidx₂_img (G.u e) ((G.embed f).incU e)
        have hr := hidx₂_img (G.v e) ((G.embed f).incV e)
        exact hl.symm.trans ((h2 e).trans hr)
      · rfl
    rw [hmatch, hT]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image f) (fun y => v a y (idx₂ y)), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun y hy => ?_
      have hnot : ¬ ∃ x : V₁, f x = y := fun ⟨x, hx⟩ =>
        (Finset.mem_compl.mp hy) (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      simp only [hnot, ↓reduceDIte]
      congr 1; funext e
      exact (hEmptyOut y hnot).elim e
    · rw [Finset.prod_image (fun x₁ _ x₂ _ h => f.injective h)]
      refine Finset.prod_congr rfl fun x _ => ?_
      congr 1; funext e
      exact hidx₂_img x e

theorem graphExponent_embed (F : Type*) [CommSemiring F] {V₁ V₂ E : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype E]
    (f : V₁ ↪ V₂) (G : FinMultigraph V₁ E) :
    graphExponent F (G.embed f) = graphExponent F G := by
  unfold graphExponent
  congr 1; ext β
  simp_rw [tensorRank_graphTensor_embed]

/-- Subadditivity of graph exponents under graph sum: `ω(G + H) ≤ ω(G) + ω(H)`. -/
theorem graphExponent_add_le (F : Type*) [CommSemiring F] {V E₁ E₂ : Type*}
    [Fintype V] [Fintype E₁] [Fintype E₂]
    (G : FinMultigraph V E₁) (H : FinMultigraph V E₂) :
    graphExponent F (G.add H) ≤ graphExponent F G + graphExponent F H := by
  have hBdd : BddBelow {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (tensorRank (graphTensor F (G.add H) n) : ℝ) ≤ C * (n : ℝ) ^ β} := ⟨0, fun _ h => h.1⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := by linarith
  have hlt1 : sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (tensorRank (graphTensor F G n) : ℝ) ≤ C * (n : ℝ) ^ β} < graphExponent F G + ε / 2 := by
    rw [← graphExponent]; linarith
  have hlt2 : sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (tensorRank (graphTensor F H n) : ℝ) ≤ C * (n : ℝ) ^ β} < graphExponent F H + ε / 2 := by
    rw [← graphExponent]; linarith
  obtain ⟨β₁, hβ₁_mem, hβ₁_lt⟩ := exists_lt_of_csInf_lt (graphExponent_set_nonempty F G) hlt1
  obtain ⟨β₂, hβ₂_mem, hβ₂_lt⟩ := exists_lt_of_csInf_lt (graphExponent_set_nonempty F H) hlt2
  rcases hβ₁_mem with ⟨hβ₁0, C₁, hC₁⟩
  rcases hβ₂_mem with ⟨hβ₂0, C₂, hC₂⟩
  have hmem : β₁ + β₂ ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (tensorRank (graphTensor F (G.add H) n) : ℝ) ≤ C * (n : ℝ) ^ β} := by
    refine ⟨add_nonneg hβ₁0 hβ₂0, max C₁ 0 * max C₂ 0, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hr : (tensorRank (graphTensor F (G.add H) n) : ℝ) ≤
        (tensorRank (graphTensor F G n) : ℝ) * (tensorRank (graphTensor F H n) : ℝ) := by
      rw [← tensorRank_eq_of_isEquiv (lem_decomp F G H n)]
      exact_mod_cast tensorRank_kron_le (graphTensor F G n) (graphTensor F H n)
    have h1 : (tensorRank (graphTensor F G n) : ℝ) ≤ max C₁ 0 * (n : ℝ) ^ β₁ :=
      (hC₁ n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : (tensorRank (graphTensor F H n) : ℝ) ≤ max C₂ 0 * (n : ℝ) ^ β₂ :=
      (hC₂ n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc (tensorRank (graphTensor F (G.add H) n) : ℝ)
        ≤ (tensorRank (graphTensor F G n) : ℝ) * (tensorRank (graphTensor F H n) : ℝ) := hr
      _ ≤ (max C₁ 0 * (n : ℝ) ^ β₁) * (max C₂ 0 * (n : ℝ) ^ β₂) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = max C₁ 0 * max C₂ 0 * ((n : ℝ) ^ β₁ * (n : ℝ) ^ β₂) := by ring
      _ = max C₁ 0 * max C₂ 0 * (n : ℝ) ^ (β₁ + β₂) := by rw [← Real.rpow_add hn_pos]
  calc graphExponent F (G.add H) ≤ β₁ + β₂ := csInf_le hBdd hmem
    _ ≤ graphExponent F G + graphExponent F H + ε := by linarith

/-- Subadditivity of graph exponents under finite indexed graph sums. -/
theorem graphExponent_sum_le (F : Type*) [CommSemiring F] {V ι : Type*}
    [Fintype V] [Fintype ι]
    {E : ι → Type*} [∀ i, Fintype (E i)]
    (G : ∀ i : ι, FinMultigraph V (E i)) :
    graphExponent F (FinMultigraph.sum G) ≤ ∑ i : ι, graphExponent F (G i) := by
  classical
  have hS : ∀ S : Finset ι,
      graphExponent F (FinMultigraph.sum (fun i : {i : ι // i ∈ S} => G i.1)) ≤
        ∑ i ∈ S, graphExponent F (G i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      have hle := graphExponent_le_card_edges F
        (FinMultigraph.sum (fun i : {i : ι // i ∈ (∅ : Finset ι)} => G i.1))
      have hcard : Fintype.card (Σ i : {i : ι // i ∈ (∅ : Finset ι)}, E i.1) = 0 := by
        simp
      simpa [hcard] using hle
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have hiso : (FinMultigraph.sum (fun i : {i : ι // i ∈ insert a S} => G i.1)).IsIso
          ((G a).add (FinMultigraph.sum (fun i : {i : ι // i ∈ S} => G i.1))) := by
        refine ⟨Equiv.refl V,
          { toFun := fun ⟨⟨i, hi⟩, e⟩ =>
              if h : i = a then .inl (h ▸ e)
              else .inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩, e⟩
            invFun := fun s => match s with
              | .inl e => ⟨⟨a, Finset.mem_insert_self a S⟩, e⟩
              | .inr ⟨⟨i, hi⟩, e⟩ => ⟨⟨i, Finset.mem_insert_of_mem hi⟩, e⟩
            left_inv := fun ⟨⟨i, hi⟩, e⟩ => by
              by_cases h : i = a
              · subst h; simp
              · simp [h]
            right_inv := fun s => by
              cases s with
              | inl e => simp
              | inr p =>
                rcases p with ⟨⟨i, hi⟩, e⟩
                have hne : i ≠ a := fun h => ha (h ▸ hi)
                simp [hne] },
          fun ⟨⟨i, hi⟩, e⟩ => by
            by_cases h : i = a
            · subst h; simp
            · simp [h]⟩
      rw [graphExponent_iso F hiso]
      exact (graphExponent_add_le F _ _).trans (add_le_add le_rfl ih)
  have hisoAll : (FinMultigraph.sum G).IsIso
      (FinMultigraph.sum (fun i : {i : ι // i ∈ (Finset.univ : Finset ι)} => G i.1)) :=
    ⟨Equiv.refl V,
      { toFun := fun ⟨i, e⟩ => ⟨⟨i, Finset.mem_univ i⟩, e⟩
        invFun := fun ⟨i, e⟩ => ⟨i.1, e⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl },
      fun _ => rfl⟩
  rw [graphExponent_iso F hisoAll]
  exact hS Finset.univ

/-- Lemma 3.9 (`lem:power-mult`, `main.tex:2038`): `ω(k • G) = k · ω(G)` for `1 ≤ k`. -/
theorem lem_power_mult (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E]
    (G : FinMultigraph V E) {k : ℕ} (hk : 1 ≤ k) :
    graphExponent F (G.smul k) = (k : ℝ) * graphExponent F G := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  apply le_antisymm
  · -- Upper bound `ω(k • G) ≤ k · ω(G)` via `sum_le` on `k` copies of `G`.
    have hiso : (G.smul k).IsIso (FinMultigraph.sum (fun _ : Fin k => G)) :=
      ⟨Equiv.refl V,
        { toFun := fun ⟨t, e⟩ => ⟨t, e⟩
          invFun := fun ⟨t, e⟩ => ⟨t, e⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl },
        fun _ => rfl⟩
    rw [graphExponent_iso F hiso]
    calc graphExponent F (FinMultigraph.sum (fun _ : Fin k => G))
        ≤ ∑ _ : Fin k, graphExponent F G := graphExponent_sum_le F (fun _ : Fin k => G)
      _ = (k : ℝ) * graphExponent F G := by simp
  · -- Lower bound `k · ω(G) ≤ ω(k • G)` via `rem_sum_rule` and `isRestriction_graphTensor_length`.
    rw [graphExponent]
    refine le_csInf (graphExponent_set_nonempty F (G.smul k)) fun β hβ => ?_
    rcases hβ with ⟨hβ0, C, hC⟩
    have hmem : β / (k : ℝ) ∈ {γ : ℝ | 0 ≤ γ ∧ ∃ C' : ℝ, ∀ n : ℕ, 1 ≤ n →
        (tensorRank (graphTensor F G n) : ℝ) ≤ C' * (n : ℝ) ^ γ} := by
      refine ⟨div_nonneg hβ0 hkpos.le, max C 0 * (2 : ℝ) ^ β, fun n hn => ?_⟩
      let m : ℕ := Nat.ceil ((n : ℝ) ^ (k : ℝ)⁻¹)
      have hm1 : 1 ≤ m := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (k : ℝ)⁻¹ :=
          Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
        exact_mod_cast h1.trans (Nat.le_ceil _)
      have hn_le_mk : n ≤ m ^ k := by
        have h1 : (n : ℝ) ≤ (m : ℝ) ^ k := by
          have hceil : (n : ℝ) ^ (k : ℝ)⁻¹ ≤ (m : ℝ) := Nat.le_ceil _
          have hpow := Real.rpow_le_rpow (by positivity) hceil hkpos.le
          rw [← Real.rpow_mul (Nat.cast_nonneg n), inv_mul_cancel₀ hkpos.ne', Real.rpow_one,
            Real.rpow_natCast] at hpow
          exact hpow
        exact_mod_cast h1
      have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ (k : ℝ)⁻¹ := by
        have hlt : (m : ℝ) < (n : ℝ) ^ (k : ℝ)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (k : ℝ)⁻¹ :=
          Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
        linarith
      have hres : tensorRank (graphTensor F G n) ≤ tensorRank (graphTensor F (G.smul k) m) := by
        rw [tensorRank_eq_of_isEquiv (rem_sum_rule F G k m)]
        exact tensorRank_le_of_isRestriction (isRestriction_graphTensor_length F G hn_le_mk)
      calc (tensorRank (graphTensor F G n) : ℝ)
          ≤ (tensorRank (graphTensor F (G.smul k) m) : ℝ) := by exact_mod_cast hres
        _ ≤ C * (m : ℝ) ^ β := hC m hm1
        _ ≤ max C 0 * (m : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
        _ ≤ max C 0 * (2 * (n : ℝ) ^ (k : ℝ)⁻¹) ^ β :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le hβ0) (le_max_right C 0)
        _ = max C 0 * ((2 : ℝ) ^ β * ((n : ℝ) ^ (k : ℝ)⁻¹) ^ β) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = max C 0 * (2 : ℝ) ^ β * (n : ℝ) ^ (β / (k : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg n), inv_mul_eq_div, mul_assoc]
    have hle : graphExponent F G ≤ β / (k : ℝ) := csInf_le ⟨0, fun _ h => h.1⟩ hmem
    exact (le_div_iff₀' hkpos).mp hle

/-- Upper bound `R̃(T_{G, n}) ≤ n^{ω(G)}` for every `1 ≤ n`. -/
theorem asympRank_graphTensor_le (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [Fintype E]
    (G : FinMultigraph V E) {n : ℕ} (hn : 1 ≤ n) :
    asympRank (graphTensor F G n) ≤ (n : ℝ) ^ (graphExponent F G) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  suffices h : ∀ β : ℝ,
      β ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
        (tensorRank (graphTensor F G m) : ℝ) ≤ C * (m : ℝ) ^ β} →
      asympRank (graphTensor F G n) ≤ (n : ℝ) ^ β by
    have hcont : Continuous (fun β : ℝ => (n : ℝ) ^ β) := Real.continuous_const_rpow hnpos.ne'
    have hle : ∀ ε > 0, asympRank (graphTensor F G n) ≤ (n : ℝ) ^ (graphExponent F G + ε) := by
      intro ε hε
      have hlt : sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
          (tensorRank (graphTensor F G m) : ℝ) ≤ C * (m : ℝ) ^ β} < graphExponent F G + ε := by
        rw [← graphExponent]; linarith
      obtain ⟨β, hβ_mem, hβ_lt⟩ := exists_lt_of_csInf_lt (graphExponent_set_nonempty F G) hlt
      exact (h β hβ_mem).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hβ_lt.le)
    have htend : Tendsto (fun k : ℕ => (n : ℝ) ^ (graphExponent F G + ((k : ℝ) + 1)⁻¹))
        atTop (nhds ((n : ℝ) ^ (graphExponent F G))) := by
      have h0 : Tendsto (fun k : ℕ => graphExponent F G + ((k : ℝ) + 1)⁻¹)
          atTop (nhds (graphExponent F G + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h0
      exact (hcont.tendsto _).comp h0
    exact ge_of_tendsto htend (Eventually.of_forall fun k =>
      hle (((k : ℝ) + 1)⁻¹)
        (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)))
  rintro β ⟨hβ0, C, hC⟩
  have hCpos : 0 < max C 1 := by positivity
  have hlim : Tendsto (fun k : ℕ => (max C 1) ^ (k : ℝ)⁻¹ * (n : ℝ) ^ β) atTop
      (nhds (1 * (n : ℝ) ^ β)) := by
    refine Tendsto.mul ?_ tendsto_const_nhds
    have h0 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hc : ContinuousAt (fun x : ℝ => (max C 1) ^ x) 0 :=
      (Real.continuous_const_rpow hCpos.ne').continuousAt
    simpa [Function.comp_def] using hc.tendsto.comp h0
  rw [one_mul] at hlim
  refine le_of_tendsto_of_tendsto (tendsto_asympRank (graphTensor F G n)) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnk : 1 ≤ n ^ k := one_le_pow₀ hn
  have heq := tensorRank_eq_of_isEquiv (graphTensor_kronPow_isEquiv F G n k)
  rw [heq]
  have h1 : (tensorRank (graphTensor F G (n ^ k)) : ℝ) ≤
      max C 1 * ((n ^ k : ℕ) : ℝ) ^ β :=
    (hC (n ^ k) hnk).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  calc (tensorRank (graphTensor F G (n ^ k)) : ℝ) ^ (k : ℝ)⁻¹
      ≤ (max C 1 * ((n ^ k : ℕ) : ℝ) ^ β) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
    _ = (max C 1) ^ (k : ℝ)⁻¹ * (((n : ℝ) ^ k) ^ β) ^ (k : ℝ)⁻¹ := by
        rw [Nat.cast_pow, Real.mul_rpow hCpos.le (by positivity)]
    _ = (max C 1) ^ (k : ℝ)⁻¹ * (n : ℝ) ^ β := by
        rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul hnpos.le,
          ← Real.rpow_mul hnpos.le, mul_assoc, mul_comm β (k : ℝ)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hkpos.ne', one_mul]

/-! ### Complete graphs, `ω(K_3) = ω`, and monotonicity of `τ(d)` -/

theorem card_completeGraph_edges (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d.choose 2 := by
  let e : {p : Fin d × Fin d // p.1 < p.2} ≃
      {s : Finset (Fin d) // s.card = 2} :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ => ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩
      invFun := fun ⟨s, hs⟩ =>
        let a := s.min' (Finset.card_pos.mp (by omega))
        let b := s.max' (Finset.card_pos.mp (by omega))
        ⟨(a, b), lt_of_le_of_ne (Finset.min'_le s b (Finset.max'_mem s _)) (fun h => by
          have hab' : a = b := h
          have hsub : s ⊆ {a} := fun x hx =>
            Finset.mem_singleton.mpr (le_antisymm
              (hab' ▸ Finset.le_max' s x hx) (Finset.min'_le s x hx))
          have hle := Finset.card_le_card hsub
          simp at hle; omega)⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · change ({a, b} : Finset (Fin d)).min' (by simp) = a
          exact le_antisymm (Finset.min'_le _ a (by simp))
            (Finset.le_min' _ _ _ fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact le_rfl
              · exact hab.le)
        · change ({a, b} : Finset (Fin d)).max' (by simp) = b
          exact le_antisymm
            (Finset.max'_le _ _ _ fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hab.le
              · exact le_rfl)
            (Finset.le_max' _ b (by simp))
      right_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext
        let a := s.min' (Finset.card_pos.mp (by omega))
        let b := s.max' (Finset.card_pos.mp (by omega))
        have hne : a ≠ b := fun h => by
          have hsub : s ⊆ {a} := fun x hx =>
            Finset.mem_singleton.mpr (le_antisymm
              (h.symm ▸ Finset.le_max' s x hx) (Finset.min'_le s x hx))
          have hle := Finset.card_le_card hsub
          simp at hle; omega
        have hsub : ({a, b} : Finset (Fin d)) ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.min'_mem s _
          · exact Finset.max'_mem s _
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hs, Finset.card_pair hne]) }
  rw [Fintype.card_congr e]
  have hpow : Fintype.card {s : Finset (Fin d) // s.card = 2} =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin d))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `T_{K_3, n}` is equivalent to the `n × n` matrix multiplication tensor `⟨n, n, n⟩`. -/
theorem graphTensor_K3_isEquiv_mmTensor (F : Type*) [Semiring F] (n : ℕ) :
    IsEquiv (graphTensor F (FinMultigraph.completeGraph 3) n) (mmTensor F n n n) := by
  let K3 := FinMultigraph.completeGraph 3
  let e01 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let e02 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(0, 2), by decide⟩
  let e12 : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨(1, 2), by decide⟩
  let eX : ∀ i : Fin 3, mmModes n n n i ≃ (K3.Incident i → Fin n) := fun i =>
    match i with
    | 0 =>
      { toFun := fun p ⟨e, he⟩ => if e = e02 then p.1 else p.2
        invFun := fun g => (g ⟨e02, Or.inl rfl⟩, g ⟨e01, Or.inl rfl⟩)
        left_inv := fun ⟨_, _⟩ => by simp [e01, e02]; rfl
        right_inv := fun g => by
          funext ⟨⟨⟨a, b⟩, hab⟩, he⟩
          fin_cases a <;> fin_cases b <;> simp [K3] at hab he <;>
            simp [e01, e02] }
    | 1 =>
      { toFun := fun p ⟨e, he⟩ => if e = e01 then p.1 else p.2
        invFun := fun g => (g ⟨e01, Or.inr rfl⟩, g ⟨e12, Or.inl rfl⟩)
        left_inv := fun ⟨_, _⟩ => by simp [e01, e12]; rfl
        right_inv := fun g => by
          funext ⟨⟨⟨a, b⟩, hab⟩, he⟩
          fin_cases a <;> fin_cases b <;> simp [K3] at hab he <;>
            simp [e01, e12] }
    | 2 =>
      { toFun := fun p ⟨e, he⟩ => if e = e12 then p.1 else p.2
        invFun := fun g => (g ⟨e12, Or.inr rfl⟩, g ⟨e02, Or.inr rfl⟩)
        left_inv := fun ⟨_, _⟩ => by simp [e02, e12]; rfl
        right_inv := fun g => by
          funext ⟨⟨⟨a, b⟩, hab⟩, he⟩
          fin_cases a <;> fin_cases b <;> simp [K3] at hab he <;>
            simp [e02, e12] }
  refine ⟨Equiv.refl (Fin 3), eX, fun idx => ?_⟩
  simp only [graphTensor_apply, mmTensor_apply, Equiv.refl_apply]
  have hiff :
      (∀ e : {p : Fin 3 × Fin 3 // p.1 < p.2},
        idx (K3.u e) (K3.incU e) = idx (K3.v e) (K3.incV e)) ↔
      (((eX 0).symm (idx 0)).2 = ((eX 1).symm (idx 1)).1 ∧
        ((eX 1).symm (idx 1)).2 = ((eX 2).symm (idx 2)).1 ∧
        ((eX 2).symm (idx 2)).2 = ((eX 0).symm (idx 0)).1) := by
    constructor
    · intro h
      exact ⟨h e01, h e12, (h e02).symm⟩
    · rintro ⟨h01, h12, h20⟩ ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> simp at hab
      · exact h01
      · exact h20.symm
      · exact h12
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

theorem graphExponent_K3_eq_matMulExp (F : Type*) [CommSemiring F] :
    graphExponent F (FinMultigraph.completeGraph 3) = matMulExp F := by
  simp only [graphExponent_eq_sInf, matMulExp_eq_rectMatMulExp, rectMatMulExp_eq_sInf]
  congr 1; ext β
  have hr : ∀ n : ℕ, 1 ≤ n →
      tensorRank (graphTensor F (FinMultigraph.completeGraph 3) n) =
        tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ (1 : ℝ))) n) := by
    intro n _
    rw [Real.rpow_one, Nat.ceil_natCast]
    exact tensorRank_eq_of_isEquiv (graphTensor_K3_isEquiv_mmTensor F n)
  constructor
  · rintro ⟨hβ0, C, hC⟩
    exact ⟨hβ0, C, fun n hn => by rw [← hr n hn]; exact hC n hn⟩
  · rintro ⟨hβ0, C, hC⟩
    exact ⟨hβ0, C, fun n hn => by rw [hr n hn]; exact hC n hn⟩

theorem cliqueEdgeExponent_three (F : Type*) [CommSemiring F] :
    cliqueEdgeExponent F 3 = matMulExp F / 3 := by
  unfold cliqueEdgeExponent graphEdgeExponent
  rw [graphExponent_K3_eq_matMulExp, card_completeGraph_edges]
  norm_num

/-- Monotonicity of clique edge exponents (`ChristandlVZ19`, Proposition 1.31):
`τ(d) ≤ τ(e)` whenever `3 ≤ e ≤ d`. -/
theorem cliqueEdgeExponent_antitone (F : Type*) [CommSemiring F] {e d : ℕ}
    (he : 3 ≤ e) (hed : e ≤ d) :
    cliqueEdgeExponent F d ≤ cliqueEdgeExponent F e := by
  let Sset := {S : Finset (Fin d) // S.card = e}
  let fam : ∀ S : Sset,
      FinMultigraph (Fin d) {p : Fin d × Fin d // p.1 < p.2 ∧ p.1 ∈ S.1 ∧ p.2 ∈ S.1} := fun _ =>
    { u := fun p => p.1.1
      v := fun p => p.1.2
      loopless := fun p => ne_of_lt p.2.1 }
  -- Each `fam S` is isomorphic to `(completeGraph e).embed (S.orderEmbOfFin S.2)`.
  have hfam_exp : ∀ S : Sset,
      graphExponent F (fam S) = graphExponent F (FinMultigraph.completeGraph e) := by
    intro S
    let oe := S.1.orderEmbOfFin S.2
    let f : {p : Fin e × Fin e // p.1 < p.2} →
        {p : Fin d × Fin d // p.1 < p.2 ∧ p.1 ∈ S.1 ∧ p.2 ∈ S.1} :=
      fun ⟨⟨i, j⟩, hij⟩ => ⟨(oe i, oe j), oe.lt_iff_lt.mpr hij,
        Finset.orderEmbOfFin_mem S.1 S.2 i, Finset.orderEmbOfFin_mem S.1 S.2 j⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨i₁, j₁⟩, _⟩ ⟨⟨i₂, j₂⟩, _⟩ h
        have h1 := congrArg (fun x => x.1.1) h
        have h2 := congrArg (fun x => x.1.2) h
        exact Subtype.ext (Prod.ext (oe.injective h1) (oe.injective h2))
      · rintro ⟨⟨a, b⟩, hab, haS, hbS⟩
        change a ∈ S.1 at haS
        change b ∈ S.1 at hbS
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S.1 S.2] at haS hbS
        rcases haS with ⟨i, rfl⟩
        rcases hbS with ⟨j, rfl⟩
        exact ⟨⟨(i, j), oe.lt_iff_lt.mp hab⟩, rfl⟩
    have hiso : (fam S).IsIso ((FinMultigraph.completeGraph e).embed oe.toEmbedding) := by
      refine ⟨Equiv.refl (Fin d), (Equiv.ofBijective f hbij).symm, fun p => ?_⟩
      have hp : f ((Equiv.ofBijective f hbij).symm p) = p :=
        Equiv.ofBijective_apply_symm_apply f hbij p
      change s(p.1.1, p.1.2) = s((f ((Equiv.ofBijective f hbij).symm p)).1.1,
        (f ((Equiv.ofBijective f hbij).symm p)).1.2)
      rw [hp]
    rw [graphExponent_iso F hiso, graphExponent_embed]
  -- Every edge `(a, b)` of `K_d` appears in `c = (d - 2).choose (e - 2)` cliques `fam S`.
  let c := (d - 2).choose (e - 2)
  have hc_pos : 1 ≤ c := Nat.choose_pos (by omega)
  have hfiber : ∀ p : {p : Fin d × Fin d // p.1 < p.2},
      Fintype.card {S : Sset // p.1.1 ∈ S.1 ∧ p.1.2 ∈ S.1} = c := by
    intro ⟨⟨a, b⟩, hab⟩
    let rest : Finset (Fin d) := (Finset.univ.erase a).erase b
    have hrest_card : rest.card = d - 2 := by
      have ha : a ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ a
      have hb : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨(ne_of_lt hab).symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, Finset.card_univ,
        Fintype.card_fin]
      omega
    let eqv : {S : Sset // a ∈ S.1 ∧ b ∈ S.1} ≃
        {T : Finset (Fin d) // T ∈ Finset.powersetCard (e - 2) rest} :=
      { toFun := fun ⟨⟨S, hSc⟩, haS, hbS⟩ =>
          ⟨(S.erase a).erase b, Finset.mem_powersetCard.mpr ⟨fun x hx => by
            simp only [Finset.mem_erase] at hx
            simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨hx.1, hx.2.1⟩, by
            have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨(ne_of_lt hab).symm, hbS⟩
            rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem haS, hSc]
            omega⟩⟩
        invFun := fun ⟨T, hT⟩ =>
          let hT' := Finset.mem_powersetCard.mp hT
          have haT : a ∉ T := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hT'.1 h)).2).1 rfl
          have hbT : b ∉ T := fun h => (Finset.mem_erase.mp (hT'.1 h)).1 rfl
          have haIb : a ∉ insert b T := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact ne_of_lt hab rfl
            · exact haT h'
          ⟨⟨insert a (insert b T), by
            rw [Finset.card_insert_of_notMem haIb, Finset.card_insert_of_notMem hbT, hT'.2]
            omega⟩, Finset.mem_insert_self a _,
              Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
        left_inv := fun ⟨⟨S, hSc⟩, haS, hbS⟩ => by
          apply Subtype.ext; apply Subtype.ext
          ext x
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | ⟨_, _, hx⟩)
            · exact haS
            · exact hbS
            · exact hx
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · by_cases hxb : x = b
              · exact Or.inr (Or.inl hxb)
              · exact Or.inr (Or.inr ⟨hxb, hxa, hx⟩)
        right_inv := fun ⟨T, hT⟩ => by
          apply Subtype.ext
          let hT' := Finset.mem_powersetCard.mp hT
          have haT : a ∉ T := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hT'.1 h)).2).1 rfl
          have hbT : b ∉ T := fun h => (Finset.mem_erase.mp (hT'.1 h)).1 rfl
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxb, hxa, rfl | rfl | hx⟩
            · exact absurd rfl hxa
            · exact absurd rfl hxb
            · exact hx
          · intro hx
            exact ⟨fun h => hbT (h ▸ hx), fun h => haT (h ▸ hx), Or.inr (Or.inr hx)⟩ }
    rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_powersetCard, hrest_card]
  let fibEquiv : ∀ p : {p : Fin d × Fin d // p.1 < p.2},
      {S : Sset // p.1.1 ∈ S.1 ∧ p.1.2 ∈ S.1} ≃ Fin c := fun p =>
    (Fintype.equivFin _).trans (finCongr (hfiber p))
  have hiso : ((FinMultigraph.completeGraph d).smul c).IsIso (FinMultigraph.sum fam) :=
    ⟨Equiv.refl (Fin d),
      { toFun := fun ⟨t, p⟩ => ⟨((fibEquiv p).symm t).1, ⟨p.1, p.2, ((fibEquiv p).symm t).2⟩⟩
        invFun := fun ⟨S, ⟨p, hp, ha, hb⟩⟩ => ⟨fibEquiv ⟨p, hp⟩ ⟨S, ha, hb⟩, ⟨p, hp⟩⟩
        left_inv := fun ⟨t, p⟩ => by simp
        right_inv := fun ⟨S, ⟨p, hp, ha, hb⟩⟩ => by
          have hsig : ∀ (S₁ : Sset) (hS : S₁ = S)
              (h1 : p.1 < p.2 ∧ p.1 ∈ S₁.1 ∧ p.2 ∈ S₁.1),
              (⟨S₁, ⟨p, h1⟩⟩ : Σ S : Sset,
                {q : Fin d × Fin d // q.1 < q.2 ∧ q.1 ∈ S.1 ∧ q.2 ∈ S.1}) =
              ⟨S, ⟨p, hp, ha, hb⟩⟩ := by
            rintro _ rfl _; rfl
          exact hsig _ (by simp) _ },
      fun ⟨_, _⟩ => rfl⟩
  have hSset_card : Fintype.card Sset = d.choose e := by
    have h1 : Fintype.card Sset = (Finset.powersetCard e (Finset.univ : Finset (Fin d))).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
          invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hineq : (c : ℝ) * graphExponent F (FinMultigraph.completeGraph d) ≤
      (d.choose e : ℝ) * graphExponent F (FinMultigraph.completeGraph e) := by
    rw [← lem_power_mult F (FinMultigraph.completeGraph d) hc_pos, graphExponent_iso F hiso]
    calc graphExponent F (FinMultigraph.sum fam)
        ≤ ∑ S : Sset, graphExponent F (fam S) := graphExponent_sum_le F fam
      _ = ∑ _ : Sset, graphExponent F (FinMultigraph.completeGraph e) :=
          Finset.sum_congr rfl fun S _ => hfam_exp S
      _ = (d.choose e : ℝ) * graphExponent F (FinMultigraph.completeGraph e) := by
          simp [hSset_card]
  -- Edge-count identity: `c * d.choose 2 = d.choose e * e.choose 2`.
  have hchoose_id : c * d.choose 2 = d.choose e * e.choose 2 := by
    have hcard_l : Fintype.card (Fin c × {p : Fin d × Fin d // p.1 < p.2}) = c * d.choose 2 := by
      rw [Fintype.card_prod, Fintype.card_fin, card_completeGraph_edges]
    have hcard_r : Fintype.card (Σ S : Sset,
        {p : Fin d × Fin d // p.1 < p.2 ∧ p.1 ∈ S.1 ∧ p.2 ∈ S.1}) = d.choose e * e.choose 2 := by
      rw [Fintype.card_sigma]
      have hS_edges : ∀ S : Sset,
          Fintype.card {p : Fin d × Fin d // p.1 < p.2 ∧ p.1 ∈ S.1 ∧ p.2 ∈ S.1} = e.choose 2 := by
        intro S
        let oe := S.1.orderEmbOfFin S.2
        let f : {p : Fin e × Fin e // p.1 < p.2} →
            {p : Fin d × Fin d // p.1 < p.2 ∧ p.1 ∈ S.1 ∧ p.2 ∈ S.1} :=
          fun ⟨⟨i, j⟩, hij⟩ => ⟨(oe i, oe j), oe.lt_iff_lt.mpr hij,
            Finset.orderEmbOfFin_mem S.1 S.2 i, Finset.orderEmbOfFin_mem S.1 S.2 j⟩
        have hbij : Function.Bijective f := by
          constructor
          · rintro ⟨⟨i₁, j₁⟩, _⟩ ⟨⟨i₂, j₂⟩, _⟩ h
            exact Subtype.ext (Prod.ext (oe.injective (congrArg (fun x => x.1.1) h))
              (oe.injective (congrArg (fun x => x.1.2) h)))
          · rintro ⟨⟨a, b⟩, hab, haS, hbS⟩
            change a ∈ S.1 at haS
            change b ∈ S.1 at hbS
            rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S.1 S.2] at haS hbS
            rcases haS with ⟨i, rfl⟩
            rcases hbS with ⟨j, rfl⟩
            exact ⟨⟨(i, j), oe.lt_iff_lt.mp hab⟩, rfl⟩
        rw [← Fintype.card_congr (Equiv.ofBijective f hbij), card_completeGraph_edges]
      simp [hS_edges, hSset_card]
    rcases hiso with ⟨_, ψ, _⟩
    rw [← hcard_l, ← hcard_r, Fintype.card_congr ψ]
  unfold cliqueEdgeExponent graphEdgeExponent
  rw [card_completeGraph_edges d, card_completeGraph_edges e]
  have hd2_pos : (0 : ℝ) < (d.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ d by omega)
  have he2_pos : (0 : ℝ) < (e.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ e by omega)
  have hc_rpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hcid : (c : ℝ) * (d.choose 2 : ℝ) = (d.choose e : ℝ) * (e.choose 2 : ℝ) := by
    exact_mod_cast hchoose_id
  rw [div_le_div_iff₀ hd2_pos he2_pos]
  have hmul : (c : ℝ) * (graphExponent F (FinMultigraph.completeGraph d) * (e.choose 2 : ℝ)) ≤
      (c : ℝ) * (graphExponent F (FinMultigraph.completeGraph e) * (d.choose 2 : ℝ)) := by
    calc (c : ℝ) * (graphExponent F (FinMultigraph.completeGraph d) * (e.choose 2 : ℝ))
        = (c : ℝ) * graphExponent F (FinMultigraph.completeGraph d) * (e.choose 2 : ℝ) := by ring
      _ ≤ (d.choose e : ℝ) * graphExponent F (FinMultigraph.completeGraph e) * (e.choose 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hineq he2_pos.le
      _ = (d.choose e : ℝ) * (e.choose 2 : ℝ) *
            graphExponent F (FinMultigraph.completeGraph e) := by ring
      _ = (c : ℝ) * (d.choose 2 : ℝ) * graphExponent F (FinMultigraph.completeGraph e) := by
          rw [hcid]
      _ = (c : ℝ) * (graphExponent F (FinMultigraph.completeGraph e) * (d.choose 2 : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul hc_rpos

/-! ### Universal star tensors and Generalized Strassen Upper Bound -/

/-- Every uniform `d`-mode tensor `T : UniformTensor F d n` is a linear restriction of the
star-graph tensor `T_{S_d(u), n}` (`eq:star-restriction`). -/
theorem isRestriction_starGraph {F : Type*} [CommSemiring F] {d n : ℕ}
    (T : UniformTensor F d n) (u : Fin d) :
    IsRestriction T (graphTensor F (FinMultigraph.starGraph d u) n) := by
  let S := FinMultigraph.starGraph d u
  -- Mode `i ≠ u` has `S.Incident i ≃ Unit` (edge `⟨i, hiu⟩`).
  -- Mode `u` has `S.Incident u ≃ {x : Fin d // x ≠ u}` (all `d - 1` edges).
  let M : ∀ i : Fin d, (S.Incident i → Fin n) → Fin n → F := fun i g y =>
    if h : i = u then
      T fun j => if hj : j = u then y else g ⟨⟨j, hj⟩, Or.inl h.symm⟩
    else
      if g ⟨⟨i, h⟩, Or.inr rfl⟩ = y then 1 else 0
  refine ⟨M, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  let gStar : ∀ i : Fin d, S.Incident i → Fin n := fun i e => idx e.1.1
  rw [Finset.sum_eq_single gStar]
  · have hTval : graphTensor F S n gStar = 1 := by
      simp only [graphTensor_apply, gStar, S, FinMultigraph.incU_eq, FinMultigraph.incV_eq]
      simp
    rw [hTval, one_mul, Finset.prod_eq_single u]
    · simp only [M, ↓reduceDIte]
      congr 1; funext j
      by_cases hj : j = u
      · subst hj; simp
      · simp [hj, gStar]
    · intro i _ hne
      simp [M, hne, gStar]
    · intro hm; exact absurd (Finset.mem_univ u) hm
  · intro a _ hne
    by_cases hvalid : ∀ e : {x : Fin d // x ≠ u}, a (S.u e) (S.incU e) = a (S.v e) (S.incV e)
    · -- Since `a` is valid on `S` and `a ≠ gStar`, they must disagree on some `j ≠ u`.
      have hex : ∃ j : Fin d, ∃ hj : j ≠ u, a j ⟨⟨j, hj⟩, Or.inr rfl⟩ ≠ idx j := by
        by_contra hall
        push Not at hall
        apply hne
        funext i ⟨⟨j, hj⟩, hij⟩
        rcases hij with rfl | rfl
        · have hv := hvalid ⟨j, hj⟩
          have h1 : a u ⟨⟨j, hj⟩, Or.inl rfl⟩ = a j ⟨⟨j, hj⟩, Or.inr rfl⟩ := hv
          exact h1.trans (hall j hj)
        · exact hall j hj
      rcases hex with ⟨j, hj, hneJ⟩
      have hprod0 : (∏ i : Fin d, M i (a i) (idx i)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [M, hj, hneJ]
      rw [hprod0, mul_zero]
    · exact mul_eq_zero_of_left
        (ite_eq_right_iff.mpr fun h => absurd h hvalid) _
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Graph-sum identity `eq:star-clique`: `S_d(1) + ⋯ + S_d(d) ≅ 2 • K_d`. -/
theorem starGraph_sum_isIso_two_completeGraph (d : ℕ) :
    (FinMultigraph.sum (FinMultigraph.starGraph d)).IsIso
      ((FinMultigraph.completeGraph d).smul 2) := by
  refine ⟨Equiv.refl (Fin d),
    { toFun := fun ⟨c, ⟨x, hxc⟩⟩ =>
        if h : c < x then (0, ⟨(c, x), h⟩)
        else (1, ⟨(x, c), lt_of_le_of_ne (le_of_not_gt h) hxc⟩)
      invFun := fun ⟨t, ⟨⟨a, b⟩, hab⟩⟩ =>
        if t = 0 then ⟨a, ⟨b, (ne_of_lt hab).symm⟩⟩
        else ⟨b, ⟨a, ne_of_lt hab⟩⟩
      left_inv := fun ⟨c, ⟨x, hxc⟩⟩ => by
        have hsig : ∀ (c' : Fin d) (hc' : c' = c) (h' : x ≠ c'),
            (⟨c', ⟨x, h'⟩⟩ : Σ i : Fin d, {y : Fin d // y ≠ i}) = ⟨c, ⟨x, hxc⟩⟩ := by
          rintro _ rfl _; rfl
        by_cases h : c < x
        · simp only [h, ↓reduceDIte, ↓reduceIte]
          exact hsig _ (by simp [h]) _
        · simp only [h, ↓reduceDIte, one_ne_zero, ↓reduceIte]
          exact hsig _ (by simp [h]) _
      right_inv := fun ⟨t, ⟨⟨a, b⟩, hab⟩⟩ => by
        fin_cases t
        · simp [hab]
        · have hnot : ¬ b < a := not_lt.mpr hab.le
          simp [hnot] },
    fun ⟨c, ⟨x, hxc⟩⟩ => by
      by_cases h : c < x
      · simp [h]
      · simp [h, Sym2.eq_swap]⟩

/-- `T^{⊗ d}` is a linear restriction of `T_{∑_u S_d(u), n}` (`eq:generic-projection`). -/
theorem isRestriction_kronPow_starGraph_sum {F : Type*} [CommSemiring F] {d n : ℕ}
    (T : UniformTensor F d n) :
    IsRestriction (T.kronPow d)
      (graphTensor F (FinMultigraph.sum (FinMultigraph.starGraph d)) n) := by
  let sumS := FinMultigraph.sum (FinMultigraph.starGraph d)
  have hres : ∀ u : Fin d,
      IsRestriction T (graphTensor F (FinMultigraph.starGraph d u) n) :=
    fun u => isRestriction_starGraph T u
  choose M hM using hres
  refine ⟨fun i g y => ∏ u : Fin d, M u i (fun e => g ⟨⟨u, e.1⟩, e.2⟩) (y u), ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  let eIdx : (∀ i : Fin d, sumS.Incident i → Fin n) ≃
      (∀ u : Fin d, ∀ i : Fin d, (FinMultigraph.starGraph d u).Incident i → Fin n) :=
    { toFun := fun a u i e => a i ⟨⟨u, e.1⟩, e.2⟩
      invFun := fun b i ⟨⟨u, e⟩, he⟩ => b u i ⟨e, he⟩
      left_inv := fun a => by funext i ⟨⟨u, e⟩, he⟩; rfl
      right_inv := fun b => by funext u i ⟨e, he⟩; rfl }
  have hprodG : ∀ a : (∀ i : Fin d, sumS.Incident i → Fin n),
      graphTensor F sumS n a =
        ∏ u : Fin d, graphTensor F (FinMultigraph.starGraph d u) n (eIdx a u) := by
    intro a
    simp only [graphTensor_apply]
    split_ifs with h
    · refine (Finset.prod_eq_one fun u _ => ?_).symm
      have hu : ∀ e : {x : Fin d // x ≠ u},
          eIdx a u ((FinMultigraph.starGraph d u).u e) ((FinMultigraph.starGraph d u).incU e) =
          eIdx a u ((FinMultigraph.starGraph d u).v e) ((FinMultigraph.starGraph d u).incV e) :=
        fun e => h ⟨u, e⟩
      exact ite_eq_left_iff.mpr fun hnot => absurd hu hnot
    · push Not at h
      rcases h with ⟨⟨u, e⟩, hue⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      have hnot : ¬ ∀ e' : {x : Fin d // x ≠ u},
          eIdx a u ((FinMultigraph.starGraph d u).u e') ((FinMultigraph.starGraph d u).incU e') =
          eIdx a u ((FinMultigraph.starGraph d u).v e') ((FinMultigraph.starGraph d u).incV e') :=
        fun hall => hue (hall e)
      exact ite_eq_right_iff.mpr fun hall => absurd hall hnot
  symm
  let g : (u : Fin d) → (∀ i : Fin d, (FinMultigraph.starGraph d u).Incident i → Fin n) → F :=
    fun u bu => graphTensor F (FinMultigraph.starGraph d u) n bu *
      ∏ i : Fin d, M u i (bu i) (idx i u)
  have h1 : ∑ a, graphTensor F sumS n a *
        ∏ i : Fin d, ∏ u : Fin d, M u i (fun e => a i ⟨⟨u, e.1⟩, e.2⟩) (idx i u) =
      ∑ b : (∀ u : Fin d, ∀ i : Fin d, (FinMultigraph.starGraph d u).Incident i → Fin n),
        ∏ u : Fin d, g u (b u) := by
    refine Fintype.sum_equiv eIdx _ _ fun a => ?_
    dsimp only [g, eIdx, Equiv.coe_fn_mk]
    rw [hprodG a, Finset.prod_comm, ← Finset.prod_mul_distrib]
    rfl
  have h2 : (∑ b : (∀ u : Fin d, ∀ i : Fin d, (FinMultigraph.starGraph d u).Incident i → Fin n),
        ∏ u : Fin d, g u (b u)) =
      ∏ u : Fin d, ∑ bu : (∀ i : Fin d, (FinMultigraph.starGraph d u).Incident i → Fin n),
        g u bu :=
    (Fintype.prod_sum g).symm
  have h3 : (∏ u : Fin d, ∑ bu, g u bu) = T.kronPow d idx := by
    refine Finset.prod_congr rfl fun u _ => ?_
    have hu := (congrFun (hM u) (fun i => idx i u)).symm
    simp only [Tensor.restrict_apply] at hu
    refine (Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl).trans hu
  exact h1.trans (h2.trans h3)

/-- Asymptotic rank satisfies `R̃(T^{⊗ d}) = R̃(T)^d` for `1 ≤ d`. -/
theorem asympRank_kronPow {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) {d : ℕ} (hd : 1 ≤ d) :
    asympRank (T.kronPow d) = (asympRank T) ^ d := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsub : Filter.Tendsto (fun k : ℕ =>
      ((tensorRank (T.kronPow (d * k)) : ℝ) ^ ((d * k : ℕ) : ℝ)⁻¹) ^ d)
      Filter.atTop (nhds ((asympRank T) ^ d)) := by
    have hmul : Filter.Tendsto (fun k : ℕ => d * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by nlinarith⟩
    exact ((tendsto_asympRank T).comp hmul).pow d
  have hEq : ∀ k : ℕ, 1 ≤ k →
      (tensorRank ((T.kronPow d).kronPow k) : ℝ) ^ (k : ℝ)⁻¹ =
        ((tensorRank (T.kronPow (d * k)) : ℝ) ^ ((d * k : ℕ) : ℝ)⁻¹) ^ d := by
    intro k hk
    have hiso : IsEquiv ((T.kronPow d).kronPow k) (T.kronPow (d * k)) := by
      let eIdx : Fin (d * k) ≃ (Fin k × Fin d) :=
        (finCongr (mul_comm d k)).trans finProdFinEquiv.symm
      refine ⟨Equiv.refl ι, fun i =>
        { toFun := fun f t s => f (eIdx.symm (t, s))
          invFun := fun g m => g (eIdx m).1 (eIdx m).2
          left_inv := fun f => by funext m; simp
          right_inv := fun g => by
            funext t s; dsimp only; rw [Equiv.apply_symm_apply] }, fun idx => ?_⟩
      simp only [Tensor.kronPow_apply, Equiv.refl_apply]
      rw [← Fintype.prod_prod_type']
      refine Fintype.prod_equiv eIdx.symm
        (fun p : Fin k × Fin d => T fun i => idx i p.1 p.2)
        (fun m : Fin (d * k) => T fun i => idx i (eIdx m).1 (eIdx m).2)
        fun ⟨t, s⟩ => ?_
      congr 1; funext i
      simp only [Equiv.apply_symm_apply]
    rw [tensorRank_eq_of_isEquiv hiso, ← Real.rpow_natCast _ d,
      ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul, mul_inv, mul_comm (d : ℝ)⁻¹,
      mul_assoc, inv_mul_cancel₀ hdpos.ne', mul_one]
  have htend : Filter.Tendsto
      (fun k : ℕ => (tensorRank ((T.kronPow d).kronPow k) : ℝ) ^ (k : ℝ)⁻¹)
      Filter.atTop (nhds ((asympRank T) ^ d)) :=
    hsub.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk => (hEq k hk).symm⟩)
  exact tendsto_nhds_unique (tendsto_asympRank (T.kronPow d)) htend

/-- Lemma 3.12 (`lem:strassen-generalized`): for any `d ≥ 3`, `n ≥ 1`, and any `d`-mode tensor
`T ∈ (F^n)^{⊗ d}`, we have `R̃(T) ≤ n^{(d - 1) τ(d)}`. -/
theorem lem_strassen_generalized {F : Type*} [CommSemiring F] {d n : ℕ}
    (hd : 3 ≤ d) (hn : 1 ≤ n) (T : UniformTensor F d n) :
    asympRank T ≤ (n : ℝ) ^ (((d : ℝ) - 1) * cliqueEdgeExponent F d) := by
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hTd_le : asympRank (T.kronPow d) ≤
      asympRank (graphTensor F (FinMultigraph.completeGraph d) (n ^ 2)) := by
    have h1 := asympRank_le_of_isRestriction (isRestriction_kronPow_starGraph_sum T)
    have h2 : asympRank (graphTensor F (FinMultigraph.sum (FinMultigraph.starGraph d)) n) =
        asympRank (graphTensor F (FinMultigraph.completeGraph d) (n ^ 2)) := by
      have heq : IsEquiv (graphTensor F (FinMultigraph.sum (FinMultigraph.starGraph d)) n)
          (graphTensor F (FinMultigraph.completeGraph d) (n ^ 2)) :=
        (lem_graph_tensor_iso F (starGraph_sum_isIso_two_completeGraph d) n).trans
          (rem_sum_rule F (FinMultigraph.completeGraph d) 2 n)
      refine tendsto_nhds_unique (tendsto_asympRank _) ?_
      have hr : ∀ k : ℕ,
          tensorRank ((graphTensor F (FinMultigraph.sum (FinMultigraph.starGraph d)) n).kronPow k) =
            tensorRank ((graphTensor F (FinMultigraph.completeGraph d) (n ^ 2)).kronPow k) := by
        intro k
        refine tensorRank_eq_of_isEquiv ?_
        rcases heq with ⟨φ, eX, hval⟩
        refine ⟨φ, fun j =>
          { toFun := fun f t => eX j (f t)
            invFun := fun g t => (eX j).symm (g t)
            left_inv := fun f => by funext t; simp
            right_inv := fun g => by funext t; simp }, fun idx => ?_⟩
        simp only [Tensor.kronPow_apply]
        exact Finset.prod_congr rfl fun t _ => hval (fun i => idx i t)
      simpa only [hr] using tendsto_asympRank
        (graphTensor F (FinMultigraph.completeGraph d) (n ^ 2))
    rwa [← h2]
  have hpow : (asympRank T) ^ d ≤
      ((n : ℝ) ^ (((d : ℝ) - 1) * cliqueEdgeExponent F d)) ^ d := by
    rw [← asympRank_kronPow T hd1]
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hle := hTd_le.trans (asympRank_graphTensor_le F (FinMultigraph.completeGraph d) hn2)
    refine hle.trans (le_of_eq ?_)
    have hchoose : (2 : ℝ) * ((d.choose 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      have hnat : 2 * d.choose 2 = d * (d - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
      rw [← hsub]
      exact_mod_cast hnat
    have htau : graphExponent F (FinMultigraph.completeGraph d) =
        ((d.choose 2 : ℕ) : ℝ) * cliqueEdgeExponent F d := by
      unfold cliqueEdgeExponent graphEdgeExponent
      rw [card_completeGraph_edges]
      have hpos : ((d.choose 2 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show 2 ≤ d by omega)).ne'
      field_simp
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnpos.le,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hnpos.le, htau, Nat.cast_ofNat, ← mul_assoc,
      hchoose]
    ring_nf
  have hnonneg : 0 ≤ asympRank T := asympRank_nonneg T
  have hrhs_nonneg : 0 ≤ (n : ℝ) ^ (((d : ℝ) - 1) * cliqueEdgeExponent F d) :=
    Real.rpow_nonneg hnpos.le _
  have hrpow := Real.rpow_le_rpow (pow_nonneg hnonneg d) hpow (inv_nonneg.mpr hdpos.le)
  rw [← Real.rpow_natCast (asympRank T) d, ← Real.rpow_mul hnonneg,
    mul_inv_cancel₀ hdpos.ne', Real.rpow_one,
    ← Real.rpow_natCast _ d, ← Real.rpow_mul hrhs_nonneg,
    mul_inv_cancel₀ hdpos.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- Theorem 3.10 (`thm:strassen`, Strassen 1988): for any `3`-mode tensor `T ∈ (F^n)^{⊗ 3}`
with `n ≥ 1`, `R̃(T) ≤ n^{2 ω / 3}`. -/
theorem thm_strassen {F : Type*} [CommSemiring F] {n : ℕ} (hn : 1 ≤ n)
    (T : UniformTensor F 3 n) :
    asympRank T ≤ (n : ℝ) ^ (2 * matMulExp F / 3) := by
  have h := lem_strassen_generalized (by decide : 3 ≤ 3) hn T
  rw [cliqueEdgeExponent_three] at h
  convert h using 2
  ring

/-- Remark 3.13 (`rem:strassen`): `τ(d) ≥ 1/2` for all `d ≥ 4` over any field `F`, witnessed by
the `k`-matching tensors `T_{H_k, n}` (`ex:matching`). -/
theorem cliqueEdgeExponent_ge_half {F : Type*} [Field F] {d : ℕ} (hd : 4 ≤ d) :
    (1 : ℝ) / 2 ≤ cliqueEdgeExponent F d := by
  -- Use `k = d` (so `2k = 2d ≥ d ≥ 4` modes) and monotonicity `τ(2d) ≤ τ(d)`.
  have hmono : cliqueEdgeExponent F (2 * d) ≤ cliqueEdgeExponent F d :=
    cliqueEdgeExponent_antitone F (by omega) (by omega)
  let H := FinMultigraph.matchingGraph d
  -- Identify `T_{H_d, 2}` as a uniform `(2d)`-mode tensor `UniformTensor F (2 * d) 2`.
  let eBool : Fin 2 ≃ Bool :=
    { toFun := fun i => i == 1
      invFun := fun b => if b then 1 else 0
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  let eV : Fin (2 * d) ≃ (Fin d × Bool) :=
    (finCongr (mul_comm 2 d)).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) eBool))
  let incUniq : ∀ x : Fin d × Bool, Unique (H.Incident x) := fun ⟨i, b⟩ =>
    { default := ⟨i, by cases b <;> simp [H]⟩
      uniq := fun ⟨e, he⟩ => by
        apply Subtype.ext
        cases b <;> simpa [H] using he }
  let T : UniformTensor F (2 * d) 2 := fun idx =>
    graphTensor F H 2 fun x _ => idx (eV.symm x)
  have heq : IsEquiv T (graphTensor F H 2) :=
    ⟨eV.symm, fun x =>
      { toFun := fun g => g (incUniq x).default
        invFun := fun a _ => a
        left_inv := fun g => by funext e; rw [(incUniq x).uniq e]
        right_inv := fun _ => rfl },
      fun _ => rfl⟩
  have hAR : asympRank T = (2 : ℝ) ^ d := by
    have hEq_k : ∀ k : ℕ,
        tensorRank (T.kronPow k) = tensorRank ((graphTensor F H 2).kronPow k) := by
      intro k
      rcases heq with ⟨φ, eX, hval⟩
      refine tensorRank_eq_of_isEquiv ⟨φ, fun j =>
        { toFun := fun f t => eX j (f t)
          invFun := fun g t => (eX j).symm (g t)
          left_inv := fun f => by funext t; simp
          right_inv := fun g => by funext t; simp }, fun idx => ?_⟩
      simp only [Tensor.kronPow_apply]
      exact Finset.prod_congr rfl fun t _ => hval (fun i => idx i t)
    have hH2 : asympRank (graphTensor F H 2) = (2 : ℝ) ^ d := by
      simpa using ex_matching_asympRank (F := F) d 2
    have ht : Filter.Tendsto (fun k : ℕ => (tensorRank (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹)
        Filter.atTop (nhds ((2 : ℝ) ^ d)) := by
      have ht0 := tendsto_asympRank (graphTensor F H 2)
      rw [hH2] at ht0
      simpa only [hEq_k] using ht0
    exact tendsto_nhds_unique (tendsto_asympRank T) ht
  have hub := lem_strassen_generalized (by omega : 3 ≤ 2 * d) (by omega : 1 ≤ 2) T
  rw [hAR, ← Real.rpow_natCast (2 : ℝ) d] at hub
  have hexp : (d : ℝ) ≤ (((2 * d : ℕ) : ℝ) - 1) * cliqueEdgeExponent F (2 * d) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hub
  have h2d : (((2 * d : ℕ) : ℝ) - 1) = 2 * (d : ℝ) - 1 := by push_cast; ring
  rw [h2d] at hexp
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have h2d_pos : 0 < 2 * (d : ℝ) - 1 := by linarith
  have hge : (1 : ℝ) / 2 ≤ cliqueEdgeExponent F (2 * d) := by
    have h1 : (2 * (d : ℝ) - 1) * ((1 : ℝ) / 2) ≤ (d : ℝ) := by linarith
    nlinarith
  exact hge.trans hmono

end Papers.arxiv_2602_11975
