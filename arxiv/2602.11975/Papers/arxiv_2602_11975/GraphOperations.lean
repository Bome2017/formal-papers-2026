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

public import Papers.arxiv_2602_11975.GraphTensors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Tensor Operations (Appendix A)

Isomorphism equivalence, length monotonicity (`lem:graph-tensor-length`), subgraph projection
(`lem:graph-tensor-subgraph`), topological subgraph projection
(`lem:graph-tensor-topological-subgraph`), and vertex-subset contraction complexity
(`lem:contraction`) with counterexample to `|U| n^{a(U)}` and sharp `(|U| + 1) n^{a(U)}` bound.
-/

public section

namespace Papers.arxiv_2602_11975

open Finset

/-! ### Appendix A: Isomorphism, length, subgraph, topological subgraph, and contraction -/

/-- Appendix A, Lemma A.1: Isomorphic multigraphs have equivalent graph tensors. -/
theorem lem_graph_tensor_iso (F : Type*) [Semiring F] {V₁ E₁ V₂ E₂ : Type*}
    [Fintype E₁] [Fintype E₂]
    {G : FinMultigraph V₁ E₁} {H : FinMultigraph V₂ E₂} (h : G.IsIso H) (n : ℕ) :
    IsEquiv (graphTensor F G n) (graphTensor F H n) := by
  rcases h with ⟨φ, ψ, hE⟩
  have hmem : ∀ (x : V₁) (e : E₁),
      (G.u e = x ∨ G.v e = x) ↔ (H.u (ψ e) = φ x ∨ H.v (ψ e) = φ x) := by
    intro x e
    have h1 : φ x ∈ s(φ (G.u e), φ (G.v e)) ↔ φ x ∈ s(H.u (ψ e), H.v (ψ e)) := by rw [hE e]
    simp only [Sym2.mem_iff, φ.injective.eq_iff] at h1
    tauto
  let incEquiv : ∀ x : V₁, G.Incident x ≃ H.Incident (φ x) := fun x =>
    { toFun := fun e => ⟨ψ e.1, (hmem x e.1).mp e.2⟩
      invFun := fun e => ⟨ψ.symm e.1, (hmem x (ψ.symm e.1)).mpr (by simpa using e.2)⟩
      left_inv := fun ⟨e, _⟩ => by apply Subtype.ext; simp
      right_inv := fun ⟨e, _⟩ => by apply Subtype.ext; simp }
  let eX : ∀ y : V₂, (H.Incident y → Fin n) ≃ (G.Incident (φ.symm y) → Fin n) := fun y =>
    { toFun := fun g e => g ⟨ψ e.1, by
        have := (hmem (φ.symm y) e.1).mp e.2
        simpa using this⟩
      invFun := fun g e => g ⟨ψ.symm e.1, (hmem (φ.symm y) (ψ.symm e.1)).mpr (by simpa using e.2)⟩
      left_inv := fun g => by
        funext ⟨e, he⟩
        have hEq : (⟨ψ (ψ.symm e), by
            have := (hmem (φ.symm y) (ψ.symm e)).mp
              ((hmem (φ.symm y) (ψ.symm e)).mpr (by simpa using he))
            simpa using this⟩ : H.Incident y) = ⟨e, he⟩ := Subtype.ext (Equiv.apply_symm_apply ψ e)
        exact congrArg g hEq
      right_inv := fun g => by
        funext ⟨e, he⟩
        have hEq : (⟨ψ.symm (ψ e),
            (hmem (φ.symm y) (ψ.symm (ψ e))).mpr (by
              have := (hmem (φ.symm y) e).mp he
              simpa using this)⟩ : G.Incident (φ.symm y)) = ⟨e, he⟩ :=
          Subtype.ext (Equiv.symm_apply_apply ψ e)
        exact congrArg g hEq }
  refine ⟨φ.symm, eX, fun idx => ?_⟩
  simp only [graphTensor_apply]
  have hiff :
      (∀ e : E₁, idx (G.u e) (G.incU e) = idx (G.v e) (G.incV e)) ↔
      (∀ e' : E₂,
        (eX (H.u e')).symm (idx (φ.symm (H.u e'))) (H.incU e') =
        (eX (H.v e')).symm (idx (φ.symm (H.v e'))) (H.incV e')) := by
    have hstep : ∀ e : E₁,
        (idx (G.u e) (G.incU e) = idx (G.v e) (G.incV e)) ↔
        ((eX (H.u (ψ e))).symm (idx (φ.symm (H.u (ψ e)))) (H.incU (ψ e)) =
         (eX (H.v (ψ e))).symm (idx (φ.symm (H.v (ψ e)))) (H.incV (ψ e))) := by
      intro e
      have hpair := Sym2.eq_iff.mp (hE e)
      have hlookup : ∀ (y₁ y₂ : V₁) (_ : y₁ = y₂) (he₁ : G.Incident y₁) (he₂ : G.Incident y₂),
          he₁.1 = he₂.1 → idx y₁ he₁ = idx y₂ he₂ := by
        rintro _ _ rfl ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hEq
        dsimp only at hEq
        subst hEq
        rfl
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hu' : φ.symm (H.u (ψ e)) = G.u e := by rw [← hu, Equiv.symm_apply_apply]
        have hv' : φ.symm (H.v (ψ e)) = G.v e := by rw [← hv, Equiv.symm_apply_apply]
        change _ ↔ idx (φ.symm (H.u (ψ e))) _ = idx (φ.symm (H.v (ψ e))) _
        rw [hlookup _ _ hu' _ (G.incU e) (Equiv.symm_apply_apply ψ e),
          hlookup _ _ hv' _ (G.incV e) (Equiv.symm_apply_apply ψ e)]
      · have hu' : φ.symm (H.u (ψ e)) = G.v e := by rw [← hv, Equiv.symm_apply_apply]
        have hv' : φ.symm (H.v (ψ e)) = G.u e := by rw [← hu, Equiv.symm_apply_apply]
        change _ ↔ idx (φ.symm (H.u (ψ e))) _ = idx (φ.symm (H.v (ψ e))) _
        rw [hlookup _ _ hu' _ (G.incV e) (Equiv.symm_apply_apply ψ e),
          hlookup _ _ hv' _ (G.incU e) (Equiv.symm_apply_apply ψ e), eq_comm]
    constructor
    · intro h e'
      have h' := (hstep (ψ.symm e')).mp (h (ψ.symm e'))
      rw [Equiv.apply_symm_apply] at h'
      exact h'
    · intro h e
      exact (hstep e).mpr (h (ψ e))
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Length monotonicity as a linear restriction: if `m ≤ n`, then `T_{G, m} ≤ T_{G, n}`
(hence `R(T_{G, m}) ≤ R(T_{G, n})`). -/
theorem isRestriction_graphTensor_length (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FinMultigraph V E) {m n : ℕ} (hmn : m ≤ n) :
    IsRestriction (graphTensor F G m) (graphTensor F G n) := by
  let castG : ∀ x : V, (G.Incident x → Fin m) → (G.Incident x → Fin n) :=
    fun _ g e => Fin.castLE hmn (g e)
  refine ⟨fun x h g => if h = castG x g then 1 else 0, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  rw [Finset.sum_eq_single (fun x => castG x (idx x))]
  · have hprod : (∏ x : V, if castG x (idx x) = castG x (idx x) then (1 : F) else 0) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp
    rw [hprod, mul_one]
    simp only [graphTensor_apply, castG]
    have hiff :
        (∀ e : E, Fin.castLE hmn (idx (G.u e) (G.incU e)) =
          Fin.castLE hmn (idx (G.v e) (G.incV e))) ↔
        (∀ e : E, idx (G.u e) (G.incU e) = idx (G.v e) (G.incV e)) := by
      constructor
      · intro h e; exact Fin.castLE_injective hmn (h e)
      · intro h e; rw [h e]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h2) h1
    · rfl
  · intro u _ hne
    have ⟨x, hx⟩ : ∃ x : V, u x ≠ castG x (idx x) := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx]), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Appendix A, Lemma A.2 (`lem:graph-tensor-length`):
if `m ≤ n`, then `T_{G, m} ⪯_proj T_{G, n}`. -/
theorem lem_graph_tensor_length (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FinMultigraph V E) {m n : ℕ} (hmn : m ≤ n) :
    IsProjection (graphTensor F G m) (graphTensor F G n) := by
  let σ : SimpleSub F (fun x : V => G.Incident x → Fin m) (fun x : V => G.Incident x → Fin n) :=
    fun ⟨x, g⟩ =>
      if h : ∀ e : G.Incident x, (g e).1 < m then
        Sum.inr ⟨x, fun e => ⟨(g e).1, h e⟩⟩
      else
        Sum.inl (0 : F)
  refine ⟨σ, fun y g₁ g₂ x₁ x₂ h₁ h₂ hs₁ hs₂ => ?_, ?_⟩
  · dsimp only [σ] at hs₁ hs₂
    split_ifs at hs₁ hs₂; simp_all
  rw [toMvPolynomial_graphTensor, toMvPolynomial_graphTensor, applySimpleSub_eq_eval₂]
  rw [MvPolynomial.eval₂_sum]
  let S : Finset (E → Fin n) := Finset.univ.filter fun f => ∀ e : E, (f e).1 < m
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_bij (s := S) (t := Finset.univ)
      (fun (f : E → Fin n) hf =>
        fun e => (⟨(f e).1, (Finset.mem_filter.mp hf).2 e⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ hf₁ f₂ hf₂ h => funext fun e =>
        Fin.ext (congrArg (fun x : Fin m => x.1) (congrFun h e)))
      (fun f _ => ⟨fun e => Fin.castLE hmn (f e),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => (f e).2⟩,
        funext fun e => Fin.ext rfl⟩)
      (fun f hf => ?_)
    have hltAll := (Finset.mem_filter.mp hf).2
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [MvPolynomial.eval₂_X]
    have hlt : ∀ e : G.Incident x, (f e.1).1 < m := fun e => hltAll e.1
    dsimp only [σ]
    split_ifs
    rfl
  · intro f _ hf
    have hex : ∃ e : E, ¬ (f e).1 < m := by
      by_contra hall; push Not at hall
      exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hall⟩)
    rcases hex with ⟨e, he⟩
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (G.u e)) ?_
    rw [MvPolynomial.eval₂_X]
    have hnot : ¬ ∀ e' : G.Incident (G.u e), (f e'.1).1 < m := fun h => he (h (G.incU e))
    simp only [σ, hnot, ↓reduceDIte, Sum.elim_inl, map_zero]

/-- Appendix A, Lemma A.3 (`lem:graph-tensor-subgraph`): if `H` is a subgraph of `G` and `1 ≤ n`,
then `T_{H, n} ⪯_proj T_{G, n}`. -/
theorem lem_graph_tensor_subgraph (F : Type*) [CommSemiring F] {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
    {H : FinMultigraph V₁ E₁} {G : FinMultigraph V₂ E₂} (hHG : H.IsSubgraph G)
    {n : ℕ} (hn : 1 ≤ n) :
    IsProjection (graphTensor F H n) (graphTensor F G n) := by
  classical
  rcases hHG with ⟨φ, ψ, hE⟩
  let d0 : Fin n := ⟨0, hn⟩
  have hmem : ∀ (x : V₁) (e : E₁),
      (H.u e = x ∨ H.v e = x) ↔ (G.u (ψ e) = φ x ∨ G.v (ψ e) = φ x) := by
    intro x e
    have h1 : φ x ∈ s(φ (H.u e), φ (H.v e)) ↔ φ x ∈ s(G.u (ψ e), G.v (ψ e)) := by rw [hE e]
    simp only [Sym2.mem_iff, φ.injective.eq_iff] at h1
    tauto
  have hmem_range : ∀ (e₁ : E₁),
      (∃ x : V₁, φ x = G.u (ψ e₁)) ∧ (∃ x : V₁, φ x = G.v (ψ e₁)) := by
    intro e₁
    have hpair := Sym2.eq_iff.mp (hE e₁)
    rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨⟨H.u e₁, hu⟩, ⟨H.v e₁, hv⟩⟩
    · exact ⟨⟨H.v e₁, hv⟩, ⟨H.u e₁, hu⟩⟩
  let σ : SimpleSub F (fun x : V₁ => H.Incident x → Fin n)
      (fun y : V₂ => G.Incident y → Fin n) :=
    fun ⟨y, g⟩ =>
      if hy : ∃ x : V₁, φ x = y then
        let x := Classical.choose hy
        if hg : ∀ e : G.Incident y, (∀ e₁ : E₁, ψ e₁ ≠ e.1) → g e = d0 then
          Sum.inr ⟨x, fun e₁ => g ⟨ψ e₁.1, by
            rw [← Classical.choose_spec hy]; exact (hmem x e₁.1).mp e₁.2⟩⟩
        else
          Sum.inl (0 : F)
      else
        if hg : ∀ e : G.Incident y, g e = d0 then Sum.inl (1 : F) else Sum.inl (0 : F)
  refine ⟨σ, fun y g₁ g₂ x₁ x₂ h₁ h₂ hs₁ hs₂ => ?_, ?_⟩
  · dsimp only [σ] at hs₁ hs₂
    split_ifs at hs₁ hs₂; simp_all
  rw [toMvPolynomial_graphTensor, toMvPolynomial_graphTensor, applySimpleSub_eq_eval₂,
    MvPolynomial.eval₂_sum]
  let S : Finset (E₂ → Fin n) := Finset.univ.filter fun f =>
    ∀ e : E₂, (∀ e₁ : E₁, ψ e₁ ≠ e) → f e = d0
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · apply Finset.sum_bij (fun (f : E₂ → Fin n) _ => fun e₁ : E₁ => f (ψ e₁))
    · exact fun _ _ => Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ h
      have hS₁ := (Finset.mem_filter.mp hf₁).2
      have hS₂ := (Finset.mem_filter.mp hf₂).2
      funext e
      by_cases hex : ∃ e₁ : E₁, ψ e₁ = e
      · rcases hex with ⟨e₁, rfl⟩
        exact congrFun h e₁
      · have hne : ∀ e₁ : E₁, ψ e₁ ≠ e := fun e₁ he₁ => hex ⟨e₁, he₁⟩
        exact (hS₁ e hne).trans (hS₂ e hne).symm
    · intro f _
      refine ⟨fun e => if he : ∃ e₁ : E₁, ψ e₁ = e then f (Classical.choose he) else d0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e hne => by
          have hnot : ¬ ∃ e₁ : E₁, ψ e₁ = e := fun ⟨e₁, he₁⟩ => hne e₁ he₁
          simp [hnot]⟩,
        funext fun e₁ => by
          have hex : ∃ e' : E₁, ψ e' = ψ e₁ := ⟨e₁, rfl⟩
          have hch : Classical.choose hex = e₁ := ψ.injective (Classical.choose_spec hex)
          simp only [hex, ↓reduceDIte, hch]⟩
    · intro f hf
      have hS := (Finset.mem_filter.mp hf).2
      rw [MvPolynomial.eval₂_prod]
      have hprod_out : ∀ y : V₂, (¬ ∃ x : V₁, φ x = y) →
          MvPolynomial.eval₂ MvPolynomial.C (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (σ v))
            (MvPolynomial.X ⟨y, fun e : G.Incident y => f e.1⟩) = 1 := by
        intro y hy
        rw [MvPolynomial.eval₂_X]
        have hall0 : ∀ e : G.Incident y, f e.1 = d0 := fun e => hS e.1 fun e₁ he₁ => by
          rcases e.2 with hu | hv
          · rw [← he₁] at hu; exact hy (hu ▸ (hmem_range e₁).1)
          · rw [← he₁] at hv; exact hy (hv ▸ (hmem_range e₁).2)
        simp only [σ, hy, ↓reduceDIte]
        split_ifs
        simp
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image φ))]
      · rw [Finset.prod_image (fun a _ b _ h => φ.injective h)]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [MvPolynomial.eval₂_X]
        have hy : ∃ x' : V₁, φ x' = φ x := ⟨x, rfl⟩
        have hch : Classical.choose hy = x := φ.injective (Classical.choose_spec hy)
        have hall0 : ∀ e : G.Incident (φ x), (∀ e₁ : E₁, ψ e₁ ≠ e.1) → f e.1 = d0 :=
          fun e hne => hS e.1 hne
        simp only [σ, hy, ↓reduceDIte]
        split_ifs with hg
        · simp only [Sum.elim_inr]
          congr 1
          have hsig : ∀ (x' : V₁) (_ : x' = x) (g' : H.Incident x' → Fin n),
              (∀ e₁ : H.Incident x', g' e₁ = f (ψ e₁.1)) →
              (⟨x', g'⟩ : Σ a : V₁, H.Incident a → Fin n) = ⟨x, fun e₁ => f (ψ e₁.1)⟩ := by
            rintro _ rfl g' hg'
            exact Sigma.ext rfl (heq_of_eq (funext hg'))
          exact hsig _ hch _ fun _ => rfl
        · exact absurd hall0 hg
      · intro y _ hy
        have hnot : ¬ ∃ x : V₁, φ x = y := fun ⟨x, hx⟩ =>
          hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
        exact hprod_out y hnot
  · intro f _ hf
    have hex : ∃ e : E₂, (∀ e₁ : E₁, ψ e₁ ≠ e) ∧ f e ≠ d0 := by
      by_contra hall; push Not at hall
      exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hall⟩)
    rcases hex with ⟨e, hne, hfd⟩
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (G.u e)) ?_
    rw [MvPolynomial.eval₂_X]
    by_cases hy : ∃ x : V₁, φ x = G.u e
    · have hnot : ¬ ∀ e' : G.Incident (G.u e), (∀ e₁ : E₁, ψ e₁ ≠ e'.1) → f e'.1 = d0 :=
        fun h => hfd (h (G.incU e) hne)
      simp only [σ, hy, hnot, ↓reduceDIte, Sum.elim_inl, map_zero]
    · have hnot : ¬ ∀ e' : G.Incident (G.u e), f e'.1 = d0 :=
        fun h => hfd (h (G.incU e))
      simp only [σ, hy, hnot, ↓reduceDIte, Sum.elim_inl, map_zero]

/-- One-step edge subdivision gives a projection `T_{G, n} ⪯_proj T_{G.subdivideOne e₀, n}`. -/
theorem lem_graph_tensor_subdivideOne (F : Type*) [CommSemiring F] {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FinMultigraph V E) (e₀ : E) (n : ℕ) :
    IsProjection (graphTensor F G n) (graphTensor F (G.subdivideOne e₀) n) := by
  let G' := G.subdivideOne e₀
  let incMap : ∀ (x : V), G.Incident x → G'.Incident (some x) := fun x ⟨e, he⟩ =>
    if h : e = e₀ then
      if hu : G.u e₀ = x then
        ⟨.inr false, Or.inl (by simp [G', hu])⟩
      else
        ⟨.inr true, Or.inl (by
          have hv : G.v e₀ = x := by subst h; exact he.resolve_left hu
          simp [G', hv])⟩
    else
      ⟨.inl ⟨e, h⟩, by
        rcases he with hu | hv
        · exact Or.inl (by simp [G', hu])
        · exact Or.inr (by simp [G', hv])⟩
  let σ : SimpleSub F (fun x : V => G.Incident x → Fin n)
      (fun y : Option V => G'.Incident y → Fin n) :=
    fun ⟨y, g⟩ =>
      match y with
      | none =>
        if g ⟨.inr false, Or.inr rfl⟩ = g ⟨.inr true, Or.inr rfl⟩ then
          Sum.inl (1 : F)
        else
          Sum.inl (0 : F)
      | some x =>
        Sum.inr ⟨x, fun e => g (incMap x e)⟩
  refine ⟨σ, fun y g₁ g₂ x₁ x₂ h₁ h₂ hs₁ hs₂ => ?_, ?_⟩
  · cases y with
    | none => dsimp only [σ] at hs₁; split_ifs at hs₁
    | some x =>
      simp only [σ, Sum.inr.injEq, Sigma.mk.injEq] at hs₁ hs₂
      exact hs₁.1.symm.trans hs₂.1
  rw [toMvPolynomial_graphTensor, toMvPolynomial_graphTensor, applySimpleSub_eq_eval₂,
    MvPolynomial.eval₂_sum]
  let S : Finset (({e : E // e ≠ e₀} ⊕ Bool) → Fin n) :=
    Finset.univ.filter fun f => f (.inr false) = f (.inr true)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · apply Finset.sum_bij
      (fun (f : ({e : E // e ≠ e₀} ⊕ Bool) → Fin n) _ =>
        fun e : E => if h : e = e₀ then f (.inr false) else f (.inl ⟨e, h⟩))
    · exact fun _ _ => Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ h
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      funext e
      cases e with
      | inl e' =>
        have := congrFun h e'.1
        simpa [e'.2] using this
      | inr b =>
        have h0 : f₁ (.inr false) = f₂ (.inr false) := by simpa using congrFun h e₀
        cases b
        · exact h0
        · exact h1.symm.trans (h0.trans h2)
    · intro f _
      exact ⟨fun e => match e with | .inl e' => f e'.1 | .inr _ => f e₀,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        funext fun e => by by_cases h : e = e₀ <;> simp [h]⟩
    · intro f hf
      have hEq := (Finset.mem_filter.mp hf).2
      rw [MvPolynomial.eval₂_prod, Fintype.prod_option]
      have hnone : MvPolynomial.eval₂ MvPolynomial.C
          (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (σ v))
          (MvPolynomial.X ⟨none, fun e : G'.Incident none => f e.1⟩) = 1 := by
        rw [MvPolynomial.eval₂_X]
        simp only [σ, hEq, ↓reduceIte, Sum.elim_inl, map_one]
      rw [hnone, one_mul]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [MvPolynomial.eval₂_X]
      simp only [σ, Sum.elim_inr]
      congr 1
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext ⟨e, he⟩
      dsimp only [incMap]
      split_ifs with h1 h2
      · rfl
      · exact hEq.symm
      · rfl
  · intro f _ hf
    have hne : f (.inr false) ≠ f (.inr true) := fun h =>
      hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
    rw [MvPolynomial.eval₂_prod, Fintype.prod_option]
    have hnone : MvPolynomial.eval₂ MvPolynomial.C
        (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (σ v))
        (MvPolynomial.X ⟨none, fun e : G'.Incident none => f e.1⟩) = 0 := by
      rw [MvPolynomial.eval₂_X]
      simp only [σ, hne, ↓reduceIte, Sum.elim_inl, map_zero]
    rw [hnone, zero_mul]

/-- Lemma 3.7 (`lem:graph-tensor-topological-subgraph`): if `H` is a topological subgraph of `G`
and `1 ≤ n`, then `T_{H, n} ⪯_proj T_{G, n}`. -/
theorem lem_graph_tensor_topological_subgraph (F : Type*) [CommSemiring F]
    {V₁ E₁ V₂ E₂ : Type}
    [Fintype V₁] [DecidableEq V₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
    {H : FinMultigraph V₁ E₁} {G : FinMultigraph V₂ E₂}
    (hHG : H.IsTopSubgraph G) {n : ℕ} (hn : 1 ≤ n) :
    IsProjection (graphTensor F H n) (graphTensor F G n) := by
  classical
  have hsub : ∀ {Va Ea Vb Eb : Type} {A : FinMultigraph Va Ea} {B : FinMultigraph Vb Eb},
      A.IsSubdivision B →
      ∀ [Fintype Va] [DecidableEq Va] [Fintype Ea] [DecidableEq Ea]
        [Fintype Vb] [DecidableEq Vb] [Fintype Eb] [DecidableEq Eb],
        IsProjection (graphTensor F A n) (graphTensor F B n) := by
    intro Va Ea Vb Eb A B hAB
    induction hAB with
    | of_iso hiso =>
      intro _ _ _ _ _ _ _ _
      exact (lem_graph_tensor_iso F hiso n).isProjection
    | step e₀ hAK hiso ih =>
      intro _ _ _ _ _ _ _ _
      rcases hiso with ⟨φ, ψ, hE⟩
      have hFinV : Finite _ :=
        Finite.of_injective (fun x => φ (some x))
          (fun _ _ h => Option.some.inj (φ.injective h))
      have hFinSub : Finite {e // e ≠ e₀} :=
        Finite.of_injective (fun e : {e // e ≠ e₀} => ψ (.inl e))
          (fun _ _ h => Sum.inl.inj (ψ.injective h))
      have hFinE : Finite _ :=
        Finite.of_equiv ({e // e ≠ e₀} ⊕ Unit)
          { toFun := fun s => match s with | .inl e => e.1 | .inr () => e₀
            invFun := fun e => if h : e = e₀ then .inr () else .inl ⟨e, h⟩
            left_inv := fun s => by
              cases s with
              | inl e => simp [e.2]
              | inr u => cases u; simp
            right_inv := fun e => by
              by_cases h : e = e₀
              · subst h; simp
              · simp [h] }
      let _ := @Fintype.ofFinite _ hFinV
      let _ := @Fintype.ofFinite _ hFinE
      exact ih.trans ((lem_graph_tensor_subdivideOne F _ e₀ n).trans
        (lem_graph_tensor_iso F ⟨φ, ψ, hE⟩ n).isProjection)
  rcases hHG with ⟨V', E', K, hHK, hKG⟩
  rcases hKG with ⟨φ, ψ, hE⟩
  let _ : Fintype V' := Fintype.ofInjective φ φ.injective
  let _ : DecidableEq V' := Classical.decEq V'
  let _ : Fintype E' := Fintype.ofInjective ψ ψ.injective
  let _ : DecidableEq E' := Classical.decEq E'
  exact (hsub hHK).trans (lem_graph_tensor_subgraph F ⟨φ, ψ, hE⟩ hn)

/-- Counterexample to the literal bound `C(T_{G, n}) ≤ C(T_{G/U, n}) + |U| n^{a(U)}` in Lemma 3.8
(`lem:contraction`, `main.tex:661`): for `G = K_2`, `U = univ`, `n = 2`, `G/U` has a single
isolated vertex so `C(T_{G/U, 2}) = 0`, `|U| · 2^{a(U)} = 2 · 2 = 4`, yet `C(T_{K_2, 2}) ≥ 5`. -/
theorem lem_contraction_counterexample :
    let G := FinMultigraph.completeGraph 2
    let U : Finset (Fin 2) := Finset.univ
    circuitComplexity (graphTensor ℚ (G.contract U) 2) + U.card * 2 ^ (G.incEdges U).card <
      circuitComplexity (graphTensor ℚ G 2) := by
  let G := FinMultigraph.completeGraph 2
  let U : Finset (Fin 2) := Finset.univ
  have hcontract_sz : circuitComplexity (graphTensor ℚ (G.contract U) 2) = 0 := by
    have hEempty : IsEmpty {e : {p : Fin 2 × Fin 2 // p.1 < p.2} // ¬ (G.u e ∈ U ∧ G.v e ∈ U)} :=
      ⟨fun ⟨e, he⟩ => he ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    have hpoly : (graphTensor ℚ (G.contract U) 2).toMvPolynomial =
        MvPolynomial.X ⟨none, fun e => hEempty.elim e.1⟩ := by
      rw [toMvPolynomial_graphTensor]
      have hunivV : (Finset.univ : Finset (Option {x : Fin 2 // x ∉ U})) = {none} := by
        ext o
        cases o with
        | none => simp only [Finset.mem_univ, Finset.mem_singleton]
        | some x => exact False.elim (x.2 (Finset.mem_univ x.1))
      rw [Finset.sum_eq_single (fun e => hEempty.elim e)]
      · rw [hunivV, Finset.prod_singleton]
      · intro f _ hne
        exact False.elim (hne (funext fun e => hEempty.elim e))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hle : circuitComplexity (graphTensor ℚ (G.contract U) 2) ≤ 0 := by
      let C := ArithCircuit.var (F := ℚ)
        (⟨none, fun e => hEempty.elim e.1⟩ :
          Σ x : Option {x : Fin 2 // x ∉ U}, (G.contract U).Incident x → Fin 2)
      have hCe : C.eval = (graphTensor ℚ (G.contract U) 2).toMvPolynomial := by
        rw [ArithCircuit.eval_var, hpoly]
      exact (circuitComplexity_le_of_circuit C hCe).trans_eq (ArithCircuit.size_var _)
    exact Nat.eq_zero_of_le_zero hle
  have hUcard : U.card = 2 := by decide
  have hinc_card : (G.incEdges U).card = 1 := by decide
  have hiso : G.IsIso (FinMultigraph.matchingGraph 1) := by
    refine ⟨{ toFun := fun i => (0, i.1 == 1)
              invFun := fun p => if p.2 then 1 else 0
              left_inv := fun i => by fin_cases i <;> rfl
              right_inv := fun ⟨i, b⟩ => by fin_cases i; cases b <;> rfl },
            { toFun := fun _ => 0
              invFun := fun _ => ⟨(0, 1), by decide⟩
              left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
                fin_cases a <;> fin_cases b <;> simp at hab ⊢
              right_inv := fun i => Subsingleton.elim _ _ },
            fun ⟨⟨a, b⟩, hab⟩ => by
              fin_cases a <;> fin_cases b <;> simp [G] at hab ⊢⟩
  have hEq := circuitComplexity_eq_of_isEquiv (lem_graph_tensor_iso ℚ hiso 2)
  have hgt := ex_matching_counterexample
  dsimp only
  change circuitComplexity (graphTensor ℚ (G.contract U) 2) + U.card * 2 ^ (G.incEdges U).card <
    circuitComplexity (graphTensor ℚ G 2)
  rw [hcontract_sz, hUcard, hinc_card, hEq]
  omega

/-- Sharp contraction complexity lemma (Lemma 3.8, `lem:contraction`):
`C(T_{G, n}) ≤ C(T_{G / U, n}) + (|U| + 1) · n^{a(U)}`, where `a(U) = |incEdges G U|`. -/
theorem lem_contraction (F : Type*) [CommSemiring F] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FinMultigraph V E) (U : Finset V) (n : ℕ) :
    circuitComplexity (graphTensor F G n) ≤
      circuitComplexity (graphTensor F (G.contract U) n) +
        (U.card + 1) * n ^ (G.incEdges U).card := by
  let Gc := G.contract U
  let σG := Σ x : V, G.Incident x → Fin n
  let σGc := Σ x : Option {x : V // x ∉ U}, Gc.Incident x → Fin n
  let cut := G.cutEdges U
  let inn := G.innerEdges U
  let inc := G.incEdges U
  -- Partition `inc` into `cut ⊔ inn`.
  have hdisj : Disjoint cut inn := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [cut, inn, FinMultigraph.cutEdges_eq_filter, FinMultigraph.innerEdges_eq_filter,
      Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    tauto
  have hunion : cut ∪ inn = inc := by
    ext e
    simp only [cut, inn, inc, FinMultigraph.cutEdges_eq_filter, FinMultigraph.innerEdges_eq_filter,
      FinMultigraph.incEdges_eq_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
    tauto
  have hcard_inc : cut.card + inn.card = inc.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Equivalence `Gc.Incident none ≃ cut`.
  let eCut : Gc.Incident none ≃ cut :=
    { toFun := fun ⟨⟨e, hnot⟩, hinc⟩ => ⟨e, by
        simp only [cut, FinMultigraph.cutEdges_eq_filter, Finset.mem_filter, Finset.mem_univ,
          true_and]
        simp only [Gc, FinMultigraph.contract_u, FinMultigraph.contract_v] at hinc
        by_cases hu : G.u e ∈ U <;> by_cases hv : G.v e ∈ U
        · exact False.elim (hnot ⟨hu, hv⟩)
        · exact Or.inl ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hv⟩
        · simp [hu, hv] at hinc⟩
      invFun := fun ⟨e, he⟩ =>
        have hce := (Finset.mem_filter.mp he).2
        ⟨⟨e, fun h => by
          rcases hce with ⟨_, hv⟩ | ⟨hu, _⟩
          · exact hv h.2
          · exact hu h.1⟩, by
          simp only [Gc, FinMultigraph.contract_u, FinMultigraph.contract_v]
          rcases hce with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact Or.inl (by simp [hu])
          · exact Or.inr (by simp [hv])⟩
      left_inv := fun ⟨⟨e, _⟩, _⟩ => rfl
      right_inv := fun ⟨e, _⟩ => rfl }
  -- Equivalence `Gc.Incident (some ⟨x, hx⟩) ≃ G.Incident x` for `x ∉ U`.
  let eOut : ∀ (x : {x : V // x ∉ U}), Gc.Incident (some x) ≃ G.Incident x.1 := fun x =>
    { toFun := fun ⟨⟨e, _⟩, hinc⟩ => ⟨e, by
        simp only [Gc, FinMultigraph.contract_u, FinMultigraph.contract_v] at hinc
        rcases hinc with hu | hv
        · by_cases h : G.u e ∈ U
          · simp [h] at hu
          · simp only [h, ↓reduceDIte, Option.some.injEq] at hu
            exact Or.inl (congrArg Subtype.val hu)
        · by_cases h : G.v e ∈ U
          · simp [h] at hv
          · simp only [h, ↓reduceDIte, Option.some.injEq] at hv
            exact Or.inr (congrArg Subtype.val hv)⟩
      invFun := fun ⟨e, hinc⟩ =>
        ⟨⟨e, fun h => by
          rcases hinc with hu | hv
          · rw [hu] at h; exact x.2 h.1
          · rw [hv] at h; exact x.2 h.2⟩, by
          simp only [Gc, FinMultigraph.contract_u, FinMultigraph.contract_v]
          rcases hinc with hu | hv
          · have hnot : G.u e ∉ U := hu ▸ x.2
            exact Or.inl (by simp only [hnot, ↓reduceDIte]; congr 1; exact Subtype.ext hu)
          · have hnot : G.v e ∉ U := hv ▸ x.2
            exact Or.inr (by simp only [hnot, ↓reduceDIte]; congr 1; exact Subtype.ext hv)⟩
      left_inv := fun ⟨⟨e, _⟩, _⟩ => rfl
      right_inv := fun ⟨e, _⟩ => rfl }
  -- For any `f_cut : Gc.Incident none → Fin n` and `g : inn → Fin n`, combine to `inc → Fin n`.
  let comb : (Gc.Incident none → Fin n) → (inn → Fin n) → (inc → Fin n) :=
    fun f_cut g ⟨e, he⟩ =>
      if h : e ∈ inn then g ⟨e, h⟩
      else
        have hcut : e ∈ cut := by
          rw [← hunion, Finset.mem_union] at he
          exact he.resolve_right h
        f_cut (eCut.symm ⟨e, hcut⟩)
  -- Helper: any edge incident to `u ∈ U` lies in `inc`.
  have hinc_of_mem : ∀ {u : V} (_ : u ∈ U) (e : G.Incident u), e.1 ∈ inc := by
    intro u hu ⟨e, he⟩
    simp only [inc, FinMultigraph.incEdges_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  -- Build a single DAG `D` of size `(|U| + 1) * n ^ inc.card` with outputs for ALL `σGc` inputs!
  -- Gate layout:
  -- 1. Block 0 (`n_in = Fintype.card σG`): one `.input v` gate per `v : σG` (0 wires!).
  -- 2. Block 1 (`n_prod = Fintype.card (inc → Fin n)`): for each `φ : inc → Fin n`, one `.mul` gate
  --    multiplying `X ⟨u, fun e => φ ⟨e.1, hinc_of_mem hu e⟩⟩` over `u ∈ U` (`U.card` wires each).
  -- 3. Block 2 (`n_sum = Fintype.card (Gc.Incident none → Fin n)`): for each `f_cut`, one `.add`
  --    gate summing Block 1 outputs for `comb f_cut g` over `g : inn → Fin n` (`n ^ inn.card`
  --    wires).
  let eVar : σG ≃ Fin (Fintype.card σG) := Fintype.equivFin σG
  let eInc : (inc → Fin n) ≃ Fin (Fintype.card (inc → Fin n)) := Fintype.equivFin (inc → Fin n)
  let eCutF : (Gc.Incident none → Fin n) ≃ Fin (Fintype.card (Gc.Incident none → Fin n)) :=
    Fintype.equivFin (Gc.Incident none → Fin n)
  let n0 := Fintype.card σG
  let n1 := Fintype.card (inc → Fin n)
  let n2 := Fintype.card (Gc.Incident none → Fin n)
  let D : ArithDAG F σG :=
    { numGates := n0 + n1 + n2
      gates := fun g =>
        if h0 : g.1 < n0 then
          .input (eVar.symm ⟨g.1, h0⟩)
        else if h1 : g.1 < n0 + n1 then
          let φ := eInc.symm ⟨g.1 - n0, by omega⟩
          .mul (U.attach.toList.map fun u =>
            (⟨(eVar ⟨u.1, fun e => φ ⟨e.1, hinc_of_mem u.2 e⟩⟩).1,
              Nat.lt_of_lt_of_le (eVar _).2 (by omega)⟩, (1 : F)))
        else
          let f_cut := eCutF.symm ⟨g.1 - (n0 + n1), by omega⟩
          .add ((Finset.univ : Finset (inn → Fin n)).toList.map fun g_inn =>
            (⟨n0 + (eInc (comb f_cut g_inn)).1, by
              have := (eInc (comb f_cut g_inn)).2; omega⟩, (1 : F))) }
  have hDng : D.numGates = n0 + n1 + n2 := rfl
  -- Evaluate Block 0, Block 1, Block 2 of `D`.
  have hD0 : ∀ v : σG,
      D.evalGate ⟨(eVar v).1, by rw [hDng]; have := (eVar v).2; omega⟩ = MvPolynomial.X v := by
    intro v
    refine ArithDAG.evalGate_input D _ ?_
    dsimp only [D]
    have h0 : (eVar v).1 < n0 := (eVar v).2
    simp only [h0, ↓reduceDIte]
    exact congrArg ArithGate.input (eVar.symm_apply_apply v)
  have hD1 : ∀ φ : inc → Fin n,
      D.evalGate ⟨n0 + (eInc φ).1, by rw [hDng]; have := (eInc φ).2; omega⟩ =
        ∏ u ∈ U.attach, MvPolynomial.X (⟨u.1, fun e => φ ⟨e.1, hinc_of_mem u.2 e⟩⟩ : σG) := by
    intro φ
    have ha : ¬ n0 + (eInc φ).1 < n0 := by omega
    have hb : n0 + (eInc φ).1 < n0 + n1 := Nat.add_lt_add_left (eInc φ).2 n0
    have hsub : n0 + (eInc φ).1 - n0 = (eInc φ).1 := Nat.add_sub_cancel_left _ _
    have hgf : D.gates ⟨n0 + (eInc φ).1, by rw [hDng]; have := (eInc φ).2; omega⟩ =
        .mul (U.attach.toList.map fun u =>
          (⟨(eVar ⟨u.1, fun e => φ ⟨e.1, hinc_of_mem u.2 e⟩⟩).1,
            Nat.lt_of_lt_of_le (eVar _).2 (by dsimp; omega)⟩, (1 : F))) := by
      simp only [D, ha, hb, ↓reduceDIte]
      have hfin : (⟨n0 + (eInc φ).1 - n0, by omega⟩ : Fin n1) = eInc φ := Fin.ext hsub
      rw [hfin, Equiv.symm_apply_apply]
    rw [ArithDAG.evalGate_mul D _ hgf, List.map_map]
    have hprodToList : ∀ f : {u : V // u ∈ U} → MvPolynomial σG F,
        (U.attach.toList.map f).prod = ∏ u ∈ U.attach, f u := fun f => by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hprodToList]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [map_one, one_mul]
    exact hD0 _
  have hD2 : ∀ f_cut : Gc.Incident none → Fin n,
      D.evalGate ⟨n0 + n1 + (eCutF f_cut).1, by rw [hDng]; have := (eCutF f_cut).2; omega⟩ =
        ∑ g_inn : inn → Fin n,
          ∏ u ∈ U.attach, MvPolynomial.X
            (⟨u.1, fun e => comb f_cut g_inn ⟨e.1, hinc_of_mem u.2 e⟩⟩ : σG) := by
    intro f_cut
    have ha : ¬ n0 + n1 + (eCutF f_cut).1 < n0 := by omega
    have hb : ¬ n0 + n1 + (eCutF f_cut).1 < n0 + n1 := by omega
    have hsub : n0 + n1 + (eCutF f_cut).1 - (n0 + n1) = (eCutF f_cut).1 :=
      Nat.add_sub_cancel_left _ _
    have hgf : D.gates ⟨n0 + n1 + (eCutF f_cut).1, by rw [hDng]; have := (eCutF f_cut).2; omega⟩ =
        .add ((Finset.univ : Finset (inn → Fin n)).toList.map fun g_inn =>
          (⟨n0 + (eInc (comb f_cut g_inn)).1, by
            dsimp; have := (eInc (comb f_cut g_inn)).2; omega⟩, (1 : F))) := by
      simp only [D, ha, hb, ↓reduceDIte]
      have hfin : (⟨n0 + n1 + (eCutF f_cut).1 - (n0 + n1), by omega⟩ : Fin n2) = eCutF f_cut :=
        Fin.ext hsub
      congr 1
      refine List.map_congr_left fun g_inn _ => ?_
      refine Prod.ext (Fin.ext ?_) rfl
      dsimp only
      rw [hfin, Equiv.symm_apply_apply]
    rw [ArithDAG.evalGate_add D _ hgf, List.map_map]
    have hsumToList : ∀ f : (inn → Fin n) → MvPolynomial σG F,
        ((Finset.univ : Finset (inn → Fin n)).toList.map f).sum = ∑ g_inn : inn → Fin n, f g_inn :=
      fun f => by rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hsumToList]
    refine Finset.sum_congr rfl fun g_inn _ => ?_
    rw [map_one, one_mul]
    exact hD1 (comb f_cut g_inn)
  -- Size of `D`: `0 + n1 * U.card + n2 * n^inn.card = (U.card + 1) * n ^ inc.card`.
  have hD_sz : D.size = (U.card + 1) * n ^ inc.card := by
    simp only [ArithDAG.size_eq_sum]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hs0 : (∑ g : Fin n0, (D.gates ((Fin.castAdd n1 g).castAdd n2)).wireCount) = 0 :=
      Finset.sum_eq_zero fun g _ => by
        simp [D, Fin.val_castAdd, g.2]
    have hs1 : (∑ g : Fin n1, (D.gates ((Fin.natAdd n0 g).castAdd n2)).wireCount) =
        n1 * U.card := by
      have hterm : ∀ g : Fin n1,
          (D.gates ((Fin.natAdd n0 g).castAdd n2)).wireCount = U.card := by
        intro g
        have ha : ¬ n0 + g.1 < n0 := by omega
        have hb : n0 + g.1 < n0 + n1 := Nat.add_lt_add_left g.2 n0
        simp [D, Fin.val_castAdd, Fin.val_natAdd, ha, hb]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hs2 : (∑ g : Fin n2, (D.gates (Fin.natAdd (n0 + n1) g)).wireCount) =
        n2 * Fintype.card (inn → Fin n) := by
      have hterm : ∀ g : Fin n2,
          (D.gates (Fin.natAdd (n0 + n1) g)).wireCount = Fintype.card (inn → Fin n) := by
        intro g
        have ha : ¬ n0 + n1 + g.1 < n0 := by omega
        have hb : ¬ n0 + n1 + g.1 < n0 + n1 := by omega
        simp [D, Fin.val_natAdd, ha, hb]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hs0, hs1, hs2, zero_add]
    have hn1 : n1 = n ^ inc.card := by simp [n1]
    have hn2 : n2 = n ^ cut.card := by
      have hcard_eq : Fintype.card (Gc.Incident none) = cut.card := by
        simpa [Fintype.card_coe] using Fintype.card_congr eCut
      simp [n2, hcard_eq]
    have hinn : Fintype.card (inn → Fin n) = n ^ inn.card := by simp
    rw [hn1, hn2, hinn, ← pow_add, hcard_inc]
    ring
  -- Now compose `D` with an optimal circuit `C_Gc` for `T_{G/U, n}`!
  obtain ⟨C_Gc, hCGc_eval, hCGc_sz⟩ := exists_opt_arithCircuit (graphTensor F Gc n).toMvPolynomial
  let wireMap : σGc → Fin D.numGates ⊕ σG := fun ⟨y, g⟩ =>
    match y with
    | none => Sum.inl ⟨n0 + n1 + (eCutF g).1, by rw [hDng]; have := (eCutF g).2; omega⟩
    | some x => Sum.inr ⟨x.1, fun e => g ((eOut x).symm e)⟩
  let C := ArithCircuit.composeInputs D C_Gc wireMap
  have hC_eval : C.eval = (graphTensor F G n).toMvPolynomial := by
    rw [ArithCircuit.eval_composeInputs, hCGc_eval, toMvPolynomial_graphTensor,
      toMvPolynomial_graphTensor, MvPolynomial.eval₂_sum]
    -- Partition `E` into `{e : E // ¬ (G.u e ∈ U ∧ G.v e ∈ U)} ⊕ inn`.
    let eEdge : ({e : E // ¬ (G.u e ∈ U ∧ G.v e ∈ U)} ⊕ inn) ≃ E :=
      { toFun := fun s => match s with | .inl e => e.1 | .inr e => e.1
        invFun := fun e =>
          if h : G.u e ∈ U ∧ G.v e ∈ U then
            .inr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩⟩
          else .inl ⟨e, h⟩
        left_inv := fun s => by
          cases s with
          | inl e => simp [e.2]
          | inr e =>
            have h := (Finset.mem_filter.mp e.2).2
            simp [h]
        right_inv := fun e => by by_cases h : G.u e ∈ U ∧ G.v e ∈ U <;> simp [h] }
    let eFun : (({e : E // ¬ (G.u e ∈ U ∧ G.v e ∈ U)} → Fin n) × (inn → Fin n)) ≃ (E → Fin n) :=
      { toFun := fun ⟨f_c, g_inn⟩ e =>
          match eEdge.symm e with
          | .inl e' => f_c e'
          | .inr e' => g_inn e'
        invFun := fun f => (fun e' => f e'.1, fun e' => f e'.1)
        left_inv := fun ⟨f_c, g_inn⟩ => by
          ext e'
          · have h : eEdge.symm e'.1 = .inl e' := by simp [eEdge, e'.2]
            simp [h]
          · have h1 := (Finset.mem_filter.mp e'.2).2
            have h : eEdge.symm e'.1 = .inr e' := by simp [eEdge, h1]
            simp [h]
        right_inv := fun f => by
          funext e
          by_cases h : G.u e ∈ U ∧ G.v e ∈ U <;> simp [eEdge, h] }
    have hstep : ∀ f_c : {e : E // ¬ (G.u e ∈ U ∧ G.v e ∈ U)} → Fin n,
        MvPolynomial.eval₂ MvPolynomial.C
          (fun v => Sum.elim D.evalGate MvPolynomial.X (wireMap v))
          (∏ y : Option {x : V // x ∉ U}, MvPolynomial.X ⟨y, fun e : Gc.Incident y => f_c e.1⟩) =
        ∑ g_inn : inn → Fin n, ∏ x : V,
          MvPolynomial.X (⟨x, fun e : G.Incident x => eFun (f_c, g_inn) e.1⟩ : σG) := by
      intro f_c
      rw [MvPolynomial.eval₂_prod, Fintype.prod_option]
      have hnone : MvPolynomial.eval₂ MvPolynomial.C
          (fun v => Sum.elim D.evalGate MvPolynomial.X (wireMap v))
          (MvPolynomial.X ⟨none, fun e : Gc.Incident none => f_c e.1⟩) =
          ∑ g_inn : inn → Fin n, ∏ u ∈ U.attach, MvPolynomial.X
            (⟨u.1, fun e => comb (fun e' : Gc.Incident none => f_c e'.1) g_inn
              ⟨e.1, hinc_of_mem u.2 e⟩⟩ : σG) := by
        rw [MvPolynomial.eval₂_X]
        exact hD2 _
      have hsome : ∀ x : {x : V // x ∉ U},
          MvPolynomial.eval₂ MvPolynomial.C
            (fun v => Sum.elim D.evalGate MvPolynomial.X (wireMap v))
            (MvPolynomial.X ⟨some x, fun e : Gc.Incident (some x) => f_c e.1⟩) =
          MvPolynomial.X (⟨x.1, fun e : G.Incident x.1 => f_c ((eOut x).symm e).1⟩ : σG) := by
        intro x
        rw [MvPolynomial.eval₂_X]
        rfl
      rw [hnone]
      simp_rw [hsome]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g_inn _ => ?_
      have hUprod :
          (∏ u ∈ U.attach, (MvPolynomial.X (R := F)
            (⟨u.1, fun e => comb (fun e' : Gc.Incident none => f_c e'.1) g_inn
              ⟨e.1, hinc_of_mem u.2 e⟩⟩ : σG))) =
          ∏ x ∈ U, (MvPolynomial.X (R := F)
            (⟨x, fun e : G.Incident x => eFun (f_c, g_inn) e.1⟩ : σG)) := by
        rw [← Finset.prod_attach U]
        refine Finset.prod_congr rfl fun u _ => ?_
        congr 1
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext ⟨e, he⟩
        simp only [comb, eFun, eEdge]
        by_cases hinn : e ∈ inn
        · have hpair := (Finset.mem_filter.mp hinn).2
          simp [hinn, hpair]
        · have hnot : ¬ (G.u e ∈ U ∧ G.v e ∈ U) := fun h =>
            hinn (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
          have he_inl : eEdge.symm e = .inl ⟨e, hnot⟩ := by simp [eEdge, hnot]
          simp only [hinn, ↓reduceDIte]
          change f_c (eCut.symm _).1 =
            match eEdge.symm e with | .inl e' => f_c e' | .inr e' => g_inn e'
          rw [he_inl]
          rfl
      have hcompl :
          (∏ x : {x : V // x ∉ U},
            (MvPolynomial.X (R := F)
              (⟨x.1, fun e : G.Incident x.1 => f_c ((eOut x).symm e).1⟩ : σG))) =
          ∏ x ∈ Uᶜ, (MvPolynomial.X (R := F)
            (⟨x, fun e : G.Incident x => eFun (f_c, g_inn) e.1⟩ : σG)) := by
        refine Finset.prod_bij (fun (x : {x : V // x ∉ U}) _ => x.1)
          (fun x _ => Finset.mem_compl.mpr x.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, Finset.mem_compl.mp hx⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ => ?_)
        congr 1
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext ⟨e, he⟩
        have hnot : ¬ (G.u e ∈ U ∧ G.v e ∈ U) := by
          rcases he with hu | hv
          · dsimp only at hu; exact fun h => x.2 (hu ▸ h.1)
          · dsimp only at hv; exact fun h => x.2 (hv ▸ h.2)
        simp [eFun, eEdge, eOut, hnot]
      rw [hUprod, hcompl, Finset.prod_mul_prod_compl]
    rw [Finset.sum_congr rfl fun f_c _ => hstep f_c]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv eFun _ _ (fun _ => rfl)
  calc circuitComplexity (graphTensor F G n)
      ≤ C.size := circuitComplexity_le_of_circuit C hC_eval
    _ = D.size + C_Gc.size := ArithCircuit.size_composeInputs D C_Gc wireMap
    _ = circuitComplexity (graphTensor F Gc n) + (U.card + 1) * n ^ inc.card := by
        rw [hD_sz, hCGc_sz, circuitComplexity_eq]; ring

end Papers.arxiv_2602_11975
