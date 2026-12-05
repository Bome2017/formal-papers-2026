module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
import Mathlib.Data.Rat.Cast.Order
import Papers.arxiv_2609_07949.ExtremePoint

/-!
# Additive-Two Iterated-Relaxation Rounding on Trees

This module proves the Könemann–Parekh–Pritchard objective-preserving additive-two rounding
theorem for weighted unit-demand multicommodity flow on trees from first principles via iterated
LP relaxation, together with its quantitative iteration bound `F.card + T.edgeFinset.card` and
rational-input specializations, proved under standard Lean axioms.

At each iteration on an active request set `F'` and active edge set `E'` with residual positive
integer capacities `c'`:
1. **Relaxation step**: if some active edge `e₀ ∈ E'` satisfies `edgeLoad hT s t F' e₀ ≤ c' e₀ + 2`,
   drop `e₀` from `E'` and accept all requests in `F'` that use no remaining edge in `E' \ {e₀}`.
2. **Extreme-point fixing step**: otherwise every active edge satisfies
   `edgeLoad hT s t F' e ≥ c' e + 3`. Replacing `x` by an extreme-point maximizer `x_star` of the
   active LP (via `exists_extreme_maximizer_kppPolyhedron`) cannot yield a strictly fractional
   vector (by `false_of_strictly_fractional_tightEdges`), so either:
   - some `f₀ ∈ F'` has `x_star f₀ = 0`, and `f₀` is discarded; or
   - every `f ∈ F'` has `x_star f > 0` and some `f₀ ∈ F'` has `x_star f₀ = 1`, in which case `f₀`
     is accepted and `c' e` is decremented by `1` along `Path(f₀)` while remaining at least `1`
     (because at least `4` active requests use `e` and all carry strictly positive LP value).

Each step strictly decreases `|F'| + |E'|`, yielding termination in at most `|F| + |E(T)|` steps.

## Main declarations

- `Papers.arxiv_2609_07949.exists_kpp_rounding_steps`: quantitative iterated-relaxation rounding
  theorem bounding the number of monotone request/edge elimination steps by
  `F.card + T.edgeFinset.card`.
- `Papers.arxiv_2609_07949.thm_kpp`: Könemann–Parekh–Pritchard objective-preserving rounding
  with additive edge congestion at most `2`.
- `Papers.arxiv_2609_07949.exists_kpp_rounding_steps_rat`: quantitative step-bounded rounding
  specialization for rationally encoded inputs `w, x : ι → ℚ`.
- `Papers.arxiv_2609_07949.thm_kpp_rat`: rational-input specialization of `thm_kpp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:rounding` (`thm:kpp`, lines 130--146) and `sec:algorithm` (lines 273--279).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Active-Set Load and Extreme-Point Integral-Coordinate Lemmas -/

section ActiveSetHelpers

private theorem exists_mem_edgeFinset_usesEdge {V ι : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {s t : ι → V} {f : ι}
    (hne : s f ≠ t f) : ∃ e ∈ T.edgeFinset, usesEdge hT s t f e := by
  have hp : ∀ (a b : V), a ≠ b → ∀ q : T.Walk a b,
      ∃ e ∈ T.edgeFinset, e ∈ q.edges := by
    intro a b hab q
    cases q with
    | nil => exact (hab rfl).elim
    | @cons _ v _ hadj _ =>
      exact ⟨s(a, v), T.mem_edgeFinset.mpr hadj, List.mem_cons_self⟩
  obtain ⟨e, he, hmem⟩ := hp (s f) (t f) hne (hT.uniquePath (s f) (t f))
  exact ⟨e, he, usesEdge_iff.mpr hmem⟩

private theorem edgeLoad_insert_of_notMem {V ι : Type*} [DecidableEq ι] {T : SimpleGraph V}
    (hT : T.IsTree) (s t : ι → V) {S : Finset ι} {f : ι} (hf : f ∉ S) (e : Sym2 V) :
    edgeLoad hT s t (insert f S) e =
      (@ite ℕ (usesEdge hT s t f e) (Classical.propDecidable _) 1 0) +
        edgeLoad hT s t S e := by
  classical
  rw [edgeLoad_eq_card_filter, edgeLoad_eq_card_filter, Finset.filter_insert]
  by_cases he : e ∈ (hT.uniquePath (s f) (t f)).edges
  · simp only [usesEdge_iff, he, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun hm ↦ hf (Finset.mem_filter.mp hm).1), add_comm]
  · simp [he]

private theorem fractionalEdgeLoad_eq_add_erase {V ι : Type*} [DecidableEq ι]
    {T : SimpleGraph V} (hT : T.IsTree) {F : Finset ι} {f : ι} (hf : f ∈ F)
    (s t : ι → V) (x : ι → ℝ) (e : Sym2 V) :
    fractionalEdgeLoad hT F s t x e =
      (@ite ℝ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) +
        fractionalEdgeLoad hT (F.erase f) s t x e := by
  rw [fractionalEdgeLoad_def, fractionalEdgeLoad_def, ← Finset.add_sum_erase _ _ hf]

private theorem fractionalEdgeLoad_mono_subset {V ι : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {F₁ F₂ : Finset ι} (hsub : F₁ ⊆ F₂) (s t : ι → V) {x : ι → ℝ}
    (hx : ∀ f ∈ F₂, 0 ≤ x f) (e : Sym2 V) :
    fractionalEdgeLoad hT F₁ s t x e ≤ fractionalEdgeLoad hT F₂ s t x e := by
  rw [fractionalEdgeLoad_def, fractionalEdgeLoad_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf₂ _ ↦ ?_
  split_ifs
  · exact hx f hf₂
  · exact le_rfl

private theorem fractionalEdgeLoad_eq_sum_kppRowVec {V ι : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (F' : Finset ι) (s t : ι → V) (x : ι → ℝ) (e : Sym2 V) :
    fractionalEdgeLoad hT F' s t x e =
      ∑ u : F', kppRowVec hT s t e u * x u.1 := by
  rw [fractionalEdgeLoad_def, ← Finset.sum_attach F']
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : usesEdge hT s t u.1 e
  · rw [kppRowVec_of_usesEdge h]
    split_ifs
    ring
  · rw [kppRowVec_of_not_usesEdge h]
    split_ifs
    ring

/-- When every active edge `e ∈ E'` satisfies `edgeLoad hT s t F' e ≥ c' e + 3` and `F'` is
nonempty, any feasible `x` on `(F', E', c')` can be upgraded to a feasible `x_star` with at least
as large LP objective on `F'` that either vanishes on some `f₀ ∈ F'` or is strictly positive on
`F'` and equals `1` on some `f₀ ∈ F'`. -/
private theorem exists_extreme_maximizer_integral_coord {V ι : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {F' : Finset ι} (hF' : F'.Nonempty)
    {E' : Finset (Sym2 V)} (hE'_sub : (E' : Set (Sym2 V)) ⊆ T.edgeSet)
    {c' : Sym2 V → ℕ} (hc' : ∀ e ∈ E', 1 ≤ c' e)
    {s t : ι → V} (hunrel : ∀ e ∈ E', c' e + 3 ≤ edgeLoad hT s t F' e)
    (w : ι → ℝ) {x : ι → ℝ}
    (hx_load : ∀ e ∈ E', fractionalEdgeLoad hT F' s t x e ≤ (c' e : ℝ))
    (hx_box : ∀ f ∈ F', 0 ≤ x f ∧ x f ≤ 1) :
    ∃ x_star : ι → ℝ,
      lpObjective F' w x ≤ lpObjective F' w x_star ∧
      (∀ e ∈ E', fractionalEdgeLoad hT F' s t x_star e ≤ (c' e : ℝ)) ∧
      (∀ f ∈ F', 0 ≤ x_star f ∧ x_star f ≤ 1) ∧
      ((∃ f₀ ∈ F', x_star f₀ = 0) ∨
        ((∀ f ∈ F', 0 < x_star f) ∧ ∃ f₀ ∈ F', x_star f₀ = 1)) := by
  classical
  let y₀ : F' → ℝ := fun u ↦ x u.1
  have hy₀_mem : y₀ ∈ TauCeti.polyhedron
      (kppDual (F' := F') (E' := E') hT s t) (kppRhs F' E' c') := by
    rw [mem_kppPolyhedron_iff]
    refine ⟨fun u ↦ hx_box u.1 u.2, fun e ↦ ?_⟩
    rw [← fractionalEdgeLoad_eq_sum_kppRowVec hT F' s t x e.1]
    exact hx_load e.1 e.2
  obtain ⟨y_star, hy_star_ext, hy_star_obj⟩ :=
    exists_extreme_maximizer_kppPolyhedron hT s t c' w y₀ hy₀_mem
  obtain ⟨hy_star_box, hy_star_edge⟩ :=
    (mem_kppPolyhedron_iff hT s t c' y_star).mp
      (TauCeti.mem_extremePoints_polyhedron_iff.mp hy_star_ext).1
  let x_star : ι → ℝ := fun f ↦ if hf : f ∈ F' then y_star ⟨f, hf⟩ else 0
  have hx_star_apply : ∀ u : F', x_star u.1 = y_star u := fun u ↦ by
    simp [x_star, u.2]
  have hobj_le : lpObjective F' w x ≤ lpObjective F' w x_star := by
    have h1 : lpObjective F' w x = ∑ u : F', w u.1 * y₀ u := by
      rw [lpObjective_apply, ← Finset.sum_attach F']
      rfl
    have h2 : lpObjective F' w x_star = ∑ u : F', w u.1 * y_star u := by
      rw [lpObjective_apply, ← Finset.sum_attach F']
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hx_star_apply u]
    linarith
  have hx_star_load : ∀ e ∈ E', fractionalEdgeLoad hT F' s t x_star e ≤ (c' e : ℝ) := by
    intro e he
    rw [fractionalEdgeLoad_eq_sum_kppRowVec hT F' s t x_star e]
    have hsum : (∑ u : F', kppRowVec hT s t e u * x_star u.1) =
        ∑ u : F', kppRowVec hT s t e u * y_star u :=
      Finset.sum_congr rfl fun u _ ↦ by rw [hx_star_apply u]
    rw [hsum]
    exact hy_star_edge ⟨e, he⟩
  have hx_star_box : ∀ f ∈ F', 0 ≤ x_star f ∧ x_star f ≤ 1 := fun f hf ↦ by
    simpa [x_star, hf] using hy_star_box ⟨f, hf⟩
  refine ⟨x_star, hobj_le, hx_star_load, hx_star_box, ?_⟩
  by_cases hzero : ∃ u : F', y_star u = 0
  · obtain ⟨u₀, hu₀⟩ := hzero
    exact Or.inl ⟨u₀.1, u₀.2, by rw [hx_star_apply u₀, hu₀]⟩
  · push Not at hzero
    have hy_pos : ∀ u : F', 0 < y_star u := fun u ↦
      lt_of_le_of_ne (hy_star_box u).1 (hzero u).symm
    by_cases hone : ∃ u : F', y_star u = 1
    · obtain ⟨u₀, hu₀⟩ := hone
      refine Or.inr ⟨fun f hf ↦ ?_, u₀.1, u₀.2, by rw [hx_star_apply u₀, hu₀]⟩
      simpa [x_star, hf] using hy_pos ⟨f, hf⟩
    · push Not at hone
      have hy_frac : ∀ u : F', 0 < y_star u ∧ y_star u < 1 := fun u ↦
        ⟨hy_pos u, lt_of_le_of_ne (hy_star_box u).2 (hone u)⟩
      let E'_tight := E'.filter fun e ↦
        (∑ u : F', kppRowVec hT s t e u * y_star u) = (c' e : ℝ)
      have h_sep : ∀ d : F' → ℝ,
          (∀ e ∈ E'_tight, ∑ u : F', kppRowVec hT s t e u * d u = 0) → d = 0 := by
        intro d hd_tight
        refine (TauCeti.mem_extremePoints_polyhedron_iff.mp hy_star_ext).2 d fun j hj ↦ ?_
        rw [TauCeti.mem_activeSet] at hj
        rcases j with u | u | e
        · exfalso
          simp only [kppDual_inl_apply, kppRhs_inl] at hj
          linarith [(hy_frac u).1]
        · exfalso
          simp only [kppDual_inr_inl_apply, kppRhs_inr_inl] at hj
          linarith [(hy_frac u).2]
        · simp only [kppDual_inr_inr_apply, kppRhs_inr_inr, neg_inj] at hj ⊢
          rw [hd_tight e.1 (Finset.mem_filter.mpr ⟨e.2, hj⟩), neg_zero]
      exact (false_of_strictly_fractional_tightEdges hT hF' hE'_sub hc' hunrel hy_frac
        (Finset.filter_subset _ E') (fun e he ↦ (Finset.mem_filter.mp he).2) h_sep).elim

/-- When every active request has strictly positive LP value `x_star f > 0`, some request
`f₀ ∈ F'` has `x_star f₀ = 1`, and every active edge `e ∈ E'` satisfies `c' e ≥ 1` and
`edgeLoad hT s t F' e ≥ c' e + 3`, decrementing `c' e` by `1` on `Path(f₀)` keeps all active
edge capacities positive (`1 ≤ c'' e`). -/
private theorem one_le_decremented_cap_of_unrelaxed {V ι : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {F' : Finset ι} {E' : Finset (Sym2 V)} {c' : Sym2 V → ℕ}
    (hc' : ∀ e ∈ E', 1 ≤ c' e) {s t : ι → V}
    (hunrel : ∀ e ∈ E', c' e + 3 ≤ edgeLoad hT s t F' e)
    {x_star : ι → ℝ} (hx_load : ∀ e ∈ E', fractionalEdgeLoad hT F' s t x_star e ≤ (c' e : ℝ))
    (hx_pos : ∀ f ∈ F', 0 < x_star f) {f₀ : ι} (hf₀ : f₀ ∈ F') (hf₀_one : x_star f₀ = 1)
    {e : Sym2 V} (he : e ∈ E') :
    1 ≤ @ite ℕ (usesEdge hT s t f₀ e) (Classical.propDecidable _) (c' e - 1) (c' e) := by
  classical
  split_ifs with hu_use
  · have hcard4 : 4 ≤ (F'.filter fun f ↦ e ∈ (hT.uniquePath (s f) (t f)).edges).card := by
      rw [← edgeLoad_eq_card_filter]
      have := hc' e he
      have := hunrel e he
      omega
    obtain ⟨f₁, hf₁_filt, hf₁_ne⟩ :=
      Finset.exists_mem_ne (lt_of_lt_of_le (by decide : 1 < 4) hcard4) f₀
    obtain ⟨hf₁_F', hf₁_edge⟩ := Finset.mem_filter.mp hf₁_filt
    have hpair_sub : ({f₀, f₁} : Finset ι) ⊆ F' := fun g hg ↦ by
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hf₀
      · rw [Finset.mem_singleton.mp hg]
        exact hf₁_F'
    have hpair_le : fractionalEdgeLoad hT {f₀, f₁} s t x_star e ≤
        fractionalEdgeLoad hT F' s t x_star e :=
      fractionalEdgeLoad_mono_subset hT hpair_sub s t (fun f hf ↦ (hx_pos f hf).le) e
    have hpair_val : fractionalEdgeLoad hT {f₀, f₁} s t x_star e = 1 + x_star f₁ := by
      rw [fractionalEdgeLoad_def, Finset.sum_pair hf₁_ne.symm]
      have hf₁_use : usesEdge hT s t f₁ e := usesEdge_iff.mpr hf₁_edge
      have hite₀ : (@ite ℝ (usesEdge hT s t f₀ e) (Classical.propDecidable _)
          (x_star f₀) 0) = 1 := by
        split_ifs
        exact hf₀_one
      have hite₁ : (@ite ℝ (usesEdge hT s t f₁ e) (Classical.propDecidable _)
          (x_star f₁) 0) = x_star f₁ := by
        split_ifs
        rfl
      rw [hite₀, hite₁]
    have hx₁_pos : 0 < x_star f₁ := hx_pos f₁ hf₁_F'
    have hcap := hx_load e he
    have hone_lt_real : (1 : ℝ) < (c' e : ℝ) := by linarith
    have hone_lt : 1 < c' e := by exact_mod_cast hone_lt_real
    omega
  · exact hc' e he

end ActiveSetHelpers

/-! ### 2. Iterated Relaxation Induction and Additive-Two Rounding Theorems -/

section KPPRounding

private theorem kpp_iterated_step {V ι : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    {F : Finset ι} {s t : ι → V} {w : ι → ℝ} (hw : ∀ f ∈ F, 0 ≤ w f) :
    ∀ (n : ℕ) (F' : Finset ι) (E' : Finset (Sym2 V)) (c' : Sym2 V → ℕ) (x : ι → ℝ),
      F'.card + E'.card = n →
      F' ⊆ F →
      (E' : Set (Sym2 V)) ⊆ T.edgeSet →
      (∀ e ∈ E', 1 ≤ c' e) →
      (∀ f ∈ F', ∃ e ∈ E', usesEdge hT s t f e) →
      (∀ e ∈ E', fractionalEdgeLoad hT F' s t x e ≤ (c' e : ℝ)) →
      (∀ f ∈ F', 0 ≤ x f ∧ x f ≤ 1) →
      ∃ (m : ℕ) (FSeq : ℕ → Finset ι) (ESeq : ℕ → Finset (Sym2 V)) (J' : Finset ι),
        m ≤ F'.card + E'.card ∧
        FSeq 0 = F' ∧ ESeq 0 = E' ∧ FSeq m = ∅ ∧
        (∀ i < m, FSeq (i + 1) ⊆ FSeq i ∧ ESeq (i + 1) ⊆ ESeq i ∧
          (FSeq (i + 1)).card + (ESeq (i + 1)).card < (FSeq i).card + (ESeq i).card) ∧
        J' ⊆ F' ∧ lpObjective F' w x ≤ requestWeight w J' ∧
        ∀ e ∈ E', edgeLoad hT s t J' e ≤ c' e + 2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F' E' c' x hn hF'_sub hE'_sub hc' hact hx_load hx_box
    by_cases hF'_emp : F' = ∅
    · subst hF'_emp
      refine ⟨0, fun _ ↦ ∅, fun _ ↦ E', ∅, by simp, rfl, rfl, rfl, ?_,
        Finset.empty_subset _, by simp, fun _ _ ↦ by simp⟩
      intro i hi
      exact (Nat.not_lt_zero i hi).elim
    · have hF'_ne : F'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF'_emp
      by_cases hrel : ∃ e₀ ∈ E', edgeLoad hT s t F' e₀ ≤ c' e₀ + 2
      · obtain ⟨e₀, he₀, he₀_load⟩ := hrel
        set E_next := E'.erase e₀
        set F_next := F'.filter fun f ↦ ∃ e ∈ E_next, usesEdge hT s t f e
        set F_free := F'.filter fun f ↦ ¬∃ e ∈ E_next, usesEdge hT s t f e
        have hdisj : Disjoint F_next F_free :=
          Finset.disjoint_filter.mpr fun _ _ h hnot ↦ hnot h
        have hunion : F_next ∪ F_free = F' := Finset.filter_union_filter_not_eq _ F'
        have hF_next_sub_F' : F_next ⊆ F' := Finset.filter_subset _ F'
        have hF_free_sub_F' : F_free ⊆ F' := Finset.filter_subset _ F'
        have hE_next_sub_E' : E_next ⊆ E' := Finset.erase_subset e₀ E'
        have hlt_pot : F_next.card + E_next.card < n := by
          have h1 : F_next.card ≤ F'.card := Finset.card_le_card hF_next_sub_F'
          have h2 : E_next.card < E'.card := Finset.card_erase_lt_of_mem he₀
          omega
        obtain ⟨m', FSeq', ESeq', J_next, hm'_le, hFS0, hES0, hFSm, hstep', hJ_sub, hobj_next,
            hload_next⟩ :=
          ih (F_next.card + E_next.card) hlt_pot F_next E_next c' x rfl
            (hF_next_sub_F'.trans hF'_sub)
            ((Finset.coe_subset.mpr hE_next_sub_E').trans hE'_sub)
            (fun e he ↦ hc' e (hE_next_sub_E' he))
            (fun f hf ↦ (Finset.mem_filter.mp hf).2)
            (fun e he ↦ (fractionalEdgeLoad_mono_subset hT hF_next_sub_F' s t
              (fun f hf ↦ (hx_box f hf).1) e).trans (hx_load e (hE_next_sub_E' he)))
            (fun f hf ↦ hx_box f (hF_next_sub_F' hf))
        let FSeq : ℕ → Finset ι
          | 0 => F'
          | k + 1 => FSeq' k
        let ESeq : ℕ → Finset (Sym2 V)
          | 0 => E'
          | k + 1 => ESeq' k
        let J' := J_next ∪ F_free
        have hdisj_J : Disjoint J_next F_free := hdisj.mono_left hJ_sub
        refine ⟨m' + 1, FSeq, ESeq, J', by omega, rfl, rfl, hFSm, ?_, ?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            dsimp only [FSeq, ESeq]
            rw [hFS0, hES0]
            exact ⟨hF_next_sub_F', hE_next_sub_E', by omega⟩
          | succ k =>
            exact hstep' k (Nat.lt_of_succ_lt_succ hi)
        · exact Finset.union_subset (hJ_sub.trans hF_next_sub_F') hF_free_sub_F'
        · have hobj_split : lpObjective F' w x =
              lpObjective F_next w x + lpObjective F_free w x := by
            rw [← hunion, lpObjective_apply, lpObjective_apply, lpObjective_apply,
              Finset.sum_union hdisj]
          have hw_split : requestWeight w J' =
              requestWeight w J_next + requestWeight w F_free := by
            rw [requestWeight_apply, requestWeight_apply, requestWeight_apply,
              Finset.sum_union hdisj_J]
          have hfree_le : lpObjective F_free w x ≤ requestWeight w F_free := by
            rw [lpObjective_apply, requestWeight_apply]
            refine Finset.sum_le_sum fun f hf ↦ ?_
            have hfF' := hF_free_sub_F' hf
            calc
              w f * x f ≤ w f * 1 :=
                mul_le_mul_of_nonneg_left (hx_box f hfF').2 (hw f (hF'_sub hfF'))
              _ = w f := mul_one _
          linarith
        · intro e he
          have hJ'_sub_F' : J' ⊆ F' :=
            Finset.union_subset (hJ_sub.trans hF_next_sub_F') hF_free_sub_F'
          by_cases hee₀ : e = e₀
          · subst hee₀
            exact (edgeLoad_mono hJ'_sub_F' e).trans he₀_load
          · have he_next : e ∈ E_next := Finset.mem_erase.mpr ⟨hee₀, he⟩
            rw [edgeLoad_union_disjoint hdisj_J e]
            have hfree_zero : edgeLoad hT s t F_free e = 0 := by
              rw [edgeLoad_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro f hf hmem
              exact (Finset.mem_filter.mp hf).2 ⟨e, he_next, usesEdge_iff.mpr hmem⟩
            rw [hfree_zero, add_zero]
            exact hload_next e he_next
      · push Not at hrel
        have hunrel : ∀ e ∈ E', c' e + 3 ≤ edgeLoad hT s t F' e := fun e he ↦ by
          have := hrel e he
          omega
        obtain ⟨x_star, hobj_le_star, hx_star_load, hx_star_box, hint_coord⟩ :=
          exists_extreme_maximizer_integral_coord hT hF'_ne hE'_sub hc' hunrel w hx_load hx_box
        rcases hint_coord with ⟨f₀, hf₀, hf₀_zero⟩ | ⟨hx_star_pos, f₀, hf₀, hf₀_one⟩
        · set F_next := F'.erase f₀
          have hF_next_sub : F_next ⊆ F' := Finset.erase_subset f₀ F'
          have hlt_pot : F_next.card + E'.card < n := by
            have hlt_F : F_next.card < F'.card := Finset.card_erase_lt_of_mem hf₀
            omega
          have hx_load_next : ∀ e ∈ E',
              fractionalEdgeLoad hT F_next s t x_star e ≤ (c' e : ℝ) := fun e he ↦ by
            have hadd := fractionalEdgeLoad_eq_add_erase hT hf₀ s t x_star e
            rw [hf₀_zero, ite_self, zero_add] at hadd
            rw [← hadd]
            exact hx_star_load e he
          obtain ⟨m', FSeq', ESeq', J_next, hm'_le, hFS0, hES0, hFSm, hstep', hJ_sub, hobj_next,
              hload_next⟩ :=
            ih (F_next.card + E'.card) hlt_pot F_next E' c' x_star rfl
              (hF_next_sub.trans hF'_sub) hE'_sub hc'
              (fun f hf ↦ hact f (hF_next_sub hf))
              hx_load_next
              (fun f hf ↦ hx_star_box f (hF_next_sub hf))
          let FSeq : ℕ → Finset ι
            | 0 => F'
            | k + 1 => FSeq' k
          let ESeq : ℕ → Finset (Sym2 V)
            | 0 => E'
            | k + 1 => ESeq' k
          refine ⟨m' + 1, FSeq, ESeq, J_next, by omega, rfl, rfl, hFSm, ?_,
            hJ_sub.trans hF_next_sub, ?_, hload_next⟩
          · intro i hi
            cases i with
            | zero =>
              dsimp only [FSeq, ESeq]
              rw [hFS0, hES0]
              exact ⟨hF_next_sub, Finset.Subset.rfl, by omega⟩
            | succ k =>
              exact hstep' k (Nat.lt_of_succ_lt_succ hi)
          · have hobj_eq : lpObjective F' w x_star = lpObjective F_next w x_star := by
              rw [lpObjective_apply, lpObjective_apply, ← Finset.add_sum_erase _ _ hf₀,
                hf₀_zero, mul_zero, zero_add]
            linarith
        · set F_next := F'.erase f₀
          let c'' : Sym2 V → ℕ := fun e ↦
            @ite ℕ (usesEdge hT s t f₀ e) (Classical.propDecidable _) (c' e - 1) (c' e)
          have hF_next_sub : F_next ⊆ F' := Finset.erase_subset f₀ F'
          have hlt_pot : F_next.card + E'.card < n := by
            have hlt_F : F_next.card < F'.card := Finset.card_erase_lt_of_mem hf₀
            omega
          have hc''_pos : ∀ e ∈ E', 1 ≤ c'' e := fun e he ↦
            one_le_decremented_cap_of_unrelaxed hT hc' hunrel hx_star_load hx_star_pos hf₀
              hf₀_one he
          have hx_load_next : ∀ e ∈ E',
              fractionalEdgeLoad hT F_next s t x_star e ≤ (c'' e : ℝ) := by
            intro e he
            have hadd := fractionalEdgeLoad_eq_add_erase hT hf₀ s t x_star e
            rw [hf₀_one] at hadd
            have hcap_le := hx_star_load e he
            dsimp only [c'']
            split_ifs at hadd ⊢
            · rw [Nat.cast_sub (hc' e he), Nat.cast_one]
              linarith
            · linarith
          obtain ⟨m', FSeq', ESeq', J_next, hm'_le, hFS0, hES0, hFSm, hstep', hJ_sub,
              hobj_next, hload_next⟩ :=
            ih (F_next.card + E'.card) hlt_pot F_next E' c'' x_star rfl
              (hF_next_sub.trans hF'_sub) hE'_sub hc''_pos
              (fun f hf ↦ hact f (hF_next_sub hf))
              hx_load_next
              (fun f hf ↦ hx_star_box f (hF_next_sub hf))
          have hf₀_not_J : f₀ ∉ J_next := fun hm ↦
            (Finset.mem_erase.mp (hJ_sub hm)).1 rfl
          let FSeq : ℕ → Finset ι
            | 0 => F'
            | k + 1 => FSeq' k
          let ESeq : ℕ → Finset (Sym2 V)
            | 0 => E'
            | k + 1 => ESeq' k
          let J' := insert f₀ J_next
          refine ⟨m' + 1, FSeq, ESeq, J', by omega, rfl, rfl, hFSm, ?_,
            Finset.insert_subset hf₀ (hJ_sub.trans hF_next_sub), ?_, ?_⟩
          · intro i hi
            cases i with
            | zero =>
              dsimp only [FSeq, ESeq]
              rw [hFS0, hES0]
              exact ⟨hF_next_sub, Finset.Subset.rfl, by omega⟩
            | succ k =>
              exact hstep' k (Nat.lt_of_succ_lt_succ hi)
          · have hobj_split : lpObjective F' w x_star =
                w f₀ + lpObjective F_next w x_star := by
              rw [lpObjective_apply, lpObjective_apply, ← Finset.add_sum_erase _ _ hf₀,
                hf₀_one, mul_one]
            have hw_ins : requestWeight w J' = w f₀ + requestWeight w J_next := by
              rw [requestWeight_apply, requestWeight_apply, Finset.sum_insert hf₀_not_J]
            linarith
          · intro e he
            rw [edgeLoad_insert_of_notMem hT s t hf₀_not_J e]
            have hln := hload_next e he
            have hc1 := hc' e he
            dsimp only [c''] at hln
            split_ifs at hln ⊢ <;> omega

/-- **Quantitative Könemann–Parekh–Pritchard rounding**: iterated LP relaxation terminates in at
most `F.card + T.edgeFinset.card` monotone request/edge elimination steps and produces a subset
`J ⊆ F` of total weight at least `lpObjective F w x` whose load on every tree edge exceeds `c e`
by at most `2`. -/
theorem exists_kpp_rounding_steps {V ι : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (c : Sym2 V → ℕ) (hc : ∀ e ∈ T.edgeSet, 1 ≤ c e)
    (F : Finset ι) (s t : ι → V) (hne : ∀ f ∈ F, s f ≠ t f)
    (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT c F s t x) :
    ∃ (m : ℕ) (FSeq : ℕ → Finset ι) (ESeq : ℕ → Finset (Sym2 V)) (J : Finset ι),
      m ≤ F.card + T.edgeFinset.card ∧
      FSeq 0 = F ∧ ESeq 0 = T.edgeFinset ∧ FSeq m = ∅ ∧
      (∀ i < m, FSeq (i + 1) ⊆ FSeq i ∧ ESeq (i + 1) ⊆ ESeq i ∧
        (FSeq (i + 1)).card + (ESeq (i + 1)).card < (FSeq i).card + (ESeq i).card) ∧
      J ⊆ F ∧ lpObjective F w x ≤ requestWeight w J ∧
      ∀ e ∈ T.edgeSet, edgeLoad hT s t J e ≤ c e + 2 := by
  rw [isLPFeasible_iff] at hx
  obtain ⟨m, FSeq, ESeq, J, hm, hF0, hE0, hFm, hstep, hJ_sub, hobj, hload⟩ :=
    kpp_iterated_step T hT hw (F.card + T.edgeFinset.card) F T.edgeFinset c x rfl
      Finset.Subset.rfl (by simp)
      (fun e he ↦ hc e (T.mem_edgeFinset.mp he))
      (fun f hf ↦ exists_mem_edgeFinset_usesEdge hT (hne f hf))
      (fun e he ↦ hx.1 e (T.mem_edgeFinset.mp he))
      hx.2
  exact ⟨m, FSeq, ESeq, J, hm, hF0, hE0, hFm, hstep, hJ_sub, hobj,
    fun e he ↦ hload e (T.mem_edgeFinset.mpr he)⟩

/-- **Könemann–Parekh–Pritchard additive-two rounding theorem**: for any feasible fractional
solution `x` to unit-demand multicommodity flow with nonempty paths on a finite tree `T` with
positive integer capacities `c` and nonnegative weights `w`, there exists a request subset
`J ⊆ F` with `requestWeight w J ≥ lpObjective F w x` and `edgeLoad hT s t J e ≤ c e + 2` on
every tree edge `e`. -/
theorem thm_kpp {V ι : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (c : Sym2 V → ℕ) (hc : ∀ e ∈ T.edgeSet, 1 ≤ c e)
    (F : Finset ι) (s t : ι → V) (hne : ∀ f ∈ F, s f ≠ t f)
    (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT c F s t x) :
    ∃ J ⊆ F, lpObjective F w x ≤ requestWeight w J ∧
      ∀ e ∈ T.edgeSet, edgeLoad hT s t J e ≤ c e + 2 := by
  classical
  cases nonempty_fintype V
  obtain ⟨_, _, _, J, _, _, _, _, _, hJ_sub, hobj, hload⟩ :=
    exists_kpp_rounding_steps T hT c hc F s t hne w hw x hx
  exact ⟨J, hJ_sub, hobj, hload⟩

private theorem isLPFeasible_ratCast {V ι : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (c : Sym2 V → ℕ) (F : Finset ι) (s t : ι → V) (x : ι → ℚ)
    (hx_load : ∀ e ∈ T.edgeSet,
      (∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) ≤ c e)
    (hx_box : ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) :
    IsLPFeasible T hT c F s t (fun f ↦ (x f : ℝ)) := by
  rw [isLPFeasible_iff]
  refine ⟨fun e he ↦ ?_, fun f hf ↦ ?_⟩
  · rw [fractionalEdgeLoad_def]
    have hcast : (∑ f ∈ F, @ite ℝ (usesEdge hT s t f e) (Classical.propDecidable _)
        (x f : ℝ) 0) =
        ((∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _)
          (x f) 0 : ℚ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp
    rw [hcast]
    exact_mod_cast hx_load e he
  · exact ⟨by exact_mod_cast (hx_box f hf).1, by exact_mod_cast (hx_box f hf).2⟩

/-- Quantitative step-bounded Könemann–Parekh–Pritchard rounding for rationally encoded weights
`w : ι → ℚ` and fractional LP assignments `x : ι → ℚ`, bounding the number of monotone
relaxation/fixing steps by `F.card + T.edgeFinset.card`. -/
theorem exists_kpp_rounding_steps_rat {V ι : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (c : Sym2 V → ℕ) (hc : ∀ e ∈ T.edgeSet, 1 ≤ c e)
    (F : Finset ι) (s t : ι → V) (hne : ∀ f ∈ F, s f ≠ t f)
    (w : ι → ℚ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℚ)
    (hx_load : ∀ e ∈ T.edgeSet,
      (∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) ≤ c e)
    (hx_box : ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) :
    ∃ (m : ℕ) (FSeq : ℕ → Finset ι) (ESeq : ℕ → Finset (Sym2 V)) (J : Finset ι),
      m ≤ F.card + T.edgeFinset.card ∧
      FSeq 0 = F ∧ ESeq 0 = T.edgeFinset ∧ FSeq m = ∅ ∧
      (∀ i < m, FSeq (i + 1) ⊆ FSeq i ∧ ESeq (i + 1) ⊆ ESeq i ∧
        (FSeq (i + 1)).card + (ESeq (i + 1)).card < (FSeq i).card + (ESeq i).card) ∧
      J ⊆ F ∧ (∑ f ∈ F, w f * x f) ≤ (∑ f ∈ J, w f) ∧
      ∀ e ∈ T.edgeSet, edgeLoad hT s t J e ≤ c e + 2 := by
  have hxR := isLPFeasible_ratCast hT c F s t x hx_load hx_box
  obtain ⟨m, FSeq, ESeq, J, hm, hF0, hE0, hFm, hstep, hJ_sub, hobj, hload⟩ :=
    exists_kpp_rounding_steps T hT c hc F s t hne (fun f ↦ (w f : ℝ))
      (fun f hf ↦ by exact_mod_cast hw f hf) (fun f ↦ (x f : ℝ)) hxR
  refine ⟨m, FSeq, ESeq, J, hm, hF0, hE0, hFm, hstep, hJ_sub, ?_, hload⟩
  rw [lpObjective_apply, requestWeight_apply] at hobj
  exact_mod_cast hobj

/-- Rational-input specialization of `thm_kpp` for rationally encoded weights `w : ι → ℚ` and
fractional assignments `x : ι → ℚ`. -/
theorem thm_kpp_rat {V ι : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (c : Sym2 V → ℕ) (hc : ∀ e ∈ T.edgeSet, 1 ≤ c e)
    (F : Finset ι) (s t : ι → V) (hne : ∀ f ∈ F, s f ≠ t f)
    (w : ι → ℚ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℚ)
    (hx_load : ∀ e ∈ T.edgeSet,
      (∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) ≤ c e)
    (hx_box : ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) :
    ∃ J ⊆ F, (∑ f ∈ F, w f * x f) ≤ (∑ f ∈ J, w f) ∧
      ∀ e ∈ T.edgeSet, edgeLoad hT s t J e ≤ c e + 2 := by
  classical
  cases nonempty_fintype V
  obtain ⟨_, _, _, J, _, _, _, _, _, hJ_sub, hobj, hload⟩ :=
    exists_kpp_rounding_steps_rat T hT c hc F s t hne w hw x hx_load hx_box
  exact ⟨J, hJ_sub, hobj, hload⟩

end KPPRounding

end Papers.arxiv_2609_07949
