module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06832.HardIsolatedConcentration

/-!
# Information-Theoretic Lower Bound for Seeded Graph Matching

Formalization of the transposition invariance symmetry on hard-isolated vertices `J`
(`lem:transposition_invariance`) and the impossibility lower bound (`th:lower_SBM`) showing that
no permutation-equivariant estimator can achieve exact recovery with probability exceeding
`1 / 2 + o(1)` when `((a + b) / 2) * s^2 < 1 - α`, from Nicolas Fraiman and Michael Nisenzon,
*Exact recovery for seeded graph matching* (`arXiv:2602.06832`).

## Main declarations

- `swapEdge`, `hardSwapOmega`, `transposition_invariance_on_hardIsolated`.
- `exactRecovery_lowerBound`.

## Source correspondence

- `graph_matching.tex`, Section 4.1 (`lem:transposition_invariance`, `th:lower_SBM`).
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal

/-! ### 1. Transposition invariance on hard-isolated vertices -/

section TranspositionInvariance

/-- Swaps edge `{u, r}` with `{v, r}` for `r ∈ R` when `u, v ∉ R` and `u ≠ v`; fixes all other
unordered pairs. -/
noncomputable def swapEdge {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) (e : EdgeIndex V) : EdgeIndex V := by
  classical
  exact if u ∉ R ∧ v ∉ R ∧ u ≠ v ∧ ((∃ r ∈ R, s(u, r) = e.1) ∨ (∃ r ∈ R, s(v, r) = e.1))
    then ⟨e.1.map (Equiv.swap u v), by
      rcases e with ⟨p, hp⟩
      change ¬ Sym2.IsDiag (p.map (Equiv.swap u v))
      rwa [Sym2.isDiag_map (Equiv.swap u v).injective]⟩
    else e

private lemma swapEdge_involutive {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) : Function.Involutive (swapEdge R u v) := fun e ↦ by
  classical
  dsimp only [swapEdge]; split_ifs with h1 h2
  · apply Subtype.ext; change (e.1.map (Equiv.swap u v)).map (Equiv.swap u v) = e.1
    rw [Sym2.map_map]; exact Sym2.ind (fun _ _ ↦ by simp) e.1
  · exfalso; rcases h1 with ⟨hu, hv, huv, hre⟩; apply h2; refine ⟨hu, hv, huv, ?_⟩
    have hsw : ∀ r ∈ R, Equiv.swap u v r = r := fun r hr ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu (h ▸ hr)) (fun h ↦ hv (h ▸ hr))
    rcases hre with ⟨r, hr, hr_eq⟩ | ⟨r, hr, hr_eq⟩ <;> [right; left] <;> refine ⟨r, hr, ?_⟩ <;>
      [change s(v, r) = Sym2.map (Equiv.swap u v) e.1;
       change s(u, r) = Sym2.map (Equiv.swap u v) e.1] <;>
      rw [← hr_eq, Sym2.map_mk, hsw r hr] <;> simp
  · rfl

private lemma swapEdge_mk_of_mem {V : Type*} [DecidableEq V]
    {R : Finset V} {u v r : V} (hu : u ∉ R) (hv : v ∉ R) (huv : u ≠ v) (hr : r ∈ R)
    (hur : u ≠ r) (hvr : v ≠ r) : swapEdge R u v (mkEdgeIndex hur) = mkEdgeIndex hvr := by
  classical
  dsimp only [swapEdge]; rw [ite_eq_left ⟨hu, hv, huv, Or.inl ⟨r, hr, rfl⟩⟩]; apply Subtype.ext
  have hsr : Equiv.swap u v r = r :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu (h ▸ hr)) (fun h ↦ hv (h ▸ hr))
  change Sym2.map (Equiv.swap u v) s(u, r) = s(v, r); rw [Sym2.map_mk, Equiv.swap_apply_left, hsr]

private lemma swapEdge_mk_of_mem_right {V : Type*} [DecidableEq V]
    {R : Finset V} {u v r : V} (hu : u ∉ R) (hv : v ∉ R) (huv : u ≠ v) (hr : r ∈ R)
    (hvr : v ≠ r) (hur : u ≠ r) : swapEdge R u v (mkEdgeIndex hvr) = mkEdgeIndex hur := by
  classical
  dsimp only [swapEdge]; rw [ite_eq_left ⟨hu, hv, huv, Or.inr ⟨r, hr, rfl⟩⟩]; apply Subtype.ext
  have hsr : Equiv.swap u v r = r :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu (h ▸ hr)) (fun h ↦ hv (h ▸ hr))
  change Sym2.map (Equiv.swap u v) s(v, r) = s(u, r); rw [Sym2.map_mk, Equiv.swap_apply_right, hsr]

private lemma edgeProb_swapEdge {V : Type*} [DecidableEq V]
    (n : ℕ) (a b : ℝ) {lab : V → Bool} (R : Finset V) {u v : V} (hlab : lab u = lab v)
    (e : EdgeIndex V) : edgeProb n a b lab (swapEdge R u v e) = edgeProb n a b lab e := by
  classical
  dsimp only [swapEdge]; split_ifs with h
  · rcases e with ⟨p, hp⟩; refine Sym2.ind (fun x y hxy ↦ ?_) p hp
    have hlab_sw : ∀ z : V, lab (Equiv.swap u v z) = lab z := fun z ↦ by
      by_cases hzu : z = u; · subst hzu; simp [hlab]
      · by_cases hzv : z = v; · subst hzv; simp [hlab]
        · simp [Equiv.swap_apply_of_ne_of_ne hzu hzv]
    have hne1 : x ≠ y := by simpa using hxy
    have hne2 := (Equiv.swap u v).injective.ne hne1
    change edgeProb n a b lab (mkEdgeIndex hne2) = edgeProb n a b lab (mkEdgeIndex hne1)
    rw [edgeProb_mkEdgeIndex, edgeProb_mkEdgeIndex, hlab_sw x, hlab_sw y]
  · rfl

private abbrev edgeFreeA {V : Type*} (ω : SCBMOmega V) (e : EdgeIndex V) : Prop :=
  ¬ ((ω e).1 = true ∧ (ω e).2.1 = true)

private noncomputable def hardSwapEdgeMap {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) (ω : SCBMOmega V) (e : EdgeIndex V) : EdgeIndex V :=
  let e' := swapEdge R u v e; if edgeFreeA ω e ∧ edgeFreeA ω e' then e' else e

private lemma hardSwapEdgeMap_involutive {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) (ω : SCBMOmega V) :
    Function.Involutive (hardSwapEdgeMap R u v ω) := fun e ↦ by
  let e' := swapEdge R u v e; have hsw := swapEdge_involutive R u v e
  by_cases h : edgeFreeA ω e ∧ edgeFreeA ω e'
  · have h' : edgeFreeA ω e' ∧ edgeFreeA ω (swapEdge R u v e') := hsw ▸ ⟨h.2, h.1⟩
    change hardSwapEdgeMap R u v ω (hardSwapEdgeMap R u v ω e) = e
    rw [show hardSwapEdgeMap R u v ω e = e' from ite_eq_left h]
    change (if edgeFreeA ω e' ∧ edgeFreeA ω (swapEdge R u v e') then swapEdge R u v e' else e') = e
    rw [ite_eq_left h', hsw]
  · change hardSwapEdgeMap R u v ω (hardSwapEdgeMap R u v ω e) = e
    rw [show hardSwapEdgeMap R u v ω e = e from ite_eq_right h,
      show hardSwapEdgeMap R u v ω e = e from ite_eq_right h]

/-- Explicit transposition involution on `SCBMOmega V` for `u, v ∈ U`: swaps `ω {u, r}` and
`ω {v, r}` for every `r ∈ R` satisfying `¬ (graphA ω).Adj u r ∧ ¬ (graphA ω).Adj v r`, and leaves
all other edges unchanged. -/
noncomputable def hardSwapOmega {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) (ω : SCBMOmega V) : SCBMOmega V :=
  fun e ↦
    let e' := swapEdge R u v e
    if ¬ ((ω e).1 = true ∧ (ω e).2.1 = true) ∧ ¬ ((ω e').1 = true ∧ (ω e').2.1 = true)
    then ω e' else ω e

private lemma hardSwapOmega_eq_comp_hardSwapEdgeMap {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) (ω : SCBMOmega V) (e : EdgeIndex V) :
    hardSwapOmega R u v ω e = ω (hardSwapEdgeMap R u v ω e) := by
  dsimp only [hardSwapOmega, hardSwapEdgeMap, edgeFreeA]; split_ifs <;> rfl

private lemma hardSwapEdgeMap_hardSwapOmega {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) (ω : SCBMOmega V) (e : EdgeIndex V) :
    hardSwapEdgeMap R u v (hardSwapOmega R u v ω) e = hardSwapEdgeMap R u v ω e := by
  let e' := swapEdge R u v e; have hsw := swapEdge_involutive R u v e
  have hωe : hardSwapOmega R u v ω e =
      if edgeFreeA ω e ∧ edgeFreeA ω e' then ω e' else ω e := rfl
  have hωe' : hardSwapOmega R u v ω e' =
      if edgeFreeA ω e' ∧ edgeFreeA ω e then ω e else ω e' := by
    change (if ¬ ((ω e').1 = true ∧ (ω e').2.1 = true) ∧
        ¬ ((ω (swapEdge R u v e')).1 = true ∧ (ω (swapEdge R u v e')).2.1 = true)
      then ω (swapEdge R u v e') else ω e') = _
    rw [hsw]
  change (if edgeFreeA (hardSwapOmega R u v ω) e ∧ edgeFreeA (hardSwapOmega R u v ω) e'
    then e' else e) = if edgeFreeA ω e ∧ edgeFreeA ω e' then e' else e
  simp only [edgeFreeA, hωe, hωe']
  by_cases hc : edgeFreeA ω e ∧ edgeFreeA ω e'
  · have hc' : edgeFreeA ω e' ∧ edgeFreeA ω e := ⟨hc.2, hc.1⟩
    rw [ite_eq_left hc, ite_eq_left hc', ite_eq_left hc', ite_eq_left hc]
  · have hc' : ¬ (edgeFreeA ω e' ∧ edgeFreeA ω e) := fun h ↦ hc ⟨h.2, h.1⟩
    rw [ite_eq_right hc, ite_eq_right hc']

lemma hardSwapOmega_involutive {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) : Function.Involutive (hardSwapOmega R u v) := fun ω ↦ by
  funext e; rw [hardSwapOmega_eq_comp_hardSwapEdgeMap, hardSwapEdgeMap_hardSwapOmega,
    hardSwapOmega_eq_comp_hardSwapEdgeMap, hardSwapEdgeMap_involutive R u v ω e]

lemma graphA_hardSwapOmega {V : Type*} [DecidableEq V]
    (R : Finset V) (u v : V) (ω : SCBMOmega V) : graphA (hardSwapOmega R u v ω) = graphA ω := by
  ext x y; by_cases hxy : x = y
  · subst hxy; simp
  · simp only [graphA_adj_of_ne _ hxy, hardSwapOmega]; split_ifs <;> tauto

private lemma scbmModelMeasure_singleton_hardSwapOmega {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) {lab : V → Bool} {R : Finset V} {u v : V}
    (hlab : lab u = lab v) (ω : SCBMOmega V) :
    scbmModelMeasure a b s lab {hardSwapOmega R u v ω} = scbmModelMeasure a b s lab {ω} := by
  rw [scbmModelMeasure_def, scbmBaseMeasure_def, Measure.pi_singleton, Measure.pi_singleton]
  let τ := hardSwapEdgeMap R u v ω
  have hq : ∀ e, edgeProb (Fintype.card V) a b lab (τ e) =
      edgeProb (Fintype.card V) a b lab e := fun e ↦ by
    dsimp only [τ, hardSwapEdgeMap]; split_ifs <;> [exact edgeProb_swapEdge _ a b R hlab e; rfl]
  calc ∏ e : EdgeIndex V, edgeTripleMeasure (edgeProb (Fintype.card V) a b lab e) s
          {hardSwapOmega R u v ω e}
      = ∏ e : EdgeIndex V, edgeTripleMeasure (edgeProb (Fintype.card V) a b lab (τ e)) s
          {ω (τ e)} := Finset.prod_congr rfl fun e _ ↦ by
            rw [hardSwapOmega_eq_comp_hardSwapEdgeMap, hq e]
    _ = _ := Fintype.prod_equiv (hardSwapEdgeMap_involutive R u v ω).toPerm _ _ fun _ ↦ rfl

private lemma measurePreserving_of_involutive_singleton {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure α) (f : α → α)
    (hf : Function.Involutive f) (hP : ∀ x, P {f x} = P {x}) : MeasurePreserving f P P := by
  refine ⟨measurable_of_countable f, ?_⟩; rw [Measure.ext_iff_singleton]; intro x
  rw [Measure.map_apply (measurable_of_countable f) (measurableSet_singleton x),
    show f ⁻¹' {x} = {f x} from by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, hf y], fun h ↦ by rw [h, hf x]⟩, hP x]

lemma measurePreserving_hardSwapOmega {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) {lab : V → Bool} (R : Finset V) {u v : V}
    (hlab : lab u = lab v) :
    MeasurePreserving (hardSwapOmega R u v)
      (scbmModelMeasure a b s lab) (scbmModelMeasure a b s lab) :=
  measurePreserving_of_involutive_singleton _ _ (hardSwapOmega_involutive R u v)
    (scbmModelMeasure_singleton_hardSwapOmega a b s hlab)

private lemma graphBPrime_hardSwapOmega_of_hardIsolated {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {ω : SCBMOmega V} {u v : V}
    (hu : u ∈ hardIsolatedSet ω R π) (hv : v ∈ hardIsolatedSet ω R π) (huv : u ≠ v) :
    graphBPrime (hardSwapOmega R u v ω) = (graphBPrime ω).comap (Equiv.swap u v) := by
  have huU := hardIsolatedSet_subset_unrevealedSet ω R π hu
  have hvU := hardIsolatedSet_subset_unrevealedSet ω R π hv
  have huR : u ∉ R := (mem_unrevealedSet R u).mp huU
  have hvR : v ∉ R := (mem_unrevealedSet R v).mp hvU
  have huB := (mem_hardIsolatedSet_iff_graphBPrime ω R π u).mp hu
  have hvB := (mem_hardIsolatedSet_iff_graphBPrime ω R π v).mp hv
  have hnot_swap : ∀ {x y : V} (hxy : x ≠ y), ((x = u ∨ x = v) → y ∉ R) →
      ((y = u ∨ y = v) → x ∉ R) → swapEdge R u v (mkEdgeIndex hxy) = mkEdgeIndex hxy := by
    classical
    intro x y hxy h1 h2; dsimp only [swapEdge]; refine ite_eq_right fun ⟨_, _, _, hre⟩ ↦ ?_
    rcases hre with ⟨r, hr, hr_eq⟩ | ⟨r, hr, hr_eq⟩ <;>
      have hrm : r ∈ s(x, y) := by change r ∈ (mkEdgeIndex hxy).1; rw [← hr_eq]; simp
    · have hum : u ∈ s(x, y) := by change u ∈ (mkEdgeIndex hxy).1; rw [← hr_eq]; simp
      rcases Sym2.mem_iff.mp hum with rfl | rfl <;> rcases Sym2.mem_iff.mp hrm with rfl | rfl <;>
        first | exact huR hr | exact h1 (.inl rfl) hr | exact h2 (.inl rfl) hr
    · have hvm : v ∈ s(x, y) := by change v ∈ (mkEdgeIndex hxy).1; rw [← hr_eq]; simp
      rcases Sym2.mem_iff.mp hvm with rfl | rfl <;> rcases Sym2.mem_iff.mp hrm with rfl | rfl <;>
        first | exact hvR hr | exact h1 (.inr rfl) hr | exact h2 (.inr rfl) hr
  have hleft : ∀ x y : V, x ≠ y → (x = u ∨ x = v) →
      ((graphBPrime (hardSwapOmega R u v ω)).Adj x y ↔
        (graphBPrime ω).Adj (Equiv.swap u v x) (Equiv.swap u v y)) := by
    intro x y hxy hxuv; have hxy_sw := (Equiv.swap u v).injective.ne hxy
    by_cases hyR : y ∈ R
    · have hyu : y ≠ u := fun h ↦ huR (h ▸ hyR); have hyv : y ≠ v := fun h ↦ hvR (h ▸ hyR)
      have hsw_y : Equiv.swap u v y = y := Equiv.swap_apply_of_ne_of_ne hyu hyv
      have hsw_ne : Equiv.swap u v x ≠ y := by rwa [hsw_y] at hxy_sw
      have he_sw : swapEdge R u v (mkEdgeIndex hxy) = mkEdgeIndex hsw_ne := by
        rcases hxuv with rfl | rfl
        · simpa [Equiv.swap_apply_left] using swapEdge_mk_of_mem huR hvR huv hyR hxy hyv.symm
        · simpa [Equiv.swap_apply_right] using
            swapEdge_mk_of_mem_right huR hvR huv hyR hxy hyu.symm
      rw [hsw_y, graphBPrime_adj_of_ne _ hxy, graphBPrime_adj_of_ne _ hsw_ne]
      dsimp only [hardSwapOmega]; rw [he_sw]
      by_cases hcond : edgeFreeA ω (mkEdgeIndex hxy) ∧ edgeFreeA ω (mkEdgeIndex hsw_ne)
      · simp only [edgeFreeA] at hcond; rw [ite_eq_left hcond]
      · simp only [edgeFreeA] at hcond; rw [ite_eq_right hcond]
        have hbad : ∃ z, (z = u ∨ z = v) ∧ (graphA ω).Adj z y := by
          by_cases hA1 : ¬ edgeFreeA ω (mkEdgeIndex hxy)
          · exact ⟨x, hxuv, (graphA_adj_of_ne ω hxy).mpr (not_not.mp hA1)⟩
          · exact ⟨Equiv.swap u v x, by rcases hxuv with rfl | rfl <;> simp,
              (graphA_adj_of_ne ω hsw_ne).mpr (by
                by_contra h'; exact hcond ⟨not_not.mp (by simpa [edgeFreeA] using hA1), h'⟩)⟩
        have hnoB : ∀ w ∈ unrevealedSet R, ¬ (graphBPrime ω).Adj w y := by
          rcases hbad with ⟨z, rfl | rfl, hAz⟩ <;>
            [exact fun w hw ↦ huB.2.2.2 w hw y hyR hAz; exact fun w hw ↦ hvB.2.2.2 w hw y hyR hAz]
        exact iff_of_false
          ((graphBPrime_adj_of_ne ω hxy).mpr.mt
            (hnoB x (by rcases hxuv with rfl | rfl <;> assumption)))
          ((graphBPrime_adj_of_ne ω hsw_ne).mpr.mt
            (hnoB (Equiv.swap u v x) (by rcases hxuv with rfl | rfl <;> simp [huU, hvU])))
    · have hyU : y ∈ unrevealedSet R := (mem_unrevealedSet R y).mpr hyR
      have hns := hnot_swap hxy (fun _ ↦ hyR) (fun _ ↦ by rcases hxuv with rfl | rfl <;> assumption)
      have hyU' : Equiv.swap u v y ∈ unrevealedSet R := (mem_unrevealedSet R _).mpr fun hm ↦ by
        by_cases hyu : y = u; · subst hyu; simp [hvR] at hm
        · by_cases hyv : y = v; · subst hyv; simp [huR] at hm
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv] at hm; exact hyR hm
      exact iff_of_false (by
        rw [graphBPrime_adj_of_ne _ hxy]
        dsimp only [hardSwapOmega]; rw [hns, ite_self, ← graphBPrime_adj_of_ne ω hxy]
        rcases hxuv with rfl | rfl <;> [exact huB.2.2.1 y hyU; exact hvB.2.2.1 y hyU]) (by
        rcases hxuv with rfl | rfl <;>
          [simpa [Equiv.swap_apply_left] using hvB.2.2.1 _ hyU';
           simpa [Equiv.swap_apply_right] using huB.2.2.1 _ hyU'])
  ext x y; simp only [SimpleGraph.comap_adj]
  by_cases hxy : x = y; · subst hxy; simp
  · by_cases hxuv : x = u ∨ x = v; · exact hleft x y hxy hxuv
    · by_cases hyuv : y = u ∨ y = v
      · exact (SimpleGraph.adj_comm _ x y).trans
          ((hleft y x (Ne.symm hxy) hyuv).trans (SimpleGraph.adj_comm _ _ _))
      · have hns := hnot_swap hxy (fun h ↦ absurd h hxuv) (fun h ↦ absurd h hyuv)
        push Not at hxuv hyuv
        rw [graphBPrime_adj_of_ne _ hxy, Equiv.swap_apply_of_ne_of_ne hxuv.1 hxuv.2,
          Equiv.swap_apply_of_ne_of_ne hyuv.1 hyuv.2, graphBPrime_adj_of_ne ω hxy]
        dsimp only [hardSwapOmega]; rw [hns, ite_self]

lemma graphB_hardSwapOmega_of_hardIsolated {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {ω : SCBMOmega V} {u v : V}
    (hu : u ∈ hardIsolatedSet ω R π) (hv : v ∈ hardIsolatedSet ω R π) (huv : u ≠ v) :
    graphB π (hardSwapOmega R u v ω) = (graphB π ω).comap (Equiv.swap (π u) (π v)) := by
  ext x y; simp only [graphB_adj_apply, SimpleGraph.comap_adj,
    graphBPrime_hardSwapOmega_of_hardIsolated hu hv huv]
  have hsw : ∀ z : V, Equiv.swap u v (π.symm z) = π.symm (Equiv.swap (π u) (π v) z) := fun z ↦ by
    apply π.injective; simp only [Equiv.apply_symm_apply]
    by_cases hzu : z = π u; · subst hzu; simp
    · by_cases hzv : z = π v; · subst hzv; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hzu (by rw [← h, Equiv.apply_symm_apply]))
          (fun h ↦ hzv (by rw [← h, Equiv.apply_symm_apply])),
          Equiv.swap_apply_of_ne_of_ne hzu hzv, Equiv.apply_symm_apply]
  rw [hsw x, hsw y]

private lemma hardIsolatedSet_subset_hardSwapOmega {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {ω : SCBMOmega V} {u v : V}
    (hu : u ∈ hardIsolatedSet ω R π) (hv : v ∈ hardIsolatedSet ω R π) (huv : u ≠ v) :
    hardIsolatedSet ω R π ⊆ hardIsolatedSet (hardSwapOmega R u v ω) R π := by
  have huU := hardIsolatedSet_subset_unrevealedSet ω R π hu
  have hvU := hardIsolatedSet_subset_unrevealedSet ω R π hv
  have hswapU : ∀ z : V, z ∈ unrevealedSet R ↔ Equiv.swap u v z ∈ unrevealedSet R := fun z ↦ by
    by_cases hzu : z = u; · subst hzu; simp [huU, hvU]
    · by_cases hzv : z = v; · subst hzv; simp [huU, hvU]
      · simp [Equiv.swap_apply_of_ne_of_ne hzu hzv]
  have hfix : ∀ r ∈ R, Equiv.swap u v r = r := fun r hr ↦ Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ (mem_unrevealedSet R u).mp huU (h ▸ hr))
    (fun h ↦ (mem_unrevealedSet R v).mp hvU (h ▸ hr))
  intro x hx; have hxB := (mem_hardIsolatedSet_iff_graphBPrime ω R π x).mp hx
  rw [mem_hardIsolatedSet_iff_graphBPrime, mem_isolatedIntersectSet_iff_graphBPrime,
    graphA_hardSwapOmega, graphBPrime_hardSwapOmega_of_hardIsolated hu hv huv]
  simp only [SimpleGraph.comap_adj]
  have hxI := (mem_isolatedIntersectSet_iff_graphBPrime ω R π x).mp hxB.1
  have hsw_J : Equiv.swap u v x ∈ hardIsolatedSet ω R π := by
    by_cases hxu : x = u; · subst hxu; simpa using hv
    · by_cases hxv : x = v; · subst hxv; simpa using hu
      · rwa [Equiv.swap_apply_of_ne_of_ne hxu hxv]
  have hswB := (mem_hardIsolatedSet_iff_graphBPrime ω R π (Equiv.swap u v x)).mp hsw_J
  refine ⟨⟨hxI.1, fun z ⟨hAz, hBz⟩ ↦ ?_⟩, hxB.2.1,
    fun z hz hBz ↦ hswB.2.2.1 (Equiv.swap u v z) ((hswapU z).mp hz) hBz,
    fun y hy r hr hAr hBr ↦ by
      rw [hfix r hr] at hBr; exact hxB.2.2.2 (Equiv.swap u v y) ((hswapU y).mp hy) r hr hAr hBr⟩
  by_cases hzU : z ∈ unrevealedSet R
  · exact hswB.2.2.1 (Equiv.swap u v z) ((hswapU z).mp hzU) hBz
  · have hzR : z ∈ R := by rwa [mem_unrevealedSet, not_not] at hzU
    rw [hfix z hzR] at hBz
    exact hxB.2.2.2 (Equiv.swap u v x) ((hswapU x).mp hxI.1) z hzR hAz hBz

lemma hardIsolatedSet_hardSwapOmega {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {ω : SCBMOmega V} {u v : V}
    (hu : u ∈ hardIsolatedSet ω R π) (hv : v ∈ hardIsolatedSet ω R π) (huv : u ≠ v) :
    hardIsolatedSet (hardSwapOmega R u v ω) R π = hardIsolatedSet ω R π := by
  have hfwd := hardIsolatedSet_subset_hardSwapOmega hu hv huv
  have hbwd := hardIsolatedSet_subset_hardSwapOmega (hfwd hu) (hfwd hv) huv
  rw [hardSwapOmega_involutive R u v ω] at hbwd; exact Finset.Subset.antisymm hbwd hfwd

/-- **Transposition invariance on `J`**: for any `u, v ∈ U` with `u ≠ v` and `lab u = lab v`,
`hardSwapOmega R u v` is measure-preserving under `scbmModelMeasure a b s lab`, preserves `A`,
preserves `J`, and transposes `(π u, π v)` in `B` whenever `u, v ∈ J`. -/
theorem transposition_invariance_on_hardIsolated {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) {lab : V → Bool} (R : Finset V) (π : Equiv.Perm V)
    {u v : V} (huv : u ≠ v) (hlab : lab u = lab v) :
    Function.Involutive (hardSwapOmega R u v) ∧
      MeasurePreserving (hardSwapOmega R u v)
        (scbmModelMeasure a b s lab) (scbmModelMeasure a b s lab) ∧
      (∀ ω, graphA (hardSwapOmega R u v ω) = graphA ω) ∧
      (∀ ω, u ∈ hardIsolatedSet ω R π → v ∈ hardIsolatedSet ω R π →
        graphB π (hardSwapOmega R u v ω) = (graphB π ω).comap (Equiv.swap (π u) (π v)) ∧
        hardIsolatedSet (hardSwapOmega R u v ω) R π = hardIsolatedSet ω R π) :=
  ⟨hardSwapOmega_involutive R u v, measurePreserving_hardSwapOmega a b s R hlab,
    graphA_hardSwapOmega R u v, fun _ hu hv ↦
      ⟨graphB_hardSwapOmega_of_hardIsolated hu hv huv, hardIsolatedSet_hardSwapOmega hu hv huv⟩⟩

end TranspositionInvariance

/-! ### 2. Impossibility lower bound below the threshold -/

section ExactRecoveryLowerBound

private lemma fixesSeeds_swap_of_stabilizesSeeds {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} (hstab : StabilizesSeeds R π) {u v : V}
    (hu : u ∈ unrevealedSet R) (hv : v ∈ unrevealedSet R) :
    FixesSeeds R (Equiv.swap (π u) (π v)) := fun _ hr ↦ Equiv.swap_apply_of_ne_of_ne
  (fun h ↦ (mem_unrevealedSet R (π u)).mp (permRestrictUnrevealed π hstab ⟨u, hu⟩).2 (h ▸ hr))
  (fun h ↦ (mem_unrevealedSet R (π v)).mp (permRestrictUnrevealed π hstab ⟨v, hv⟩).2 (h ▸ hr))

/-- **Information-theoretic lower bound (`th:lower_SBM`)**: for an admissible SCSBM sequence below
the threshold `((a + b) / 2) * s^2 < 1 - α`, no permutation-equivariant estimator can achieve
exact recovery with probability exceeding `1 / 2 + o(1)`. -/
theorem exactRecovery_lowerBound {α : ℝ} {Rseq : (n : ℕ) → Finset (Fin n)}
    {labSeq : (n : ℕ) → Fin n → Bool}
    (hseq : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hs_cond : ((a + b) / 2) * (s : ℝ) ^ 2 < 1 - α)
    (estSeq : (m : ℕ) → MatchingEstimator (Fin (2 * m + 2)))
    (hest : ∀ m, IsPermEquivariant (Rseq (2 * m + 2)) (estSeq m)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m (π : Equiv.Perm (Fin (2 * m + 2))),
        StabilizesSeeds (Rseq (2 * m + 2)) π →
        ∀ (πR : Fin (2 * m + 2) → Fin (2 * m + 2)) (σR : Fin (2 * m + 2) → Bool),
          let n := 2 * m + 2
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | estSeq m (graphA ω) (graphB π ω) πR σR = π} ≤ 1 / 2 + err m := by
  obtain ⟨err, herr_tendsto, herr⟩ := exists_two_sameComm_hardIsolated_whp hseq ha hb s hs_cond
  refine ⟨err, herr_tendsto, fun m π hstab πR σR ↦ ?_⟩; classical
  let n := 2 * m + 2; let R := Rseq n; let lab := labSeq n; let P := scbmModelMeasure a b s lab
  let S : SCBMOmega (Fin n) → Finset (Fin n × Fin n) := fun ω ↦
    (hardIsolatedSet ω R π ×ˢ hardIsolatedSet ω R π).filter fun p ↦ p.1 ≠ p.2 ∧ lab p.1 = lab p.2
  let pick : Finset (Fin n × Fin n) → Fin n × Fin n :=
    fun F ↦ if h : ∃ p, p ∈ F then Classical.choose h else (0, 0)
  let Φ : SCBMOmega (Fin n) → SCBMOmega (Fin n) :=
    fun ω ↦ if (S ω).Nonempty then hardSwapOmega R (pick (S ω)).1 (pick (S ω)).2 ω else ω
  let Good : Set (SCBMOmega (Fin n)) := {ω | (S ω).Nonempty}
  have hpick : ∀ ω ∈ Good, (pick (S ω)).1 ∈ hardIsolatedSet ω R π ∧
      (pick (S ω)).2 ∈ hardIsolatedSet ω R π ∧
      (pick (S ω)).1 ≠ (pick (S ω)).2 ∧ lab (pick (S ω)).1 = lab (pick (S ω)).2 := fun ω hω ↦ by
    have hne : ∃ p, p ∈ S ω := hω
    have hp : pick (S ω) ∈ S ω := by
      change (if h : ∃ p, p ∈ S ω then Classical.choose h else (0, 0)) ∈ S ω
      rw [dite_eq_left hne]; exact Classical.choose_spec hne
    rcases Finset.mem_filter.mp hp with ⟨hp', hne', hlab⟩
    exact ⟨(Finset.mem_product.mp hp').1, (Finset.mem_product.mp hp').2, hne', hlab⟩
  have hS_inv : ∀ ω ∈ Good, S (Φ ω) = S ω := fun ω hω ↦ by
    rcases hpick ω hω with ⟨huJ, hvJ, hne, _⟩
    ext p; simp only [S, Finset.mem_filter, Finset.mem_product,
      show Φ ω = hardSwapOmega R (pick (S ω)).1 (pick (S ω)).2 ω from ite_eq_left hω,
      hardIsolatedSet_hardSwapOmega huJ hvJ hne]
  have hΦ_inv : Function.Involutive Φ := fun ω ↦ by
    by_cases hω : (S ω).Nonempty
    · have hS' := hS_inv ω hω
      have hω' : (S (Φ ω)).Nonempty := hS'.symm ▸ hω
      have hΦ1 : Φ ω = hardSwapOmega R (pick (S ω)).1 (pick (S ω)).2 ω := ite_eq_left hω
      have hΦ2 : Φ (Φ ω) = hardSwapOmega R (pick (S (Φ ω))).1 (pick (S (Φ ω))).2 (Φ ω) :=
        ite_eq_left hω'
      rw [hΦ2, hS', hΦ1, hardSwapOmega_involutive]
    · have h1 : Φ ω = ω := ite_eq_right hω; change Φ (Φ ω) = ω; rw [h1, h1]
  have hΦ_mp := measurePreserving_of_involutive_singleton P Φ hΦ_inv fun ω ↦ by
    by_cases hω : (S ω).Nonempty
    · rcases hpick ω hω with ⟨_, _, _, hlab⟩
      rw [show Φ ω = hardSwapOmega R (pick (S ω)).1 (pick (S ω)).2 ω from ite_eq_left hω]
      exact scbmModelMeasure_singleton_hardSwapOmega a b s hlab ω
    · rw [show Φ ω = ω from ite_eq_right hω]
  let E : Set (SCBMOmega (Fin n)) := {ω | estSeq m (graphA ω) (graphB π ω) πR σR = π}
  let A : Set (SCBMOmega (Fin n)) := E ∩ Good
  have hdisj : Disjoint A (Φ ⁻¹' A) := Set.disjoint_left.mpr fun ω ⟨hE, hω⟩ ⟨hE', _⟩ ↦ by
    rcases hpick ω hω with ⟨huJ, hvJ, hne, _⟩
    have hΦ : Φ ω = hardSwapOmega R (pick (S ω)).1 (pick (S ω)).2 ω := ite_eq_left hω
    let u := (pick (S ω)).1; let v := (pick (S ω)).2; let τ := Equiv.swap (π u) (π v)
    have hτ := fixesSeeds_swap_of_stabilizesSeeds hstab
      (hardIsolatedSet_subset_unrevealedSet ω R π huJ)
      (hardIsolatedSet_subset_unrevealedSet ω R π hvJ)
    have heq1 : estSeq m (graphA (Φ ω)) (graphB π (Φ ω)) πR σR = π := hE'
    rw [show graphA (Φ ω) = graphA ω from hΦ ▸ graphA_hardSwapOmega R u v ω,
      show graphB π (Φ ω) = (graphB π ω).comap τ.symm from by
        rw [hΦ, show τ.symm = Equiv.swap (π u) (π v) from Equiv.symm_swap _ _]
        exact graphB_hardSwapOmega_of_hardIsolated huJ hvJ hne,
      hest m (graphA ω) (graphB π ω) πR σR τ hτ, hE] at heq1
    have hval := congrFun heq1 u; simp only [Function.comp_apply, τ, Equiv.swap_apply_left] at hval
    exact hne (π.injective hval.symm)
  have hP_pre : P.real (Φ ⁻¹' A) = P.real A := by
    have hA_meas : NullMeasurableSet A P := (MeasurableSet.of_discrete (s := A)).nullMeasurableSet
    rw [measureReal_def, hΦ_mp.measure_preimage hA_meas, ← measureReal_def]
  have hunion := (measureReal_union (μ := P) hdisj (.of_discrete)
    (measure_ne_top P A) (measure_ne_top P (Φ ⁻¹' A))).symm
  have h1 : P.real (A ∪ Φ ⁻¹' A) ≤ 1 :=
    probReal_univ (μ := P) ▸ measureReal_mono (Set.subset_univ _)
  have hGood_prob : P.real Good ≥ 1 - err m := le_trans (herr m π) (measureReal_mono
    fun ω ⟨u, hu, v, hv, huv, hlab⟩ ↦
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv, hlab⟩⟩)
  have hGoodc : P.real Goodᶜ ≤ err m := by
    rw [measureReal_compl (.of_discrete), probReal_univ]; linarith
  have hE_le := le_trans (measureReal_mono (μ := P) (show E ⊆ A ∪ Goodᶜ from fun ω hE ↦
    (em (ω ∈ Good)).elim (fun hG ↦ Or.inl ⟨hE, hG⟩) (fun hGc ↦ Or.inr hGc)))
    (measureReal_union_le A Goodᶜ)
  linarith

end ExactRecoveryLowerBound

end Papers.arxiv_2602_06832
