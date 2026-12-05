module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.SubadditiveCase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
# Parameterized Complexity by Maximum Component Count `α_ℐ` (Section 6, Theorem 7)

This module formalizes the first parameterized complexity result of Section 6 of Pawlowski and
Froese (`arXiv:2604.24237`, Theorem 7 / `thm:parameter-alpha`):

* `alphaParam`: the parameter `α_ℐ`, defined as the maximum number of interval components of any
  non-empty exposed part in `ℰ_ℐ`.
* `card_exposedPartsFinset_le_of_alpha`: `|ℰ_ℐ| ≤ (2 · |ℐ|²)^{α_ℐ}` (`O(n^{2α_ℐ})`).
* `computeExposedByAlphaM`: iterative-deepening XP enumerator computing the exact deduplicated list
  of all non-empty exposed parts in `ℰ_ℐ` without requiring `α_ℐ` as input.
* `solveByAlphaM` and `solveByAlphaM_correct_and_time`: complete `TimeM ℕ` algorithm solving `f-IO`
  in `O((2n + 2)^{2α_ℐ + 4})` time (and therefore in polynomial time whenever `α_ℐ` is constant,
  see `solveByAlphaM_poly_of_const_alpha`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-! ### Parameter `α_ℐ` and cardinality bound (`thm:parameter-alpha`) -/

/-- The parameter `α_ℐ`: the maximum number of interval components of any non-empty exposed part in
`ℰ_ℐ` (or `0` if `ℰ_ℐ = ∅`, i.e., `ℐ = ∅`). -/
noncomputable def alphaParam (ℐ : Finset RealInterval) : ℕ :=
  (exposedPartsFinset ℐ).sup fun E => (intervalComponents E).length

theorem alphaParam_eq_sup (ℐ : Finset RealInterval) :
    alphaParam ℐ = (exposedPartsFinset ℐ).sup fun E => (intervalComponents E).length := by
  unfold alphaParam; rfl

theorem length_intervalComponents_le_alphaParam {ℐ : Finset RealInterval} {E : Set ℝ}
    (hE : E ∈ exposedParts ℐ) :
    (intervalComponents E).length ≤ alphaParam ℐ :=
  Finset.le_sup (f := fun S => (intervalComponents S).length) (mem_exposedPartsFinset.mpr hE)

theorem alphaParam_empty : alphaParam ∅ = 0 := by
  unfold alphaParam
  have h : exposedPartsFinset ∅ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro E hE
    obtain ⟨_, I, hI, _⟩ := mem_exposedParts_iff.mp (mem_exposedPartsFinset.mp hE)
    exact Finset.notMem_empty I hI
  rw [h]
  rfl

theorem alphaParam_pos_of_nonempty {ℐ : Finset RealInterval} (hne : ℐ.Nonempty) :
    0 < alphaParam ℐ := by
  obtain ⟨I, hI⟩ := hne
  have hE : I.toSet ∈ exposedParts ℐ :=
    mem_exposedParts_iff.mpr ⟨⟨I.startPt, RealInterval.startPt_mem I⟩, I, hI, ∅,
      Finset.empty_subset _, Finset.notMem_empty I, by rw [coveredArea_empty, Set.sdiff_empty]⟩
  have hle := length_intervalComponents_le_alphaParam hE
  rw [intervalComponents_singleton] at hle
  exact hle

/-- Every exposed part in `ℰ_ℐ` has at most `|ℐ|` interval components, so `α_ℐ ≤ |ℐ|`. -/
theorem alphaParam_le_card (ℐ : Finset RealInterval) : alphaParam ℐ ≤ ℐ.card := by
  classical
  unfold alphaParam
  refine Finset.sup_le fun E hE => ?_
  obtain ⟨hEne, I, hI, P, hP, hI_not, hIP⟩ := mem_exposedParts_iff.mp (mem_exposedPartsFinset.mp hE)
  obtain ⟨cs, hcs⟩ :=
    exists_intervalDecomposition_of_mem_exposedParts (mem_exposedPartsFinset.mp hE)
  rw [intervalComponents_eq hcs]
  obtain ⟨ds, hds⟩ := exists_intervalDecomposition_coveredArea hP
  -- Map each gap `i` (`0 ≤ i < cs.length - 1`) to a component `D ∈ ds` covering `cs[i].endPt`.
  have hgap_ex : ∀ i : Fin (cs.length - 1),
      ∃ D ∈ ds, cs[i.val].endPt ∈ D.toSet ∧ D.endPt ≤ (cs[i.val + 1]'(by omega)).startPt := by
    intro i
    have hi : i.val < cs.length := by omega
    have hi1 : i.val + 1 < cs.length := by omega
    have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) i.val (i.val + 1) hi hi1 (by omega)
    have hsub1 : (cs[i.val]'hi).toSet ⊆ I.toSet := fun x hx =>
      (hIP ▸ hcs.mem_iff.mpr ⟨cs[i.val]'hi, List.getElem_mem hi, hx⟩).1
    have hsub2 : (cs[i.val + 1]'hi1).toSet ⊆ I.toSet := fun x hx =>
      (hIP ▸ hcs.mem_iff.mpr ⟨cs[i.val + 1]'hi1, List.getElem_mem hi1, hx⟩).1
    have hend_I : (cs[i.val]'hi).endPt ∈ I.toSet :=
      ⟨le_trans ((RealInterval.toSet_subset_iff _ _).mp hsub1).1 (le_of_lt (cs[i.val]'hi).lt),
       lt_trans hpw (lt_of_lt_of_le (cs[i.val + 1]'hi1).lt
         ((RealInterval.toSet_subset_iff _ _).mp hsub2).2)⟩
    have hend_not_E : (cs[i.val]'hi).endPt ∉ E := hcs.notMem_endPt (List.getElem_mem hi)
    have hend_P : (cs[i.val]'hi).endPt ∈ coveredArea P := by
      by_contra hnot
      exact hend_not_E (hIP ▸ ⟨hend_I, hnot⟩)
    obtain ⟨D, hD_mem, hxD⟩ := hds.mem_iff.mp hend_P
    refine ⟨D, hD_mem, hxD, ?_⟩
    by_contra hgt; push Not at hgt
    have hs_D : (cs[i.val + 1]'hi1).startPt ∈ D.toSet :=
      ⟨le_trans hxD.1 (le_of_lt hpw), hgt⟩
    have hs_P : (cs[i.val + 1]'hi1).startPt ∈ coveredArea P := hds.mem_iff.mpr ⟨D, hD_mem, hs_D⟩
    have hs_E : (cs[i.val + 1]'hi1).startPt ∈ E :=
      hcs.mem_iff.mpr ⟨cs[i.val + 1]'hi1, List.getElem_mem hi1, RealInterval.startPt_mem _⟩
    exact (hIP ▸ hs_E).2 hs_P
  let gMap : Fin (cs.length - 1) → RealInterval := fun i => (hgap_ex i).choose
  have hg_mem : ∀ i, gMap i ∈ ds.toFinset := fun i =>
    List.mem_toFinset.mpr (hgap_ex i).choose_spec.1
  have hg_inj : Function.Injective gMap := by
    have hlt_false : ∀ a b : Fin (cs.length - 1), gMap a = gMap b → a.val < b.val → False := by
      intro a b hab hlt
      have ha := (hgap_ex a).choose_spec.2
      have hb := (hgap_ex b).choose_spec.2
      have hba1 : a.val + 1 ≤ b.val := by omega
      have hle_end : (cs[a.val + 1]'(by omega)).startPt < (cs[b.val]'(by omega)).endPt := by
        rcases eq_or_lt_of_le hba1 with heq | hlt'
        · have : cs[a.val + 1]'(by omega) = cs[b.val]'(by omega) := by congr 1
          rw [this]; exact (cs[b.val]'(by omega)).lt
        · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) (a.val + 1) b.val
            (by omega) (by omega) hlt'
          linarith [(cs[a.val + 1]'(by omega)).lt, (cs[b.val]'(by omega)).lt]
      have hD_eq : (hgap_ex a).choose = (hgap_ex b).choose := hab
      rw [← hD_eq] at hb
      linarith [ha.2, hb.1.2]
    intro a b hab
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact False.elim (hlt_false a b hab hlt)
    · exact Fin.ext heq
    · exact False.elim (hlt_false b a hab.symm hgt)
  have hcard_gap : cs.length - 1 ≤ ds.length := by
    have h1 := Finset.card_le_card_of_injOn (s := Finset.univ) gMap (fun i _ => hg_mem i)
      (fun a _ b _ h => hg_inj h)
    calc cs.length - 1 = (Finset.univ : Finset (Fin (cs.length - 1))).card := by simp
      _ ≤ ds.toFinset.card := h1
      _ ≤ ds.length := List.toFinset_card_le ds
  have hds_le_P : ds.length ≤ P.card :=
    hds.length_le_card P (by ext x; simp [mem_coveredArea])
  have hP_lt : P.card < ℐ.card := by
    have hss : P ⊂ ℐ := Finset.ssubset_iff_subset_ne.mpr ⟨hP, fun h => hI_not (h ▸ hI)⟩
    exact Finset.card_lt_card hss
  omega

/-- Every component of a non-empty exposed part `E ∈ ℰ_ℐ` has both endpoints in
`endpointsFinset ℐ`. -/
theorem exposedPart_component_endpoints_mem {ℐ : Finset RealInterval} {E : Set ℝ}
    (hE : E ∈ exposedParts ℐ) {C : RealInterval} (hC : C ∈ intervalComponents E) :
    C.startPt ∈ endpointsFinset ℐ ∧ C.endPt ∈ endpointsFinset ℐ := by
  obtain ⟨_, I, hI, P, hP, _, hIP⟩ := mem_exposedParts_iff.mp hE
  have hdec := (gridOf ℐ).isIntervalDecomposition_componentsOfMask (exposedDiffMask ℐ I P)
  rw [setOfMask_exposedDiffMask hI hP, hIP] at hdec
  rw [intervalComponents_eq hdec] at hC
  exact component_endpoints_mem_gridOf hC

/-- **Theorem 7 (`thm:parameter-alpha`), cardinality bound**:
`|ℰ_ℐ| ≤ (2 · |ℐ|²)^{α_ℐ}` (`O(n^{2α_ℐ})`). -/
theorem card_exposedPartsFinset_le_of_alpha (ℐ : Finset RealInterval) :
    (exposedPartsFinset ℐ).card ≤ (2 * ℐ.card ^ 2) ^ alphaParam ℐ := by
  classical
  by_cases hne : ℐ.Nonempty
  · have hα_pos : 0 < alphaParam ℐ := alphaParam_pos_of_nonempty hne
    set α := alphaParam ℐ
    let ep := endpointsFinset ℐ
    let pairs := (ep ×ˢ ep).filter fun p : ℝ × ℝ => p.1 < p.2
    have hcard_pairs : pairs.card ≤ 2 * ℐ.card ^ 2 := by
      have hdisj : Disjoint pairs ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; linarith
      have hswap : ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1).card = pairs.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp_p, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp_p
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
        · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq
          obtain ⟨hq_p, hlt⟩ := Finset.mem_filter.mp hq
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq_p
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
      have hsub : pairs ∪ ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1) ⊆ ep ×ˢ ep :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hswap, Finset.card_product] at hle
      have hep : ep.card ≤ 2 * ℐ.card := card_endpointsFinset_le ℐ
      have hsq : ep.card * ep.card ≤ (2 * ℐ.card) * (2 * ℐ.card) := Nat.mul_le_mul hep hep
      nlinarith
    -- Map each `E ∈ exposedPartsFinset ℐ` to a padded `α`-tuple of endpoint pairs in `pairs`.
    let encode : Set ℝ → (Fin α → {p : ℝ × ℝ // p ∈ pairs}) := fun E k =>
      if hE : E ∈ exposedPartsFinset ℐ then
        let hE_exp := mem_exposedPartsFinset.mp hE
        let cs := intervalComponents E
        have hpos : 0 < cs.length := by
          obtain ⟨cs', hcs'⟩ := exists_intervalDecomposition_of_mem_exposedParts hE_exp
          rw [show cs = cs' from intervalComponents_eq hcs']
          obtain ⟨x, hx⟩ := (mem_exposedParts_iff.mp hE_exp).1
          obtain ⟨C, hC, _⟩ := hcs'.mem_iff.mp hx
          exact List.length_pos_of_mem hC
        let c := cs[min k.val (cs.length - 1)]'(by omega)
        ⟨(c.startPt, c.endPt), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr (exposedPart_component_endpoints_mem hE_exp (List.getElem_mem _)),
           c.lt⟩⟩
      else
        let I0 := hne.choose
        let hI0 := hne.choose_spec
        ⟨(I0.startPt, I0.endPt), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨startPt_mem_endpointsFinset hI0, endPt_mem_endpointsFinset hI0⟩,
           I0.lt⟩⟩
    have hinj : Set.InjOn encode ↑(exposedPartsFinset ℐ) := by
      intro E₁ hE₁ E₂ hE₂ heq
      have hE₁_in : E₁ ∈ exposedPartsFinset ℐ := Finset.mem_coe.mp hE₁
      have hE₂_in : E₂ ∈ exposedPartsFinset ℐ := Finset.mem_coe.mp hE₂
      have hE₁_exp := mem_exposedPartsFinset.mp hE₁_in
      have hE₂_exp := mem_exposedPartsFinset.mp hE₂_in
      obtain ⟨cs₁, hcs₁⟩ := exists_intervalDecomposition_of_mem_exposedParts hE₁_exp
      obtain ⟨cs₂, hcs₂⟩ := exists_intervalDecomposition_of_mem_exposedParts hE₂_exp
      have hcs₁_eq : intervalComponents E₁ = cs₁ := intervalComponents_eq hcs₁
      have hcs₂_eq : intervalComponents E₂ = cs₂ := intervalComponents_eq hcs₂
      have hpos₁ : 0 < cs₁.length := by
        obtain ⟨x, hx⟩ := (mem_exposedParts_iff.mp hE₁_exp).1
        obtain ⟨C, hC, _⟩ := hcs₁.mem_iff.mp hx
        exact List.length_pos_of_mem hC
      have hpos₂ : 0 < cs₂.length := by
        obtain ⟨x, hx⟩ := (mem_exposedParts_iff.mp hE₂_exp).1
        obtain ⟨C, hC, _⟩ := hcs₂.mem_iff.mp hx
        exact List.length_pos_of_mem hC
      have hle₁ : cs₁.length ≤ α := hcs₁_eq ▸ length_intervalComponents_le_alphaParam hE₁_exp
      have hle₂ : cs₂.length ≤ α := hcs₂_eq ▸ length_intervalComponents_le_alphaParam hE₂_exp
      have hptwise : ∀ k : Fin α,
          let c₁ := cs₁[min k.val (cs₁.length - 1)]'(by omega)
          let c₂ := cs₂[min k.val (cs₂.length - 1)]'(by omega)
          (c₁.startPt, c₁.endPt) = (c₂.startPt, c₂.endPt) := by
        intro k
        have hk := congrArg Subtype.val (congrFun heq k)
        dsimp only [encode] at hk
        simp only [hE₁_in, hE₂_in, ↓reduceDIte] at hk
        simpa [hcs₁_eq, hcs₂_eq] using hk
      -- Lengths must match because consecutive genuine components strictly increase `startPt`.
      have hlen_lt_false : ∀ (S₁ S₂ : Set ℝ) (L₁ L₂ : List RealInterval)
          (_ : IsIntervalDecomposition S₁ L₁) (h₂ : IsIntervalDecomposition S₂ L₂)
          (hpos1 : 0 < L₁.length) (hpos2 : 0 < L₂.length) (_ : L₂.length ≤ α),
          (∀ k : Fin α,
            (L₁[min k.val (L₁.length - 1)]'(by omega)).startPt =
            (L₂[min k.val (L₂.length - 1)]'(by omega)).startPt) →
          L₁.length < L₂.length → False := by
        intro _ _ L₁ L₂ _ h₂ hpos1 hpos2 hle2 hpt hlt
        let k₁ : Fin α := ⟨L₁.length - 1, by omega⟩
        let k₂ : Fin α := ⟨L₁.length, by omega⟩
        have h1 := hpt k₁
        have h2 := hpt k₂
        have hmin1a : min k₁.val (L₁.length - 1) = L₁.length - 1 := by simp [k₁]
        have hmin2a : min k₂.val (L₁.length - 1) = L₁.length - 1 := by simp [k₂]
        have hmin1b : min k₁.val (L₂.length - 1) = L₁.length - 1 := by simp [k₁]; omega
        have hmin2b : min k₂.val (L₂.length - 1) = L₁.length := by simp [k₂]; omega
        simp only [hmin1a, hmin1b] at h1
        simp only [hmin2a, hmin2b] at h2
        have hpw2 := (List.pairwise_iff_getElem.mp h₂.pairwise) (L₁.length - 1) L₁.length
          (by omega) hlt (by omega)
        linarith [(L₂[L₁.length - 1]'(by omega)).lt]
      have hlen_eq : cs₁.length = cs₂.length := by
        rcases lt_trichotomy cs₁.length cs₂.length with hlt | heq | hgt
        · exact False.elim (hlen_lt_false E₁ E₂ cs₁ cs₂ hcs₁ hcs₂ hpos₁ hpos₂ hle₂
            (fun k => congrArg Prod.fst (hptwise k)) hlt)
        · exact heq
        · exact False.elim (hlen_lt_false E₂ E₁ cs₂ cs₁ hcs₂ hcs₁ hpos₂ hpos₁ hle₁
            (fun k => congrArg Prod.fst (hptwise k).symm) hgt)
      have hlist_eq : cs₁ = cs₂ := by
        refine List.ext_getElem hlen_eq fun i hi₁ hi₂ => ?_
        let k : Fin α := ⟨i, by omega⟩
        have hk := hptwise k
        have hm1 : min k.val (cs₁.length - 1) = i := by simp [k]; omega
        have hm2 : min k.val (cs₂.length - 1) = i := by simp [k]; omega
        simp only [hm1, hm2] at hk
        exact RealInterval.ext (congrArg Prod.fst hk) (congrArg Prod.snd hk)
      rw [hcs₁.union_eq, hcs₂.union_eq, hlist_eq]
    calc (exposedPartsFinset ℐ).card
        ≤ (Finset.univ : Finset (Fin α → {p : ℝ × ℝ // p ∈ pairs})).card :=
          Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _) hinj
      _ = pairs.card ^ α := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      _ ≤ (2 * ℐ.card ^ 2) ^ α := Nat.pow_le_pow_left hcard_pairs α
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [alphaParam_empty]
    have h0 : exposedPartsFinset ∅ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro E hE
      obtain ⟨_, I, hI, _⟩ := mem_exposedParts_iff.mp (mem_exposedPartsFinset.mp hE)
      exact Finset.notMem_empty I hI
    rw [h0]
    simp

/-! ### Exact gap-witness characterization & downward closure -/

/-- The outer span `(s₀, t_last)` of a non-empty run list. -/
@[expose] def alphaRunsSpan : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | p :: rest => (p.1, ((p :: rest).getLast (List.cons_ne_nil _ _)).2)

theorem alphaRunsSpan_cons (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    alphaRunsSpan (p :: rest) = (p.1, ((p :: rest).getLast (List.cons_ne_nil _ _)).2) :=
  rfl

/-- Reusable descending loop over `t < m` satisfying `s < t`. -/
@[expose] def forTLoopM (s : ℕ)
    (body : ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))) :
    ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | 0, acc => do
    TimeM.tick 1
    return acc
  | k + 1, acc => do
    TimeM.tick 1
    let acc' ← (if s < k then body k acc else pure acc)
    forTLoopM s body k acc'

/-- Reusable descending double loop over pairs `(s, t)` with `s < k`, `t < m`, `s < t`, and
`guardS s = true`. -/
@[expose] def forPairLoopM (m : ℕ) (guardS : ℕ → Bool)
    (body : ℕ → ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))) :
    ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | 0, acc => do
    TimeM.tick 1
    return acc
  | k + 1, acc => do
    TimeM.tick 1
    let acc' ← (if guardS k then forTLoopM k (body k) m acc else pure acc)
    forPairLoopM m guardS body k acc'

/-- Recursively extend a reversed prefix `revPrefix` (starting at `s0` and ending at `prevEnd`) by
`rem + 1` additional gap-separated runs, verifying that each interior gap is a covered interval
and checking the outer witness condition at the leaf (`rem = 0`). -/
@[expose] def enumRunsStepM (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m s0 : ℕ) :
    (rem : ℕ) → (prevEnd : ℕ) → (revPrefix : List (ℕ × ℕ)) →
    List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | 0, prevEnd, revPrefix, acc =>
    forPairLoopM m
      (fun s => decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false)
      (fun s t acc' => do
        let ok ← hasIntervalExposedWitnessM intervals s0 t (minArr.getD s0 s0) (maxArr.getD t t)
        if ok then
          TimeM.tick (revPrefix.length + 1)
          return (((s, t) :: revPrefix).reverse :: acc')
        else
          return acc')
      m acc
  | rem + 1, prevEnd, revPrefix, acc =>
    forPairLoopM m
      (fun s => decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false)
      (fun s t acc' =>
        enumRunsStepM intervals isCovered minArr maxArr m s0 rem t ((s, t) :: revPrefix) acc')
      m acc

/-- Enumerate all valid exposed run-lists having exactly `rem + 1` interval components. -/
@[expose] def enumRunsLayerM (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m : ℕ) :
    (rem : ℕ) → TimeM ℕ (List (List (ℕ × ℕ)))
  | 0 =>
    forPairLoopM m (fun _ => true)
      (fun s0 t0 acc' => do
        let ok ← hasIntervalExposedWitnessM intervals s0 t0
          (minArr.getD s0 s0) (maxArr.getD t0 t0)
        if ok then
          TimeM.tick 1
          return ([(s0, t0)] :: acc')
        else
          return acc')
      m []
  | rem + 1 =>
    forPairLoopM m (fun _ => true)
      (fun s0 t0 acc' =>
        enumRunsStepM intervals isCovered minArr maxArr m s0 rem t0 [(s0, t0)] acc')
      m []

/-- Iterative-deepening loop enumerating layers `rem = 0, 1, 2, …` until the first empty layer
(at `rem = α_ℐ`). -/
@[expose] def enumAllByAlphaAuxM (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m : ℕ) :
    (fuel rem : ℕ) → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | 0, _, acc => do
    TimeM.tick 1
    return acc
  | fuel + 1, rem, acc => do
    TimeM.tick 1
    let layer ← enumRunsLayerM intervals isCovered minArr maxArr m rem
    if layer.isEmpty then
      return acc
    else
      TimeM.tick layer.length
      enumAllByAlphaAuxM intervals isCovered minArr maxArr m fuel (rem + 1) (layer ++ acc)

/-- Compute the exact deduplicated list of all non-empty exposed parts `ℰ_ℐ` in
`O((2n + 2)^{2α_ℐ + 4})` time without knowing `α_ℐ` in advance. -/
@[expose] def computeExposedByAlphaM (ci : CompressedInstance) (isCovered : Array Bool) :
    TimeM ℕ (List (List (ℕ × ℕ))) := do
  let m := ci.pts.size
  TimeM.tick (2 * m + 2)
  let extremes ← buildCovExtremesAuxM isCovered m m (Array.replicate m 0) (Array.replicate m 0)
  enumAllByAlphaAuxM ci.intervals isCovered extremes.1 extremes.2 m (ci.intervals.length + 1) 0 []

/-- Full XP solver for **Theorem 7 (`thm:parameter-alpha`)**: computes `optCost f ℐ` in
`O((2n + 2)^{2α_ℐ + 4})` time (polynomial whenever `α_ℐ` is constant). -/
@[expose] noncomputable def solveByAlphaM (L : List RealInterval) (f : ℝ → ℝ) :
    TimeM ℕ (Option ℝ) := do
  let ci ← compressIntervalsM L
  let pre ← preprocCoveredIntervalsM ci
  let expList ← computeExposedByAlphaM ci pre.2.1
  let dp ← algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
  sumTableComponentsM ci.pts.size dp pre.2.2.2

theorem enumAllByAlphaAuxM_zero (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m rem : ℕ) (acc : List (List (ℕ × ℕ))) :
    enumAllByAlphaAuxM intervals isCovered minArr maxArr m 0 rem acc =
      (do TimeM.tick 1; return acc) :=
  rfl

theorem enumAllByAlphaAuxM_succ (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m fuel rem : ℕ) (acc : List (List (ℕ × ℕ))) :
    enumAllByAlphaAuxM intervals isCovered minArr maxArr m (fuel + 1) rem acc = (do
      TimeM.tick 1
      let layer ← enumRunsLayerM intervals isCovered minArr maxArr m rem
      if layer.isEmpty then
        return acc
      else
        TimeM.tick layer.length
        enumAllByAlphaAuxM intervals isCovered minArr maxArr m fuel (rem + 1) (layer ++ acc)) :=
  rfl

theorem computeExposedByAlphaM_eq (ci : CompressedInstance) (isCovered : Array Bool) :
    computeExposedByAlphaM ci isCovered = (do
      let m := ci.pts.size
      TimeM.tick (2 * m + 2)
      let extremes ← buildCovExtremesAuxM isCovered m m (Array.replicate m 0) (Array.replicate m 0)
      enumAllByAlphaAuxM ci.intervals isCovered extremes.1 extremes.2 m
        (ci.intervals.length + 1) 0 []) :=
  rfl

theorem solveByAlphaM_eq (L : List RealInterval) (f : ℝ → ℝ) :
    solveByAlphaM L f = (do
      let ci ← compressIntervalsM L
      let pre ← preprocCoveredIntervalsM ci
      let expList ← computeExposedByAlphaM ci pre.2.1
      let dp ← algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
      sumTableComponentsM ci.pts.size dp pre.2.2.2) :=
  rfl

/-! ### Generic `forTLoopM` and `forPairLoopM` time & membership lemmas -/

private theorem forTLoopM_time_le (s : ℕ)
    (body : ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ))))
    (k B : ℕ) (hB : ∀ t < k, s < t → ∀ acc, (body t acc).time ≤ B)
    (acc : List (List (ℕ × ℕ))) :
    (forTLoopM s body k acc).time ≤ k * (B + 1) + 1 := by
  induction k generalizing acc with
  | zero => simp [forTLoopM]
  | succ k ih =>
    unfold forTLoopM
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hih := ih (fun t ht hst a => hB t (Nat.lt_succ_of_lt ht) hst a)
      (if s < k then body k acc else pure acc).ret
    have hstep : (if s < k then body k acc else pure acc).time ≤ B := by
      split_ifs with h
      · exact hB k (Nat.lt_succ_self k) h acc
      · simp
    have hmul : (k + 1) * (B + 1) = k * (B + 1) + (B + 1) := Nat.succ_mul _ _
    omega

theorem forPairLoopM_time_le (m : ℕ) (guardS : ℕ → Bool)
    (body : ℕ → ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ))))
    (k B : ℕ) (hB : ∀ s < k, guardS s = true → ∀ t < m, s < t → ∀ acc, (body s t acc).time ≤ B)
    (acc : List (List (ℕ × ℕ))) :
    (forPairLoopM m guardS body k acc).time ≤ k * (m * (B + 1) + 2) + 1 := by
  induction k generalizing acc with
  | zero => simp [forPairLoopM]
  | succ k ih =>
    unfold forPairLoopM
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hih := ih (fun s hs hgs t ht hst a => hB s (Nat.lt_succ_of_lt hs) hgs t ht hst a)
      (if guardS k then forTLoopM k (body k) m acc else pure acc).ret
    have hstep : (if guardS k then forTLoopM k (body k) m acc else pure acc).time ≤
        m * (B + 1) + 1 := by
      split_ifs with h
      · exact forTLoopM_time_le k (body k) m B (hB k (Nat.lt_succ_self k) h) acc
      · simp
    have hmul : (k + 1) * (m * (B + 1) + 2) = k * (m * (B + 1) + 2) + (m * (B + 1) + 2) :=
      Nat.succ_mul _ _
    omega

private theorem forTLoopM_spec (s : ℕ)
    (body : ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ))))
    (P : ℕ → List (ℕ × ℕ) → Prop) (k : ℕ)
    (hbody : ∀ t < k, s < t → ∀ acc,
      acc.Nodup → (∀ x ∈ acc, ¬ P t x) →
      (body t acc).ret.Nodup ∧ (∀ x, x ∈ (body t acc).ret ↔ x ∈ acc ∨ P t x))
    (hdisj : ∀ t₁ t₂, t₁ < k → t₂ < k → t₁ ≠ t₂ → ∀ x, P t₁ x → ¬ P t₂ x)
    (acc : List (List (ℕ × ℕ))) (hnd : acc.Nodup)
    (hacc : ∀ t < k, s < t → ∀ x ∈ acc, ¬ P t x) :
    (forTLoopM s body k acc).ret.Nodup ∧
    ∀ x, x ∈ (forTLoopM s body k acc).ret ↔ x ∈ acc ∨ ∃ t < k, s < t ∧ P t x := by
  induction k generalizing acc with
  | zero =>
    simp only [forTLoopM, TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨hnd, fun x => by simp⟩
  | succ k ih =>
    unfold forTLoopM
    simp only [TimeM.ret_bind]
    by_cases hsk : s < k
    · simp only [hsk, ↓reduceIte]
      obtain ⟨hnd1, hmem1⟩ := hbody k (Nat.lt_succ_self k) hsk acc hnd
        (hacc k (Nat.lt_succ_self k) hsk)
      have hacc1 : ∀ t < k, s < t → ∀ x ∈ (body k acc).ret, ¬ P t x := by
        intro t ht hst x hx
        rcases (hmem1 x).mp hx with hx0 | hPk
        · exact hacc t (Nat.lt_succ_of_lt ht) hst x hx0
        · exact hdisj k t (Nat.lt_succ_self k) (Nat.lt_succ_of_lt ht) (by omega) x hPk
      obtain ⟨hnd2, hmem2⟩ := ih (fun t ht => hbody t (Nat.lt_succ_of_lt ht))
        (fun t₁ t₂ h1 h2 => hdisj t₁ t₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
        _ hnd1 hacc1
      refine ⟨hnd2, fun x => ?_⟩
      rw [hmem2 x, hmem1 x]
      constructor
      · rintro ((h | h) | ⟨t, ht, hst, hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hsk, h⟩
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hst, hP⟩
      · rintro (h | ⟨t, ht, hst, hP⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact Or.inr ⟨t, hlt, hst, hP⟩
          · exact Or.inl (Or.inr hP)
    · simp only [hsk, ↓reduceIte, TimeM.ret_pure]
      obtain ⟨hnd2, hmem2⟩ := ih (fun t ht => hbody t (Nat.lt_succ_of_lt ht))
        (fun t₁ t₂ h1 h2 => hdisj t₁ t₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
        acc hnd (fun t ht => hacc t (Nat.lt_succ_of_lt ht))
      refine ⟨hnd2, fun x => ?_⟩
      rw [hmem2 x]
      constructor
      · rintro (h | ⟨t, ht, hst, hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hst, hP⟩
      · rintro (h | ⟨t, ht, hst, hP⟩)
        · exact Or.inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact Or.inr ⟨t, hlt, hst, hP⟩
          · exact absurd hst hsk

theorem forPairLoopM_spec (m : ℕ) (guardS : ℕ → Bool)
    (body : ℕ → ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ))))
    (P : ℕ → ℕ → List (ℕ × ℕ) → Prop) (k : ℕ)
    (hbody : ∀ s < k, guardS s = true → ∀ t < m, s < t → ∀ acc,
      acc.Nodup → (∀ x ∈ acc, ¬ P s t x) →
      (body s t acc).ret.Nodup ∧ (∀ x, x ∈ (body s t acc).ret ↔ x ∈ acc ∨ P s t x))
    (hdisj : ∀ s₁ t₁ s₂ t₂, s₁ < k → s₂ < k → t₁ < m → t₂ < m →
      (s₁ ≠ s₂ ∨ t₁ ≠ t₂) → ∀ x, P s₁ t₁ x → ¬ P s₂ t₂ x)
    (acc : List (List (ℕ × ℕ))) (hnd : acc.Nodup)
    (hacc : ∀ s < k, guardS s = true → ∀ t < m, s < t → ∀ x ∈ acc, ¬ P s t x) :
    (forPairLoopM m guardS body k acc).ret.Nodup ∧
    ∀ x, x ∈ (forPairLoopM m guardS body k acc).ret ↔
      x ∈ acc ∨ ∃ s < k, guardS s = true ∧ ∃ t < m, s < t ∧ P s t x := by
  induction k generalizing acc with
  | zero =>
    simp only [forPairLoopM, TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨hnd, fun x => by simp⟩
  | succ k ih =>
    unfold forPairLoopM
    simp only [TimeM.ret_bind]
    by_cases hgk : guardS k = true
    · simp only [hgk, ↓reduceIte]
      obtain ⟨hnd1, hmem1⟩ := forTLoopM_spec k (body k) (P k) m
        (hbody k (Nat.lt_succ_self k) hgk)
        (fun t₁ t₂ h1 h2 hne x =>
          hdisj k t₁ k t₂ (Nat.lt_succ_self k) (Nat.lt_succ_self k) h1 h2 (Or.inr hne) x)
        acc hnd (hacc k (Nat.lt_succ_self k) hgk)
      have hacc1 : ∀ s < k, guardS s = true → ∀ t < m, s < t →
          ∀ x ∈ (forTLoopM k (body k) m acc).ret, ¬ P s t x := by
        intro s hs hgs t ht hst x hx
        rcases (hmem1 x).mp hx with hx0 | ⟨t', ht', _, hPk⟩
        · exact hacc s (Nat.lt_succ_of_lt hs) hgs t ht hst x hx0
        · exact hdisj k t' s t (Nat.lt_succ_self k) (Nat.lt_succ_of_lt hs) ht' ht
            (Or.inl (by omega)) x hPk
      obtain ⟨hnd2, hmem2⟩ := ih
        (fun s hs => hbody s (Nat.lt_succ_of_lt hs))
        (fun s₁ t₁ s₂ t₂ h1 h2 => hdisj s₁ t₁ s₂ t₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
        _ hnd1 hacc1
      refine ⟨hnd2, fun x => ?_⟩
      rw [hmem2 x, hmem1 x]
      constructor
      · rintro ((h | ⟨t, ht, hkt, hP⟩) | ⟨s, hs, hgs, t, ht, hst, hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hgk, t, ht, hkt, hP⟩
        · exact Or.inr ⟨s, Nat.lt_succ_of_lt hs, hgs, t, ht, hst, hP⟩
      · rintro (h | ⟨s, hs, hgs, t, ht, hst, hP⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact Or.inr ⟨s, hlt, hgs, t, ht, hst, hP⟩
          · exact Or.inl (Or.inr ⟨t, ht, hst, hP⟩)
    · have hgf : guardS k = false := Bool.eq_false_iff.mpr hgk
      simp only [hgf, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
      obtain ⟨hnd2, hmem2⟩ := ih
        (fun s hs => hbody s (Nat.lt_succ_of_lt hs))
        (fun s₁ t₁ s₂ t₂ h1 h2 => hdisj s₁ t₁ s₂ t₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
        acc hnd (fun s hs => hacc s (Nat.lt_succ_of_lt hs))
      refine ⟨hnd2, fun x => ?_⟩
      rw [hmem2 x]
      constructor
      · rintro (h | ⟨s, hs, hgs, t, ht, hst, hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨s, Nat.lt_succ_of_lt hs, hgs, t, ht, hst, hP⟩
      · rintro (h | ⟨s, hs, hgs, t, ht, hst, hP⟩)
        · exact Or.inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact Or.inr ⟨s, hlt, hgs, t, ht, hst, hP⟩
          · exact absurd hgs hgk

/-! ### Running-time bounds for `enumRunsStepM`, `enumRunsLayerM`, and `computeExposedByAlphaM` -/

private theorem enumRunsStepM_time_le (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m s0 rem : ℕ) :
    ∀ (prevEnd : ℕ) (revPrefix : List (ℕ × ℕ)) (acc : List (List (ℕ × ℕ))),
      revPrefix.length ≤ prevEnd → prevEnd < m →
      (enumRunsStepM intervals isCovered minArr maxArr m s0 rem prevEnd revPrefix acc).time + 2 ≤
        (m + 1) ^ (2 * rem + 2) * (intervals.length + m + 8) := by
  induction rem with
  | zero =>
    intro prevEnd revPrefix acc hlen hpm
    unfold enumRunsStepM
    have hbody : ∀ s < m,
        (decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false) = true →
        ∀ t < m, s < t → ∀ acc',
          (do
            let ok ← hasIntervalExposedWitnessM intervals s0 t
              (minArr.getD s0 s0) (maxArr.getD t t)
            if ok then
              TimeM.tick (revPrefix.length + 1)
              return (((s, t) :: revPrefix).reverse :: acc')
            else
              return acc').time ≤ intervals.length + m + 3 := by
      intro s _ _ t _ _ acc'
      simp only [TimeM.time_bind]
      have hw := hasIntervalExposedWitnessM_time_le intervals s0 t
        (minArr.getD s0 s0) (maxArr.getD t t)
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]; omega
      · simp only [TimeM.time_pure]; omega
    have hfl := forPairLoopM_time_le m _ _ m (intervals.length + m + 3) hbody acc
    have hexp : (m + 1) ^ (2 * 0 + 2) = m * m + 2 * m + 1 := by ring
    rw [hexp]
    nlinarith
  | succ rem ih =>
    intro prevEnd revPrefix acc hlen hpm
    unfold enumRunsStepM
    set U := (m + 1) ^ (2 * rem + 2) * (intervals.length + m + 8)
    have hU_ge : 8 ≤ U := by
      have h1 : 1 ≤ (m + 1) ^ (2 * rem + 2) := Nat.one_le_pow _ _ (by omega)
      have h2 : 8 ≤ intervals.length + m + 8 := by omega
      exact le_trans (by omega) (Nat.mul_le_mul h1 h2)
    have hbody : ∀ s < m,
        (decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false) = true →
        ∀ t < m, s < t → ∀ acc',
          (enumRunsStepM intervals isCovered minArr maxArr m s0 rem t
            ((s, t) :: revPrefix) acc').time ≤ U - 2 := by
      intro s _ hgs t htm hst acc'
      have hps : prevEnd < s := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hgs).1
      have hih := ih t ((s, t) :: revPrefix) acc' (by simp only [List.length_cons]; omega) htm
      omega
    have hfl := forPairLoopM_time_le m _ _ m (U - 2) hbody acc
    have hU1 : U - 2 + 1 ≤ U := by omega
    have hstep1 : m * (m * (U - 2 + 1) + 2) + 1 + 2 ≤ m * m * U + 2 * m + 3 := by
      have hm1 : m * (U - 2 + 1) ≤ m * U := Nat.mul_le_mul_left m hU1
      have hm2 : m * (m * (U - 2 + 1) + 2) ≤ m * (m * U + 2) := Nat.mul_le_mul_left m (by omega)
      nlinarith
    have hpow : (m + 1) ^ (2 * (rem + 1) + 2) = (m + 1) ^ 2 * (m + 1) ^ (2 * rem + 2) := by
      have : 2 * (rem + 1) + 2 = 2 + (2 * rem + 2) := by omega
      rw [this, pow_add]
    rw [hpow, mul_assoc]
    change _ ≤ (m + 1) ^ 2 * U
    have hsq : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
    rw [hsq]
    nlinarith

theorem enumRunsLayerM_time_le (intervals : List CompressedInterval)
    (isCovered : Array Bool) (minArr maxArr : Array ℕ) (m rem : ℕ) :
    (enumRunsLayerM intervals isCovered minArr maxArr m rem).time + 2 ≤
      (m + 1) ^ (2 * rem + 2) * (intervals.length + m + 8) := by
  cases rem with
  | zero =>
    unfold enumRunsLayerM
    have hbody : ∀ s0 < m, true = true → ∀ t0 < m, s0 < t0 → ∀ acc',
        (do
          let ok ← hasIntervalExposedWitnessM intervals s0 t0
            (minArr.getD s0 s0) (maxArr.getD t0 t0)
          if ok then
            TimeM.tick 1
            return ([(s0, t0)] :: acc')
          else
            return acc').time ≤ intervals.length + m + 3 := by
      intro s0 _ _ t0 _ _ acc'
      simp only [TimeM.time_bind]
      have hw := hasIntervalExposedWitnessM_time_le intervals s0 t0
        (minArr.getD s0 s0) (maxArr.getD t0 t0)
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]; omega
      · simp only [TimeM.time_pure]; omega
    have hfl := forPairLoopM_time_le m (fun _ => true) _ m (intervals.length + m + 3) hbody []
    have hexp : (m + 1) ^ (2 * 0 + 2) = m * m + 2 * m + 1 := by ring
    rw [hexp]
    nlinarith
  | succ rem =>
    unfold enumRunsLayerM
    set U := (m + 1) ^ (2 * rem + 2) * (intervals.length + m + 8)
    have hU_ge : 8 ≤ U := by
      have h1 : 1 ≤ (m + 1) ^ (2 * rem + 2) := Nat.one_le_pow _ _ (by omega)
      have h2 : 8 ≤ intervals.length + m + 8 := by omega
      exact le_trans (by omega) (Nat.mul_le_mul h1 h2)
    have hbody : ∀ s0 < m, true = true → ∀ t0 < m, s0 < t0 → ∀ acc',
        (enumRunsStepM intervals isCovered minArr maxArr m s0 rem t0 [(s0, t0)] acc').time ≤
          U - 2 := by
      intro s0 _ _ t0 ht0 hlt acc'
      have h := enumRunsStepM_time_le intervals isCovered minArr maxArr m s0 rem t0 [(s0, t0)] acc'
        (by simp; omega) ht0
      omega
    have hfl := forPairLoopM_time_le m (fun _ => true) _ m (U - 2) hbody []
    have hU1 : U - 2 + 1 ≤ U := by omega
    have hstep1 : m * (m * (U - 2 + 1) + 2) + 1 + 2 ≤ m * m * U + 2 * m + 3 := by
      have hm1 : m * (U - 2 + 1) ≤ m * U := Nat.mul_le_mul_left m hU1
      have hm2 : m * (m * (U - 2 + 1) + 2) ≤ m * (m * U + 2) := Nat.mul_le_mul_left m (by omega)
      nlinarith
    have hpow : (m + 1) ^ (2 * (rem + 1) + 2) = (m + 1) ^ 2 * (m + 1) ^ (2 * rem + 2) := by
      have : 2 * (rem + 1) + 2 = 2 + (2 * rem + 2) := by omega
      rw [this, pow_add]
    rw [hpow, mul_assoc]
    change _ ≤ (m + 1) ^ 2 * U
    have hsq : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
    rw [hsq]
    nlinarith

/-! ### Exact correctness specification of `enumRunsLayerM` and `computeExposedByAlphaM` -/

/-- Exact pattern predicate for valid compressed run-lists accepted by `enumRunsLayerM`. -/
def IsAlphaPattern (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m : ℕ) (runs : List (ℕ × ℕ)) : Prop :=
  IsValidCompressedRuns m runs ∧
  (∀ (i : ℕ) (hi : i + 1 < runs.length),
    gridTableGet isCovered m (runs[i]'(by omega)).2 (runs[i + 1]'hi).1 false = true) ∧
  let sp := alphaRunsSpan runs
  (hasIntervalExposedWitnessM intervals sp.1 sp.2
    (minArr.getD sp.1 sp.1) (maxArr.getD sp.2 sp.2)).ret = true

theorem isAlphaPattern_iff {intervals : List CompressedInterval} {isCovered : Array Bool}
    {minArr maxArr : Array ℕ} {m : ℕ} {runs : List (ℕ × ℕ)} :
    IsAlphaPattern intervals isCovered minArr maxArr m runs ↔
      IsValidCompressedRuns m runs ∧
      (∀ (i : ℕ) (hi : i + 1 < runs.length),
        gridTableGet isCovered m (runs[i]'(by omega)).2 (runs[i + 1]'hi).1 false = true) ∧
      let sp := alphaRunsSpan runs
      (hasIntervalExposedWitnessM intervals sp.1 sp.2
        (minArr.getD sp.1 sp.1) (maxArr.getD sp.2 sp.2)).ret = true :=
  Iff.rfl

/-- Appending one gap-covered run `(s, t)` to a valid reversed prefix preserves validity, gap
coverage, and first-endpoint `s0`. -/
private theorem alpha_extend_prefix {isCovered : Array Bool} {m s0 prevEnd s t : ℕ}
    {revPrefix : List (ℕ × ℕ)} (hne_p : revPrefix ≠ [])
    (hs0_p : (revPrefix.reverse[0]'(by simp [List.length_pos_of_ne_nil hne_p])).1 = s0)
    (hpe_p : (revPrefix.head hne_p).2 = prevEnd)
    (hval_p : IsValidCompressedRuns m revPrefix.reverse)
    (hgap_p : ∀ (i : ℕ) (hi : i + 1 < revPrefix.reverse.length),
      gridTableGet isCovered m (revPrefix.reverse[i]'(by omega)).2
        (revPrefix.reverse[i + 1]'hi).1 false = true)
    (hps : prevEnd < s) (hst : s < t) (htm : t < m)
    (hcov_ps : gridTableGet isCovered m prevEnd s false = true) :
    (((s, t) :: revPrefix).reverse[0]'(by simp)).1 = s0 ∧
    IsValidCompressedRuns m ((s, t) :: revPrefix).reverse ∧
    (∀ (i : ℕ) (hi : i + 1 < ((s, t) :: revPrefix).reverse.length),
      gridTableGet isCovered m (((s, t) :: revPrefix).reverse[i]'(by omega)).2
        (((s, t) :: revPrefix).reverse[i + 1]'hi).1 false = true) ∧
    alphaRunsSpan ((s, t) :: revPrefix).reverse = (s0, t) := by
  have hrev_eq : ((s, t) :: revPrefix).reverse = revPrefix.reverse ++ [(s, t)] :=
    List.reverse_cons
  have hval_p' := isValidCompressedRuns_iff.mp hval_p
  have hlast_p : revPrefix.reverse.getLast (by simp [hne_p]) = revPrefix.head hne_p := by
    cases revPrefix with
    | nil => exact absurd rfl hne_p
    | cons q qs => simp
  have hs0_new : (((s, t) :: revPrefix).reverse[0]'(by simp)).1 = s0 := by
    simp only [hrev_eq]
    rw [List.getElem_append_left (List.length_pos_of_ne_nil (by simp [hne_p]))]
    exact hs0_p
  have hval_new : IsValidCompressedRuns m ((s, t) :: revPrefix).reverse := by
    rw [hrev_eq]
    refine isValidCompressedRuns_iff.mpr ⟨by simp, ?_, fun q hq => ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hval_p'.2.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      have hlen_pos : 0 < revPrefix.reverse.length :=
        List.length_pos_of_ne_nil (by simp [hne_p])
      have hle_last : (revPrefix.reverse[idx]'hidx).2 ≤ prevEnd := by
        have hlast_idx := List.getLast_eq_getElem (by simp [hne_p] : revPrefix.reverse ≠ [])
        rcases eq_or_lt_of_le (show idx ≤ revPrefix.reverse.length - 1 by omega) with heq | hlt
        · have : revPrefix.reverse[idx]'hidx = revPrefix.head hne_p := by
            rw [← hlast_p, hlast_idx]; congr 1
          rw [this, hpe_p]
        · have hpw_i := (List.pairwise_iff_getElem.mp hval_p'.2.1) idx
            (revPrefix.reverse.length - 1) hidx (by omega) hlt
          rw [← hlast_idx, hlast_p] at hpw_i
          have hbd_last := hval_p'.2.2 (revPrefix.head hne_p)
            (List.mem_reverse.mpr (List.head_mem hne_p))
          omega
      omega
    · rcases List.mem_append.mp hq with h1 | h2
      · exact hval_p'.2.2 q h1
      · rw [List.mem_singleton.mp h2]; exact ⟨hst, htm⟩
  have hgap_new : ∀ (i : ℕ) (hi : i + 1 < ((s, t) :: revPrefix).reverse.length),
      gridTableGet isCovered m (((s, t) :: revPrefix).reverse[i]'(by omega)).2
        (((s, t) :: revPrefix).reverse[i + 1]'hi).1 false = true := by
    intro i hi
    simp only [hrev_eq] at hi ⊢
    by_cases hi1 : i + 1 < revPrefix.reverse.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
      exact hgap_p i hi1
    · have hlen_rev : revPrefix.reverse.length = revPrefix.length := List.length_reverse
      have hi_eq : i = revPrefix.reverse.length - 1 := by simp at hi; omega
      have hi_lt : i < revPrefix.reverse.length := by
        have := List.length_pos_of_ne_nil (by simp [hne_p] : revPrefix.reverse ≠ []); omega
      rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
      have hsub0 : i + 1 - revPrefix.reverse.length = 0 := by omega
      simp only [hsub0, List.getElem_cons_zero]
      have hget_last : revPrefix.reverse[i]'hi_lt = revPrefix.head hne_p := by
        rw [← hlast_p, List.getLast_eq_getElem (by simp [hne_p])]
        congr 1
      rw [hget_last, hpe_p]
      exact hcov_ps
  have hspan_new : alphaRunsSpan ((s, t) :: revPrefix).reverse = (s0, t) := by
    obtain ⟨q0, qs, hq0⟩ := List.exists_cons_of_ne_nil (by simp [hne_p] : revPrefix.reverse ≠ [])
    have hq0_s : q0.1 = s0 := by simpa [hq0] using hs0_p
    rw [hrev_eq, hq0, List.cons_append]
    dsimp only [alphaRunsSpan]
    have hlast : (q0 :: (qs ++ [(s, t)])).getLast (List.cons_ne_nil _ _) = (s, t) := by
      simp
    rw [hlast, hq0_s]
  exact ⟨hs0_new, hval_new, hgap_new, hspan_new⟩

private theorem enumRunsStepM_spec (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m s0 rem : ℕ) :
    ∀ (prevEnd : ℕ) (revPrefix : List (ℕ × ℕ)) (acc : List (List (ℕ × ℕ)))
      (hne_p : revPrefix ≠ []),
      (revPrefix.reverse[0]'(by simp [List.length_pos_of_ne_nil hne_p])).1 = s0 →
      (revPrefix.head hne_p).2 = prevEnd →
      IsValidCompressedRuns m revPrefix.reverse →
      (∀ (i : ℕ) (hi : i + 1 < revPrefix.reverse.length),
        gridTableGet isCovered m (revPrefix.reverse[i]'(by omega)).2
          (revPrefix.reverse[i + 1]'hi).1 false = true) →
      acc.Nodup →
      (∀ x ∈ acc, ¬ (x.length = revPrefix.length + rem + 1 ∧
        revPrefix.reverse <+: x ∧
        IsAlphaPattern intervals isCovered minArr maxArr m x)) →
      let out :=
        (enumRunsStepM intervals isCovered minArr maxArr m s0 rem prevEnd revPrefix acc).ret
      out.Nodup ∧
      (∀ x, x ∈ out ↔ x ∈ acc ∨
        (x.length = revPrefix.length + rem + 1 ∧
         revPrefix.reverse <+: x ∧
         IsAlphaPattern intervals isCovered minArr maxArr m x)) := by
  induction rem with
  | zero =>
    intro prevEnd revPrefix acc hne_p hs0_p hpe_p hval_p hgap_p hnd_acc hdisj_acc
    unfold enumRunsStepM
    let P : ℕ → ℕ → List (ℕ × ℕ) → Prop := fun s t x =>
      x = ((s, t) :: revPrefix).reverse ∧
      (hasIntervalExposedWitnessM intervals s0 t (minArr.getD s0 s0) (maxArr.getD t t)).ret = true
    have hbody : ∀ s < m,
        (decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false) = true →
        ∀ t < m, s < t → ∀ acc', acc'.Nodup → (∀ x ∈ acc', ¬ P s t x) →
        let r := (do
          let ok ← hasIntervalExposedWitnessM intervals s0 t
            (minArr.getD s0 s0) (maxArr.getD t t)
          if ok then
            TimeM.tick (revPrefix.length + 1)
            return (((s, t) :: revPrefix).reverse :: acc')
          else
            return acc').ret
        r.Nodup ∧ (∀ x, x ∈ r ↔ x ∈ acc' ∨ P s t x) := by
      intro s _ _ t _ _ acc' hnd' hnot'
      simp only [TimeM.ret_bind]
      by_cases hok : (hasIntervalExposedWitnessM intervals s0 t
          (minArr.getD s0 s0) (maxArr.getD t t)).ret = true
      · simp only [hok, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨List.nodup_cons.mpr ⟨fun hm => hnot' _ hm ⟨rfl, hok⟩, hnd'⟩, fun x => ?_⟩
        simp only [List.mem_cons, P, hok, and_true, or_comm]
      · have hf : (hasIntervalExposedWitnessM intervals s0 t
            (minArr.getD s0 s0) (maxArr.getD t t)).ret = false := Bool.eq_false_iff.mpr hok
        simp only [hf, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
        exact ⟨hnd', fun x => ⟨Or.inl, fun h => h.elim id (fun hP => absurd hP.2 hok)⟩⟩
    have hdisj_P : ∀ s₁ t₁ s₂ t₂, s₁ < m → s₂ < m → t₁ < m → t₂ < m →
        (s₁ ≠ s₂ ∨ t₁ ≠ t₂) → ∀ x, P s₁ t₁ x → ¬ P s₂ t₂ x := by
      intro s₁ t₁ s₂ t₂ _ _ _ _ hne x h1 h2
      have heq := h1.1.symm.trans h2.1
      have hrev := List.reverse_injective heq
      have hp := (List.cons.inj hrev).1
      rcases hne with h | h
      · exact h (congrArg Prod.fst hp)
      · exact h (congrArg Prod.snd hp)
    have hP_pat : ∀ s < m,
        (decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false) = true →
        ∀ t < m, s < t → ∀ x, P s t x →
          x.length = revPrefix.length + 0 + 1 ∧
          revPrefix.reverse <+: x ∧
          IsAlphaPattern intervals isCovered minArr maxArr m x := by
      intro s _ hgs t htm hst x hP
      rcases hP with ⟨rfl, hok⟩
      have hps : prevEnd < s := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hgs).1
      have hcov_ps : gridTableGet isCovered m prevEnd s false = true :=
        (Bool.and_eq_true _ _ |>.mp hgs).2
      obtain ⟨_, hval_new, hgap_new, hspan_new⟩ :=
        alpha_extend_prefix hne_p hs0_p hpe_p hval_p hgap_p hps hst htm hcov_ps
      refine ⟨by simp, by rw [List.reverse_cons]; exact ⟨[(s, t)], rfl⟩,
        hval_new, hgap_new, ?_⟩
      dsimp only
      rw [hspan_new]
      exact hok
    have hacc_P : ∀ s < m,
        (decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false) = true →
        ∀ t < m, s < t → ∀ x ∈ acc, ¬ P s t x :=
      fun s hsm hgs t htm hst x hx hP => hdisj_acc x hx (hP_pat s hsm hgs t htm hst x hP)
    obtain ⟨hnd_out, hmem_out⟩ := forPairLoopM_spec m _ _ P m hbody hdisj_P acc hnd_acc hacc_P
    refine ⟨hnd_out, fun x => ?_⟩
    rw [hmem_out x]
    refine or_congr_right ?_
    constructor
    · rintro ⟨s, hsm, hgs, t, htm, hst, hP⟩
      exact hP_pat s hsm hgs t htm hst x hP
    · rintro ⟨hlen_x, ⟨suf, hsuf⟩, hval_x, hgap_x, hok_x⟩
      have hsuf_len : suf.length = 1 := by
        have := congrArg List.length hsuf
        simp only [List.length_append, List.length_reverse] at this
        omega
      obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hsuf_len
      rcases q with ⟨s, t⟩
      have hval_x' := isValidCompressedRuns_iff.mp hval_x
      have hq_bd := hval_x'.2.2 (s, t) (by rw [← hsuf]; simp)
      have hlen_p : 0 < revPrefix.reverse.length := List.length_pos_of_ne_nil (by simp [hne_p])
      have hlast_p : revPrefix.reverse.getLast (by simp [hne_p]) = revPrefix.head hne_p := by
        cases revPrefix with
        | nil => exact absurd rfl hne_p
        | cons q0 qs => simp
      have hprev_lt_s : prevEnd < s := by
        have hpw := List.pairwise_append.mp (hsuf ▸ hval_x'.2.1)
        have hmem_head : revPrefix.head hne_p ∈ revPrefix.reverse :=
          List.mem_reverse.mpr (List.head_mem hne_p)
        have hrel := hpw.2.2 (revPrefix.head hne_p) hmem_head (s, t) List.mem_cons_self
        rwa [hpe_p] at hrel
      have hcov_ps : gridTableGet isCovered m prevEnd s false = true := by
        have hlen_x_eq : x.length = revPrefix.reverse.length + 1 := by
          rw [← hsuf, List.length_append, List.length_singleton]
        have hgi := hgap_x (revPrefix.reverse.length - 1) (by omega)
        have hget1 : x[revPrefix.reverse.length - 1]'(by omega) =
            revPrefix.head hne_p := by
          simp only [← hsuf]
          rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem (by simp [hne_p]),
            hlast_p]
        have hget2 : x[revPrefix.reverse.length - 1 + 1]'(by omega) =
            (s, t) := by
          simp only [← hsuf]
          rw [List.getElem_append_right (by omega)]
          have hsub0 : revPrefix.reverse.length - 1 + 1 - revPrefix.reverse.length = 0 := by omega
          simp only [hsub0, List.getElem_cons_zero]
        rw [hget1, hget2, hpe_p] at hgi
        exact hgi
      have hspan_x : alphaRunsSpan x = (s0, t) := by
        obtain ⟨q0, qs, hq0⟩ :=
          List.exists_cons_of_ne_nil (by simp [hne_p] : revPrefix.reverse ≠ [])
        have hq0_s : q0.1 = s0 := by simpa [hq0] using hs0_p
        rw [← hsuf, hq0, List.cons_append]
        dsimp only [alphaRunsSpan]
        have hlast : (q0 :: (qs ++ [(s, t)])).getLast (List.cons_ne_nil _ _) = (s, t) := by
          simp
        rw [hlast, hq0_s]
      rw [hspan_x] at hok_x
      refine ⟨s, lt_trans hq_bd.1 hq_bd.2,
        Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hprev_lt_s, hcov_ps⟩,
        t, hq_bd.2, hq_bd.1, ?_, hok_x⟩
      rw [List.reverse_cons, hsuf]
  | succ rem ih =>
    intro prevEnd revPrefix acc hne_p hs0_p hpe_p hval_p hgap_p hnd_acc hdisj_acc
    unfold enumRunsStepM
    let P : ℕ → ℕ → List (ℕ × ℕ) → Prop := fun s t x =>
      x.length = revPrefix.length + (rem + 1) + 1 ∧
      ((s, t) :: revPrefix).reverse <+: x ∧
      IsAlphaPattern intervals isCovered minArr maxArr m x
    have hbody : ∀ s < m,
        (decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false) = true →
        ∀ t < m, s < t → ∀ acc', acc'.Nodup → (∀ x ∈ acc', ¬ P s t x) →
        let r := (enumRunsStepM intervals isCovered minArr maxArr m s0 rem t
          ((s, t) :: revPrefix) acc').ret
        r.Nodup ∧ (∀ x, x ∈ r ↔ x ∈ acc' ∨ P s t x) := by
      intro s _ hgs t htm hst acc' hnd' hnot'
      have hps : prevEnd < s := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hgs).1
      have hcov_ps : gridTableGet isCovered m prevEnd s false = true :=
        (Bool.and_eq_true _ _ |>.mp hgs).2
      obtain ⟨hs0_new, hval_new, hgap_new, _⟩ :=
        alpha_extend_prefix hne_p hs0_p hpe_p hval_p hgap_p hps hst htm hcov_ps
      have hstep := ih t ((s, t) :: revPrefix) acc' (List.cons_ne_nil _ _) hs0_new rfl
        hval_new hgap_new hnd' (fun x hx ⟨hl, hp, hpat⟩ =>
          hnot' x hx ⟨by simp only [List.length_cons] at hl; omega, hp, hpat⟩)
      refine ⟨hstep.1, fun x => ?_⟩
      rw [hstep.2 x]
      refine or_congr_right ?_
      simp only [P, List.length_cons]
      constructor <;> rintro ⟨hl, hp, hpat⟩ <;> exact ⟨by omega, hp, hpat⟩
    have hdisj_P : ∀ s₁ t₁ s₂ t₂, s₁ < m → s₂ < m → t₁ < m → t₂ < m →
        (s₁ ≠ s₂ ∨ t₁ ≠ t₂) → ∀ x, P s₁ t₁ x → ¬ P s₂ t₂ x := by
      intro s₁ t₁ s₂ t₂ _ _ _ _ hne x ⟨_, ⟨suf₁, h1⟩, _⟩ ⟨_, ⟨suf₂, h2⟩, _⟩
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h1 h2
      have hcat := List.append_cancel_left (h1.trans h2.symm)
      have hp := (List.cons.inj hcat).1
      rcases hne with h | h
      · exact h (congrArg Prod.fst hp)
      · exact h (congrArg Prod.snd hp)
    have hacc_P : ∀ s < m,
        (decide (prevEnd < s) && gridTableGet isCovered m prevEnd s false) = true →
        ∀ t < m, s < t → ∀ x ∈ acc, ¬ P s t x := by
      intro s _ _ t _ _ x hx ⟨hl, ⟨suf, hsuf⟩, hpat⟩
      apply hdisj_acc x hx
      refine ⟨hl, ⟨(s, t) :: suf, ?_⟩, hpat⟩
      simpa [List.reverse_cons, List.append_assoc] using hsuf
    obtain ⟨hnd_out, hmem_out⟩ := forPairLoopM_spec m _ _ P m hbody hdisj_P acc hnd_acc hacc_P
    refine ⟨hnd_out, fun x => ?_⟩
    rw [hmem_out x]
    refine or_congr_right ?_
    constructor
    · rintro ⟨s, _, _, t, _, _, hl, ⟨suf, hsuf⟩, hpat⟩
      exact ⟨hl, ⟨(s, t) :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf⟩, hpat⟩
    · rintro ⟨hlen_x, ⟨suf, hsuf⟩, hpat⟩
      cases suf with
      | nil =>
        have := congrArg List.length hsuf
        simp only [List.append_nil, List.length_reverse] at this
        omega
      | cons q rest =>
        rcases q with ⟨s, t⟩
        have hval_x' := isValidCompressedRuns_iff.mp hpat.1
        have hq_bd := hval_x'.2.2 (s, t) (by rw [← hsuf]; simp)
        have hlen_p : 0 < revPrefix.reverse.length := List.length_pos_of_ne_nil (by simp [hne_p])
        have hlast_p : revPrefix.reverse.getLast (by simp [hne_p]) = revPrefix.head hne_p := by
          cases revPrefix with
          | nil => exact absurd rfl hne_p
          | cons q0 qs => simp
        have hprev_lt_s : prevEnd < s := by
          have hpw := List.pairwise_append.mp (hsuf ▸ hval_x'.2.1)
          have hmem_head : revPrefix.head hne_p ∈ revPrefix.reverse :=
            List.mem_reverse.mpr (List.head_mem hne_p)
          have hrel := hpw.2.2 (revPrefix.head hne_p) hmem_head (s, t) List.mem_cons_self
          rwa [hpe_p] at hrel
        have hcov_ps : gridTableGet isCovered m prevEnd s false = true := by
          have hlen_x_eq : x.length = revPrefix.reverse.length + (rest.length + 1) := by
            rw [← hsuf, List.length_append, List.length_cons]
          have hgi := hpat.2.1 (revPrefix.reverse.length - 1) (by omega)
          have hget1 : x[revPrefix.reverse.length - 1]'(by omega) =
              revPrefix.head hne_p := by
            simp only [← hsuf]
            rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem (by simp [hne_p]),
              hlast_p]
          have hget2 : x[revPrefix.reverse.length - 1 + 1]'(by omega) =
              (s, t) := by
            simp only [← hsuf]
            rw [List.getElem_append_right (by omega)]
            have hsub0 : revPrefix.reverse.length - 1 + 1 - revPrefix.reverse.length = 0 := by omega
            simp only [hsub0, List.getElem_cons_zero]
          rw [hget1, hget2, hpe_p] at hgi
          exact hgi
        refine ⟨s, lt_trans hq_bd.1 hq_bd.2,
          Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hprev_lt_s, hcov_ps⟩,
          t, hq_bd.2, hq_bd.1, hlen_x, ⟨rest, ?_⟩, hpat⟩
        simpa [List.reverse_cons, List.append_assoc] using hsuf

theorem enumRunsLayerM_spec (intervals : List CompressedInterval) (isCovered : Array Bool)
    (minArr maxArr : Array ℕ) (m rem : ℕ) :
    let out := (enumRunsLayerM intervals isCovered minArr maxArr m rem).ret
    out.Nodup ∧
    ∀ x, x ∈ out ↔ x.length = rem + 1 ∧ IsAlphaPattern intervals isCovered minArr maxArr m x := by
  cases rem with
  | zero =>
    unfold enumRunsLayerM
    let P : ℕ → ℕ → List (ℕ × ℕ) → Prop := fun s0 t0 x =>
      x = [(s0, t0)] ∧
      (hasIntervalExposedWitnessM intervals s0 t0
        (minArr.getD s0 s0) (maxArr.getD t0 t0)).ret = true
    have hbody : ∀ s0 < m, true = true → ∀ t0 < m, s0 < t0 → ∀ acc',
        acc'.Nodup → (∀ x ∈ acc', ¬ P s0 t0 x) →
        let r := (do
          let ok ← hasIntervalExposedWitnessM intervals s0 t0
            (minArr.getD s0 s0) (maxArr.getD t0 t0)
          if ok then
            TimeM.tick 1
            return ([(s0, t0)] :: acc')
          else
            return acc').ret
        r.Nodup ∧ (∀ x, x ∈ r ↔ x ∈ acc' ∨ P s0 t0 x) := by
      intro s0 _ _ t0 _ _ acc' hnd' hnot'
      simp only [TimeM.ret_bind]
      by_cases hok : (hasIntervalExposedWitnessM intervals s0 t0
          (minArr.getD s0 s0) (maxArr.getD t0 t0)).ret = true
      · simp only [hok, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨List.nodup_cons.mpr ⟨fun hm => hnot' _ hm ⟨rfl, hok⟩, hnd'⟩, fun x => ?_⟩
        simp only [List.mem_cons, P, hok, and_true, or_comm]
      · have hf : (hasIntervalExposedWitnessM intervals s0 t0
            (minArr.getD s0 s0) (maxArr.getD t0 t0)).ret = false := Bool.eq_false_iff.mpr hok
        simp only [hf, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
        exact ⟨hnd', fun x => ⟨Or.inl, fun h => h.elim id (fun hP => absurd hP.2 hok)⟩⟩
    have hdisj : ∀ s₁ t₁ s₂ t₂, s₁ < m → s₂ < m → t₁ < m → t₂ < m →
        (s₁ ≠ s₂ ∨ t₁ ≠ t₂) → ∀ x, P s₁ t₁ x → ¬ P s₂ t₂ x := by
      intro s₁ t₁ s₂ t₂ _ _ _ _ hne x h1 h2
      have hp := (List.cons.inj (h1.1.symm.trans h2.1)).1
      rcases hne with h | h
      · exact h (congrArg Prod.fst hp)
      · exact h (congrArg Prod.snd hp)
    obtain ⟨hnd, hmem⟩ := forPairLoopM_spec m (fun _ => true) _ P m hbody hdisj []
      List.nodup_nil (fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil)
    refine ⟨hnd, fun x => ?_⟩
    rw [hmem x]
    simp only [List.not_mem_nil, false_or, true_and]
    constructor
    · rintro ⟨s0, _, t0, ht0, hlt, rfl, hok⟩
      refine ⟨rfl, isValidCompressedRuns_iff.mpr ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _,
        fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hlt, ht0⟩⟩,
        fun i hi => by simp at hi, hok⟩
    · rintro ⟨hlen, hval, _, hok⟩
      obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hlen
      rcases q with ⟨s0, t0⟩
      have hbd := (isValidCompressedRuns_iff.mp hval).2.2 (s0, t0) List.mem_cons_self
      exact ⟨s0, lt_trans hbd.1 hbd.2, t0, hbd.2, hbd.1, rfl, hok⟩
  | succ rem =>
    unfold enumRunsLayerM
    let P : ℕ → ℕ → List (ℕ × ℕ) → Prop := fun s0 t0 x =>
      x.length = rem + 2 ∧ [(s0, t0)] <+: x ∧ IsAlphaPattern intervals isCovered minArr maxArr m x
    have hbody : ∀ s0 < m, true = true → ∀ t0 < m, s0 < t0 → ∀ acc',
        acc'.Nodup → (∀ x ∈ acc', ¬ P s0 t0 x) →
        let r := (enumRunsStepM intervals isCovered minArr maxArr m s0 rem t0 [(s0, t0)] acc').ret
        r.Nodup ∧ (∀ x, x ∈ r ↔ x ∈ acc' ∨ P s0 t0 x) := by
      intro s0 _ _ t0 ht0 hlt acc' hnd' hnot'
      have hval1 : IsValidCompressedRuns m [(s0, t0)].reverse :=
        isValidCompressedRuns_iff.mpr ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _,
          fun q hq => by
            rw [List.reverse_singleton, List.mem_singleton] at hq; rw [hq]; exact ⟨hlt, ht0⟩⟩
      have hstep := enumRunsStepM_spec intervals isCovered minArr maxArr m s0 rem t0 [(s0, t0)] acc'
        (List.cons_ne_nil _ _) rfl rfl hval1 (fun i hi => by simp at hi) hnd'
        (fun x hx ⟨hl, hp, hpat⟩ => hnot' x hx ⟨by simp at hl; omega, by simpa using hp, hpat⟩)
      refine ⟨hstep.1, fun x => ?_⟩
      rw [hstep.2 x]
      refine or_congr_right ?_
      simp only [P, List.reverse_singleton, List.length_singleton]
      constructor <;> rintro ⟨hl, hp, hpat⟩ <;> exact ⟨by omega, hp, hpat⟩
    have hdisj : ∀ s₁ t₁ s₂ t₂, s₁ < m → s₂ < m → t₁ < m → t₂ < m →
        (s₁ ≠ s₂ ∨ t₁ ≠ t₂) → ∀ x, P s₁ t₁ x → ¬ P s₂ t₂ x := by
      intro s₁ t₁ s₂ t₂ _ _ _ _ hne x ⟨_, ⟨suf₁, h1⟩, _⟩ ⟨_, ⟨suf₂, h2⟩, _⟩
      have hp := (List.cons.inj (h1.trans h2.symm)).1
      rcases hne with h | h
      · exact h (congrArg Prod.fst hp)
      · exact h (congrArg Prod.snd hp)
    obtain ⟨hnd, hmem⟩ := forPairLoopM_spec m (fun _ => true) _ P m hbody hdisj []
      List.nodup_nil (fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil)
    refine ⟨hnd, fun x => ?_⟩
    rw [hmem x]
    simp only [List.not_mem_nil, false_or, true_and]
    constructor
    · rintro ⟨_, _, _, _, _, hl, _, hpat⟩
      exact ⟨hl, hpat⟩
    · rintro ⟨hl, hpat⟩
      cases x with
      | nil => simp at hl
      | cons q rest =>
        rcases q with ⟨s0, t0⟩
        have hbd := (isValidCompressedRuns_iff.mp hpat.1).2.2 (s0, t0) List.mem_cons_self
        exact ⟨s0, lt_trans hbd.1 hbd.2, t0, hbd.2, hbd.1, hl, ⟨rest, rfl⟩, hpat⟩

/-- Downward closure of `IsAlphaPattern`: merging the last two runs of any `(k + 2)`-run pattern
yields a valid `(k + 1)`-run pattern. -/
theorem exists_alphaPattern_pred {intervals : List CompressedInterval}
    {isCovered : Array Bool} {minArr maxArr : Array ℕ} {m k : ℕ}
    {runs : List (ℕ × ℕ)} (hlen : runs.length = k + 2)
    (hpat : IsAlphaPattern intervals isCovered minArr maxArr m runs) :
    ∃ runs' : List (ℕ × ℕ), runs'.length = k + 1 ∧
      IsAlphaPattern intervals isCovered minArr maxArr m runs' := by
  have hval := isValidCompressedRuns_iff.mp hpat.1
  let pre := runs.take k
  let q₁ := runs[k]'(by omega)
  let q₂ := runs[k + 1]'(by omega)
  have hsplit : runs = pre ++ [q₁, q₂] := by
    refine List.ext_getElem (by simp [pre, hlen]) fun i hi₁ hi₂ => ?_
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simp [pre]; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp [pre]; omega)]
      have hlen_p : pre.length = k := by simp [pre]; omega
      rcases eq_or_lt_of_le (show k ≤ i by omega) with rfl | hgt
      · simp [hlen_p, q₁]
      · have hi_eq : i = k + 1 := by omega
        have hi1 : k + 1 - pre.length = 1 := by omega
        simp only [hi_eq, hi1, List.getElem_cons_succ, List.getElem_cons_zero, q₂]
  let runs' := pre ++ [(q₁.1, q₂.2)]
  have hlen' : runs'.length = k + 1 := by simp [runs', pre]; omega
  have hbd1 := hval.2.2 q₁ (List.getElem_mem (by omega))
  have hbd2 := hval.2.2 q₂ (List.getElem_mem (by omega))
  have hq12 : q₁.2 < q₂.1 :=
    (List.pairwise_iff_getElem.mp hval.2.1) k (k + 1) (by omega) (by omega) (by omega)
  have hval' : IsValidCompressedRuns m runs' := by
    refine isValidCompressedRuns_iff.mpr ⟨by simp [runs'], ?_, fun q hq => ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have hlen_p : pre.length = k := by simp [pre]; omega
      by_cases hb_k : b < k
      · have ha_k : a < k := by omega
        simp only [runs', List.getElem_append_left (by omega : a < pre.length),
          List.getElem_append_left (by omega : b < pre.length), pre, List.getElem_take]
        exact (List.pairwise_iff_getElem.mp hval.2.1) a b (by omega) (by omega) hab
      · have hb_eq : b = k := by omega
        have ha_k : a < k := by omega
        have hsub0 : b - pre.length = 0 := by omega
        have hget_b : runs'[b]'hb = (q₁.1, q₂.2) := by
          simp only [runs', List.getElem_append_right (by omega : pre.length ≤ b), hsub0,
            List.getElem_cons_zero]
        have hget_a : runs'[a]'ha = runs[a]'(by omega) := by
          simp only [runs', List.getElem_append_left (by omega : a < pre.length), pre,
            List.getElem_take]
        rw [hget_a, hget_b]
        exact (List.pairwise_iff_getElem.mp hval.2.1) a k (by omega) (by omega) ha_k
    · rcases List.mem_append.mp hq with h1 | h2
      · exact hval.2.2 q (List.mem_of_mem_take h1)
      · rw [List.mem_singleton.mp h2]; exact ⟨by omega, hbd2.2⟩
  have hgap' : ∀ (i : ℕ) (hi : i + 1 < runs'.length),
      gridTableGet isCovered m (runs'[i]'(by omega)).2 (runs'[i + 1]'hi).1 false = true := by
    intro i hi
    have hlen_p : pre.length = k := by simp [pre]; omega
    have hi_k : i < k := by omega
    have hgi := hpat.2.1 i (by omega)
    have h1 : (runs'[i]'(by omega)).2 = (runs[i]'(by omega)).2 := by
      simp only [runs', List.getElem_append_left (by omega : i < pre.length), pre,
        List.getElem_take]
    have h2 : (runs'[i + 1]'hi).1 = (runs[i + 1]'(by omega)).1 := by
      by_cases hi1 : i + 1 < k
      · simp only [runs', List.getElem_append_left (by omega : i + 1 < pre.length),
          pre, List.getElem_take]
      · have hi1_eq : i + 1 = k := by omega
        have hsub0 : i + 1 - pre.length = 0 := by omega
        have hget_i1 : runs'[i + 1]'hi = (q₁.1, q₂.2) := by
          simp only [runs', List.getElem_append_right (by omega : pre.length ≤ i + 1), hsub0,
            List.getElem_cons_zero]
        rw [hget_i1]
        simp only [q₁, hi1_eq]
    rw [h1, h2]
    exact hgi
  have hspan_eq : alphaRunsSpan runs' = alphaRunsSpan runs := by
    cases hk : k with
    | zero =>
      have hpre0 : pre = [] := by simp [pre, hk]
      have hr : runs = [q₁, q₂] := by simpa [hpre0] using hsplit
      have hr' : runs' = [(q₁.1, q₂.2)] := by simp [runs', hpre0]
      rw [hr, hr']
      rfl
    | succ k' =>
      have hpre_ne : pre ≠ [] := by
        intro h; have := congrArg List.length h; simp [pre, hk, hlen] at this
      obtain ⟨p0, ps, hp0⟩ := List.exists_cons_of_ne_nil hpre_ne
      rw [hsplit]
      dsimp only [runs']
      rw [hp0, List.cons_append, List.cons_append]
      dsimp only [alphaRunsSpan]
      have hlast1 : (p0 :: (ps ++ [(q₁.1, q₂.2)])).getLast (List.cons_ne_nil _ _) =
          (q₁.1, q₂.2) := by
        simp
      have hlast2 : (p0 :: (ps ++ [q₁, q₂])).getLast (List.cons_ne_nil _ _) = q₂ := by
        simp
      rw [hlast1, hlast2]
  refine ⟨runs', hlen', hval', hgap', ?_⟩
  dsimp only
  rw [hspan_eq]
  exact hpat.2.2

end Papers.arxiv_2604_24237
