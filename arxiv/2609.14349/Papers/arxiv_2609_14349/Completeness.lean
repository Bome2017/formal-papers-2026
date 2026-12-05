module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14349.Splicing

import Mathlib.Data.Fintype.Pi

/-!
# Completeness and Finite Identity Bases for `A_m` and `A_∞`

This module formalizes the Mixing Lemma (`\label{lem:mixing}`) and the completeness and finite
identity basis theorems (`\label{thm:bases}`) for the finite interval flat semirings `A_m`
(`IntervalSemiringFin m`, `1 ≤ m`) and the infinite interval flat semiring `A_∞`
(`IntervalSemiringInf`) in the expanded signature `(+, *, 0)` (`aiZeroLang`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_mixing_poly_of_not_satisfies_zero`: Mixing Lemma (`\label{lem:mixing}`), realizing the
  forced-equality quotient `EndpointGraph P / ~_m` via `(H_m)` in `basisFin m`.
- `derives_basisFin_absorb_of_satisfies`, `derives_basisFin_of_satisfies`,
  `isBasisFor_basisFin_intervalFin`, `isFinitelyBased_aiZero_intervalFin`: completeness and
  finite identity basis `basisFin m` for `IntervalSemiringFin m` (`1 ≤ m`).
- `derives_basisInf_zero_of_satisfies_zero`, `derives_basisInf_absorb_of_satisfies`,
  `derives_basisInf_of_satisfies`, `isBasisFor_basisInf_intervalInf`,
  `isFinitelyBased_aiZero_intervalInf`: completeness and finite identity basis `basisInf` for
  `IntervalSemiringInf`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`, Sections 4.1, 4.2,
and 5):
- `\label{lem:mixing}` (Lemma 4.2): `exists_mixing_poly_of_not_satisfies_zero`.
- `\label{thm:bases}` (Theorem 2.1, finite case `A_m`): `derives_basisFin_absorb_of_satisfies`,
  `derives_basisFin_of_satisfies`, `isBasisFor_basisFin_intervalFin`,
  `isFinitelyBased_aiZero_intervalFin`.
- `\label{thm:bases}` (Theorem 2.1, infinite case `A_∞`): `derives_basisInf_zero_of_satisfies_zero`,
  `derives_basisInf_absorb_of_satisfies`, `derives_basisInf_of_satisfies`,
  `isBasisFor_basisInf_intervalInf`, `isFinitelyBased_aiZero_intervalInf`.
-/

public section

namespace Papers.arxiv_2609_14349

universe u

open _root_.Quiver FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### 1. General Equational Reduction and Endpoint-Word Helpers -/

section Helpers

private lemma lift_eq_zero_of_mem_vars_eq_zero {S α : Type*} [SemigroupWithZero S]
    [DecidableEq α] {v : α → S} {w : FreeSemigroup α} {x : α} (hx : x ∈ w.vars)
    (hvx : v x = 0) : FreeSemigroup.lift v w = 0 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.vars_of, Finset.mem_singleton] at hx
    rw [FreeSemigroup.lift_of, ← hx, hvx]
  | ih2 a y _ ihy =>
    rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_union,
      Finset.mem_singleton] at hx
    rw [FreeSemigroup.lift_of_mul]
    rcases hx with rfl | hy
    · rw [hvx, zero_mul]
    · rw [ihy hy, mul_zero]

private lemma walkLabels_getElem_endpoints {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} {u v : EndpointGraph P} (p : Path u v)
    {i : ℕ} (hi : i < (walkLabels p).length) :
    let x : α := (walkLabels p)[i]'hi
    have hx : x ∈ suppVars P := mem_suppVars_of_mem_walkLabels (List.getElem_mem hi)
    have hi0 : i < p.vertices.length := by
      rw [Path.vertices_length, ← length_walkLabels]; omega
    have hi1 : i + 1 < p.vertices.length := by
      rw [Path.vertices_length, ← length_walkLabels]; omega
    endpointLeft P x hx = p.vertices[i]'hi0 ∧
      endpointRight P x hx = p.vertices[i + 1]'hi1 := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons w z p' e ih =>
    have hlen : (walkLabels p').length = p'.length := length_walkLabels p'
    have hlen_c : (walkLabels (p'.cons e)).length = p'.length + 1 := by
      rw [walkLabels_cons, List.length_append, hlen]; simp
    by_cases hilt : i < p'.length
    · have hi' : i < (walkLabels p').length := by omega
      obtain ⟨hl, hr⟩ := ih hi'
      have hx_eq : (walkLabels (p'.cons e))[i]'hi = (walkLabels p')[i]'hi' := by
        simp only [walkLabels_cons]
        exact List.getElem_append_left hi'
      have hi0' : i < p'.vertices.length := by rw [Path.vertices_length]; omega
      have hi1' : i + 1 < p'.vertices.length := by rw [Path.vertices_length]; omega
      have hv0 : (p'.cons e).vertices[i]'(by rw [Path.vertices_length]; simp; omega) =
          p'.vertices[i]'hi0' := by
        simp only [Path.vertices_cons, List.concat_eq_append]
        exact List.getElem_append_left hi0'
      have hv1 : (p'.cons e).vertices[i + 1]'(by rw [Path.vertices_length]; simp; omega) =
          p'.vertices[i + 1]'hi1' := by
        simp only [Path.vertices_cons, List.concat_eq_append]
        exact List.getElem_append_left hi1'
      exact ⟨(endpointLeft_congr hx_eq _ _).trans (hl.trans hv0.symm),
        (endpointRight_congr hx_eq _ _).trans (hr.trans hv1.symm)⟩
    · have hieq : i = p'.length := by omega
      subst hieq
      have hx_eq : (walkLabels (p'.cons e))[p'.length]'hi = e.1.1 := by
        simp only [walkLabels_cons]
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
      have hv0 : (p'.cons e).vertices[p'.length]'(by rw [Path.vertices_length]; simp) = w := by
        have hlen_v : p'.vertices.length = p'.length + 1 := Path.vertices_length p'
        simp only [Path.vertices_cons, List.concat_eq_append]
        rw [List.getElem_append_left (by omega)]
        refine Eq.trans ?_ (Path.vertices_getLast p' p'.vertices_ne_nil)
        rw [List.getLast_eq_getElem]
        congr 1; omega
      have hv1 : (p'.cons e).vertices[p'.length + 1]'(by rw [Path.vertices_length]; simp) =
          z := by
        refine Eq.trans ?_ (Path.vertices_getLast (p'.cons e) (p'.cons e).vertices_ne_nil)
        rw [List.getLast_eq_getElem]
        congr 1
        rw [Path.vertices_length, Path.length_cons]
        simp
      exact ⟨(endpointLeft_congr hx_eq _ e.1.2).trans (e.2.1.trans hv0.symm),
        (endpointRight_congr hx_eq _ e.1.2).trans (e.2.2.trans hv1.symm)⟩

private lemma exists_walk_walkWord_eq {α : Type*} [DecidableEq α]
    (P : Finset (FreeSemigroup α)) (u v : EndpointGraph P) (q : FreeSemigroup α)
    (hq : q.vars ⊆ suppVars P)
    (hs : endpointLeft P q.head
      (hq (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))) = u)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < q.toList.length),
      endpointRight P (q.toList[i]'(Nat.lt_of_succ_lt hi))
        (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem (Nat.lt_of_succ_lt hi)))) =
      endpointLeft P (q.toList[i + 1]'hi)
        (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))))
    (ht : endpointRight P q.last
      (hq (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _))) = v) :
    ∃ (p : Path u v) (hp : 1 ≤ p.length), walkWord p hp = q := by
  induction q using FreeSemigroup.recOnMul generalizing u v with
  | ih1 x =>
    have hx : x ∈ suppVars P := hq (by simp)
    refine ⟨Quiver.Hom.toPath ⟨⟨x, hx⟩, (endpointLeft_congr rfl _ _).trans hs,
      (endpointRight_congr rfl _ _).trans ht⟩, by simp, ?_⟩
    rw [walkWord_toPath]
  | ih2 x y _ ihy =>
    have hx : x ∈ suppVars P := hq (by simp)
    have hy_vars : y.vars ⊆ suppVars P := fun a ha ↦ hq (by simp [ha])
    have hy_head : y.head ∈ suppVars P :=
      hy_vars (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))
    have hmid : endpointRight P x hx = endpointLeft P y.head hy_head := by
      have hylen : 0 < y.toList.length := List.length_pos_iff_ne_nil.mpr y.toList_ne_nil
      have hadj0 := hadj 0 (by
        rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
          List.length_cons]
        omega)
      refine (endpointRight_congr ?_ hx _).trans (hadj0.trans (endpointLeft_congr ?_ _ hy_head))
      · simp [FreeSemigroup.toList_mul]
      · simp [FreeSemigroup.toList_def]
    have hadj_y : ∀ (i : ℕ) (hi : i + 1 < y.toList.length),
        endpointRight P (y.toList[i]'(Nat.lt_of_succ_lt hi))
          (hy_vars (FreeSemigroup.mem_vars.mpr (List.getElem_mem (Nat.lt_of_succ_lt hi)))) =
        endpointLeft P (y.toList[i + 1]'hi)
          (hy_vars (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))) := fun i hi ↦ by
      have hi' : (i + 1) + 1 < (FreeSemigroup.of x * y).toList.length := by
        simpa [FreeSemigroup.toList_mul] using Nat.succ_lt_succ hi
      have hadji := hadj (i + 1) hi'
      refine (endpointRight_congr ?_ _ _).trans (hadji.trans (endpointLeft_congr ?_ _ _))
      · simp [FreeSemigroup.toList_mul]
      · simp [FreeSemigroup.toList_mul]
    have ht_y : endpointRight P y.last
        (hy_vars (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _))) =
        v := (endpointRight_congr (FreeSemigroup.last_mul _ _).symm _ _).trans ht
    obtain ⟨py, hpy, hwy⟩ := ihy (endpointRight P x hx) v hy_vars hmid.symm hadj_y ht_y
    let e : u ⟶ endpointRight P x hx := ⟨⟨x, hx⟩, (endpointLeft_congr rfl _ _).trans hs, rfl⟩
    refine ⟨e.toPath.comp py, by simp [Path.length_comp], ?_⟩
    rw [walkWord_comp _ _ (by simp) hpy, walkWord_toPath, hwy]

private lemma lift_eq_intervalInf_mp {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} {f : EndpointGraph P → ℕ}
    (hf : IsStrictlyIncreasing (EndpointGraph P) f) {v : α → IntervalSemiringInf}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringInf.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.apply_of_hom (endpointEdge P x hx)))
    {q : FreeSemigroup α} (hq : q.vars ⊆ suppVars P) {a b : ℕ} {hab : a < b}
    (heq : FreeSemigroup.lift v q = IntervalSemiringInf.interval a b hab) :
    (∀ hx : q.head ∈ suppVars P, f (endpointLeft P q.head hx) = a) ∧
    (∀ (i : ℕ) (hi : i + 1 < q.toList.length)
      (h₁ : q.toList[i]'(Nat.lt_of_succ_lt hi) ∈ suppVars P)
      (h₂ : q.toList[i + 1]'hi ∈ suppVars P),
      f (endpointRight P (q.toList[i]'(Nat.lt_of_succ_lt hi)) h₁) =
        f (endpointLeft P (q.toList[i + 1]'hi) h₂)) ∧
    (∀ hx : q.last ∈ suppVars P, f (endpointRight P q.last hx) = b) := by
  induction q using FreeSemigroup.recOnMul generalizing a b with
  | ih1 x =>
    have hx : x ∈ suppVars P := hq (by simp)
    rw [FreeSemigroup.lift_of, hv x hx, IntervalSemiringInf.interval_inj] at heq
    refine ⟨fun hx' ↦ (congrArg f (endpointLeft_congr rfl hx' hx)).trans heq.1,
      fun i hi ↦ by rw [FreeSemigroup.toList_of, List.length_singleton] at hi; omega,
      fun hx' ↦ (congrArg f (endpointRight_congr rfl hx' hx)).trans heq.2⟩
  | ih2 x y _ ihy =>
    have hx : x ∈ suppVars P := hq (by simp)
    have hy_vars : y.vars ⊆ suppVars P := fun z hz ↦ hq (by simp [hz])
    rw [FreeSemigroup.lift_of_mul, hv x hx] at heq
    rcases hy_eq : FreeSemigroup.lift v y with _ | ⟨c, d, hcd⟩
    · rw [IntervalSemiringInf.zero_eq] at hy_eq
      rw [hy_eq, mul_zero] at heq
      exact absurd heq (IntervalSemiringInf.zero_ne_interval _ _ _)
    · by_cases hmid : f (endpointRight P x hx) = c
      · rw [hy_eq, IntervalSemiringInf.mul_interval_of_eq _ _ hmid,
          IntervalSemiringInf.interval_inj] at heq
        obtain ⟨hyl, hy_adj, hyr⟩ := ihy hy_vars hy_eq
        refine ⟨fun hx' ↦ (congrArg f (endpointLeft_congr rfl hx' hx)).trans heq.1,
          fun i hi h₁ h₂ ↦ ?_, fun hx' ↦ ?_⟩
        · cases i with
          | zero =>
            have h0 : (FreeSemigroup.of x * y).toList[0]'(Nat.lt_of_succ_lt hi) = x := by
              simp [FreeSemigroup.toList_mul]
            have h1 : (FreeSemigroup.of x * y).toList[1]'hi = y.head := by
              simp [FreeSemigroup.toList_def]
            have hyh : y.head ∈ suppVars P := h1 ▸ h₂
            rw [endpointRight_congr h0 h₁ hx, endpointLeft_congr h1 h₂ hyh, hyl hyh, hmid]
          | succ j =>
            have hj : j + 1 < y.toList.length := by
              simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.cons_append,
                List.nil_append, List.length_cons] at hi
              omega
            have he0 : (FreeSemigroup.of x * y).toList[j + 1]'(Nat.lt_of_succ_lt hi) =
                y.toList[j]'(Nat.lt_of_succ_lt hj) := by simp [FreeSemigroup.toList_mul]
            have he1 : (FreeSemigroup.of x * y).toList[j + 2]'hi = y.toList[j + 1]'hj := by
              simp [FreeSemigroup.toList_mul]
            have hy1 : y.toList[j]'(Nat.lt_of_succ_lt hj) ∈ suppVars P := he0 ▸ h₁
            have hy2 : y.toList[j + 1]'hj ∈ suppVars P := he1 ▸ h₂
            rw [endpointRight_congr he0 h₁ hy1, endpointLeft_congr he1 h₂ hy2]
            exact hy_adj j hj hy1 hy2
        · have hl_eq : (FreeSemigroup.of x * y).last = y.last := FreeSemigroup.last_mul _ _
          have hyl' : y.last ∈ suppVars P := hl_eq ▸ hx'
          rw [endpointRight_congr hl_eq hx' hyl']
          exact (hyr hyl').trans heq.2
      · rw [hy_eq, IntervalSemiringInf.mul_interval_of_ne _ hcd hmid] at heq
        exact absurd heq (IntervalSemiringInf.zero_ne_interval _ _ _)

private lemma lift_eq_intervalFin_mp {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) {m : ℕ} {f : EndpointGraph P → ℕ}
    (hf : IsAdmissibleMap (EndpointGraph P) m f) {v : α → IntervalSemiringFin m}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringFin.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.isStrictlyIncreasing.apply_of_hom (endpointEdge P x hx)) (hf.le _))
    {q : FreeSemigroup α} (hq : q.vars ⊆ suppVars P)
    (heq : FreeSemigroup.lift v q =
      IntervalSemiringFin.interval (f (endpointSource P)) (f (endpointSink P))
        (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf.isStrictlyIncreasing)
        (hf.le _)) :
    (∀ hx : q.head ∈ suppVars P, f (endpointLeft P q.head hx) = f (endpointSource P)) ∧
    (∀ (i : ℕ) (hi : i + 1 < q.toList.length)
      (h₁ : q.toList[i]'(Nat.lt_of_succ_lt hi) ∈ suppVars P)
      (h₂ : q.toList[i + 1]'hi ∈ suppVars P),
      f (endpointRight P (q.toList[i]'(Nat.lt_of_succ_lt hi)) h₁) =
        f (endpointLeft P (q.toList[i + 1]'hi) h₂)) ∧
    (∀ hx : q.last ∈ suppVars P, f (endpointRight P q.last hx) = f (endpointSink P)) := by
  let vInf : α → IntervalSemiringInf := fun a ↦ intervalFinToInfEmbedding m (v a)
  have hmap : intervalFinToInfEmbedding m (FreeSemigroup.lift v q) = FreeSemigroup.lift vInf q := by
    rw [← FreeSemigroup.realize_toTerm, ← FreeSemigroup.realize_toTerm,
      ← HomClass.realize_term (intervalFinToInfEmbedding m)]
    rfl
  have heqInf : FreeSemigroup.lift vInf q =
      IntervalSemiringInf.interval (f (endpointSource P)) (f (endpointSink P))
        (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf.isStrictlyIncreasing) := by
    rw [← hmap, heq, intervalFinToInfEmbedding_interval]
  exact lift_eq_intervalInf_mp hf.isStrictlyIncreasing
    (fun x hx ↦ by simp [vInf, hv x hx]) hq heqInf

private lemma derives_of_zero_and_absorb {S : Type*} [AddIdempSemiring S] [Zero S]
    {E : Set aiZeroLang.FinEquation} (hC : (basisC : Set aiZeroLang.FinEquation) ⊆ E)
    (hSound : ∀ e ∈ E, SatisfiesEquation S e.2.1 e.2.2) {α : Type u}
    (hZero : ∀ {P : Finset (FreeSemigroup α)} (hP : P.Nonempty),
      SatisfiesEquation S (polyZeroTerm P hP) zeroTerm →
        Derives E (polyZeroTerm P hP) zeroTerm)
    (hAbs : ∀ {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (q : FreeSemigroup α),
      SatisfiesEquation S (polyZeroTerm P hP) (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q)) →
        Derives E (polyZeroTerm P hP) (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q)))
    (t₁ t₂ : aiZeroLang.Term α) (hsat : SatisfiesEquation S t₁ t₂) : Derives E t₁ t₂ := by
  have hAi : (aiZeroAiAxioms : Set aiZeroLang.FinEquation) ⊆ E :=
    coe_aiZeroAiAxioms_subset_basisC.trans hC
  by_cases h1 : hasZeroSym t₁ <;> by_cases h2 : hasZeroSym t₂
  · exact ((derives_basisC_zeroTerm_of_hasZeroSym h1).mono hC).trans
      ((derives_basisC_zeroTerm_of_hasZeroSym h2).mono hC).symm
  · have d1 : Derives E t₁ zeroTerm := (derives_basisC_zeroTerm_of_hasZeroSym h1).mono hC
    obtain ⟨P, hP, d2⟩ := exists_polyZeroTerm_of_not_hasZeroSym h2
    have d2E : Derives E t₂ (polyZeroTerm P hP) := d2.mono hAi
    have hP0 : SatisfiesEquation S (polyZeroTerm P hP) zeroTerm :=
      (d2E.symm.sound hSound).trans (hsat.symm.trans (d1.sound hSound))
    exact d1.trans ((hZero hP hP0).symm.trans d2E.symm)
  · have d2 : Derives E t₂ zeroTerm := (derives_basisC_zeroTerm_of_hasZeroSym h2).mono hC
    obtain ⟨P, hP, d1⟩ := exists_polyZeroTerm_of_not_hasZeroSym h1
    have d1E : Derives E t₁ (polyZeroTerm P hP) := d1.mono hAi
    have hP0 : SatisfiesEquation S (polyZeroTerm P hP) zeroTerm :=
      (d1E.symm.sound hSound).trans (hsat.trans (d2.sound hSound))
    exact d1E.trans ((hZero hP hP0).trans d2.symm)
  · obtain ⟨P, hP, d1⟩ := exists_polyZeroTerm_of_not_hasZeroSym h1
    obtain ⟨Q, hQ, d2⟩ := exists_polyZeroTerm_of_not_hasZeroSym h2
    have d1E : Derives E t₁ (polyZeroTerm P hP) := d1.mono hAi
    have d2E : Derives E t₂ (polyZeroTerm Q hQ) := d2.mono hAi
    have hPQ_sat : SatisfiesEquation S (polyZeroTerm P hP) (polyZeroTerm Q hQ) :=
      (d1E.symm.sound hSound).trans (hsat.trans (d2E.sound hSound))
    have hPQ : ∀ q ∈ Q, Derives E (polyZeroTerm P hP)
        (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q)) := fun q hq ↦ by
      refine hAbs hP q ?_
      rw [satisfiesEquation_iff]; intro v
      have heq := satisfiesEquation_iff.mp hPQ_sat v
      simp only [realize_addTerm₀, realize_polyZeroTerm, realize_wordZeroTerm] at heq ⊢
      rw [heq, add_comm, natLE_iff.mp (natLE_polyEval_of_mem hQ hq v)]
    have hQP : ∀ p ∈ P, Derives E (polyZeroTerm Q hQ)
        (addTerm₀ (polyZeroTerm Q hQ) (wordZeroTerm p)) := fun p hp ↦ by
      refine hAbs hQ p ?_
      rw [satisfiesEquation_iff]; intro v
      have heq := satisfiesEquation_iff.mp hPQ_sat.symm v
      simp only [realize_addTerm₀, realize_polyZeroTerm, realize_wordZeroTerm] at heq ⊢
      rw [heq, add_comm, natLE_iff.mp (natLE_polyEval_of_mem hP hp v)]
    exact d1E.trans ((derives_polyZeroTerm_eq_of_forall_absorb hAi hP hQ hPQ hQP).trans d2E.symm)

end Helpers

/-! ### 2. Mixing Lemma (`\label{lem:mixing}`) -/

section MixingLemma

/-- **Mixing Lemma** (`\label{lem:mixing}`): if `P` is not identically zero in `A_m`, then `B_m`
derives `P ≈ P'` for an extended polynomial `P' ⊇ P` on the same variables whose endpoint graph
`G(P')` is isomorphic (preserving labels and `s`, `t`) to `G(P) / ~_m`. -/
theorem exists_mixing_poly_of_not_satisfies_zero {α : Type u} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) {m : ℕ}
    (hnot0 : ¬ SatisfiesEquation (IntervalSemiringFin m) (polyZeroTerm P hP) zeroTerm) :
    ∃ (P' : Finset (FreeSemigroup α)) (hP' : P'.Nonempty) (φ : EndpointGraph P' ≃
      Quotient (forcedEqSetoid (endpointSource P) (endpointSink P) m)),
      P ⊆ P' ∧
      ∃ hsupp : suppVars P' = suppVars P,
        Derives (basisFin m : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
          (polyZeroTerm P' hP') ∧
        φ (endpointSource P') =
          Quotient.mk (forcedEqSetoid (endpointSource P) (endpointSink P) m)
            (endpointSource P) ∧
        φ (endpointSink P') =
          Quotient.mk (forcedEqSetoid (endpointSource P) (endpointSink P) m)
            (endpointSink P) ∧
        (∀ (x : α) (hx : x ∈ suppVars P),
          φ (endpointLeft P' x (hsupp.symm ▸ hx)) =
            Quotient.mk (forcedEqSetoid (endpointSource P) (endpointSink P) m)
              (endpointLeft P x hx)) ∧
        (∀ (x : α) (hx : x ∈ suppVars P),
          φ (endpointRight P' x (hsupp.symm ▸ hx)) =
            Quotient.mk (forcedEqSetoid (endpointSource P) (endpointSink P) m)
              (endpointRight P x hx)) := by
  classical
  have hnot_crit := (satisfies_polyZero_intervalFin_iff hP m).not.mp hnot0
  rw [not_or] at hnot_crit
  have hacyc : ¬ HasDirectedCycle (EndpointGraph P) := hnot_crit.1
  have hlen : ∀ p : Path (endpointSource P) (endpointSink P), IsSimplePath p → p.length ≤ m := by
    intro p hp
    by_contra hgt
    exact hnot_crit.2 ⟨p, hp, Nat.lt_of_not_le hgt⟩
  have hm : 1 ≤ m := by
    obtain ⟨w₀, hw₀⟩ := hP
    have hlen0 := hlen (monomialWalk P hw₀) (isSimplePath_of_not_hasDirectedCycle _ hacyc)
    have hpos := one_le_length_monomialWalk P hw₀
    omega
  have hconn : ∀ z : EndpointGraph P,
      ∃ p : Path (endpointSource P) (endpointSink P), IsSimplePath p ∧ z ∈ p.vertices :=
    endpointGraph_exists_isSimplePath_mem hP hacyc
  have hwalks : ∀ (p : Path (endpointSource P) (endpointSink P)) (hp : 1 ≤ p.length),
      Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
        (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (walkWord p hp))) := by
    rcases derives_basisC_zero_or_forall_stWalk_absorb hP with hC0 | hw
    · exact (hnot0 (hC0.sound (satisfies_basisC_intervalFin m))).elim
    · exact hw
  let allWords : Finset (FreeSemigroup α) :=
    (Fintype.piFinset fun _ : Fin m ↦ suppVars P).image
      (fun g ↦ FreeSemigroup.ofList (List.ofFn g) (by simp; omega))
  have hallWords_iff : ∀ w : FreeSemigroup α,
      w ∈ allWords ↔ w.length = m ∧ w.vars ⊆ suppVars P := by
    intro w
    constructor
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
      refine ⟨by simp, fun x hx ↦ ?_⟩
      rw [FreeSemigroup.mem_vars, FreeSemigroup.toList_ofList, List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact Fintype.mem_piFinset.mp hg i
    · rintro ⟨hlen_w, hvars_w⟩
      let g : Fin m → α := fun i ↦
        w.toList[i.1]'(by rw [FreeSemigroup.length_toList, hlen_w]; exact i.2)
      refine Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr fun i ↦
        hvars_w (FreeSemigroup.mem_vars.mpr (List.getElem_mem _)),
        FreeSemigroup.toList_injective ?_⟩
      rw [FreeSemigroup.toList_ofList]
      apply List.ext_getElem
      · simp [FreeSemigroup.length_toList, hlen_w]
      · intro i hi₁ hi₂; simp [g]
  let S₁ : Finset (FreeSemigroup α) := allWords.filter fun w ↦
    ∃ (p : Path (endpointSource P) (endpointSink P)) (hp : 1 ≤ p.length), walkWord p hp = w
  let S₂ : Finset (FreeSemigroup α) := allWords.filter fun w ↦
    ∃ u ∈ S₁, ∃ v ∈ S₁, ∀ (i : ℕ), i < m →
      w.toList[i]? = u.toList[i]? ∨ w.toList[i]? = v.toList[i]?
  let P' : Finset (FreeSemigroup α) := P ∪ (S₁ ∪ S₂)
  have hP' : P'.Nonempty := hP.mono Finset.subset_union_left
  have hPP' : P ⊆ P' := Finset.subset_union_left
  have hsupp_sub : suppVars P' ⊆ suppVars P := fun x hx ↦ by
    obtain ⟨w, hw, hxw⟩ := mem_suppVars_iff.mp hx
    rcases Finset.mem_union.mp hw with hwP | hwS
    · exact mem_suppVars_iff.mpr ⟨w, hwP, hxw⟩
    · have hw_all : w ∈ allWords := by
        rcases Finset.mem_union.mp hwS with hw1 | hw2
        · exact (Finset.mem_filter.mp hw1).1
        · exact (Finset.mem_filter.mp hw2).1
      exact (hallWords_iff w).mp hw_all |>.2 hxw
  have hsupp : suppVars P' = suppVars P :=
    Finset.Subset.antisymm hsupp_sub (suppVars_mono hPP')
  have habs_S₁ : ∀ u ∈ S₁, Derives (basisFin m : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm u)) := fun u hu ↦ by
    obtain ⟨p, hp, rfl⟩ := (Finset.mem_filter.mp hu).2
    exact (hwalks p hp).mono (coe_basisC_subset_basisFin m)
  have habs_S₁S₂ : ∀ w ∈ S₁ ∪ S₂, Derives (basisFin m : Set aiZeroLang.FinEquation)
      (polyZeroTerm P hP) (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm w)) := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · exact habs_S₁ w hw1
    · obtain ⟨hw_all, u, hu, v, hv, hch⟩ := Finset.mem_filter.mp hw2
      have hulen := ((hallWords_iff u).mp (Finset.mem_filter.mp hu).1).1
      have hvlen := ((hallWords_iff v).mp (Finset.mem_filter.mp hv).1).1
      have hwlen := ((hallWords_iff w).mp hw_all).1
      refine derives_basisFin_poly_absorb_H hm hP hulen hvlen hwlen (fun i hi ↦ ?_)
        (habs_S₁ u hu) (habs_S₁ v hv)
      have hci := hch i hi
      rwa [List.getElem?_eq_getElem (by rw [FreeSemigroup.length_toList, hwlen]; exact hi),
        List.getElem?_eq_getElem (by rw [FreeSemigroup.length_toList, hulen]; exact hi),
        List.getElem?_eq_getElem (by rw [FreeSemigroup.length_toList, hvlen]; exact hi),
        Option.some.injEq, Option.some.injEq] at hci
  have hderPP' : Derives (basisFin m : Set aiZeroLang.FinEquation)
      (polyZeroTerm P hP) (polyZeroTerm P' hP') :=
    derives_polyZeroTerm_union_of_forall_absorb
      (coe_aiZeroAiAxioms_subset_basisC.trans (coe_basisC_subset_basisFin m)) hP (S₁ ∪ S₂) habs_S₁S₂
  let setoidM := forcedEqSetoid (endpointSource P) (endpointSink P) m
  let mkM : EndpointGraph P → Quotient setoidM := Quotient.mk setoidM
  let fwdSym : EndpointSym P' → Quotient setoidM
    | .source => mkM (endpointSource P)
    | .sink => mkM (endpointSink P)
    | .left x => mkM (endpointLeft P x.1 (hsupp_sub x.2))
    | .right x => mkM (endpointRight P x.1 (hsupp_sub x.2))
  have hfwd_word : ∀ {w : FreeSemigroup α} (hw : w ∈ P'),
      (w.head ∈ suppVars P' → ∀ h0 : w.head ∈ suppVars P,
        mkM (endpointLeft P w.head h0) = mkM (endpointSource P)) ∧
      (∀ (i : ℕ) (hi : i + 1 < w.toList.length)
        (h₁ : w.toList[i]'(Nat.lt_of_succ_lt hi) ∈ suppVars P)
        (h₂ : w.toList[i + 1]'hi ∈ suppVars P),
        mkM (endpointRight P (w.toList[i]'(Nat.lt_of_succ_lt hi)) h₁) =
          mkM (endpointLeft P (w.toList[i + 1]'hi) h₂)) ∧
      (w.last ∈ suppVars P' → ∀ hl : w.last ∈ suppVars P,
        mkM (endpointRight P w.last hl) = mkM (endpointSink P)) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwP | hwS
    · refine ⟨fun _ h0 ↦ congrArg mkM (endpointLeft_head_eq_source hwP h0),
        fun i hi h₁ h₂ ↦ congrArg mkM (endpointRight_getElem_eq_left_succ hwP hi h₁ h₂),
        fun _ hl ↦ congrArg mkM (endpointRight_last_eq_sink hwP hl)⟩
    · have hw_choice : ∃ (p_u p_v : Path (endpointSource P) (endpointSink P))
          (_ : 1 ≤ p_u.length) (_ : 1 ≤ p_v.length)
          (hpu_len : p_u.length = m) (hpv_len : p_v.length = m) (hwlen : w.length = m),
          ∀ (i : ℕ) (hi : i < m),
            w.toList[i]'(by rw [FreeSemigroup.length_toList, hwlen]; exact hi) =
              (walkLabels p_u)[i]'(by rw [length_walkLabels, hpu_len]; exact hi) ∨
            w.toList[i]'(by rw [FreeSemigroup.length_toList, hwlen]; exact hi) =
              (walkLabels p_v)[i]'(by rw [length_walkLabels, hpv_len]; exact hi) := by
        rcases Finset.mem_union.mp hwS with hw1 | hw2
        · obtain ⟨hw_all, p, hp, rfl⟩ := Finset.mem_filter.mp hw1
          have hplen : p.length = m := by
            have := ((hallWords_iff (walkWord p hp)).mp hw_all).1
            rwa [length_walkWord] at this
          refine ⟨p, p, hp, hp, hplen, hplen, ((hallWords_iff _).mp hw_all).1, fun i hi ↦ ?_⟩
          exact Or.inl (by simp)
        · obtain ⟨hw_all, u, hu, v, hv, hch⟩ := Finset.mem_filter.mp hw2
          obtain ⟨hu_all, p_u, hp_u, rfl⟩ := Finset.mem_filter.mp hu
          obtain ⟨hv_all, p_v, hp_v, rfl⟩ := Finset.mem_filter.mp hv
          have hpu_len : p_u.length = m := by
            have := ((hallWords_iff (walkWord p_u hp_u)).mp hu_all).1
            rwa [length_walkWord] at this
          have hpv_len : p_v.length = m := by
            have := ((hallWords_iff (walkWord p_v hp_v)).mp hv_all).1
            rwa [length_walkWord] at this
          have hwlen : w.length = m := ((hallWords_iff w).mp hw_all).1
          refine ⟨p_u, p_v, hp_u, hp_v, hpu_len, hpv_len, hwlen, fun i hi ↦ ?_⟩
          have hci := hch i hi
          rw [List.getElem?_eq_getElem (by rw [FreeSemigroup.length_toList, hwlen]; exact hi),
            List.getElem?_eq_getElem
              (by rw [toList_walkWord, length_walkLabels, hpu_len]; exact hi),
            List.getElem?_eq_getElem
              (by rw [toList_walkWord, length_walkLabels, hpv_len]; exact hi),
            Option.some.injEq, Option.some.injEq] at hci
          simpa [toList_walkWord] using hci
      obtain ⟨p_u, p_v, hp_u, hp_v, hpu_len, hpv_len, hwlen, hchoice⟩ := hw_choice
      have hcrit_u := fun (j : ℕ) (hj : j < p_u.vertices.length) ↦
        isCriticalVertex_getElem_of_length_eq hacyc hlen hpu_len hj
      have hcrit_v := fun (j : ℕ) (hj : j < p_v.vertices.length) ↦
        isCriticalVertex_getElem_of_length_eq hacyc hlen hpv_len hj
      have hvert_eq : ∀ (j : ℕ) (hju : j < p_u.vertices.length) (hjv : j < p_v.vertices.length),
          mkM (p_u.vertices[j]'hju) = mkM (p_v.vertices[j]'hjv) := fun j hju hjv ↦
        Quotient.sound ((forcedEqSetoid_r _ _ _ _ _).mpr ((forcedEqRel_iff _ _ _ _ _).mpr
          (Or.inr ⟨(hcrit_u j hju).1, (hcrit_v j hjv).1,
            (hcrit_u j hju).2.trans (hcrit_v j hjv).2.symm⟩)))
      have hleft_step : ∀ (p : Path (endpointSource P) (endpointSink P)) (hplen : p.length = m)
          (i : ℕ) (hiw : i < w.toList.length) (him : i < m)
          (hwl : w.toList[i]'hiw = (walkLabels p)[i]'(by rw [length_walkLabels, hplen]; exact him))
          (hmem : w.toList[i]'hiw ∈ suppVars P),
          mkM (endpointLeft P (w.toList[i]'hiw) hmem) =
            mkM (p.vertices[i]'(by rw [Path.vertices_length, hplen]; omega)) := by
        intro p hplen i hiw him hwl hmem
        have hl := (walkLabels_getElem_endpoints p (by rw [length_walkLabels, hplen]; exact him)).1
        exact congrArg mkM ((endpointLeft_congr hwl hmem _).trans hl)
      have hright_step : ∀ (p : Path (endpointSource P) (endpointSink P)) (hplen : p.length = m)
          (i : ℕ) (hiw : i < w.toList.length) (him : i < m)
          (hwl : w.toList[i]'hiw = (walkLabels p)[i]'(by rw [length_walkLabels, hplen]; exact him))
          (hmem : w.toList[i]'hiw ∈ suppVars P),
          mkM (endpointRight P (w.toList[i]'hiw) hmem) =
            mkM (p.vertices[i + 1]'(by rw [Path.vertices_length, hplen]; omega)) := by
        intro p hplen i hiw him hwl hmem
        have hr := (walkLabels_getElem_endpoints p (by rw [length_walkLabels, hplen]; exact him)).2
        exact congrArg mkM ((endpointRight_congr hwl hmem _).trans hr)
      refine ⟨fun _ h0 ↦ ?_, fun i hi h₁ h₂ ↦ ?_, fun _ hl ↦ ?_⟩
      · have hiw0 : 0 < w.toList.length := by rw [FreeSemigroup.length_toList, hwlen]; exact hm
        have h0_eq : w.head = w.toList[0]'hiw0 := by simp [FreeSemigroup.toList_def]
        have hm0 : mkM (endpointLeft P (w.toList[0]'hiw0) (h0_eq ▸ h0)) =
            mkM (endpointSource P) := by
          rcases hchoice 0 hm with hu0 | hv0
          · exact (hleft_step p_u hpu_len 0 hiw0 hm hu0 _).trans
              (congrArg mkM (Path.getElem_vertices_zero p_u))
          · exact (hleft_step p_v hpv_len 0 hiw0 hm hv0 _).trans
              (congrArg mkM (Path.getElem_vertices_zero p_v))
        exact (congrArg mkM (endpointLeft_congr h0_eq h0 _)).trans hm0
      · have him : i + 1 < m := by rwa [FreeSemigroup.length_toList, hwlen] at hi
        have hleft_side : mkM (endpointRight P (w.toList[i]'(Nat.lt_of_succ_lt hi)) h₁) =
            mkM (p_u.vertices[i + 1]'(by rw [Path.vertices_length, hpu_len]; omega)) := by
          rcases hchoice i (Nat.lt_of_succ_lt him) with hui | hvi
          · exact hright_step p_u hpu_len i (Nat.lt_of_succ_lt hi) (Nat.lt_of_succ_lt him) hui h₁
          · exact (hright_step p_v hpv_len i (Nat.lt_of_succ_lt hi)
              (Nat.lt_of_succ_lt him) hvi h₁).trans (hvert_eq (i + 1) _ _).symm
        have hright_side : mkM (endpointLeft P (w.toList[i + 1]'hi) h₂) =
            mkM (p_u.vertices[i + 1]'(by rw [Path.vertices_length, hpu_len]; omega)) := by
          rcases hchoice (i + 1) him with hui1 | hvi1
          · exact hleft_step p_u hpu_len (i + 1) hi him hui1 h₂
          · exact (hleft_step p_v hpv_len (i + 1) hi him hvi1 h₂).trans
              (hvert_eq (i + 1) _ _).symm
        exact hleft_side.trans hright_side.symm
      · have hiwm : m - 1 < w.toList.length := by rw [FreeSemigroup.length_toList, hwlen]; omega
        have hl_eq : w.last = w.toList[m - 1]'hiwm := by
          rw [FreeSemigroup.last_def, List.getLast_eq_getElem]
          congr 1; rw [FreeSemigroup.length_toList, hwlen]
        have hpend_u : p_u.vertices[m]'(by rw [Path.vertices_length, hpu_len]; omega) =
            endpointSink P := by
          refine Eq.trans ?_ (Path.vertices_getLast p_u p_u.vertices_ne_nil)
          rw [List.getLast_eq_getElem]
          congr 1; rw [Path.vertices_length, hpu_len]; simp
        have hpend_v : p_v.vertices[m]'(by rw [Path.vertices_length, hpv_len]; omega) =
            endpointSink P := by
          refine Eq.trans ?_ (Path.vertices_getLast p_v p_v.vertices_ne_nil)
          rw [List.getLast_eq_getElem]
          congr 1; rw [Path.vertices_length, hpv_len]; simp
        have hm1 : mkM (endpointRight P (w.toList[m - 1]'hiwm) (hl_eq ▸ hl)) =
            mkM (endpointSink P) := by
          have hsub : (m - 1) + 1 = m := Nat.sub_add_cancel hm
          rcases hchoice (m - 1) (by omega) with hum | hvm
          · exact (hright_step p_u hpu_len (m - 1) hiwm (by omega) hum _).trans
              (congrArg mkM (by simpa [hsub] using hpend_u))
          · exact (hright_step p_v hpv_len (m - 1) hiwm (by omega) hvm _).trans
              (congrArg mkM (by simpa [hsub] using hpend_v))
        exact (congrArg mkM (endpointRight_congr hl_eq hl _)).trans hm1
  have hfwd_rel : ∀ ⦃a b : EndpointSym P'⦄, EndpointGenRel P' a b → fwdSym a = fwdSym b := by
    intro a b hab
    cases hab with
    | @head_source w hw =>
      exact (hfwd_word hw).1 (head_mem_suppVars hw) (hsupp_sub (head_mem_suppVars hw))
    | @mul_adj u v huv =>
      obtain ⟨_, _, hi, hlast, hhead⟩ := mul_adj_index_spec u v
      have hmid := (hfwd_word huv).2.1 (u.length - 1) hi
        (by rw [hlast]; exact hsupp_sub (last_left_mem_suppVars huv))
        (by rw [hhead]; exact hsupp_sub (head_right_mem_suppVars huv))
      exact (congrArg mkM (endpointRight_congr hlast.symm _ _)).trans
        (hmid.trans (congrArg mkM (endpointLeft_congr hhead _ _)))
    | @last_sink w hw =>
      exact (hfwd_word hw).2.2 (last_mem_suppVars hw) (hsupp_sub (last_mem_suppVars hw))
  have hback_rel : ∀ x y : EndpointGraph P, setoidM.r x y →
      endpointGraphMap hPP' x = endpointGraphMap hPP' y := by
    intro x y hxy
    rw [forcedEqSetoid_r, forcedEqRel_iff] at hxy
    rcases hxy with rfl | ⟨hcx, hcy, hreq⟩
    · rfl
    · set k := dagSourceRank (endpointSource P) x
      have hky : dagSourceRank (endpointSource P) y = k := hreq.symm
      have hk_le : k ≤ m := by rw [isCriticalVertex_iff] at hcx; omega
      by_cases hk0 : k = 0
      · have hxs := eq_s_of_isCriticalVertex_rank_zero hacyc hconn hk0
        have hys := eq_s_of_isCriticalVertex_rank_zero hacyc hconn (hky.trans hk0)
        rw [hxs, hys]
      · by_cases hkm : k = m
        · have hxt := eq_t_of_isCriticalVertex_rank_eq hacyc hconn hcx hkm
          have hyt := eq_t_of_isCriticalVertex_rank_eq hacyc hconn hcy (hky.trans hkm)
          rw [hxt, hyt]
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          have hk_lt : k < m := Nat.lt_of_le_of_ne hk_le hkm
          obtain ⟨p₁, p₂, -, hp_len, hp₁_len, -⟩ :=
            (isCriticalVertex_iff_exists_path_length_eq hacyc hconn hlen x).mp hcx
          obtain ⟨q₁, q₂, -, hq_len, hq₁_len, -⟩ :=
            (isCriticalVertex_iff_exists_path_length_eq hacyc hconn hlen y).mp hcy
          have hp₁_pos : 1 ≤ p₁.length := by omega
          have hq₁_pos : 1 ≤ q₁.length := by omega
          have hp₂_pos : 1 ≤ p₂.length := by rw [Path.length_comp] at hp_len; omega
          have hq₂_pos : 1 ≤ q₂.length := by rw [Path.length_comp] at hq_len; omega
          let u : FreeSemigroup α := walkWord (p₁.comp p₂) (by rw [hp_len]; exact hm)
          let v : FreeSemigroup α := walkWord (q₁.comp q₂) (by rw [hq_len]; exact hm)
          let w₁ := walkWord p₁ hp₁_pos
          let w₂ := walkWord q₂ hq₂_pos
          let w := w₁ * w₂
          have hu_S₁ : u ∈ S₁ := Finset.mem_filter.mpr ⟨(hallWords_iff u).mpr
            ⟨by simp [u, hp_len], vars_walkWord_subset_suppVars _ _⟩,
            p₁.comp p₂, by rw [hp_len]; exact hm, rfl⟩
          have hv_S₁ : v ∈ S₁ := Finset.mem_filter.mpr ⟨(hallWords_iff v).mpr
            ⟨by simp [v, hq_len], vars_walkWord_subset_suppVars _ _⟩,
            q₁.comp q₂, by rw [hq_len]; exact hm, rfl⟩
          have hw_len : w.length = m := by
            simp only [w, w₁, w₂, FreeSemigroup.length_mul, length_walkWord]
            rw [Path.length_comp] at hq_len; omega
          have hw_vars : w.vars ⊆ suppVars P := by
            simp only [w, w₁, w₂, FreeSemigroup.vars_mul]
            exact Finset.union_subset (vars_walkWord_subset_suppVars _ _)
              (vars_walkWord_subset_suppVars _ _)
          have hw_S₂ : w ∈ S₂ := by
            refine Finset.mem_filter.mpr ⟨(hallWords_iff w).mpr ⟨hw_len, hw_vars⟩,
              u, hu_S₁, v, hv_S₁, fun i hi ↦ ?_⟩
            by_cases hik : i < k
            · refine Or.inl ?_
              have hwl : w.toList = walkLabels p₁ ++ walkLabels q₂ := by simp [w, w₁, w₂]
              have hul : u.toList = walkLabels p₁ ++ walkLabels p₂ := by simp [u]
              have hil : i < (walkLabels p₁).length := by rw [length_walkLabels]; omega
              rw [hwl, hul, List.getElem?_append_left hil, List.getElem?_append_left hil]
            · refine Or.inr ?_
              have hwl : w.toList = walkLabels p₁ ++ walkLabels q₂ := by simp [w, w₁, w₂]
              have hvl : v.toList = walkLabels q₁ ++ walkLabels q₂ := by simp [v]
              have hip : (walkLabels p₁).length ≤ i := by rw [length_walkLabels]; omega
              have hiq : (walkLabels q₁).length ≤ i := by rw [length_walkLabels]; omega
              rw [hwl, hvl, List.getElem?_append_right hip, List.getElem?_append_right hiq,
                length_walkLabels, length_walkLabels, hp₁_len, hq₁_len, hky]
          have hw_P' : w₁ * w₂ ∈ P' :=
            Finset.mem_union_right P (Finset.mem_union_right S₁ hw_S₂)
          have hadj := endpointRight_last_eq_left_head hw_P'
          have hx_eq : endpointRight P w₁.last (last_left_mem_suppVars hw_P' |> hsupp_sub) = x :=
            (walkWord_endpoint_eq p₁ hp₁_pos).2.1
          have hy_eq : endpointLeft P w₂.head (head_right_mem_suppVars hw_P' |> hsupp_sub) = y :=
            (walkWord_endpoint_eq q₂ hq₂_pos).1
          rw [← hx_eq, ← hy_eq, endpointGraphMap_right, endpointGraphMap_left]
          exact hadj
  let fwd : EndpointGraph P' → Quotient setoidM := endpointGraphLift P' fwdSym hfwd_rel
  let bwd : Quotient setoidM → EndpointGraph P' := Quotient.lift (endpointGraphMap hPP') hback_rel
  let φ : EndpointGraph P' ≃ Quotient setoidM :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun z ↦ by
        induction z using endpointGraph_ind <;>
          simp [fwd, bwd, fwdSym, mkM, endpointGraphMap_source, endpointGraphMap_sink,
            endpointGraphMap_left, endpointGraphMap_right]
      right_inv := fun q ↦ Quotient.inductionOn q fun z ↦ by
        induction z using endpointGraph_ind <;>
          simp [fwd, bwd, fwdSym, mkM, endpointGraphMap_source, endpointGraphMap_sink,
            endpointGraphMap_left, endpointGraphMap_right] }
  refine ⟨P', hP', φ, hPP', hsupp, hderPP', ?_, ?_, ?_, ?_⟩
  · simp [φ, fwd, fwdSym, mkM]; rfl
  · simp [φ, fwd, fwdSym, mkM]; rfl
  · intro x hx
    simp only [φ, Equiv.coe_fn_mk, fwd, endpointGraphLift_left, fwdSym]
    exact congrArg mkM (endpointLeft_congr rfl _ hx)
  · intro x hx
    simp only [φ, Equiv.coe_fn_mk, fwd, endpointGraphLift_right, fwdSym]
    exact congrArg mkM (endpointRight_congr rfl _ hx)

end MixingLemma

/-! ### 3. Completeness and Finite Identity Basis for `A_m` (`1 ≤ m`) -/

section FiniteCompleteness

/-- Single-monomial absorption completeness for `IntervalSemiringFin m` (`1 ≤ m`): if `A_m`
satisfies `P ≈ P + q`, then `basisFin m` derives `P ≈ P + q`. -/
theorem derives_basisFin_absorb_of_satisfies {α : Type u} {m : ℕ} (hm : 1 ≤ m)
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (q : FreeSemigroup α)
    (hsat : SatisfiesEquation (IntervalSemiringFin m) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q))) :
    Derives (basisFin m : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q)) := by
  classical
  by_cases h0 : SatisfiesEquation (IntervalSemiringFin m) (polyZeroTerm P hP) zeroTerm
  · have hP0 := derives_basisFin_zero_of_satisfies_zero hP h0
    have hZ0 := (derives_basisC_add_zero_left (wordZeroTerm q)).symm.mono
      (coe_basisC_subset_basisFin m)
    exact (hP0.trans hZ0).trans (derives_addTerm₀ hP0.symm (.refl _))
  · have hnot_crit := (satisfies_polyZero_intervalFin_iff hP m).not.mp h0
    rw [not_or] at hnot_crit
    have hacyc : ¬ HasDirectedCycle (EndpointGraph P) := hnot_crit.1
    have hlen : ∀ p : Path (endpointSource P) (endpointSink P), IsSimplePath p → p.length ≤ m := by
      intro p hp; by_contra hgt; exact hnot_crit.2 ⟨p, hp, Nat.lt_of_not_le hgt⟩
    have hconn := endpointGraph_exists_isSimplePath_mem hP hacyc
    have hne : ∃ v₀ : α → IntervalSemiringFin m, polyEval P hP v₀ ≠ 0 := by
      rw [satisfiesEquation_iff] at h0; push Not at h0
      rcases h0 with ⟨v₀, hv₀⟩
      exact ⟨v₀, by simpa only [realize_polyZeroTerm, realize_zeroTerm] using hv₀⟩
    obtain ⟨v₀, hv₀⟩ := hne
    have hq_supp : q.vars ⊆ suppVars P := by
      intro x hxq
      by_contra hxP
      let v₁ : α → IntervalSemiringFin m := fun a ↦ if a = x then 0 else v₀ a
      have hv_eq : polyEval P hP v₁ = polyEval P hP v₀ :=
        polyEval_eq_of_eq_on_suppVars P hP fun a ha ↦
          ite_eq_right_iff.mpr fun hax ↦ absurd (hax ▸ ha) hxP
      have hq_zero : FreeSemigroup.lift v₁ q = 0 :=
        lift_eq_zero_of_mem_vars_eq_zero hxq (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
      have hsat_v₁ := satisfiesEquation_iff.mp hsat v₁
      simp only [realize_addTerm₀, realize_polyZeroTerm, realize_wordZeroTerm, hq_zero,
        IntervalSemiringFin.add_zero] at hsat_v₁
      exact hv₀ (hv_eq.symm.trans hsat_v₁)
    obtain ⟨P', hP', φ, hPP', hsupp, hderPP', hφ_src, hφ_snk, hφ_left, hφ_right⟩ :=
      exists_mixing_poly_of_not_satisfies_zero hP h0
    have hforced : ∀ u v : EndpointGraph P,
        (∀ f : EndpointGraph P → ℕ, IsAdmissibleMap (EndpointGraph P) m f → f u = f v) →
        Quotient.mk (forcedEqSetoid (endpointSource P) (endpointSink P) m) u =
          Quotient.mk (forcedEqSetoid (endpointSource P) (endpointSink P) m) v :=
      fun u v hf ↦ Quotient.sound
        ((forcedEqSetoid_r _ _ _ _ _).mpr
          ((forcedEqRel_iff_forall_isAdmissibleMap_eq hacyc hconn hlen u v).mpr hf))
    have hq_head_P : q.head ∈ suppVars P :=
      hq_supp (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))
    have hq_last_P : q.last ∈ suppVars P :=
      hq_supp (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _))
    have hq_elem_P : ∀ (i : ℕ) (hi : i < q.toList.length), q.toList[i]'hi ∈ suppVars P :=
      fun _ hi ↦ hq_supp (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))
    have hq_eval : ∀ (f : EndpointGraph P → ℕ) (hf : IsAdmissibleMap (EndpointGraph P) m f),
        f (endpointLeft P q.head hq_head_P) = f (endpointSource P) ∧
        (∀ (i : ℕ) (hi : i + 1 < q.toList.length),
          f (endpointRight P (q.toList[i]'(Nat.lt_of_succ_lt hi))
              (hq_elem_P i (Nat.lt_of_succ_lt hi))) =
          f (endpointLeft P (q.toList[i + 1]'hi) (hq_elem_P (i + 1) hi))) ∧
        f (endpointRight P q.last hq_last_P) = f (endpointSink P) := by
      intro f hf
      let fe := (nonzeroEvalFinEquiv P hP m).symm ⟨f, hf⟩
      let v : α → IntervalSemiringFin m := fun a ↦ if ha : a ∈ suppVars P then fe.1 ⟨a, ha⟩ else 0
      have hv : ∀ (x : α) (hx : x ∈ suppVars P),
          v x = IntervalSemiringFin.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
            (hf.isStrictlyIncreasing.apply_of_hom (endpointEdge P x hx)) (hf.le _) := fun x hx ↦ by
        simp only [v, hx, ↓reduceDIte]
        exact nonzeroEvalFinEquiv_symm_apply P hP m ⟨f, hf⟩ ⟨x, hx⟩
      have hpoly : polyEval P hP v =
          IntervalSemiringFin.interval (f (endpointSource P)) (f (endpointSink P))
            (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf.isStrictlyIncreasing)
            (hf.le _) := by
        rw [polyEval_eq_polyEvalRestricted]
        have hfun : (fun x : suppVars P ↦ v x.1) = fe.1 := funext fun x ↦ by
          simp only [v, x.2, ↓reduceDIte]
        rw [hfun]
        exact polyEvalRestricted_nonzeroEvalFinEquiv_symm P hP m ⟨f, hf⟩
      have hsat_v := satisfiesEquation_iff.mp hsat v
      simp only [realize_addTerm₀, realize_polyZeroTerm, realize_wordZeroTerm] at hsat_v
      have hq_eq : FreeSemigroup.lift v q =
          IntervalSemiringFin.interval (f (endpointSource P)) (f (endpointSink P))
            (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf.isStrictlyIncreasing)
            (hf.le _) := by
        rw [← hpoly]
        by_contra hne_q
        rw [IntervalSemiringFin.add_eq_of_ne (Ne.symm hne_q)] at hsat_v
        exact IntervalSemiringFin.interval_ne_zero _ _ _ _ (hpoly.symm.trans hsat_v)
      have hiff := lift_eq_intervalFin_mp hP hf hv hq_supp hq_eq
      exact ⟨hiff.1 hq_head_P, fun i hi ↦ hiff.2.1 i hi _ _, hiff.2.2 hq_last_P⟩
    have hq_supp' : q.vars ⊆ suppVars P' := hsupp ▸ hq_supp
    have hs' : endpointLeft P' q.head
        (hq_supp' (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))) =
        endpointSource P' := φ.injective (by
      rw [hφ_src, endpointLeft_congr rfl _ (hsupp.symm ▸ hq_head_P), hφ_left q.head hq_head_P]
      exact hforced _ _ fun f hf ↦ (hq_eval f hf).1)
    have hadj' : ∀ (i : ℕ) (hi : i + 1 < q.toList.length),
        endpointRight P' (q.toList[i]'(Nat.lt_of_succ_lt hi))
          (hq_supp' (FreeSemigroup.mem_vars.mpr (List.getElem_mem (Nat.lt_of_succ_lt hi)))) =
        endpointLeft P' (q.toList[i + 1]'hi)
          (hq_supp' (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))) := fun i hi ↦
      φ.injective (by
        rw [endpointRight_congr rfl _ (hsupp.symm ▸ hq_elem_P i (Nat.lt_of_succ_lt hi)),
          endpointLeft_congr rfl _ (hsupp.symm ▸ hq_elem_P (i + 1) hi),
          hφ_right _ (hq_elem_P i (Nat.lt_of_succ_lt hi)), hφ_left _ (hq_elem_P (i + 1) hi)]
        exact hforced _ _ fun f hf ↦ (hq_eval f hf).2.1 i hi)
    have ht' : endpointRight P' q.last (hq_supp' (FreeSemigroup.mem_vars.mpr
        (FreeSemigroup.last_def _ ▸ List.getLast_mem _))) = endpointSink P' :=
      φ.injective (by
        rw [hφ_snk, endpointRight_congr rfl _ (hsupp.symm ▸ hq_last_P), hφ_right q.last hq_last_P]
        exact hforced _ _ fun f hf ↦ (hq_eval f hf).2.2)
    obtain ⟨p', hp', hwp'⟩ := exists_walk_walkWord_eq P' (endpointSource P') (endpointSink P') q
      hq_supp' hs' hadj' ht'
    rcases derives_basisC_zero_or_forall_stWalk_absorb hP' with hC0' | hwalks'
    · exact absurd ((hderPP'.trans (hC0'.mono (coe_basisC_subset_basisFin m))).sound
        (satisfies_basisFin_intervalFin hm)) h0
    · have habs' := (hwalks' p' hp').mono (coe_basisC_subset_basisFin m)
      rw [hwp'] at habs'
      exact (hderPP'.trans habs').trans (derives_addTerm₀ hderPP'.symm (.refl _))

/-- Completeness of `basisFin m` for `IntervalSemiringFin m` (`1 ≤ m`) on arbitrary
`aiZeroLang`-terms (`\label{thm:bases}`, finite case). -/
theorem derives_basisFin_of_satisfies {α : Type u} {m : ℕ} (hm : 1 ≤ m)
    (t₁ t₂ : aiZeroLang.Term α)
    (hsat : SatisfiesEquation (IntervalSemiringFin m) t₁ t₂) :
    Derives (basisFin m : Set aiZeroLang.FinEquation) t₁ t₂ :=
  derives_of_zero_and_absorb (coe_basisC_subset_basisFin m) (satisfies_basisFin_intervalFin hm)
    derives_basisFin_zero_of_satisfies_zero (derives_basisFin_absorb_of_satisfies hm) t₁ t₂ hsat

/-- `basisFin m` is an equational basis for `IntervalSemiringFin m` (`1 ≤ m`) in `aiZeroLang`
(`\label{thm:bases}`, finite case). -/
theorem isBasisFor_basisFin_intervalFin {m : ℕ} (hm : 1 ≤ m) :
    FirstOrder.Language.IsBasisFor (basisFin m : Set aiZeroLang.FinEquation)
      (FirstOrder.Language.finEqTheory aiZeroLang (IntervalSemiringFin m)) := by
  rw [isBasisFor_iff]
  refine ⟨fun e he ↦ mem_finEqTheory_iff.mpr
    (satisfies_basisFin_intervalFin hm e (Finset.mem_coe.mp he)), fun e he ↦ ?_⟩
  exact derives_basisFin_of_satisfies hm e.2.1 e.2.2 (mem_finEqTheory_iff.mp he)

/-- `IntervalSemiringFin m` is finitely based in `aiZeroLang` for every `1 ≤ m`
(`\label{thm:bases}`, finite case). -/
theorem isFinitelyBased_aiZero_intervalFin {m : ℕ} (hm : 1 ≤ m) :
    FirstOrder.Language.IsFinitelyBased aiZeroLang (IntervalSemiringFin m) :=
  ⟨basisFin m, isBasisFor_basisFin_intervalFin hm⟩

end FiniteCompleteness

/-! ### 4. Completeness and Finite Identity Basis for `A_∞` -/

section InfiniteCompleteness

/-- Zero-completeness for `IntervalSemiringInf`: if `A_∞` satisfies `P ≈ 0`, then `basisInf`
derives `P ≈ 0`. -/
theorem derives_basisInf_zero_of_satisfies_zero {α : Type u}
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty)
    (hsat : SatisfiesEquation IntervalSemiringInf (polyZeroTerm P hP) zeroTerm) :
    Derives (basisInf : Set aiZeroLang.FinEquation) (polyZeroTerm P hP) zeroTerm := by
  classical
  rcases derives_basisC_zero_or_forall_stWalk_absorb hP with hC0 | hwalks
  · exact hC0.mono coe_basisC_subset_basisInf
  · have hcyc : HasDirectedCycle (EndpointGraph P) :=
      (satisfies_polyZero_intervalInf_iff hP).mp hsat
    obtain ⟨w, a, b, e, p₁, p₂, p₃, hw⟩ :=
      exists_walk_repeating_hom_of_hasDirectedCycle hcyc (endpointGraph_reachable hP)
    have hwp : 1 ≤ w.length := by
      rw [hw, Path.length_comp, Path.length_comp, Path.length_cons]
      omega
    have habs := (hwalks w hwp).mono coe_basisC_subset_basisInf
    have hrep : walkWord w hwp = FreeSemigroup.wrapList (walkLabels p₁)
        (FreeSemigroup.appendList (.of e.1.1) (walkLabels p₂ ++ [e.1.1])) (walkLabels p₃) := by
      refine FreeSemigroup.toList_injective ?_
      rw [toList_walkWord, hw]
      simp [List.append_assoc]
    have hw0 : Derives (basisInf : Set aiZeroLang.FinEquation) (wordZeroTerm (walkWord w hwp))
        zeroTerm := by
      rw [hrep]
      exact derives_basisInf_word_zero_of_repeat e.1.1 (walkLabels p₁)
        (walkLabels p₂) (walkLabels p₃)
    exact derives_zero_of_absorb_zero
      (coe_aiZeroAiAxioms_subset_basisC.trans coe_basisC_subset_basisInf)
      (coe_zeroLaws_subset_basisC.trans coe_basisC_subset_basisInf) habs hw0

/-- Single-monomial absorption completeness for `IntervalSemiringInf`: if `A_∞` satisfies
`P ≈ P + q`, then `basisInf` derives `P ≈ P + q`. -/
theorem derives_basisInf_absorb_of_satisfies {α : Type u}
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (q : FreeSemigroup α)
    (hsat : SatisfiesEquation IntervalSemiringInf (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q))) :
    Derives (basisInf : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm q)) := by
  classical
  by_cases h0 : SatisfiesEquation IntervalSemiringInf (polyZeroTerm P hP) zeroTerm
  · have hP0 := derives_basisInf_zero_of_satisfies_zero hP h0
    have hZ0 := (derives_basisC_add_zero_left (wordZeroTerm q)).symm.mono coe_basisC_subset_basisInf
    exact (hP0.trans hZ0).trans (derives_addTerm₀ hP0.symm (.refl _))
  · have hacyc : ¬ HasDirectedCycle (EndpointGraph P) :=
      (satisfies_polyZero_intervalInf_iff hP).not.mp h0
    obtain ⟨f, hf_inj, hf_inc⟩ := exists_injective_strictlyIncreasing_of_not_hasDirectedCycle hacyc
    let fe := (nonzeroEvalInfEquiv P hP).symm ⟨f, hf_inc⟩
    let v : α → IntervalSemiringInf := fun a ↦ if ha : a ∈ suppVars P then fe.1 ⟨a, ha⟩ else 0
    have hv : ∀ (x : α) (hx : x ∈ suppVars P),
        v x = IntervalSemiringInf.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
          (hf_inc.apply_of_hom (endpointEdge P x hx)) := fun x hx ↦ by
      simp only [v, hx, ↓reduceDIte]
      exact nonzeroEvalInfEquiv_symm_apply P hP ⟨f, hf_inc⟩ ⟨x, hx⟩
    have hpoly : polyEval P hP v =
        IntervalSemiringInf.interval (f (endpointSource P)) (f (endpointSink P))
          (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf_inc) := by
      rw [polyEval_eq_polyEvalRestricted]
      have hfun : (fun x : suppVars P ↦ v x.1) = fe.1 := funext fun x ↦ by
        simp only [v, x.2, ↓reduceDIte]
      rw [hfun]
      exact polyEvalRestricted_nonzeroEvalInfEquiv_symm P hP ⟨f, hf_inc⟩
    have hsat_v := satisfiesEquation_iff.mp hsat v
    simp only [realize_addTerm₀, realize_polyZeroTerm, realize_wordZeroTerm] at hsat_v
    have hq_eq : FreeSemigroup.lift v q =
        IntervalSemiringInf.interval (f (endpointSource P)) (f (endpointSink P))
          (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf_inc) := by
      rw [← hpoly]
      by_contra hne_q
      rw [IntervalSemiringInf.add_eq_of_ne (Ne.symm hne_q)] at hsat_v
      exact IntervalSemiringInf.interval_ne_zero _ _ _ (hpoly.symm.trans hsat_v)
    have hq_supp : q.vars ⊆ suppVars P := by
      intro x hxq
      by_contra hxP
      have hvx : v x = 0 := by simp only [v, hxP, ↓reduceDIte]
      have hqz := lift_eq_zero_of_mem_vars_eq_zero hxq hvx
      rw [hqz] at hq_eq
      exact IntervalSemiringInf.zero_ne_interval _ _ _ hq_eq
    have hq_head_P : q.head ∈ suppVars P :=
      hq_supp (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))
    have hq_last_P : q.last ∈ suppVars P :=
      hq_supp (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _))
    have hiff := lift_eq_intervalInf_mp hf_inc hv hq_supp hq_eq
    obtain ⟨p, hp, hwp⟩ := exists_walk_walkWord_eq P (endpointSource P) (endpointSink P) q hq_supp
      (hf_inj (hiff.1 hq_head_P)) (fun i hi ↦ hf_inj (hiff.2.1 i hi _ _))
      (hf_inj (hiff.2.2 hq_last_P))
    rcases derives_basisC_zero_or_forall_stWalk_absorb hP with hC0 | hwalks
    · have hsat0 := hC0.sound satisfies_basisC_intervalInf
      have hv0 := satisfiesEquation_iff.mp hsat0 v
      simp only [realize_polyZeroTerm, realize_zeroTerm, hpoly] at hv0
      exact absurd hv0 (IntervalSemiringInf.interval_ne_zero _ _ _)
    · have habs := (hwalks p hp).mono coe_basisC_subset_basisInf
      rwa [hwp] at habs

/-- Completeness of `basisInf` for `IntervalSemiringInf` on arbitrary `aiZeroLang`-terms
(`\label{thm:bases}`, infinite case). -/
theorem derives_basisInf_of_satisfies {α : Type u} (t₁ t₂ : aiZeroLang.Term α)
    (hsat : SatisfiesEquation IntervalSemiringInf t₁ t₂) :
    Derives (basisInf : Set aiZeroLang.FinEquation) t₁ t₂ :=
  derives_of_zero_and_absorb coe_basisC_subset_basisInf satisfies_basisInf_intervalInf
    derives_basisInf_zero_of_satisfies_zero derives_basisInf_absorb_of_satisfies t₁ t₂ hsat

/-- `basisInf` is an equational basis for `IntervalSemiringInf` in `aiZeroLang`
(`\label{thm:bases}`, infinite case). -/
theorem isBasisFor_basisInf_intervalInf :
    FirstOrder.Language.IsBasisFor (basisInf : Set aiZeroLang.FinEquation)
      (FirstOrder.Language.finEqTheory aiZeroLang IntervalSemiringInf) := by
  rw [isBasisFor_iff]
  refine ⟨fun e he ↦ mem_finEqTheory_iff.mpr
    (satisfies_basisInf_intervalInf e (Finset.mem_coe.mp he)), fun e he ↦ ?_⟩
  exact derives_basisInf_of_satisfies e.2.1 e.2.2 (mem_finEqTheory_iff.mp he)

/-- `IntervalSemiringInf` is finitely based in `aiZeroLang` (`\label{thm:bases}`, infinite
case). -/
theorem isFinitelyBased_aiZero_intervalInf :
    FirstOrder.Language.IsFinitelyBased aiZeroLang IntervalSemiringInf :=
  ⟨basisInf, isBasisFor_basisInf_intervalInf⟩

end InfiniteCompleteness

/-! ### 5. Non-Vacuity Witness -/

section NonVacuityWitness

private theorem completeness_nonvacuity_witness :
    let w01 : FreeSemigroup (Fin 4) := FreeSemigroup.of 0 * FreeSemigroup.of 1
    let w23 : FreeSemigroup (Fin 4) := FreeSemigroup.of 2 * FreeSemigroup.of 3
    let w03 : FreeSemigroup (Fin 4) := FreeSemigroup.of 0 * FreeSemigroup.of 3
    let w00 : FreeSemigroup (Fin 4) := FreeSemigroup.of 0 * FreeSemigroup.of 0
    let P : Finset (FreeSemigroup (Fin 4)) := {w01, w23}
    FirstOrder.Language.IsFinitelyBased aiZeroLang (IntervalSemiringFin 2) ∧
    FirstOrder.Language.IsFinitelyBased aiZeroLang IntervalSemiringInf ∧
    (¬ SatisfiesEquation (IntervalSemiringFin 2)
      (polyZeroTerm P (Finset.insert_nonempty w01 {w23})) zeroTerm) ∧
    Derives (basisFin 2 : Set aiZeroLang.FinEquation)
      (polyZeroTerm P (Finset.insert_nonempty w01 {w23}))
      (addTerm₀ (polyZeroTerm P (Finset.insert_nonempty w01 {w23})) (wordZeroTerm w03)) ∧
    ¬ Derives (basisInf : Set aiZeroLang.FinEquation)
      (polyZeroTerm P (Finset.insert_nonempty w01 {w23}))
      (addTerm₀ (polyZeroTerm P (Finset.insert_nonempty w01 {w23})) (wordZeroTerm w03)) ∧
    Derives (basisInf : Set aiZeroLang.FinEquation)
      (polyZeroTerm {w00} (Finset.singleton_nonempty w00)) zeroTerm := by
  intro w01 w23 w03 w00 P
  have hP : P.Nonempty := Finset.insert_nonempty w01 {w23}
  have hNSat0 : ¬ SatisfiesEquation (IntervalSemiringFin 2) (polyZeroTerm P hP) zeroTerm := by
    rw [satisfiesEquation_iff]; push Not
    let v : Fin 4 → IntervalSemiringFin 2 :=
      ![IntervalSemiringFin.interval 0 1 (by decide) (by decide),
        IntervalSemiringFin.interval 1 2 (by decide) (by decide),
        IntervalSemiringFin.interval 0 1 (by decide) (by decide),
        IntervalSemiringFin.interval 1 2 (by decide) (by decide)]
    refine ⟨v, ?_⟩
    simp only [realize_polyZeroTerm, realize_zeroTerm]
    rw [polyEval_def]
    have hconst : ∀ w ∈ P, FreeSemigroup.lift v w =
        IntervalSemiringFin.interval 0 2 (by decide) (by decide) := fun w hw ↦ by
      have hw_mem : w = w01 ∨ w = w23 := by simpa [P] using hw
      rcases hw_mem with rfl | rfl <;> simp [v, w01, w23]
    have hsum : AddIdempSemiring.finsetSum P hP (FreeSemigroup.lift v) =
        IntervalSemiringFin.interval 0 2 (by decide) (by decide) :=
      natLE_antisymm
        ((finsetSum_natLE_iff hP _).mpr fun w hw ↦ hconst w hw ▸ natLE_refl _)
        (hconst w01 (by simp [P]) ▸ natLE_finsetSum hP (FreeSemigroup.lift v) (by simp [P]))
    rw [hsum]
    exact IntervalSemiringFin.interval_ne_zero 0 2 _ _
  have hSat_mix : SatisfiesEquation (IntervalSemiringFin 2) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm w03)) := by
    rw [satisfiesEquation_iff]; intro v
    simp only [realize_addTerm₀, realize_polyZeroTerm, realize_wordZeroTerm]
    by_cases hp0 : polyEval P hP v = 0
    · rw [hp0, IntervalSemiringFin.zero_add]
    · have hw01_eq : FreeSemigroup.lift v w01 = polyEval P hP v := by
        have hle := natLE_iff.mp (natLE_polyEval_of_mem hP (w := w01) (by simp [P]) v)
        by_contra hne
        rw [IntervalSemiringFin.add_eq_of_ne hne] at hle
        exact hp0 hle.symm
      have hw23_eq : FreeSemigroup.lift v w23 = polyEval P hP v := by
        have hle := natLE_iff.mp (natLE_polyEval_of_mem hP (w := w23) (by simp [P]) v)
        by_contra hne
        rw [IntervalSemiringFin.add_eq_of_ne hne] at hle
        exact hp0 hle.symm
      have h01_val : v 0 = IntervalSemiringFin.interval 0 1 (by decide) (by decide) ∧
          v 1 = IntervalSemiringFin.interval 1 2 (by decide) (by decide) := by
        rcases h0 : v 0 with _ | ⟨a, b, hab, hb2⟩
        · rw [IntervalSemiringFin.zero_eq] at h0
          simp only [w01, map_mul, FreeSemigroup.lift_of, h0, zero_mul] at hw01_eq
          exact (hp0 hw01_eq.symm).elim
        rcases h1 : v 1 with _ | ⟨c, d, hcd, hd2⟩
        · rw [IntervalSemiringFin.zero_eq] at h1
          simp only [w01, map_mul, FreeSemigroup.lift_of, h1, mul_zero] at hw01_eq
          exact (hp0 hw01_eq.symm).elim
        by_cases hbc : b = c
        · subst hbc
          have ha0 : a = 0 := by omega
          have hb1 : b = 1 := by omega
          have hd2' : d = 2 := by omega
          subst ha0 hb1 hd2'
          exact ⟨rfl, rfl⟩
        · have hz : FreeSemigroup.lift v w01 = 0 := by
            simp [w01, h0, h1, hbc]
          exact (hp0 (hw01_eq.symm.trans hz)).elim
      have h23_val : v 2 = IntervalSemiringFin.interval 0 1 (by decide) (by decide) ∧
          v 3 = IntervalSemiringFin.interval 1 2 (by decide) (by decide) := by
        rcases h2 : v 2 with _ | ⟨a, b, hab, hb2⟩
        · rw [IntervalSemiringFin.zero_eq] at h2
          simp only [w23, map_mul, FreeSemigroup.lift_of, h2, zero_mul] at hw23_eq
          exact (hp0 hw23_eq.symm).elim
        rcases h3 : v 3 with _ | ⟨c, d, hcd, hd2⟩
        · rw [IntervalSemiringFin.zero_eq] at h3
          simp only [w23, map_mul, FreeSemigroup.lift_of, h3, mul_zero] at hw23_eq
          exact (hp0 hw23_eq.symm).elim
        by_cases hbc : b = c
        · subst hbc
          have ha0 : a = 0 := by omega
          have hb1 : b = 1 := by omega
          have hd2' : d = 2 := by omega
          subst ha0 hb1 hd2'
          exact ⟨rfl, rfl⟩
        · have hz : FreeSemigroup.lift v w23 = 0 := by
            simp [w23, h2, h3, hbc]
          exact (hp0 (hw23_eq.symm.trans hz)).elim
      have hw03_eq : FreeSemigroup.lift v w03 = polyEval P hP v := by
        rw [← hw01_eq]
        simp [w01, w03, h01_val.1, h01_val.2, h23_val.2]
      rw [hw03_eq, AddIdempSemiring.add_self]
  have hNotInf : ¬ Derives (basisInf : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm w03)) := by
    intro hder
    have hsat_inf := hder.sound satisfies_basisInf_intervalInf
    let v : Fin 4 → IntervalSemiringInf :=
      ![IntervalSemiringInf.interval 0 1 (by decide),
        IntervalSemiringInf.interval 1 3 (by decide),
        IntervalSemiringInf.interval 0 2 (by decide),
        IntervalSemiringInf.interval 2 3 (by decide)]
    have hsat_v := satisfiesEquation_iff.mp hsat_inf v
    simp only [realize_addTerm₀, realize_polyZeroTerm, realize_wordZeroTerm] at hsat_v
    have hconst : ∀ w ∈ P, FreeSemigroup.lift v w =
        IntervalSemiringInf.interval 0 3 (by decide) := fun w hw ↦ by
      have hw_mem : w = w01 ∨ w = w23 := by simpa [P] using hw
      rcases hw_mem with rfl | rfl <;> simp [v, w01, w23]
    have hsum : polyEval P hP v = IntervalSemiringInf.interval 0 3 (by decide) := by
      rw [polyEval_def]
      exact natLE_antisymm
        ((finsetSum_natLE_iff hP _).mpr fun w hw ↦ hconst w hw ▸ natLE_refl _)
        (hconst w01 (by simp [P]) ▸ natLE_finsetSum hP _ (by simp [P]))
    have hw03_zero : FreeSemigroup.lift v w03 = 0 := by
      simp [v, w03]
    rw [hsum, hw03_zero, IntervalSemiringInf.add_zero] at hsat_v
    exact IntervalSemiringInf.interval_ne_zero 0 3 _ hsat_v
  have hSat00 : SatisfiesEquation IntervalSemiringInf
      (polyZeroTerm {w00} (Finset.singleton_nonempty w00)) zeroTerm := by
    rw [satisfiesEquation_iff]; intro v
    simp only [realize_polyZeroTerm, realize_zeroTerm, polyEval_singleton, w00, map_mul,
      FreeSemigroup.lift_of]
    rcases v 0 with _ | ⟨i, j, hij⟩
    · exact zero_mul _
    · exact IntervalSemiringInf.mul_interval_of_ne hij hij hij.ne'
  exact ⟨isFinitelyBased_aiZero_intervalFin (by decide), isFinitelyBased_aiZero_intervalInf,
    hNSat0, derives_basisFin_absorb_of_satisfies (by decide) hP w03 hSat_mix, hNotInf,
    derives_basisInf_zero_of_satisfies_zero (Finset.singleton_nonempty w00) hSat00⟩

end NonVacuityWitness

end Papers.arxiv_2609_14349
