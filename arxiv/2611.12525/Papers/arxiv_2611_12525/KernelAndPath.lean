module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.PosTreeCodeBij
public import Papers.arxiv_2611_12525.RootTransition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Transition Kernels, Root Local Conditional Law, and Support Lemmas

This module formalizes the Kemperman joint excursion profile formulas
(`iidPMF_posExcLaw_profile_prob` and `iidPMF_negExcLaw_profile_prob`), the explicit transition
kernel formulas (`kernel_formula_pos` and `kernel_formula_neg`, Theorem `\ref{FormKernel}`), the
root local conditional law (`bgwLaw_rootLocal_cond_eq`, Corollary `\ref{c}`), and the support-zero
propagation lemmas (`useful_implic_pos` and `useful_implic_neg`, Lemmas `\ref{UsefulImplic+}` and
`\ref{UsefulImplic-}`) of `arXiv:2611.12525v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `iidPMF_posExcLaw_profile_prob`, `iidPMF_negExcLaw_profile_prob`: joint edge-profile and
  `zeroLabelCount` distribution across i.i.d. positive/negative tree excursions.
- `kernel_formula_pos`, `kernel_formula_neg`: explicit transition kernels (`\eqref{FormKernelEq}`
  and `\eqref{FormKernelEq2}`) for `YPlus` and `YMinus`.
- `bgwLaw_rootLocal_cond_eq`: Corollary `\ref{c}` giving the conditional law of
  `(e_{0,-1}^T, e_{0,0}^T, e_{-1,0}^T)` given `(e_{0,1}^T, e_{1,0}^T) = (p, r)`.
- `useful_implic_pos`, `useful_implic_neg`: support-zero propagation lemmas.
-/

public section

namespace Papers.arxiv_2611_12525

open scoped BigOperators ENNReal


/-! ### 2. Kemperman Profile Formula, Transition Kernels, and Support Lemmas -/

private theorem posCodeWeight_eq_prod_preorder
    (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (t : OrderedTree (List PosChildVal)) :
    posCodeWeight ξ η hξ₁ hξm t = ((preorder t).map (nodeWeight ξ η hξ₁ hξm)).prod := by
  induction t using OrderedTree.ind with
  | node u cs ih =>
    rw [posCodeWeight_node, preorder_node, List.map_cons, List.prod_cons,
      List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
    congr 2; exact List.map_congr_left fun c hc ↦ ih c hc

private theorem codeEdgeProfile_eq_sum_preorder (t : OrderedTree (List PosChildVal)) :
    codeEdgeProfile t = ((preorder t).map nodeEdgeProfile).sum := by
  induction t using OrderedTree.ind with
  | node u cs ih =>
    rw [codeEdgeProfile_node, preorder_node, List.map_cons, List.sum_cons]
    have hflat : ((cs.map preorder).flatten.map nodeEdgeProfile).sum =
        (cs.map codeEdgeProfile).sum := by
      rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      congr 1; exact List.map_congr_left fun c hc ↦ (ih c hc).symm
    have hsum_cs : (cs.map codeEdgeProfile).sum =
        ((cs.map fun c ↦ (codeEdgeProfile c).1).sum,
         (cs.map fun c ↦ (codeEdgeProfile c).2.1).sum,
         (cs.map fun c ↦ (codeEdgeProfile c).2.2.1).sum,
         (cs.map fun c ↦ (codeEdgeProfile c).2.2.2).sum) := by
      clear ih hflat
      induction cs with
      | nil => simp; rfl
      | cons c cs ihc => simp [ihc]; rfl
    rw [hflat, hsum_cs]; dsimp only; simp_rw [List.map_map]; rfl

private theorem list_prod_ofFn_eq_fin_prod {α : Type*} [CommMonoid α] {n : ℕ}
    (f : Fin n → α) :
    (List.ofFn f).prod = ∏ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private theorem list_sum_ofFn_eq_fin_sum {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin n → α) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_ofFn]

/-- Joint distribution of `(e_{1,2}, e_{1,1}, e_{2,1}, n_0)` summed across `p ≥ 1` i.i.d.
positive tree excursions (`posExcLaw`), computed via `posTreeToCodeEquiv'` and Kemperman's
formula. -/
theorem iidPMF_posExcLaw_profile_prob (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) (a b c r : ℕ) :
    (iidPMF (posExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
        {x : Fin p → OrderedTree ℤ |
          (∑ i : Fin p, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
            (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r} =
      ((p : ℝ≥0∞) / (p + b + c : ℕ)) *
        (pmfConvPower (etaStarPMF ξ η) (p + b + c) (r, b, a) *
          pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) a c) := by
  classical
  let Q : (Fin p → OrderedTree ℤ) → ℝ≥0∞ := fun x ↦
    if (∑ i : Fin p, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
        (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r then 1 else 0
  have hlhs1 :
      (iidPMF (posExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
          {x : Fin p → OrderedTree ℤ |
            (∑ i : Fin p, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
              (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r} =
        ∑' x : Fin p → PosTree,
          (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1) * Q (fun i ↦ (x i).1) := by
    have hite :
        (∑' x : Fin p → OrderedTree ℤ,
          {x : Fin p → OrderedTree ℤ |
            (∑ i : Fin p, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
              (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r}.indicator
            (iidPMF (posExcLaw ξ η hξ₁ hξm) p) x) =
          ∑' x : Fin p → OrderedTree ℤ, iidPMF (posExcLaw ξ η hξ₁ hξm) p x * Q x := by
      refine tsum_congr fun x ↦ ?_
      dsimp only [Q]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
    rw [PMF.toOuterMeasure_apply, hite, ← tsum_iidPMF_subtype_posExcLaw ξ η hξ₁ hξm Q]
  let eCode : (Fin p → PosTree) ≃ (Fin p → ValidDegTree (List PosChildVal) posNodeDeg) :=
    Equiv.piCongrRight fun _ ↦ posTreeToCodeEquiv'
  have hlhs2 :
      (∑' x : Fin p → PosTree,
          (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1) * Q (fun i ↦ (x i).1)) =
        ∑' f : Fin p → ValidDegTree (List PosChildVal) posNodeDeg,
          if (∑ i : Fin p, codeEdgeProfile (f i).1) = (r, b, a, c) then
            ∏ i : Fin p, posCodeWeight ξ η hξ₁ hξm (f i).1 else 0 := by
    rw [← Equiv.tsum_eq eCode]
    refine tsum_congr fun x ↦ ?_
    have hprod : (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1) =
        ∏ i : Fin p, posCodeWeight ξ η hξ₁ hξm (eCode x i).1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [eCode, Equiv.piCongrRight_apply]
      change posExcLaw ξ η hξ₁ hξm (x i).1 =
        posCodeWeight ξ η hξ₁ hξm (posTreeToCodeEquiv' (x i)).1
      rw [posTreeToCodeEquiv'_apply]
      exact posExcLaw_eq_posCodeWeight ξ η hξ₁ hξm (x i)
    have hprof :
        ((∑ i : Fin p, (edgeCount 1 2 (x i).1, edgeCount 1 1 (x i).1, edgeCount 2 1 (x i).1)) =
            (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i).1) = r) ↔
          (∑ i : Fin p, codeEdgeProfile (eCode x i).1) = (r, b, a, c) := by
      have hsum : (∑ i : Fin p, codeEdgeProfile (eCode x i).1) =
          (∑ i : Fin p, zeroLabelCount (x i).1,
           ∑ i : Fin p, edgeCount 1 1 (x i).1,
           ∑ i : Fin p, edgeCount 1 2 (x i).1,
           ∑ i : Fin p, edgeCount 2 1 (x i).1) := by
        have hcomp : ∀ i : Fin p, codeEdgeProfile (eCode x i).1 =
            (zeroLabelCount (x i).1, edgeCount 1 1 (x i).1,
              edgeCount 1 2 (x i).1, edgeCount 2 1 (x i).1) := fun i ↦ by
          dsimp only [eCode, Equiv.piCongrRight_apply]
          change codeEdgeProfile (posTreeToCodeEquiv' (x i)).1 = _
          rw [posTreeToCodeEquiv'_apply]
          exact (posTree_profile_eq_codeEdgeProfile (x i)).symm
        simp_rw [hcomp, sum_prod4_eq]
      rw [hsum, sum_prod3_eq]
      constructor
      · rintro ⟨h3, hr⟩
        have ha' : (∑ i : Fin p, edgeCount 1 2 (x i).1) = a := congrArg (·.1) h3
        have hb' : (∑ i : Fin p, edgeCount 1 1 (x i).1) = b := congrArg (·.2.1) h3
        have hc' : (∑ i : Fin p, edgeCount 2 1 (x i).1) = c := congrArg (·.2.2) h3
        rw [hr, hb', ha', hc']
      · intro h4
        have hr' : (∑ i : Fin p, zeroLabelCount (x i).1) = r := congrArg (·.1) h4
        have hb' : (∑ i : Fin p, edgeCount 1 1 (x i).1) = b := congrArg (·.2.1) h4
        have ha' : (∑ i : Fin p, edgeCount 1 2 (x i).1) = a := congrArg (·.2.2.1) h4
        have hc' : (∑ i : Fin p, edgeCount 2 1 (x i).1) = c := congrArg (·.2.2.2) h4
        exact ⟨by rw [ha', hb', hc'], hr'⟩
    rw [hprod]; dsimp only [Q]
    by_cases hq1 : (∑ i : Fin p, (edgeCount 1 2 (x i).1, edgeCount 1 1 (x i).1,
        edgeCount 2 1 (x i).1)) = (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i).1) = r
    · have hq2 := hprof.mp hq1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hq2 h), mul_one]
    · have hq2 : ¬(∑ i : Fin p, codeEdgeProfile (eCode x i).1) = (r, b, a, c) :=
        fun h ↦ hq1 (hprof.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq2), mul_zero]
  let N := p + b + c
  have hN_pos : 1 ≤ N := by omega
  let P_f : (Fin p → ValidDegTree (List PosChildVal) posNodeDeg) → Prop :=
    fun f ↦ (∑ i : Fin p, codeEdgeProfile (f i).1) = (r, b, a, c)
  have hlen_of_P : ∀ f, P_f f → (∑ i : Fin p, numVertices (f i).1) = N := fun f hf ↦ by
    have hverts : ∀ i : Fin p,
        numVertices (f i).1 = 1 + (codeEdgeProfile (f i).1).2.1 + (codeEdgeProfile (f i).1).2.2.2 :=
      fun i ↦ numVertices_posCodeTree (f i).1 (f i).2
    simp_rw [hverts, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one]
    have hsum4 : (∑ i : Fin p, codeEdgeProfile (f i).1) = (r, b, a, c) := hf
    rw [sum_prod4_eq] at hsum4
    have hb' : (∑ i : Fin p, (codeEdgeProfile (f i).1).2.1) = b := congrArg (·.2.1) hsum4
    have hc' : (∑ i : Fin p, (codeEdgeProfile (f i).1).2.2.2) = c := congrArg (·.2.2.2) hsum4
    rw [hb', hc']
  let eFib :
      {f : Fin p → ValidDegTree (List PosChildVal) posNodeDeg // P_f f} ≃
        {x : Fin N → List PosChildVal //
          walkFirstHit posNodeDeg p N x ∧
            (∑ j : Fin N, nodeEdgeProfile (x j)) = (r, b, a, c)} :=
    let luk := forestLukEquiv (List PosChildVal) posNodeDeg hp (n := N)
    { toFun := fun ⟨f, hf⟩ ↦
        let y := luk ⟨f, hlen_of_P f hf⟩
        ⟨y.1, y.2, by
          have hpre := forestLukEquiv_toFun_preorder posNodeDeg hp ⟨f, hlen_of_P f hf⟩
          have hsum_y : (∑ j : Fin N, nodeEdgeProfile (y.1 j)) =
              ((List.ofFn fun i : Fin p ↦ preorder (f i).1).flatten.map nodeEdgeProfile).sum := by
            rw [← hpre, List.map_ofFn]; exact (list_sum_ofFn_eq_fin_sum _).symm
          rw [hsum_y, List.map_flatten, List.sum_flatten, List.map_map]
          have hsum_f : ((List.ofFn fun i : Fin p ↦ preorder (f i).1).map
                (List.sum ∘ List.map nodeEdgeProfile)).sum =
              ∑ i : Fin p, codeEdgeProfile (f i).1 := by
            rw [List.map_ofFn, list_sum_ofFn_eq_fin_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (codeEdgeProfile_eq_sum_preorder (f i).1).symm
          exact hsum_f.trans hf⟩
      invFun := fun ⟨x, hx1, hx2⟩ ↦
        let f := luk.symm ⟨x, hx1⟩
        ⟨f.1, by
          have hpre := forestLukEquiv_toFun_preorder posNodeDeg hp f
          have hfx : luk f = ⟨x, hx1⟩ := luk.apply_symm_apply ⟨x, hx1⟩
          rw [hfx] at hpre
          have hsum_f : (∑ i : Fin p, codeEdgeProfile (f.1 i).1) =
              ((List.ofFn fun i : Fin p ↦ preorder (f.1 i).1).flatten.map
                nodeEdgeProfile).sum := by
            rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn,
              list_sum_ofFn_eq_fin_sum]
            exact Finset.sum_congr rfl fun i _ ↦ codeEdgeProfile_eq_sum_preorder (f.1 i).1
          dsimp only [P_f]
          rw [hsum_f, ← hpre, List.map_ofFn, list_sum_ofFn_eq_fin_sum]; exact hx2⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (by
        dsimp only
        exact congrArg (fun z : {g : Fin p → ValidDegTree (List PosChildVal) posNodeDeg //
            (∑ i : Fin p, numVertices (g i).1) = N} ↦ z.1)
          (luk.left_inv ⟨f, hlen_of_P f hf⟩))
      right_inv := fun ⟨x, hx1, _⟩ ↦ Subtype.ext (by
        dsimp only
        exact congrArg
          (fun z : {y : Fin N → List PosChildVal // walkFirstHit posNodeDeg p N y} ↦ z.1)
          (luk.right_inv ⟨x, hx1⟩)) }
  have hlhs3 :
      (∑' f : Fin p → ValidDegTree (List PosChildVal) posNodeDeg,
          if P_f f then ∏ i : Fin p, posCodeWeight ξ η hξ₁ hξm (f i).1 else 0) =
        (iidPMF (nodeWeightPMF ξ η hξ₁ hξm) N).toOuterMeasure
          {x : Fin N → List PosChildVal |
            walkFirstHit posNodeDeg p N x ∧
              (∑ j : Fin N, nodeEdgeProfile (x j)) = (r, b, a, c)} := by
    have hts1 := tsum_subtype {f : Fin p → ValidDegTree (List PosChildVal) posNodeDeg | P_f f}
      (fun f ↦ ∏ i : Fin p, posCodeWeight ξ η hξ₁ hξm (f i).1)
    change (∑' f : {f : Fin p → ValidDegTree (List PosChildVal) posNodeDeg // P_f f}, _) =
        _ at hts1
    have hts2 := tsum_subtype
      {x : Fin N → List PosChildVal |
        walkFirstHit posNodeDeg p N x ∧ (∑ j : Fin N, nodeEdgeProfile (x j)) = (r, b, a, c)}
      (fun x ↦ iidPMF (nodeWeightPMF ξ η hξ₁ hξm) N x)
    change (∑' x : {x : Fin N → List PosChildVal // walkFirstHit posNodeDeg p N x ∧
        (∑ j : Fin N, nodeEdgeProfile (x j)) = (r, b, a, c)}, _) = _ at hts2
    have hite :
        (∑' f : Fin p → ValidDegTree (List PosChildVal) posNodeDeg,
          if P_f f then ∏ i : Fin p, posCodeWeight ξ η hξ₁ hξm (f i).1 else 0) =
          ∑' f : Fin p → ValidDegTree (List PosChildVal) posNodeDeg,
            {f | P_f f}.indicator
              (fun f ↦ ∏ i : Fin p, posCodeWeight ξ η hξ₁ hξm (f i).1) f :=
      tsum_congr fun f ↦ by simp [Set.indicator_apply]
    rw [hite, ← hts1, PMF.toOuterMeasure_apply]
    change _ = ∑' x : Fin N → List PosChildVal, Set.indicator _ _ x
    rw [← hts2, ← Equiv.tsum_eq eFib]
    refine tsum_congr fun ⟨f, hf⟩ ↦ ?_
    dsimp only [eFib, Equiv.coe_fn_mk]
    have hpre := forestLukEquiv_toFun_preorder posNodeDeg hp ⟨f, hlen_of_P f hf⟩
    rw [iidPMF_apply]
    have hprod_x :
        (∏ j : Fin N, nodeWeightPMF ξ η hξ₁ hξm
          ((forestLukEquiv (List PosChildVal) posNodeDeg hp ⟨f, hlen_of_P f hf⟩).1 j)) =
          ((List.ofFn fun i : Fin p ↦ preorder (f i).1).flatten.map
            (nodeWeight ξ η hξ₁ hξm)).prod := by
      simp_rw [nodeWeightPMF_apply]
      rw [← hpre, List.map_ofFn, list_prod_ofFn_eq_fin_prod]; rfl
    rw [hprod_x, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn,
      list_prod_ofFn_eq_fin_prod]
    exact Finset.prod_congr rfl fun i _ ↦ posCodeWeight_eq_prod_preorder ξ η hξ₁ hξm (f i).1
  have hkemp := kemperman_formula (nodeWeightPMF ξ η hξ₁ hξm) posNodeDeg nodeEdgeProfile
    hN_pos hp (r, b, a, c)
  have hwalk_eq :
      {x : Fin N → List PosChildVal |
        walkSum posNodeDeg x N = -(p : ℤ) ∧
          (∑ j : Fin N, nodeEdgeProfile (x j)) = (r, b, a, c)} =
        {x : Fin N → List PosChildVal |
          (∑ j : Fin N, nodeEdgeProfile (x j)) = (r, b, a, c)} := by
    ext x; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hx
    rw [walkSum_eq_sum]
    have hdeg : ∀ j : Fin N, (posNodeDeg (x j) : ℤ) =
        ((nodeEdgeProfile (x j)).2.1 : ℤ) + ((nodeEdgeProfile (x j)).2.2.2 : ℤ) := fun j ↦ by
      have hnat : posNodeDeg (x j) =
          (nodeEdgeProfile (x j)).2.1 + (nodeEdgeProfile (x j)).2.2.2 := by
        induction (x j) with
        | nil => simp [posNodeDeg_def, nodeEdgeProfile_def]
        | cons a u ih => cases a <;> simp [posNodeDeg_def, nodeEdgeProfile_def] at ih ⊢ <;> omega
      exact_mod_cast hnat
    have hsum4 := hx; rw [sum_prod4_eq] at hsum4
    have hb' : (∑ j : Fin N, ((nodeEdgeProfile (x j)).2.1 : ℤ)) = (b : ℤ) := by
      exact_mod_cast congrArg (·.2.1) hsum4
    have hc' : (∑ j : Fin N, ((nodeEdgeProfile (x j)).2.2.2 : ℤ)) = (c : ℤ) := by
      exact_mod_cast congrArg (·.2.2.2) hsum4
    have hsum_deg : (∑ j : Fin N, ((posNodeDeg (x j) : ℤ) - 1)) =
        ((∑ j : Fin N, ((nodeEdgeProfile (x j)).2.1 : ℤ)) +
         (∑ j : Fin N, ((nodeEdgeProfile (x j)).2.2.2 : ℤ))) - (N : ℤ) := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_neg_one]
      simp_rw [hdeg, Finset.sum_add_distrib]
    rw [hsum_deg, hb', hc']; dsimp only [N]; omega
  rw [hlhs1, hlhs2, hlhs3, hkemp, hwalk_eq, iidPMF_nodeWeightPMF_profile_prob]

private theorem pmfConvPower_etaStarPMF_flipEta
    (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (n a b c : ℕ) :
    pmfConvPower (etaStarPMF ξ (flipEta η)) n (a, b, c) =
      pmfConvPower (etaStarPMF ξ η) n (c, b, a) := by
  let swap3 : ℕ × ℕ × ℕ →+ ℕ × ℕ × ℕ :=
    { toFun := fun t ↦ (t.2.2, t.2.1, t.1)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have h1 : etaStarPMF ξ (flipEta η) = (etaStarPMF ξ η).map swap3 := by
    ext ⟨a', b', c'⟩
    rw [etaStarPMF_flipEta, PMF.map_apply, tsum_eq_single (c', b', a') (fun t ht ↦ by
      have hne : (a', b', c') ≠ swap3 t := fun h ↦ ht (by
        rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; rcases Prod.ext_iff.mp h2 with ⟨h21, h22⟩
        exact Prod.ext h22.symm (Prod.ext h21.symm h1.symm))
      simp [hne])]
    simp [swap3]
  have hpow : ∀ m : ℕ, pmfConvPower ((etaStarPMF ξ η).map swap3) m =
      (pmfConvPower (etaStarPMF ξ η) m).map swap3 := by
    intro m; induction m with
    | zero =>
      ext ⟨a', b', c'⟩
      simp only [pmfConvPower_zero, PMF.map_apply, PMF.pure_apply]
      rw [tsum_eq_single (0 : ℕ × ℕ × ℕ) (fun t ht ↦ by simp [ht])]
      have heq : ((a', b', c') = (0 : ℕ × ℕ × ℕ)) ↔ ((a', b', c') = swap3 0) := by
        simp [swap3, Prod.zero_eq_mk]
      split_ifs <;> simp_all [swap3]
    | succ m ih =>
      rw [pmfConvPower_succ, ih, pmfConvPower_succ, PMF.bind_map, PMF.map_bind]
      congr 1; funext t₁; dsimp only [Function.comp_def]
      rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [h1, hpow n, PMF.map_apply, tsum_eq_single (c, b, a) (fun t ht ↦ by
    have hne : (a, b, c) ≠ swap3 t := fun h ↦ ht (by
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩; rcases Prod.ext_iff.mp h2 with ⟨h21, h22⟩
      exact Prod.ext h22.symm (Prod.ext h21.symm h1.symm))
    simp [hne])]
  simp [swap3]

/-- Joint distribution of `(e_{-1,-2}, e_{-1,-1}, e_{-2,-1}, n_0)` summed across `p ≥ 1` i.i.d.
negative tree excursions (`negExcLaw`), obtained by sign symmetry from
`iidPMF_posExcLaw_profile_prob`. -/
theorem iidPMF_negExcLaw_profile_prob (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) (a b c r : ℕ) :
    (iidPMF (negExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
        {x : Fin p → OrderedTree ℤ |
          (∑ i : Fin p,
              (edgeCount (-1) (-2) (x i), edgeCount (-1) (-1) (x i),
                edgeCount (-2) (-1) (x i))) =
            (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r} =
      ((p : ℝ≥0∞) / (p + b + c : ℕ)) *
        (pmfConvPower (etaStarPMF ξ η) (p + b + c) (a, b, r) *
          pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c) := by
  classical
  let eNeg : (Fin p → OrderedTree ℤ) ≃ (Fin p → OrderedTree ℤ) :=
    { toFun := fun x i ↦ negateTree (x i)
      invFun := fun x i ↦ negateTree (x i)
      left_inv := fun x ↦ funext fun i ↦ negateTree_negateTree (x i)
      right_inv := fun x ↦ funext fun i ↦ negateTree_negateTree (x i) }
  have hid :
      (iidPMF (posExcLaw ξ (flipEta η) hξ₁ hξm) p).toOuterMeasure
          {x : Fin p → OrderedTree ℤ |
            (∑ i : Fin p, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
              (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r} =
        (iidPMF (negExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
          {x : Fin p → OrderedTree ℤ |
            (∑ i : Fin p,
                (edgeCount (-1) (-2) (x i), edgeCount (-1) (-1) (x i),
                  edgeCount (-2) (-1) (x i))) =
              (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r} := by
    rw [posExcLaw_flipEta]
    simp only [PMF.toOuterMeasure_apply]
    rw [← eNeg.tsum_eq]; refine tsum_congr fun x ↦ ?_
    dsimp only [eNeg, Equiv.coe_fn_mk]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hiid :
        iidPMF ((negExcLaw ξ η hξ₁ hξm).map negateTree) p (fun i ↦ negateTree (x i)) =
          iidPMF (negExcLaw ξ η hξ₁ hξm) p x := by
      simp only [iidPMF_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (x i) (fun τ hτ ↦ by
        by_cases h : negateTree (x i) = negateTree τ
        · exact absurd (by simpa [negateTree_negateTree] using congrArg negateTree h.symm) hτ
        · simp [h])]
      simp
    have hsum1 : (∑ i : Fin p,
          (edgeCount 1 2 (negateTree (x i)), edgeCount 1 1 (negateTree (x i)),
            edgeCount 2 1 (negateTree (x i)))) =
        ∑ i : Fin p, (edgeCount (-1) (-2) (x i), edgeCount (-1) (-1) (x i),
          edgeCount (-2) (-1) (x i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have e1 : edgeCount 1 2 (negateTree (x i)) = edgeCount (-1) (-2) (x i) := by
        rw [← edgeCount_negateTree (-1) (-2) (x i)]; norm_num
      have e2 : edgeCount 1 1 (negateTree (x i)) = edgeCount (-1) (-1) (x i) := by
        rw [← edgeCount_negateTree (-1) (-1) (x i)]; norm_num
      have e3 : edgeCount 2 1 (negateTree (x i)) = edgeCount (-2) (-1) (x i) := by
        rw [← edgeCount_negateTree (-2) (-1) (x i)]; norm_num
      rw [e1, e2, e3]
    have hsum2 : (∑ i : Fin p, zeroLabelCount (negateTree (x i))) =
        ∑ i : Fin p, zeroLabelCount (x i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa using zeroLabelCount_negateTree (x i)
    rw [hiid, hsum1, hsum2]
  rw [← hid, iidPMF_posExcLaw_profile_prob ξ (flipEta η) hξ₁ hξm hp a b c r,
    pmfConvPower_etaStarPMF_flipEta, nuPlusPMF_flipEta]

/-- **Theorem `\ref{FormKernel}` (part 1, `\eqref{FormKernelEq}`)**: explicit transition kernel of
the positive vertical profile chain `YPlus` under `bgwLaw ξ η hξ₁ hξm 0`. -/
theorem kernel_formula_pos (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {p q r : ℕ} (a b c : ℕ)
    (hpos : 0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)}) :
    0 < pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r ∧
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 (m + 1) = (a, b, c) ∧ YPlus t.1 m = (p, q, r)} /
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)} =
        if p = 0 then (if (a, b, c) = (0, 0, 0) then 1 else 0)
        else ((p : ℝ≥0∞) / (p + b + c : ℕ)) *
          pmfConvPower (etaStarPMF ξ η) (p + b + c) (r, b, a) *
          (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) a c /
            pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r) := by
  have hk := bgwLaw_YPlus_transition_kernel ξ η hξ₁ hξm hm a b c hpos
  refine ⟨hk.1, ?_⟩
  by_cases hp : p = 0
  · subst hp
    have hr0 : r = 0 := by
      by_contra hne
      have h0 : pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) 0 r = 0 := by
        simp [pmfConvPower_zero, PMF.pure_apply, hne]
      have hr_pos := hk.1
      simp [hne] at hr_pos
    subst hr0
    simp only [↓reduceIte]
    rw [hk.2]
    have h00 : pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) 0 0 = 1 := by simp
    rw [h00, div_one]
    have hmeas : (iidPMF (posExcLaw ξ η hξ₁ hξm) 0).toOuterMeasure
        {x : Fin 0 → OrderedTree ℤ |
          (∑ i : Fin 0, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
            (a, b, c) ∧ (∑ i : Fin 0, zeroLabelCount (x i)) = 0} =
        if (a, b, c) = (0, 0, 0) then 1 else 0 := by
      classical
      rw [PMF.toOuterMeasure_apply, tsum_eq_single default
        (fun x hx ↦ absurd (Subsingleton.elim x default) hx)]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty,
        and_true, Prod.zero_eq_mk]
      have h1 : iidPMF (posExcLaw ξ η hξ₁ hξm) 0 default = 1 := by simp [iidPMF_apply]
      rw [h1]; simp only [eq_comm (a := (0, 0, 0))]
    exact hmeas
  · have hp_ge : 1 ≤ p := Nat.pos_of_ne_zero hp
    simp only [hp, ↓reduceIte]
    rw [hk.2, iidPMF_posExcLaw_profile_prob ξ η hξ₁ hξm hp_ge a b c r]
    simp only [ENNReal.div_eq_inv_mul]; ring

/-- **Theorem `\ref{FormKernel}` (part 2, `\eqref{FormKernelEq2}`)**: explicit transition kernel of
the negative vertical profile chain `YMinus` under `bgwLaw ξ η hξ₁ hξm 0`. -/
theorem kernel_formula_neg (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {p q r : ℕ} (a b c : ℕ)
    (hpos : 0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = (p, q, r)}) :
    0 < pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) p r ∧
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YMinus t.1 (m + 1) = (a, b, c) ∧ YMinus t.1 m = (p, q, r)} /
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = (p, q, r)} =
        if p = 0 then (if (a, b, c) = (0, 0, 0) then 1 else 0)
        else ((p : ℝ≥0∞) / (p + b + c : ℕ)) *
          pmfConvPower (etaStarPMF ξ η) (p + b + c) (a, b, r) *
          (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c /
            pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) p r) := by
  have hk := bgwLaw_YMinus_transition_kernel ξ η hξ₁ hξm hm a b c hpos
  refine ⟨hk.1, ?_⟩
  by_cases hp : p = 0
  · subst hp
    have hr0 : r = 0 := by
      by_contra hne
      have h0 : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) 0 r = 0 := by
        simp [pmfConvPower_zero, PMF.pure_apply, hne]
      have hr_pos := hk.1
      simp [hne] at hr_pos
    subst hr0
    simp only [↓reduceIte]
    rw [hk.2]
    have h00 : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) 0 0 = 1 := by simp
    rw [h00, div_one]
    have hmeas : (iidPMF (negExcLaw ξ η hξ₁ hξm) 0).toOuterMeasure
        {x : Fin 0 → OrderedTree ℤ |
          (∑ i : Fin 0,
              (edgeCount (-1) (-2) (x i), edgeCount (-1) (-1) (x i),
                edgeCount (-2) (-1) (x i))) =
            (a, b, c) ∧ (∑ i : Fin 0, zeroLabelCount (x i)) = 0} =
        if (a, b, c) = (0, 0, 0) then 1 else 0 := by
      classical
      rw [PMF.toOuterMeasure_apply, tsum_eq_single default
        (fun x hx ↦ absurd (Subsingleton.elim x default) hx)]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty,
        and_true, Prod.zero_eq_mk]
      have h1 : iidPMF (negExcLaw ξ η hξ₁ hξm) 0 default = 1 := by simp [iidPMF_apply]
      rw [h1]; simp only [eq_comm (a := (0, 0, 0))]
    exact hmeas
  · have hp_ge : 1 ≤ p := Nat.pos_of_ne_zero hp
    simp only [hp, ↓reduceIte]
    rw [hk.2, iidPMF_negExcLaw_profile_prob ξ η hξ₁ hξm hp_ge a b c r]
    simp only [ENNReal.div_eq_inv_mul]; ring

/-- **Corollary `\ref{c}` (`\eqref{c}`)**: conditional law of `(e_{0,-1}^T, e_{0,0}^T, e_{-1,0}^T)`
given `(e_{0,1}^T, e_{1,0}^T) = (p, r)` under `bgwLaw ξ η hξ₁ hξm 0`. -/
theorem bgwLaw_rootLocal_cond_eq (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {p r : ℕ} (a b c : ℕ)
    (hpos : 0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r}) :
    0 < pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p ∧
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | (edgeCount 0 (-1) t.1, edgeCount 0 0 t.1, edgeCount (-1) 0 t.1) = (a, b, c) ∧
            edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} /
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} =
        (((r + 1 : ℕ) : ℝ≥0∞) / (c + b + r + 1 : ℕ)) *
          pmfConvPower (etaStarPMF ξ η) (c + b + r + 1) (a, b, p) *
          (pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c /
            pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p) := by
  classical
  let g : List (OrderedTree ℤ) → ℝ≥0∞ := fun l ↦
    if (l.map fun x ↦ (edgeCount (-1) (-2) x, edgeCount (-1) (-1) x, edgeCount (-2) (-1) x)).sum =
        (a, b, c) then 1 else 0
  have hg : ∀ l₁ l₂, l₁.Perm l₂ → g l₁ = g l₂ := fun l₁ l₂ hperm ↦ by
    dsimp only [g]
    have hsum : (l₁.map fun x ↦
          (edgeCount (-1) (-2) x, edgeCount (-1) (-1) x, edgeCount (-2) (-1) x)).sum =
        (l₂.map fun x ↦
          (edgeCount (-1) (-2) x, edgeCount (-1) (-1) x, edgeCount (-2) (-1) x)).sum := by
      have h1 : ∀ l : List (OrderedTree ℤ),
          (l.map fun x ↦
            (edgeCount (-1) (-2) x, edgeCount (-1) (-1) x, edgeCount (-2) (-1) x)).sum =
          ((l.map (edgeCount (-1) (-2))).sum, (l.map (edgeCount (-1) (-1))).sum,
           (l.map (edgeCount (-2) (-1))).sum) := fun l ↦ by
        induction l with
        | nil => simp; rfl
        | cons x xs ih => simp [ih]
      rw [h1 l₁, h1 l₂, (hperm.map _).sum_eq, (hperm.map _).sum_eq, (hperm.map _).sum_eq]
    rw [hsum]
  have hrt := bgwLaw_rootTransition_eq ξ η hξ₁ hξm g hg hpos
  refine ⟨hrt.1, ?_⟩
  have hnum_eq :
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | (edgeCount 0 (-1) t.1, edgeCount 0 0 t.1, edgeCount (-1) 0 t.1) = (a, b, c) ∧
            edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} =
        ∑' t : WellLabelledTree 0,
          if edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r then
            bgwLaw ξ η hξ₁ hξm 0 t *
              g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1) else 0 := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun t ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hpr : edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r
    · have hroot_sum :
          ((shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1).map fun x ↦
              (edgeCount (-1) (-2) x, edgeCount (-1) (-1) x, edgeCount (-2) (-1) x)).sum =
            (edgeCount 0 (-1) t.1, edgeCount 0 0 t.1, edgeCount (-1) 0 t.1) := by
        have h1 : ∀ l : List (OrderedTree ℤ),
            (l.map fun x ↦
              (edgeCount (-1) (-2) x, edgeCount (-1) (-1) x, edgeCount (-2) (-1) x)).sum =
            ((l.map (edgeCount (-1) (-2))).sum, (l.map (edgeCount (-1) (-1))).sum,
             (l.map (edgeCount (-2) (-1))).sum) := fun l ↦ by
          induction l with
          | nil => simp; rfl
          | cons x xs ih => simp [ih]
        rw [h1, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons]
        have ha' : edgeCount (-1) (-2) (shiftTree (-1) (truncateTree 1 t.1)) +
            ((negExcursions 1 t.1).map (edgeCount (-1) (-2))).sum = edgeCount 0 (-1) t.1 := by
          have hb := edgeCount_below_eq (m := 1) le_rfl (i := 0) (j := -1)
            (by omega) (by omega) t.2
          have hs := edgeCount_shiftTree (-1) 0 (-1) (truncateTree 1 t.1)
          norm_num at hb hs; linarith
        have hb' : edgeCount (-1) (-1) (shiftTree (-1) (truncateTree 1 t.1)) +
            ((negExcursions 1 t.1).map (edgeCount (-1) (-1))).sum = edgeCount 0 0 t.1 := by
          have hb := edgeCount_below_eq (m := 1) le_rfl (i := 0) (j := 0)
            (by omega) (by omega) t.2
          have hs := edgeCount_shiftTree (-1) 0 0 (truncateTree 1 t.1)
          norm_num at hb hs; linarith
        have hc' : edgeCount (-2) (-1) (shiftTree (-1) (truncateTree 1 t.1)) +
            ((negExcursions 1 t.1).map (edgeCount (-2) (-1))).sum = edgeCount (-1) 0 t.1 := by
          have hb := edgeCount_below_eq (m := 1) le_rfl (i := -1) (j := 0)
            (by omega) (by omega) t.2
          have hs := edgeCount_shiftTree (-1) (-1) 0 (truncateTree 1 t.1)
          norm_num at hb hs; linarith
        rw [ha', hb', hc']
      dsimp only [g]; rw [hroot_sum]
      by_cases habc : (edgeCount 0 (-1) t.1, edgeCount 0 0 t.1, edgeCount (-1) 0 t.1) = (a, b, c)
      · simp [hpr, habc]
      · simp [hpr, habc]
    · simp [hpr]
  have hrhs_num :
      (∑' z : {z : Fin (r + 1) → OrderedTree ℤ //
          (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p},
          iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z.1 * g (List.ofFn z.1)) =
        (iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1)).toOuterMeasure
          {z : Fin (r + 1) → OrderedTree ℤ |
            (∑ i : Fin (r + 1),
                (edgeCount (-1) (-2) (z i), edgeCount (-1) (-1) (z i),
                  edgeCount (-2) (-1) (z i))) =
              (a, b, c) ∧ (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p} := by
    have hts := tsum_subtype
      {z : Fin (r + 1) → OrderedTree ℤ | (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p}
      (fun z ↦ iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z * g (List.ofFn z))
    change (∑' z : {z : Fin (r + 1) → OrderedTree ℤ //
        (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p}, _) = _ at hts
    rw [hts, PMF.toOuterMeasure_apply]
    refine tsum_congr fun (z : Fin (r + 1) → OrderedTree ℤ) ↦ ?_
    dsimp only [g]
    have hsum_l : ((List.ofFn z).map fun x ↦
          (edgeCount (-1) (-2) x, edgeCount (-1) (-1) x, edgeCount (-2) (-1) x)).sum =
        ∑ i : Fin (r + 1),
          (edgeCount (-1) (-2) (z i), edgeCount (-1) (-1) (z i), edgeCount (-2) (-1) (z i)) := by
      rw [List.map_ofFn]; exact list_sum_ofFn_eq_fin_sum _
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; rw [hsum_l]; split_ifs <;> simp_all
  rw [hnum_eq, hrt.2, hrhs_num,
    iidPMF_negExcLaw_profile_prob ξ η hξ₁ hξm (Nat.succ_pos r) a b c p]
  have hlen : r + 1 + b + c = c + b + r + 1 := by omega
  rw [hlen]; simp only [ENNReal.div_eq_inv_mul]; ring

/-- **Lemma `\ref{UsefulImplic+}`**: if `f_p^{\nu_+}(r) = 0` with `p > 0`, then
`f_a^{\nu_+}(c) * f_{p+b+c}^{\eta_*}(r, b, a) = 0`. -/
theorem useful_implic_pos (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {p : ℕ} (hp : 0 < p) (a b c r : ℕ)
    (h0 : pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r = 0) :
    pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) a c *
      pmfConvPower (etaStarPMF ξ η) (p + b + c) (r, b, a) = 0 := by
  have hle :
      ((p : ℝ≥0∞) / (p + b + c : ℕ)) *
        (pmfConvPower (etaStarPMF ξ η) (p + b + c) (r, b, a) *
          pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) a c) ≤
        pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r := by
    rw [← iidPMF_posExcLaw_profile_prob ξ η hξ₁ hξm hp a b c r,
      pmfConvPower_nuPlusPMF_eq_iidPMF]
    exact (PMF.toOuterMeasure _).mono fun _ h ↦ h.2
  rw [h0, le_zero_iff, mul_eq_zero] at hle
  rcases hle with hdiv | hmul
  · exfalso
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hden : ((p + b + c : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact hp0 ((ENNReal.div_eq_zero_iff.mp hdiv).resolve_right hden)
  · rw [mul_comm]; exact hmul

/-- **Lemma `\ref{UsefulImplic-}`**: if `f_p^{\nu_-}(r) = 0` with `p > 0`, then
`f_a^{\nu_-}(c) * f_{p+b+c}^{\eta_*}(a, b, r) = 0`. -/
theorem useful_implic_neg (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {p : ℕ} (hp : 0 < p) (a b c r : ℕ)
    (h0 : pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) p r = 0) :
    pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) a c *
      pmfConvPower (etaStarPMF ξ η) (p + b + c) (a, b, r) = 0 := by
  have h0' : pmfConvPower (nuPlusPMF ξ (flipEta η) hξ₁ hξm) p r = 0 := by
    simpa [nuPlusPMF_flipEta] using h0
  have h := useful_implic_pos ξ (flipEta η) hξ₁ hξm hp a b c r h0'
  simpa [nuPlusPMF_flipEta, pmfConvPower_etaStarPMF_flipEta] using h

end Papers.arxiv_2611_12525
