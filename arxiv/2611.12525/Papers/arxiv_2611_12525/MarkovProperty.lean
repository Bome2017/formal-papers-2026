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

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Papers.arxiv_2611_12525.Defs
public import Papers.arxiv_2611_12525.TreeMeasure
public import Papers.arxiv_2611_12525.ExcursionForest
public import Papers.arxiv_2611_12525.TreeCounting
public import Papers.arxiv_2611_12525.ExcursionBijection
public import Papers.arxiv_2611_12525.LevelMFiber

/-!
# Markov Properties and Root Excursion Transition

This file formalizes Proposition `MP` (Section 3.3) and Proposition `lemmaRootTransition`
(Section 3.4) of `arXiv:2611.12525v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Support and level-`m` decompositions**: `YPlus t.1 m ∈ stateSpace`, `YMinus t.1 m ∈
   stateSpace`, and when `edgeCount ((m : ℤ) - 1) m t.1 = 0` (`m ≥ 1`), `t.1` has all labels
   `≤ m - 1` so `posExcursions m t.1 = []`, `negExcursions m t.1 = []`, and `truncateTree m t.1
   = t.1`.
2. **Conditional independence and Markov property** (`bgwLaw_YPlus_markov_indep`,
   `bgwLaw_YPlus_transition_kernel`, `bgwLaw_YMinus_markov_indep`,
   `bgwLaw_YMinus_transition_kernel`, `bgwLaw_YPlus_YMinus_cond_indep`):
   Under `bgwLaw ξ η hξ₁ hξm 0`, `(YPlus · k)_{k ≥ 1}` and `(YMinus · k)_{k ≥ 1}` are
   time-homogeneous Markov chains that are conditionally independent given `(YPlus · 1, YMinus
   · 1)`, with explicit i.i.d. excursion-sum transition kernels. Note that for `YMinus`, the
   positivity hypothesis is `Π₀(YMinus m = (p, q, r)) > 0` (see `Counterexamples.lean` for
   the parity obstruction to the literal `YPlus` support hypothesis in the source).
3. **Root excursion transition** (`bgwLaw_rootTransition_eq`): conditionally on
   `(e_{0,1}^T, e_{1,0}^T) = (p, r)`, the shifted root component `shiftTree (-1) (truncateTree 1
   t.1)` together with `negExcursions 1 t.1` has the law of `r + 1` i.i.d. negative excursions
   under `negExcLaw` conditioned on having total `zeroLabelCount` equal to `p`.
-/

public section

namespace Papers.arxiv_2611_12525

open scoped BigOperators ENNReal

/-! ### 1. Convolution power and i.i.d. outer measure -/

/-- The `n`-fold convolution power of `μ.map f` at `y` equals the `iidPMF μ n`-measure of the
event `∑ i, f (x i) = y`. -/
theorem pmfConvPower_map_eq_iidPMF {α β : Type*} [AddCommMonoid β]
    (μ : PMF α) (f : α → β) (n : ℕ) (y : β) :
    pmfConvPower (μ.map f) n y =
      (iidPMF μ n).toOuterMeasure {x : Fin n → α | (∑ i : Fin n, f (x i)) = y} := by
  classical
  rw [PMF.toOuterMeasure_apply]
  induction n generalizing y with
  | zero =>
    simp only [pmfConvPower_zero, PMF.pure_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      Finset.univ_eq_empty, Finset.sum_empty]
    have h0 : (tsum fun x : Fin 0 → α ↦ if 0 = y then iidPMF μ 0 x else 0) =
        if y = 0 then 1 else 0 := by
      by_cases hy : y = 0
      · subst hy
        simp only [↓reduceIte]
        rw [tsum_eq_single Fin.elim0 (fun x hx ↦ absurd (Subsingleton.elim x Fin.elim0) hx)]
        simp
      · simp only [Ne.symm hy, ↓reduceIte, hy]
        simp
    exact h0.symm
  | succ n ih =>
    rw [pmfConvPower_succ, PMF.bind_apply]
    have hsum :
        (∑' x : Fin (n + 1) → α,
            Set.indicator {x : Fin (n + 1) → α | (∑ i : Fin (n + 1), f (x i)) = y}
              (iidPMF μ (n + 1)) x) =
          ∑' a : α, ∑' x : Fin n → α,
            if f a + (∑ i : Fin n, f (x i)) = y then μ a * iidPMF μ n x else 0 := by
      let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun x ↦ (x 0, Fin.tail x)
          left_inv := fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl)
          right_inv := fun x ↦ funext (Fin.cases rfl fun _ ↦ rfl) }
      rw [← e.tsum_eq, tsum_prod']
      refine tsum_congr fun a ↦ tsum_congr fun x ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, e, Equiv.coe_fn_mk, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      rw [iidPMF_apply, Fin.prod_univ_succ, iidPMF_apply]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsum, tsum_comm]
    have hrhs :
        (∑' x : Fin n → α, ∑' a : α,
            if f a + (∑ i : Fin n, f (x i)) = y then μ a * iidPMF μ n x else 0) =
          ∑' s : β, (∑' x : Fin n → α,
              if (∑ i : Fin n, f (x i)) = s then iidPMF μ n x else 0) *
            ∑' a : α, if s + f a = y then μ a else 0 := by
      have hsplit : ∀ x : Fin n → α,
          (∑' a : α, if f a + (∑ i : Fin n, f (x i)) = y then μ a * iidPMF μ n x else 0) =
            iidPMF μ n x * ∑' a : α, if (∑ i : Fin n, f (x i)) + f a = y then μ a else 0 := by
        intro x
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun a ↦ ?_
        rw [add_comm (f a)]
        split_ifs <;> simp [mul_comm]
      simp_rw [hsplit]
      have hfib :
          (∑' x : Fin n → α,
              iidPMF μ n x * ∑' a : α, if (∑ i : Fin n, f (x i)) + f a = y then μ a else 0) =
            ∑' s : β, ∑' x : Fin n → α,
              if (∑ i : Fin n, f (x i)) = s then
                iidPMF μ n x * ∑' a : α, if s + f a = y then μ a else 0
              else 0 := by
        let g : (Σ s : β, {x : Fin n → α // (∑ i : Fin n, f (x i)) = s}) ≃ (Fin n → α) :=
          { toFun := fun p ↦ p.2.1
            invFun := fun x ↦ ⟨∑ i : Fin n, f (x i), x, rfl⟩
            left_inv := fun ⟨s, x, hx⟩ ↦ by subst hx; rfl
            right_inv := fun _ ↦ rfl }
        rw [← g.tsum_eq, tsum_sigma']
        refine tsum_congr fun s ↦ ?_
        have hsub := tsum_subtype {x : Fin n → α | (∑ i : Fin n, f (x i)) = s}
          (fun x ↦ iidPMF μ n x * ∑' a : α, if s + f a = y then μ a else 0)
        change (∑' x : {x : Fin n → α // (∑ i : Fin n, f (x i)) = s},
            iidPMF μ n x.1 * ∑' a : α, if (∑ i : Fin n, f (x.1 i)) + f a = y then μ a else 0) = _
        have hcon :
            (∑' x : {x : Fin n → α // (∑ i : Fin n, f (x i)) = s},
                iidPMF μ n x.1 *
                  ∑' a : α, if (∑ i : Fin n, f (x.1 i)) + f a = y then μ a else 0) =
              ∑' x : {x : Fin n → α // (∑ i : Fin n, f (x i)) = s},
                iidPMF μ n x.1 * ∑' a : α, if s + f a = y then μ a else 0 :=
          tsum_congr fun ⟨x, hx⟩ ↦ by rw [hx]
        rw [hcon]
        convert hsub using 1
        refine tsum_congr fun x ↦ ?_
        simp [Set.indicator]
      rw [hfib]
      refine tsum_congr fun s ↦ ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun x ↦ ?_
      split_ifs <;> simp
    rw [hrhs]
    refine tsum_congr fun s ↦ ?_
    rw [ih s]
    congr 1
    · rw [PMF.map_comp, PMF.map_apply]
      refine tsum_congr fun a ↦ ?_
      simp [eq_comm]

theorem pmfConvPower_nuPlusPMF_eq_iidPMF (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (p r : ℕ) :
    pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r =
      (iidPMF (posExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
        {x : Fin p → OrderedTree ℤ | (∑ i : Fin p, zeroLabelCount (x i)) = r} := by
  have hpmf : nuPlusPMF ξ η hξ₁ hξm = (posExcLaw ξ η hξ₁ hξm).map zeroLabelCount := by
    ext k; rw [nuPlusPMF_apply, PMF.map_apply]
    refine tsum_congr fun τ ↦ ?_
    simp
  rw [hpmf]
  exact pmfConvPower_map_eq_iidPMF (posExcLaw ξ η hξ₁ hξm) zeroLabelCount p r

theorem pmfConvPower_nuMinusPMF_eq_iidPMF (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (p r : ℕ) :
    pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) p r =
      (iidPMF (negExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
        {x : Fin p → OrderedTree ℤ | (∑ i : Fin p, zeroLabelCount (x i)) = r} := by
  have hpmf : nuMinusPMF ξ η hξ₁ hξm = (negExcLaw ξ η hξ₁ hξm).map zeroLabelCount := by
    ext k; rw [nuMinusPMF_apply, PMF.map_apply]
    refine tsum_congr fun τ ↦ ?_
    simp
  rw [hpmf]
  exact pmfConvPower_map_eq_iidPMF (negExcLaw ξ η hξ₁ hξm) zeroLabelCount p r

private theorem tsum_iidPMF_subtype_posExcLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {p : ℕ} (f : (Fin p → OrderedTree ℤ) → ℝ≥0∞) :
    (∑' x : Fin p → PosTree, (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1) *
        f (fun i ↦ (x i).1)) =
      ∑' x : Fin p → OrderedTree ℤ,
        iidPMF (posExcLaw ξ η hξ₁ hξm) p x * f x := by
  classical
  let P : (Fin p → OrderedTree ℤ) → Prop := fun x ↦ ∀ i : Fin p, IsPosExcursion (x i)
  let e : (Fin p → PosTree) ≃ {x : Fin p → OrderedTree ℤ // P x} :=
    { toFun := fun x ↦ ⟨fun i ↦ (x i).1, fun i ↦ (x i).2⟩
      invFun := fun y i ↦ ⟨y.1 i, y.2 i⟩
      left_inv := fun x ↦ funext fun _ ↦ Subtype.ext rfl
      right_inv := fun y ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [← Equiv.tsum_eq e.symm]
  have hsub := tsum_subtype {x : Fin p → OrderedTree ℤ | P x}
    (fun x ↦ iidPMF (posExcLaw ξ η hξ₁ hξm) p x * f x)
  have heq :
      (∑' y : {x : Fin p → OrderedTree ℤ // P x},
          (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm ((e.symm y i).1)) *
            f (fun i ↦ (e.symm y i).1)) =
        ∑' y : {x : Fin p → OrderedTree ℤ // P x},
          iidPMF (posExcLaw ξ η hξ₁ hξm) p y.1 * f y.1 := by
    refine tsum_congr fun ⟨y, _⟩ ↦ ?_
    simp only [e, iidPMF_apply]
    rfl
  rw [heq]
  change (∑' y : {x : Fin p → OrderedTree ℤ // x ∈ {x : Fin p → OrderedTree ℤ | P x}},
    iidPMF (posExcLaw ξ η hξ₁ hξm) p y.1 * f y.1) = _
  rw [hsub]
  refine tsum_congr fun x ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hp : P x
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]
    symm
    have hzero : iidPMF (posExcLaw ξ η hξ₁ hξm) p x = 0 := by
      rw [iidPMF_apply]
      have hp' : ¬ ∀ i : Fin p, IsPosExcursion (x i) := hp
      push Not at hp'
      obtain ⟨i, hi⟩ := hp'
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_contra hne
      exact hi (mem_support_posExcLaw ξ η hξ₁ hξm (by rw [PMF.mem_support_iff]; exact hne))
    simp [hzero]

theorem iidPMF_posExcLaw_sum_zeroLabelCount (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (p r : ℕ) :
    (∑' x : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r},
        ∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1 i).1) =
      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r := by
  classical
  rw [pmfConvPower_nuPlusPMF_eq_iidPMF, PMF.toOuterMeasure_apply]
  have h1 :
      (∑' x : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r},
          ∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1 i).1) =
        ∑' x : Fin p → PosTree,
          (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1) *
            if (∑ i : Fin p, zeroLabelCount (x i).1) = r then 1 else 0 := by
    have hsub := tsum_subtype
      {x : Fin p → PosTree | (∑ i : Fin p, zeroLabelCount (x i).1) = r}
      (fun x ↦ ∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1)
    change (∑' x : ↑{x : Fin p → PosTree | (∑ i : Fin p, zeroLabelCount (x i).1) = r},
        ∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1 i).1) = _
    rw [hsub]
    refine tsum_congr fun x ↦ ?_
    simp [Set.indicator]
  rw [h1, tsum_iidPMF_subtype_posExcLaw ξ η hξ₁ hξm
    (fun x ↦ if (∑ i : Fin p, zeroLabelCount (x i)) = r then 1 else 0)]
  refine tsum_congr fun x ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp

/-! ### 2. Level-`m` geometry and empty-excursion support -/

private theorem allLabels_le_of_edgeCount_eq_zero_aux (m : ℕ) :
    ∀ t : OrderedTree ℤ, t.label ≤ (m : ℤ) - 1 → IsWellIncrement t →
      edgeCount ((m : ℤ) - 1) (m : ℤ) t = 0 → AllLabels (· ≤ (m : ℤ) - 1) t := by
  intro t
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro hl hinc hedge
    rw [OrderedTree.label_node] at hl
    rw [isWellIncrement_node_iff] at hinc
    rw [edgeCount_node] at hedge
    have hcs0 : (cs.map (edgeCount ((m : ℤ) - 1) (m : ℤ))).sum = 0 := by omega
    have hcp0 : cs.countP (fun c ↦ decide (l = (m : ℤ) - 1 ∧ c.label = (m : ℤ))) = 0 := by
      omega
    rw [allLabels_node_iff]
    refine ⟨hl, fun c hc ↦ ?_⟩
    have hcmem : edgeCount ((m : ℤ) - 1) (m : ℤ) c = 0 :=
      Nat.eq_zero_of_le_zero ((List.le_sum_of_mem (List.mem_map_of_mem hc)).trans hcs0.le)
    have hcl : c.label ≤ (m : ℤ) - 1 := by
      have hstep := (hinc c hc).1
      rcases hstep with h | h | h
      · omega
      · omega
      · by_contra hgt
        have hlm : l = (m : ℤ) - 1 ∧ c.label = (m : ℤ) := ⟨by omega, by omega⟩
        have hpos : 0 < cs.countP (fun d ↦ decide (l = (m : ℤ) - 1 ∧ d.label = (m : ℤ))) :=
          List.countP_pos_iff.mpr ⟨c, hc, by simp [hlm]⟩
        omega
    exact ih c hc hcl (hinc c hc).2 hcmem

theorem allLabels_le_of_edgeCount_eq_zero {m : ℕ} (hm : 1 ≤ m) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) (hedge : edgeCount ((m : ℤ) - 1) (m : ℤ) t = 0) :
    AllLabels (· ≤ (m : ℤ) - 1) t := by
  rw [isWellLabelled_iff] at ht
  exact allLabels_le_of_edgeCount_eq_zero_aux m t (by rw [ht.1]; omega) ht.2 hedge

private theorem edgeCount_zero_of_allLabels_le {m : ℕ} (_hm : 1 ≤ m) {t : OrderedTree ℤ}
    (hall : AllLabels (· ≤ (m : ℤ) - 1) t) :
    edgeCount (m : ℤ) ((m : ℤ) - 1) t = 0 ∧
      truncateTree (m : ℤ) t = t ∧ posExcursions m t = [] ∧ negExcursions m t = [] := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at hall
    have hcs := fun c hc ↦ ih c hc (hall.2 c hc)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [edgeCount_node]
      have h1 : cs.countP (fun c ↦ decide (l = (m : ℤ) ∧ c.label = (m : ℤ) - 1)) = 0 :=
        List.countP_eq_zero.mpr fun c hc ↦ by simp [show l ≠ (m : ℤ) by omega]
      have h2 : (cs.map (edgeCount (m : ℤ) ((m : ℤ) - 1))).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact (hcs c hc).1
      omega
    · rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.getElem_map]
      exact (hcs cs[i] (List.getElem_mem _)).2.1
    · rw [posExcursions_node, List.flatten_eq_nil_iff]
      intro xs hxs
      rcases List.mem_map.mp hxs with ⟨c, hc, rfl⟩
      have hcl : c.label ≤ (m : ℤ) - 1 := by
        cases c with | node cl ccs =>
          rw [OrderedTree.label_node]
          exact ((allLabels_node_iff _ _ _).mp (hall.2 (.node cl ccs) hc)).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (by omega)), List.nil_append]
      exact (hcs c hc).2.2.1
    · rw [negExcursions_node, List.flatten_eq_nil_iff]
      intro xs hxs
      rcases List.mem_map.mp hxs with ⟨c, hc, rfl⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by omega)), List.nil_append]
      exact (hcs c hc).2.2.2

theorem YPlus_mem_stateSpace {m : ℕ} (hm : 1 ≤ m) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) : YPlus t m ∈ stateSpace := by
  rw [mem_stateSpace_iff, YPlus_def]
  intro hp
  exact (edgeCount_zero_of_allLabels_le hm (allLabels_le_of_edgeCount_eq_zero hm ht hp)).1

theorem YMinus_mem_stateSpace {m : ℕ} (hm : 1 ≤ m) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) : YMinus t m ∈ stateSpace := by
  have hneg := YPlus_mem_stateSpace hm ((isWellLabelled_negateTree_iff 0 t).mpr ht)
  simpa [YPlus_negateTree] using hneg

private theorem firstHitCount_pos_of_edgeCount_pos_aux (m : ℕ) :
    ∀ t : OrderedTree ℤ, t.label ≤ (m : ℤ) - 1 → IsWellIncrement t →
      1 ≤ edgeCount ((m : ℤ) - 1) (m : ℤ) t → 1 ≤ firstHitCount (m : ℤ) t := by
  intro t
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro hl hinc hpos
    rw [OrderedTree.label_node] at hl
    rw [isWellIncrement_node_iff] at hinc
    rw [firstHitCount_node, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rw [edgeCount_node] at hpos
    have hcs : ∃ c ∈ cs, 1 ≤ edgeCount ((m : ℤ) - 1) (m : ℤ) c ∨
        (l = (m : ℤ) - 1 ∧ c.label = (m : ℤ)) := by
      by_contra hno
      push Not at hno
      have hcp0 : cs.countP (fun c ↦ decide (l = (m : ℤ) - 1 ∧ c.label = (m : ℤ))) = 0 :=
        List.countP_eq_zero.mpr fun c hc ↦ by
          simpa using (hno c hc).2
      have hsum0 : (cs.map (edgeCount ((m : ℤ) - 1) (m : ℤ))).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          have := (hno c hc).1; omega
      omega
    rcases hcs with ⟨c, hc, h1 | ⟨_, h2⟩⟩
    · by_cases hcm : c.label = (m : ℤ)
      · have h1c : 1 ≤ firstHitCount (m : ℤ) c := by
          cases c with | node cl ccs =>
            rw [OrderedTree.label_node] at hcm; rw [firstHitCount_node, hcm]; simp
        exact h1c.trans (List.le_sum_of_mem (List.mem_map_of_mem hc))
      · have hcl : c.label ≤ (m : ℤ) - 1 := by
          rcases (hinc c hc).1 with h | h | h <;> omega
        exact (ih c hc hcl (hinc c hc).2 h1).trans (List.le_sum_of_mem (List.mem_map_of_mem hc))
    · have h1c : 1 ≤ firstHitCount (m : ℤ) c := by
        cases c with | node cl ccs =>
          rw [OrderedTree.label_node] at h2; rw [firstHitCount_node, h2]; simp
      exact h1c.trans (List.le_sum_of_mem (List.mem_map_of_mem hc))

theorem one_le_firstHitCount_of_edgeCount_pos {m : ℕ} (_hm : 1 ≤ m) {t : OrderedTree ℤ}
    (ht : IsWellLabelled 0 t) (hpos : 1 ≤ edgeCount ((m : ℤ) - 1) (m : ℤ) t) :
    1 ≤ vertexLabelCount (m : ℤ) (truncateTree (m : ℤ) t) := by
  rw [← firstHitCount_eq_vertexLabelCount_truncateTree]
  rw [isWellLabelled_iff] at ht
  exact firstHitCount_pos_of_edgeCount_pos_aux m t (by rw [ht.1]; omega) ht.2 hpos

/-! ### 3. Level-`m` fiber factorization for `YPlus` -/

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≤ 1 :=
  (μ.toOuterMeasure.mono (Set.subset_univ S)).trans_eq
    (by change μ.toOuterMeasure Set.univ = 1; rw [PMF.toOuterMeasure_apply]; simp)

private theorem allLabels_truncateTree_le (l₀ : ℤ) :
    ∀ t : OrderedTree ℤ, t.label ≤ l₀ → IsWellIncrement t →
      AllLabels (· ≤ l₀) (truncateTree l₀ t) := by
  intro t
  induction t using OrderedTree.ind with
  | node l cs ih =>
    intro hl hinc
    rw [OrderedTree.label_node] at hl
    rw [isWellIncrement_node_iff] at hinc
    rw [truncateTree_node]
    split_ifs with hl0
    · rw [allLabels_node_iff]; exact ⟨by omega, fun _ h ↦ by simp at h⟩
    · rw [allLabels_node_iff]
      refine ⟨hl, fun _ hmem ↦ ?_⟩
      rcases List.mem_map.mp hmem with ⟨c, hc, rfl⟩
      have hcl : c.label ≤ l₀ := by rcases (hinc c hc).1 with h | h | h <;> omega
      exact ih c hc hcl (hinc c hc).2

/-- For `1 ≤ m`, `truncateTree (m : ℤ) t.1` is a valid `TruncTree m`. -/
def mkTruncTree {m : ℕ} (_hm : 1 ≤ m) (t : WellLabelledTree 0) : TruncTree m :=
  ⟨truncateTree (m : ℤ) t.1, by
    rw [isTruncatedAt_def]
    have hwl := (isWellLabelled_iff 0 t.1).mp t.2
    exact ⟨(isWellLabelled_iff 0 _).mpr
        ⟨by rw [truncateTree_label]; exact hwl.1, isWellIncrement_truncateTree _ hwl.2⟩,
      allLabels_truncateTree_le (m : ℤ) t.1 (by rw [hwl.1]; omega) hwl.2,
      leavesAtLabel_truncateTree _ _⟩⟩

@[simp]
theorem mkTruncTree_val {m : ℕ} (hm : 1 ≤ m) (t : WellLabelledTree 0) :
    (mkTruncTree hm t).1 = truncateTree (m : ℤ) t.1 := by rw [mkTruncTree]

private theorem sum_map_perm {α β : Type*} [AddCommMonoid β] (f : α → β) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (l₁.map f).sum = (l₂.map f).sum :=
  (hp.map f).sum_eq

private theorem YPlus_eq_of_levelM {m : ℕ} (hm : 1 ≤ m) (t : WellLabelledTree 0) :
    YPlus t.1 m =
      ((posExcursions m t.1).length,
       edgeCount ((m : ℤ) - 1) ((m : ℤ) - 1) (truncateTree (m : ℤ) t.1) +
         ((negExcursions m t.1).map (edgeCount (-1) (-1))).sum,
       (negExcursions m t.1).length) := by
  rw [YPlus_def, length_posExcursions, length_negExcursions]
  congr 1; congr 1
  simpa using edgeCount_below_eq hm (i := (m : ℤ) - 1) (j := (m : ℤ) - 1)
    le_rfl le_rfl t.2

/-- A tree functional `g : WellLabelledTree 0 → ℝ≥0∞` depends only on the `m`-past
`(truncateTree m t.1, negExcursions m t.1)` up to permutation of `negExcursions m t.1`. -/
def DependsOnPast (m : ℕ) (hm : 1 ≤ m) (g : WellLabelledTree 0 → ℝ≥0∞) : Prop :=
  ∃ F : TruncTree m → List (OrderedTree ℤ) → ℝ≥0∞,
    (∀ t₀ l₁ l₂, l₁.Perm l₂ → F t₀ l₁ = F t₀ l₂) ∧
    ∀ t : WellLabelledTree 0, g t = F (mkTruncTree hm t) (negExcursions m t.1)

/-- A tree functional `g : WellLabelledTree 0 → ℝ≥0∞` depends only on the `m`-future
`posExcursions m t.1` up to permutation. -/
def DependsOnFuture (m : ℕ) (g : WellLabelledTree 0 → ℝ≥0∞) : Prop :=
  ∃ G : List (OrderedTree ℤ) → ℝ≥0∞,
    (∀ l₁ l₂, l₁.Perm l₂ → G l₁ = G l₂) ∧
    ∀ t : WellLabelledTree 0, g t = G (posExcursions m t.1)

theorem dependsOnPast_YPlus_lt {m : ℕ} (hm : 1 ≤ m) (P : (ℕ → ℕ × ℕ × ℕ) → Prop)
    [DecidablePred fun t : WellLabelledTree 0 ↦
      P (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0))] :
    DependsOnPast m hm (fun t ↦
      if P (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) then 1 else 0) := by
  classical
  let fPast (t₀ : TruncTree m) (negs : List (OrderedTree ℤ)) (k : ℕ) : ℕ × ℕ × ℕ :=
    if k + 1 < m then
      (edgeCount ((k : ℤ)) (k + 1) t₀.1 +
         (negs.map (edgeCount ((k : ℤ) - m) ((k : ℤ) + 1 - m))).sum,
       edgeCount ((k : ℤ)) (k : ℤ) t₀.1 +
         (negs.map (edgeCount ((k : ℤ) - m) ((k : ℤ) - m))).sum,
       edgeCount ((k : ℤ) + 1) (k : ℤ) t₀.1 +
         (negs.map (edgeCount ((k : ℤ) + 1 - m) ((k : ℤ) - m))).sum)
    else (0, 0, 0)
  refine ⟨fun t₀ negs ↦ if P (fPast t₀ negs) then 1 else 0, ?_, ?_⟩
  · intro t₀ l₁ l₂ hp
    have heq : fPast t₀ l₁ = fPast t₀ l₂ := by
      funext k; dsimp only [fPast]; split_ifs with hk
      · rw [sum_map_perm _ hp, sum_map_perm _ hp, sum_map_perm _ hp]
      · rfl
    dsimp only; rw [heq]
  · intro t
    have heq : (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) =
        fPast (mkTruncTree hm t) (negExcursions m t.1) := by
      funext k; dsimp only [fPast]; split_ifs with hk
      · rw [YPlus_def, mkTruncTree_val]
        have h1 := edgeCount_below_eq hm (i := (k : ℤ)) (j := (k : ℤ) + 1)
          (by omega) (by omega) t.2
        have h2 := edgeCount_below_eq hm (i := (k : ℤ)) (j := (k : ℤ))
          (by omega) (by omega) t.2
        have h3 := edgeCount_below_eq hm (i := (k : ℤ) + 1) (j := (k : ℤ))
          (by omega) (by omega) t.2
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rw [h1, h2, h3]
      · rfl
    dsimp only; simp only [heq]

theorem dependsOnPast_YMinus {m : ℕ} (hm : 1 ≤ m) (P : (ℕ → ℕ × ℕ × ℕ) → Prop)
    [DecidablePred fun t : WellLabelledTree 0 ↦ P (fun k ↦ YMinus t.1 (k + 1))] :
    DependsOnPast m hm (fun t ↦ if P (fun k ↦ YMinus t.1 (k + 1)) then 1 else 0) := by
  classical
  let fNeg (t₀ : TruncTree m) (negs : List (OrderedTree ℤ)) (k : ℕ) : ℕ × ℕ × ℕ :=
    (edgeCount (-(k : ℤ)) (-(k : ℤ) - 1) t₀.1 +
       (negs.map (edgeCount (-(k : ℤ) - m) (-(k : ℤ) - 1 - m))).sum,
     edgeCount (-(k : ℤ)) (-(k : ℤ)) t₀.1 +
       (negs.map (edgeCount (-(k : ℤ) - m) (-(k : ℤ) - m))).sum,
     edgeCount (-(k : ℤ) - 1) (-(k : ℤ)) t₀.1 +
       (negs.map (edgeCount (-(k : ℤ) - 1 - m) (-(k : ℤ) - m))).sum)
  refine ⟨fun t₀ negs ↦ if P (fNeg t₀ negs) then 1 else 0, ?_, ?_⟩
  · intro t₀ l₁ l₂ hp
    have heq : fNeg t₀ l₁ = fNeg t₀ l₂ := by
      funext k; dsimp only [fNeg]
      rw [sum_map_perm _ hp, sum_map_perm _ hp, sum_map_perm _ hp]
    dsimp only; rw [heq]
  · intro t
    have heq : (fun k ↦ YMinus t.1 (k + 1)) =
        fNeg (mkTruncTree hm t) (negExcursions m t.1) := by
      funext k; dsimp only [fNeg]; rw [YMinus_def, mkTruncTree_val]
      have h1 := edgeCount_below_eq hm (i := -(k : ℤ)) (j := -(k : ℤ) - 1)
        (by omega) (by omega) t.2
      have h2 := edgeCount_below_eq hm (i := -(k : ℤ)) (j := -(k : ℤ))
        (by omega) (by omega) t.2
      have h3 := edgeCount_below_eq hm (i := -(k : ℤ) - 1) (j := -(k : ℤ))
        (by omega) (by omega) t.2
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring,
        show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring]
      rw [h1, h2, h3]
    dsimp only; simp only [heq]

theorem dependsOnFuture_YPlus_gt {m : ℕ} (hm : 1 ≤ m) (P : (ℕ → ℕ × ℕ × ℕ) → Prop)
    [DecidablePred fun t : WellLabelledTree 0 ↦ P (fun k ↦ YPlus t.1 (m + 1 + k))] :
    DependsOnFuture m (fun t ↦ if P (fun k ↦ YPlus t.1 (m + 1 + k)) then 1 else 0) := by
  classical
  let fFut (poss : List (OrderedTree ℤ)) (k : ℕ) : ℕ × ℕ × ℕ :=
    ((poss.map (fun τ ↦ edgeCount ((k : ℤ) + 1) ((k : ℤ) + 2) τ)).sum,
     (poss.map (fun τ ↦ edgeCount ((k : ℤ) + 1) ((k : ℤ) + 1) τ)).sum,
     (poss.map (fun τ ↦ edgeCount ((k : ℤ) + 2) ((k : ℤ) + 1) τ)).sum)
  refine ⟨fun poss ↦ if P (fFut poss) then 1 else 0, ?_, ?_⟩
  · intro l₁ l₂ hp
    have heq : fFut l₁ = fFut l₂ := by
      funext k; dsimp only [fFut]
      rw [sum_map_perm _ hp, sum_map_perm _ hp, sum_map_perm _ hp]
    dsimp only; rw [heq]
  · intro t
    have heq : (fun k ↦ YPlus t.1 (m + 1 + k)) = fFut (posExcursions m t.1) := by
      funext k; dsimp only [fFut]; rw [YPlus_def]
      have h1 := edgeCount_above_eq hm (i := ((m + 1 + k : ℕ) : ℤ) - 1)
        (j := ((m + 1 + k : ℕ) : ℤ)) (by omega) (by omega) t.2
      have h2 := edgeCount_above_eq hm (i := ((m + 1 + k : ℕ) : ℤ) - 1)
        (j := ((m + 1 + k : ℕ) : ℤ) - 1) (by omega) (by omega) t.2
      have h3 := edgeCount_above_eq hm (i := ((m + 1 + k : ℕ) : ℤ))
        (j := ((m + 1 + k : ℕ) : ℤ) - 1) (by omega) (by omega) t.2
      rw [show ((m + 1 + k : ℕ) : ℤ) - 1 - ((m : ℤ) - 1) = (k : ℤ) + 1 by push_cast; ring]
        at h1 h2 h3
      rw [show ((m + 1 + k : ℕ) : ℤ) - ((m : ℤ) - 1) = (k : ℤ) + 2 by push_cast; ring]
        at h1 h3
      rw [h1, h2, h3]
    dsimp only; simp only [heq]

theorem dependsOnPast_mul {m : ℕ} (hm : 1 ≤ m) {g₁ g₂ : WellLabelledTree 0 → ℝ≥0∞}
    (h₁ : DependsOnPast m hm g₁) (h₂ : DependsOnPast m hm g₂) :
    DependsOnPast m hm (fun t ↦ g₁ t * g₂ t) := by
  rcases h₁ with ⟨F₁, hperm₁, heq₁⟩
  rcases h₂ with ⟨F₂, hperm₂, heq₂⟩
  refine ⟨fun t₀ negs ↦ F₁ t₀ negs * F₂ t₀ negs,
    fun t₀ l₁ l₂ hp ↦ by dsimp only; rw [hperm₁ t₀ l₁ l₂ hp, hperm₂ t₀ l₁ l₂ hp],
    fun t ↦ by dsimp only; rw [heq₁ t, heq₂ t]⟩

theorem dependsOnFuture_mul {m : ℕ} {g₁ g₂ : WellLabelledTree 0 → ℝ≥0∞}
    (h₁ : DependsOnFuture m g₁) (h₂ : DependsOnFuture m g₂) :
    DependsOnFuture m (fun t ↦ g₁ t * g₂ t) := by
  rcases h₁ with ⟨G₁, hperm₁, heq₁⟩
  rcases h₂ with ⟨G₂, hperm₂, heq₂⟩
  refine ⟨fun poss ↦ G₁ poss * G₂ poss,
    fun l₁ l₂ hp ↦ by dsimp only; rw [hperm₁ l₁ l₂ hp, hperm₂ l₁ l₂ hp],
    fun t ↦ by dsimp only; rw [heq₁ t, heq₂ t]⟩

theorem dependsOnPast_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ≥0∞) :
    DependsOnPast m hm (fun _ ↦ c) :=
  ⟨fun _ _ ↦ c, fun _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem dependsOnFuture_const {m : ℕ} (c : ℝ≥0∞) :
    DependsOnFuture m (fun _ ↦ c) :=
  ⟨fun _ ↦ c, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def pastMass (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (_hm : 1 ≤ m) (p q r : ℕ)
    (F : TruncTree m → List (OrderedTree ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t₀ : {t₀ : TruncTree m // 1 ≤ vertexLabelCount (m : ℤ) t₀.1},
    (((vertexLabelCount (m : ℤ) t₀.1.1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
      truncWeight (m : ℤ) ξ η t₀.1.1) *
    ∑' y : {y : Fin r → NegTree //
        (∑ j : Fin r, zeroLabelCount (y j).1) + vertexLabelCount (m : ℤ) t₀.1.1 = p},
      (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (y.1 j).1) *
      (if edgeCount ((m : ℤ) - 1) ((m : ℤ) - 1) t₀.1.1 +
          ((List.ofFn fun j : Fin r ↦ (y.1 j).1).map (edgeCount (-1) (-1))).sum = q then
        F t₀.1 (List.ofFn fun j : Fin r ↦ (y.1 j).1) else 0)

private theorem bgwLaw_YPlus_levelM_factorization (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {p q r : ℕ} (hp : 1 ≤ p)
    (G : List (OrderedTree ℤ) → ℝ≥0∞) (hG : ∀ l₁ l₂, l₁.Perm l₂ → G l₁ = G l₂)
    (F : TruncTree m → List (OrderedTree ℤ) → ℝ≥0∞)
    (hF : ∀ t₀ l₁ l₂, l₁.Perm l₂ → F t₀ l₁ = F t₀ l₂) :
    (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) then
          bgwLaw ξ η hξ₁ hξm 0 t * G (posExcursions m t.1) *
            F (mkTruncTree hm t) (negExcursions m t.1)
        else 0) =
      (∑' x : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r},
          (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1 i).1) *
            G (List.ofFn fun i : Fin p ↦ (x.1 i).1)) *
        pastMass ξ η hξ₁ hξm hm p q r F := by
  classical
  let qCount (t₀ : TruncTree m) (negs : List (OrderedTree ℤ)) : ℕ :=
    edgeCount ((m : ℤ) - 1) ((m : ℤ) - 1) t₀.1 + (negs.map (edgeCount (-1) (-1))).sum
  let S : Set (WellLabelledTree 0) := {t | YPlus t.1 m = (p, q, r)}
  have hsub :
      (∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (p, q, r) then
            bgwLaw ξ η hξ₁ hξm 0 t * G (posExcursions m t.1) *
              F (mkTruncTree hm t) (negExcursions m t.1)
          else 0) =
        ∑' t : {t : WellLabelledTree 0 // YPlus t.1 m = (p, q, r)},
          bgwLaw ξ η hξ₁ hξm 0 t.1 * G (posExcursions m t.1.1) *
            F (mkTruncTree hm t.1) (negExcursions m t.1.1) := by
    have hts := tsum_subtype S
      (fun t ↦ bgwLaw ξ η hξ₁ hξm 0 t * G (posExcursions m t.1) *
        F (mkTruncTree hm t) (negExcursions m t.1))
    change (∑' t : {t : WellLabelledTree 0 // YPlus t.1 m = (p, q, r)}, _) = _ at hts
    rw [hts]
    refine tsum_congr fun t ↦ ?_
    simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
  let e : {t : WellLabelledTree 0 // YPlus t.1 m = (p, q, r)} ≃
      Σ (t₀ : {t₀ : TruncTree m // 1 ≤ vertexLabelCount (m : ℤ) t₀.1}),
        {t : LevelMFiber m t₀.1 p r // qCount t₀.1 (negExcursions m t.1.1) = q} :=
    { toFun := fun ⟨t, ht⟩ ↦
        have hlen : (posExcursions m t.1).length = p ∧
            qCount (mkTruncTree hm t) (negExcursions m t.1) = q ∧
            (negExcursions m t.1).length = r := by
          rw [YPlus_eq_of_levelM hm t] at ht
          simp only [Prod.mk.injEq] at ht
          exact ⟨ht.1, ht.2.1, ht.2.2⟩
        have hk₀ : 1 ≤ vertexLabelCount (m : ℤ) (mkTruncTree hm t).1 := by
          apply one_le_firstHitCount_of_edgeCount_pos hm t.2
          rw [← length_posExcursions, hlen.1]; exact hp
        ⟨⟨mkTruncTree hm t, hk₀⟩, ⟨⟨t, rfl, hlen.1, hlen.2.2⟩, hlen.2.1⟩⟩
      invFun := fun ⟨t₀, ⟨t, hq⟩⟩ ↦
        ⟨t.1, by
          rw [YPlus_eq_of_levelM hm t.1]
          rw [t.2.2.1, t.2.2.2]
          congr 1; congr 1
          dsimp only [qCount] at hq
          have htr : truncateTree (m : ℤ) t.1.1 = t₀.1.1 := t.2.1
          rw [htr]; exact hq⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨t₀, ht₀⟩, ⟨⟨t, htr, hp', hr'⟩, hq⟩⟩ ↦ by
        have hteq : mkTruncTree hm t = t₀ := Subtype.ext htr
        cases hteq; rfl }
  rw [hsub, ← Equiv.tsum_eq e.symm, tsum_sigma']
  have hterm : ∀ t₀ : {t₀ : TruncTree m // 1 ≤ vertexLabelCount (m : ℤ) t₀.1},
      (∑' y : {t : LevelMFiber m t₀.1 p r // qCount t₀.1 (negExcursions m t.1.1) = q},
          bgwLaw ξ η hξ₁ hξm 0 y.1.1 * G (posExcursions m y.1.1.1) *
            F (mkTruncTree hm y.1.1) (negExcursions m y.1.1.1)) =
        (∑' x : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r},
            (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1 i).1) *
              G (List.ofFn fun i : Fin p ↦ (x.1 i).1)) *
          ((((vertexLabelCount (m : ℤ) t₀.1.1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
              truncWeight (m : ℤ) ξ η t₀.1.1) *
            ∑' y : {y : Fin r → NegTree //
                (∑ j : Fin r, zeroLabelCount (y j).1) + vertexLabelCount (m : ℤ) t₀.1.1 = p},
              (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (y.1 j).1) *
              (if qCount t₀.1 (List.ofFn fun j : Fin r ↦ (y.1 j).1) = q then
                F t₀.1 (List.ofFn fun j : Fin r ↦ (y.1 j).1) else 0)) := by
    intro t₀
    let gNeg₀ : List (OrderedTree ℤ) → ℝ≥0∞ := fun negs ↦
      if qCount t₀.1 negs = q then F t₀.1 negs else 0
    have hgNeg₀ : ∀ l₁ l₂, l₁.Perm l₂ → gNeg₀ l₁ = gNeg₀ l₂ := by
      intro l₁ l₂ hperm
      have hq : qCount t₀.1 l₁ = qCount t₀.1 l₂ := by
        simp only [qCount]; rw [sum_map_perm _ hperm]
      simp only [gNeg₀, hq, hF t₀.1 l₁ l₂ hperm]
    have hsub_fib :
        (∑' y : {t : LevelMFiber m t₀.1 p r // qCount t₀.1 (negExcursions m t.1.1) = q},
            bgwLaw ξ η hξ₁ hξm 0 y.1.1 * G (posExcursions m y.1.1.1) *
              F (mkTruncTree hm y.1.1) (negExcursions m y.1.1.1)) =
          ∑' t : LevelMFiber m t₀.1 p r,
            bgwLaw ξ η hξ₁ hξm 0 t.1 * G (posExcursions m t.1.1) *
              gNeg₀ (negExcursions m t.1.1) := by
      have hts := tsum_subtype
        {t : LevelMFiber m t₀.1 p r | qCount t₀.1 (negExcursions m t.1.1) = q}
        (fun t ↦ bgwLaw ξ η hξ₁ hξm 0 t.1 * G (posExcursions m t.1.1) *
          F (mkTruncTree hm t.1) (negExcursions m t.1.1))
      change (∑' y : {t : LevelMFiber m t₀.1 p r //
          qCount t₀.1 (negExcursions m t.1.1) = q}, _) = _ at hts
      rw [hts]
      refine tsum_congr fun t ↦ ?_
      have hmk : mkTruncTree hm t.1 = t₀.1 := Subtype.ext t.2.1
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      dsimp only [gNeg₀]; rw [hmk]
      by_cases hq : qCount t₀.1 (negExcursions m t.1.1) = q <;> simp [hq]
    rw [hsub_fib, bgwLaw_levelM_fiber_fin_eq ξ η hξ₁ hξm hm t₀.1 t₀.2 p r G hG gNeg₀ hgNeg₀]
    let ePair :
        {pair : (Fin p → PosTree) × (Fin r → NegTree) //
          (∑ i : Fin p, zeroLabelCount (pair.1 i).1) = r ∧
          (∑ j : Fin r, zeroLabelCount (pair.2 j).1) + vertexLabelCount (m : ℤ) t₀.1.1 = p} ≃
        {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r} ×
        {y : Fin r → NegTree //
          (∑ j : Fin r, zeroLabelCount (y j).1) + vertexLabelCount (m : ℤ) t₀.1.1 = p} :=
      { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsplit_sum :
        (∑' pair : {pair : (Fin p → PosTree) × (Fin r → NegTree) //
            (∑ i : Fin p, zeroLabelCount (pair.1 i).1) = r ∧
            (∑ j : Fin r, zeroLabelCount (pair.2 j).1) + vertexLabelCount (m : ℤ) t₀.1.1 = p},
            (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (pair.1.1 i).1) *
            (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (pair.1.2 j).1) *
            G (List.ofFn fun i : Fin p ↦ (pair.1.1 i).1) *
            gNeg₀ (List.ofFn fun j : Fin r ↦ (pair.1.2 j).1)) =
          (∑' x : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r},
              (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1 i).1) *
                G (List.ofFn fun i : Fin p ↦ (x.1 i).1)) *
            ∑' y : {y : Fin r → NegTree //
                (∑ j : Fin r, zeroLabelCount (y j).1) + vertexLabelCount (m : ℤ) t₀.1.1 = p},
              (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (y.1 j).1) *
                gNeg₀ (List.ofFn fun j : Fin r ↦ (y.1 j).1) := by
      rw [← Equiv.tsum_eq ePair.symm, tsum_prod', ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y ↦ ?_
      dsimp only [ePair, Equiv.coe_fn_symm_mk]
      ring
    rw [hsplit_sum]
    dsimp only [gNeg₀]
    rw [← mul_assoc (↑(vertexLabelCount (m : ℤ) t₀.1.1) / (p : ℝ≥0∞) *
      truncWeight (m : ℤ) ξ η t₀.1.1),
      mul_comm (↑(vertexLabelCount (m : ℤ) t₀.1.1) / (p : ℝ≥0∞) *
      truncWeight (m : ℤ) ξ η t₀.1.1), mul_assoc]
  refine (tsum_congr fun t₀ ↦ by simpa [e] using hterm t₀).trans ?_
  rw [ENNReal.tsum_mul_left, pastMass]
  congr 1; refine tsum_congr fun t₀ ↦ ?_; congr 1
  refine tsum_congr fun y ↦ ?_
  dsimp only [qCount]; split_ifs <;> simp

/-! ### 4. Markov properties of `YPlus` and `YMinus` (Proposition `MP`) -/

/-- **Conditional independence / Markov property for `YPlus`**: conditionally on `YPlus t.1 m =
(p, q, r)`, any permutation-invariant functional of `posExcursions m t.1` (`DependsOnFuture`) is
independent of any functional of `(truncateTree m t.1, negExcursions m t.1)`
(`DependsOnPast`). -/
theorem bgwLaw_YPlus_markov_indep (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (p q r : ℕ)
    {gPos gNeg : WellLabelledTree 0 → ℝ≥0∞}
    (hgPos : DependsOnFuture m gPos) (hgNeg : DependsOnPast m hm gNeg) :
    (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * (gPos t * gNeg t) else 0) *
      (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t else 0) =
      (∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * gPos t else 0) *
        (∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * gNeg t else 0) := by
  rcases hgPos with ⟨G, hGperm, hGeq⟩
  rcases hgNeg with ⟨F, hFperm, hFeq⟩
  by_cases hp : p = 0
  · subst hp
    have hconst : ∀ t : WellLabelledTree 0, YPlus t.1 m = (0, q, r) → gPos t = G [] := by
      intro t ht
      rw [hGeq t]
      have hedge : edgeCount ((m : ℤ) - 1) (m : ℤ) t.1 = 0 := by
        have := congrArg Prod.fst ht; simpa [YPlus_def] using this
      rw [(edgeCount_zero_of_allLabels_le hm
        (allLabels_le_of_edgeCount_eq_zero hm t.2 hedge)).2.2.1]
    have h1 : (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (0, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * (gPos t * gNeg t) else 0) =
        G [] * ∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (0, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * gNeg t else 0 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun t ↦ ?_
      split_ifs with h
      · rw [hconst t h]; ring
      · simp
    have h2 : (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (0, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * gPos t else 0) =
        G [] * ∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (0, q, r) then bgwLaw ξ η hξ₁ hξm 0 t else 0 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun t ↦ ?_
      split_ifs with h
      · rw [hconst t h]; ring
      · simp
    rw [h1, h2]; ring
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    have hA := bgwLaw_YPlus_levelM_factorization ξ η hξ₁ hξm hm (p := p) (q := q) (r := r) hp1
      G hGperm F hFperm
    have hB := bgwLaw_YPlus_levelM_factorization ξ η hξ₁ hξm hm (p := p) (q := q) (r := r) hp1
      (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ _ ↦ 1) (fun _ _ _ _ ↦ rfl)
    have hC := bgwLaw_YPlus_levelM_factorization ξ η hξ₁ hξm hm (p := p) (q := q) (r := r) hp1
      G hGperm (fun _ _ ↦ 1) (fun _ _ _ _ ↦ rfl)
    have hD := bgwLaw_YPlus_levelM_factorization ξ η hξ₁ hξm hm (p := p) (q := q) (r := r) hp1
      (fun _ ↦ 1) (fun _ _ _ ↦ rfl) F hFperm
    have h1 : (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * (gPos t * gNeg t) else 0) =
        ∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (p, q, r) then
            bgwLaw ξ η hξ₁ hξm 0 t * G (posExcursions m t.1) *
              F (mkTruncTree hm t) (negExcursions m t.1)
          else 0 := by
      refine tsum_congr fun t ↦ ?_
      split_ifs <;> simp [hGeq t, hFeq t, mul_assoc]
    have h2 : (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t else 0) =
        ∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (p, q, r) then
            bgwLaw ξ η hξ₁ hξm 0 t * 1 * 1 else 0 := by
      refine tsum_congr fun t ↦ ?_
      split_ifs <;> simp
    have h3 : (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * gPos t else 0) =
        ∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (p, q, r) then
            bgwLaw ξ η hξ₁ hξm 0 t * G (posExcursions m t.1) * 1 else 0 := by
      refine tsum_congr fun t ↦ ?_
      split_ifs <;> simp [hGeq t]
    have h4 : (∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * gNeg t else 0) =
        ∑' t : WellLabelledTree 0,
          if YPlus t.1 m = (p, q, r) then
            bgwLaw ξ η hξ₁ hξm 0 t * 1 * F (mkTruncTree hm t) (negExcursions m t.1) else 0 := by
      refine tsum_congr fun t ↦ ?_
      split_ifs <;> simp [hFeq t]
    rw [h1, hA, h2, hB, h3, hC, h4, hD]
    ring

/-- **Markov property for `YPlus`** (Proposition `MP`): under `bgwLaw ξ η hξ₁ hξm 0`,
for every `m ≥ 1` and `(p, q, r)`, the future `(YPlus · (m + 1 + k))_{k ≥ 0}` and the past
`((YPlus · l)_{1 ≤ l < m}, (YMinus · l)_{l ≥ 1})` are conditionally independent given
`YPlus · m = (p, q, r)`. -/
theorem bgwLaw_YPlus_markov_chain (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (p q r : ℕ)
    (P_fut : (ℕ → ℕ × ℕ × ℕ) → Prop)
    (P_past : (ℕ → ℕ × ℕ × ℕ) → Prop) (P_neg : (ℕ → ℕ × ℕ × ℕ) → Prop) :
    (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) ∧
          P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) ∧
          P_neg (fun k ↦ YMinus t.1 (k + 1))} *
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)} =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YPlus t.1 (m + 1 + k))} *
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 m = (p, q, r) ∧
            P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) ∧
            P_neg (fun k ↦ YMinus t.1 (k + 1))} := by
  classical
  have hind := bgwLaw_YPlus_markov_indep ξ η hξ₁ hξm hm p q r
    (dependsOnFuture_YPlus_gt hm P_fut)
    (dependsOnPast_mul hm (dependsOnPast_YPlus_lt hm P_past) (dependsOnPast_YMinus hm P_neg))
  simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  have h1 : (∑' t : WellLabelledTree 0, if YPlus t.1 m = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t * ((if P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) then 1 else 0) *
        ((if P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) then 1 else 0) *
         (if P_neg (fun k ↦ YMinus t.1 (k + 1)) then 1 else 0))) else 0) =
      ∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) ∧
            P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) ∧
            P_neg (fun k ↦ YMinus t.1 (k + 1)) then
          bgwLaw ξ η hξ₁ hξm 0 t else 0 := by
    refine tsum_congr fun t ↦ ?_
    by_cases hY : YPlus t.1 m = (p, q, r) <;>
      by_cases hF : P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) <;>
      by_cases hP : P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) <;>
      by_cases hN : P_neg (fun k ↦ YMinus t.1 (k + 1)) <;>
      simp [hY, hF, hP, hN]
  have h2 : (∑' t : WellLabelledTree 0, if YPlus t.1 m = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t *
        (if P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) then 1 else 0) else 0) =
      ∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) then
          bgwLaw ξ η hξ₁ hξm 0 t else 0 := by
    refine tsum_congr fun t ↦ ?_
    by_cases hY : YPlus t.1 m = (p, q, r) <;>
      by_cases hF : P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) <;>
      simp [hY, hF]
  have h3 : (∑' t : WellLabelledTree 0, if YPlus t.1 m = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t *
        ((if P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) then 1 else 0) *
         (if P_neg (fun k ↦ YMinus t.1 (k + 1)) then 1 else 0)) else 0) =
      ∑' t : WellLabelledTree 0,
        if YPlus t.1 m = (p, q, r) ∧
            P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) ∧
            P_neg (fun k ↦ YMinus t.1 (k + 1)) then
          bgwLaw ξ η hξ₁ hξm 0 t else 0 := by
    refine tsum_congr fun t ↦ ?_
    by_cases hY : YPlus t.1 m = (p, q, r) <;>
      by_cases hP : P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) <;>
      by_cases hN : P_neg (fun k ↦ YMinus t.1 (k + 1)) <;>
      simp [hY, hP, hN]
  rw [h1, h2, h3] at hind
  convert hind using 2

/-- **Transition kernel formula of Proposition `MP` (part 1)**: if `Π₀(YPlus m = (p, q, r)) > 0`,
then `pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r > 0`, and the one-step conditional transition
probability `Π₀(YPlus (m + 1) = (a, b, c) | YPlus m = (p, q, r))` equals the conditional
probability under `p` i.i.d. `posExcLaw` excursions given `∑ n_{τ_i} = r`. -/
theorem bgwLaw_YPlus_transition_kernel (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {p q r : ℕ} (a b c : ℕ)
    (hpos : 0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)}) :
    0 < pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r ∧
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 (m + 1) = (a, b, c) ∧ YPlus t.1 m = (p, q, r)} /
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)} =
        (iidPMF (posExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
            {x : Fin p → OrderedTree ℤ |
              (∑ i : Fin p, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
                (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r} /
          pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r := by
  classical
  by_cases hp : p = 0
  · subst hp
    have hr0 : r = 0 := by
      rw [PMF.toOuterMeasure_apply] at hpos
      by_contra hne
      have h0 : (∑' t : WellLabelledTree 0,
          Set.indicator {t | YPlus t.1 m = (0, q, r)} (bgwLaw ξ η hξ₁ hξm 0) t) = 0 := by
        refine tsum_eq_zero_iff.mpr fun t ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs with ht
        · have hs := YPlus_mem_stateSpace hm t.2
          rw [mem_stateSpace_iff, ht] at hs
          exact absurd (hs rfl) hne
        · rfl
      exact absurd h0 hpos.ne'
    subst hr0
    have hconv0 : pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) 0 0 = 1 := by simp
    have hrhs0 :
        (iidPMF (posExcLaw ξ η hξ₁ hξm) 0).toOuterMeasure
            {x : Fin 0 → OrderedTree ℤ |
              (∑ i : Fin 0, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
                (a, b, c) ∧ (∑ i : Fin 0, zeroLabelCount (x i)) = 0} =
          if (a, b, c) = (0, 0, 0) then 1 else 0 := by
      rw [PMF.toOuterMeasure_apply]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, and_true]
      by_cases habc : (a, b, c) = (0, 0, 0)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd habc h)]
        rw [tsum_eq_single Fin.elim0 (fun x hx ↦ absurd (Subsingleton.elim x Fin.elim0) hx)]
        rw [Set.indicator_apply]
        simp [Prod.zero_eq_mk, habc]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h habc)]
        refine tsum_eq_zero_iff.mpr fun x ↦ ?_
        rw [Set.indicator_apply]
        simp [Prod.zero_eq_mk, Ne.symm habc]
    have hlhs_eq :
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
            {t | YPlus t.1 (m + 1) = (a, b, c) ∧ YPlus t.1 m = (0, q, 0)} =
          if (a, b, c) = (0, 0, 0) then
            (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (0, q, 0)} else 0 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      have hzero : ∀ t : WellLabelledTree 0, YPlus t.1 m = (0, q, 0) →
          YPlus t.1 (m + 1) = (0, 0, 0) := by
        intro t ht
        have hedge : edgeCount ((m : ℤ) - 1) (m : ℤ) t.1 = 0 := by
          have := congrArg Prod.fst ht; simpa [YPlus_def] using this
        have hall := allLabels_le_of_edgeCount_eq_zero hm t.2 hedge
        have hpos_nil := (edgeCount_zero_of_allLabels_le hm hall).2.2.1
        have h1 := edgeCount_above_eq hm (i := (m : ℤ)) (j := (m : ℤ) + 1) (by omega) (by omega) t.2
        have h2 := edgeCount_above_eq hm (i := (m : ℤ)) (j := (m : ℤ)) (by omega) (by omega) t.2
        have h3 := edgeCount_above_eq hm (i := (m : ℤ) + 1) (j := (m : ℤ)) (by omega) (by omega) t.2
        rw [YPlus_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rw [h1, h2, h3, hpos_nil]; simp
      split_ifs with habc
      · refine tsum_congr fun t ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases ht : YPlus t.1 m = (0, q, 0)
        · simp [ht, hzero t ht, habc]
        · simp [ht]
      · refine tsum_eq_zero_iff.mpr fun t ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs with h1
        · exact absurd (h1.1.symm.trans (hzero t h1.2)) habc
        · rfl
    have hne_top :
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (0, q, 0)} ≠ ⊤ :=
      ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne
    refine ⟨by rw [hconv0]; exact one_pos, ?_⟩
    rw [hconv0, div_one, hrhs0, hlhs_eq]
    split_ifs <;> simp [ENNReal.div_self hpos.ne' hne_top]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    let G : List (OrderedTree ℤ) → ℝ≥0∞ := fun poss ↦
      if ((poss.map (fun τ ↦ edgeCount 1 2 τ)).sum,
          (poss.map (fun τ ↦ edgeCount 1 1 τ)).sum,
          (poss.map (fun τ ↦ edgeCount 2 1 τ)).sum) = (a, b, c) then 1 else 0
    have hG : ∀ l₁ l₂, l₁.Perm l₂ → G l₁ = G l₂ := fun l₁ l₂ hp' ↦ by
      simp only [G, sum_map_perm _ hp']
    have hG_eq : ∀ t : WellLabelledTree 0,
        (if YPlus t.1 (m + 1) = (a, b, c) then (1 : ℝ≥0∞) else 0) =
          G (posExcursions m t.1) := fun t ↦ by
      have h1 := edgeCount_above_eq hm (i := (m : ℤ)) (j := (m : ℤ) + 1) (by omega) (by omega) t.2
      have h2 := edgeCount_above_eq hm (i := (m : ℤ)) (j := (m : ℤ)) (by omega) (by omega) t.2
      have h3 := edgeCount_above_eq hm (i := (m : ℤ) + 1) (j := (m : ℤ)) (by omega) (by omega) t.2
      simp only [G, YPlus_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [show (m : ℤ) - ((m : ℤ) - 1) = 1 by ring] at h1 h2 h3
      rw [show (m : ℤ) + 1 - ((m : ℤ) - 1) = 2 by ring] at h1 h3
      rw [h1, h2, h3]
    have hnum := bgwLaw_YPlus_levelM_factorization ξ η hξ₁ hξm hm (p := p) (q := q) (r := r) hp1
      G hG (fun _ _ ↦ 1) (fun _ _ _ _ ↦ rfl)
    have hden := bgwLaw_YPlus_levelM_factorization ξ η hξ₁ hξm hm (p := p) (q := q) (r := r) hp1
      (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ _ ↦ 1) (fun _ _ _ _ ↦ rfl)
    have hden_eq : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)} =
        pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r *
          pastMass ξ η hξ₁ hξm hm p q r (fun _ _ ↦ 1) := by
      rw [PMF.toOuterMeasure_apply]
      have h0 : (∑' t : WellLabelledTree 0,
          Set.indicator {t | YPlus t.1 m = (p, q, r)} (bgwLaw ξ η hξ₁ hξm 0) t) =
          ∑' t : WellLabelledTree 0,
            if YPlus t.1 m = (p, q, r) then bgwLaw ξ η hξ₁ hξm 0 t * 1 * 1 else 0 := by
        refine tsum_congr fun t ↦ ?_; simp [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [h0, hden, ← iidPMF_posExcLaw_sum_zeroLabelCount ξ η hξ₁ hξm p r]
      simp
    have hnum_eq : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 (m + 1) = (a, b, c) ∧ YPlus t.1 m = (p, q, r)} =
        (iidPMF (posExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
            {x : Fin p → OrderedTree ℤ |
              (∑ i : Fin p, (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
                (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r} *
          pastMass ξ η hξ₁ hξm hm p q r (fun _ _ ↦ 1) := by
      rw [PMF.toOuterMeasure_apply]
      have h0 : (∑' t : WellLabelledTree 0,
          Set.indicator {t | YPlus t.1 (m + 1) = (a, b, c) ∧ YPlus t.1 m = (p, q, r)}
            (bgwLaw ξ η hξ₁ hξm 0) t) =
          ∑' t : WellLabelledTree 0,
            if YPlus t.1 m = (p, q, r) then
              bgwLaw ξ η hξ₁ hξm 0 t * G (posExcursions m t.1) * 1 else 0 := by
        refine tsum_congr fun t ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← hG_eq t]
        by_cases h1 : YPlus t.1 m = (p, q, r) <;>
          by_cases h2 : YPlus t.1 (m + 1) = (a, b, c) <;> simp [h1, h2]
      rw [h0, hnum]
      congr 1
      have hsub_x :
          (∑' x : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r},
              (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x.1 i).1) *
                G (List.ofFn fun i : Fin p ↦ (x.1 i).1)) =
            ∑' x : Fin p → PosTree,
              (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1) *
                if (∑ i : Fin p,
                    (edgeCount 1 2 (x i).1, edgeCount 1 1 (x i).1, edgeCount 2 1 (x i).1)) =
                      (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i).1) = r then 1 else 0 := by
        have hts := tsum_subtype
          {x : Fin p → PosTree | (∑ i : Fin p, zeroLabelCount (x i).1) = r}
          (fun x ↦ (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1) *
            G (List.ofFn fun i : Fin p ↦ (x i).1))
        change (∑' x : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r}, _) = _
          at hts
        rw [hts]
        refine tsum_congr fun x ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, G]
        have hsum_fn : ((List.ofFn fun i : Fin p ↦ (x i).1).map (fun τ ↦ edgeCount 1 2 τ)).sum =
              ∑ i : Fin p, edgeCount 1 2 (x i).1 ∧
            ((List.ofFn fun i : Fin p ↦ (x i).1).map (fun τ ↦ edgeCount 1 1 τ)).sum =
              ∑ i : Fin p, edgeCount 1 1 (x i).1 ∧
            ((List.ofFn fun i : Fin p ↦ (x i).1).map (fun τ ↦ edgeCount 2 1 τ)).sum =
              ∑ i : Fin p, edgeCount 2 1 (x i).1 := by
          simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn, and_self]
        have hsum_triple :
            (∑ i : Fin p, (edgeCount 1 2 (x i).1, edgeCount 1 1 (x i).1, edgeCount 2 1 (x i).1)) =
              (∑ i : Fin p, edgeCount 1 2 (x i).1, ∑ i : Fin p, edgeCount 1 1 (x i).1,
                ∑ i : Fin p, edgeCount 2 1 (x i).1) := by
          have hgen : ∀ s : Finset (Fin p),
              (∑ i ∈ s, (edgeCount 1 2 (x i).1, edgeCount 1 1 (x i).1, edgeCount 2 1 (x i).1)) =
                (∑ i ∈ s, edgeCount 1 2 (x i).1, ∑ i ∈ s, edgeCount 1 1 (x i).1,
                  ∑ i ∈ s, edgeCount 2 1 (x i).1) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp [Prod.zero_eq_mk]
            | @insert a s ha ih => simp [ha, ih]
          exact hgen Finset.univ
        rw [hsum_fn.1, hsum_fn.2.1, hsum_fn.2.2, ← hsum_triple]
        split_ifs <;> simp_all
      rw [hsub_x, tsum_iidPMF_subtype_posExcLaw ξ η hξ₁ hξm
        (fun x ↦ if (∑ i : Fin p,
            (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) =
              (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r then 1 else 0),
        PMF.toOuterMeasure_apply]
      refine tsum_congr fun x ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h : (∑ i : Fin p,
          (edgeCount 1 2 (x i), edgeCount 1 1 (x i), edgeCount 2 1 (x i))) = (a, b, c) ∧
          (∑ i : Fin p, zeroLabelCount (x i)) = r
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), mul_one]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), mul_zero]
    have hden_le : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)} ≤ 1 :=
      pmf_toOuterMeasure_le_one _ _
    have hden_pos : 0 < pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r ∧
        0 < pastMass ξ η hξ₁ hξm hm p q r (fun _ _ ↦ 1) := by
      rw [hden_eq] at hpos
      exact ENNReal.mul_pos_iff.mp hpos
    have hpast_ne_top : pastMass ξ η hξ₁ hξm hm p q r (fun _ _ ↦ 1) ≠ ⊤ := by
      intro htop
      rw [hden_eq, htop, ENNReal.mul_top hden_pos.1.ne'] at hden_le
      exact absurd hden_le (by simp)
    refine ⟨hden_pos.1, ?_⟩
    rw [hnum_eq, hden_eq, ENNReal.mul_div_mul_right _ _ hden_pos.2.ne' hpast_ne_top]

private theorem toOuterMeasure_flipEta_eq (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (S : Set (WellLabelledTree 0)) :
    (bgwLaw ξ (flipEta η) hξ₁ hξm 0).toOuterMeasure S =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t : WellLabelledTree 0 | negateWellLabelled 0 t ∈ S} := by
  classical
  have hbgw := bgwLaw_flipEta ξ η hξ₁ hξm 0
  change bgwLaw ξ (flipEta η) hξ₁ hξm 0 =
    (bgwLaw ξ η hξ₁ hξm 0).map (negateWellLabelled 0) at hbgw
  rw [hbgw, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  let e : WellLabelledTree 0 ≃ WellLabelledTree 0 :=
    { toFun := fun t ↦ negateWellLabelled 0 t
      invFun := fun t ↦ (negateWellLabelled 0).symm t
      left_inv := (negateWellLabelled 0).left_inv
      right_inv := (negateWellLabelled 0).right_inv }
  rw [← e.tsum_eq]
  refine tsum_congr fun t ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [Set.indicator_apply, Set.indicator_apply]
  change (if negateWellLabelled 0 t ∈ S then _ else 0) =
    (if negateWellLabelled 0 t ∈ S then _ else 0)
  split_ifs with h
  · rw [PMF.map_apply, tsum_eq_single t (fun s hs ↦ by
      by_cases heq : negateWellLabelled 0 t = negateWellLabelled 0 s
      · exact absurd ((negateWellLabelled 0).injective heq.symm) hs
      · simp only [heq, ↓reduceIte])]
    simp
  · rfl

/-- **Markov property for `YMinus`** (Proposition `MP`, symmetric negative side): under
`bgwLaw ξ η hξ₁ hξm 0`, for every `m ≥ 1` and `(p, q, r)`, the future `(YMinus · (m + 1 +
k))_{k ≥ 0}` and the past `((YMinus · l)_{1 ≤ l < m}, (YPlus · l)_{l ≥ 1})` are conditionally
independent given `YMinus · m = (p, q, r)`. -/
theorem bgwLaw_YMinus_markov_chain (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (p q r : ℕ)
    (P_fut : (ℕ → ℕ × ℕ × ℕ) → Prop)
    (P_past : (ℕ → ℕ × ℕ × ℕ) → Prop) (P_pos : (ℕ → ℕ × ℕ × ℕ) → Prop) :
    (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YMinus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YMinus t.1 (m + 1 + k)) ∧
          P_past (fun k ↦ if k + 1 < m then YMinus t.1 (k + 1) else (0, 0, 0)) ∧
          P_pos (fun k ↦ YPlus t.1 (k + 1))} *
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = (p, q, r)} =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YMinus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YMinus t.1 (m + 1 + k))} *
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YMinus t.1 m = (p, q, r) ∧
            P_past (fun k ↦ if k + 1 < m then YMinus t.1 (k + 1) else (0, 0, 0)) ∧
            P_pos (fun k ↦ YPlus t.1 (k + 1))} := by
  have hflip := bgwLaw_YPlus_markov_chain ξ (flipEta η) hξ₁ hξm hm p q r P_fut P_past P_pos
  have hmap := toOuterMeasure_flipEta_eq ξ η hξ₁ hξm
  have hS1 : (bgwLaw ξ (flipEta η) hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YPlus t.1 (m + 1 + k)) ∧
          P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) ∧
          P_pos (fun k ↦ YMinus t.1 (k + 1))} =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YMinus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YMinus t.1 (m + 1 + k)) ∧
          P_past (fun k ↦ if k + 1 < m then YMinus t.1 (k + 1) else (0, 0, 0)) ∧
          P_pos (fun k ↦ YPlus t.1 (k + 1))} := by
    rw [hmap]; congr 1; ext t
    change (YPlus (negateWellLabelled 0 t).1 m = (p, q, r) ∧
        P_fut (fun k ↦ YPlus (negateWellLabelled 0 t).1 (m + 1 + k)) ∧
        P_past (fun k ↦ if k + 1 < m then YPlus (negateWellLabelled 0 t).1 (k + 1) else (0, 0, 0)) ∧
        P_pos (fun k ↦ YMinus (negateWellLabelled 0 t).1 (k + 1))) ↔
      (YMinus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YMinus t.1 (m + 1 + k)) ∧
        P_past (fun k ↦ if k + 1 < m then YMinus t.1 (k + 1) else (0, 0, 0)) ∧
        P_pos (fun k ↦ YPlus t.1 (k + 1)))
    simp_rw [negateWellLabelled_val, YPlus_negateTree, YMinus_negateTree]
  have hS2 : (bgwLaw ξ (flipEta η) hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)} =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = (p, q, r)} := by
    rw [hmap]; congr 1; ext t
    change YPlus (negateWellLabelled 0 t).1 m = (p, q, r) ↔ YMinus t.1 m = (p, q, r)
    rw [negateWellLabelled_val, YPlus_negateTree]
  have hS3 : (bgwLaw ξ (flipEta η) hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YPlus t.1 (m + 1 + k))} =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YMinus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YMinus t.1 (m + 1 + k))} := by
    rw [hmap]; congr 1; ext t
    change (YPlus (negateWellLabelled 0 t).1 m = (p, q, r) ∧
        P_fut (fun k ↦ YPlus (negateWellLabelled 0 t).1 (m + 1 + k))) ↔
      (YMinus t.1 m = (p, q, r) ∧ P_fut (fun k ↦ YMinus t.1 (m + 1 + k)))
    simp_rw [negateWellLabelled_val, YPlus_negateTree]
  have hS4 : (bgwLaw ξ (flipEta η) hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 m = (p, q, r) ∧
          P_past (fun k ↦ if k + 1 < m then YPlus t.1 (k + 1) else (0, 0, 0)) ∧
          P_pos (fun k ↦ YMinus t.1 (k + 1))} =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YMinus t.1 m = (p, q, r) ∧
          P_past (fun k ↦ if k + 1 < m then YMinus t.1 (k + 1) else (0, 0, 0)) ∧
          P_pos (fun k ↦ YPlus t.1 (k + 1))} := by
    rw [hmap]; congr 1; ext t
    change (YPlus (negateWellLabelled 0 t).1 m = (p, q, r) ∧
        P_past (fun k ↦ if k + 1 < m then YPlus (negateWellLabelled 0 t).1 (k + 1) else (0, 0, 0)) ∧
        P_pos (fun k ↦ YMinus (negateWellLabelled 0 t).1 (k + 1))) ↔
      (YMinus t.1 m = (p, q, r) ∧
        P_past (fun k ↦ if k + 1 < m then YMinus t.1 (k + 1) else (0, 0, 0)) ∧
        P_pos (fun k ↦ YPlus t.1 (k + 1)))
    simp_rw [negateWellLabelled_val, YPlus_negateTree, YMinus_negateTree]
  rw [hS1, hS2, hS3, hS4] at hflip
  exact hflip

/-- **Transition kernel formula of Proposition `MP` (part 2)**: if `Π₀(YMinus m = (p, q, r)) > 0`,
then `pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) p r > 0`, and the one-step conditional transition
probability `Π₀(YMinus (m + 1) = (a, b, c) | YMinus m = (p, q, r))` equals the conditional
probability under `p` i.i.d. `negExcLaw` excursions given `∑ n_{τ_i} = r`. -/
theorem bgwLaw_YMinus_transition_kernel (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {p q r : ℕ} (a b c : ℕ)
    (hpos : 0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = (p, q, r)}) :
    0 < pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) p r ∧
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YMinus t.1 (m + 1) = (a, b, c) ∧ YMinus t.1 m = (p, q, r)} /
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = (p, q, r)} =
        (iidPMF (negExcLaw ξ η hξ₁ hξm) p).toOuterMeasure
            {x : Fin p → OrderedTree ℤ |
              (∑ i : Fin p,
                  (edgeCount (-1) (-2) (x i), edgeCount (-1) (-1) (x i),
                    edgeCount (-2) (-1) (x i))) =
                (a, b, c) ∧ (∑ i : Fin p, zeroLabelCount (x i)) = r} /
          pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) p r := by
  have hmap := toOuterMeasure_flipEta_eq ξ η hξ₁ hξm
  have hpos' : 0 < (bgwLaw ξ (flipEta η) hξ₁ hξm 0).toOuterMeasure
      {t | YPlus t.1 m = (p, q, r)} := by
    rw [hmap]
    convert hpos using 2
    ext t
    change YPlus (negateWellLabelled 0 t).1 m = (p, q, r) ↔ YMinus t.1 m = (p, q, r)
    rw [negateWellLabelled_val, YPlus_negateTree]
  have hker := bgwLaw_YPlus_transition_kernel ξ (flipEta η) hξ₁ hξm hm a b c hpos'
  rw [nuPlusPMF_flipEta] at hker
  have hnum_eq :
      (bgwLaw ξ (flipEta η) hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 (m + 1) = (a, b, c) ∧ YPlus t.1 m = (p, q, r)} =
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YMinus t.1 (m + 1) = (a, b, c) ∧ YMinus t.1 m = (p, q, r)} := by
    rw [hmap]; congr 1; ext t
    change (YPlus (negateWellLabelled 0 t).1 (m + 1) = (a, b, c) ∧
        YPlus (negateWellLabelled 0 t).1 m = (p, q, r)) ↔
      (YMinus t.1 (m + 1) = (a, b, c) ∧ YMinus t.1 m = (p, q, r))
    rw [negateWellLabelled_val, YPlus_negateTree, YPlus_negateTree]
  have hden_eq :
      (bgwLaw ξ (flipEta η) hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 m = (p, q, r)} =
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YMinus t.1 m = (p, q, r)} := by
    rw [hmap]; congr 1; ext t
    change YPlus (negateWellLabelled 0 t).1 m = (p, q, r) ↔ YMinus t.1 m = (p, q, r)
    rw [negateWellLabelled_val, YPlus_negateTree]
  have hid_eq :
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
    let eNeg : (Fin p → OrderedTree ℤ) ≃ (Fin p → OrderedTree ℤ) :=
      { toFun := fun x i ↦ negateTree (x i)
        invFun := fun x i ↦ negateTree (x i)
        left_inv := fun x ↦ funext fun i ↦ negateTree_negateTree (x i)
        right_inv := fun x ↦ funext fun i ↦ negateTree_negateTree (x i) }
    simp only [PMF.toOuterMeasure_apply]
    rw [← eNeg.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    dsimp only [eNeg, Equiv.coe_fn_mk]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hiid : iidPMF ((negExcLaw ξ η hξ₁ hξm).map negateTree) p (fun i ↦ negateTree (x i)) =
        iidPMF (negExcLaw ξ η hξ₁ hξm) p x := by
      simp only [iidPMF_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (x i) (fun τ hτ ↦ by
        by_cases h : negateTree (x i) = negateTree τ
        · exact absurd (by simpa [negateTree_negateTree] using congrArg negateTree h.symm) hτ
        · simp [h])]
      simp
    have hsum1 : (∑ i : Fin p, (edgeCount 1 2 (negateTree (x i)), edgeCount 1 1 (negateTree (x i)),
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
      refine Finset.sum_congr rfl fun i _ ↦ zeroLabelCount_negateTree (x i)
    rw [hiid, hsum1, hsum2]
  rw [hnum_eq, hden_eq, hid_eq] at hker
  exact hker

private theorem ennreal_mul4_comm_assoc (a b c d : ℝ≥0∞) :
    (a * b) * (c * d) = (a * d) * (c * b) := by ring

/-- **Conditional independence of `YPlus` and `YMinus` given `(YPlus 1, YMinus 1)`**
(Proposition `MP`): under `bgwLaw ξ η hξ₁ hξm 0`, `(YPlus · (k + 2))_{k ≥ 0}` and
`(YMinus · (k + 1))_{k ≥ 0}` are independent conditionally on `(YPlus · 1, YMinus · 1) =
((p, q, r), (a, b, c))`. -/
theorem bgwLaw_YPlus_YMinus_cond_indep (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (p q r a b c : ℕ)
    (P_plus : (ℕ → ℕ × ℕ × ℕ) → Prop) (P_minus : (ℕ → ℕ × ℕ × ℕ) → Prop) :
    (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
          P_plus (fun k ↦ YPlus t.1 (k + 2)) ∧ P_minus (fun k ↦ YMinus t.1 (k + 1))} *
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c)} =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
            P_plus (fun k ↦ YPlus t.1 (k + 2))} *
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
            P_minus (fun k ↦ YMinus t.1 (k + 1))} := by
  classical
  have hind₁ := bgwLaw_YPlus_markov_indep ξ η hξ₁ hξm (m := 1) le_rfl p q r
    (dependsOnFuture_YPlus_gt le_rfl P_plus)
    (dependsOnPast_mul le_rfl
      (dependsOnPast_YMinus le_rfl fun f ↦ f 0 = (a, b, c))
      (dependsOnPast_YMinus le_rfl P_minus))
  have hind₂ := bgwLaw_YPlus_markov_indep ξ η hξ₁ hξm (m := 1) le_rfl p q r
    (dependsOnFuture_YPlus_gt le_rfl P_plus)
    (dependsOnPast_YMinus le_rfl fun f ↦ f 0 = (a, b, c))
  have h1 : (∑' t : WellLabelledTree 0, if YPlus t.1 1 = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t * ((if P_plus (fun k ↦ YPlus t.1 (1 + 1 + k)) then 1 else 0) *
        ((if YMinus t.1 (0 + 1) = (a, b, c) then 1 else 0) *
         (if P_minus (fun k ↦ YMinus t.1 (k + 1)) then 1 else 0))) else 0) =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
          P_plus (fun k ↦ YPlus t.1 (k + 2)) ∧ P_minus (fun k ↦ YMinus t.1 (k + 1))} := by
    rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun t ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, show ∀ k, 1 + 1 + k = k + 2 by intro; omega,
      Nat.zero_add]
    by_cases hY : YPlus t.1 1 = (p, q, r) <;> by_cases hM : YMinus t.1 1 = (a, b, c) <;>
      by_cases hP : P_plus (fun k ↦ YPlus t.1 (k + 2)) <;>
      by_cases hN : P_minus (fun k ↦ YMinus t.1 (k + 1)) <;>
      simp [hY, hM, hP, hN]
  have h2 : (∑' t : WellLabelledTree 0, if YPlus t.1 1 = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t * (if YMinus t.1 (0 + 1) = (a, b, c) then 1 else 0) else 0) =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c)} := by
    rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun t ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Nat.zero_add]
    by_cases hY : YPlus t.1 1 = (p, q, r) <;> by_cases hM : YMinus t.1 1 = (a, b, c) <;>
      simp [hY, hM]
  have h3 : (∑' t : WellLabelledTree 0, if YPlus t.1 1 = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t * ((if P_plus (fun k ↦ YPlus t.1 (1 + 1 + k)) then 1 else 0) *
        (if YMinus t.1 (0 + 1) = (a, b, c) then 1 else 0)) else 0) =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
          P_plus (fun k ↦ YPlus t.1 (k + 2))} := by
    rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun t ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, show ∀ k, 1 + 1 + k = k + 2 by intro; omega,
      Nat.zero_add]
    by_cases hY : YPlus t.1 1 = (p, q, r) <;> by_cases hM : YMinus t.1 1 = (a, b, c) <;>
      by_cases hP : P_plus (fun k ↦ YPlus t.1 (k + 2)) <;>
      simp [hY, hM, hP]
  have h4 : (∑' t : WellLabelledTree 0, if YPlus t.1 1 = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t * ((if YMinus t.1 (0 + 1) = (a, b, c) then 1 else 0) *
        (if P_minus (fun k ↦ YMinus t.1 (k + 1)) then 1 else 0)) else 0) =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
          P_minus (fun k ↦ YMinus t.1 (k + 1))} := by
    rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun t ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Nat.zero_add]
    by_cases hY : YPlus t.1 1 = (p, q, r) <;> by_cases hM : YMinus t.1 1 = (a, b, c) <;>
      by_cases hN : P_minus (fun k ↦ YMinus t.1 (k + 1)) <;>
      simp [hY, hM, hN]
  have hAeq : (∑' t : WellLabelledTree 0, if YPlus t.1 1 = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t else 0) =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 1 = (p, q, r)} := by
    rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun t ↦ ?_
    simp [Set.indicator_apply, Set.mem_ofPred_eq]
  have hBeq : (∑' t : WellLabelledTree 0, if YPlus t.1 1 = (p, q, r) then
      bgwLaw ξ η hξ₁ hξm 0 t * if P_plus (fun k ↦ YPlus t.1 (1 + 1 + k)) then 1 else 0 else 0) =
      (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ P_plus (fun k ↦ YPlus t.1 (k + 2))} := by
    rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun t ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, show ∀ k, 1 + 1 + k = k + 2 by intro; omega]
    by_cases hY : YPlus t.1 1 = (p, q, r) <;>
      by_cases hP : P_plus (fun k ↦ YPlus t.1 (k + 2)) <;> simp [hY, hP]
  rw [h1, h4, hAeq, hBeq] at hind₁
  rw [h3, h2, hAeq, hBeq] at hind₂
  let A : ℝ≥0∞ := (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | YPlus t.1 1 = (p, q, r)}
  let B : ℝ≥0∞ := (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
    {t | YPlus t.1 1 = (p, q, r) ∧ P_plus (fun k ↦ YPlus t.1 (k + 2))}
  change _ * A = B * _ at hind₁
  change _ * A = B * _ at hind₂
  by_cases hB0 : B = 0
  · have hL0 : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
          P_plus (fun k ↦ YPlus t.1 (k + 2)) ∧ P_minus (fun k ↦ YMinus t.1 (k + 1))} = 0 :=
      le_antisymm (((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure.mono fun _ h ↦ by
        simp only [Set.mem_ofPred_eq] at h ⊢; exact ⟨h.1, h.2.2.1⟩).trans hB0.le) bot_le
    have hR0 : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
          P_plus (fun k ↦ YPlus t.1 (k + 2))} = 0 :=
      le_antisymm (((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure.mono fun _ h ↦ by
        simp only [Set.mem_ofPred_eq] at h ⊢; exact ⟨h.1, h.2.2⟩).trans hB0.le) bot_le
    rw [hL0, hR0, zero_mul, zero_mul]
  · have hA_pos : A ≠ 0 := fun hA0 ↦ hB0 (le_antisymm
      (((bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure.mono fun _ h ↦ by
        simp only [Set.mem_ofPred_eq] at h ⊢; exact h.1).trans hA0.le) bot_le)
    have hA_ne_top : A ≠ ⊤ := ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne
    have hB_ne_top : B ≠ ⊤ := ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne
    let X₁ : ℝ≥0∞ := (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
      {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
        P_plus (fun k ↦ YPlus t.1 (k + 2)) ∧ P_minus (fun k ↦ YMinus t.1 (k + 1))}
    let X₂ : ℝ≥0∞ := (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
      {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c)}
    let Y₁ : ℝ≥0∞ := (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
      {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
        P_plus (fun k ↦ YPlus t.1 (k + 2))}
    let Y₂ : ℝ≥0∞ := (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
      {t | YPlus t.1 1 = (p, q, r) ∧ YMinus t.1 1 = (a, b, c) ∧
        P_minus (fun k ↦ YMinus t.1 (k + 1))}
    change X₁ * A = B * Y₂ at hind₁
    change Y₁ * A = B * X₂ at hind₂
    change X₁ * X₂ = Y₁ * Y₂
    have hmul : (X₁ * X₂) * (B * A) = (Y₁ * Y₂) * (B * A) := by
      calc (X₁ * X₂) * (B * A) = (X₁ * A) * (B * X₂) := ennreal_mul4_comm_assoc X₁ X₂ B A
        _ = (B * Y₂) * (Y₁ * A) := by rw [hind₁, hind₂]
        _ = (Y₁ * A) * (B * Y₂) := mul_comm (B * Y₂) (Y₁ * A)
        _ = (Y₁ * Y₂) * (B * A) := (ennreal_mul4_comm_assoc Y₁ Y₂ B A).symm
    exact (ENNReal.mul_left_inj (mul_ne_zero hB0 hA_pos)
      (ENNReal.mul_ne_top hB_ne_top hA_ne_top)).mp hmul

end Papers.arxiv_2611_12525



