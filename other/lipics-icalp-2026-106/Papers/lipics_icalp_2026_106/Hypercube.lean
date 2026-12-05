module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianna Hambardzumyan, Konstantin Myasnikov,
   Artur Riazanov, Morgan Shirley, and Adi Shraibman, "Spiky Rank and Its Applications to Rigidity
   and Circuits", lipics-icalp-2026-106, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.lipics_icalp_2026_106.Basic
public import Papers.lipics_icalp_2026_106.Framework
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit Lower Bound for the Hamming-Distance-1 Matrix (Section 6.2)

This module instantiates the general lower-bound framework (`Framework.lean`) to prove the
explicit spiky-rank bounds for the Hamming-distance-1 matrix `HD_1^n` of Section 6.2:

- **Lemma 39 (`hypercube_ordered_edges_le`)**: Every subset `V` of the `n`-dimensional Boolean
  hypercube induces at most `(1/2) |V| log₂ |V|` undirected edges (equivalently, at most
  `|V| log₂ |V|` ordered adjacent pairs).
- **Theorem 8 (`spikyRank_hd1_ge`, `spikyRank_hd1_le`, `blockyRank_hd1_le`)**: For all `n : ℕ`,
  the Hamming-distance-1 matrix `HD_1^n` satisfies `√n / 12 ≤ spr(HD_1^n) ≤ br(HD_1^n) ≤ n`.
-/

public section

namespace Papers.lipics_icalp_2026_106

open Matrix SimpleGraph
open scoped BigOperators Matrix

section Hypercube

/-- The Hamming-distance-1 matrix `HD_1^n` on `{0, 1}ⁿ × {0, 1}ⁿ` (Section 6.2), defined as the
real adjacency matrix of `SimpleGraph.hypercubeGraph n`. -/
@[expose] noncomputable def hd1Matrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  (SimpleGraph.hypercubeGraph n).adjMatrix ℝ

/-- Elementary binary-entropy inequality used in the inductive proof of Lemma 39:
for `0 ≤ a ≤ b`, `a log₂ a + b log₂ b + 2 a ≤ (a + b) log₂ (a + b)`. -/
private theorem entropy_step_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.logb 2 a + b * Real.logb 2 b + 2 * a ≤ (a + b) * Real.logb 2 (a + b) := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hab_pos : 0 < a + b := by linarith
  have h1 : a ≤ a * Real.logb 2 ((a + b) / a) := by
    have hge2 : (2 : ℝ) ≤ (a + b) / a := by
      rw [le_div_iff₀ ha_pos]; linarith
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((a + b) / a) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2
    nlinarith
  have h2 : a ≤ b * Real.logb 2 ((a + b) / b) := by
    set t : ℝ := a / b
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr hab
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
    have h2t : (2 : ℝ) ^ t ≤ 1 + t := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      linarith
    have ht_le_log : t ≤ Real.logb 2 (1 + t) := by
      calc t = Real.logb 2 ((2 : ℝ) ^ t) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
        _ ≤ Real.logb 2 (1 + t) :=
            Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) t) h2t
    have h1t : 1 + t = (a + b) / b := by simp only [t]; field_simp; ring
    rw [h1t] at ht_le_log
    have hmul := mul_le_mul_of_nonneg_left ht_le_log hb_pos.le
    have hba : b * t = a := by simp only [t]; field_simp
    linarith
  rw [Real.logb_div hab_pos.ne' ha_pos.ne'] at h1
  rw [Real.logb_div hab_pos.ne' hb_pos.ne'] at h2
  linarith

/-- **Lemma 39**: Any subset `V` of `{0, 1}ⁿ` contains at most `|V| log₂ |V|` ordered adjacent
pairs in `hypercubeGraph n` (equivalently, at most `(1/2) |V| log₂ |V|` undirected edges). -/
theorem hypercube_ordered_edges_le :
    ∀ (n : ℕ) (V : Finset (Fin n → Bool)),
      (((V ×ˢ V).filter fun p => (SimpleGraph.hypercubeGraph n).Adj p.1 p.2).card : ℝ) ≤
        (V.card : ℝ) * Real.logb 2 (V.card : ℝ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro V
    have hemp : (V ×ˢ V).filter (fun p => (SimpleGraph.hypercubeGraph 0).Adj p.1 p.2) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hadj
      rw [SimpleGraph.hypercubeGraph_adj] at hadj
      rcases hadj with ⟨i, _⟩
      exact i.elim0
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    by_cases hV : V.card = 0
    · simp [hV]
    · have hV1 : (1 : ℝ) ≤ (V.card : ℝ) := by
        have : 1 ≤ V.card := Nat.pos_of_ne_zero hV
        exact_mod_cast this
      exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hV1)
  | succ n ih =>
    intro V
    let V₀ : Finset (Fin n → Bool) := (V.filter fun x => x 0 = false).image Fin.tail
    let V₁ : Finset (Fin n → Bool) := (V.filter fun x => x 0 = true).image Fin.tail
    have hcard0 : V₀.card = (V.filter fun x => x 0 = false).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hx0 : x 0 = false := (Finset.mem_filter.mp hx).2
      have hy0 : y 0 = false := (Finset.mem_filter.mp hy).2
      funext i
      refine Fin.cases ?_ (fun j => congrFun hxy j) i
      rw [hx0, hy0]
    have hcard1 : V₁.card = (V.filter fun x => x 0 = true).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hx0 : x 0 = true := (Finset.mem_filter.mp hx).2
      have hy0 : y 0 = true := (Finset.mem_filter.mp hy).2
      funext i
      refine Fin.cases ?_ (fun j => congrFun hxy j) i
      rw [hx0, hy0]
    have hVcard : V.card = V₀.card + V₁.card := by
      rw [hcard0, hcard1]
      have hdisj : Disjoint (V.filter fun x => x 0 = false) (V.filter fun x => x 0 = true) := by
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; exact Bool.noConfusion b
      have hunion : (V.filter fun x => x 0 = false) ∪ (V.filter fun x => x 0 = true) = V := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        cases hx0 : x 0 <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    let E := (V ×ˢ V).filter fun p => (SimpleGraph.hypercubeGraph (n + 1)).Adj p.1 p.2
    let E00 := E.filter fun p => p.1 0 = false ∧ p.2 0 = false
    let E11 := E.filter fun p => p.1 0 = true ∧ p.2 0 = true
    let E01 := E.filter fun p => p.1 0 = false ∧ p.2 0 = true
    let E10 := E.filter fun p => p.1 0 = true ∧ p.2 0 = false
    have hE_sub : E ⊆ (E00 ∪ E11) ∪ (E01 ∪ E10) := by
      intro p hp
      cases h1 : p.1 0 <;> cases h2 : p.2 0
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
    have hE00_le : E00.card ≤
        ((V₀ ×ˢ V₀).filter fun q => (SimpleGraph.hypercubeGraph n).Adj q.1 q.2).card := by
      refine Finset.card_le_card_of_injOn (fun p => (Fin.tail p.1, Fin.tail p.2)) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpE := Finset.mem_filter.mp hp'.1
        have hpV := Finset.mem_product.mp hpE.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_image_of_mem Fin.tail (Finset.mem_filter.mpr ⟨hpV.1, hp'.2.1⟩)
        · exact Finset.mem_image_of_mem Fin.tail (Finset.mem_filter.mpr ⟨hpV.2, hp'.2.2⟩)
        · rw [SimpleGraph.hypercubeGraph_adj] at hpE ⊢
          rcases hpE.2 with ⟨i, hne, hrest⟩
          refine i.cases (fun hne hrest => ?_) (fun j hne hrest => ?_) hne hrest
          · rw [hp'.2.1, hp'.2.2] at hne; exact absurd rfl hne
          · exact ⟨j, hne, fun k hk => hrest k.succ (by simpa using hk)⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have ht1 : Fin.tail p₁.1 = Fin.tail p₂.1 := congrArg Prod.fst hEq
        have ht2 : Fin.tail p₁.2 = Fin.tail p₂.2 := congrArg Prod.snd hEq
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · refine Fin.cases ?_ (fun j => congrFun ht1 j) i
          rw [h1.1, h2.1]
        · refine Fin.cases ?_ (fun j => congrFun ht2 j) i
          rw [h1.2, h2.2]
    have hE11_le : E11.card ≤
        ((V₁ ×ˢ V₁).filter fun q => (SimpleGraph.hypercubeGraph n).Adj q.1 q.2).card := by
      refine Finset.card_le_card_of_injOn (fun p => (Fin.tail p.1, Fin.tail p.2)) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpE := Finset.mem_filter.mp hp'.1
        have hpV := Finset.mem_product.mp hpE.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_image_of_mem Fin.tail (Finset.mem_filter.mpr ⟨hpV.1, hp'.2.1⟩)
        · exact Finset.mem_image_of_mem Fin.tail (Finset.mem_filter.mpr ⟨hpV.2, hp'.2.2⟩)
        · rw [SimpleGraph.hypercubeGraph_adj] at hpE ⊢
          rcases hpE.2 with ⟨i, hne, hrest⟩
          refine i.cases (fun hne hrest => ?_) (fun j hne hrest => ?_) hne hrest
          · rw [hp'.2.1, hp'.2.2] at hne; exact absurd rfl hne
          · exact ⟨j, hne, fun k hk => hrest k.succ (by simpa using hk)⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have ht1 : Fin.tail p₁.1 = Fin.tail p₂.1 := congrArg Prod.fst hEq
        have ht2 : Fin.tail p₁.2 = Fin.tail p₂.2 := congrArg Prod.snd hEq
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · refine Fin.cases ?_ (fun j => congrFun ht1 j) i
          rw [h1.1, h2.1]
        · refine Fin.cases ?_ (fun j => congrFun ht2 j) i
          rw [h1.2, h2.2]
    have hE01_le : E01.card ≤ min V₀.card V₁.card := by
      have hsub_inter : E01.card ≤ (V₀ ∩ V₁).card := by
        refine Finset.card_le_card_of_injOn (fun p => Fin.tail p.1) ?_ ?_
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hpE := Finset.mem_filter.mp hp'.1
          have hpV := Finset.mem_product.mp hpE.1
          have htail : Fin.tail p.1 = Fin.tail p.2 := by
            rw [SimpleGraph.hypercubeGraph_adj] at hpE
            rcases hpE.2 with ⟨i, _, hrest⟩
            have hi0 : i = 0 := by
              by_contra hne
              have h0 := hrest 0 (Ne.symm hne)
              rw [hp'.2.1, hp'.2.2] at h0
              exact Bool.noConfusion h0
            subst hi0
            funext j
            exact hrest j.succ (Fin.succ_ne_zero j)
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · exact Finset.mem_image_of_mem Fin.tail (Finset.mem_filter.mpr ⟨hpV.1, hp'.2.1⟩)
          · dsimp only
            rw [htail]
            exact Finset.mem_image_of_mem Fin.tail (Finset.mem_filter.mpr ⟨hpV.2, hp'.2.2⟩)
        · intro p₁ hp₁ p₂ hp₂ hEq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have ht1 : Fin.tail p₁.1 = Fin.tail p₁.2 := by
            have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
            rw [SimpleGraph.hypercubeGraph_adj] at hadj
            rcases hadj with ⟨i, _, hrest⟩
            have hi0 : i = 0 := by
              by_contra hne
              have h0 := hrest 0 (Ne.symm hne); rw [h1.1, h1.2] at h0; exact Bool.noConfusion h0
            subst hi0; funext j; exact hrest j.succ (Fin.succ_ne_zero j)
          have ht2 : Fin.tail p₂.1 = Fin.tail p₂.2 := by
            have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
            rw [SimpleGraph.hypercubeGraph_adj] at hadj
            rcases hadj with ⟨i, _, hrest⟩
            have hi0 : i = 0 := by
              by_contra hne
              have h0 := hrest 0 (Ne.symm hne); rw [h2.1, h2.2] at h0; exact Bool.noConfusion h0
            subst hi0; funext j; exact hrest j.succ (Fin.succ_ne_zero j)
          refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · refine Fin.cases ?_ (fun j => congrFun hEq j) i; rw [h1.1, h2.1]
          · refine Fin.cases ?_ (fun j => ?_) i
            · rw [h1.2, h2.2]
            · change Fin.tail p₁.2 j = Fin.tail p₂.2 j
              rw [← congrFun ht1 j, ← congrFun ht2 j]
              exact congrFun hEq j
      exact hsub_inter.trans (le_min (Finset.card_le_card Finset.inter_subset_left)
        (Finset.card_le_card Finset.inter_subset_right))
    have hE10_le : E10.card ≤ min V₀.card V₁.card := by
      have hcard_eq : E10.card = E01.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_)
          (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ?_)
        · have hp' := Finset.mem_filter.mp hp
          have hpE := Finset.mem_filter.mp hp'.1
          have hpV := Finset.mem_product.mp hpE.1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpV.2, hpV.1⟩, hpE.2.symm⟩,
              hp'.2.2, hp'.2.1⟩
        · have hp' := Finset.mem_filter.mp hp
          have hpE := Finset.mem_filter.mp hp'.1
          have hpV := Finset.mem_product.mp hpE.1
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpV.2, hpV.1⟩, hpE.2.symm⟩,
              hp'.2.2, hp'.2.1⟩, rfl⟩
      rw [hcard_eq]
      exact hE01_le
    have hE_nat : E.card ≤
        ((V₀ ×ˢ V₀).filter fun q => (SimpleGraph.hypercubeGraph n).Adj q.1 q.2).card +
        ((V₁ ×ˢ V₁).filter fun q => (SimpleGraph.hypercubeGraph n).Adj q.1 q.2).card +
        2 * min V₀.card V₁.card := by
      have h1 : E.card ≤ E00.card + E11.card + (E01.card + E10.card) := by
        calc E.card ≤ ((E00 ∪ E11) ∪ (E01 ∪ E10)).card := Finset.card_le_card hE_sub
          _ ≤ (E00 ∪ E11).card + (E01 ∪ E10).card := Finset.card_union_le _ _
          _ ≤ (E00.card + E11.card) + (E01.card + E10.card) :=
              Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      omega
    have hE_real : (E.card : ℝ) ≤
        (V₀.card : ℝ) * Real.logb 2 (V₀.card : ℝ) +
        (V₁.card : ℝ) * Real.logb 2 (V₁.card : ℝ) +
        2 * min (V₀.card : ℝ) (V₁.card : ℝ) := by
      have h1 : (E.card : ℝ) ≤
          (((V₀ ×ˢ V₀).filter fun q => (SimpleGraph.hypercubeGraph n).Adj q.1 q.2).card : ℝ) +
          (((V₁ ×ˢ V₁).filter fun q => (SimpleGraph.hypercubeGraph n).Adj q.1 q.2).card : ℝ) +
          2 * (min V₀.card V₁.card : ℕ) := by exact_mod_cast hE_nat
      have hmin : ((min V₀.card V₁.card : ℕ) : ℝ) = min (V₀.card : ℝ) (V₁.card : ℝ) := by
        simp [Nat.cast_min]
      rw [hmin] at h1
      linarith [ih V₀, ih V₁]
    have hVreal : (V.card : ℝ) = (V₀.card : ℝ) + (V₁.card : ℝ) := by exact_mod_cast hVcard
    rw [hVreal]
    rcases le_total (V₀.card : ℝ) (V₁.card : ℝ) with hle | hle
    · rw [min_eq_left hle] at hE_real
      exact hE_real.trans (entropy_step_le (Nat.cast_nonneg _) hle)
    · rw [min_eq_right hle] at hE_real
      have hstep := entropy_step_le (Nat.cast_nonneg V₁.card) hle
      rw [add_comm (V₁.card : ℝ) (V₀.card : ℝ)] at hstep
      linarith

/-- Upper bound for `HD_1^n`: `br(HD_1^n) ≤ n`, via decomposing `HD_1^n` into the `n`
coordinate-flip permutation matrices (each of which is blocky). -/
theorem blockyRank_hd1_le (n : ℕ) : blockyRank (hd1Matrix n) ≤ n := by
  classical
  let P : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℝ := fun i =>
    Matrix.of fun x y => if y = Function.update x i (!x i) then 1 else 0
  have hP_blocky : ∀ i : Fin n, IsBlocky (P i) := by
    intro i
    let e := Fintype.equivFin (Fin n → Bool)
    refine ⟨Fintype.card (Fin n → Bool),
      fun l => {e.symm l},
      fun l => {Function.update (e.symm l) i (!(e.symm l i))}, ?_, ?_, fun x y => ?_⟩
    · intro a b hab
      exact Set.disjoint_singleton.mpr fun h => hab (e.symm.injective h)
    · intro a b hab
      refine Set.disjoint_singleton.mpr fun h => hab (e.symm.injective ?_)
      funext j
      by_cases hj : j = i
      · subst hj
        have h1 := congrFun h j
        simp only [Function.update_self] at h1
        cases ha : e.symm a j <;> cases hb : e.symm b j <;> simp [ha, hb] at h1 ⊢
      · have h1 := congrFun h j
        simpa [Function.update_of_ne hj] using h1
    · simp only [P, Matrix.of_apply, Set.mem_singleton_iff]
      by_cases hxy : y = Function.update x i (!x i)
      · have hex : ∃ l, x = e.symm l ∧ y = Function.update (e.symm l) i (!(e.symm l i)) :=
          ⟨e x, (e.symm_apply_apply x).symm, by simpa [e.symm_apply_apply] using hxy⟩
        split_ifs; rfl
      · have hnex : ¬ ∃ l, x = e.symm l ∧ y = Function.update (e.symm l) i (!(e.symm l i)) := by
          rintro ⟨l, rfl, hy⟩; exact hxy hy
        split_ifs; rfl
  have hsum : hd1Matrix n = ∑ i : Fin n, (1 : ℝ) • P i := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [hd1Matrix, SimpleGraph.adjMatrix_apply, one_smul, P, Matrix.of_apply]
    by_cases hadj : (SimpleGraph.hypercubeGraph n).Adj x y
    · simp only [hadj, ↓reduceIte]
      rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not] at hadj
      rcases hadj with ⟨i₀, hi₀⟩
      symm
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hji
        have hne : y ≠ Function.update x j (!x j) := by
          intro h
          have h1 := congrFun (hi₀.symm.trans h) i₀
          simp only [Function.update_self, Function.update_of_ne hji.symm] at h1
          cases hx : x i₀ <;> simp [hx] at h1
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · simp only [hadj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : y ≠ Function.update x j (!x j) := by
        intro h
        exact hadj (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, h⟩)
      simp [hne]
  exact Nat.sInf_le ⟨fun _ => 1, P, hP_blocky, hsum⟩

theorem spikyRank_hd1_le (n : ℕ) : spikyRank (hd1Matrix n) ≤ n :=
  (spikyRank_le_blockyRank _).trans (blockyRank_hd1_le n)

/-- **Theorem 8**: For all `n : ℕ`, the Hamming-distance-1 matrix `HD_1^n` on `{0, 1}ⁿ × {0, 1}ⁿ`
satisfies `spr(HD_1^n) ≥ √n / 12`. -/
theorem spikyRank_hd1_ge (n : ℕ) :
    Real.sqrt n / 12 ≤ (spikyRank (hd1Matrix n) : ℝ) := by
  classical
  by_cases hsmall : n < 16
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · have hne0 : hd1Matrix n ≠ 0 := by
        intro h0
        let x : Fin n → Bool := fun _ => false
        let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
        let y : Fin n → Bool := Function.update x i₀ true
        have hadj : (SimpleGraph.hypercubeGraph n).Adj x y :=
          SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i₀, by simp [x, y]⟩
        have h1 : hd1Matrix n x y = 1 := by
          simp only [hd1Matrix, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]
        rw [h0] at h1
        simp at h1
      have hspr1 : 1 ≤ spikyRank (hd1Matrix n) := by
        by_contra hlt
        have h0 : spikyRank (hd1Matrix n) = 0 := by omega
        rcases (spikyRank_le_iff (M := hd1Matrix n) (r := 0)).mp h0.le with ⟨S, _, hsum⟩
        exact hne0 (by simpa using hsum)
      have hsqrt_le : Real.sqrt n ≤ 4 := by
        have hsq : Real.sqrt n ^ 2 ≤ (4 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]
          have : (n : ℝ) ≤ 16 := by exact_mod_cast (by omega : n ≤ 16)
          linarith
        nlinarith [Real.sqrt_nonneg n]
      have hspr_r : (1 : ℝ) ≤ (spikyRank (hd1Matrix n) : ℝ) := by exact_mod_cast hspr1
      linarith
  have hn16 : 16 ≤ n := by omega
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt n := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hsq : (4 : ℝ) ^ 2 ≤ Real.sqrt n ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
    nlinarith [Real.sqrt_nonneg n]
  have hN_eq : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hN_pos : 0 < Fintype.card (Fin n → Bool) := by rw [hN_eq]; positivity
  have hspar : sparsity (hd1Matrix n) = n * 2 ^ n := by
    rw [sparsity_eq_sum]
    have hrow : ∀ x : Fin n → Bool,
        (Finset.univ.filter fun y => hd1Matrix n x y ≠ 0).card = n := by
      intro x
      have heq : (Finset.univ.filter fun y => hd1Matrix n x y ≠ 0) =
          (SimpleGraph.hypercubeGraph n).neighborFinset x := by
        ext y
        simp [hd1Matrix, SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset]
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_hypercubeGraph]
    simp [hrow, hN_eq, mul_comm]
  set s : ℝ := (2 : ℝ) ^ (Real.sqrt n)
  set k : ℝ := Real.sqrt n + 1
  set D : ℝ := (2 : ℝ) ^ (n - 2)
  set γ : ℝ := 1 / 2
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hk_pos : 0 < k := by linarith
  have hD_pos : 0 < D := by positivity
  have hγ_pos : 0 < γ := by norm_num
  have hthin : ∀ (S T : Finset (Fin n → Bool)), (S.card : ℝ) ≤ s → (T.card : ℝ) ≤ s →
      (sparsity ((hd1Matrix n).submatrix (Subtype.val : S → _) (Subtype.val : T → _)) : ℝ) ≤
        k * ((S.card : ℝ) + (T.card : ℝ)) := by
    intro S T hS hT
    let U : Finset (Fin n → Bool) := S ∪ T
    have hsp_le :
        sparsity ((hd1Matrix n).submatrix (Subtype.val : S → _) (Subtype.val : T → _)) ≤
        ((U ×ˢ U).filter fun p => (SimpleGraph.hypercubeGraph n).Adj p.1 p.2).card := by
      rw [sparsity_eq_card_filter]
      refine Finset.card_le_card_of_injOn (fun q : S × T => (q.1.1, q.2.1)) ?_ ?_
      · intro q hq
        have hq' := (Finset.mem_filter.mp hq).2
        simp only [Matrix.submatrix_apply, hd1Matrix, SimpleGraph.adjMatrix_apply] at hq'
        have hadj : (SimpleGraph.hypercubeGraph n).Adj q.1.1 q.2.1 := by
          by_contra hna; simp only [hna, ↓reduceIte] at hq'; exact hq' rfl
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_union_left T q.1.2, Finset.mem_union_right S q.2.2⟩,
            hadj⟩
      · intro q₁ _ q₂ _ h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    have hsp_r :
        (sparsity ((hd1Matrix n).submatrix (Subtype.val : S → _) (Subtype.val : T → _)) : ℝ) ≤
        (U.card : ℝ) * Real.logb 2 (U.card : ℝ) :=
      (Nat.cast_le.mpr hsp_le).trans (hypercube_ordered_edges_le n U)
    by_cases hU0 : U.card = 0
    · have h0 :
          (sparsity ((hd1Matrix n).submatrix (Subtype.val : S → _) (Subtype.val : T → _)) : ℝ) ≤
            0 := by
        simpa [hU0] using hsp_r
      exact h0.trans (by positivity)
    · have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU0)
      have hU_le_sum : (U.card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ) := by
        exact_mod_cast Finset.card_union_le S T
      have hU_le_2s : (U.card : ℝ) ≤ 2 * s := by linarith
      have hlog_le : Real.logb 2 (U.card : ℝ) ≤ k := by
        calc Real.logb 2 (U.card : ℝ)
            ≤ Real.logb 2 (2 * s) := Real.logb_le_logb_of_le (by norm_num) hU_pos hU_le_2s
          _ = Real.logb 2 2 + Real.logb 2 s := Real.logb_mul (by norm_num) hs_pos.ne'
          _ = 1 + Real.sqrt n := by
              rw [Real.logb_self_eq_one (by norm_num),
                Real.logb_rpow (by norm_num) (by norm_num)]
          _ = k := by ring
      calc (sparsity ((hd1Matrix n).submatrix (Subtype.val : S → _) (Subtype.val : T → _)) : ℝ)
          ≤ (U.card : ℝ) * Real.logb 2 (U.card : ℝ) := hsp_r
        _ ≤ (U.card : ℝ) * k := mul_le_mul_of_nonneg_left hlog_le hU_pos.le
        _ ≤ ((S.card : ℝ) + (T.card : ℝ)) * k := mul_le_mul_of_nonneg_right hU_le_sum hk_pos.le
        _ = k * ((S.card : ℝ) + (T.card : ℝ)) := mul_comm _ _
  have hmatch : ∀ M' : Matrix (Fin n → Bool) (Fin n → Bool) ℝ,
      (∀ x y, M' x y = hd1Matrix n x y ∨ M' x y = 0) →
      (sparsity (hd1Matrix n - M') : ℝ) ≤ γ * (sparsity (hd1Matrix n) : ℝ) →
      ∃ (S T : Finset (Fin n → Bool)) (π : S ≃ T), D ≤ (S.card : ℝ) ∧
        ∀ x y : S, M' x.1 (π y).1 ≠ 0 ↔ x = y := by
    intro M' hM'_sub hM'_diff
    have hM'_spar : n * 2 ^ (n - 1) ≤ sparsity M' := by
      have hsub_add : sparsity (hd1Matrix n) ≤ sparsity (hd1Matrix n - M') + sparsity M' := by
        rw [sparsity_eq_card_filter, sparsity_eq_card_filter, sparsity_eq_card_filter]
        have hsub :
            (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
              hd1Matrix n p.1 p.2 ≠ 0) ⊆
            (Finset.univ.filter fun p => (hd1Matrix n - M') p.1 p.2 ≠ 0) ∪
            (Finset.univ.filter fun p => M' p.1 p.2 ≠ 0) := by
          intro p hp
          have hne := (Finset.mem_filter.mp hp).2
          by_cases h0 : M' p.1 p.2 = 0
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h0, hne]⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hdiff_nat : 2 * sparsity (hd1Matrix n - M') ≤ n * 2 ^ n := by
        have hr : (sparsity (hd1Matrix n - M') : ℝ) ≤ (1 / 2 : ℝ) * ((n * 2 ^ n : ℕ) : ℝ) := by
          simpa [γ, hspar] using hM'_diff
        have hr2 : ((2 * sparsity (hd1Matrix n - M') : ℕ) : ℝ) ≤ ((n * 2 ^ n : ℕ) : ℝ) := by
          push_cast at hr ⊢; linarith
        exact_mod_cast hr2
      have h2n : n * 2 ^ n = 2 * (n * 2 ^ (n - 1)) := by
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        rw [this]; ring
      rw [hspar, h2n] at hsub_add
      rw [h2n] at hdiff_nat
      omega
    let flip : Fin n → (Fin n → Bool) → (Fin n → Bool) := fun i x => Function.update x i (!x i)
    let U : Fin n → Finset (Fin n → Bool) := fun i =>
      Finset.univ.filter fun x => M' x (flip i x) ≠ 0
    have hsum_U : sparsity M' ≤ ∑ i : Fin n, (U i).card := by
      rw [sparsity_eq_card_filter]
      have hsub : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => M' p.1 p.2 ≠ 0) ⊆
          (Finset.univ : Finset (Fin n)).biUnion fun i => (U i).image fun x => (x, flip i x) := by
        intro p hp
        have hM'ne : M' p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
        have hhd_ne : hd1Matrix n p.1 p.2 ≠ 0 := by
          rcases hM'_sub p.1 p.2 with h | h
          · rwa [← h]
          · exact absurd h hM'ne
        have hadj : (SimpleGraph.hypercubeGraph n).Adj p.1 p.2 := by
          by_contra hna
          simp only [hd1Matrix, SimpleGraph.adjMatrix_apply, hna, ↓reduceIte] at hhd_ne
          exact hhd_ne rfl
        rcases SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj with ⟨i, hi⟩
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ?_⟩
        refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [flip, hi] using hM'ne
        · exact Prod.ext rfl hi.symm
      calc (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => M' p.1 p.2 ≠ 0).card
          ≤ ((Finset.univ : Finset (Fin n)).biUnion fun i =>
              (U i).image fun x => (x, flip i x)).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin n, ((U i).image fun x => (x, flip i x)).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin n, (U i).card := Finset.sum_le_sum fun i _ => Finset.card_image_le
    have hex_i : ∃ i₀ : Fin n, 2 ^ (n - 1) ≤ (U i₀).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ i : Fin n, (U i).card < ∑ _i : Fin n, 2 ^ (n - 1) := by
        refine Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i _ => hall i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
      omega
    rcases hex_i with ⟨i₀, hi₀⟩
    let S₀ := (U i₀).filter fun x => x i₀ = false
    let S₁ := (U i₀).filter fun x => x i₀ = true
    have hsplit : (U i₀).card = S₀.card + S₁.card := by
      have hdisj : Disjoint S₀ S₁ := by
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; exact Bool.noConfusion b
      have hunion : S₀ ∪ S₁ = U i₀ := by
        ext x; simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]
        cases hx : x i₀ <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hhalf : ∃ (b : Bool) (S : Finset (Fin n → Bool)),
        S ⊆ U i₀ ∧ (∀ x ∈ S, x i₀ = b) ∧ 2 ^ (n - 2) ≤ S.card := by
      have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      by_cases h0 : 2 ^ (n - 2) ≤ S₀.card
      · exact ⟨false, S₀, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, h0⟩
      · exact ⟨true, S₁, Finset.filter_subset _ _,
          fun x hx => (Finset.mem_filter.mp hx).2, by omega⟩
    rcases hhalf with ⟨b, S, hSU, hSb, hScard⟩
    let T : Finset (Fin n → Bool) := S.image (flip i₀)
    have hflip_inv : ∀ x : Fin n → Bool, flip i₀ (flip i₀ x) = x := by
      intro x; funext j
      by_cases hj : j = i₀
      · subst hj; simp [flip]
      · simp [flip, Function.update_of_ne hj]
    let π : S ≃ T :=
      { toFun := fun x => ⟨flip i₀ x.1, Finset.mem_image_of_mem _ x.2⟩
        invFun := fun y =>
          ⟨flip i₀ y.1, by
            rcases Finset.mem_image.mp y.2 with ⟨x, hxS, hxy⟩
            rw [← hxy, hflip_inv x]
            exact hxS⟩
        left_inv := fun x => Subtype.ext (hflip_inv x.1)
        right_inv := fun y => Subtype.ext (hflip_inv y.1) }
    refine ⟨S, T, π, by simp only [D]; exact_mod_cast hScard, fun x y => ?_⟩
    constructor
    · intro hne
      have hhd : hd1Matrix n x.1 (flip i₀ y.1) ≠ 0 := by
        rcases hM'_sub x.1 (flip i₀ y.1) with h | h
        · rwa [← h]
        · exact absurd h hne
      have hadj : (SimpleGraph.hypercubeGraph n).Adj x.1 (flip i₀ y.1) := by
        by_contra hna
        simp only [hd1Matrix, SimpleGraph.adjMatrix_apply, hna, ↓reduceIte] at hhd
        exact hhd rfl
      rw [SimpleGraph.hypercubeGraph_adj] at hadj
      rcases hadj with ⟨j, _, hrest⟩
      have hji₀ : j = i₀ := by
        by_contra hne_j
        have h0 := hrest i₀ (Ne.symm hne_j)
        have hxb : x.1 i₀ = b := hSb x.1 x.2
        have hyb : y.1 i₀ = b := hSb y.1 y.2
        simp only [flip, Function.update_self, hxb, hyb] at h0
        cases b <;> simp at h0
      rw [hji₀] at hrest
      refine Subtype.ext (funext fun k => ?_)
      by_cases hk : k = i₀
      · subst hk; rw [hSb x.1 x.2, hSb y.1 y.2]
      · have h0 := hrest k hk
        simpa [flip, Function.update_of_ne hk] using h0
    · rintro rfl
      exact (Finset.mem_filter.mp (hSU x.2)).2
  have hmain := spikyRank_ge_of_thin_and_matching (hd1Matrix n) hN_pos hs_pos hk_pos hD_pos hγ_pos
    hthin hmatch
  have hbranch1 : Real.sqrt n / 12 ≤
      γ * (sparsity (hd1Matrix n) : ℝ) / (2 * k * (Fintype.card (Fin n → Bool) : ℝ)) := by
    rw [hspar, hN_eq]
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hsimp : γ * ((n * 2 ^ n : ℕ) : ℝ) / (2 * k * ((2 ^ n : ℕ) : ℝ)) =
        (n : ℝ) / (4 * (Real.sqrt n + 1)) := by
      simp only [γ, k, Nat.cast_mul]
      field_simp
      ring
    rw [hsimp, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    nlinarith
  have hbranch2 : Real.sqrt n / 12 ≤
      Real.logb 2 (D * s / (2 * (Fintype.card (Fin n → Bool) : ℝ))) / 3 := by
    rw [hN_eq]
    have harg : D * s / (2 * ((2 ^ n : ℕ) : ℝ)) = (2 : ℝ) ^ (Real.sqrt n - 3) := by
      have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (2 : ℕ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
        congr 1; omega
      rw [h2n]
      simp only [D, s]
      have hsub : (2 : ℝ) ^ (Real.sqrt n - 3) = (2 : ℝ) ^ (Real.sqrt n) / (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_sub (by norm_num) _ _
      rw [hsub]
      have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      rw [h23]
      field_simp
      ring
    rw [harg, Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  exact (le_min hbranch1 hbranch2).trans hmain

end Hypercube

end Papers.lipics_icalp_2026_106
