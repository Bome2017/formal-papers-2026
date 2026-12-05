module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.ApproxMinCut
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cut Enumeration, Multiobjective Min-Cut, and Feasibility Verification

Formalizes:
* **Theorem 2.2** (enumeration part, `thm:kargercuts`, `main.tex`, L209): deterministic
  branch-and-bound enumeration of all `α`-approximate min-cuts via `s`-`t` min-cut queries
  (with output-sensitive node count `(2|V| + 1) · |output| + 1` and constructive Edmonds–Karp
  instantiation on `ℕ`-weighted graphs).
* **Lemma 1.4** (`lem:multiobj-min-cut`, `main.tex`, L145-148): Armon–Zwick `O(|V|^{2k})` bound
  and polynomial-time enumeration for multiobjective global min-cut.
* **Lemma 1.5** (`lem:verification-to-multiobj-min-cut`, `main.tex`, L150-169): reduction of
  `(𝒯, 𝒬)`-FGC feasibility verification to multiobjective global min-cut.
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut

section CutEnumeration

/-- Deterministic branch-and-bound enumerator over all cuts `R ⊆ Fin n` satisfying a predicate
tested by a subtree feasibility oracle `hasCut S T`, returning `(cuts, nodesVisited)`
(`thm:kargercuts` enumeration, `main.tex`, L209). -/
def enumCutsAux (n : ℕ) (hasCut : Finset (Fin n) → Finset (Fin n) → Bool) :
    (i : ℕ) → (hi : i ≤ n) → Finset (Fin n) → Finset (Fin n) → List (Finset (Fin n)) × ℕ
  | i, hi, S, T =>
      if hlt : i < n then
        if hasCut S T then
          let v : Fin n := ⟨i, hlt⟩
          let r1 := enumCutsAux n hasCut (i + 1) hlt (insert v S) T
          let r2 := enumCutsAux n hasCut (i + 1) hlt S (insert v T)
          (r1.1 ++ r2.1, 1 + r1.2 + r2.2)
        else
          ([], 1)
      else
        if hasCut S T then ([S], 1) else ([], 1)
termination_by i _ _ _ => n - i

/-- Top-level deterministic branch-and-bound cut enumerator. -/
def enumCuts (n : ℕ) (hasCut : Finset (Fin n) → Finset (Fin n) → Bool) :
    List (Finset (Fin n)) × ℕ :=
  enumCutsAux n hasCut 0 (Nat.zero_le n) ∅ ∅

/-- `S` and `T` form a prefix partition of `{v : Fin n | v.val < i}`. -/
private def IsPrefixPart {n : ℕ} (i : ℕ) (S T : Finset (Fin n)) : Prop :=
  Disjoint S T ∧ ∀ v : Fin n, (v ∈ S ∨ v ∈ T) ↔ v.val < i

private lemma enumCutsAux_spec {n : ℕ} {P : Finset (Fin n) → Prop}
    {hasCut : Finset (Fin n) → Finset (Fin n) → Bool}
    (hspec : ∀ S T : Finset (Fin n), Disjoint S T →
      (hasCut S T = true ↔ ∃ R : Finset (Fin n), P R ∧ S ⊆ R ∧ Disjoint R T)) :
    ∀ (d i : ℕ) (hi : i ≤ n) (_hd : n - i = d) (S T : Finset (Fin n))
      (_hpart : IsPrefixPart i S T),
      let res := enumCutsAux n hasCut i hi S T
      (∀ R, R ∈ res.1 ↔ P R ∧ S ⊆ R ∧ Disjoint R T) ∧
        res.1.Nodup ∧
        ((res.1.length = 0 ∧ res.2 = 1) ∨
          (1 ≤ res.1.length ∧ res.2 ≤ (2 * d + 1) * res.1.length)) := by
  intro d
  induction d with
  | zero =>
    intro i hi hd S T hpart
    have hieq : i = n := by omega
    have hnotlt : ¬ i < n := by omega
    have huniq : ∀ R : Finset (Fin n), S ⊆ R → Disjoint R T → R = S := by
      intro R hSR hRT
      ext v
      constructor
      · intro hvR
        have hvlt : v.val < i := hieq ▸ v.isLt
        rcases (hpart.2 v).mpr hvlt with hvS | hvT
        · exact hvS
        · exact absurd hvT (Finset.disjoint_left.mp hRT hvR)
      · exact fun hvS ↦ hSR hvS
    unfold enumCutsAux
    simp only [hnotlt, ↓reduceDIte]
    by_cases htest : hasCut S T = true
    · simp only [htest, ↓reduceIte, List.mem_singleton, List.nodup_singleton, List.length_singleton]
      obtain ⟨R₀, hPR₀, hSR₀, hR₀T⟩ := (hspec S T hpart.1).mp htest
      have hR₀eq : R₀ = S := huniq R₀ hSR₀ hR₀T
      subst hR₀eq
      refine ⟨fun R ↦ ⟨fun h ↦ by subst h; exact ⟨hPR₀, Subset.rfl, hpart.1⟩,
        fun ⟨_, hSR, hRT⟩ ↦ huniq R hSR hRT⟩, trivial, Or.inr ⟨le_rfl, by omega⟩⟩
    · have hfalse : hasCut S T = false := Bool.eq_false_iff.mpr htest
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff,
        List.nodup_nil, List.length_nil]
      refine ⟨fun R ⟨hPR, hSR, hRT⟩ ↦ htest ((hspec S T hpart.1).mpr ⟨R, hPR, hSR, hRT⟩),
        trivial, Or.inl ⟨trivial, trivial⟩⟩
  | succ d ih =>
    intro i hi hd S T hpart
    have hlt : i < n := by omega
    have hd' : n - (i + 1) = d := by omega
    let v : Fin n := ⟨i, hlt⟩
    have hv_notS : v ∉ S := fun hvS ↦ lt_irrefl i ((hpart.2 v).mp (.inl hvS))
    have hv_notT : v ∉ T := fun hvT ↦ lt_irrefl i ((hpart.2 v).mp (.inr hvT))
    have hpart1 : IsPrefixPart (i + 1) (insert v S) T := by
      refine ⟨Finset.disjoint_insert_left.mpr ⟨hv_notT, hpart.1⟩, fun x ↦ ?_⟩
      simp only [Finset.mem_insert]
      constructor
      · rintro ((rfl | hxS) | hxT)
        · exact Nat.lt_succ_self i
        · exact Nat.lt_succ_of_lt ((hpart.2 x).mp (.inl hxS))
        · exact Nat.lt_succ_of_lt ((hpart.2 x).mp (.inr hxT))
      · intro hxlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hxlt with hlt' | heq
        · rcases (hpart.2 x).mpr hlt' with hxS | hxT
          · exact .inl (.inr hxS)
          · exact .inr hxT
        · exact .inl (.inl (Fin.ext heq))
    have hpart2 : IsPrefixPart (i + 1) S (insert v T) := by
      refine ⟨Finset.disjoint_insert_right.mpr ⟨hv_notS, hpart.1⟩, fun x ↦ ?_⟩
      simp only [Finset.mem_insert]
      constructor
      · rintro (hxS | (rfl | hxT))
        · exact Nat.lt_succ_of_lt ((hpart.2 x).mp (.inl hxS))
        · exact Nat.lt_succ_self i
        · exact Nat.lt_succ_of_lt ((hpart.2 x).mp (.inr hxT))
      · intro hxlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hxlt with hlt' | heq
        · rcases (hpart.2 x).mpr hlt' with hxS | hxT
          · exact .inl hxS
          · exact .inr (.inr hxT)
        · exact .inr (.inl (Fin.ext heq))
    unfold enumCutsAux
    simp only [hlt, ↓reduceDIte]
    by_cases htest : hasCut S T = true
    · simp only [htest, ↓reduceIte]
      have ih1 := ih (i + 1) hlt hd' (insert v S) T hpart1
      have ih2 := ih (i + 1) hlt hd' S (insert v T) hpart2
      set r1 := enumCutsAux n hasCut (i + 1) hlt (insert v S) T
      set r2 := enumCutsAux n hasCut (i + 1) hlt S (insert v T)
      have hmem : ∀ R, R ∈ r1.1 ++ r2.1 ↔ P R ∧ S ⊆ R ∧ Disjoint R T := by
        intro R
        rw [List.mem_append, ih1.1 R, ih2.1 R]
        constructor
        · rintro (⟨hPR, hSR, hRT⟩ | ⟨hPR, hSR, hRT⟩)
          · exact ⟨hPR, (Finset.subset_insert v S).trans hSR, hRT⟩
          · exact ⟨hPR, hSR, Disjoint.mono_right (Finset.subset_insert v T) hRT⟩
        · rintro ⟨hPR, hSR, hRT⟩
          by_cases hvR : v ∈ R
          · exact .inl ⟨hPR, Finset.insert_subset_iff.mpr ⟨hvR, hSR⟩, hRT⟩
          · exact .inr ⟨hPR, hSR, Finset.disjoint_insert_right.mpr ⟨hvR, hRT⟩⟩
      have hdisj_list : ∀ R, R ∈ r1.1 → R ∉ r2.1 := by
        intro R hR1 hR2
        have hv1 : v ∈ R := ((ih1.1 R).mp hR1).2.1 (Finset.mem_insert_self v S)
        have hv2 : v ∉ R := Finset.disjoint_right.mp ((ih2.1 R).mp hR2).2.2
          (Finset.mem_insert_self v T)
        exact hv2 hv1
      have hnodup : (r1.1 ++ r2.1).Nodup :=
        List.nodup_append.mpr ⟨ih1.2.1, ih2.2.1, fun a ha b hb hab ↦ hdisj_list a ha (hab ▸ hb)⟩
      obtain ⟨R₀, hPR₀, hSR₀, hR₀T⟩ := (hspec S T hpart.1).mp htest
      have hlen_pos : 1 ≤ (r1.1 ++ r2.1).length :=
        List.length_pos_of_mem ((hmem R₀).mpr ⟨hPR₀, hSR₀, hR₀T⟩)
      have hnodes : 1 + r1.2 + r2.2 ≤ (2 * (d + 1) + 1) * (r1.1 ++ r2.1).length := by
        rw [List.length_append] at hlen_pos ⊢
        rcases ih1.2.2 with ⟨hL1, hN1⟩ | ⟨hL1, hN1⟩ <;>
          rcases ih2.2.2 with ⟨hL2, hN2⟩ | ⟨hL2, hN2⟩
        · omega
        · rw [hL1, hN1]
          nlinarith
        · rw [hL2, hN2]
          nlinarith
        · nlinarith
      exact ⟨hmem, hnodup, Or.inr ⟨hlen_pos, hnodes⟩⟩
    · have hfalse : hasCut S T = false := Bool.eq_false_iff.mpr htest
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff,
        List.nodup_nil, List.length_nil]
      refine ⟨fun R ⟨hPR, hSR, hRT⟩ ↦ htest ((hspec S T hpart.1).mpr ⟨R, hPR, hSR, hRT⟩),
        trivial, Or.inl ⟨trivial, trivial⟩⟩

/-- Correctness, duplicate-freeness, and output-sensitive node bound `(2n + 1) · |output| + 1`
for `enumCuts`. -/
theorem enumCuts_spec {n : ℕ} {P : Finset (Fin n) → Prop}
    {hasCut : Finset (Fin n) → Finset (Fin n) → Bool}
    (hspec : ∀ S T : Finset (Fin n), Disjoint S T →
      (hasCut S T = true ↔ ∃ R : Finset (Fin n), P R ∧ S ⊆ R ∧ Disjoint R T)) :
    let res := enumCuts n hasCut
    (∀ R, R ∈ res.1 ↔ P R) ∧
      res.1.Nodup ∧
      res.2 ≤ (2 * n + 1) * res.1.length + 1 := by
  have hpart0 : IsPrefixPart (n := n) 0 ∅ ∅ := ⟨Finset.disjoint_empty_left _, fun v ↦ by simp⟩
  have h := enumCutsAux_spec hspec n 0 (Nat.zero_le n) (Nat.sub_zero n) ∅ ∅ hpart0
  unfold enumCuts
  refine ⟨fun R ↦ ?_, h.2.1, ?_⟩
  · simpa using h.1 R
  · rcases h.2.2 with ⟨_, hN⟩ | ⟨_, hN⟩ <;> omega

/-- Canonical embedding `Fin n ↪ Fin (n + 2)` preserving `.val`. -/
private def embFin (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨fun u ↦ ⟨u.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma embFin_val {n : ℕ} (u : Fin n) : (embFin n u).val = u.val := rfl

private lemma embFin_ne_src {n : ℕ} (u : Fin n) : embFin n u ≠ ⟨n, by omega⟩ := by
  intro h
  have := congrArg Fin.val h
  simp only [embFin_val] at this
  have := u.isLt
  omega

private lemma embFin_ne_snk {n : ℕ} (u : Fin n) : embFin n u ≠ ⟨n + 1, by omega⟩ := by
  intro h
  have := congrArg Fin.val h
  simp only [embFin_val] at this
  have := u.isLt
  omega

/-- Augmented `(n + 2)`-vertex real-weight matrix with super-source `n` joined to `S` and
super-sink `n + 1` joined to `T` with heavy weight `M`, reducing constrained cut minimization
`min_{S ⊆ R, R ∩ T = ∅} cutWeight W R` to a single `s`-`t` min-cut query. -/
def augSTWeight {n : ℕ} (W : Fin n → Fin n → ℝ) (S T : Finset (Fin n)) (M : ℝ)
    (a b : Fin (n + 2)) : ℝ :=
  if ha : a.val < n then
    if hb : b.val < n then W ⟨a.val, ha⟩ ⟨b.val, hb⟩
    else if b.val = n then (if ⟨a.val, ha⟩ ∈ S then M else 0)
    else (if ⟨a.val, ha⟩ ∈ T then M else 0)
  else if a.val = n then
    if hb : b.val < n then (if ⟨b.val, hb⟩ ∈ S then M else 0) else 0
  else
    if hb : b.val < n then (if ⟨b.val, hb⟩ ∈ T then M else 0) else 0

private lemma augSTWeight_embFin_embFin {n : ℕ} (W : Fin n → Fin n → ℝ)
    (S T : Finset (Fin n)) (M : ℝ) (u v : Fin n) :
    augSTWeight W S T M (embFin n u) (embFin n v) = W u v := by
  unfold augSTWeight
  simp [embFin_val, u.isLt, v.isLt]

private lemma augSTWeight_embFin_snk {n : ℕ} (W : Fin n → Fin n → ℝ)
    (S T : Finset (Fin n)) (M : ℝ) (u : Fin n) :
    augSTWeight W S T M (embFin n u) ⟨n + 1, by omega⟩ = if u ∈ T then M else 0 := by
  unfold augSTWeight
  have hnotlt : ¬ n + 1 < n := by omega
  have hne : n + 1 ≠ n := by omega
  simp only [embFin_val, u.isLt, ↓reduceDIte, hnotlt, hne, ↓reduceIte, Fin.eta]
  by_cases hu : u ∈ T <;> simp [hu]

/-- Single `s`-`t` min-cut equivalence for `augSTWeight`: for `M > realTotalDoubled W`,
`minRealCutBetween (augSTWeight W S T M) src snk ≤ B` iff there exists a cut `R` with
`S ⊆ R`, `Disjoint R T`, and `cutWeight W R ≤ B`. -/
theorem minRealCutBetween_augSTWeight_le_iff {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : ∀ u v, 0 ≤ W u v)
    {S T : Finset (Fin n)}
    {M B : ℝ} (hM : ∑ u : Fin n, ∑ v : Fin n, W u v < M) (hBM : B < M) :
    minRealCutBetween (augSTWeight W S T M) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ≤ B ↔
      ∃ R : Finset (Fin n), S ⊆ R ∧ Disjoint R T ∧ cutWeight W R ≤ B := by
  let src : Fin (n + 2) := ⟨n, by omega⟩
  let snk : Fin (n + 2) := ⟨n + 1, by omega⟩
  have hst : src ≠ snk := by
    intro h
    have hv := congrArg Fin.val h
    change n = n + 1 at hv
    omega
  have hMpos : 0 < M :=
    lt_of_le_of_lt (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hW u v) hM
  have haug_nonneg : ∀ a b, 0 ≤ augSTWeight W S T M a b := by
    intro a b
    unfold augSTWeight
    split_ifs <;> first | exact hW _ _ | exact hMpos.le | exact le_rfl
  constructor
  · intro hle
    obtain ⟨X, hsrcX, hsnkX, hXeq⟩ := exists_cutWeight_eq_minRealCutBetween
      (augSTWeight W S T M) hst
    have hXle : cutWeight (augSTWeight W S T M) X ≤ B := hXeq.le.trans hle
    let R : Finset (Fin n) := Finset.univ.filter fun u ↦ embFin n u ∈ X
    have hSR : S ⊆ R := by
      intro u huS
      by_contra huR
      have huNotX : embFin n u ∉ X := by simpa [R] using huR
      have hterm : M ≤ cutWeight (augSTWeight W S T M) X := by
        unfold cutWeight
        calc
          M = augSTWeight W S T M src (embFin n u) := by
            simp [augSTWeight, src, embFin_val, u.isLt, huS]
          _ ≤ ∑ b ∈ Finset.univ \ X, augSTWeight W S T M src b :=
            Finset.single_le_sum (fun b _ ↦ haug_nonneg src b)
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huNotX⟩)
          _ ≤ ∑ a ∈ X, ∑ b ∈ Finset.univ \ X, augSTWeight W S T M a b :=
            Finset.single_le_sum
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ haug_nonneg a b) hsrcX
      linarith
    have hRT : Disjoint R T := by
      rw [Finset.disjoint_left]
      intro u huR huT
      have huX : embFin n u ∈ X := (Finset.mem_filter.mp huR).2
      have hterm : M ≤ cutWeight (augSTWeight W S T M) X := by
        unfold cutWeight
        calc
          M = augSTWeight W S T M (embFin n u) snk := by
            simp [snk, augSTWeight_embFin_snk, huT]
          _ ≤ ∑ b ∈ Finset.univ \ X, augSTWeight W S T M (embFin n u) b :=
            Finset.single_le_sum (fun b _ ↦ haug_nonneg _ b)
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsnkX⟩)
          _ ≤ ∑ a ∈ X, ∑ b ∈ Finset.univ \ X, augSTWeight W S T M a b :=
            Finset.single_le_sum
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ haug_nonneg a b) huX
      linarith
    have hcut_le : cutWeight W R ≤ cutWeight (augSTWeight W S T M) X := by
      unfold cutWeight
      have hRsub : R.map (embFin n) ⊆ X := by
        intro a ha
        rcases Finset.mem_map.mp ha with ⟨u, huR, rfl⟩
        exact (Finset.mem_filter.mp huR).2
      have hCsub : (Finset.univ \ R).map (embFin n) ⊆ Finset.univ \ X := by
        intro b hb
        rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        have hvnot : v ∉ R := (Finset.mem_sdiff.mp hv).2
        simpa [R] using hvnot
      calc
        ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, W u v
            = ∑ a ∈ R.map (embFin n), ∑ b ∈ (Finset.univ \ R).map (embFin n),
                augSTWeight W S T M a b := by
              rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun v _ ↦ (augSTWeight_embFin_embFin W S T M u v).symm
        _ ≤ ∑ a ∈ R.map (embFin n), ∑ b ∈ Finset.univ \ X, augSTWeight W S T M a b :=
              Finset.sum_le_sum fun a _ ↦
                Finset.sum_le_sum_of_subset_of_nonneg hCsub fun b _ _ ↦ haug_nonneg a b
        _ ≤ ∑ a ∈ X, ∑ b ∈ Finset.univ \ X, augSTWeight W S T M a b :=
              Finset.sum_le_sum_of_subset_of_nonneg hRsub
                fun a _ _ ↦ Finset.sum_nonneg fun b _ ↦ haug_nonneg a b
    exact ⟨R, hSR, hRT, hcut_le.trans hXle⟩
  · rintro ⟨R, hSR, hRT, hRle⟩
    let X : Finset (Fin (n + 2)) := insert src (R.map (embFin n))
    have hsrcX : src ∈ X := Finset.mem_insert_self _ _
    have hsnkX : snk ∉ X := by
      simp only [X, Finset.mem_insert, Finset.mem_map, not_or]
      exact ⟨hst.symm, fun ⟨u, _, hu⟩ ↦ embFin_ne_snk u hu⟩
    have hcutX : cutWeight (augSTWeight W S T M) X = cutWeight W R := by
      unfold cutWeight
      have hsrc_not_map : src ∉ R.map (embFin n) := by
        rintro h
        rcases Finset.mem_map.mp h with ⟨u, _, hu⟩
        exact embFin_ne_src u hu
      rw [Finset.sum_insert hsrc_not_map]
      have hsrc_zero : ∑ b ∈ Finset.univ \ X, augSTWeight W S T M src b = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbnotX : b ∉ X := (Finset.mem_sdiff.mp hb).2
        unfold augSTWeight
        simp only [src, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        split_ifs with hbn hbS
        · exfalso
          exact hbnotX (Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨⟨b.val, hbn⟩, hSR hbS, Fin.ext rfl⟩))
        · rfl
        · rfl
      rw [hsrc_zero, zero_add, Finset.sum_map]
      refine Finset.sum_congr rfl fun u huR ↦ ?_
      have hcompl_eq : Finset.univ \ X = insert snk ((Finset.univ \ R).map (embFin n)) := by
        ext b
        simp only [X, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
          true_and, not_or]
        constructor
        · rintro ⟨hbs, hbm⟩
          by_cases hbn : b.val < n
          · refine .inr ⟨⟨b.val, hbn⟩, ?_, Fin.ext rfl⟩
            intro hu
            exact hbm ⟨⟨b.val, hbn⟩, hu, Fin.ext rfl⟩
          · refine .inl (Fin.ext ?_)
            have hne : b.val ≠ n := fun h ↦ hbs (Fin.ext h)
            change b.val = n + 1
            omega
        · rintro (rfl | ⟨v, hvR, rfl⟩)
          · exact ⟨hst.symm, fun ⟨w, _, hw⟩ ↦ embFin_ne_snk w hw⟩
          · refine ⟨embFin_ne_src v, ?_⟩
            rintro ⟨w, hwR, hw⟩
            exact hvR ((embFin n).injective hw ▸ hwR)
      have hsnk_not_map : snk ∉ (Finset.univ \ R).map (embFin n) := by
        rintro h
        rcases Finset.mem_map.mp h with ⟨v, _, hv⟩
        exact embFin_ne_snk v hv
      rw [hcompl_eq, Finset.sum_insert hsnk_not_map]
      have huT : u ∉ T := Finset.disjoint_left.mp hRT huR
      have hsnk_zero : augSTWeight W S T M (embFin n u) snk = 0 := by
        simp [snk, augSTWeight_embFin_snk, huT]
      rw [hsnk_zero, zero_add, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ ↦ augSTWeight_embFin_embFin W S T M u v
    exact (minRealCutBetween_le_cutWeight (augSTWeight W S T M) hsrcX hsnkX).trans
      (hcutX.le.trans hRle)

/-- `s`-`t` min-cut oracle tester for `enumCuts` on a real-weighted graph `(Fin n, W)` with
threshold `B`, making at most `n` `minRealCutBetween` queries per call. -/
noncomputable def hasRealCutExtending {n : ℕ} (W : Fin n → Fin n → ℝ) (B : ℝ)
    (S T : Finset (Fin n)) : Bool := by
  classical
  let M := (∑ u : Fin n, ∑ v : Fin n, W u v) + max B 0 + 1
  exact
    if S.Nonempty ∧ T.Nonempty then
      decide (minRealCutBetween (augSTWeight W S T M) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ≤ B)
    else if S.Nonempty then
      decide (∃ v : Fin n, v ∉ S ∧
        minRealCutBetween (augSTWeight W S {v} M) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ≤ B)
    else if T.Nonempty then
      decide (∃ u : Fin n, u ∉ T ∧
        minRealCutBetween (augSTWeight W {u} T M) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ≤ B)
    else if hn : 0 < n then
      let u₀ : Fin n := ⟨0, hn⟩
      decide (∃ v : Fin n, v ≠ u₀ ∧
        minRealCutBetween (augSTWeight W {u₀} {v} M) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ≤ B)
    else
      false

/-- Exact specification of `hasRealCutExtending`. -/
lemma hasRealCutExtending_spec {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : ∀ u v, 0 ≤ W u v) (hWsym : ∀ u v, W u v = W v u) (B : ℝ)
    (S T : Finset (Fin n)) (_hdisj : Disjoint S T) :
    hasRealCutExtending W B S T = true ↔
      ∃ R : Finset (Fin n),
        (IsNonTrivialCut R ∧ cutWeight W R ≤ B) ∧ S ⊆ R ∧ Disjoint R T := by
  classical
  set M := (∑ u : Fin n, ∑ v : Fin n, W u v) + max B 0 + 1
  have hM : ∑ u : Fin n, ∑ v : Fin n, W u v < M := by
    have : 0 ≤ max B 0 := le_max_right B 0
    linarith
  have hBM : B < M := by
    have : B ≤ max B 0 := le_max_left B 0
    have htot : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, W u v :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hW u v
    linarith
  unfold hasRealCutExtending
  dsimp only
  split_ifs with hST hS hT hn
  · rw [decide_eq_true_iff, minRealCutBetween_augSTWeight_le_iff hW hM hBM]
    constructor
    · rintro ⟨R, hSR, hRT, hle⟩
      refine ⟨R, ⟨⟨hST.1.mono hSR, ?_⟩, hle⟩, hSR, hRT⟩
      rcases hST.2 with ⟨t, htT⟩
      intro huniv
      exact Finset.disjoint_left.mp hRT (huniv ▸ Finset.mem_univ t) htT
    · rintro ⟨R, ⟨_, hle⟩, hSR, hRT⟩
      exact ⟨R, hSR, hRT, hle⟩
  · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h ↦ hST ⟨hS, h⟩)
    subst hTempty
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨v, _, hle⟩
      obtain ⟨R, hSR, hRv, hcut⟩ :=
        (minRealCutBetween_augSTWeight_le_iff hW hM hBM).mp hle
      have hvnotR : v ∉ R := Finset.disjoint_singleton_right.mp hRv
      refine ⟨R, ⟨⟨hS.mono hSR, fun huniv ↦ hvnotR (huniv ▸ Finset.mem_univ v)⟩, hcut⟩,
        hSR, Finset.disjoint_empty_right R⟩
    · rintro ⟨R, ⟨hnt, hcut⟩, hSR, _⟩
      have hne : (Finset.univ \ R).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hnt.2 (by
          ext x
          simpa using Finset.sdiff_eq_empty_iff_subset.mp h (Finset.mem_univ x))
      obtain ⟨v, hv⟩ := hne
      have hvnotR : v ∉ R := (Finset.mem_sdiff.mp hv).2
      have hvnotS : v ∉ S := fun hvS ↦ hvnotR (hSR hvS)
      exact ⟨v, hvnotS,
        (minRealCutBetween_augSTWeight_le_iff hW hM hBM).mpr
          ⟨R, hSR, Finset.disjoint_singleton_right.mpr hvnotR, hcut⟩⟩
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hSempty
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨u, _, hle⟩
      obtain ⟨R, huR, hRT, hcut⟩ :=
        (minRealCutBetween_augSTWeight_le_iff hW hM hBM).mp hle
      rcases hT with ⟨t, htT⟩
      refine ⟨R, ⟨⟨⟨u, huR (Finset.mem_singleton_self u)⟩,
        fun huniv ↦ Finset.disjoint_left.mp hRT (huniv ▸ Finset.mem_univ t) htT⟩, hcut⟩,
        Finset.empty_subset R, hRT⟩
    · rintro ⟨R, ⟨hnt, hcut⟩, _, hRT⟩
      obtain ⟨u, huR⟩ := hnt.1
      have huT : u ∉ T := Finset.disjoint_left.mp hRT huR
      exact ⟨u, huT,
        (minRealCutBetween_augSTWeight_le_iff hW hM hBM).mpr
          ⟨R, Finset.singleton_subset_iff.mpr huR, hRT, hcut⟩⟩
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst hSempty hTempty
    rw [decide_eq_true_iff]
    let u₀ : Fin n := ⟨0, hn⟩
    constructor
    · rintro ⟨v, _, hle⟩
      obtain ⟨R, huR, hRv, hcut⟩ :=
        (minRealCutBetween_augSTWeight_le_iff hW hM hBM).mp hle
      have hvnotR : v ∉ R := Finset.disjoint_singleton_right.mp hRv
      refine ⟨R, ⟨⟨⟨u₀, huR (Finset.mem_singleton_self u₀)⟩,
        fun huniv ↦ hvnotR (huniv ▸ Finset.mem_univ v)⟩, hcut⟩,
        Finset.empty_subset R, Finset.disjoint_empty_right R⟩
    · rintro ⟨R, ⟨hnt, hcut⟩, _, _⟩
      by_cases hu₀R : u₀ ∈ R
      · have hne : (Finset.univ \ R).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          exact hnt.2 (by
            ext x
            simpa using Finset.sdiff_eq_empty_iff_subset.mp h (Finset.mem_univ x))
        obtain ⟨v, hv⟩ := hne
        have hvnotR : v ∉ R := (Finset.mem_sdiff.mp hv).2
        have hvne : v ≠ u₀ := fun h ↦ hvnotR (h ▸ hu₀R)
        exact ⟨v, hvne,
          (minRealCutBetween_augSTWeight_le_iff hW hM hBM).mpr
            ⟨R, Finset.singleton_subset_iff.mpr hu₀R,
              Finset.disjoint_singleton_right.mpr hvnotR, hcut⟩⟩
      · obtain ⟨v, hvR⟩ := hnt.1
        have hvne : v ≠ u₀ := fun h ↦ hu₀R (h ▸ hvR)
        have hcomp : cutWeight W (Finset.univ \ R) = cutWeight W R :=
          cutWeight_univ_sdiff_of_symm hWsym R
        exact ⟨v, hvne,
          (minRealCutBetween_augSTWeight_le_iff hW hM hBM).mpr
            ⟨Finset.univ \ R,
              Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀R⟩),
              Finset.disjoint_singleton_right.mpr (by simp [hvR]),
              hcomp.le.trans hcut⟩⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [false_iff, not_exists]
    intro R hR
    have hRempty : R = ∅ := Finset.eq_empty_of_isEmpty R
    exact absurd hR.1.1.1 (by simp [hRempty])

/-- **Theorem 2.2 (Deterministic enumeration of `α`-approximate min-cuts)** (`thm:kargercuts`,
`main.tex`, L209): enumerates all nontrivial cuts of weight at most `B` in a real-weighted graph
`(G, w)` using `enumCuts` + `hasRealCutExtending`, with output-sensitive node count
`≤ (2|V| + 1) · |output| + 1`. -/
noncomputable def enumApproxCuts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (B : ℝ) : List (Finset V) × ℕ :=
  let e := Fintype.equivFin V
  let W : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ :=
    fun i j ↦ pairWeight G w (e.symm i) (e.symm j)
  let res := enumCuts (Fintype.card V) (hasRealCutExtending W B)
  (res.1.map (fun R ↦ R.map e.symm.toEmbedding), res.2)

/-- Exactness and polynomial node-count guarantee for `enumApproxCuts` (`thm:kargercuts`,
`main.tex`, L204-210). -/
theorem enumApproxCuts_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (B : ℝ) :
    let res := enumApproxCuts G w B
    (∀ R : Finset V, R ∈ res.1 ↔
      IsNonTrivialCut R ∧ edgeWeight w (cutEdges G.edgeFinset R) ≤ B) ∧
    res.1.Nodup ∧
    res.2 ≤ (2 * Fintype.card V + 1) * res.1.length + 1 := by
  set e := Fintype.equivFin V
  let W : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ :=
    fun i j ↦ pairWeight G w (e.symm i) (e.symm j)
  have hW : ∀ i j, 0 ≤ W i j := fun i j ↦ pairWeight_nonneg hw _ _
  have hWsym : ∀ i j, W i j = W j i := fun i j ↦ pairWeight_symm G w _ _
  have hbase := enumCuts_spec (hasRealCutExtending_spec hW hWsym B)
  have hcut_eq : ∀ R : Finset (Fin (Fintype.card V)),
      cutWeight W R = edgeWeight w (cutEdges G.edgeFinset (R.map e.symm.toEmbedding)) := by
    intro R
    rw [← cutWeight_pairWeight_eq_edgeWeight G w (R.map e.symm.toEmbedding)]
    unfold cutWeight W
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : Finset.univ \ R.map e.symm.toEmbedding =
        (Finset.univ \ R).map e.symm.toEmbedding := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and]
      constructor
      · intro hv
        exact ⟨e v, fun hmem ↦ hv ⟨e v, hmem, e.symm_apply_apply v⟩, e.symm_apply_apply v⟩
      · rintro ⟨j, hj, rfl⟩ ⟨j', hj', heq⟩
        exact hj (e.symm.injective heq ▸ hj')
    rw [hcomp, Finset.sum_map]
    rfl
  have hnt_eq : ∀ R : Finset (Fin (Fintype.card V)),
      IsNonTrivialCut (R.map e.symm.toEmbedding) ↔ IsNonTrivialCut R := by
    intro R
    rw [isNonTrivialCut_iff_card, isNonTrivialCut_iff_card, Finset.card_map, Fintype.card_fin]
  have hinj : Function.Injective
      (fun R : Finset (Fin (Fintype.card V)) ↦ R.map e.symm.toEmbedding) := by
    intro R₁ R₂ h
    ext i
    have := congrArg (fun S ↦ e.symm i ∈ S) h
    simpa using this
  dsimp only [enumApproxCuts]
  refine ⟨fun R ↦ ?_, hbase.2.1.map hinj, by simpa [List.length_map] using hbase.2.2⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨B₀, hB₀, rfl⟩
    rcases (hbase.1 B₀).mp hB₀ with ⟨hnt, hle⟩
    exact ⟨(hnt_eq B₀).mpr hnt, by rwa [← hcut_eq B₀]⟩
  · rintro ⟨hnt, hle⟩
    let B₀ := R.map e.toEmbedding
    have hB₀R : B₀.map e.symm.toEmbedding = R := by ext v; simp [B₀]
    refine ⟨B₀, (hbase.1 B₀).mpr ⟨(hnt_eq B₀).mp (hB₀R.symm ▸ hnt), ?_⟩, hB₀R⟩
    rwa [hcut_eq B₀, hB₀R]

/-- Constructive Edmonds–Karp `s`-`t` min-cut network on `Fin (n + 2)` for `ℕ`-weighted graphs,
demonstrating full computability of `s`-`t` cut queries via
`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`. -/
def augSTNetwork {n : ℕ} (W : Fin n → Fin n → ℕ) (S T : Finset (Fin n)) (M : ℕ) :
    Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2)) where
  cap a b :=
    if ha : a.val < n then
      if hb : b.val < n then W ⟨a.val, ha⟩ ⟨b.val, hb⟩
      else if b.val = n then (if ⟨a.val, ha⟩ ∈ S then M else 0)
      else (if ⟨a.val, ha⟩ ∈ T then M else 0)
    else if a.val = n then
      if hb : b.val < n then (if ⟨b.val, hb⟩ ∈ S then M else 0) else 0
    else
      if hb : b.val < n then (if ⟨b.val, hb⟩ ∈ T then M else 0) else 0
  s := ⟨n, by omega⟩
  t := ⟨n + 1, by omega⟩

/-- `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` finds a minimum `s`-`t` cut of
`augSTNetwork`. -/
theorem edmondsKarpDense_augSTNetwork_isMinCut {n : ℕ} (W : Fin n → Fin n → ℕ)
    (S T : Finset (Fin n)) (M : ℕ) :
    (augSTNetwork W S T M).IsMinCut
      (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense (augSTNetwork W S T M)).cut := by
  have hst : (augSTNetwork W S T M).s ≠ (augSTNetwork W S T M).t := by
    intro h
    have hv := congrArg Fin.val h
    change n = n + 1 at hv
    omega
  exact (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct hst).2.1

end CutEnumeration

section MultiobjectiveMinCut

/-- Multiobjective cut value `max_{i ∈ [k]} cᵢ(δ(R))` (`main.tex`, L142). -/
def multiObjCutVal {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (hk : 0 < k) (c : Fin k → Sym2 V → ℝ) (R : Finset V) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i ↦ edgeWeight (c i) (cutEdges G.edgeFinset R))

/-- Multiobjective global min-cut value `min_{∅ ≠ R ⊂neq V} max_{i ∈ [k]} cᵢ(δ(R))`
(`main.tex`, L142). -/
def multiObjMinCutVal {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (c : Fin k → Sym2 V → ℝ) : ℝ :=
  if h : (nonTrivialCuts V).Nonempty then
    (nonTrivialCuts V).inf' h (fun R ↦ multiObjCutVal (G := G) hk c R)
  else 0

/-- The finite set of multiobjective global minimum cuts (`main.tex`, L147). -/
noncomputable def multiObjMinCuts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (c : Fin k → Sym2 V → ℝ) : Finset (Finset V) := by
  classical
  exact (nonTrivialCuts V).filter fun R ↦
    multiObjCutVal (G := G) hk c R = multiObjMinCutVal (G := G) hk c

/-- Membership characterization for `multiObjMinCuts`. -/
lemma mem_multiObjMinCuts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    {c : Fin k → Sym2 V → ℝ} {R : Finset V} :
    R ∈ multiObjMinCuts (G := G) hk c ↔
      IsNonTrivialCut R ∧ multiObjCutVal (G := G) hk c R = multiObjMinCutVal (G := G) hk c := by
  classical
  unfold multiObjMinCuts
  simp only [Finset.mem_filter, mem_nonTrivialCuts]

/-- Single-objective aggregate weight `c_agg(e) = ∑_{i ∈ [k]} cᵢ(e)` used to reduce
multiobjective min-cut to `k`-approximate min-cut. -/
def aggWeight {V : Type*} {k : ℕ} (c : Fin k → Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  ∑ i : Fin k, c i e

/-- Each objective's cut value is at most the multiobjective cut value. -/
lemma edgeWeight_le_multiObjCutVal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (c : Fin k → Sym2 V → ℝ) (R : Finset V)
    (i : Fin k) :
    edgeWeight (c i) (cutEdges G.edgeFinset R) ≤ multiObjCutVal (G := G) hk c R :=
  Finset.le_sup' (fun j ↦ edgeWeight (c j) (cutEdges G.edgeFinset R)) (Finset.mem_univ i)

/-- Upper-bound characterization of `multiObjCutVal`. -/
lemma multiObjCutVal_le_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (hk : 0 < k) (c : Fin k → Sym2 V → ℝ) (R : Finset V) (b : ℝ) :
    multiObjCutVal (G := G) hk c R ≤ b ↔
      ∀ i : Fin k, edgeWeight (c i) (cutEdges G.edgeFinset R) ≤ b := by
  constructor
  · intro h i
    exact (edgeWeight_le_multiObjCutVal hk c R i).trans h
  · intro h
    unfold multiObjCutVal
    exact Finset.sup'_le _ _ fun i _ ↦ h i

/-- Lower-bound characterization of `multiObjCutVal`. -/
lemma le_multiObjCutVal_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (hk : 0 < k) (c : Fin k → Sym2 V → ℝ) (R : Finset V) (b : ℝ) :
    b ≤ multiObjCutVal (G := G) hk c R ↔
      ∃ i : Fin k, b ≤ edgeWeight (c i) (cutEdges G.edgeFinset R) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin k ↦ edgeWeight (c j) (cutEdges G.edgeFinset R))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine ⟨i, h.trans ?_⟩
    exact (multiObjCutVal_le_iff hk c R _).mpr fun j ↦ hi j (Finset.mem_univ j)
  · rintro ⟨i, hi⟩
    exact hi.trans (edgeWeight_le_multiObjCutVal hk c R i)

/-- `multiObjMinCutVal` is at most the multiobjective cut value of any nontrivial cut. -/
lemma multiObjMinCutVal_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (c : Fin k → Sym2 V → ℝ)
    {R : Finset V} (hR : IsNonTrivialCut R) :
    multiObjMinCutVal (G := G) hk c ≤ multiObjCutVal (G := G) hk c R := by
  have hne : (nonTrivialCuts V).Nonempty := ⟨R, mem_nonTrivialCuts.mpr hR⟩
  unfold multiObjMinCutVal
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ (mem_nonTrivialCuts.mpr hR)

/-- When `2 ≤ |V|`, `multiObjMinCutVal` is attained by some nontrivial cut. -/
lemma exists_cut_eq_multiObjMinCutVal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (c : Fin k → Sym2 V → ℝ) (hV : 2 ≤ Fintype.card V) :
    ∃ R : Finset V, IsNonTrivialCut R ∧
      multiObjCutVal (G := G) hk c R = multiObjMinCutVal (G := G) hk c := by
  have hne := nonTrivialCuts_nonempty hV
  obtain ⟨R, hRmem, hRmin⟩ :=
    Finset.exists_min_image (nonTrivialCuts V) (fun R ↦ multiObjCutVal (G := G) hk c R) hne
  refine ⟨R, mem_nonTrivialCuts.mp hRmem, le_antisymm ?_
    (multiObjMinCutVal_le hk c (mem_nonTrivialCuts.mp hRmem))⟩
  unfold multiObjMinCutVal
  simp only [hne, ↓reduceDIte]
  exact Finset.le_inf' hne _ hRmin

/-- Lower-bound characterization of `multiObjMinCutVal` when `2 ≤ |V|`. -/
lemma le_multiObjMinCutVal_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (c : Fin k → Sym2 V → ℝ)
    (hV : 2 ≤ Fintype.card V) (b : ℝ) :
    b ≤ multiObjMinCutVal (G := G) hk c ↔
      ∀ R : Finset V, IsNonTrivialCut R → b ≤ multiObjCutVal (G := G) hk c R := by
  have hne := nonTrivialCuts_nonempty hV
  constructor
  · intro h R hR
    exact h.trans (multiObjMinCutVal_le hk c hR)
  · intro h
    unfold multiObjMinCutVal
    simp only [hne, ↓reduceDIte]
    exact Finset.le_inf' hne _ fun R hR ↦ h R (mem_nonTrivialCuts.mp hR)

/-- Aggregate cut weight equals the sum of individual objective cut weights. -/
lemma edgeWeight_aggWeight_eq_sum {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {k : ℕ} (c : Fin k → Sym2 V → ℝ) (R : Finset V) :
    edgeWeight (aggWeight c) (cutEdges G.edgeFinset R) =
      ∑ i : Fin k, edgeWeight (c i) (cutEdges G.edgeFinset R) := by
  simp only [edgeWeight_eq_sum, aggWeight]
  exact Finset.sum_comm

/-- Every multiobjective min-cut `R` is a `k`-approximate min-cut of the aggregate weight
`aggWeight c`. -/
lemma aggWeight_le_k_mul_globalMinCut_of_multiObjMinCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    {c : Fin k → Sym2 V → ℝ} (hc : ∀ i, ∀ e ∈ G.edgeFinset, 0 ≤ c i e)
    (hV : 2 ≤ Fintype.card V) {R : Finset V}
    (hmin : multiObjCutVal (G := G) hk c R = multiObjMinCutVal (G := G) hk c) :
    edgeWeight (aggWeight c) (cutEdges G.edgeFinset R) ≤
      (k : ℝ) * globalMinCut G (aggWeight c) := by
  have hlam_le : multiObjMinCutVal (G := G) hk c ≤ globalMinCut G (aggWeight c) := by
    rw [le_globalMinCut_iff G (aggWeight c) hV]
    intro R' hR'
    have h1 : multiObjMinCutVal (G := G) hk c ≤ multiObjCutVal (G := G) hk c R' :=
      multiObjMinCutVal_le hk c hR'
    obtain ⟨i₀, hi₀⟩ := (le_multiObjCutVal_iff hk c R' (multiObjMinCutVal (G := G) hk c)).mp h1
    rw [edgeWeight_aggWeight_eq_sum]
    exact hi₀.trans (Finset.single_le_sum (fun j _ ↦ edgeWeight_nonneg fun e he ↦
      hc j e (cutEdges_subset _ _ he)) (Finset.mem_univ i₀))
  calc
    edgeWeight (aggWeight c) (cutEdges G.edgeFinset R)
        = ∑ i : Fin k, edgeWeight (c i) (cutEdges G.edgeFinset R) :=
          edgeWeight_aggWeight_eq_sum G c R
    _ ≤ ∑ _i : Fin k, multiObjCutVal (G := G) hk c R :=
          Finset.sum_le_sum fun i _ ↦ edgeWeight_le_multiObjCutVal hk c R i
    _ = (k : ℝ) * multiObjMinCutVal (G := G) hk c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmin]
    _ ≤ (k : ℝ) * globalMinCut G (aggWeight c) :=
          mul_le_mul_of_nonneg_left hlam_le (Nat.cast_nonneg k)

/-- **Lemma 1.4 (Armon–Zwick multiobjective global min-cut count)** (`lem:multiobj-min-cut`,
`main.tex`, L145-148): when the multiobjective global min-cut value `λ > 0`, there are at most
`|V|^{2k}` multiobjective minimum cuts. -/
theorem card_multiObjMinCuts_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    {c : Fin k → Sym2 V → ℝ} (hc : ∀ i, ∀ e ∈ G.edgeFinset, 0 ≤ c i e)
    (hV : 2 ≤ Fintype.card V) (hpos : 0 < multiObjMinCutVal (G := G) hk c) :
    (multiObjMinCuts (G := G) hk c).card ≤ (Fintype.card V) ^ (2 * k) := by
  have hagg_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ aggWeight c e :=
    fun e he ↦ Finset.sum_nonneg fun i _ ↦ hc i e he
  have hlam_pos : 0 < globalMinCut G (aggWeight c) := by
    have hle : multiObjMinCutVal (G := G) hk c ≤ globalMinCut G (aggWeight c) := by
      rw [le_globalMinCut_iff G (aggWeight c) hV]
      intro R' hR'
      obtain ⟨i₀, hi₀⟩ := (le_multiObjCutVal_iff hk c R' (multiObjMinCutVal (G := G) hk c)).mp
        (multiObjMinCutVal_le hk c hR')
      rw [edgeWeight_aggWeight_eq_sum]
      exact hi₀.trans (Finset.single_le_sum (fun j _ ↦ edgeWeight_nonneg fun e he ↦
        hc j e (cutEdges_subset _ _ he)) (Finset.mem_univ i₀))
    exact lt_of_lt_of_le hpos hle
  have hsub :
      multiObjMinCuts (G := G) hk c ⊆
        approxMinCuts G (aggWeight c) ((((2 * k : ℕ) : ℝ) / 2) * globalMinCut G (aggWeight c)) := by
    intro R hR
    rcases (mem_multiObjMinCuts hk).mp hR with ⟨hnt, hmin⟩
    rw [mem_approxMinCuts]
    refine ⟨hnt, ?_⟩
    have h1 := aggWeight_le_k_mul_globalMinCut_of_multiObjMinCut G hk hc hV hmin
    have h2 : (((2 * k : ℕ) : ℝ) / 2) = (k : ℝ) := by push_cast; ring
    rwa [h2]
  exact (Finset.card_le_card hsub).trans
    (card_approxMinCuts_halfInt_le G hagg_nonneg hlam_pos
      (fun R hR ↦ globalMinCut_le G (aggWeight c) hR) (by omega))

/-- **Lemma 1.4 (Multiobjective global min-cut algorithm and enumeration)**
(`lem:multiobj-min-cut`, `main.tex`, L145-148): computes the multiobjective min-cut value `λ`
and, when `λ > 0`, enumerates all multiobjective min-cuts by calling `enumApproxCuts` on
`aggWeight c` with threshold `k · λ_agg`. Returns `(λ, minCuts, nodesVisited)`. -/
noncomputable def solveMultiObjMinCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    {k : ℕ} (hk : 0 < k) (c : Fin k → Sym2 V → ℝ) : ℝ × List (Finset V) × ℕ := by
  classical
  let lamAgg := globalMinCut G (aggWeight c)
  exact
    if lamAgg ≤ 0 then
      (0, [], 1)
    else
      let res := enumApproxCuts G (aggWeight c) ((k : ℝ) * lamAgg)
      match res.1 with
      | [] => (0, [], res.2)
      | R₀ :: rest =>
        let lam := (R₀ :: rest).foldl (fun acc R ↦ min acc (multiObjCutVal (G := G) hk c R))
          (multiObjCutVal (G := G) hk c R₀)
        let minCuts := (R₀ :: rest).filter (fun R ↦ decide (multiObjCutVal (G := G) hk c R = lam))
        (lam, minCuts, res.2)

private lemma foldl_min_spec {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (a : ℝ),
      (∀ x ∈ l, l.foldl (fun acc y ↦ min acc (f y)) a ≤ f x) ∧
      l.foldl (fun acc y ↦ min acc (f y)) a ≤ a ∧
      (l.foldl (fun acc y ↦ min acc (f y)) a = a ∨
        ∃ x ∈ l, l.foldl (fun acc y ↦ min acc (f y)) a = f x)
  | [], a => ⟨fun _ h ↦ by simp at h, le_rfl, .inl rfl⟩
  | x :: xs, a => by
      simp only [List.foldl_cons]
      have ih := foldl_min_spec f xs (min a (f x))
      refine ⟨fun y hy ↦ ?_, ih.2.1.trans (min_le_left _ _), ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ih.2.1.trans (min_le_right _ _)
        · exact ih.1 y hy'
      · rcases ih.2.2 with hmin | ⟨y, hy, hfy⟩
        · rw [hmin]
          rcases le_total a (f x) with hle | hle
          · exact .inl (min_eq_left hle)
          · exact .inr ⟨x, List.mem_cons_self, min_eq_right hle⟩
        · exact .inr ⟨y, List.mem_cons_of_mem x hy, hfy⟩

/-- Exactness and polynomial node-count bound for `solveMultiObjMinCut` (`lem:multiobj-min-cut`,
`main.tex`, L145-148). -/
theorem solveMultiObjMinCut_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    {k : ℕ} (hk : 0 < k) {c : Fin k → Sym2 V → ℝ}
    (hc : ∀ i, ∀ e ∈ G.edgeFinset, 0 ≤ c i e) (hV : 2 ≤ Fintype.card V) :
    let out := solveMultiObjMinCut G hk c
    out.1 = multiObjMinCutVal (G := G) hk c ∧
      out.2.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (2 * k) + 1 ∧
      (0 < multiObjMinCutVal (G := G) hk c →
        (∀ R, R ∈ out.2.1 ↔
          IsNonTrivialCut R ∧
            multiObjCutVal (G := G) hk c R = multiObjMinCutVal (G := G) hk c) ∧
        out.2.1.Nodup) := by
  classical
  have hagg_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ aggWeight c e :=
    fun e he ↦ Finset.sum_nonneg fun i _ ↦ hc i e he
  have hcut_nonneg : ∀ R : Finset V, 0 ≤ multiObjCutVal (G := G) hk c R := fun R ↦
    (edgeWeight_nonneg fun e he ↦ hc ⟨0, hk⟩ e (cutEdges_subset _ _ he)).trans
      (edgeWeight_le_multiObjCutVal hk c R ⟨0, hk⟩)
  have hmo_nonneg : 0 ≤ multiObjMinCutVal (G := G) hk c :=
    (le_multiObjMinCutVal_iff hk c hV 0).mpr fun R _ ↦ hcut_nonneg R
  unfold solveMultiObjMinCut
  dsimp only
  split_ifs with hlam0
  · obtain ⟨Rstar, hRstar_nt, hRstar_eq⟩ := exists_cut_eq_globalMinCut G (aggWeight c) hV
    have hagg0 : edgeWeight (aggWeight c) (cutEdges G.edgeFinset Rstar) = 0 :=
      le_antisymm (hRstar_eq.le.trans hlam0)
        (edgeWeight_nonneg fun e he ↦ hagg_nonneg e (cutEdges_subset _ _ he))
    have hmo0 : multiObjCutVal (G := G) hk c Rstar ≤ 0 := by
      rw [multiObjCutVal_le_iff]
      intro i
      have hle : edgeWeight (c i) (cutEdges G.edgeFinset Rstar) ≤
          edgeWeight (aggWeight c) (cutEdges G.edgeFinset Rstar) := by
        rw [edgeWeight_aggWeight_eq_sum]
        exact Finset.single_le_sum (fun j _ ↦ edgeWeight_nonneg fun e he ↦
          hc j e (cutEdges_subset _ _ he)) (Finset.mem_univ i)
      linarith
    have hval0 : multiObjMinCutVal (G := G) hk c = 0 :=
      le_antisymm ((multiObjMinCutVal_le hk c hRstar_nt).trans hmo0) hmo_nonneg
    refine ⟨hval0.symm, Nat.le_add_left 1 _, fun hpos ↦ absurd hval0 hpos.ne'⟩
  · push Not at hlam0
    set lamAgg := globalMinCut G (aggWeight c)
    set res := enumApproxCuts G (aggWeight c) ((k : ℝ) * lamAgg)
    have hspec := enumApproxCuts_spec G hagg_nonneg ((k : ℝ) * lamAgg)
    obtain ⟨Ropt, hRopt_nt, hRopt_eq⟩ := exists_cut_eq_multiObjMinCutVal (G := G) hk c hV
    have hRopt_mem : Ropt ∈ res.1 :=
      (hspec.1 Ropt).mpr ⟨hRopt_nt,
        aggWeight_le_k_mul_globalMinCut_of_multiObjMinCut G hk hc hV hRopt_eq⟩
    have hnodes_le : res.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (2 * k) + 1 := by
      have hlen : res.1.length ≤ (Fintype.card V) ^ (2 * k) := by
        have hfinset : res.1.toFinset ⊆
            approxMinCuts G (aggWeight c) ((((2 * k : ℕ) : ℝ) / 2) * lamAgg) := by
          intro R hR
          rw [List.mem_toFinset] at hR
          rcases (hspec.1 R).mp hR with ⟨hnt, hle⟩
          rw [mem_approxMinCuts]
          refine ⟨hnt, ?_⟩
          have h2k : (((2 * k : ℕ) : ℝ) / 2) = (k : ℝ) := by push_cast; ring
          rwa [h2k]
        calc
          res.1.length = res.1.toFinset.card := (List.toFinset_card_of_nodup hspec.2.1).symm
          _ ≤ _ := Finset.card_le_card hfinset
          _ ≤ (Fintype.card V) ^ (2 * k) :=
            card_approxMinCuts_halfInt_le G hagg_nonneg hlam0
              (fun R hR ↦ globalMinCut_le G (aggWeight c) hR) (by omega)
      calc
        res.2 ≤ (2 * Fintype.card V + 1) * res.1.length + 1 := hspec.2.2
        _ ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (2 * k) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) 1
    cases hres : res.1 with
    | nil =>
      rw [hres] at hRopt_mem
      simp at hRopt_mem
    | cons R₀ rest =>
      dsimp only
      set lam := (R₀ :: rest).foldl (fun acc R ↦ min acc (multiObjCutVal (G := G) hk c R))
        (multiObjCutVal (G := G) hk c R₀)
      have hfold := foldl_min_spec (fun R ↦ multiObjCutVal (G := G) hk c R) (R₀ :: rest)
        (multiObjCutVal (G := G) hk c R₀)
      have hlam_eq : lam = multiObjMinCutVal (G := G) hk c := by
        apply le_antisymm
        · rw [← hRopt_eq]
          exact hfold.1 Ropt (hres ▸ hRopt_mem)
        · rcases hfold.2.2 with h0 | ⟨R', hR'mem, hR'eq⟩
          · dsimp only [lam]
            rw [h0]
            have hR₀_nt := ((hspec.1 R₀).mp (hres ▸ List.mem_cons_self)).1
            exact multiObjMinCutVal_le hk c hR₀_nt
          · dsimp only [lam]
            rw [hR'eq]
            have hR'_nt := ((hspec.1 R').mp (hres ▸ hR'mem)).1
            exact multiObjMinCutVal_le hk c hR'_nt
      refine ⟨hlam_eq, hnodes_le, fun _ ↦ ⟨fun R ↦ ?_, ?_⟩⟩
      · rw [List.mem_filter, decide_eq_true_iff, hlam_eq, ← hres, hspec.1 R]
        constructor
        · rintro ⟨⟨hnt, _⟩, hmo⟩
          exact ⟨hnt, hmo⟩
        · rintro ⟨hnt, hmo⟩
          exact ⟨⟨hnt, aggWeight_le_k_mul_globalMinCut_of_multiObjMinCut G hk hc hV hmo⟩, hmo⟩
      · have hnd : (R₀ :: rest).Nodup := hres ▸ hspec.2.1
        exact hnd.filter _

end MultiobjectiveMinCut

section FeasibilityVerification

/-- Edge-cost family `cᵢ(e) = 1 / qᵢ` for `e ∈ Tᵢ` and `0` otherwise (`main.tex`, L159-163). -/
noncomputable def verificationWeights {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (i : Fin k) (e : Sym2 V) : ℝ :=
  if e ∈ T.tiers i then (1 : ℝ) / (Q.req i : ℝ) else 0

/-- `verificationWeights` is always non-negative. -/
lemma verificationWeights_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (i : Fin k) (e : Sym2 V) : 0 ≤ verificationWeights T Q i e := by
  unfold verificationWeights
  split_ifs <;> positivity

/-- Cut weight under `verificationWeights T Q i` equals `|δ_{Tᵢ}(R)| / qᵢ`. -/
lemma edgeWeight_verificationWeights {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (i : Fin k) (R : Finset V) :
    edgeWeight (verificationWeights T Q i) (cutEdges G.edgeFinset R) =
      ((tierCutEdges T G.edgeFinset R i).card : ℝ) / (Q.req i : ℝ) := by
  rw [edgeWeight_eq_sum]
  unfold verificationWeights
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 3
  ext e
  simp only [Finset.mem_filter, tierCutEdges_eq_cutEdges_inter, Finset.mem_inter]

/-- **Lemma 1.5 (Reduction of `(𝒯, 𝒬)`-FGC verification to multiobjective min-cut)**
(`lem:verification-to-multiobj-min-cut`, `main.tex`, L150-169): when `q₁ > 0` and `|V| ≥ 2`,
`G` is `(𝒯, 𝒬)`-FGC if and only if the multiobjective global min-cut under
`verificationWeights T Q` is at least `1`. -/
theorem isTierFGC_iff_multiObjMinCut_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (T : TierSystem G k) (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩)
    (hV : 2 ≤ Fintype.card V) :
    IsTierFGC T Q G.edgeFinset ↔
      1 ≤ multiObjMinCutVal (G := G) hk (verificationWeights T Q) := by
  rw [isTierFGC_iff, le_multiObjMinCutVal_iff hk (verificationWeights T Q) hV 1]
  constructor
  · intro hfgc R hR
    rcases (isSafeCut_iff).mp (hfgc.2 R hR) with ⟨i, hi⟩
    rw [le_multiObjCutVal_iff]
    refine ⟨i, ?_⟩
    rw [edgeWeight_verificationWeights]
    have hqi : (0 : ℝ) < (Q.req i : ℝ) := by
      have hle : Q.req ⟨0, hk⟩ ≤ Q.req i :=
        Q.mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
      exact_mod_cast lt_of_lt_of_le hq0 hle
    rw [one_le_div hqi]
    exact_mod_cast hi
  · intro hall
    refine ⟨Subset.rfl, fun R hR ↦ ?_⟩
    obtain ⟨i, hi⟩ := (le_multiObjCutVal_iff hk (verificationWeights T Q) R 1).mp (hall R hR)
    rw [edgeWeight_verificationWeights] at hi
    have hqi : (0 : ℝ) < (Q.req i : ℝ) := by
      have hle : Q.req ⟨0, hk⟩ ≤ Q.req i :=
        Q.mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
      exact_mod_cast lt_of_lt_of_le hq0 hle
    rw [one_le_div hqi] at hi
    exact isSafeCut_iff.mpr ⟨i, by exact_mod_cast hi⟩

/-- **Lemma 1.5 (Feasibility verification algorithm)** (`lem:verification-to-multiobj-min-cut`,
`main.tex`, L150-169): returns `(isFeasible, nodesVisited)`. -/
noncomputable def verifyTierFGC {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (T : TierSystem G k) (Q : TierReq k) : Bool × ℕ := by
  classical
  exact
    if Q.req ⟨0, hk⟩ = 0 then (true, 1)
    else if Fintype.card V < 2 then (true, 1)
    else
      let out := solveMultiObjMinCut G hk (verificationWeights T Q)
      (decide (1 ≤ out.1), out.2.2)

/-- Exactness and polynomial node-count bound for `verifyTierFGC`
(`lem:verification-to-multiobj-min-cut`, `main.tex`, L150-169). -/
theorem verifyTierFGC_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (T : TierSystem G k) (Q : TierReq k) :
    let out := verifyTierFGC hk T Q
    (out.1 = true ↔ IsTierFGC T Q G.edgeFinset) ∧
      out.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (2 * k) + 1 := by
  classical
  unfold verifyTierFGC
  split_ifs with hq0 hV
  · refine ⟨⟨fun _ ↦ isTierFGC_of_req_zero T Q hk hq0 Subset.rfl, fun _ ↦ rfl⟩,
      Nat.le_add_left 1 _⟩
  · refine ⟨⟨fun _ ↦ isTierFGC_iff.mpr ⟨Subset.rfl, fun R hR ↦ ?_⟩, fun _ ↦ rfl⟩,
      Nat.le_add_left 1 _⟩
    have hcard := (isNonTrivialCut_iff_card R).mp hR
    omega
  · push Not at hV
    have hqpos : 0 < Q.req ⟨0, hk⟩ := Nat.pos_of_ne_zero hq0
    have hmo := solveMultiObjMinCut_spec G hk
      (fun i e _ ↦ verificationWeights_nonneg T Q i e) hV
    exact ⟨by rw [decide_eq_true_iff, hmo.1, isTierFGC_iff_multiObjMinCut_ge_one hk T Q hqpos hV],
      hmo.2.1⟩

end FeasibilityVerification

end Papers.arxiv_2608_28313
