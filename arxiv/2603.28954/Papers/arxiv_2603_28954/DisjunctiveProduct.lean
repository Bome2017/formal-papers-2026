module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Krapivin, Benjamin Przybocki,
   Bernardo Subercaseaux, "Near-Optimal Encodings of Cardinality Constraints", arXiv:2603.28954,
   https://arxiv.org/abs/2603.28954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28954.BasicEncodings
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Disjunctive Generalized Product Encoding for `AtMost_k`

This module formalizes Section 4 (`main.tex:411-430`) and Appendix C (`appendix/dgpe.tex:1-32`)
of *Near-Optimal Encodings of Cardinality Constraints* (`arXiv:2603.28954`), establishing the
projection lemma (`lem-project`) and the disjunctive generalized product encoding
(`thm:amk-disjunctive-product`) using `2n + O(k n^{k/(k+1)})` clauses and
`O(k n^{k/(k+1)})` auxiliary variables.

## Main definitions

* `Papers.arxiv_2603_28954.omitCoord`: drop coordinate `d` from a tuple `Fin (k + 1) → α`.

## Main results

* `Papers.arxiv_2603_28954.lem_project` (`lem-project`): given `k` distinct points in `ℕ^k`
  (`k ≥ 1`), some coordinate projection keeps them distinct.
* `Papers.arxiv_2603_28954.thm_amk_disjunctive_product` (`thm:amk-disjunctive-product`):
  an encoding of `AtMost_k(x₁, ..., xₙ)` using `2n + O(k n^{k/(k+1)})` clauses and
  `O(k n^{k/(k+1)})` auxiliary variables for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2603_28954

open Cslib.Logic.PL

/-! ### Projection Lemma (`lem-project`, `appendix/dgpe.tex:2-9`) -/

/-- Drop coordinate `d` from a tuple `v : Fin (k + 1) → α`, denoted `\vec{i}/d` in
`appendix/dgpe.tex:1`. -/
def omitCoord {k : ℕ} {α : Type*} (d : Fin (k + 1)) (v : Fin (k + 1) → α) : Fin k → α :=
  Fin.removeNth d v

private theorem omitCoord_eq_iff {k : ℕ} {α : Type*} (d : Fin (k + 1))
    (u v : Fin (k + 1) → α) :
    omitCoord d u = omitCoord d v ↔ ∀ c : Fin (k + 1), c ≠ d → u c = v c := by
  constructor
  · intro h c hcd
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hcd
    exact congrFun h j
  · intro h
    funext j
    exact h (d.succAbove j) (Fin.succAbove_ne d j)

/-- **Lemma `lem-project`** (`appendix/dgpe.tex:2-9`):
Given `m + 1` distinct points in `ℕ^{m + 1}`, there exists a coordinate `d : Fin (m + 1)` such that
omitting coordinate `d` keeps all `m + 1` points distinct. -/
theorem lem_project {m : ℕ} (pts : Fin (m + 1) → (Fin (m + 1) → ℕ))
    (hinj : Function.Injective pts) :
    ∃ d : Fin (m + 1), Function.Injective fun a => omitCoord d (pts a) := by
  classical
  by_contra hnone
  push Not at hnone
  -- For each coordinate `d`, pick a pair `(u d, v d)` of distinct points differing ONLY at `d`.
  have hex : ∀ d : Fin (m + 1), ∃ a b : Fin (m + 1),
      a ≠ b ∧ omitCoord d (pts a) = omitCoord d (pts b) := by
    intro d
    have hni := hnone d
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨a, b, heq, hne⟩ := hni
    exact ⟨a, b, hne, heq⟩
  choose u v huv_ne huv_eq using hex
  have huv_other : ∀ d c : Fin (m + 1), c ≠ d → pts (u d) c = pts (v d) c := fun d c hcd =>
    (omitCoord_eq_iff d _ _).mp (huv_eq d) c hcd
  have huv_at : ∀ d : Fin (m + 1), pts (u d) d ≠ pts (v d) d := by
    intro d heq
    apply huv_ne d
    apply hinj
    funext c
    by_cases hcd : c = d
    · exact hcd ▸ heq
    · exact huv_other d c hcd
  -- Define reachability using a subset `S` of coordinate-edges `{u d, v d}`.
  let step (S : Finset (Fin (m + 1))) (a b : Fin (m + 1)) : Prop :=
    ∃ d ∈ S, (a = u d ∧ b = v d) ∨ (a = v d ∧ b = u d)
  let reach (S : Finset (Fin (m + 1))) (a b : Fin (m + 1)) : Prop :=
    Relation.ReflTransGen (step S) a b
  have hreach_symm : ∀ (S : Finset (Fin (m + 1))) {a b}, reach S a b → reach S b a := by
    intro S a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rcases hstep with ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨d, hd, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩
  have hreach_mono : ∀ {S₁ S₂ : Finset (Fin (m + 1))}, S₁ ⊆ S₂ →
      ∀ {a b}, reach S₁ a b → reach S₂ a b := by
    intro S₁ S₂ hsub a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      rcases hs with ⟨d, hd, hpair⟩
      exact Relation.ReflTransGen.tail ih ⟨d, hsub hd, hpair⟩
  have hreach_inv : ∀ (S : Finset (Fin (m + 1))) {a b}, reach S a b →
      ∀ c, c ∉ S → pts a c = pts b c := by
    intro S a b h c hc
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ih.trans (huv_other d c fun hcd => hc (hcd ▸ hd))
      · exact ih.trans (huv_other d c fun hcd => hc (hcd ▸ hd)).symm
  -- Canonical representative of the connected component of `a` in `reach S`.
  let comp (S : Finset (Fin (m + 1))) (a : Fin (m + 1)) : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun b => reach S a b
  have hmem_comp_self : ∀ S a, a ∈ comp S a := fun S a =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hcomp_eq : ∀ S {a b}, reach S a b → comp S a = comp S b := by
    intro S a b hab
    ext x
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (hreach_symm S hab).trans h, fun h => hab.trans h⟩
  let comps (S : Finset (Fin (m + 1))) : Finset (Finset (Fin (m + 1))) :=
    Finset.univ.image (comp S)
  -- Each added edge `d ∉ S` connects two distinct components of `S`, strictly reducing `|comps S|`.
  have hcount : ∀ S : Finset (Fin (m + 1)), (comps S).card + S.card ≤ m + 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hle : (comps ∅).card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
      simpa using hle
    | @insert d S hd ih =>
      have hne_comp : comp S (u d) ≠ comp S (v d) := by
        intro heq
        have hv_in : v d ∈ comp S (u d) := heq ▸ hmem_comp_self S (v d)
        have hreach_uv : reach S (u d) (v d) := (Finset.mem_filter.mp hv_in).2
        exact huv_at d (hreach_inv S hreach_uv d hd)
      have hreach_uv' : reach (insert d S) (u d) (v d) :=
        Relation.ReflTransGen.single ⟨d, Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩
      have hcomp_uv' : comp (insert d S) (u d) = comp (insert d S) (v d) :=
        hcomp_eq (insert d S) hreach_uv'
      -- Map each `C ∈ comps S` to `comp (insert d S) (C.min' _)` (merging `u d` and `v d`).
      let f : Finset (Fin (m + 1)) → Finset (Fin (m + 1)) := fun C =>
        if h : C.Nonempty then comp (insert d S) (C.min' h) else ∅
      have hf_apply : ∀ a : Fin (m + 1), f (comp S a) = comp (insert d S) a := by
        intro a
        have hne : (comp S a).Nonempty := ⟨a, hmem_comp_self S a⟩
        simp only [f, hne, ↓reduceDIte]
        have hmin_mem : (comp S a).min' hne ∈ comp S a := Finset.min'_mem _ hne
        have hmin_reach : reach S a ((comp S a).min' hne) := (Finset.mem_filter.mp hmin_mem).2
        exact (hcomp_eq (insert d S) (hreach_mono (Finset.subset_insert d S) hmin_reach)).symm
      have himg : comps (insert d S) = (comps S).image f := by
        ext C
        simp only [comps, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨comp S a, ⟨a, rfl⟩, hf_apply a⟩
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨a, (hf_apply a).symm⟩
      -- Since `f (comp S (u d)) = f (comp S (v d))` with `comp S (u d) ≠ comp S (v d)`,
      -- `comps (insert d S)` is covered by `((comps S).erase (comp S (v d))).image f`.
      have hsub : comps (insert d S) ⊆ ((comps S).erase (comp S (v d))).image f := by
        rw [himg]
        intro C hC
        obtain ⟨D, hDS, rfl⟩ := Finset.mem_image.mp hC
        by_cases hDv : D = comp S (v d)
        · subst hDv
          refine Finset.mem_image.mpr ⟨comp S (u d),
            Finset.mem_erase.mpr ⟨hne_comp, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
          rw [hf_apply, hf_apply, hcomp_uv']
        · exact Finset.mem_image.mpr ⟨D, Finset.mem_erase.mpr ⟨hDv, hDS⟩, rfl⟩
      have hv_mem : comp S (v d) ∈ comps S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hlt : (comps (insert d S)).card < (comps S).card := by
        calc
          (comps (insert d S)).card ≤ (((comps S).erase (comp S (v d))).image f).card :=
            Finset.card_le_card hsub
          _ ≤ ((comps S).erase (comp S (v d))).card := Finset.card_image_le
          _ < (comps S).card := Finset.card_erase_lt_of_mem hv_mem
      rw [Finset.card_insert_of_notMem hd]
      omega
  have hall := hcount Finset.univ
  have hpos : 0 < (comps Finset.univ).card :=
    Finset.card_pos.mpr ⟨comp Finset.univ ⟨0, Nat.succ_pos m⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  simp only [Finset.card_univ, Fintype.card_fin] at hall
  omega

/-- Corollary of `lem-project` for any `Finset` of at most `m + 1` points in `Fin (m + 1) → ℕ`:
there exists a coordinate `d : Fin (m + 1)` on which `omitCoord d` is injective on `I`. -/
theorem lem_project_finset {m : ℕ} (I : Finset (Fin (m + 1) → ℕ)) (hcard : I.card ≤ m + 1) :
    ∃ d : Fin (m + 1), Set.InjOn (omitCoord d) (I : Set (Fin (m + 1) → ℕ)) := by
  classical
  -- Pad `I` with distinct fresh constant tuples `(B + j, ..., B + j)` beyond the max entry of `I`.
  let B : ℕ := (I.sup fun v => Finset.univ.sup v) + 1
  have hltB : ∀ v ∈ I, ∀ c : Fin (m + 1), v c < B := by
    intro v hv c
    have h1 : v c ≤ Finset.univ.sup v := Finset.le_sup (f := v) (Finset.mem_univ c)
    have h2 : Finset.univ.sup v ≤ I.sup fun w => Finset.univ.sup w :=
      Finset.le_sup (f := fun w => Finset.univ.sup w) hv
    omega
  let e := I.equivFin
  let pts : Fin (m + 1) → (Fin (m + 1) → ℕ) := fun a =>
    if h : a.val < I.card then (e.symm ⟨a.val, h⟩).1 else fun _ => B + a.val
  have hinj : Function.Injective pts := by
    intro a b hab
    by_cases ha : a.val < I.card <;> by_cases hb : b.val < I.card
    · simp only [pts, ha, hb, ↓reduceDIte] at hab
      have hsub : e.symm ⟨a.val, ha⟩ = e.symm ⟨b.val, hb⟩ := Subtype.ext hab
      have hfin := e.symm.injective hsub
      exact Fin.ext (congrArg (Fin.val : Fin I.card → ℕ) hfin)
    · exfalso
      simp only [pts, ha, hb, ↓reduceDIte] at hab
      have h0 := congrFun hab ⟨0, Nat.succ_pos m⟩
      have hlt := hltB _ (e.symm ⟨a.val, ha⟩).2 ⟨0, Nat.succ_pos m⟩
      omega
    · exfalso
      simp only [pts, ha, hb, ↓reduceDIte] at hab
      have h0 := congrFun hab ⟨0, Nat.succ_pos m⟩
      have hlt := hltB _ (e.symm ⟨b.val, hb⟩).2 ⟨0, Nat.succ_pos m⟩
      omega
    · simp only [pts, ha, hb, ↓reduceDIte] at hab
      have h0 := congrFun hab ⟨0, Nat.succ_pos m⟩
      exact Fin.ext (by omega)
  obtain ⟨d, hd⟩ := lem_project pts hinj
  refine ⟨d, fun v₁ hv₁ v₂ hv₂ heq => ?_⟩
  let a₁ : Fin (m + 1) := ⟨(e ⟨v₁, hv₁⟩).val, lt_of_lt_of_le (e ⟨v₁, hv₁⟩).isLt hcard⟩
  let a₂ : Fin (m + 1) := ⟨(e ⟨v₂, hv₂⟩).val, lt_of_lt_of_le (e ⟨v₂, hv₂⟩).isLt hcard⟩
  have hpts₁ : pts a₁ = v₁ := by
    have hlt : a₁.val < I.card := (e ⟨v₁, hv₁⟩).isLt
    simp only [pts, hlt, ↓reduceDIte]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨v₁, hv₁⟩)
  have hpts₂ : pts a₂ = v₂ := by
    have hlt : a₂.val < I.card := (e ⟨v₂, hv₂⟩).isLt
    simp only [pts, hlt, ↓reduceDIte]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨v₂, hv₂⟩)
  have haeq : a₁ = a₂ := hd (by dsimp only; rw [hpts₁, hpts₂]; exact heq)
  rw [← hpts₁, ← hpts₂, haeq]

/-! ### Disjunctive Generalized Product Encoding (`thm:amk-disjunctive-product`) -/

/-- Auxiliary helper: `Fin.removeNth` commutes across index `0` and `d.succ`. -/
private theorem removeNth_zero_succ {m : ℕ} {α : Type*} (d : Fin (m + 1))
    (v : Fin (m + 2) → α) :
    Fin.removeNth d (Fin.removeNth 0 v) = Fin.removeNth 0 (Fin.removeNth d.succ v) := by
  funext j
  simp only [Fin.removeNth, Fin.succAbove_zero]
  congr 1
  exact (Fin.succ_succAbove_succ d j).symm

/-- Real power inequality used in Case 1 (`n ≤ (k + 1)^(k + 1)`). -/
private theorem nat_le_two_mul_k_rpow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hle : n ≤ (k + 1) ^ (k + 1)) :
    (n : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hleR : (n : ℝ) ≤ ((k : ℝ) + 1) ^ (k + 1) := by exact_mod_cast hle
  have hroot : (n : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ (k : ℝ) + 1 := by
    calc
      (n : ℝ) ^ (1 / ((k : ℝ) + 1))
          ≤ (((k : ℝ) + 1) ^ (k + 1 : ℕ)) ^ (1 / ((k : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) hleR (by positivity)
      _ = (((k : ℝ) + 1) ^ ((k : ℝ) + 1)) ^ (1 / ((k : ℝ) + 1)) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
      _ = ((k : ℝ) + 1) ^ (((k : ℝ) + 1) * (1 / ((k : ℝ) + 1))) :=
            (Real.rpow_mul (by positivity) _ _).symm
      _ = (k : ℝ) + 1 := by
            have hne : (k : ℝ) + 1 ≠ 0 := by positivity
            rw [mul_one_div_cancel hne, Real.rpow_one]
  have hsum : (1 : ℝ) / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) = 1 := by
    rw [← add_div, add_comm, div_self (by positivity)]
  have hsplit : (n : ℝ) =
      (n : ℝ) ^ (1 / ((k : ℝ) + 1)) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
    rw [← Real.rpow_add hnpos, hsum, Real.rpow_one]
  have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc
    (n : ℝ) = (n : ℝ) ^ (1 / ((k : ℝ) + 1)) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := hsplit
    _ ≤ (2 * (k : ℝ)) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (hroot.trans hk2) (by positivity)

/-- Real power inequality used in Case 2 (`n > (k + 1)^(k + 1)`): setting `p = ⌈n^{1/(k+1)}⌉`,
we have `n ≤ p^(k + 1)` and `p^k ≤ 3 * n^{k/(k + 1)}`. -/
private theorem ceil_rpow_bounds {k n : ℕ} (hk : 1 ≤ k) (hgt : (k + 1) ^ (k + 1) < n) :
    let x : ℝ := (n : ℝ) ^ (1 / ((k : ℝ) + 1))
    let p : ℕ := Nat.ceil x
    1 ≤ p ∧ n ≤ p ^ (k + 1) ∧ (p : ℝ) ^ k ≤ 3 * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
  intro x p
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < (k + 1) ^ (k + 1) := by positivity
    have : 0 < n := by omega
    positivity
  have hgtR : ((k : ℝ) + 1) ^ (k + 1 : ℕ) < (n : ℝ) := by exact_mod_cast hgt
  have hx_gt : (k : ℝ) + 1 < x := by
    have hpow : (((k : ℝ) + 1) ^ (k + 1 : ℕ)) ^ (1 / ((k : ℝ) + 1)) < x :=
      Real.rpow_lt_rpow (by positivity) hgtR (by positivity)
    have hlhs : (((k : ℝ) + 1) ^ (k + 1 : ℕ)) ^ (1 / ((k : ℝ) + 1)) = (k : ℝ) + 1 := by
      rw [← Real.rpow_natCast]
      push_cast
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
    rwa [hlhs] at hpow
  have hx_pos : 0 < x := by linarith
  have hp_ge : x ≤ (p : ℝ) := Nat.le_ceil x
  have hp_lt : (p : ℝ) < x + 1 := Nat.ceil_lt_add_one (le_of_lt hx_pos)
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) < (p : ℝ) := by linarith
    have : 1 < p := by exact_mod_cast this
    omega
  have hn_le_pow : n ≤ p ^ (k + 1) := by
    suffices h : (n : ℝ) ≤ (p : ℝ) ^ (k + 1 : ℕ) by exact_mod_cast h
    calc
      (n : ℝ) = x ^ ((k : ℝ) + 1) := by
        dsimp only [x]
        rw [← Real.rpow_mul (le_of_lt hnpos), one_div_mul_cancel (by positivity), Real.rpow_one]
      _ = x ^ (k + 1 : ℕ) := by rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (p : ℝ) ^ (k + 1 : ℕ) := pow_le_pow_left₀ (le_of_lt hx_pos) hp_ge (k + 1)
  have hratio : (p : ℝ) / x ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
    have h1 : (p : ℝ) / x ≤ 1 + 1 / x := by
      rw [div_le_iff₀ hx_pos]
      have : (1 + 1 / x) * x = x + 1 := by field_simp
      linarith
    have h2 : 1 / x ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hkpos (le_of_lt hx_gt)
    calc
      (p : ℝ) / x ≤ 1 + 1 / x := h1
      _ ≤ 1 / ((k : ℝ) + 1) + 1 := by linarith
      _ ≤ Real.exp (1 / ((k : ℝ) + 1)) := Real.add_one_le_exp _
  have hpow_ratio : ((p : ℝ) / x) ^ k ≤ 3 := by
    calc
      ((p : ℝ) / x) ^ k ≤ (Real.exp (1 / ((k : ℝ) + 1))) ^ k :=
        pow_le_pow_left₀ (by positivity) hratio k
      _ = Real.exp ((k : ℝ) * (1 / ((k : ℝ) + 1))) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_one hkpos]
        linarith
      _ ≤ 3 := le_of_lt Real.exp_one_lt_three
  have hxk : x ^ k = (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos), one_div_mul_eq_div]
  have hpk : (p : ℝ) ^ k ≤ 3 * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
    have hxkp : 0 < x ^ k := pow_pos hx_pos k
    have hdiv : (p : ℝ) ^ k / x ^ k ≤ 3 := by rwa [← div_pow]
    rw [div_le_iff₀ hxkp] at hdiv
    rwa [hxk] at hdiv
  exact ⟨hp1, hn_le_pow, hpk⟩

/-- **Theorem `thm:amk-disjunctive-product`** (`main.tex:415-417`, `appendix/dgpe.tex:11-32`):
There exists a universal constant `C > 0` such that for all `k ≥ 1` and `n : ℕ`, there is a CNF
encoding of `AtMost_k(x₁, ..., xₙ)` using at most `2n + C · k · n^{k/(k+1)}` clauses and at most
`C · k · n^{k/(k+1)}` auxiliary variables. -/
theorem thm_amk_disjunctive_product :
    ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ, 1 ≤ k →
      ∃ (m : ℕ) (φ : CNF (Fin n ⊕ Fin m)),
        Encodes (atMostK k n) φ ∧
        (φ.length : ℝ) ≤ 2 * (n : ℝ) + C * (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) ∧
        (m : ℝ) ≤ C * (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
  classical
  refine ⟨70, by norm_num, fun k n hk => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, [], ?_, ?_, ?_⟩
    · rw [encodes_iff]
      intro τ
      rw [atMostK_eq_true_iff]
      simp
    · simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add]
      positivity
    · simp only [Nat.cast_zero]
      positivity
  · by_cases hsmall : n ≤ (k + 1) ^ (k + 1)
    · obtain ⟨m, φ, henc, hcl, hm⟩ := exists_linear_amk_encoding k n
      have hn_bd := nat_le_two_mul_k_rpow hk (Nat.pos_of_ne_zero hn0) hsmall
      have hclR : (φ.length : ℝ) ≤ 16 * (n : ℝ) := by exact_mod_cast hcl
      have hmR : (m : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hm
      refine ⟨m, φ, henc, ?_, ?_⟩ <;> linarith
    · -- Large regime `n > (k + 1)^(k + 1)`: construct the disjunctive generalized product encoding.
      have hgt : (k + 1) ^ (k + 1) < n := lt_of_not_ge hsmall
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      let x : ℝ := (n : ℝ) ^ (1 / (((k' + 1 : ℕ) : ℝ) + 1))
      let p : ℕ := Nat.ceil x
      obtain ⟨hp1, hn_le_pow, hpk_le⟩ := ceil_rpow_bounds (k := k' + 1) (n := n) (by omega) hgt
      -- Embed `Fin n` injectively into `Fin (k' + 2) → Fin p`.
      let eTuple : (Fin (k' + 2) → Fin p) ≃ Fin (p ^ (k' + 2)) :=
        Fintype.equivFinOfCardEq (by simp)
      let idx : Fin n → (Fin (k' + 2) → Fin p) := fun i =>
        eTuple.symm ⟨i.val, lt_of_lt_of_le i.isLt hn_le_pow⟩
      have hidx_inj : Function.Injective idx := fun i j h => by
        have hfin := eTuple.symm.injective h
        exact Fin.ext (congrArg (Fin.val : Fin (p ^ (k' + 2)) → ℕ) hfin)
      -- Bijection between `Fin (k' + 1) → Fin p` and `Fin (p ^ (k' + 1))` for the `AMk` subroutine.
      let eSlice : (Fin (k' + 1) → Fin p) ≃ Fin (p ^ (k' + 1)) :=
        Fintype.equivFinOfCardEq (by simp)
      obtain ⟨mAMk, φAMk, hencAMk, hclAMk, hmAMk⟩ :=
        exists_linear_amk_encoding (k' + 1) (p ^ (k' + 1))
      -- Structured auxiliary variable type, flattened to `Fin m` at the end.
      let Aux :=
        (Fin (k' + 2) × (Fin (k' + 1) → Fin p)) ⊕
        Fin (k' + 1) ⊕
        (Fin (k' + 1) × Fin mAMk) ⊕
        (Fin (k' + 1) × (Fin k' → Fin p) × Fin p) ⊕
        Fin (k' + 1)
      let Avar (d : Fin (k' + 2)) (v : Fin (k' + 1) → Fin p) : Fin n ⊕ Aux :=
        Sum.inr (Sum.inl (d, v))
      let wVar (d : Fin (k' + 1)) : Fin n ⊕ Aux :=
        Sum.inr (Sum.inr (Sum.inl d))
      let amkAux (d : Fin (k' + 1)) (a : Fin mAMk) : Fin n ⊕ Aux :=
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, a))))
      let amo4Aux (d : Fin (k' + 1)) (u : Fin k' → Fin p) (a : Fin p) : Fin n ⊕ Aux :=
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, u, a)))))
      let amo5Aux (a : Fin (k' + 1)) : Fin n ⊕ Aux :=
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))
      -- Constraint (1): `x_i → A_{0, idx i / 0}` (`n` clauses).
      let c1 : CNF (Fin n ⊕ Aux) :=
        (List.finRange n).map fun i =>
          [(Sum.inl i, false), (Avar 0 (Fin.removeNth 0 (idx i)), true)]
      -- Constraint (2): `x_i → ⋁_{d : Fin (k'+1)} A_{d.succ, idx i / d.succ}` (`n` clauses).
      let c2 : CNF (Fin n ⊕ Aux) :=
        (List.finRange n).map fun i =>
          (Sum.inl i, false) ::
            (List.finRange (k' + 1)).map fun d =>
              (Avar d.succ (Fin.removeNth d.succ (idx i)), true)
      -- Constraint (3): `⋀_{d : Fin (k'+1)} AMk({A_{d.succ, v} | v})`.
      let amkMap (d : Fin (k' + 1)) : Fin (p ^ (k' + 1)) ⊕ Fin mAMk → Fin n ⊕ Aux :=
        Sum.elim (fun r => Avar d.succ (eSlice.symm r)) (amkAux d)
      let c3 : CNF (Fin n ⊕ Aux) :=
        (List.finRange (k' + 1)).flatMap fun d => φAMk.relabel (amkMap d)
      -- Constraint (4): `⋀_{d, u} (¬w_d ∨ AMO({A_{0, insertNth d a u} | a : Fin p}))`.
      let amo4Map (d : Fin (k' + 1)) (u : Fin k' → Fin p) : Fin p ⊕ Fin p → Fin n ⊕ Aux :=
        Sum.elim (fun a => Avar 0 (Fin.insertNth d a u)) (amo4Aux d u)
      let allU : List (Fin k' → Fin p) := (Finset.univ : Finset (Fin k' → Fin p)).toList
      have hallU_len : allU.length = p ^ k' := by simp [allU]
      have hmem_allU : ∀ u : Fin k' → Fin p, u ∈ allU :=
        fun u => Finset.mem_toList.mpr (Finset.mem_univ u)
      let c4 : CNF (Fin n ⊕ Aux) :=
        (List.finRange (k' + 1)).flatMap fun d =>
          allU.flatMap fun u =>
            gatedCNF (wVar d, false) ((seqCounterAMO p).relabel (amo4Map d u))
      -- Constraint (5): `AMO({w_d | d : Fin (k'+1)})`.
      let amo5Map : Fin (k' + 1) ⊕ Fin (k' + 1) → Fin n ⊕ Aux := Sum.elim wVar amo5Aux
      let c5 : CNF (Fin n ⊕ Aux) := (seqCounterAMO (k' + 1)).relabel amo5Map
      -- Constraint (6): `⋀_{d, v} (¬A_{d.succ, v} ∨ w_d)`.
      let allV : List (Fin (k' + 1) → Fin p) :=
        (Finset.univ : Finset (Fin (k' + 1) → Fin p)).toList
      have hallV_len : allV.length = p ^ (k' + 1) := by simp [allV]
      have hmem_allV : ∀ v : Fin (k' + 1) → Fin p, v ∈ allV := fun v =>
        Finset.mem_toList.mpr (Finset.mem_univ v)
      let c6 : CNF (Fin n ⊕ Aux) :=
        (List.finRange (k' + 1)).flatMap fun d =>
          allV.map fun v => [(Avar d.succ v, false), (wVar d, true)]
      let φRaw : CNF (Fin n ⊕ Aux) := c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6
      -- Prove `Encodes (atMostK (k' + 1) n) φRaw`.
      have hEncRaw : Encodes (atMostK (k' + 1) n) φRaw := by
        rw [encodes_iff]
        intro τ
        rw [atMostK_eq_true_iff]
        constructor
        · -- Completeness: at most `k' + 1` inputs are true.
          intro hcard
          let T : Finset (Fin n) := Finset.univ.filter fun i => τ i = true
          let I₁ : Finset (Fin (k' + 1) → Fin p) := T.image fun i => Fin.removeNth 0 (idx i)
          have hI₁_card : I₁.card ≤ k' + 1 := Finset.card_image_le.trans hcard
          -- Lift `I₁` into `Fin (k' + 1) → ℕ` and apply `lem_project_finset`.
          let toNatVec (v : Fin (k' + 1) → Fin p) : Fin (k' + 1) → ℕ := fun c => (v c).val
          have htoNat_inj : Function.Injective toNatVec := fun v₁ v₂ h =>
            funext fun c => Fin.ext (congrFun h c)
          let I₁Nat : Finset (Fin (k' + 1) → ℕ) := I₁.image toNatVec
          have hI₁Nat_card : I₁Nat.card ≤ k' + 1 := Finset.card_image_le.trans hI₁_card
          obtain ⟨d₀, hd₀_nat⟩ := lem_project_finset I₁Nat hI₁Nat_card
          have hd₀ : Set.InjOn (Fin.removeNth d₀) (I₁ : Set (Fin (k' + 1) → Fin p)) := by
            intro v₁ hv₁ v₂ hv₂ heq
            have hnat : omitCoord d₀ (toNatVec v₁) = omitCoord d₀ (toNatVec v₂) := by
              funext j
              exact congrArg Fin.val (congrFun heq j)
            exact htoNat_inj (hd₀_nat (Finset.mem_image_of_mem _ hv₁)
              (Finset.mem_image_of_mem _ hv₂) hnat)
          -- Define `A`, `w`, and auxiliary witnesses for (3), (4), (5).
          let aVal (d : Fin (k' + 2)) (v : Fin (k' + 1) → Fin p) : Bool :=
            if d = 0 then decide (∃ i : Fin n, τ i = true ∧ Fin.removeNth 0 (idx i) = v)
            else if d = d₀.succ then
              decide (∃ i : Fin n, τ i = true ∧ Fin.removeNth d₀.succ (idx i) = v)
            else false
          let wVal (d : Fin (k' + 1)) : Bool := decide (d = d₀)
          -- Witness for (3): for each `d`, at most `k' + 1` of `{aVal d.succ v}` are true.
          have hamk_ok : ∀ d : Fin (k' + 1),
              atMostK (k' + 1) (p ^ (k' + 1)) (fun r => aVal d.succ (eSlice.symm r)) = true := by
            intro d
            rw [atMostK_eq_true_iff]
            by_cases hdd : d = d₀
            · subst hdd
              have hsub : (Finset.univ.filter fun r : Fin (p ^ (k' + 1)) =>
                  aVal d.succ (eSlice.symm r) = true) ⊆
                  T.image fun i => eSlice (Fin.removeNth d.succ (idx i)) := by
                intro r hr
                have ha := (Finset.mem_filter.mp hr).2
                have hne0 : d.succ ≠ 0 := Fin.succ_ne_zero d
                simp only [aVal, hne0, ↓reduceIte, decide_eq_true_eq] at ha
                obtain ⟨i, hτi, hi_eq⟩ := ha
                refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτi⟩, ?_⟩
                rw [hi_eq, Equiv.apply_symm_apply]
              exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard)
            · have hempty : (Finset.univ.filter fun r : Fin (p ^ (k' + 1)) =>
                  aVal d.succ (eSlice.symm r) = true) = ∅ := by
                ext r
                have hne0 : d.succ ≠ 0 := Fin.succ_ne_zero d
                have hne' : d.succ ≠ d₀.succ := fun h => hdd (Fin.succ_inj.mp h)
                simp [aVal, hne0, hne']
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le _
          have hexAMk : ∀ d : Fin (k' + 1), ∃ σ : Fin mAMk → Bool,
              φAMk.eval (Sum.elim (fun r => aVal d.succ (eSlice.symm r)) σ) = true := fun d =>
            (encodes_iff.mp hencAMk _).mp (hamk_ok d)
          choose σAMk hσAMk using hexAMk
          -- Witness for (4) at `d = d₀` (for `d ≠ d₀`, `wVal d = false` satisfies the gate!).
          have hamo4_ok : ∀ u : Fin k' → Fin p,
              atMostOne p (fun a => aVal 0 (Fin.insertNth d₀ a u)) = true := by
            intro u
            rw [atMostOne_eq_true_iff]
            intro a₁ a₂ ha₁ ha₂
            simp only [aVal, ↓reduceIte, decide_eq_true_eq] at ha₁ ha₂
            obtain ⟨i₁, hτ₁, h₁⟩ := ha₁
            obtain ⟨i₂, hτ₂, h₂⟩ := ha₂
            have hm₁ : Fin.insertNth d₀ a₁ u ∈ I₁ :=
              Finset.mem_image.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₁⟩, h₁⟩
            have hm₂ : Fin.insertNth d₀ a₂ u ∈ I₁ :=
              Finset.mem_image.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₂⟩, h₂⟩
            have hrem : Fin.removeNth d₀ (Fin.insertNth (α := fun _ => Fin p) d₀ a₁ u) =
                Fin.removeNth d₀ (Fin.insertNth (α := fun _ => Fin p) d₀ a₂ u) := by
              rw [Fin.removeNth_insertNth, Fin.removeNth_insertNth]
            have hins : Fin.insertNth (α := fun _ => Fin p) d₀ a₁ u =
                Fin.insertNth (α := fun _ => Fin p) d₀ a₂ u := hd₀ hm₁ hm₂ hrem
            have hsame := congrFun hins d₀
            simpa only [Fin.insertNth_apply_same] using hsame
          have hexAMO4 : ∀ u : Fin k' → Fin p, ∃ σ : Fin p → Bool,
              (seqCounterAMO p).eval
                (Sum.elim (fun a => aVal 0 (Fin.insertNth d₀ a u)) σ) = true := fun u =>
            (encodes_iff.mp (encodes_seqCounterAMO p) _).mp (hamo4_ok u)
          choose σAMO4 hσAMO4 using hexAMO4
          -- Witness for (5): `wVal` has a single `true` entry at `d₀`.
          obtain ⟨σAMO5, hσAMO5⟩ :=
            (encodes_iff.mp (encodes_seqCounterAMO (k' + 1)) wVal).mp (atMostOne_single d₀)
          let σAux : Aux → Bool := fun x =>
            match x with
            | Sum.inl (d, v) => aVal d v
            | Sum.inr (Sum.inl d) => wVal d
            | Sum.inr (Sum.inr (Sum.inl (d, a))) => σAMk d a
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, u, a)))) =>
                if d = d₀ then σAMO4 u a else false
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr a))) => σAMO5 a
          refine ⟨σAux, ?_⟩
          let σAll := Sum.elim τ σAux
          simp only [φRaw, CNF.eval_append, Bool.and_eq_true]
          refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · -- (1)
            rw [CNF.eval_eq_true_iff]
            intro cl hcl
            obtain ⟨i, -, rfl⟩ := List.mem_map.mp hcl
            rw [Clause.eval_eq_true_iff]
            cases hτi : τ i with
            | false => exact ⟨(Sum.inl i, false), by simp, by simp [hτi]⟩
            | true =>
              refine ⟨(Avar 0 (Fin.removeNth 0 (idx i)), true), by simp, ?_⟩
              simp only [Avar, Sum.elim_inr, σAux, aVal, ↓reduceIte, decide_eq_true_eq]
              exact ⟨i, hτi, rfl⟩
          · -- (2)
            rw [CNF.eval_eq_true_iff]
            intro cl hcl
            obtain ⟨i, -, rfl⟩ := List.mem_map.mp hcl
            rw [Clause.eval_eq_true_iff]
            cases hτi : τ i with
            | false => exact ⟨(Sum.inl i, false), by simp, by simp [hτi]⟩
            | true =>
              refine ⟨(Avar d₀.succ (Fin.removeNth d₀.succ (idx i)), true),
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d₀, List.mem_finRange _, rfl⟩), ?_⟩
              have hne0 : d₀.succ ≠ 0 := Fin.succ_ne_zero d₀
              simp only [Avar, Sum.elim_inr, σAux, aVal, hne0, ↓reduceIte, decide_eq_true_eq]
              exact ⟨i, hτi, rfl⟩
          · -- (3)
            rw [CNF.eval_flatMap_eq_true_iff]
            intro d _
            rw [CNF.eval_relabel]
            have hcomp : σAll ∘ amkMap d =
                Sum.elim (fun r => aVal d.succ (eSlice.symm r)) (σAMk d) := by
              funext v; cases v <;> rfl
            rw [hcomp]
            exact hσAMk d
          · -- (4)
            rw [CNF.eval_flatMap_eq_true_iff]
            intro d _
            rw [CNF.eval_flatMap_eq_true_iff]
            intro u _
            rw [eval_gatedCNF_eq_true_iff]
            by_cases hdd : d = d₀
            · subst hdd
              right
              rw [CNF.eval_relabel]
              have hcomp : σAll ∘ amo4Map d u =
                  Sum.elim (fun a => aVal 0 (Fin.insertNth d a u)) (σAMO4 u) := by
                funext v; cases v <;> simp [σAll, amo4Map, Avar, amo4Aux, σAux]
              rw [hcomp]
              exact hσAMO4 u
            · left
              simp [wVar, σAux, wVal, hdd]
          · -- (5)
            rw [CNF.eval_relabel]
            have hcomp : σAll ∘ amo5Map = Sum.elim wVal σAMO5 := by
              funext v; cases v <;> rfl
            rw [hcomp]
            exact hσAMO5
          · -- (6)
            rw [CNF.eval_flatMap_eq_true_iff]
            intro d _
            rw [CNF.eval_eq_true_iff]
            intro cl hcl
            obtain ⟨v, -, rfl⟩ := List.mem_map.mp hcl
            rw [Clause.eval_eq_true_iff]
            by_cases hdd : d = d₀
            · subst hdd
              exact ⟨(wVar d, true), by simp, by simp [wVar, σAux, wVal]⟩
            · have hne0 : d.succ ≠ 0 := Fin.succ_ne_zero d
              have hne' : d.succ ≠ d₀.succ := fun h => hdd (Fin.succ_inj.mp h)
              exact ⟨(Avar d.succ v, false), by simp,
                by simp [Avar, σAux, aVal, hne0, hne']⟩
        · -- Soundness: any satisfying assignment has at most `k' + 1` true inputs.
          rintro ⟨σAux, hsat⟩
          let σAll := Sum.elim τ σAux
          simp only [φRaw, CNF.eval_append, Bool.and_eq_true] at hsat
          obtain ⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩ := hsat
          let T : Finset (Fin n) := Finset.univ.filter fun i => τ i = true
          by_cases hT0 : T = ∅
          · change T.card ≤ k' + 1
            rw [hT0, Finset.card_empty]
            exact Nat.zero_le _
          · obtain ⟨i₀, hi₀T⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
            have hτ₀ : τ i₀ = true := (Finset.mem_filter.mp hi₀T).2
            -- Helper: (1) forces `A_{0, idx i / 0} = true` for every `i ∈ T`.
            have hA0 : ∀ i ∈ T, σAll (Avar 0 (Fin.removeNth 0 (idx i))) = true := by
              intro i hi
              have hτi : τ i = true := (Finset.mem_filter.mp hi).2
              have hcl := (CNF.eval_eq_true_iff _ _).mp hs1 _
                (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
              rw [Clause.eval_eq_true_iff] at hcl
              obtain ⟨l, hl, hval⟩ := hcl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · simp [hτi] at hval
              · simpa using hval
            -- Helper: (6) forces `A_{d.succ, v} = true → w_d = true`.
            have hA_imp_w : ∀ (d : Fin (k' + 1)) (v : Fin (k' + 1) → Fin p),
                σAll (Avar d.succ v) = true → σAll (wVar d) = true := by
              intro d v hAv
              have hd := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hs6 d (List.mem_finRange _)
              have hcl := (CNF.eval_eq_true_iff _ _).mp hd _
                (List.mem_map.mpr ⟨v, hmem_allV v, rfl⟩)
              rw [Clause.eval_eq_true_iff] at hcl
              obtain ⟨l, hl, hval⟩ := hcl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · change σAll (Avar d.succ v) = false at hval
                rw [hAv] at hval
                exact absurd hval (by decide)
              · simpa using hval
            -- Helper: (2) forces `∃ d, A_{d.succ, idx i / d.succ} = true` for every `i ∈ T`.
            have hA_ex : ∀ i ∈ T, ∃ d : Fin (k' + 1),
                σAll (Avar d.succ (Fin.removeNth d.succ (idx i))) = true := by
              intro i hi
              have hτi : τ i = true := (Finset.mem_filter.mp hi).2
              have hcl := (CNF.eval_eq_true_iff _ _).mp hs2 _
                (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
              rw [Clause.eval_eq_true_iff] at hcl
              obtain ⟨l, hl, hval⟩ := hcl
              rcases List.mem_cons.mp hl with rfl | hl'
              · simp [hτi] at hval
              · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hl'
                exact ⟨d, by simpa using hval⟩
            -- From `i₀ ∈ T`, get a unique `d₀` with `w_{d₀} = true` via (5).
            obtain ⟨d₀, hAd₀⟩ := hA_ex i₀ hi₀T
            have hw₀ : σAll (wVar d₀) = true := hA_imp_w d₀ _ hAd₀
            have hw_amo : atMostOne (k' + 1) (fun d => σAll (wVar d)) = true := by
              refine (encodes_iff.mp (encodes_seqCounterAMO (k' + 1)) _).mpr
                ⟨fun a => σAll (amo5Aux a), ?_⟩
              rw [CNF.eval_relabel] at hs5
              have hcomp : Sum.elim (fun d => σAll (wVar d)) (fun a => σAll (amo5Aux a)) =
                  σAll ∘ amo5Map := by funext v; cases v <;> rfl
              rwa [hcomp]
            have hw_uniq : ∀ d : Fin (k' + 1), σAll (wVar d) = true → d = d₀ := fun d hd =>
              (atMostOne_eq_true_iff.mp hw_amo) d d₀ hd hw₀
            -- Hence for EVERY `i ∈ T`, `A_{d₀.succ, idx i / d₀.succ} = true`.
            have hAd₀_all :
                ∀ i ∈ T, σAll (Avar d₀.succ (Fin.removeNth d₀.succ (idx i))) = true := by
              intro i hi
              obtain ⟨d, hAd⟩ := hA_ex i hi
              have hdeq : d = d₀ := hw_uniq d (hA_imp_w d _ hAd)
              rwa [hdeq] at hAd
            -- By (4) at `d₀` (since `w_{d₀} = true`), `i ↦ idx i / d₀.succ` is injective on `T`!
            have hinj_T : Set.InjOn (fun i => Fin.removeNth d₀.succ (idx i)) (T : Set (Fin n)) := by
              intro i₁ hi₁ i₂ hi₂ heq
              let u₁ := Fin.removeNth 0 (idx i₁)
              let u₂ := Fin.removeNth 0 (idx i₂)
              have hrem_eq : Fin.removeNth d₀ u₁ = Fin.removeNth d₀ u₂ := by
                simp only [u₁, u₂, removeNth_zero_succ, heq]
              let u := Fin.removeNth d₀ u₁
              have hs4d := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hs4 d₀ (List.mem_finRange _)
              have hs4u := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hs4d u (hmem_allU u)
              rw [eval_gatedCNF_eq_true_iff] at hs4u
              have hamo_u : ((seqCounterAMO p).relabel (amo4Map d₀ u)).eval σAll = true := by
                rcases hs4u with hgate | hok
                · have hgate' : (σAll (wVar d₀) == false) = true := hgate
                  rw [hw₀] at hgate'
                  exact absurd hgate' (by decide)
                · exact hok
              have hamo4 : atMostOne p (fun a => σAll (Avar 0 (Fin.insertNth d₀ a u))) = true := by
                refine (encodes_iff.mp (encodes_seqCounterAMO p) _).mpr
                  ⟨fun a => σAll (amo4Aux d₀ u a), ?_⟩
                rw [CNF.eval_relabel] at hamo_u
                have hcomp :
                    Sum.elim (fun a => σAll (Avar 0 (Fin.insertNth d₀ a u)))
                      (fun a => σAll (amo4Aux d₀ u a)) = σAll ∘ amo4Map d₀ u := by
                  funext v; cases v <;> rfl
                rwa [hcomp]
              have hu1_ins : Fin.insertNth d₀ (u₁ d₀) u = u₁ := Fin.insertNth_self_removeNth d₀ u₁
              have hu2_ins : Fin.insertNth d₀ (u₂ d₀) u = u₂ := by
                rw [show u = Fin.removeNth d₀ u₂ from hrem_eq]
                exact Fin.insertNth_self_removeNth d₀ u₂
              have hcoord_eq : u₁ d₀ = u₂ d₀ :=
                (atMostOne_eq_true_iff.mp hamo4) (u₁ d₀) (u₂ d₀)
                  (hu1_ins.symm ▸ hA0 i₁ hi₁) (hu2_ins.symm ▸ hA0 i₂ hi₂)
              have hu_eq : u₁ = u₂ := by rw [← hu1_ins, ← hu2_ins, hcoord_eq]
              apply hidx_inj
              funext c
              by_cases hc0 : c = 0
              · subst hc0
                have hne : (0 : Fin (k' + 2)) ≠ d₀.succ := (Fin.succ_ne_zero d₀).symm
                exact (omitCoord_eq_iff d₀.succ _ _).mp heq 0 hne
              · exact (omitCoord_eq_iff 0 _ _).mp hu_eq c hc0
            -- By (3) at `d₀`, at most `k' + 1` of `{A_{d₀.succ, v}}` are true, so `T.card ≤ k'+1`.
            have hs3d := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hs3 d₀ (List.mem_finRange _)
            rw [CNF.eval_relabel] at hs3d
            have hamk3 : atMostK (k' + 1) (p ^ (k' + 1))
                (fun r => σAll (Avar d₀.succ (eSlice.symm r))) = true := by
              refine (encodes_iff.mp hencAMk _).mpr ⟨fun a => σAll (amkAux d₀ a), ?_⟩
              have hcomp :
                  Sum.elim (fun r => σAll (Avar d₀.succ (eSlice.symm r)))
                    (fun a => σAll (amkAux d₀ a)) = σAll ∘ amkMap d₀ := by
                funext v; cases v <;> rfl
              rwa [hcomp]
            have hbound := atMostK_eq_true_iff.mp hamk3
            have hsub : T.image (fun i => eSlice (Fin.removeNth d₀.succ (idx i))) ⊆
                Finset.univ.filter fun r : Fin (p ^ (k' + 1)) =>
                  σAll (Avar d₀.succ (eSlice.symm r)) = true := by
              intro r hr
              obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hr
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [Equiv.symm_apply_apply]
              exact hAd₀_all i hiT
            have hinj_e : Set.InjOn (fun i => eSlice (Fin.removeNth d₀.succ (idx i)))
                (T : Set (Fin n)) := fun a ha b hb h =>
              hinj_T ha hb (eSlice.injective h)
            calc
              T.card = (T.image fun i => eSlice (Fin.removeNth d₀.succ (idx i))).card :=
                (Finset.card_image_of_injOn hinj_e).symm
              _ ≤ (Finset.univ.filter fun r : Fin (p ^ (k' + 1)) =>
                    σAll (Avar d₀.succ (eSlice.symm r)) = true).card := Finset.card_le_card hsub
              _ ≤ k' + 1 := hbound
      -- Relabel `Aux` to `Fin (Fintype.card Aux)`.
      let m := Fintype.card Aux
      let eAux : Aux ≃ Fin m := Fintype.equivFin Aux
      let φ : CNF (Fin n ⊕ Fin m) := relabelEnc (Equiv.refl (Fin n)) eAux φRaw
      have hEnc : Encodes (atMostK (k' + 1) n) φ :=
        encodes_relabelEnc (Equiv.refl (Fin n)) eAux hEncRaw
      -- Count clauses of `φ`.
      have hc1_len : c1.length = n := by simp [c1]
      have hc2_len : c2.length = n := by simp [c2]
      have hc3_len : c3.length ≤ (k' + 1) * (16 * p ^ (k' + 1)) := by
        have hlen : c3.length = (k' + 1) * φAMk.length := by
          simp [c3, CNF.relabel, List.length_flatMap]
        rw [hlen]
        exact Nat.mul_le_mul_left _ hclAMk
      have hc4_len : c4.length ≤ (k' + 1) * (3 * p ^ (k' + 1)) := by
        have hinner : ∀ d : Fin (k' + 1),
            (allU.flatMap fun u =>
              gatedCNF (wVar d, false) ((seqCounterAMO p).relabel (amo4Map d u))).length ≤
              3 * p ^ (k' + 1) := by
          intro d
          have h1 : (allU.flatMap fun u =>
              gatedCNF (wVar d, false) ((seqCounterAMO p).relabel (amo4Map d u))).length =
              allU.length * (seqCounterAMO p).length := by
            simp [List.length_flatMap, CNF.relabel]
          rw [h1, hallU_len]
          calc
            p ^ k' * (seqCounterAMO p).length ≤ p ^ k' * (3 * p) :=
              Nat.mul_le_mul_left _ (length_seqCounterAMO_le p)
            _ = 3 * p ^ (k' + 1) := by ring
        calc
          c4.length = ((List.finRange (k' + 1)).map fun d =>
              (allU.flatMap fun u =>
                gatedCNF (wVar d, false) ((seqCounterAMO p).relabel (amo4Map d u))).length).sum :=
            List.length_flatMap
          _ ≤ ((List.finRange (k' + 1)).map fun _ => 3 * p ^ (k' + 1)).sum :=
            List.sum_le_sum fun d _ => hinner d
          _ = (k' + 1) * (3 * p ^ (k' + 1)) := by simp
      have hc5_len : c5.length ≤ 3 * (k' + 1) := by
        simpa [c5, CNF.relabel] using length_seqCounterAMO_le (k' + 1)
      have hc6_len : c6.length = (k' + 1) * p ^ (k' + 1) := by
        simp [c6, List.length_flatMap, hallV_len]
      have hpow_ge1 : 1 ≤ p ^ (k' + 1) := Nat.one_le_pow _ _ hp1
      have hcl_nat : φ.length ≤ 2 * n + 23 * (k' + 1) * p ^ (k' + 1) := by
        rw [length_relabelEnc]
        simp only [φRaw, List.length_append]
        have hk3 : 3 * (k' + 1) ≤ 3 * (k' + 1) * p ^ (k' + 1) :=
          Nat.le_mul_of_pos_right _ hpow_ge1
        linarith
      -- Count auxiliary variables `m = Fintype.card Aux`.
      have hm_nat : m ≤ 8 * (k' + 1) * p ^ (k' + 1) := by
        have hcardAux : m =
            (k' + 2) * p ^ (k' + 1) + (k' + 1) + (k' + 1) * mAMk +
            (k' + 1) * p ^ k' * p + (k' + 1) := by
          simp only [m, Aux, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fun]
          ring
        have h1 : (k' + 2) * p ^ (k' + 1) ≤ 2 * (k' + 1) * p ^ (k' + 1) := by
          have : k' + 2 ≤ 2 * (k' + 1) := by omega
          exact Nat.mul_le_mul_right _ this
        have h2 : (k' + 1) * mAMk ≤ 3 * (k' + 1) * p ^ (k' + 1) := by
          calc
            (k' + 1) * mAMk ≤ (k' + 1) * (3 * p ^ (k' + 1)) := Nat.mul_le_mul_left _ hmAMk
            _ = 3 * (k' + 1) * p ^ (k' + 1) := by ring
        have h3 : (k' + 1) * p ^ k' * p = (k' + 1) * p ^ (k' + 1) := by ring
        have h4 : k' + 1 ≤ (k' + 1) * p ^ (k' + 1) := Nat.le_mul_of_pos_right _ hpow_ge1
        linarith
      -- Convert natural bounds to real bounds using `p ^ (k' + 1) ≤ 3 * n ^ ((k' + 1) / (k' + 2))`.
      have hclR : (φ.length : ℝ) ≤
          2 * (n : ℝ) + 23 * ((k' + 1 : ℕ) : ℝ) * (p : ℝ) ^ (k' + 1) := by
        exact_mod_cast hcl_nat
      have hmR : (m : ℝ) ≤ 8 * ((k' + 1 : ℕ) : ℝ) * (p : ℝ) ^ (k' + 1) := by
        exact_mod_cast hm_nat
      have hkpos : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by positivity
      have hmul1 : ((k' + 1 : ℕ) : ℝ) * (p : ℝ) ^ (k' + 1) ≤
          3 * ((k' + 1 : ℕ) : ℝ) * (n : ℝ) ^ (((k' + 1 : ℕ) : ℝ) / (((k' + 1 : ℕ) : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_left hpk_le hkpos
        linarith
      refine ⟨m, φ, hEnc, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2603_28954
