module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.MouldSymmetry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Universal Moulds and the Linearization Mould `Na^•`

Formalizes universal moulds factored through weight functions `ω : α → ℂ` and the mould of
linearization `Na^•` (`La_r` and singular locus `Sa_r`) from Section 3 of
Jacky Cresson and Jordy Palafox, "Variance of vector fields -- Definition and properties"
(`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.Mould.weightVec`,
  `Papers.arxiv_2601_05382.Mould.evalUniversal`,
  `Papers.arxiv_2601_05382.Mould.IsUniversalOn`,
  `Papers.arxiv_2601_05382.Mould.IsUniversal`,
  `Papers.arxiv_2601_05382.Mould.isUniversal_iff_eq_on_map`:
  universal moulds factored through weight maps `ω : α → ℂ`.
- `Papers.arxiv_2601_05382.Mould.laPrefixSum`, `Papers.arxiv_2601_05382.Mould.singLocus`,
  `Papers.arxiv_2601_05382.Mould.La`, `Papers.arxiv_2601_05382.Mould.naMould`,
  `Papers.arxiv_2601_05382.Mould.naMould_symmetral_of_nonresonant`:
  the linearization mould `Na^•` and its symmetrality on non-resonant alphabets.

## Source correspondence

- `main.tex` (`\label{universal}`, lines 211–248).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- None in Section 3 universality or `Na^•` definitions formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2601_05382

namespace Mould

section Universal

variable {α : Type*}

/-- Tuple of letter weights `(ω(n₁), ..., ω(n_r))` attached to a word `w = [n₁, ..., n_r]`. -/
def weightVec (ω : α → ℂ) (w : List α) : Fin w.length → ℂ :=
  fun i ↦ ω (w[i])

@[simp] theorem weightVec_apply (ω : α → ℂ) (w : List α) (i : Fin w.length) :
    weightVec ω w i = ω (w[i]) := rfl

/-- Universal mould induced by a family `F : (r : ℕ) → (Fin r → ℂ) → ℂ` and weight map `ω`. -/
def evalUniversal (F : (r : ℕ) → (Fin r → ℂ) → ℂ) (ω : α → ℂ) : Mould α :=
  ⟨fun w ↦ F w.length (weightVec ω w)⟩

@[simp] theorem evalUniversal_apply (F : (r : ℕ) → (Fin r → ℂ) → ℂ) (ω : α → ℂ) (w : List α) :
    evalUniversal F ω w = F w.length (weightVec ω w) := rfl

/-- A mould `M` is universal on an alphabet `A` (relative to weight map `ω`) if there exists a
family `F_r : ℂ^r → ℂ` such that `M w = F_{|w|}(ω(w))` for all words `w ∈ A^*`. -/
def IsUniversalOn (A : Set α) (ω : α → ℂ) (M : Mould α) : Prop :=
  ∃ F : (r : ℕ) → (Fin r → ℂ) → ℂ,
    ∀ w : List α, (∀ x ∈ w, x ∈ A) → M w = F w.length (weightVec ω w)

/-- A mould `M` is globally universal relative to `ω` if `M = evalUniversal F ω` for some `F`. -/
def IsUniversal (ω : α → ℂ) (M : Mould α) : Prop :=
  ∃ F : (r : ℕ) → (Fin r → ℂ) → ℂ, ∀ w : List α, M w = F w.length (weightVec ω w)

theorem isUniversalOn_evalUniversal (A : Set α) (F : (r : ℕ) → (Fin r → ℂ) → ℂ) (ω : α → ℂ) :
    IsUniversalOn A ω (evalUniversal F ω) :=
  ⟨F, fun _ _ ↦ rfl⟩

theorem isUniversal_evalUniversal (F : (r : ℕ) → (Fin r → ℂ) → ℂ) (ω : α → ℂ) :
    IsUniversal ω (evalUniversal F ω) :=
  ⟨F, fun _ ↦ rfl⟩

theorem IsUniversal.isUniversalOn {ω : α → ℂ} {M : Mould α} (hM : IsUniversal ω M) (A : Set α) :
    IsUniversalOn A ω M :=
  let ⟨F, hF⟩ := hM
  ⟨F, fun w _ ↦ hF w⟩

private lemma fin_fun_congr {F : (r : ℕ) → (Fin r → ℂ) → ℂ} {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (x : Fin r₁ → ℂ) (y : Fin r₂ → ℂ)
    (hxy : ∀ i : Fin r₁, x i = y ⟨i.val, hr ▸ i.isLt⟩) :
    F r₁ x = F r₂ y := by
  subst hr
  congr 1
  ext i
  exact hxy i

private lemma list_ofFn_weightVec (ω : α → ℂ) (w : List α) :
    List.ofFn (weightVec ω w) = w.map ω := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [weightVec_apply]

/-- Characterization of universality: `M` depends on a word `w` solely through `w.map ω`. -/
theorem isUniversal_iff_eq_on_map {ω : α → ℂ} {M : Mould α} :
    IsUniversal ω M ↔ ∀ u v : List α, u.map ω = v.map ω → M u = M v := by
  classical
  constructor
  · rintro ⟨F, hF⟩ u v huv
    have hlen : u.length = v.length := by
      have h := congrArg List.length huv
      simpa using h
    rw [hF u, hF v]
    refine fin_fun_congr hlen (weightVec ω u) (weightVec ω v) fun i ↦ ?_
    have hi := congrArg (fun l : List ℂ ↦ l[i.val]?) huv
    have hil1 : i.val < (u.map ω).length := by simp [i.isLt]
    have hil2 : i.val < (v.map ω).length := by simp; omega
    rw [List.getElem?_eq_getElem hil1, List.getElem?_eq_getElem hil2, Option.some.injEq] at hi
    simpa [weightVec_apply] using hi
  · intro h
    let F : (r : ℕ) → (Fin r → ℂ) → ℂ := fun r x ↦
      if h_ex : ∃ w : List α, w.map ω = List.ofFn x then M h_ex.choose else 0
    refine ⟨F, fun w ↦ ?_⟩
    have hex : ∃ u : List α, u.map ω = List.ofFn (weightVec ω w) :=
      ⟨w, (list_ofFn_weightVec ω w).symm⟩
    change M w = if h_ex : ∃ u : List α, u.map ω = List.ofFn (weightVec ω w)
      then M h_ex.choose else 0
    rw [dite_eq_left hex]
    refine h w hex.choose ?_
    rw [hex.choose_spec, list_ofFn_weightVec]

/-- `k`-th prefix sum `x₁ + ... + x_{k+1}` of `x : Fin r → ℂ`. -/
def laPrefixSum {r : ℕ} (x : Fin r → ℂ) (k : Fin r) : ℂ :=
  ∑ i : Fin r, if i.val ≤ k.val then x i else 0

/-- Singular locus `Sa_r` where at least one prefix sum `x₁ + ... + x_k` vanishes. -/
def singLocus (r : ℕ) : Set (Fin r → ℂ) :=
  {x | ∃ k : Fin r, laPrefixSum x k = 0}

@[simp] theorem mem_singLocus_iff {r : ℕ} {x : Fin r → ℂ} :
    x ∈ singLocus r ↔ ∃ k : Fin r, laPrefixSum x k = 0 := Iff.rfl

/-- The universal linearization coefficient function `La_r(x₁, ..., x_r)`. -/
noncomputable def La (r : ℕ) (x : Fin r → ℂ) : ℂ :=
  (∏ k : Fin r, laPrefixSum x k)⁻¹

/-- The linearization mould `Na^•` associated to `(La_r)` and weight map `ω`. -/
noncomputable def naMould (ω : α → ℂ) : Mould α :=
  evalUniversal La ω

@[simp] theorem naMould_nil (ω : α → ℂ) : naMould ω [] = 1 := by
  simp [naMould, evalUniversal, La]

theorem isUniversal_naMould (ω : α → ℂ) : IsUniversal ω (naMould ω) :=
  isUniversal_evalUniversal La ω

private lemma laPrefixSum_weightVec_eq (ω : α → ℂ) (w : List α) (k : ℕ) (hk : k < w.length) :
    laPrefixSum (weightVec ω w) ⟨k, hk⟩ =
      ∑ i ∈ Finset.range (k + 1), (w.map ω)[i]?.getD 0 := by
  rw [laPrefixSum]
  have hwrap : (∑ i : Fin w.length, if i.val ≤ k then weightVec ω w i else 0) =
      ∑ i : Fin w.length, if i.val ≤ k then (w.map ω)[i.val]?.getD 0 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [weightVec_apply]
  rw [hwrap, Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ k then (w.map ω)[i]?.getD 0 else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma prod_laPrefixSum_eq_range (ω : α → ℂ) (w : List α) :
    ∏ k : Fin w.length, laPrefixSum (weightVec ω w) k =
      ∏ k ∈ Finset.range w.length,
        ∑ i ∈ Finset.range (k + 1), (w.map ω)[i]?.getD 0 := by
  have hwrap : (∏ k : Fin w.length, laPrefixSum (weightVec ω w) k) =
      ∏ k : Fin w.length, ∑ i ∈ Finset.range (k.val + 1), (w.map ω)[i]?.getD 0 :=
    Finset.prod_congr rfl fun k _ ↦ laPrefixSum_weightVec_eq ω w k.val k.isLt
  rw [hwrap]
  exact Fin.prod_univ_eq_prod_range (fun k ↦ ∑ i ∈ Finset.range (k + 1), (w.map ω)[i]?.getD 0)
    w.length

private lemma naMould_eq_range_inv (ω : α → ℂ) (w : List α) :
    naMould ω w = (∏ k ∈ Finset.range w.length,
      ∑ i ∈ Finset.range (k + 1), (w.map ω)[i]?.getD 0)⁻¹ := by
  rw [naMould, evalUniversal_apply, La, prod_laPrefixSum_eq_range]

private lemma sum_range_map_eq (ω : α → ℂ) (w : List α) :
    (∑ i ∈ Finset.range w.length, (w.map ω)[i]?.getD 0) = (w.map ω).sum := by
  have hlen : (w.map ω).length = w.length := List.length_map ω
  rw [← hlen, ← Fin.sum_univ_eq_sum_range (fun i ↦ (w.map ω)[i]?.getD 0)]
  have hterm : ∀ i : Fin (w.map ω).length,
      (w.map ω)[i.val]?.getD 0 = (w.map ω)[i.val] := by
    intro i
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  simp_rw [hterm]
  exact Fin.sum_univ_getElem (w.map ω)

/-- On any non-resonant alphabet `A`, no word `w ∈ A^*` lies in the singular locus `Sa_{|w|}`. -/
theorem weightVec_notMem_singLocus_of_nonresonant (ω : α → ℂ) (A : Set α)
    (hres : ∀ w : List α, w ≠ [] → (∀ x ∈ w, x ∈ A) → (w.map ω).sum ≠ 0)
    {w : List α} (hw : ∀ x ∈ w, x ∈ A) :
    weightVec ω w ∉ singLocus w.length := by
  rintro ⟨k, hk⟩
  have hne : w.take (k.val + 1) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_take, List.length_nil] at hlen
    omega
  have hwA : ∀ x ∈ w.take (k.val + 1), x ∈ A := fun x hx ↦ hw x (List.mem_of_mem_take hx)
  apply hres _ hne hwA
  rw [← hk, ← sum_range_map_eq]
  have hlen_take : (w.take (k.val + 1)).length = k.val + 1 := by simp; omega
  rw [hlen_take]
  have h1 : ∑ i ∈ Finset.range (k.val + 1), ((w.take (k.val + 1)).map ω)[i]?.getD 0 =
      ∑ i ∈ Finset.range (k.val + 1), (w.map ω)[i]?.getD 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [List.map_take, List.getElem?_take_of_lt hi]
  rw [h1, ← laPrefixSum_weightVec_eq ω w k.val k.isLt]

private lemma naMould_append_singleton (ω : α → ℂ) (w : List α) (a : α)
    (hne : (w.map ω).sum + ω a ≠ 0) :
    ((w.map ω).sum + ω a) * naMould ω (w ++ [a]) = naMould ω w := by
  rw [naMould_eq_range_inv, naMould_eq_range_inv]
  have hlen : (w ++ [a]).length = w.length + 1 := by simp
  rw [hlen, Finset.prod_range_succ]
  have hfront : ∏ k ∈ Finset.range w.length, ∑ i ∈ Finset.range (k + 1),
        ((w ++ [a]).map ω)[i]?.getD 0 =
      ∏ k ∈ Finset.range w.length, ∑ i ∈ Finset.range (k + 1), (w.map ω)[i]?.getD 0 := by
    refine Finset.prod_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hk hi
    have hiw : i < (w.map ω).length := by simp; omega
    rw [List.map_append, List.getElem?_append_left hiw]
  have hlast : ∑ i ∈ Finset.range (w.length + 1), ((w ++ [a]).map ω)[i]?.getD 0 =
      (w.map ω).sum + ω a := by
    rw [Finset.sum_range_succ]
    have hpre : ∑ i ∈ Finset.range w.length, ((w ++ [a]).map ω)[i]?.getD 0 =
        ∑ i ∈ Finset.range w.length, (w.map ω)[i]?.getD 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hiw : i < (w.map ω).length := by simpa using hi
      rw [List.map_append, List.getElem?_append_left hiw]
    rw [hpre, sum_range_map_eq, List.map_append,
      List.getElem?_append_right (by simp : (w.map ω).length ≤ w.length)]
    simp
  rw [hfront, hlast, mul_inv, mul_left_comm, mul_inv_cancel₀ hne, mul_one]

private lemma sum_map_mem_shuffleWords (ω : α → ℂ) {u v z : List α}
    (hz : z ∈ List.shuffleWords u v) :
    (z.map ω).sum = (u.map ω).sum + (v.map ω).sum := by
  induction u generalizing v z with
  | nil =>
    simp only [List.shuffleWords_nil_left, List.mem_singleton] at hz
    subst hz; simp
  | cons a u ihu =>
    induction v generalizing z with
    | nil =>
      simp only [List.shuffleWords_nil_right, List.mem_singleton] at hz
      subst hz; simp
    | cons b v ihv =>
      rw [List.shuffleWords_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · simp [ihu hw]; ring
      · simp [ihv hw]; ring

/-- On any non-resonant alphabet `A` (every nonempty word in `A^*` has nonzero weight sum),
the linearization mould `naMould ω` satisfies the symmetral shuffle identity. -/
theorem naMould_symmetral_of_nonresonant (ω : α → ℂ) (A : Set α)
    (hres : ∀ w : List α, w ≠ [] → (∀ x ∈ w, x ∈ A) → (w.map ω).sum ≠ 0)
    (u v : List α) (hu : ∀ x ∈ u, x ∈ A) (hv : ∀ x ∈ v, x ∈ A) :
    List.shufSum (naMould ω) u v = naMould ω u * naMould ω v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have huA : ∀ x ∈ u, x ∈ A := fun x hx ↦ hu x (List.mem_append_left [a] hx)
      have hvA : ∀ x ∈ v, x ∈ A := fun x hx ↦ hv x (List.mem_append_left [b] hx)
      have hSu : (u.map ω).sum + ω a ≠ 0 := by
        simpa [List.map_append] using hres (u ++ [a]) (by simp) hu
      have hSv : (v.map ω).sum + ω b ≠ 0 := by
        simpa [List.map_append] using hres (v ++ [b]) (by simp) hv
      let S : ℂ := ((u.map ω).sum + ω a) + ((v.map ω).sum + ω b)
      have hS : S ≠ 0 := by
        have hsum : (((u ++ [a]) ++ (v ++ [b])).map ω).sum = S := by
          simp [S]; ring
        rw [← hsum]
        refine hres _ (by simp) fun x hx ↦ ?_
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hu x hx
        · exact hv x hx
      refine mul_left_cancel₀ hS ?_
      rw [List.shufSum_append_singleton, mul_add]
      have hpull : ∀ (c : ℂ) (f : List α → ℂ) (ls : List (List α)),
          c * (ls.map f).sum = (ls.map fun z ↦ c * f z).sum := by
        intro c f ls; induction ls with | nil => simp | cons _ _ ihs => simp [← ihs, mul_add]
      have ht1 : S * List.shufSum (fun w ↦ naMould ω (w ++ [a])) u (v ++ [b]) =
          List.shufSum (naMould ω) u (v ++ [b]) := by
        rw [List.shufSum_def, List.shufSum_def, hpull]
        refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
        have hSw : (w.map ω).sum + ω a = S := by
          rw [sum_map_mem_shuffleWords ω hw]
          simp [S]; ring
        rw [← hSw, naMould_append_singleton]
        rwa [hSw]
      have ht2 : S * List.shufSum (fun w ↦ naMould ω (w ++ [b])) (u ++ [a]) v =
          List.shufSum (naMould ω) (u ++ [a]) v := by
        rw [List.shufSum_def, List.shufSum_def, hpull]
        refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
        have hSw : (w.map ω).sum + ω b = S := by
          rw [sum_map_mem_shuffleWords ω hw]
          simp [S]; ring
        rw [← hSw, naMould_append_singleton]
        rwa [hSw]
      rw [ht1, ht2, ihu (v ++ [b]) huA hv, ihv hvA]
      have hna_u : ((u.map ω).sum + ω a) * naMould ω (u ++ [a]) = naMould ω u :=
        naMould_append_singleton ω u a hSu
      have hna_v : ((v.map ω).sum + ω b) * naMould ω (v ++ [b]) = naMould ω v :=
        naMould_append_singleton ω v b hSv
      rw [← hna_u, ← hna_v]
      simp only [S]
      ring

end Universal

end Mould

end Papers.arxiv_2601_05382
