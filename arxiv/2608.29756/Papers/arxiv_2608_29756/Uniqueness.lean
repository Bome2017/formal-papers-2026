module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29756.Existence

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the Order-`M` PRHS Quasi-Probability Distribution

This file formalizes Appendix A.3 (`main.tex:546-595`, Theorem `prop:uniqueness`) of
*Pathwise Random Hamiltonian Simulation* (`arXiv:2608.29756`): for every order `M` and every
generator alphabet `ι`, the top-degree linear map `q ↦ [deg = M] ∑_α q(α) E_α` is injective,
so the order-`M` quasi-probability solving `eq:kth_order_constraint` is unique and coincides with
the closed form `qDist M μ`.

## Main results

- `Papers.arxiv_2608_29756.topDegree_injective`: injectivity of the degree-`M` projection
  `q ↦ [deg = M] ∑_{α : Fin M → ι} q α • wordExp α`.
- `Papers.arxiv_2608_29756.isOrderMScheme_unique`: Theorem `prop:uniqueness` (`main.tex:549`).
- `Papers.arxiv_2608_29756.isOrderMScheme_eq_qDist`: any order-`M` scheme equals `qDist M μ`.
-/

namespace Papers.arxiv_2608_29756

open Finset FormalNoncommSeries
open scoped BigOperators

public section

/-! ### Step 1 & Step 2: Run-Count Contamination Bound and Diagonal-Block Formula -/

/-- Product of run exponentials `∏_{(g, c') ∈ s} exp(c' • ℒ_g)` in `FormalNoncommSeries ℝ ι`. -/
private noncomputable def prodRunExp {ι : Type*} [DecidableEq ι] (s : List (ι × ℕ)) :
    FormalNoncommSeries ℝ ι :=
  (s.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod

private lemma coeff_formalExp_nat_gen {ι : Type*} [DecidableEq ι] (g : ι) (c' : ℕ) (u : List ι) :
    (formalExp ((c' : ℝ) • gen g)).coeff u =
      if u = List.replicate u.length g then (c' : ℝ) ^ u.length / (u.length.factorial : ℝ)
      else 0 := by
  rw [formalExp_gen_eq_embedGen, coeff_embedGen]
  split_ifs with h
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
      Rat.smul_def, mul_one]
    push_cast
    rw [mul_one_div]
  · rfl

private lemma runDecomp_length_replicate_append_le {ι : Type*} [DecidableEq ι]
    (k : ℕ) (g : ι) (u : List ι) :
    (runDecomp (List.replicate k g ++ u)).length ≤ (runDecomp u).length + 1 := by
  cases k with
  | zero => simp
  | succ k' =>
    by_cases hhead : ∀ p ∈ (runDecomp u).head?, g ≠ p.1
    · rw [runDecomp_replicate_append g (k' + 1) (Nat.succ_pos k') u hhead]
      simp
    · push Not at hhead
      obtain ⟨p, hp, hpg⟩ := hhead
      cases hru : runDecomp u with
      | nil => simp [hru] at hp
      | cons q rest =>
        rw [hru] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        rcases q with ⟨g₀, c₀⟩
        dsimp only at hpg
        subst hpg
        have hvalid := isValidRunDecomp_runDecomp u
        rw [hru, isValidRunDecomp_cons_iff] at hvalid
        obtain ⟨hc₀, hvalid_rest, hrest_head⟩ := hvalid
        have hu_eq : u = List.replicate c₀ g ++ expandRuns rest := by
          have h := expandRuns_runDecomp u
          rw [hru, expandRuns_cons] at h
          exact h.symm
        have happ : List.replicate (k' + 1) g ++ u =
            List.replicate (k' + 1 + c₀) g ++ expandRuns rest := by
          rw [hu_eq, ← List.append_assoc, ← List.replicate_add]
        rw [happ, runDecomp_replicate_append g (k' + 1 + c₀) (by omega) (expandRuns rest)
          (by rw [runDecomp_expandRuns hvalid_rest]; exact hrest_head),
          runDecomp_expandRuns hvalid_rest]
        simp

/-- **Step 1 (`eq:uniq_triangular`, `main.tex:566`)**: if a word `w` appears with nonzero
coefficient in `prodRunExp s`, then `w` has at most `s.length` runs. -/
private lemma runDecomp_length_le_of_coeff_prodRunExp_ne_zero {ι : Type*} [DecidableEq ι] :
    ∀ (s : List (ι × ℕ)) (w : List ι),
      (prodRunExp s).coeff w ≠ 0 → (runDecomp w).length ≤ s.length
  | [], w, hw => by
    simp only [prodRunExp, List.map_nil, List.prod_nil, coeff_one] at hw
    have hnil : w = [] := by
      by_contra h
      exact hw (ite_eq_right_iff.mpr fun heq ↦ (h heq).elim)
    simp [hnil]
  | (g, c') :: tl, w, hw => by
    simp only [prodRunExp, List.map_cons, List.prod_cons, coeff_mul] at hw
    obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero hw
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1 : (formalExp ((c' : ℝ) • gen g)).coeff (w.take k) ≠ 0 := left_ne_zero_of_mul hne
    have h2 : (prodRunExp tl).coeff (w.drop k) ≠ 0 := right_ne_zero_of_mul hne
    have hrep : w.take k = List.replicate k g := by
      rw [coeff_formalExp_nat_gen] at h1
      by_contra hnot
      rw [List.length_take_of_le hk_le] at h1
      exact h1 (ite_eq_right_iff.mpr fun heq ↦ (hnot heq).elim)
    have hw_eq : w = List.replicate k g ++ w.drop k := by
      rw [← hrep, List.take_append_drop]
    have ih := runDecomp_length_le_of_coeff_prodRunExp_ne_zero tl (w.drop k) h2
    have hle := runDecomp_length_replicate_append_le k g (w.drop k)
    rw [← hw_eq] at hle
    simp only [List.length_cons]
    omega

/-- **Step 1 + Step 2 (`eq:uniq_triangular`, `eq:uniq_Tformula`, `main.tex:566-585`)**:
When `(runDecomp w).length = s.length`, the coefficient of `w` in `prodRunExp s` vanishes unless
`runDecomp w` has the same run-label sequence as `s`, in which case it equals
`∏_l (c'_l)^{c_l} / c_l!`. -/
private lemma coeff_prodRunExp_of_length_eq {ι : Type*} [DecidableEq ι] :
    ∀ (s : List (ι × ℕ)) (w : List ι),
      (runDecomp w).length = s.length →
      (prodRunExp s).coeff w =
        if (runDecomp w).map Prod.fst = s.map Prod.fst then
          (List.zipWith (fun p q ↦ (p.2 : ℝ) ^ q.2 / (q.2.factorial : ℝ)) s (runDecomp w)).prod
        else 0
  | [], w, hlen => by
    have hnil : runDecomp w = [] := List.eq_nil_of_length_eq_zero hlen
    have hwnil : w = [] := (runDecomp_eq_nil_iff w).mp hnil
    simp [prodRunExp, hwnil]
  | (g, c') :: tl, w, hlen => by
    cases hrw : runDecomp w with
    | nil =>
      rw [hrw] at hlen
      simp at hlen
    | cons p rrest =>
      rcases p with ⟨g₀, c₀⟩
      have hlen_rest : rrest.length = tl.length := by
        rw [hrw] at hlen
        simpa using hlen
      have hvalid := isValidRunDecomp_runDecomp w
      rw [hrw, isValidRunDecomp_cons_iff] at hvalid
      obtain ⟨hc₀_pos, hvalid_rest, hhead_ne⟩ := hvalid
      have hw_exp : w = List.replicate c₀ g₀ ++ expandRuns rrest := by
        have h := expandRuns_runDecomp w
        rw [hrw, expandRuns_cons] at h
        exact h.symm
      have hc₀_le : c₀ ≤ w.length := by
        rw [hw_exp, List.length_append, List.length_replicate]
        omega
      have hrun_rest : runDecomp (expandRuns rrest) = rrest := runDecomp_expandRuns hvalid_rest
      -- Only the cut `k = c₀` can contribute to the convolution sum
      simp only [prodRunExp, List.map_cons, List.prod_cons, coeff_mul]
      rw [sum_eq_single c₀]
      · have htake : w.take c₀ = List.replicate c₀ g₀ := by
          rw [hw_exp, List.take_append_of_le_length (by simp), List.take_replicate, min_self]
        have hdrop : w.drop c₀ = expandRuns rrest := by
          rw [hw_exp, List.drop_append_of_le_length (by simp), List.drop_replicate, Nat.sub_self,
            List.replicate_zero, List.nil_append]
        rw [htake, hdrop, coeff_formalExp_nat_gen, List.length_replicate]
        have hih := coeff_prodRunExp_of_length_eq tl (expandRuns rrest)
          (by rw [hrun_rest, hlen_rest])
        rw [hrun_rest] at hih
        rw [show ((tl.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod) = prodRunExp tl from rfl,
          hih]
        have hrep_iff : List.replicate c₀ g₀ = List.replicate c₀ g ↔ g₀ = g := by
          constructor
          · intro h
            have h0 := congrArg (fun l ↦ l[0]?) h
            have hlt : 0 < c₀ := by omega
            simp only [List.getElem?_replicate, hlt, ↓reduceIte, Option.some.injEq] at h0
            exact h0
          · rintro rfl; rfl
        simp only [List.cons.injEq, List.zipWith_cons_cons, List.prod_cons]
        by_cases hg : g₀ = g
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hrep_iff.mpr hg)).elim]
          by_cases htl : rrest.map Prod.fst = tl.map Prod.fst
          · rw [ite_eq_left_iff.mpr fun h ↦ (h htl).elim,
              ite_eq_left_iff.mpr fun h ↦ (h ⟨hg, htl⟩).elim]
          · rw [ite_eq_right_iff.mpr fun h ↦ (htl h).elim, mul_zero,
              ite_eq_right_iff.mpr fun h ↦ (htl h.2).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hg (hrep_iff.mp h)).elim, zero_mul,
            ite_eq_right_iff.mpr fun h ↦ (hg h.1).elim]
      · intro k hk hkc₀
        have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp hk)
        by_cases hlt : k < c₀
        · -- `w.drop k` still starts with a nonempty run of `g₀`, so has `tl.length + 1` runs
          have hdrop : w.drop k = List.replicate (c₀ - k) g₀ ++ expandRuns rrest := by
            rw [hw_exp, List.drop_append_of_le_length (by rw [List.length_replicate]; omega),
              List.drop_replicate]
          have hrun_drop : runDecomp (w.drop k) = (g₀, c₀ - k) :: rrest := by
            rw [hdrop, runDecomp_replicate_append g₀ (c₀ - k) (by omega) (expandRuns rrest)
              (by rw [hrun_rest]; exact hhead_ne), hrun_rest]
          have hzero : (prodRunExp tl).coeff (w.drop k) = 0 := by
            by_contra hne
            have hle := runDecomp_length_le_of_coeff_prodRunExp_ne_zero tl (w.drop k) hne
            rw [hrun_drop, List.length_cons, hlen_rest] at hle
            omega
          rw [show ((tl.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod) = prodRunExp tl from rfl,
            hzero, mul_zero]
        · -- `k > c₀`, so `w.take k` contains both `g₀` and the distinct head of `rrest`
          have hgt : c₀ < k := by omega
          have htake_not_rep : w.take k ≠ List.replicate (w.take k).length g := by
            intro hrep
            have hlen_take : (w.take k).length = k := List.length_take_of_le hk_le
            have hget0 := congrArg (fun l ↦ l[0]?) hrep
            have hgetc := congrArg (fun l ↦ l[c₀]?) hrep
            have h0_lt : 0 < k := by omega
            simp only [hlen_take, List.getElem?_take_of_lt h0_lt, List.getElem?_take_of_lt hgt,
              List.getElem?_replicate, h0_lt, hgt, ↓reduceIte] at hget0 hgetc
            have hw0 : w[0]? = some g₀ := by
              rw [hw_exp, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
              simp [show 0 < c₀ by omega]
            cases rrest with
            | nil =>
              rw [hw_exp, expandRuns_nil, List.append_nil, List.length_replicate] at hk_le
              omega
            | cons q rest =>
              have hq1 : 1 ≤ q.2 := isValidRunDecomp_pos hvalid_rest q List.mem_cons_self
              have hwc : w[c₀]? = some q.1 := by
                rw [hw_exp, List.getElem?_append_right (by simp), List.length_replicate,
                  Nat.sub_self, expandRuns_cons,
                  List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
                simp [show 0 < q.2 by omega]
              rw [hw0, Option.some.injEq] at hget0
              rw [hwc, Option.some.injEq] at hgetc
              exact hhead_ne q (by simp) (hget0.trans hgetc.symm)
          rw [coeff_formalExp_nat_gen,
            ite_eq_right_iff.mpr fun h ↦ (htake_not_rep h).elim, zero_mul]
      · intro hnot
        exact (hnot (mem_range.mpr (Nat.lt_succ_of_le hc₀_le))).elim

private lemma isValidRunDecomp_reverse {ι : Type*} {r : List (ι × ℕ)} (hr : IsValidRunDecomp r) :
    IsValidRunDecomp r.reverse := by
  have hpos : ∀ p ∈ r.reverse, 1 ≤ p.2 := fun p hp ↦
    isValidRunDecomp_pos hr p (List.mem_reverse.mp hp)
  have hch : r.reverse.IsChain (fun a b ↦ a.1 ≠ b.1) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have h1 := (List.isChain_iff_getElem.mp (isValidRunDecomp_isChain hr)) (r.length - 2 - i)
      (by omega)
    have hidx1 : r.length - 1 - i = r.length - 2 - i + 1 := by omega
    have hidx2 : r.length - 1 - (i + 1) = r.length - 2 - i := by omega
    simp only [hidx1, hidx2]
    exact h1.symm
  -- Build via `isValidRunDecomp_ofFn_replace` or direct induction on `r.reverse`
  have hbuild : ∀ (l : List (ι × ℕ)),
      (∀ p ∈ l, 1 ≤ p.2) → l.IsChain (fun a b ↦ a.1 ≠ b.1) → IsValidRunDecomp l := by
    intro l
    induction l with
    | nil => intro _ _; exact isValidRunDecomp_nil
    | cons a tl ih =>
      intro hp hc
      rw [isValidRunDecomp_cons_iff]
      refine ⟨hp a List.mem_cons_self, ih (fun p hp' ↦ hp p (List.mem_cons_of_mem _ hp')) ?_, ?_⟩
      · cases hc with
        | singleton => exact List.IsChain.nil
        | cons_cons _ htl => exact htl
      · intro p hp'
        cases tl with
        | nil => simp at hp'
        | cons q rest =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp'
          subst hp'
          cases hc with
          | cons_cons hne _ => exact hne
  exact hbuild r.reverse hpos hch

private lemma runTotalLen_reverse {ι : Type*} (r : List (ι × ℕ)) :
    runTotalLen r.reverse = runTotalLen r := by
  rw [← length_expandRuns, ← length_expandRuns]
  induction r with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨g, c⟩
    have hlen_app : ∀ a b : List (ι × ℕ),
        (expandRuns (a ++ b)).length = (expandRuns a).length + (expandRuns b).length := by
      intro a b
      induction a with
      | nil => simp
      | cons q rest iha =>
        rcases q with ⟨g', c'⟩
        simp only [List.cons_append, expandRuns_cons, List.length_append, List.length_replicate,
          iha]
        omega
    simp only [List.reverse_cons, hlen_app, expandRuns_cons, List.length_append,
      List.length_replicate, expandRuns_nil, List.length_nil, add_zero, ih]
    omega

/-! ### Step 3: Polynomial Isolation on Compositions -/

/-- The finite set of positive compositions `c : Fin L → ℕ` summing to `M`. -/
private def compFinset (M L : ℕ) : Finset (Fin L → ℕ) :=
  (Fintype.piFinset fun _ : Fin L ↦ Icc 1 M).filter fun c ↦ ∑ l : Fin L, c l = M

private lemma mem_compFinset {M L : ℕ} {c : Fin L → ℕ} :
    c ∈ compFinset M L ↔ (∀ l, 1 ≤ c l) ∧ ∑ l : Fin L, c l = M := by
  simp only [compFinset, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨h1, hsum⟩; exact ⟨fun l ↦ (h1 l).1, hsum⟩
  · rintro ⟨h1, hsum⟩
    refine ⟨fun l ↦ ⟨h1 l, ?_⟩, hsum⟩
    have hle : c l ≤ ∑ j : Fin L, c j := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ l)
    omega

/-- Linear evaluation predicate for Step 3: `∑_{c' ∈ Comp(M, L)} a(c') f(c') = 0`. -/
private def CompEvalZero (M L : ℕ) (a : (Fin L → ℕ) → ℝ) (f : (Fin L → ℝ) → ℝ) : Prop :=
  ∑ c' ∈ compFinset M L, a c' * f (fun l ↦ (c' l : ℝ)) = 0

private lemma compEvalZero_sub {M L : ℕ} {a : (Fin L → ℕ) → ℝ} {f g : (Fin L → ℝ) → ℝ}
    (hf : CompEvalZero M L a f) (hg : CompEvalZero M L a g) :
    CompEvalZero M L a (fun x ↦ f x - g x) := by
  unfold CompEvalZero at hf hg ⊢
  simp_rw [mul_sub, sum_sub_distrib]
  rw [hf, hg, sub_self]

private lemma compEvalZero_smul {M L : ℕ} {a : (Fin L → ℕ) → ℝ} (r : ℝ) {f : (Fin L → ℝ) → ℝ}
    (hf : CompEvalZero M L a f) :
    CompEvalZero M L a (fun x ↦ r * f x) := by
  unfold CompEvalZero at hf ⊢
  have h : (∑ c' ∈ compFinset M L, a c' * (r * f (fun l ↦ (c' l : ℝ)))) =
      r * ∑ c' ∈ compFinset M L, a c' * f (fun l ↦ (c' l : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
  rw [h, hf, mul_zero]

private lemma compEvalZero_sum {M L : ℕ} {a : (Fin L → ℕ) → ℝ} {κ : Type*} (s : Finset κ)
    (F : κ → (Fin L → ℝ) → ℝ) (hF : ∀ i ∈ s, CompEvalZero M L a (F i)) :
    CompEvalZero M L a (fun x ↦ ∑ i ∈ s, F i x) := by
  unfold CompEvalZero at hF ⊢
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i hi ↦ hF i hi

private lemma sum_update_add_one {L : ℕ} (d : Fin L → ℕ) (j : Fin L) :
    ∑ l : Fin L, Function.update d j (d j + 1) l = (∑ l : Fin L, d l) + 1 := by
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ d (mem_univ j), Function.update_self]
  have hrest : ∑ l ∈ univ.erase j, Function.update d j (d j + 1) l =
      ∑ l ∈ univ.erase j, d l :=
    sum_congr rfl fun l hl ↦ Function.update_of_ne (ne_of_mem_erase hl) _ _
  rw [hrest]
  omega

private lemma prod_pow_update_add_one {L : ℕ} (x : Fin L → ℝ) (d : Fin L → ℕ) (j : Fin L) :
    (∏ l : Fin L, (x l) ^ (Function.update d j (d j + 1) l)) =
      x j * ∏ l : Fin L, (x l) ^ (d l) := by
  rw [← mul_prod_erase _ (fun l ↦ (x l) ^ (Function.update d j (d j + 1) l)) (mem_univ j),
    ← mul_prod_erase _ (fun l ↦ (x l) ^ (d l)) (mem_univ j),
    Function.update_self, pow_succ', mul_assoc]
  congr 2
  refine prod_congr rfl fun l hl ↦ by
    rw [Function.update_of_ne (ne_of_mem_erase hl)]

/-- **Step 3 (`main.tex:587-592`)**: If `∑_{c' ∈ Comp(M, L)} a(c') ∏_l (c'_l)^{c_l - 1} = 0` for
every composition `c ∈ Comp(M, L)`, then `a(c') = 0` for every `c' ∈ Comp(M, L)`. -/
private lemma comp_monomial_linear_indep {M L : ℕ} (hM : 1 ≤ M) (hL : L ≤ M)
    {a : (Fin L → ℕ) → ℝ}
    (ha : ∀ c ∈ compFinset M L,
      ∑ c' ∈ compFinset M L, a c' * ∏ l : Fin L, (c' l : ℝ) ^ (c l - 1) = 0) :
    ∀ c' ∈ compFinset M L, a c' = 0 := by
  -- Base: all monomials of total degree exactly `M - L` satisfy `CompEvalZero`
  have hP_deg_eq : ∀ d : Fin L → ℕ, ∑ l : Fin L, d l = M - L →
      CompEvalZero M L a (fun x ↦ ∏ l : Fin L, (x l) ^ (d l)) := by
    intro d hd
    let c : Fin L → ℕ := fun l ↦ d l + 1
    have hc_mem : c ∈ compFinset M L := by
      rw [mem_compFinset]
      refine ⟨fun l ↦ by dsimp only [c]; omega, ?_⟩
      change ∑ l : Fin L, (d l + 1) = M
      rw [sum_add_distrib, hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    simpa [CompEvalZero, c] using ha c hc_mem
  -- Homogenization: all monomials of total degree `≤ M - L` satisfy `CompEvalZero`
  have hP_deg_le : ∀ (gap : ℕ) (d : Fin L → ℕ), ∑ l : Fin L, d l + gap = M - L →
      CompEvalZero M L a (fun x ↦ ∏ l : Fin L, (x l) ^ (d l)) := by
    intro gap
    induction gap with
    | zero =>
      intro d hd
      exact hP_deg_eq d (by omega)
    | succ gap ih =>
      intro d hd
      have hsum_step : CompEvalZero M L a (fun x ↦ ∑ j : Fin L, ∏ l : Fin L,
          (x l) ^ (Function.update d j (d j + 1) l)) := by
        refine compEvalZero_sum univ
          (fun j x ↦ ∏ l : Fin L, (x l) ^ (Function.update d j (d j + 1) l))
          fun j _ ↦ ih (Function.update d j (d j + 1)) ?_
        rw [sum_update_add_one]
        omega
      have hM_mul : (M : ℝ) * ∑ c' ∈ compFinset M L,
          a c' * ∏ l : Fin L, (c' l : ℝ) ^ (d l) = 0 := by
        have heq :
            (M : ℝ) * (∑ c' ∈ compFinset M L, a c' * ∏ l : Fin L, (c' l : ℝ) ^ (d l)) =
            ∑ c' ∈ compFinset M L, a c' * ∑ j : Fin L,
              ∏ l : Fin L, (c' l : ℝ) ^ (Function.update d j (d j + 1) l) := by
          rw [mul_sum]
          refine sum_congr rfl fun c' hc' ↦ ?_
          have hc'sum : ∑ j : Fin L, (c' j : ℝ) = (M : ℝ) := by
            exact_mod_cast (mem_compFinset.mp hc').2
          rw [← hc'sum, ← mul_assoc, mul_comm (∑ j, (c' j : ℝ)) (a c'), mul_assoc, sum_mul]
          congr 1
          refine sum_congr rfl fun j _ ↦ ?_
          exact (prod_pow_update_add_one (fun l ↦ (c' l : ℝ)) d j).symm
        rw [heq]
        exact hsum_step
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hM_mul).resolve_left hM0
  -- Any product of a monomial and linear factors `(x_{i y} - r y)` of total degree `≤ M - L`
  have hP_lin_prod : ∀ {κ : Type} [DecidableEq κ] (s : Finset κ) (idx : κ → Fin L) (r : κ → ℝ)
      (d : Fin L → ℕ), (∑ l : Fin L, d l) + s.card ≤ M - L →
      CompEvalZero M L a (fun x ↦ (∏ l : Fin L, (x l) ^ (d l)) * ∏ y ∈ s, (x (idx y) - r y)) := by
    intro κ _ s idx r
    induction s using Finset.induction_on with
    | empty =>
      intro d hd
      have h1 : CompEvalZero M L a (fun x ↦ ∏ l : Fin L, (x l) ^ (d l)) :=
        hP_deg_le ((M - L) - ∑ l, d l) d (by simp at hd; omega)
      simpa [CompEvalZero] using h1
    | @insert y s hy ih =>
      intro d hd
      rw [card_insert_of_notMem hy] at hd
      have h1 : CompEvalZero M L a (fun x ↦
          (∏ l : Fin L, (x l) ^ (Function.update d (idx y) (d (idx y) + 1) l)) *
            ∏ z ∈ s, (x (idx z) - r z)) := by
        refine ih (Function.update d (idx y) (d (idx y) + 1)) ?_
        rw [sum_update_add_one]
        omega
      have h2 := compEvalZero_smul (r y) (ih d (by omega))
      have hdiff := compEvalZero_sub h1 h2
      have hfun : (fun x : Fin L → ℝ ↦
          (∏ l : Fin L, (x l) ^ (d l)) * ∏ z ∈ insert y s, (x (idx z) - r z)) =
          (fun x ↦
            (∏ l : Fin L, (x l) ^ (Function.update d (idx y) (d (idx y) + 1) l)) *
              ∏ z ∈ s, (x (idx z) - r z) -
            r y * ((∏ l : Fin L, (x l) ^ (d l)) * ∏ z ∈ s, (x (idx z) - r z))) := by
        ext x
        rw [prod_insert hy, prod_pow_update_add_one]
        ring
      rw [hfun]
      exact hdiff
  -- Isolate each target composition `cStar ∈ compFinset M L`
  intro cStar hcStar
  let S : Finset (Σ _ : Fin L, ℕ) := (univ : Finset (Fin L)).sigma fun l ↦ Ico 1 (cStar l)
  have hScard : S.card = M - L := by
    rw [card_sigma]
    have hsum : ∑ l : Fin L, (Ico 1 (cStar l)).card = ∑ l : Fin L, (cStar l - 1) := by
      refine sum_congr rfl fun l _ ↦ by simp
    rw [hsum]
    have h1 := (mem_compFinset.mp hcStar).1
    have h2 := (mem_compFinset.mp hcStar).2
    have hadd : (∑ l : Fin L, (cStar l - 1)) + L = M := by
      calc
        (∑ l : Fin L, (cStar l - 1)) + L
          = (∑ l : Fin L, (cStar l - 1)) + ∑ _l : Fin L, 1 := by simp
        _ = ∑ l : Fin L, (cStar l - 1 + 1) := by rw [← sum_add_distrib]
        _ = ∑ l : Fin L, cStar l := sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (h1 l)
        _ = M := h2
    omega
  have hP_iso := hP_lin_prod (κ := Σ _ : Fin L, ℕ) S Sigma.fst (fun p ↦ (p.2 : ℝ)) (fun _ ↦ 0)
    (by simp [hScard])
  unfold CompEvalZero at hP_iso
  simp only [pow_zero, prod_const_one, one_mul] at hP_iso
  -- Evaluate the isolating product at every `c' ∈ compFinset M L`
  have hiso_zero : ∀ c' ∈ compFinset M L, c' ≠ cStar →
      ∏ p ∈ S, ((c' p.1 : ℝ) - (p.2 : ℝ)) = 0 := by
    intro c' hc' hne
    have hex : ∃ l : Fin L, c' l < cStar l := by
      by_contra hall
      push Not at hall
      have heq_all : ∀ l ∈ (univ : Finset (Fin L)), cStar l = c' l := by
        have hsum_eq : ∑ l ∈ (univ : Finset (Fin L)), cStar l = ∑ l ∈ univ, c' l := by
          rw [(mem_compFinset.mp hcStar).2, (mem_compFinset.mp hc').2]
        exact (sum_eq_sum_iff_of_le fun l _ ↦ hall l).mp hsum_eq
      exact hne (funext fun l ↦ (heq_all l (mem_univ l)).symm)
    obtain ⟨l0, hl0⟩ := hex
    have hmemS : (⟨l0, c' l0⟩ : Σ _ : Fin L, ℕ) ∈ S := by
      simp only [S, mem_sigma, mem_univ, true_and, mem_Ico]
      exact ⟨(mem_compFinset.mp hc').1 l0, hl0⟩
    exact prod_eq_zero hmemS (sub_self _)
  have hiso_pos : 0 < ∏ p ∈ S, ((cStar p.1 : ℝ) - (p.2 : ℝ)) := by
    refine prod_pos fun p hp ↦ ?_
    simp only [S, mem_sigma, mem_univ, true_and, mem_Ico] at hp
    have hltR : (p.2 : ℝ) < (cStar p.1 : ℝ) := by exact_mod_cast hp.2
    linarith
  have hsingle : (∑ c' ∈ compFinset M L, a c' * ∏ p ∈ S, ((c' p.1 : ℝ) - (p.2 : ℝ))) =
      a cStar * ∏ p ∈ S, ((cStar p.1 : ℝ) - (p.2 : ℝ)) := by
    rw [sum_eq_single cStar]
    · intro c' hc' hne; rw [hiso_zero c' hc' hne, mul_zero]
    · intro hnot; exact (hnot hcStar).elim
  rw [hsingle] at hP_iso
  exact (mul_eq_zero.mp hP_iso).resolve_right (ne_of_gt hiso_pos)

/-! ### Theorem 2 (`prop:uniqueness`, `main.tex:549-595`) -/

/-- Injectivity of the degree-`M` projection `q ↦ [deg = M] ∑_{α : Fin M → ι} q α • wordExp α`
(`main.tex:555-593`). -/
theorem topDegree_injective {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    {q : (Fin M → ι) → ℝ}
    (hq : ∀ w : List ι, w.length = M → (∑ α : Fin M → ι, q α • wordExp α).coeff w = 0) :
    ∀ α : Fin M → ι, q α = 0 := by
  cases M with
  | zero =>
    intro α
    have h0 := hq [] rfl
    rw [coeff_sum, Fintype.sum_unique] at h0
    have hα : α = default := Subsingleton.elim α default
    rw [hα]
    simpa [coeff_smul, coeff_wordExp_nil] using h0
  | succ M' =>
    let M := M' + 1
    have hM : 1 ≤ M := Nat.succ_pos M'
    -- Strong downward induction on the run count `L = (runDecompFn α).length`
    suffices hdown : ∀ (k : ℕ) (α : Fin M → ι), M - (runDecompFn α).length ≤ k → q α = 0 by
      intro α; exact hdown (M - (runDecompFn α).length) α le_rfl
    intro k
    induction k with
    | zero =>
      intro α hk
      -- Here `(runDecompFn α).length = M` (every run has length 1)
      have hlen_le : (runDecompFn α).length ≤ M := by
        rw [runDecompFn_eq_runDecomp]
        exact (runDecomp_length_le _).trans_eq (length_wordOfFn α)
      have hL : (runDecompFn α).length = M := by omega
      let s0 := (runDecompFn α).reverse
      let w0 := expandRuns s0
      have hw0_valid : IsValidRunDecomp s0 :=
        isValidRunDecomp_reverse (isValidRunDecomp_runDecompFn α)
      have hw0_run : runDecomp w0 = s0 := runDecomp_expandRuns hw0_valid
      have hw0_len : w0.length = M := by
        rw [length_expandRuns, runTotalLen_reverse, runTotalLen_runDecompFn]
      have h0 := hq w0 hw0_len
      rw [coeff_sum] at h0
      rw [sum_eq_single α] at h0
      · rw [coeff_smul, wordExp_eq_runs_prod] at h0
        have hc := coeff_prodRunExp_of_length_eq s0 w0 (by rw [hw0_run])
        rw [hw0_run, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hc
        rw [show ((runDecompFn α).reverse.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod =
            prodRunExp s0 from rfl, hc] at h0
        have hpos :
            0 < (List.zipWith (fun p q ↦ (p.2 : ℝ) ^ q.2 / (q.2.factorial : ℝ)) s0 s0).prod := by
          have hmem : ∀ x ∈ List.zipWith (fun p q ↦ (p.2 : ℝ) ^ q.2 / (q.2.factorial : ℝ)) s0 s0,
              0 < x := by
            intro x hx
            rw [List.mem_iff_getElem] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            rw [List.getElem_zipWith]
            have hi' : i < s0.length := by simp only [List.length_zipWith, min_self] at hi; exact hi
            have h1 : 1 ≤ (s0[i]'hi').2 :=
              isValidRunDecomp_pos hw0_valid _ (List.getElem_mem _)
            positivity
          clear hc h0 hw0_len hw0_run hw0_valid hL hlen_le hk
          generalize
            List.zipWith (fun p q ↦ (p.2 : ℝ) ^ q.2 / (q.2.factorial : ℝ)) s0 s0 = l at hmem ⊢
          induction l with
          | nil => simp
          | cons a tl ihl =>
            rw [List.prod_cons]
            exact mul_pos (hmem a List.mem_cons_self)
              (ihl fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
        exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos)
      · intro β _ hβα
        rw [coeff_smul, wordExp_eq_runs_prod]
        set sβ := (runDecompFn β).reverse
        have hβ_le : sβ.length ≤ M := by
          rw [List.length_reverse, runDecompFn_eq_runDecomp]
          exact (runDecomp_length_le _).trans_eq (length_wordOfFn β)
        by_cases hlt : sβ.length < M
        · have hzero : (prodRunExp sβ).coeff w0 = 0 := by
            by_contra hne
            have h := runDecomp_length_le_of_coeff_prodRunExp_ne_zero sβ w0 hne
            rw [hw0_run] at h
            simp only [s0, List.length_reverse, hL] at h
            omega
          rw [show ((runDecompFn β).reverse.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod =
              prodRunExp sβ from rfl, hzero, mul_zero]
        · have hβ_eq : sβ.length = M := by omega
          have hlen_eq : (runDecomp w0).length = sβ.length := by
            rw [hw0_run, hβ_eq]; simp [s0, hL]
          have hc := coeff_prodRunExp_of_length_eq sβ w0 hlen_eq
          rw [hw0_run] at hc
          have hfst_ne : s0.map Prod.fst ≠ sβ.map Prod.fst := by
            intro hfst
            -- Both `s0` and `sβ` have length `M` and total length `M`, so all run lengths are `1`
            have hall1 : ∀ (r : List (ι × ℕ)), IsValidRunDecomp r → r.length = M →
                runTotalLen r = M → ∀ p ∈ r, p.2 = 1 := by
              intro r hr hrl hrt p hp
              have hpos := isValidRunDecomp_pos hr
              have hsum : ∑ i : Fin r.length, (r.get i).2 = M :=
                (sum_get_snd_eq_runTotalLen r).trans hrt
              have hsum1 : ∑ _i : Fin r.length, 1 = M := by simp [hrl]
              have hge : ∀ i ∈ (univ : Finset (Fin r.length)), 1 ≤ (r.get i).2 :=
                fun i _ ↦ hpos _ (List.get_mem r i)
              have heq_all := (sum_eq_sum_iff_of_le hge).mp (hsum1.trans hsum.symm)
              rw [List.mem_iff_get] at hp
              obtain ⟨i, rfl⟩ := hp
              exact (heq_all i (mem_univ i)).symm
            have hs0_1 := hall1 s0 hw0_valid (by simp [s0, hL])
              (by rw [runTotalLen_reverse, runTotalLen_runDecompFn])
            have hsβ_1 := hall1 sβ (isValidRunDecomp_reverse (isValidRunDecomp_runDecompFn β))
              hβ_eq (by rw [runTotalLen_reverse, runTotalLen_runDecompFn])
            have hs_eq : s0 = sβ := by
              apply List.ext_getElem (by simp [s0, hL, hβ_eq])
              intro i h1 h2
              have hfst_i := congrArg (fun l ↦ l[i]?) hfst
              simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
                List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at hfst_i
              exact Prod.ext hfst_i ((hs0_1 _ (List.getElem_mem _)).trans
                (hsβ_1 _ (List.getElem_mem _)).symm)
            have hrun_eq : runDecompFn α = runDecompFn β := List.reverse_injective hs_eq
            have hword_eq : wordOfFn α = wordOfFn β := by
              rw [← expandRuns_runDecompFn α, ← expandRuns_runDecompFn β, hrun_eq]
            exact hβα (wordOfFn_eq_iff.mp hword_eq).symm
          rw [ite_eq_right_iff.mpr fun h ↦ (hfst_ne h).elim] at hc
          rw [show ((runDecompFn β).reverse.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod =
              prodRunExp sβ from rfl, hc, mul_zero]
      · intro hnot; exact (hnot (mem_univ α)).elim
    | succ k ih =>
      intro α hk
      by_cases hle : M - (runDecompFn α).length ≤ k
      · exact ih α hle
      · -- Exactly `M - (runDecompFn α).length = k + 1`; apply Step 3 to this `(L, g*)` block
        set L := (runDecompFn α).length
        have hL_le : L ≤ M := by
          rw [show L = (runDecompFn α).length from rfl, runDecompFn_eq_runDecomp]
          exact (runDecomp_length_le _).trans_eq (length_wordOfFn α)
        have hL_eq : M - L = k + 1 := by omega
        let sStar : List (ι × ℕ) := (runDecompFn α).reverse
        have hsStar_len : sStar.length = L := by simp [sStar, L]
        have hsStar_valid : IsValidRunDecomp sStar :=
          isValidRunDecomp_reverse (isValidRunDecomp_runDecompFn α)
        let gStar : Fin L → ι := fun l ↦ (sStar.get (l.cast hsStar_len.symm)).1
        -- Build the word `αOfComp c` in `Fin M → ι` with reversed run decomposition `(gStar, c)`
        let runsOfComp : (Fin L → ℕ) → List (ι × ℕ) :=
          fun c ↦ List.ofFn fun l : Fin L ↦ (gStar l, c l)
        have hruns_valid : ∀ c, (∀ l, 1 ≤ c l) → IsValidRunDecomp (runsOfComp c) := by
          intro c hc
          have hr : runsOfComp c =
              List.ofFn fun l : Fin sStar.length ↦ ((sStar.get l).1, c (l.cast hsStar_len)) := by
            apply List.ext_getElem (by simp [runsOfComp, hsStar_len])
            intro i h1 h2
            simp only [runsOfComp, List.getElem_ofFn, gStar]
            rfl
          rw [hr]
          exact isValidRunDecomp_ofFn_replace hsStar_valid _ fun l ↦ hc _
        let αOfComp : ∀ c ∈ compFinset M L, Fin M → ι := fun c hc ↦
          let w := (expandRuns (runsOfComp c)).reverse
          have hw_len : w.length = M := by
            rw [List.length_reverse, length_expandRuns, runTotalLen_ofFn]
            exact (mem_compFinset.mp hc).2
          fun i ↦ w[i.1]'(by omega)
        have hαOfComp_runs : ∀ (c : Fin L → ℕ) (hc : c ∈ compFinset M L),
            (runDecompFn (αOfComp c hc)).reverse = runsOfComp c := by
          intro c hc
          have hword : wordOfFn (αOfComp c hc) = (expandRuns (runsOfComp c)).reverse := by
            apply List.ext_getElem
            · rw [length_wordOfFn, List.length_reverse, length_expandRuns, runTotalLen_ofFn]
              exact (mem_compFinset.mp hc).2.symm
            · intro i h1 h2
              rw [getElem_wordOfFn]
          have hrev_exp : ∀ (r : List (ι × ℕ)), (expandRuns r).reverse = expandRuns r.reverse := by
            intro r
            induction r with
            | nil => simp
            | cons p tl ihr =>
              rcases p with ⟨g, m⟩
              have happ : ∀ a b : List (ι × ℕ),
                  expandRuns (a ++ b) = expandRuns a ++ expandRuns b := by
                intro a b
                induction a with
                | nil => simp
                | cons q rest iha =>
                  rcases q with ⟨g', m'⟩
                  simp [expandRuns_cons, iha]
              rw [expandRuns_cons, List.reverse_append, List.reverse_replicate, ihr,
                List.reverse_cons, happ, expandRuns_cons, expandRuns_nil, List.append_nil]
          rw [runDecompFn_eq_runDecomp, hword, hrev_exp,
            runDecomp_expandRuns
              (isValidRunDecomp_reverse (hruns_valid c (mem_compFinset.mp hc).1)),
            List.reverse_reverse]
        let a : (Fin L → ℕ) → ℝ := fun c' ↦
          if hc' : c' ∈ compFinset M L then q (αOfComp c' hc') * ∏ l : Fin L, (c' l : ℝ) else 0
        have ha_zero : ∀ c ∈ compFinset M L,
            ∑ c' ∈ compFinset M L, a c' * ∏ l : Fin L, (c' l : ℝ) ^ (c l - 1) = 0 := by
          intro c hc
          let wc : List ι := expandRuns (runsOfComp c)
          have hwc_valid : IsValidRunDecomp (runsOfComp c) :=
            hruns_valid c (mem_compFinset.mp hc).1
          have hwc_run : runDecomp wc = runsOfComp c := runDecomp_expandRuns hwc_valid
          have hwc_len : wc.length = M := by
            rw [length_expandRuns, runTotalLen_ofFn]; exact (mem_compFinset.mp hc).2
          have h0 := hq wc hwc_len
          rw [coeff_sum] at h0
          -- Filter `univ : Finset (Fin M → ι)` to the block matching `(L, gStar)`
          let B : Finset (Fin M → ι) :=
            univ.filter fun β ↦ (runDecompFn β).reverse.map Prod.fst = List.ofFn gStar
          have hsub_zero : (∑ β : Fin M → ι, (q β • wordExp β).coeff wc) =
              ∑ β ∈ B, (q β • wordExp β).coeff wc := by
            symm
            refine sum_subset (subset_univ B) fun β _ hnot ↦ ?_
            simp only [B, mem_filter, mem_univ, true_and] at hnot
            set sβ := (runDecompFn β).reverse
            have hsβ_len : sβ.length = (runDecompFn β).length := List.length_reverse
            by_cases hgt : L < sβ.length
            · have hqβ : q β = 0 := ih β (by omega)
              rw [coeff_smul, hqβ, zero_mul]
            · by_cases hlt : sβ.length < L
              · have hzero : (prodRunExp sβ).coeff wc = 0 := by
                  by_contra hne
                  have hle := runDecomp_length_le_of_coeff_prodRunExp_ne_zero sβ wc hne
                  rw [hwc_run] at hle
                  simp only [runsOfComp, List.length_ofFn] at hle
                  omega
                rw [coeff_smul, wordExp_eq_runs_prod,
                  show ((runDecompFn β).reverse.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod =
                    prodRunExp sβ from rfl, hzero, mul_zero]
              · have heqL : sβ.length = L := by omega
                have hc_zero := coeff_prodRunExp_of_length_eq sβ wc
                  (by rw [hwc_run, heqL]; simp [runsOfComp])
                rw [hwc_run] at hc_zero
                have hfst_wc : (runsOfComp c).map Prod.fst = List.ofFn gStar := by
                  apply List.ext_getElem (by simp [runsOfComp])
                  intro i h1 h2; simp [runsOfComp]
                rw [hfst_wc, ite_eq_right_iff.mpr fun h ↦ (hnot h.symm).elim] at hc_zero
                rw [coeff_smul, wordExp_eq_runs_prod,
                  show ((runDecompFn β).reverse.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod =
                    prodRunExp sβ from rfl, hc_zero, mul_zero]
          rw [hsub_zero] at h0
          -- Biject `compFinset M L` with `B` via `αOfComp`
          have hblock_sum : (∑ β ∈ B, (q β • wordExp β).coeff wc) =
              ∑ c' ∈ compFinset M L,
                (a c' * ∏ l : Fin L, (c' l : ℝ) ^ (c l - 1)) /
                  ∏ l : Fin L, ((c l).factorial : ℝ) := by
            symm
            refine sum_bij (fun c' hc' ↦ αOfComp c' hc') ?_ ?_ ?_ ?_
            · intro c' hc'
              simp only [B, mem_filter, mem_univ, true_and, hαOfComp_runs c' hc']
              apply List.ext_getElem (by simp [runsOfComp])
              intro i h1 h2; simp [runsOfComp]
            · intro c₁ h₁ c₂ h₂ heq
              have hr1 := hαOfComp_runs c₁ h₁
              have hr2 := hαOfComp_runs c₂ h₂
              have hruns_eq : runsOfComp c₁ = runsOfComp c₂ := by rw [← hr1, ← hr2, heq]
              ext l
              have hget := congrArg (fun r ↦ r[l.1]?) hruns_eq
              simp only [runsOfComp, List.getElem?_ofFn, l.2, ↓reduceDIte,
                Option.some.injEq] at hget
              exact (Prod.mk.inj hget).2
            · intro β hβ
              simp only [B, mem_filter, mem_univ, true_and] at hβ
              have hlenβ : (runDecompFn β).reverse.length = L := by
                have := congrArg List.length hβ
                simpa using this
              let c' : Fin L → ℕ := fun l ↦ ((runDecompFn β).reverse.get (l.cast hlenβ.symm)).2
              have hc'_mem : c' ∈ compFinset M L := by
                rw [mem_compFinset]
                refine ⟨fun l ↦ isValidRunDecomp_pos
                  (isValidRunDecomp_reverse (isValidRunDecomp_runDecompFn β)) _
                  (List.get_mem _ _), ?_⟩
                have hsum_eq : ∑ l : Fin L, c' l =
                    ∑ l : Fin (runDecompFn β).reverse.length, ((runDecompFn β).reverse.get l).2 :=
                  Fintype.sum_equiv (finCongr hlenβ.symm) _ _ fun _ ↦ rfl
                rw [hsum_eq, sum_get_snd_eq_runTotalLen, runTotalLen_reverse,
                  runTotalLen_runDecompFn]
              refine ⟨c', hc'_mem, ?_⟩
              have hruns_eq : (runDecompFn (αOfComp c' hc'_mem)).reverse =
                  (runDecompFn β).reverse := by
                rw [hαOfComp_runs c' hc'_mem]
                apply List.ext_getElem (by simp [runsOfComp, hlenβ])
                intro i h1 h2
                simp only [runsOfComp, List.getElem_ofFn, c', List.get_eq_getElem]
                have hfst := congrArg (fun r ↦ r[i]?) hβ
                simp only [List.getElem?_map, List.getElem?_eq_getElem h2, Option.map_some,
                  List.getElem?_ofFn, show i < L by rw [← hlenβ]; exact h2, ↓reduceDIte,
                  Option.some.injEq] at hfst
                exact Prod.ext hfst.symm rfl
              have hrun_eq : runDecompFn (αOfComp c' hc'_mem) = runDecompFn β :=
                List.reverse_injective hruns_eq
              have hword_eq : wordOfFn (αOfComp c' hc'_mem) = wordOfFn β := by
                rw [← expandRuns_runDecompFn, ← expandRuns_runDecompFn, hrun_eq]
              exact wordOfFn_eq_iff.mp hword_eq
            · intro c' hc'
              rw [coeff_smul, wordExp_eq_runs_prod, hαOfComp_runs c' hc']
              have hc_val := coeff_prodRunExp_of_length_eq (runsOfComp c') wc
                (by rw [hwc_run]; simp [runsOfComp])
              rw [hwc_run] at hc_val
              have hfst_eq : (runsOfComp c).map Prod.fst = (runsOfComp c').map Prod.fst := by
                apply List.ext_getElem (by simp [runsOfComp])
                intro i h1 h2; simp [runsOfComp]
              rw [ite_eq_left_iff.mpr fun h ↦ (h hfst_eq).elim] at hc_val
              rw [show ((runsOfComp c').map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod =
                  prodRunExp (runsOfComp c') from rfl, hc_val]
              have hzip : (List.zipWith (fun p q ↦ (p.2 : ℝ) ^ q.2 / (q.2.factorial : ℝ))
                  (runsOfComp c') (runsOfComp c)).prod =
                  ∏ l : Fin L, ((c' l : ℝ) ^ (c l) / ((c l).factorial : ℝ)) := by
                rw [← List.prod_ofFn]
                congr 1
                apply List.ext_getElem (by simp [runsOfComp])
                intro i h1 h2
                simp only [runsOfComp, List.getElem_zipWith, List.getElem_ofFn]
              rw [hzip, prod_div_distrib]
              simp only [a, hc', ↓reduceDIte]
              have hpow : (∏ l : Fin L, (c' l : ℝ)) * (∏ l : Fin L, (c' l : ℝ) ^ (c l - 1)) =
                  ∏ l : Fin L, (c' l : ℝ) ^ (c l) := by
                rw [← prod_mul_distrib]
                refine prod_congr rfl fun l _ ↦ ?_
                have hc1 : 1 ≤ c l := (mem_compFinset.mp hc).1 l
                rw [← pow_succ', Nat.sub_add_cancel hc1]
              rw [mul_assoc, hpow, mul_div_assoc]
          rw [hblock_sum, ← sum_div] at h0
          have hfac_pos : 0 < ∏ l : Fin L, ((c l).factorial : ℝ) :=
            prod_pos fun l _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (c l))
          exact (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hfac_pos)
        -- Apply Step 3 to `cStar l = (sStar.get l).2`
        let cStar : Fin L → ℕ := fun l ↦ (sStar.get (l.cast hsStar_len.symm)).2
        have hcStar_mem : cStar ∈ compFinset M L := by
          rw [mem_compFinset]
          refine ⟨fun l ↦ isValidRunDecomp_pos hsStar_valid _ (List.get_mem _ _), ?_⟩
          have hsum_eq : ∑ l : Fin L, cStar l = ∑ l : Fin sStar.length, (sStar.get l).2 :=
            Fintype.sum_equiv (finCongr hsStar_len.symm) _ _ fun _ ↦ rfl
          rw [hsum_eq, sum_get_snd_eq_runTotalLen, runTotalLen_reverse, runTotalLen_runDecompFn]
        have ha_cStar : a cStar = 0 := comp_monomial_linear_indep hM hL_le ha_zero cStar hcStar_mem
        simp only [a, hcStar_mem, ↓reduceDIte] at ha_cStar
        have hcStar_pos : 0 < ∏ l : Fin L, (cStar l : ℝ) :=
          prod_pos fun l _ ↦ Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
            have := (mem_compFinset.mp hcStar_mem).1 l; omega))
        have hα_eq : αOfComp cStar hcStar_mem = α := by
          have hruns_eq : (runDecompFn (αOfComp cStar hcStar_mem)).reverse = sStar := by
            rw [hαOfComp_runs cStar hcStar_mem]
            apply List.ext_getElem (by simp [runsOfComp, hsStar_len])
            intro i h1 h2
            simp only [runsOfComp, List.getElem_ofFn, gStar, cStar, List.get_eq_getElem]
            exact Prod.eta _
          have hrun_eq : runDecompFn (αOfComp cStar hcStar_mem) = runDecompFn α :=
            List.reverse_injective hruns_eq
          have hword_eq : wordOfFn (αOfComp cStar hcStar_mem) = wordOfFn α := by
            rw [← expandRuns_runDecompFn, ← expandRuns_runDecompFn, hrun_eq]
          exact wordOfFn_eq_iff.mp hword_eq
        rw [hα_eq] at ha_cStar
        exact (mul_eq_zero.mp ha_cStar).resolve_right (ne_of_gt hcStar_pos)

/-- **Theorem 2 (`prop:uniqueness`, `main.tex:549-552`)**: For every `M` and every generator
alphabet `ι`, the order-`M` quasi-probability solving `eq:kth_order_constraint` is unique. -/
theorem isOrderMScheme_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} {μ : ι → ℝ}
    {q₁ q₂ : (Fin M → ι) → ℝ} (h₁ : IsOrderMScheme M μ q₁) (h₂ : IsOrderMScheme M μ q₂) :
    q₁ = q₂ := by
  have hdiff : ∀ w : List ι, w.length = M →
      (∑ α : Fin M → ι, (q₁ α - q₂ α) • wordExp α).coeff w = 0 := by
    intro w hw
    have h1w := modEqDeg_iff.mp (isOrderMScheme_iff.mp h₁) w (le_of_eq hw)
    have h2w := modEqDeg_iff.mp (isOrderMScheme_iff.mp h₂) w (le_of_eq hw)
    simp only [coeff_sum, coeff_smul, sub_mul, sum_sub_distrib]
    have h1' : ∑ α : Fin M → ι, q₁ α * (wordExp α).coeff w =
        (formalExp ((M : ℝ) • weightedGen μ)).coeff w := by
      simpa [coeff_sum, coeff_smul] using h1w
    have h2' : ∑ α : Fin M → ι, q₂ α * (wordExp α).coeff w =
        (formalExp ((M : ℝ) • weightedGen μ)).coeff w := by
      simpa [coeff_sum, coeff_smul] using h2w
    rw [h1', h2', sub_self]
  funext α
  exact sub_eq_zero.mp (topDegree_injective M hdiff α)

/-- Combined existence and uniqueness (`main.tex:595`): for normalized weights `∑_γ μ_γ = 1`, any
order-`M` quasi-probability scheme coincides with `qDist M μ`. -/
theorem isOrderMScheme_eq_qDist {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} {μ : ι → ℝ}
    (hμ_sum : ∑ γ : ι, μ γ = 1) {q : (Fin M → ι) → ℝ} (hq : IsOrderMScheme M μ q) :
    q = qDist M μ :=
  isOrderMScheme_unique hq (qDist_isOrderMScheme M hμ_sum)

end

end Papers.arxiv_2608_29756
