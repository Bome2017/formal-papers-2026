module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Matthias Wendlandt,
   "Subregular Expressions and Their Expressive Power", arXiv:2608.24244,
   https://arxiv.org/abs/2608.24244, DOI: https://doi.org/10.4204/EPTCS.451.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24244.TwoOpWitnesses

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Pairwise Incomparability of Two-Operation Families (Theorem 8 and Table 1, Rows 4–5)

This module formalizes Rows 4–5 of Table 1 (`main.tex:744-781`) and Theorem 8
(`main.tex:664-673`) of Martin Kutrib and Matthias Wendlandt, *Subregular Expressions and Their
Expressive Power* (`arXiv:2608.24244`).

## Main results

* `compl_a_top_a_mem_concatCompl`, `compl_a_top_a_notMem_unionStar_and_starCompl`,
  `compl_a_top_a_mem_concatStar`, `table1_row4b`: Row 4 witnesses and the finite-literal
  discrepancy `(a {a, b}* a)ᶜ ∈ ℒ_{(·, *)}`.
* `table1_row5a`, `unary_concatStar_normalForm`, `table1_row5b`: Row 5 witnesses for `ℒ_{(*, ᶜ)}`.
* `twoOp_pairwise_incomparable`, `twoOp_interStar_incomparable_others`: **Theorem 8**
  (`main.tex:664-673`) and all proven Table 1 non-inclusions involving `ℒ_{(∩, *)}`.
-/

namespace Papers.arxiv_2608_24244

open scoped Computability

public section

variable {α : Type*}

/-! ### Row 4 (`ℒ_{(·, ᶜ)}`) -/

/-- **Table 1 Row 4a (membership, `main.tex:746`)**: over any alphabet,
`(a Σ* a)ᶜ ∈ ℒ_{(·, ᶜ)}`. -/
theorem compl_a_top_a_mem_concatCompl (a : α) :
    (({[a]} * ⊤ * {[a]})ᶜ : Language α) ∈ langClass α {Op.concat, Op.compl} :=
  mem_langClass_compl (by simp)
    (mem_langClass_concat (by simp)
      (mem_langClass_concat (by simp) (singleton_mem_langClass [a])
        (top_mem_langClass (by simp)))
      (singleton_mem_langClass [a]))

/-- **Table 1 Row 4a (separations from `ℒ_{(∪, *)}` and `ℒ_{(*, ᶜ)}`, `main.tex:746-750`)**:
for `a ≠ b`, `(a Σ* a)ᶜ` belongs neither to `ℒ_{(∪, *)}` nor to `ℒ_{(*, ᶜ)}`. -/
theorem compl_a_top_a_notMem_unionStar_and_starCompl {a b : α} (hab : a ≠ b) :
    let L : Language α := ({[a]} * ⊤ * {[a]})ᶜ
    L ∉ langClass α {Op.union, Op.star} ∧
      L ∉ langClass α {Op.star, Op.compl} := by
  intro L
  have haa_not : [a, a] ∉ L := by
    rw [mem_lang_compl, not_not]
    have h1 : ([a] ++ []) ++ [a] ∈ ({[a]} * ⊤ * {[a]} : Language α) :=
      Language.append_mem_mul (Language.append_mem_mul rfl (mem_lang_top [])) rfl
    simpa only [List.append_nil, List.cons_append, List.nil_append] using h1
  have ha_in : [a] ∈ L := by
    intro h
    obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp h
    obtain ⟨p, hp, q, _, rfl⟩ := Language.mem_mul.mp hu
    have hp' : p = [a] := hp
    have hv' : v = [a] := hv
    rw [hp', hv'] at huv
    have := congrArg List.length huv
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hnot_us : L ∉ langClass α {Op.union, Op.star} := by
    intro hus
    obtain ⟨F₀, k, F, hF₀_fin, hF_fin, hEq⟩ := mem_unionStar_iff.mp hus
    let S : Set (List α) := (F₀ : Set (List α)) ∪ ⋃ i : Fin k, (F i : Set (List α))
    have hS_fin : S.Finite := hF₀_fin.union (Set.finite_iUnion fun i => hF_fin i)
    let M := (hS_fin.toFinset.image List.length).sup id
    have hM₀ : ∀ w ∈ F₀, w.length ≤ M := fun w hw =>
      Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨w, hS_fin.mem_toFinset.mpr (Or.inl hw), rfl⟩)
    have hM : ∀ (i : Fin k), ∀ w ∈ F i, w.length ≤ M := fun i w hw =>
      Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨w, hS_fin.mem_toFinset.mpr (Or.inr (Set.mem_iUnion.mpr ⟨i, hw⟩)),
          rfl⟩)
    let w : List α := b :: List.replicate (M + 1) a
    have hw_in : w ∈ L := by
      intro hw
      obtain ⟨u, hu, v, _, huv⟩ := Language.mem_mul.mp hw
      obtain ⟨p, hp, q, _, rfl⟩ := Language.mem_mul.mp hu
      have hp' : p = [a] := hp
      rw [hp'] at huv
      have := congrArg List.head? huv
      simp only [w, List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] at this
      exact hab this
    have hwm : w ∈ F₀ + ⨆ i : Fin k, (F i)∗ := hEq ▸ hw_in
    rcases hwm with hw0 | hw_sup
    · have := hM₀ w hw0
      simp only [w, List.length_cons, List.length_replicate] at this
      omega
    · obtain ⟨i, hwi⟩ := Language.mem_iSup.mp hw_sup
      obtain ⟨T, hT_eq, hT_mem⟩ := Language.mem_kstar.mp hwi
      let T' := T.filter (· ≠ [])
      have hT'_flat : T'.flatten = w := by
        rw [hT_eq]
        clear hT_eq hT_mem
        induction T with
        | nil => simp [T']
        | cons y ys ih =>
          by_cases hy : y = []
          · subst hy; simpa [T'] using ih
          · simpa [T', hy] using ih
      have hT'_ne : T' ≠ [] := by
        intro hnil
        rw [hnil, List.flatten_nil] at hT'_flat
        simp [w] at hT'_flat
      -- Take the LAST nonempty factor `u` of `T'`.
      let u := T'.getLast hT'_ne
      have hu_mem_T' : u ∈ T' := List.getLast_mem hT'_ne
      have hu_ne : u ≠ [] := of_decide_eq_true (List.mem_filter.mp hu_mem_T').2
      have hu_Fi : u ∈ F i := hT_mem u (List.mem_filter.mp hu_mem_T').1
      have hu_len : u.length ≤ M := hM i u hu_Fi
      have hu_suf : ∃ pre, pre ++ u = w := by
        refine ⟨T'.dropLast.flatten, ?_⟩
        rw [← List.flatten_singleton (l := u), ← List.flatten_append,
          List.dropLast_append_getLast hT'_ne]
        exact hT'_flat
      obtain ⟨pre, hpre⟩ := hu_suf
      -- Every element of `u` is `a`, because `u` is a suffix of `b :: a^(M+1)` of length `≤ M`.
      have hu_all_a : ∀ c ∈ u, c = a := by
        intro c hc
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
        have hpre_pos : 1 ≤ pre.length := by
          have := congrArg List.length hpre
          simp only [w, List.length_append, List.length_cons, List.length_replicate] at this
          omega
        have hidx_w : pre.length + idx < w.length := by
          have := congrArg List.length hpre
          rw [List.length_append] at this
          omega
        have hget : w[pre.length + idx]'hidx_w = u[idx]'hidx := by
          simp only [← hpre, List.getElem_append_right (Nat.le_add_right pre.length idx),
            Nat.add_sub_cancel_left]
        rw [← hget]
        let kpos := pre.length + idx - 1
        have hpos : pre.length + idx = kpos + 1 := by omega
        simp only [w, hpos, List.getElem_cons_succ, List.getElem_replicate]
      have hu_rep : u = List.replicate u.length a := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        simp only [List.getElem_replicate]
        exact hu_all_a u[j] (List.getElem_mem hj)
      have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu_ne
      by_cases hu1 : u.length = 1
      · have hu_eq : u = [a] := by rw [hu_rep, hu1]; rfl
        have haa_in : [a, a] ∈ L := by
          rw [hEq]
          refine Or.inr (Language.mem_iSup.mpr ⟨i, ?_⟩)
          have hu_s : [a] ∈ (F i)∗ := mem_kstar_of_mem (hu_eq ▸ hu_Fi)
          exact (kstar_eq_self_iff.mp (kstar_idem (F i))).2 [a] hu_s [a] hu_s
        exact haa_not haa_in
      · have hu_ge2 : 2 ≤ u.length := by omega
        have hu_in_L : u ∈ L := hEq ▸ Or.inr (Language.mem_iSup.mpr ⟨i, mem_kstar_of_mem hu_Fi⟩)
        apply hu_in_L
        have hsplit : u = ([a] ++ List.replicate (u.length - 2) a) ++ [a] := by
          conv_lhs => rw [hu_rep]
          have h1 : ([a] ++ List.replicate (u.length - 2) a) ++ [a] =
              List.replicate 1 a ++ List.replicate (u.length - 2) a ++ List.replicate 1 a := rfl
          rw [h1, ← List.replicate_add, ← List.replicate_add]
          congr 1; omega
        rw [hsplit]
        exact Language.append_mem_mul
          (Language.append_mem_mul rfl (mem_lang_top _)) rfl
  have hnot_sc : L ∉ langClass α {Op.star, Op.compl} := by
    intro hsc
    rcases starCompl_dichotomy hsc with hfin | hcofin | hsub | hcsub
    · have hinj : Function.Injective (fun n : ℕ => List.replicate n b) := by
        intro m n h; simpa using congrArg List.length h
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩ hmem
      obtain ⟨u, hu, _, _, huv⟩ := Language.mem_mul.mp hmem
      obtain ⟨p, hp, _, _, rfl⟩ := Language.mem_mul.mp hu
      have hp' : p = [a] := hp
      rw [hp'] at huv
      dsimp only at huv
      have ha_mem : a ∈ List.replicate n b := huv ▸ List.mem_cons_self ..
      exact hab (List.eq_of_mem_replicate ha_mem)
    · have hinj : Function.Injective (fun n : ℕ => a :: List.replicate n b ++ [a]) := by
        intro m n h
        have := congrArg List.length h
        simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate,
          List.length_nil] at this
        omega
      refine Set.infinite_range_of_injective hinj (hcofin.subset ?_)
      rintro _ ⟨n, rfl⟩
      dsimp only
      change a :: List.replicate n b ++ [a] ∈ Lᶜ
      rw [mem_lang_compl]
      change a :: List.replicate n b ++ [a] ∉ ({[a]} * ⊤ * {[a]})ᶜ
      rw [mem_lang_compl, not_not]
      change ([a] ++ List.replicate n b) ++ [a] ∈ {[a]} * ⊤ * {[a]}
      exact Language.append_mem_mul
        (Language.append_mem_mul rfl (mem_lang_top (List.replicate n b))) rfl
    · exact haa_not ((kstar_eq_self_iff.mp hsub).2 [a] ha_in [a] ha_in)
    · have hnil : [] ∈ Lᶜ := hcsub ▸ Language.nil_mem_kstar _
      rw [compl_compl] at hnil
      obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hnil
      have hv' : v = [a] := hv
      rw [hv'] at huv
      have := congrArg List.length huv
      simp at this
  exact ⟨hnot_us, hnot_sc⟩

/-- **Table 1 Row 4a discrepancy (`main.tex:746-750`)**: over the binary alphabet `Bool`
(`false = a`, `true = b`), under the paper's finite-literal semantics,
`(a {a, b}* a)ᶜ` actually belongs to `ℒ_{(·, *)}` via
`({b} · {a}*)∗ · {λ, a} · ({a}* · {b})∗`. -/
theorem compl_a_top_a_mem_concatStar :
    (({[false]} * ⊤ * {[false]})ᶜ : Language Bool) ∈ langClass Bool {Op.concat, Op.star} := by
  let P : Language Bool := ({[true]} * {[false]}∗)∗
  let M : Language Bool := {[ ]} + {[false]}
  let Q : Language Bool := ({[false]}∗ * {[true]})∗
  have hP_mem : P ∈ langClass Bool {Op.concat, Op.star} :=
    mem_langClass_star (by simp)
      (mem_langClass_concat (by simp) (singleton_mem_langClass [true])
        (mem_langClass_star (by simp) (singleton_mem_langClass [false])))
  have hM_mem : M ∈ langClass Bool {Op.concat, Op.star} :=
    mem_langClass_of_finite ((Set.finite_singleton []).union (Set.finite_singleton [false]))
  have hQ_mem : Q ∈ langClass Bool {Op.concat, Op.star} :=
    mem_langClass_star (by simp)
      (mem_langClass_concat (by simp)
        (mem_langClass_star (by simp) (singleton_mem_langClass [false]))
        (singleton_mem_langClass [true]))
  have hP_start : ∀ w ∈ P, w ≠ [] → w.head? = some true := by
    intro w hw hne
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    induction S with
    | nil => exact absurd rfl hne
    | cons y ys ih =>
      obtain ⟨u, hu, v, _, rfl⟩ := Language.mem_mul.mp (hS y (List.mem_cons_self ..))
      have hu' : u = [true] := hu
      rw [hu']; rfl
  have hQ_end : ∀ w ∈ Q, w ≠ [] → w.getLast? = some true := by
    intro w hw hne
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    induction S using List.reverseRecOn with
    | nil => exact absurd rfl hne
    | append_singleton ys y _ =>
      obtain ⟨u, _, v, hv, rfl⟩ := Language.mem_mul.mp (hS y (by simp))
      have hv' : v = [true] := hv
      rw [List.flatten_append, List.flatten_singleton, hv', ← List.append_assoc,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
  have hstart_true_mem_P : ∀ w : List Bool, w.head? = some true → w ∈ P := by
    intro w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      intro hhead
      cases w with
      | nil => simp at hhead
      | cons c cs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        let pref := cs.takeWhile (!·)
        let suf := cs.dropWhile (!·)
        have hcs : cs = pref ++ suf := (List.takeWhile_append_dropWhile).symm
        have hpref_false : pref ∈ ({[false]}∗ : Language Bool) := by
          have hall : ∀ x ∈ pref, x = false := by
            have htw : ∀ (l : List Bool) (x : Bool), x ∈ l.takeWhile (!·) → x = false := by
              intro l
              induction l with
              | nil => intro _ hx; simp at hx
              | cons y ys ihl =>
                intro x hx
                cases y with
                | true => simp at hx
                | false =>
                  simp only [List.takeWhile_cons, Bool.not_false, ↓reduceIte, List.mem_cons] at hx
                  rcases hx with rfl | hx'
                  · rfl
                  · exact ihl x hx'
            exact htw cs
          have hrep : pref = List.replicate pref.length false := by
            refine List.ext_getElem (by simp) fun i hi _ => ?_
            simp only [List.getElem_replicate]
            exact hall pref[i] (List.getElem_mem hi)
          rw [hrep, show pref.length = 1 * pref.length by omega,
            replicate_mul_eq_flatten_replicate]
          exact flatten_replicate_mem_kstar rfl pref.length
        have hblock : true :: pref ∈ {[true]} * {[false]}∗ :=
          Language.mem_mul.mpr ⟨[true], rfl, pref, hpref_false, rfl⟩
        have hsuf_P : suf ∈ P := by
          cases hsuf : suf with
          | nil => exact Language.nil_mem_kstar _
          | cons d ds =>
            have hd_true : d = true := by
              have hnot := List.head?_dropWhile_not (!·) cs
              rw [show cs.dropWhile (!·) = d :: ds from hsuf] at hnot
              cases d <;> simp at hnot ⊢
            have hsuf_lt : (d :: ds).length < n := by
              have := congrArg List.length hcs
              rw [List.length_append, hsuf] at this
              simp only [List.length_cons] at hn
              omega
            exact ih (d :: ds).length hsuf_lt (d :: ds) rfl (by simp [hd_true])
        have hsplit : true :: cs = (true :: pref) ++ suf := by
          rw [hcs, List.cons_append]
        rw [hsplit]
        exact (kstar_eq_self_iff.mp (kstar_idem _)).2 _ (mem_kstar_of_mem hblock) _ hsuf_P
  have hend_true_mem_Q : ∀ w : List Bool, w.getLast? = some true → w ∈ Q := by
    intro w hlast
    have hrev_head : w.reverse.head? = some true := by
      rw [List.head?_reverse]; exact hlast
    have hrev_P : w.reverse ∈ P := hstart_true_mem_P w.reverse hrev_head
    obtain ⟨S, hS_eq, hS_mem⟩ := Language.mem_kstar.mp hrev_P
    have hw_eq : w = (S.reverse.map List.reverse).flatten := by
      have := congrArg List.reverse hS_eq
      rw [List.reverse_reverse, List.reverse_flatten, ← List.map_reverse] at this
      exact this
    rw [hw_eq]
    refine Language.mem_kstar.mpr ⟨S.reverse.map List.reverse, rfl, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hz_mem := hS_mem z (List.mem_reverse.mp hz)
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hz_mem
    have hu' : u = [true] := hu
    rw [hu', List.reverse_append]
    refine Language.mem_mul.mpr ⟨v.reverse, ?_, [true], rfl, rfl⟩
    obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hv
    rw [List.reverse_flatten, ← List.map_reverse]
    refine Language.mem_kstar.mpr ⟨T.reverse.map List.reverse, rfl, fun t ht => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hs' : s = [false] := hT s (List.mem_reverse.mp hs)
    rw [hs']; rfl
  have hEq : (({[false]} * ⊤ * {[false]})ᶜ : Language Bool) = P * M * Q := by
    ext w
    rw [mem_lang_compl]
    constructor
    · intro hnot
      cases hhd : w.head? with
      | none =>
        have hw : w = [] := List.head?_eq_none_iff.mp hhd
        subst hw
        have hnilM : [] ∈ M := Or.inl rfl
        exact Language.append_mem_mul
          (Language.append_mem_mul (Language.nil_mem_kstar _) hnilM)
          (Language.nil_mem_kstar _)
      | some c =>
        cases c with
        | true =>
          have hnilM : [] ∈ M := Or.inl rfl
          have h1 : (w ++ []) ++ [] ∈ P * M * Q :=
            Language.append_mem_mul
              (Language.append_mem_mul (hstart_true_mem_P w hhd) hnilM)
              (Language.nil_mem_kstar _)
          simpa only [List.append_nil] using h1
        | false =>
          cases htl : w.getLast? with
          | none =>
            have hw : w = [] := List.getLast?_eq_none_iff.mp htl
            subst hw; simp at hhd
          | some d =>
            cases d with
            | true =>
              have hnilM : [] ∈ M := Or.inl rfl
              have h1 : ([] ++ []) ++ w ∈ P * M * Q :=
                Language.append_mem_mul
                  (Language.append_mem_mul (Language.nil_mem_kstar _) hnilM)
                  (hend_true_mem_Q w htl)
              simpa only [List.nil_append] using h1
            | false =>
              cases w with
              | nil => simp at hhd
              | cons x xs =>
                simp only [List.head?_cons, Option.some.injEq] at hhd
                subst hhd
                cases xs with
                | nil =>
                  have hfM : [false] ∈ M := Or.inr rfl
                  have h1 : ([] ++ [false]) ++ [] ∈ P * M * Q :=
                    Language.append_mem_mul
                      (Language.append_mem_mul (Language.nil_mem_kstar _) hfM)
                      (Language.nil_mem_kstar _)
                  simpa only [List.nil_append, List.append_nil] using h1
                | cons y ys =>
                  exfalso; apply hnot
                  have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
                  have hlast_eq : (y :: ys).getLast hne = false := by
                    have h1 : (false :: y :: ys).getLast? = (y :: ys).getLast? := by simp
                    rw [h1, List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at htl
                    exact htl
                  have hsplit : false :: y :: ys =
                      ([false] ++ (y :: ys).dropLast) ++ [false] := by
                    rw [List.cons_append, List.nil_append, List.cons_append]
                    congr 1
                    have := List.dropLast_append_getLast hne
                    rw [hlast_eq] at this
                    exact this.symm
                  rw [hsplit]
                  exact Language.append_mem_mul
                    (Language.append_mem_mul rfl (mem_lang_top _)) rfl
    · intro hpmq hbad
      obtain ⟨u, hu, q, hq, rfl⟩ := Language.mem_mul.mp hpmq
      obtain ⟨p, hp, m, hm, rfl⟩ := Language.mem_mul.mp hu
      obtain ⟨x, hx, z, hz, hxz⟩ := Language.mem_mul.mp hbad
      obtain ⟨a1, ha1, mid, _, rfl⟩ := Language.mem_mul.mp hx
      have ha1' : a1 = [false] := ha1
      have hz' : z = [false] := hz
      rw [ha1', hz'] at hxz
      have hhead_f : ((p ++ m) ++ q).head? = some false := by
        rw [← hxz]; rfl
      have hlast_f : ((p ++ m) ++ q).getLast? = some false := by
        rw [← hxz]; exact getLast?_cons_append_singleton ..
      have hp_nil : p = [] := by
        by_contra hpne
        have hp_t : p.head? = some true := hP_start p hp hpne
        have h1 : ((p ++ m) ++ q).head? = p.head? := by
          cases p with
          | nil => exact absurd rfl hpne
          | cons _ _ => rfl
        rw [h1, hp_t] at hhead_f
        simp at hhead_f
      have hq_nil : q = [] := by
        by_contra hqne
        have hq_t : q.getLast? = some true := hQ_end q hq hqne
        have h1 : ((p ++ m) ++ q).getLast? = q.getLast? := List.getLast?_append_of_ne_nil _ hqne
        rw [h1, hq_t] at hlast_f
        simp at hlast_f
      rw [hp_nil, hq_nil, List.nil_append, List.append_nil] at hxz
      have hlen_m : m.length ≤ 1 := by
        rcases hm with hm | hm <;> · have hm' : m = _ := hm; rw [hm']; simp
      have hlen_bad := congrArg List.length hxz
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_bad
      omega
  rw [hEq]
  exact mem_langClass_concat (by simp)
    (mem_langClass_concat (by simp) hP_mem hM_mem) hQ_mem

/-- **Table 1 Row 4b (`main.tex:754-756`)**: over any finite alphabet and any `a : α`,
`{a, aaa} ∪ {a^(n+42) | n ≥ 0}` lies in `ℒ_{(·, ᶜ)}` but not in `ℒ_{(∩, *)}`. -/
theorem table1_row4b [Finite α] (a : α) :
    let L : Language α :=
      { w : List α | w = [a] ∨ w = [a, a, a] ∨ ∃ n : ℕ, w = List.replicate (n + 42) a }
    L ∈ langClass α {Op.concat, Op.compl} ∧
      L ∉ langClass α {Op.inter, Op.star} := by
  intro L
  let B : Language α := { w : List α | ∃ n : ℕ, n < 42 ∧ n ≠ 1 ∧ n ≠ 3 ∧ w = List.replicate n a }
  have hB_fin : Set.Finite (B : Set (List α)) := by
    have hsub : Set.Subset (B : Set (List α)) ((fun n => List.replicate n a) '' Set.Iio 42) := by
      rintro _ ⟨n, hn, _, _, rfl⟩; exact ⟨n, hn, rfl⟩
    exact ((Set.finite_Iio 42).image _).subset hsub
  have hEq : L = (({[a]} * {[a]}∗)ᶜ * B)ᶜ := by
    ext w
    rw [mem_lang_compl]
    constructor
    · intro hw hmul
      obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hmul
      obtain ⟨m, hm42, hm1, hm3, rfl⟩ := hv
      have hu_not_aplus : u ∉ ({[a]} * {[a]}∗ : Language α) := hu
      have hall_a : ∀ c ∈ u ++ List.replicate m a, c = a := by
        rcases hw with hw | hw | ⟨n, hw⟩
        · rw [hw]; simp
        · rw [hw]; simp
        · rw [hw]; exact fun _ hc => List.eq_of_mem_replicate hc
      have hu_nil : u = [] := by
        cases u with
        | nil => rfl
        | cons x xs =>
          exfalso; apply hu_not_aplus
          have hx : x = a := hall_a x (List.mem_append_left _ (List.mem_cons_self ..))
          subst x
          have hxs_rep : xs = List.replicate xs.length a := by
            refine List.ext_getElem (by simp) fun i hi _ => ?_
            simp only [List.getElem_replicate]
            exact hall_a xs[i]
              (List.mem_append_left _ (List.mem_cons_of_mem a (List.getElem_mem hi)))
          refine Language.mem_mul.mpr ⟨[a], rfl, xs, ?_, rfl⟩
          rw [hxs_rep, show xs.length = 1 * xs.length by omega, replicate_mul_eq_flatten_replicate]
          exact flatten_replicate_mem_kstar rfl xs.length
      rw [hu_nil, List.nil_append] at hw
      rcases hw with hw | hw | ⟨n, hrep⟩
      · have := congrArg List.length hw
        simp only [List.length_replicate, List.length_cons, List.length_nil] at this
        exact hm1 this
      · have := congrArg List.length hw
        simp only [List.length_replicate, List.length_cons, List.length_nil] at this
        exact hm3 this
      · have := congrArg List.length hrep
        simp only [List.length_replicate] at this
        omega
    · intro hnot
      by_cases hall : ∀ c ∈ w, c = a
      · have hw_rep : w = List.replicate w.length a := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_replicate]
          exact hall w[i] (List.getElem_mem hi)
        by_cases h1 : w.length = 1
        · left; rw [hw_rep, h1]; rfl
        · by_cases h3 : w.length = 3
          · right; left; rw [hw_rep, h3]; rfl
          · by_cases h42 : w.length < 42
            · exfalso; apply hnot
              have hnil_not : [] ∉ ({[a]} * {[a]}∗ : Language α) := by
                rintro ⟨u, hu, _, _, huv⟩
                have hu' : u = [a] := hu; rw [hu'] at huv; simp at huv
              exact Language.mem_mul.mpr ⟨[], hnil_not, w, ⟨w.length, h42, h1, h3, hw_rep⟩, rfl⟩
            · right; right; exact ⟨w.length - 42, hw_rep.trans (by congr 1; omega)⟩
      · exfalso; apply hnot
        push Not at hall
        obtain ⟨c, hc_mem, hca⟩ := hall
        have hw_not_aplus : w ∉ ({[a]} * {[a]}∗ : Language α) := by
          intro hmem
          obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hmem
          have hu' : u = [a] := hu; rw [hu'] at huv
          rw [← huv] at hc_mem
          rcases List.mem_append.mp hc_mem with hc1 | hc2
          · exact hca (List.mem_singleton.mp hc1)
          · obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp hv
            obtain ⟨y, hy, hcy⟩ := List.mem_flatten.mp (hS ▸ hc2)
            have hy' : y = [a] := hSmem y hy
            exact hca (List.mem_singleton.mp (hy' ▸ hcy))
        exact Language.mem_mul.mpr
          ⟨w, hw_not_aplus, [], ⟨0, by omega, by omega, by omega, rfl⟩, List.append_nil w⟩
  have hmem : L ∈ langClass α {Op.concat, Op.compl} := by
    rw [hEq]
    exact mem_langClass_compl (by simp)
      (mem_langClass_concat (by simp)
        (mem_langClass_compl (by simp)
          (mem_langClass_concat (by simp) (singleton_mem_langClass [a])
            (singleton_char_kstar_mem_concatCompl a)))
        (mem_langClass_of_finite hB_fin))
  have hinf : ¬ Set.Finite (L : Set (List α)) := by
    intro hfin
    have hinj : Function.Injective (fun n : ℕ => List.replicate (n + 42) a) := by
      intro m n h
      have := congrArg List.length h
      simp only [List.length_replicate] at this
      omega
    exact Set.infinite_range_of_injective hinj (hfin.subset (by
      rintro _ ⟨n, rfl⟩; exact Or.inr (Or.inr ⟨n, rfl⟩)))
  have hnot_is : L ∉ langClass α {Op.inter, Op.star} := by
    intro his
    have hsub := kstar_eq_self_of_infinite_mem_interStar his hinf
    have haa : [a, a] ∈ L := (kstar_eq_self_iff.mp hsub).2 [a] (Or.inl rfl) [a] (Or.inl rfl)
    rcases haa with h | h | ⟨n, h⟩
    · simp at h
    · simp at h
    · have := congrArg List.length h; simp at this
  exact ⟨hmem, hnot_is⟩

/-! ### Row 5 (`ℒ_{(*, ᶜ)}`) -/

/-- **Table 1 Row 5a (`main.tex:763-766`)**: for any `a : α` and `b : α`,
`({aa, bb}*)ᶜ` belongs to `ℒ_{(*, ᶜ)}` and neither to `ℒ_{(∪, *)}` nor to `ℒ_{(∩, *)}`. -/
theorem table1_row5a (a b : α) :
    let L : Language α := (({[a, a]} + {[b, b]})∗)ᶜ
    L ∈ langClass α {Op.star, Op.compl} ∧
      L ∉ langClass α {Op.union, Op.star} ∧
      L ∉ langClass α {Op.inter, Op.star} := by
  intro L
  have hmem : L ∈ langClass α {Op.star, Op.compl} :=
    mem_langClass_compl (by simp)
      (mem_langClass_star (by simp)
        (mem_langClass_of_finite
          ((Set.finite_singleton [a, a]).union (Set.finite_singleton [b, b]))))
  have hnil : [] ∉ L := fun h => h (Language.nil_mem_kstar _)
  have hinf : ¬ Set.Finite (L : Set (List α)) := by
    intro hfin
    have hinj : Function.Injective (fun n : ℕ => List.replicate (2 * n + 1) a) := by
      intro m n h; have := congrArg List.length h; simp at this; omega
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩ hmem_star
    obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp hmem_star
    have hev : Even S.flatten.length := by
      clear hS
      induction S with
      | nil => simp
      | cons y ys ih =>
        rw [List.flatten_cons, List.length_append]
        have hy2 : y.length = 2 := by
          rcases hSmem y (List.mem_cons_self ..) with hy | hy <;>
            · have hy' : y = _ := hy; rw [hy']; rfl
        rw [hy2]
        exact even_two.add (ih fun z hz => hSmem z (List.mem_cons_of_mem y hz))
    dsimp only at hS
    rw [← hS, List.length_replicate] at hev
    obtain ⟨r, hr⟩ := hev
    omega
  exact ⟨hmem, fun h => hnil (nil_mem_of_infinite_mem_unionStar h hinf),
    fun h => hnil ((kstar_eq_self_of_infinite_mem_interStar h hinf) ▸ Language.nil_mem_kstar _)⟩

/-- Over a unary alphabet, every language in `ℒ_{(·, *)}` factors as `F * M` with `F` finite and
`M` a submonoid (`M∗ = M`). -/
theorem unary_concatStar_normalForm [Unique α] {L : Language α}
    (hL : L ∈ langClass α {Op.concat, Op.star}) :
    ∃ F M : Language α, Set.Finite (F : Set (List α)) ∧ M∗ = M ∧ L = F * M := by
  have hmul_comm : ∀ A B : Language α, A * B = B * A := by
    intro A B
    ext w
    simp only [Language.mem_mul]
    constructor <;> rintro ⟨u, hu, v, hv, rfl⟩
    · refine ⟨v, hv, u, hu, ?_⟩
      rw [unary_eq_replicate (v ++ u), unary_eq_replicate (u ++ v)]
      simp only [List.length_append, add_comm]
    · refine ⟨v, hv, u, hu, ?_⟩
      rw [unary_eq_replicate (v ++ u), unary_eq_replicate (u ++ v)]
      simp only [List.length_append, add_comm]
  refine langClass_induction
    (P := fun K => ∃ F M : Language α, Set.Finite (F : Set (List α)) ∧ M∗ = M ∧ K = F * M)
    (fun F hF => ⟨F, 1, hF, by simp, by simp⟩)
    (fun h => by simp at h)
    (fun h => by simp at h)
    (fun h => by simp at h)
    (fun _ A B ihA ihB => by
      obtain ⟨F₁, M₁, hF₁, hM₁, rfl⟩ := ihA
      obtain ⟨F₂, M₂, hF₂, hM₂, rfl⟩ := ihB
      refine ⟨F₁ * F₂, M₁ * M₂, ?_, ?_, ?_⟩
      · have hsub : Set.Subset ((F₁ * F₂ : Language α) : Set (List α))
            ((fun p : List α × List α => p.1 ++ p.2) ''
              Set.prod (F₁ : Set (List α)) (F₂ : Set (List α))) := by
          rintro w ⟨u, hu, v, hv, rfl⟩
          exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
        exact ((hF₁.prod hF₂).image _).subset hsub
      · refine kstar_eq_self_iff.mpr ⟨Language.mem_mul.mpr
            ⟨[], (kstar_eq_self_iff.mp hM₁).1, [], (kstar_eq_self_iff.mp hM₂).1, rfl⟩,
          fun x hx y hy => ?_⟩
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Language.mem_mul.mp hx
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Language.mem_mul.mp hy
        refine Language.mem_mul.mpr ⟨u₁ ++ v₁, (kstar_eq_self_iff.mp hM₁).2 _ hu₁ _ hv₁,
          u₂ ++ v₂, (kstar_eq_self_iff.mp hM₂).2 _ hu₂ _ hv₂, ?_⟩
        rw [unary_eq_replicate ((u₁ ++ v₁) ++ (u₂ ++ v₂)),
          unary_eq_replicate ((u₁ ++ u₂) ++ (v₁ ++ v₂))]
        simp only [List.length_append]
        congr 1; omega
      · rw [mul_assoc, ← mul_assoc M₁ F₂ M₂, hmul_comm M₁ F₂, mul_assoc F₂ M₁ M₂, ← mul_assoc])
    (fun _ A _ => ⟨1, A∗, Set.finite_singleton [], kstar_idem A, by simp⟩)
    hL

/-- **Table 1 Row 5b (`main.tex:770-773`)**: for any `a : α`, `({a⁶, a⁹}*)ᶜ` belongs to
`ℒ_{(*, ᶜ)}` and neither to `ℒ_{(·, *)}` nor to `ℒ_{(·, ᶜ)}`. -/
theorem table1_row5b (a : α) :
    let L : Language α := (({List.replicate 6 a} + {List.replicate 9 a})∗)ᶜ
    L ∈ langClass α {Op.star, Op.compl} ∧
      L ∉ langClass α {Op.concat, Op.star} ∧
      L ∉ langClass α {Op.concat, Op.compl} := by
  intro L
  have hmem : L ∈ langClass α {Op.star, Op.compl} :=
    mem_langClass_compl (by simp)
      (mem_langClass_star (by simp)
        (mem_langClass_of_finite ((Set.finite_singleton _).union (Set.finite_singleton _))))
  let f : Unit → α := fun _ => a
  have hf : Function.Injective f := fun _ _ _ => rfl
  let L' : Language Unit := pullback f L
  have hL'_iff : ∀ n : ℕ, List.replicate n () ∈ L' ↔ n = 3 ∨ ¬(3 ∣ n) := by
    intro n
    rw [mem_pullback, List.map_replicate, mem_lang_compl]
    suffices hstar : List.replicate n a ∈ ({List.replicate 6 a} + {List.replicate 9 a})∗ ↔
        n = 0 ∨ (3 ∣ n ∧ 6 ≤ n) by
      rw [hstar]
      constructor
      · intro h
        by_cases h3 : 3 ∣ n
        · left
          obtain ⟨q, rfl⟩ := h3
          have hq : q ≠ 0 ∧ q < 2 := by
            refine ⟨fun h0 => h (Or.inl (by simp [h0])), ?_⟩
            by_contra hge
            exact h (Or.inr ⟨⟨q, rfl⟩, by omega⟩)
          omega
        · right; exact h3
      · rintro (rfl | h3) (h0 | ⟨hdvd, hge⟩)
        · omega
        · omega
        · exact h3 (h0 ▸ dvd_zero 3)
        · exact h3 hdvd
    constructor
    · intro h
      obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp h
      have hlen : n = (S.map List.length).sum := by
        have := congrArg List.length hS
        simpa only [List.length_replicate, List.length_flatten] using this
      cases S with
      | nil => left; simpa using hlen
      | cons y ys =>
        right
        have hy_len : y.length = 6 ∨ y.length = 9 := by
          rcases hSmem y (List.mem_cons_self ..) with hy | hy <;>
            · have hy' : y = _ := hy; rw [hy']; simp
        have hdvd_sum : ∀ T : List (List α),
            (∀ z ∈ T, z ∈ ({List.replicate 6 a} + {List.replicate 9 a} : Language α)) →
            3 ∣ (T.map List.length).sum := by
          intro T
          induction T with
          | nil => intro _; exact dvd_zero 3
          | cons z zs ih =>
            intro hT
            rw [List.map_cons, List.sum_cons]
            have hz : 3 ∣ z.length := by
              rcases hT z (List.mem_cons_self ..) with hz | hz <;>
                · have hz' : z = _ := hz; rw [hz']; simp
            exact dvd_add hz (ih fun u hu => hT u (List.mem_cons_of_mem z hu))
        refine ⟨hlen ▸ hdvd_sum (y :: ys) hSmem, ?_⟩
        rw [hlen, List.map_cons, List.sum_cons]
        omega
    · rintro (rfl | ⟨⟨q, rfl⟩, hge⟩)
      · exact Language.nil_mem_kstar _
      · by_cases hq : q % 2 = 0
        · have h6 : 3 * q = 6 * (q / 2) := by omega
          rw [h6, replicate_mul_eq_flatten_replicate]
          exact flatten_replicate_mem_kstar (Or.inl rfl) (q / 2)
        · have h69 : 3 * q = 6 * ((q - 3) / 2) + 9 := by omega
          rw [h69, List.replicate_add, replicate_mul_eq_flatten_replicate]
          exact (kstar_eq_self_iff.mp (kstar_idem _)).2 _
            (flatten_replicate_mem_kstar (Or.inl rfl) ((q - 3) / 2)) _
            (mem_kstar_of_mem (Or.inr rfl))
  have hnot_cs : L ∉ langClass α {Op.concat, Op.star} := by
    intro hcs
    have hpb : L' ∈ langClass Unit {Op.concat, Op.star} := pullback_mem_langClass hf hcs
    obtain ⟨F, M, hF_fin, hM_sub, hEq⟩ := unary_concatStar_normalForm hpb
    have hnil_not : [] ∉ L' := by
      intro h
      have := (hL'_iff 0).mp h
      omega
    have hnil_not_F : [] ∉ F := by
      intro h0
      exact hnil_not (hEq ▸ Language.mem_mul.mpr ⟨[], h0, [], (kstar_eq_self_iff.mp hM_sub).1, rfl⟩)
    -- `1 ∈ L' = F * M` forces `[()] ∈ F`.
    have h1_F : [()] ∈ F := by
      have h1_L' : List.replicate 1 () ∈ L' := (hL'_iff 1).mpr (Or.inr (by omega))
      obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp (hEq ▸ h1_L')
      have hlen : u.length + v.length = 1 := by
        have := congrArg List.length huv; simpa using this
      cases hu0 : u.length with
      | zero =>
        have : u = [] := List.length_eq_zero_iff.mp hu0
        exact absurd (this ▸ hu) hnil_not_F
      | succ k =>
        have hk : k = 0 := by omega
        have hu1 : u = [()] := by rw [unary_eq_replicate u, hu0, hk]; rfl
        exact hu1 ▸ hu
    -- Every `m` with `replicate m () ∈ M` satisfies `3 ∣ m`.
    have hM_dvd3 : ∀ m : ℕ, List.replicate m () ∈ M → 3 ∣ m := by
      intro m hm
      by_contra hnot3
      have hmul_in : ∀ k : ℕ, List.replicate (1 + k * m) () ∈ L' := by
        intro k
        rw [hEq]
        have hkm : List.replicate (k * m) () ∈ M := by
          rw [mul_comm, replicate_mul_eq_flatten_replicate, ← hM_sub]
          exact flatten_replicate_mem_kstar hm k
        have hrep : List.replicate (1 + k * m) () = [()] ++ List.replicate (k * m) () := by
          rw [List.replicate_add]; rfl
        rw [hrep]
        exact Language.append_mem_mul h1_F hkm
      have hm_mod : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hm_mod with h1 | h2
      · have h5 := (hL'_iff (1 + 5 * m)).mp (hmul_in 5)
        omega
      · have h4 := (hL'_iff (1 + 4 * m)).mp (hmul_in 4)
        omega
    -- `M` is infinite (since `L' = F * M` is infinite and `F` is finite), so `∃ d > 0` in `M`.
    have hM_pos : ∃ d : ℕ, 0 < d ∧ List.replicate d () ∈ M := by
      by_contra hno
      push Not at hno
      have hM_sub_one : Set.Subset (M : Set (List Unit)) ({[]} : Set (List Unit)) := by
        intro w hw
        cases hlen : w.length with
        | zero => exact List.length_eq_zero_iff.mp hlen
        | succ k =>
          have hw_eq : w = List.replicate (k + 1) () := by rw [unary_eq_replicate w, hlen]
          exact absurd (hw_eq ▸ hw) (hno (k + 1) (Nat.succ_pos k))
      have hM_fin : Set.Finite (M : Set (List Unit)) := (Set.finite_singleton []).subset hM_sub_one
      have hL'_fin : Set.Finite (L' : Set (List Unit)) := by
        rw [hEq]
        have hsub : Set.Subset ((F * M : Language Unit) : Set (List Unit))
            ((fun p : List Unit × List Unit => p.1 ++ p.2) ''
              Set.prod (F : Set (List Unit)) (M : Set (List Unit))) := by
          rintro w ⟨u, hu, v, hv, rfl⟩; exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
        exact ((hF_fin.prod hM_fin).image _).subset hsub
      have hinj : Function.Injective (fun n : ℕ => List.replicate (3 * n + 1) ()) := by
        intro m n h; have := congrArg List.length h; simp at this; omega
      exact Set.infinite_range_of_injective hinj (hL'_fin.subset (by
        rintro _ ⟨n, rfl⟩; exact (hL'_iff (3 * n + 1)).mpr (Or.inr (by omega))))
    obtain ⟨d, hd_pos, hd_M⟩ := hM_pos
    have hd_dvd3 : 3 ∣ d := hM_dvd3 d hd_M
    -- `3 ∈ L' = F * M` forces `replicate 3 () ∈ F`.
    have h3_F : List.replicate 3 () ∈ F := by
      have h3_L' : List.replicate 3 () ∈ L' := (hL'_iff 3).mpr (Or.inl rfl)
      obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp (hEq ▸ h3_L')
      have hlen : u.length + v.length = 3 := by
        have := congrArg List.length huv; simpa using this
      have hv_dvd3 : 3 ∣ v.length := hM_dvd3 v.length (unary_eq_replicate v ▸ hv)
      have hu_pos : 0 < u.length := by
        by_contra h0
        have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega)
        exact hnil_not_F (hu0 ▸ hu)
      have hv0 : v.length = 0 := by obtain ⟨q, hq⟩ := hv_dvd3; omega
      have hu3 : u = List.replicate 3 () := by
        rw [unary_eq_replicate u, show u.length = 3 by omega]
      exact hu3 ▸ hu
    -- Hence `replicate (3 + d) () ∈ F * M = L'`, contradicting `3 ∣ (3 + d)` and `3 + d ≥ 6`.
    have h3d_in : List.replicate (3 + d) () ∈ L' := by
      rw [hEq, List.replicate_add]
      exact Language.append_mem_mul h3_F hd_M
    have hcontra := (hL'_iff (3 + d)).mp h3d_in
    obtain ⟨q, rfl⟩ := hd_dvd3
    omega
  have hnot_cc : L ∉ langClass α {Op.concat, Op.compl} := by
    intro hcc
    have hpb : L' ∈ langClass Unit {Op.concat, Op.compl} := pullback_mem_langClass hf hcc
    rw [unary_concatCompl_eq_fin_union_cofin] at hpb
    rcases hpb with hfin | hcofin
    · rw [mem_finLangs_iff] at hfin
      have hinj : Function.Injective (fun n : ℕ => List.replicate (3 * n + 1) ()) := by
        intro m n h; have := congrArg List.length h; simp at this; omega
      exact Set.infinite_range_of_injective hinj (hfin.subset (by
        rintro _ ⟨n, rfl⟩; exact (hL'_iff (3 * n + 1)).mpr (Or.inr (by omega))))
    · rw [mem_cofinLangs_iff] at hcofin
      have hinj : Function.Injective (fun n : ℕ => List.replicate (6 * (n + 1)) ()) := by
        intro m n h; have := congrArg List.length h; simp at this; omega
      refine Set.infinite_range_of_injective hinj (hcofin.subset ?_)
      rintro _ ⟨n, rfl⟩ hmem'
      have := (hL'_iff (6 * (n + 1))).mp hmem'
      omega
  exact ⟨hmem, hnot_cs, hnot_cc⟩

/-! ### Theorem 8 (`main.tex:664-673`) and `ℒ_{(∩, *)}` Incomparabilities -/

/-- **Theorem 8 (`main.tex:664-673`)**: over any finite alphabet with at least two symbols, the
four language families `ℒ_{(∪, *)}`, `ℒ_{(·, *)}`, `ℒ_{(·, ᶜ)}`, and `ℒ_{(*, ᶜ)}` are pairwise
incomparable (all 12 directed non-inclusions). -/
theorem twoOp_pairwise_incomparable [Finite α] [Nontrivial α] :
    (¬ langClass α {Op.union, Op.star} ⊆ langClass α {Op.concat, Op.star}) ∧
    (¬ langClass α {Op.union, Op.star} ⊆ langClass α {Op.concat, Op.compl}) ∧
    (¬ langClass α {Op.union, Op.star} ⊆ langClass α {Op.star, Op.compl}) ∧
    (¬ langClass α {Op.concat, Op.star} ⊆ langClass α {Op.union, Op.star}) ∧
    (¬ langClass α {Op.concat, Op.star} ⊆ langClass α {Op.concat, Op.compl}) ∧
    (¬ langClass α {Op.concat, Op.star} ⊆ langClass α {Op.star, Op.compl}) ∧
    (¬ langClass α {Op.concat, Op.compl} ⊆ langClass α {Op.union, Op.star}) ∧
    (¬ langClass α {Op.concat, Op.compl} ⊆ langClass α {Op.concat, Op.star}) ∧
    (¬ langClass α {Op.concat, Op.compl} ⊆ langClass α {Op.star, Op.compl}) ∧
    (¬ langClass α {Op.star, Op.compl} ⊆ langClass α {Op.union, Op.star}) ∧
    (¬ langClass α {Op.star, Op.compl} ⊆ langClass α {Op.concat, Op.star}) ∧
    (¬ langClass α {Op.star, Op.compl} ⊆ langClass α {Op.concat, Op.compl}) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hr1 := table1_row1_separations hab (k := 2) (by omega)
  have hr2 := table1_row2_repaired hab
  have hr4_mem := compl_a_top_a_mem_concatCompl a
  have hr4_not := compl_a_top_a_notMem_unionStar_and_starCompl hab
  have hr4_cs_mem := aStar_union_bStar_mem_concatCompl hab
  have hr4_cs_not : ({[a]}∗ + {[b]}∗ : Language α) ∉ langClass α {Op.concat, Op.star} :=
    pow_union_pow_notMem_concatStar hab (k := 1) (by omega)
  have hr5a := table1_row5a a b
  have hr5b := table1_row5b a
  refine ⟨fun h => hr1.2.1 (h hr1.1),
    fun h => hr1.2.2.1 (h hr1.1),
    fun h => hr1.2.2.2.2 (h hr1.1),
    fun h => hr2.2.1 (h hr2.1),
    fun h => hr2.2.2.2.2 (h hr2.1),
    fun h => hr2.2.2.2.1 (h hr2.1),
    fun h => hr4_not.1 (h hr4_mem),
    fun h => hr4_cs_not (h hr4_cs_mem),
    fun h => hr4_not.2 (h hr4_mem),
    fun h => hr5a.2.1 (h hr5a.1),
    fun h => hr5b.2.1 (h hr5b.1),
    fun h => hr5b.2.2 (h hr5b.1)⟩

/-- **Table 1 (`ℒ_{(∩, *)}` comparisons, `main.tex:660-781`)**: over any finite alphabet with at
least two symbols, `ℒ_{(∩, *)}` is incomparable with `ℒ_{(∪, *)}`, `ℒ_{(·, ᶜ)}`, and `ℒ_{(*, ᶜ)}`,
and `ℒ_{(·, *)} ⊈ ℒ_{(∩, *)}` (leaving only the conjecture `ℒ_{(∩, *)} ⊂ ℒ_{(·, *)}`). -/
theorem twoOp_interStar_incomparable_others [Finite α] [Nontrivial α] :
    (¬ langClass α {Op.inter, Op.star} ⊆ langClass α {Op.union, Op.star}) ∧
    (¬ langClass α {Op.union, Op.star} ⊆ langClass α {Op.inter, Op.star}) ∧
    (¬ langClass α {Op.inter, Op.star} ⊆ langClass α {Op.concat, Op.compl}) ∧
    (¬ langClass α {Op.concat, Op.compl} ⊆ langClass α {Op.inter, Op.star}) ∧
    (¬ langClass α {Op.inter, Op.star} ⊆ langClass α {Op.star, Op.compl}) ∧
    (¬ langClass α {Op.star, Op.compl} ⊆ langClass α {Op.inter, Op.star}) ∧
    (¬ langClass α {Op.concat, Op.star} ⊆ langClass α {Op.inter, Op.star}) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hr1 := table1_row1_separations hab (k := 2) (by omega)
  have hr2 := table1_row2_repaired hab
  have hr3b := table1_row3b a
  have hr3c := table1_row3c hab
  have hr4b := table1_row4b a
  have hr5a := table1_row5a a b
  exact ⟨fun h => hr3c.2.2 (h hr3c.1),
    fun h => hr1.2.2.2.1 (h hr1.1),
    fun h => hr3b.2 (h hr3b.1),
    fun h => hr4b.2 (h hr4b.1),
    fun h => hr3c.2.1 (h hr3c.1),
    fun h => hr5a.2.2 (h hr5a.1),
    fun h => hr2.2.2.1 (h hr2.1)⟩

end

end Papers.arxiv_2608_24244
