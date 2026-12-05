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

public import Papers.arxiv_2608_24244.TwoOpUnary

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Two-Operation Separation Witnesses (Table 1, Rows 1–3)

This module formalizes Rows 1–3 of Table 1 (`main.tex:683-741`) of Martin Kutrib and Matthias
Wendlandt, *Subregular Expressions and Their Expressive Power* (`arXiv:2608.24244`).

## Main results

* `table1_row1_separations`, `aStar_union_bStar_mem_concatCompl`: Row 1 (`{a^k}* ∪ {b^k}*` for
  `k ≥ 2`, plus `{a}* ∪ {b}* ∈ ℒ_{(·, ᶜ)}`).
* `abPlus_mem_concatCompl`, `table1_row2_repaired`: Row 2 discrepancy
  (`{a b^n | n ≥ 1} ∈ ℒ_{(·, ᶜ)}`) and repaired witness `{a (bb)^n | n ≥ 1}`.
* `table1_row3a`, `table1_row3b`, `table1_row3c`: Row 3 witnesses for `ℒ_{(∩, *)}`.
-/

namespace Papers.arxiv_2608_24244

open scoped Computability

public section

variable {α : Type*}

/-! ### Row 1 (`ℒ_{(∪, *)}`) -/

/-- **Table 1 Row 1 (`main.tex:691-701`)**: for `a ≠ b` and `k ≥ 2`,
`L_k = {a^k}* ∪ {b^k}*` lies in `ℒ_{(∪, *)}` and in none of `ℒ_{(·, *)}`, `ℒ_{(·, ᶜ)}`,
`ℒ_{(∩, *)}`, or `ℒ_{(*, ᶜ)}`. -/
theorem table1_row1_separations {a b : α} (hab : a ≠ b) {k : ℕ} (hk : 2 ≤ k) :
    let L : Language α := {List.replicate k a}∗ + {List.replicate k b}∗
    L ∈ langClass α {Op.union, Op.star} ∧
      L ∉ langClass α {Op.concat, Op.star} ∧
      L ∉ langClass α {Op.concat, Op.compl} ∧
      L ∉ langClass α {Op.inter, Op.star} ∧
      L ∉ langClass α {Op.star, Op.compl} := by
  intro L
  have hmem : L ∈ langClass α {Op.union, Op.star} :=
    mem_langClass_union (by simp)
      (mem_langClass_star (by simp) (singleton_mem_langClass _))
      (mem_langClass_star (by simp) (singleton_mem_langClass _))
  have hnot_cs : L ∉ langClass α {Op.concat, Op.star} :=
    pow_union_pow_notMem_concatStar hab (by omega)
  have hnot_cc : L ∉ langClass α {Op.concat, Op.compl} := by
    intro h
    let f : Unit → α := fun _ => a
    have hpb : pullback f L ∈ langClass Unit {Op.union, Op.concat, Op.compl} :=
      langClass_mono (by intro x hx; simp at hx ⊢; tauto)
        (pullback_mem_langClass (fun _ _ _ => rfl) h)
    have hEq : pullback f L = {List.replicate k ()}∗ := by
      ext w
      rw [mem_pullback, unary_eq_replicate w, List.map_replicate]
      constructor
      · rintro (ha | hb)
        · obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp ha
          have hlen : w.length = (S.map List.length).sum := by
            have := congrArg List.length hS
            simpa only [List.length_replicate, List.length_flatten] using this
          have hdvd : k ∣ w.length := by
            rw [hlen]; clear hS hlen
            induction S with
            | nil => exact dvd_zero k
            | cons y ys ih =>
              rw [List.map_cons, List.sum_cons, hSmem y (List.mem_cons_self ..),
                List.length_replicate]
              exact dvd_add (dvd_refl k) (ih fun z hz => hSmem z (List.mem_cons_of_mem y hz))
          obtain ⟨m, hm⟩ := hdvd
          rw [hm, replicate_mul_eq_flatten_replicate]
          exact flatten_replicate_mem_kstar rfl m
        · obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp hb
          cases hw0 : w.length with
          | zero => exact Language.nil_mem_kstar _
          | succ m =>
            have ha_in : a ∈ S.flatten := by
              rw [← hS, hw0]
              exact List.mem_replicate.mpr ⟨Nat.succ_ne_zero m, rfl⟩
            obtain ⟨y, hy, hay⟩ := List.mem_flatten.mp ha_in
            have hy' : y = List.replicate k b := hSmem y hy
            rw [hy'] at hay
            exact absurd (List.eq_of_mem_replicate hay) hab
      · intro h
        left
        obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp h
        refine Language.mem_kstar.mpr ⟨S.map (List.map f), ?_, ?_⟩
        · rw [← List.map_flatten, ← hS, List.map_replicate]
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          have hz' : z = List.replicate k () := hSmem z hz
          rw [hz', List.map_replicate]; rfl
    rw [hEq] at hpb
    exact pow_kstar_notMem_starFree () hk hpb
  have hnot_submonoid : L∗ ≠ L := by
    intro h
    have ha : List.replicate k a ∈ L := Or.inl (mem_kstar_of_mem rfl)
    have hb : List.replicate k b ∈ L := Or.inr (mem_kstar_of_mem rfl)
    have hab_in : List.replicate k a ++ List.replicate k b ∈ L :=
      (kstar_eq_self_iff.mp h).2 _ ha _ hb
    rcases hab_in with h1 | h2
    · obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp h1
      have hb_in : b ∈ S.flatten := hS ▸ List.mem_append_right _
        (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      obtain ⟨y, hy, hby⟩ := List.mem_flatten.mp hb_in
      have hy' : y = List.replicate k a := hSmem y hy
      exact hab (List.eq_of_mem_replicate (hy' ▸ hby)).symm
    · obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp h2
      have ha_in : a ∈ S.flatten := hS ▸ List.mem_append_left _
        (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      obtain ⟨y, hy, hay⟩ := List.mem_flatten.mp ha_in
      have hy' : y = List.replicate k b := hSmem y hy
      exact hab (List.eq_of_mem_replicate (hy' ▸ hay))
  have hinf : ¬ Set.Finite (L : Set (List α)) := by
    intro hfin
    have hinj : Function.Injective (fun m : ℕ => List.replicate (k * m) a) := by
      intro m n h
      have := congrArg List.length h
      simp only [List.length_replicate] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Set.infinite_range_of_injective hinj (hfin.subset (by
      rintro _ ⟨m, rfl⟩
      dsimp only
      change List.replicate (k * m) a ∈ L
      left
      rw [replicate_mul_eq_flatten_replicate]
      exact flatten_replicate_mem_kstar rfl m))
  have hnot_is : L ∉ langClass α {Op.inter, Op.star} :=
    fun h => hnot_submonoid (kstar_eq_self_of_infinite_mem_interStar h hinf)
  have hnot_sc : L ∉ langClass α {Op.star, Op.compl} := by
    intro h
    rcases starCompl_dichotomy h with hfin | hcofin | hsub | hcsub
    · exact hinf hfin
    · have hinj : Function.Injective (fun m : ℕ => a :: List.replicate (m + 1) b) := by
        intro m n h'
        have := congrArg List.length h'
        simp only [List.length_cons, List.length_replicate] at this
        omega
      refine Set.infinite_range_of_injective hinj (hcofin.subset ?_)
      rintro _ ⟨m, rfl⟩ (h1 | h2)
      · obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp h1
        have hb_in : b ∈ S.flatten := hS ▸ List.mem_cons_of_mem a
          (List.mem_replicate.mpr ⟨Nat.succ_ne_zero m, rfl⟩)
        obtain ⟨y, hy, hby⟩ := List.mem_flatten.mp hb_in
        exact hab (List.eq_of_mem_replicate ((hSmem y hy) ▸ hby)).symm
      · obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp h2
        have ha_in : a ∈ S.flatten := hS ▸ List.mem_cons_self ..
        obtain ⟨y, hy, hay⟩ := List.mem_flatten.mp ha_in
        exact hab (List.eq_of_mem_replicate ((hSmem y hy) ▸ hay))
    · exact hnot_submonoid hsub
    · have hnil : [] ∈ Lᶜ := hcsub ▸ Language.nil_mem_kstar _
      exact hnil (Or.inl (Language.nil_mem_kstar _))
  exact ⟨hmem, hnot_cs, hnot_cc, hnot_is, hnot_sc⟩

/-- **Table 1 Row 1 (`k = 1`) / Row 4 repair**: over any finite alphabet with `a ≠ b`,
`{a}* ∪ {b}* ∈ ℒ_{(·, ᶜ)}`. This shows both that Row 1 requires `k ≥ 2` for `ℒ_{(·, ᶜ)}` and
that `{a}* ∪ {b}*` separates `ℒ_{(·, ᶜ)}` from `ℒ_{(·, *)}` (repairing Row 4a). -/
theorem aStar_union_bStar_mem_concatCompl [Finite α] {a b : α} (hab : a ≠ b) :
    ({[a]}∗ + {[b]}∗ : Language α) ∈ langClass α {Op.concat, Op.compl} := by
  classical
  cases nonempty_fintype α
  let bad₁ : Language α := {[a, b]}
  let bad₂ : Language α := {[b, a]}
  let bad₃ : Language α := { w : List α | ∃ c : α, c ≠ a ∧ c ≠ b ∧ w = [c] }
  let bad : Language α := bad₁ + bad₂ + bad₃
  have hbad_fin : Set.Finite (bad : Set (List α)) := by
    refine ((Set.finite_singleton [a, b]).union (Set.finite_singleton [b, a])).union ?_
    have hsub : { w : List α | ∃ c : α, c ≠ a ∧ c ≠ b ∧ w = [c] } ⊆
        (fun c : α => [c]) '' Set.univ := by
      rintro _ ⟨c, _, _, rfl⟩; exact ⟨c, trivial, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  have hEq : ({[a]}∗ + {[b]}∗ : Language α) = (⊤ * bad * ⊤)ᶜ := by
    ext w
    rw [mem_lang_compl]
    constructor
    · intro hw hmul
      obtain ⟨u, hu, v, _, rfl⟩ := Language.mem_mul.mp hmul
      obtain ⟨p, _, y, hy, rfl⟩ := Language.mem_mul.mp hu
      have hall : (∀ c ∈ (p ++ y) ++ v, c = a) ∨ (∀ c ∈ (p ++ y) ++ v, c = b) := by
        rcases hw with hw | hw
        · left
          obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp hw
          intro c hc
          obtain ⟨z, hz, hcz⟩ := List.mem_flatten.mp (hS ▸ hc)
          have hz' : z = [a] := hSmem z hz
          exact List.mem_singleton.mp (hz' ▸ hcz)
        · right
          obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp hw
          intro c hc
          obtain ⟨z, hz, hcz⟩ := List.mem_flatten.mp (hS ▸ hc)
          have hz' : z = [b] := hSmem z hz
          exact List.mem_singleton.mp (hz' ▸ hcz)
      have hy_in : ∀ c ∈ y, c ∈ (p ++ y) ++ v := fun c hc =>
        List.mem_append_left v (List.mem_append_right p hc)
      rcases hy with (hy | hy) | ⟨c, hca, hcb, rfl⟩
      · have hy' : y = [a, b] := hy
        rw [hy'] at hy_in hall
        rcases hall with h | h
        · exact hab (h b (hy_in b (by simp))).symm
        · exact hab (h a (hy_in a (by simp)))
      · have hy' : y = [b, a] := hy
        rw [hy'] at hy_in hall
        rcases hall with h | h
        · exact hab (h b (hy_in b (by simp))).symm
        · exact hab (h a (hy_in a (by simp)))
      · rcases hall with h | h
        · exact hca (h c (hy_in c (by simp)))
        · exact hcb (h c (hy_in c (by simp)))
    · intro hnot
      have hmem_ab : ∀ c ∈ w, c = a ∨ c = b := by
        intro c hc
        by_contra hneither
        push Not at hneither
        obtain ⟨u, v, rfl⟩ := List.append_of_mem hc
        apply hnot
        have h1 : (u ++ [c]) ++ v ∈ ⊤ * bad * ⊤ :=
          Language.append_mem_mul
            (Language.append_mem_mul (mem_lang_top u) (Or.inr ⟨c, hneither.1, hneither.2, rfl⟩))
            (mem_lang_top v)
        simpa only [List.append_assoc, List.singleton_append] using h1
      have hno_adj : ∀ (u v : List α) (x y : α), w = u ++ x :: y :: v → x = y := by
        intro u v x y hw
        rcases hmem_ab x (hw ▸ by simp) with hx | hx <;>
          rcases hmem_ab y (hw ▸ by simp) with hy | hy
        · exact hx.trans hy.symm
        · exfalso; apply hnot
          rw [hw, hx, hy]
          have h1 : (u ++ [a, b]) ++ v ∈ ⊤ * bad * ⊤ :=
            Language.append_mem_mul
              (Language.append_mem_mul (mem_lang_top u) (Or.inl (Or.inl rfl)))
              (mem_lang_top v)
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
        · exfalso; apply hnot
          rw [hw, hx, hy]
          have h1 : (u ++ [b, a]) ++ v ∈ ⊤ * bad * ⊤ :=
            Language.append_mem_mul
              (Language.append_mem_mul (mem_lang_top u) (Or.inl (Or.inr rfl)))
              (mem_lang_top v)
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
        · exact hx.trans hy.symm
      cases w with
      | nil => exact Or.inl (Language.nil_mem_kstar _)
      | cons c cs =>
        have hall : ∀ d ∈ c :: cs, d = c := by
          have hconst : ∀ (u : List α) (x : α) (t : List α),
              c :: cs = u ++ x :: t → ∀ d ∈ t, d = x := by
            intro u x t
            induction t generalizing u x with
            | nil => intro _ _ h; cases h
            | cons y ys iht =>
              intro heq d hd
              have hxy : x = y := hno_adj u ys x y heq
              subst hxy
              rcases List.mem_cons.mp hd with rfl | hd'
              · rfl
              · exact iht (u ++ [x]) x
                  (by simpa only [List.append_assoc, List.singleton_append] using heq) d hd'
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · rfl
          · exact hconst [] c cs rfl d hd'
        have hwrep : c :: cs = List.replicate (c :: cs).length c := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_replicate]
          exact hall (c :: cs)[i] (List.getElem_mem hi)
        rcases hmem_ab c (List.mem_cons_self ..) with hc | hc
        · left
          rw [hwrep, hc]
          change List.replicate (a :: cs).length a ∈ ({[a]}∗ : Language α)
          rw [show (a :: cs).length = 1 * (a :: cs).length by omega,
            replicate_mul_eq_flatten_replicate]
          exact flatten_replicate_mem_kstar rfl _
        · right
          rw [hwrep, hc]
          change List.replicate (b :: cs).length b ∈ ({[b]}∗ : Language α)
          rw [show (b :: cs).length = 1 * (b :: cs).length by omega,
            replicate_mul_eq_flatten_replicate]
          exact flatten_replicate_mem_kstar rfl _
  rw [hEq]
  exact mem_langClass_compl (by simp)
    (mem_langClass_concat (by simp)
      (mem_langClass_concat (by simp) (top_mem_langClass (by simp))
        (mem_langClass_of_finite hbad_fin))
      (top_mem_langClass (by simp)))

/-! ### Row 2 (`ℒ_{(·, *)}`) -/

/-- **Table 1 Row 2 discrepancy (`main.tex:703-712`)**: over any finite alphabet,
`{a b^n | n ≥ 1} = {[a, b]} * {[b]}∗` actually belongs to `ℒ_{(·, ᶜ)}`. -/
theorem abPlus_mem_concatCompl [Finite α] (a b : α) :
    ({[a, b]} * {[b]}∗ : Language α) ∈ langClass α {Op.concat, Op.compl} :=
  mem_langClass_concat (by simp) (singleton_mem_langClass [a, b])
    (singleton_char_kstar_mem_concatCompl b)

/-- **Table 1 Row 2 repaired witness**: for `a ≠ b`, `{a b^(2n) | n ≥ 1} = {[a, b, b]} * {[b, b]}∗`
belongs to `ℒ_{(·, *)}` and separates it from all four classes `ℒ_{(∪, *)}`, `ℒ_{(∩, *)}`,
`ℒ_{(*, ᶜ)}`, and `ℒ_{(·, ᶜ)}`. -/
theorem table1_row2_repaired {a b : α} (hab : a ≠ b) :
    let L : Language α := {[a, b, b]} * {[b, b]}∗
    L ∈ langClass α {Op.concat, Op.star} ∧
      L ∉ langClass α {Op.union, Op.star} ∧
      L ∉ langClass α {Op.inter, Op.star} ∧
      L ∉ langClass α {Op.star, Op.compl} ∧
      L ∉ langClass α {Op.concat, Op.compl} := by
  intro L
  have hmem : L ∈ langClass α {Op.concat, Op.star} :=
    mem_langClass_concat (by simp) (singleton_mem_langClass [a, b, b])
      (mem_langClass_star (by simp) (singleton_mem_langClass [b, b]))
  have hinf : ¬ Set.Finite (L : Set (List α)) := by
    intro hfin
    let f : ℕ → List α := fun n => [a, b, b] ++ List.replicate (2 * n) b
    have hinj : Function.Injective f := by
      intro m n h
      have := congrArg List.length h
      simp only [f, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate] at this
      omega
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    refine Language.append_mem_mul rfl ?_
    have hrep : List.replicate (2 * n) b = (List.replicate n [b, b]).flatten := by
      simpa only [List.replicate_succ, List.replicate_zero] using
        replicate_mul_eq_flatten_replicate b 2 n
    rw [hrep]
    exact flatten_replicate_mem_kstar rfl n
  have hnil : [] ∉ L := by
    rintro ⟨u, hu, _, _, huv⟩
    have hu' : u = [a, b, b] := hu
    rw [hu'] at huv
    simp only [List.cons_append, reduceCtorEq] at huv
  have hnot_us : L ∉ langClass α {Op.union, Op.star} :=
    fun h => hnil (nil_mem_of_infinite_mem_unionStar h hinf)
  have hnot_is : L ∉ langClass α {Op.inter, Op.star} :=
    fun h => hnil ((kstar_eq_self_of_infinite_mem_interStar h hinf) ▸ Language.nil_mem_kstar _)
  have hnot_sc : L ∉ langClass α {Op.star, Op.compl} := by
    intro h
    rcases starCompl_dichotomy h with hfin | hcofin | hsub | hcsub
    · exact hinf hfin
    · have hinj : Function.Injective (fun n : ℕ => List.replicate n b) := by
        intro m n h'
        have := congrArg List.length h'
        simp only [List.length_replicate] at this
        exact this
      refine Set.infinite_range_of_injective hinj (hcofin.subset ?_)
      rintro _ ⟨n, rfl⟩ ⟨u, hu, v, _, huv⟩
      dsimp only at huv
      have hu' : u = [a, b, b] := hu
      rw [hu'] at huv
      have ha_in : a ∈ List.replicate n b := huv ▸ List.mem_cons_self ..
      exact hab (List.eq_of_mem_replicate ha_in)
    · exact hnil (hsub ▸ Language.nil_mem_kstar _)
    · have ha_not : [a] ∈ Lᶜ := by
        rintro ⟨u, hu, _, _, huv⟩
        have hu' : u = [a, b, b] := hu
        rw [hu'] at huv
        have := congrArg List.length huv
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hbb_not : [b, b] ∈ Lᶜ := by
        rintro ⟨u, hu, _, _, huv⟩
        have hu' : u = [a, b, b] := hu
        rw [hu'] at huv
        have := congrArg List.length huv
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have habb_not : [a, b, b] ∈ Lᶜ :=
        (kstar_eq_self_iff.mp hcsub).2 [a] ha_not [b, b] hbb_not
      exact habb_not (show [a, b, b] ∈ L from by
        simpa only [List.append_nil] using
          Language.append_mem_mul (rfl : [a, b, b] ∈ ({[a, b, b]} : Language α))
            (Language.nil_mem_kstar {[b, b]}))
  have hnot_cc : L ∉ langClass α {Op.concat, Op.compl} := by
    intro h
    have hsf : L ∈ langClass α {Op.union, Op.concat, Op.compl} :=
      langClass_mono (by intro x hx; simp at hx ⊢; tauto) h
    have hq1 := leftQuotient_mem_starFree a hsf
    have hq2 := leftQuotient_mem_starFree b hq1
    have hq3 := leftQuotient_mem_starFree b hq2
    have hEq : ({ w : List α | b :: w ∈ ({ w : List α | b :: w ∈
        ({ w : List α | a :: w ∈ L } : Language α) } : Language α) } : Language α) =
        ({List.replicate 2 b}∗ : Language α) := by
      ext w
      change a :: b :: b :: w ∈ ({[a, b, b]} * {[b, b]}∗ : Language α) ↔
        w ∈ ({[b, b]}∗ : Language α)
      constructor
      · intro hw
        obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hw
        have hu' : u = [a, b, b] := hu
        rw [hu'] at huv
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
        exact huv.2.2.2 ▸ hv
      · intro hw
        exact Language.mem_mul.mpr ⟨[a, b, b], rfl, w, hw, rfl⟩
    exact pow_kstar_notMem_starFree b (by omega) (hEq ▸ hq3)
  exact ⟨hmem, hnot_us, hnot_is, hnot_sc, hnot_cc⟩

/-! ### Row 3 (`ℒ_{(∩, *)}`) -/

private theorem flatten_filter_ne_nil (S : List (List α)) :
    (S.filter (· ≠ [])).flatten = S.flatten := by
  induction S with
  | nil => simp
  | cons y ys ih =>
    by_cases hy : y = []
    · subst hy; simpa using ih
    · simpa [hy] using ih

/-- **Table 1 Row 3a (`main.tex:717-722`)**: for pairwise distinct `a, b, c`, the intersection
`{baa, aa, ac}* ∩ {ba, aa, aac}*` lies in `ℒ_{(∩, *)}` but not in `ℒ_{(∪, *)}`. -/
theorem table1_row3a {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let L₁ : Language α := {[b, a, a]} + {[a, a]} + {[a, c]}
    let L₂ : Language α := {[b, a]} + {[a, a]} + {[a, a, c]}
    L₁∗ ⊓ L₂∗ ∈ langClass α {Op.inter, Op.star} ∧
      L₁∗ ⊓ L₂∗ ∉ langClass α {Op.union, Op.star} := by
  classical
  intro L₁ L₂
  have hL₁_fin : Set.Finite (L₁ : Set (List α)) :=
    ((Set.finite_singleton _).union (Set.finite_singleton _)).union (Set.finite_singleton _)
  have hL₂_fin : Set.Finite (L₂ : Set (List α)) :=
    ((Set.finite_singleton _).union (Set.finite_singleton _)).union (Set.finite_singleton _)
  have hmem : L₁∗ ⊓ L₂∗ ∈ langClass α {Op.inter, Op.star} :=
    mem_langClass_inter (by simp)
      (mem_langClass_star (by simp) (mem_langClass_of_finite hL₁_fin))
      (mem_langClass_star (by simp) (mem_langClass_of_finite hL₂_fin))
  refine ⟨hmem, fun hus => ?_⟩
  obtain ⟨F₀, k, F, hF₀_fin, hF_fin, hEq⟩ := mem_unionStar_iff.mp hus
  -- Choose a bound `M` larger than every word length in `F₀` and every `F i`.
  have hlen_bound : ∃ M : ℕ, (∀ w ∈ F₀, w.length ≤ M) ∧
      ∀ (i : Fin k), ∀ w ∈ F i, w.length ≤ M := by
    let S : Set (List α) := (F₀ : Set (List α)) ∪ ⋃ i : Fin k, (F i : Set (List α))
    have hS_fin : S.Finite := hF₀_fin.union (Set.finite_iUnion fun i => hF_fin i)
    refine ⟨(hS_fin.toFinset.image List.length).sup id, fun w hw => ?_, fun i w hw => ?_⟩
    · exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨w, hS_fin.mem_toFinset.mpr (Or.inl hw), rfl⟩)
    · exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨w, hS_fin.mem_toFinset.mpr (Or.inr (Set.mem_iUnion.mpr ⟨i, hw⟩)),
          rfl⟩)
  obtain ⟨M, hM₀, hM⟩ := hlen_bound
  let n : ℕ := M + 2
  let w : List α := b :: List.replicate (2 * n + 1) a ++ [c]
  have hw1 : w ∈ L₁∗ := by
    have hsplit : w = [b, a, a] ++ (List.replicate (n - 1) [a, a]).flatten ++ [a, c] := by
      have hrep : (List.replicate (n - 1) [a, a]).flatten = List.replicate (2 * (n - 1)) a := by
        simpa only [List.replicate_succ, List.replicate_zero] using
          (replicate_mul_eq_flatten_replicate a 2 (n - 1)).symm
      rw [hrep]
      change b :: List.replicate (2 * n + 1) a ++ [c] =
        ([b, a, a] ++ List.replicate (2 * (n - 1)) a) ++ [a, c]
      simp only [List.cons_append, List.nil_append]
      congr 1
      have hnum : 2 * n + 1 = 2 + (2 * (n - 1) + 1) := by omega
      rw [hnum, List.replicate_add, List.replicate_add]
      simp [List.append_assoc]
    rw [hsplit]
    have hA : [b, a, a] ∈ L₁∗ := mem_kstar_of_mem (Or.inl (Or.inl rfl))
    have hB : (List.replicate (n - 1) [a, a]).flatten ∈ L₁∗ :=
      flatten_replicate_mem_kstar (Or.inl (Or.inr rfl)) (n - 1)
    have hC : [a, c] ∈ L₁∗ := mem_kstar_of_mem (Or.inr rfl)
    exact (kstar_eq_self_iff.mp (kstar_idem L₁)).2 _
      ((kstar_eq_self_iff.mp (kstar_idem L₁)).2 _ hA _ hB) _ hC
  have hw2 : w ∈ L₂∗ := by
    have hsplit : w = [b, a] ++ (List.replicate (n - 1) [a, a]).flatten ++ [a, a, c] := by
      have hrep : (List.replicate (n - 1) [a, a]).flatten = List.replicate (2 * (n - 1)) a := by
        simpa only [List.replicate_succ, List.replicate_zero] using
          (replicate_mul_eq_flatten_replicate a 2 (n - 1)).symm
      rw [hrep]
      change b :: List.replicate (2 * n + 1) a ++ [c] =
        ([b, a] ++ List.replicate (2 * (n - 1)) a) ++ [a, a, c]
      simp only [List.cons_append, List.nil_append]
      congr 1
      have hnum : 2 * n + 1 = 1 + (2 * (n - 1) + 2) := by omega
      rw [hnum, List.replicate_add, List.replicate_add]
      simp [List.append_assoc]
    rw [hsplit]
    have hA : [b, a] ∈ L₂∗ := mem_kstar_of_mem (Or.inl (Or.inl rfl))
    have hB : (List.replicate (n - 1) [a, a]).flatten ∈ L₂∗ :=
      flatten_replicate_mem_kstar (Or.inl (Or.inr rfl)) (n - 1)
    have hC : [a, a, c] ∈ L₂∗ := mem_kstar_of_mem (Or.inr rfl)
    exact (kstar_eq_self_iff.mp (kstar_idem L₂)).2 _
      ((kstar_eq_self_iff.mp (kstar_idem L₂)).2 _ hA _ hB) _ hC
  have hw_mem : w ∈ F₀ + ⨆ i : Fin k, (F i)∗ := hEq ▸ ⟨hw1, hw2⟩
  have hw_len : M + 1 < w.length := by
    simp only [w, List.cons_append, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil]
    omega
  rcases hw_mem with hw0 | hw_sup
  · have := hM₀ w hw0; omega
  · obtain ⟨i, hwi⟩ := Language.mem_iSup.mp hw_sup
    have hFi_sub : ∀ u ∈ F i, u ∈ L₁∗ ⊓ L₂∗ := by
      intro u hu
      rw [hEq]
      exact Or.inr (Language.mem_iSup.mpr ⟨i, mem_kstar_of_mem hu⟩)
    obtain ⟨S, hS_eq, hS_mem⟩ := Language.mem_kstar.mp hwi
    -- Drop empty factors so the first factor `u` is nonempty.
    let S' := S.filter (· ≠ [])
    have hS'_flat : S'.flatten = w := by
      rw [hS_eq]
      exact flatten_filter_ne_nil S
    cases hS' : S' with
    | nil =>
      rw [hS', List.flatten_nil] at hS'_flat
      simp [w] at hS'_flat
    | cons u us =>
      have hu_memS' : u ∈ S' := hS' ▸ List.mem_cons_self ..
      have hu_ne : u ≠ [] := of_decide_eq_true (List.mem_filter.mp hu_memS').2
      have hu_Fi : u ∈ F i := hS_mem u (List.mem_filter.mp hu_memS').1
      have hu_len : u.length ≤ M := hM i u hu_Fi
      have hu_pref : u ++ us.flatten = w := by
        simpa only [hS', List.flatten_cons] using hS'_flat
      -- `u` is a nonempty prefix of `w` of length `≤ M`, so `u` starts with `b` and has no `c`,
      -- and every letter after the first is `a`.
      have hc_not_u : c ∉ u := by
        intro hc
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hc
        have hidx_w : idx < w.length := by
          have := congrArg List.length hu_pref
          rw [List.length_append] at this
          omega
        have hget_w : w[idx]'hidx_w = c := by
          simp only [← hu_pref, List.getElem_append_left hidx, hget]
        have hget_pref : w[idx]'hidx_w =
            (b :: List.replicate (2 * n + 1) a)[idx]'(by simp; omega) := by
          change (b :: List.replicate (2 * n + 1) a ++ [c])[idx]'hidx_w = _
          rw [List.getElem_append_left (by simp; omega)]
        rw [hget_pref] at hget_w
        cases idx with
        | zero => exact hbc hget_w
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_replicate] at hget_w
          exact hac hget_w
      have hcount_b : u.count b = 1 := by
        cases u with
        | nil => exact absurd rfl hu_ne
        | cons x xs =>
          have hxb : x = b := by
            have := congrArg List.head? hu_pref
            simpa [w] using this
          subst x
          have hxs_no_b : b ∉ xs := by
            intro hb
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hb
            have hidx_w : idx + 1 < w.length := by
              have := congrArg List.length hu_pref
              rw [List.length_append, List.length_cons] at this
              omega
            have hget_w : w[idx + 1]'hidx_w = b := by
              simp only [← hu_pref, List.cons_append, List.getElem_cons_succ,
                List.getElem_append_left hidx, hget]
            have hidx_lt : idx + 1 < (b :: List.replicate (2 * n + 1) a).length := by
              have : xs.length < M := by
                simp only [List.length_cons] at hu_len; omega
              simp; omega
            have hget_pref : w[idx + 1]'hidx_w =
                (b :: List.replicate (2 * n + 1) a)[idx + 1]'hidx_lt := by
              change (b :: List.replicate (2 * n + 1) a ++ [c])[idx + 1]'hidx_w = _
              rw [List.getElem_append_left hidx_lt]
            rw [hget_pref] at hget_w
            simp only [List.getElem_cons_succ, List.getElem_replicate] at hget_w
            exact hab hget_w
          rw [List.count_cons_self, List.count_eq_zero.mpr hxs_no_b]
      -- Now `u ∈ L₁∗` without `c` forces `Even (u.count a)`, while `u ∈ L₂∗` without `c` forces
      -- `u.count a ≡ u.count b (mod 2)`, contradicting `u.count b = 1`!
      have hu_in := hFi_sub u hu_Fi
      have heven : Even (u.count a) := by
        obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hu_in.1
        clear hS' hu_memS' hu_pref hu_len hu_ne hu_Fi hu_in hcount_b
        induction T with
        | nil => simp
        | cons y ys ih =>
          rw [List.flatten_cons, List.count_append]
          have hy_no_c : c ∉ y := fun hc => hc_not_u (List.mem_append_left _ hc)
          have hys_no_c : c ∉ ys.flatten := fun hc => hc_not_u (List.mem_append_right _ hc)
          have hy_even : Even (y.count a) := by
            rcases hT y (List.mem_cons_self ..) with (hy | hy) | hy
            · have hy' : y = [b, a, a] := hy
              rw [hy']; simp [hab.symm]
            · have hy' : y = [a, a] := hy
              rw [hy']; simp
            · have hy' : y = [a, c] := hy
              rw [hy'] at hy_no_c
              exact absurd (by simp) hy_no_c
          exact hy_even.add (ih (fun z hz => hT z (List.mem_cons_of_mem y hz)) hys_no_c)
      have hmod2 : (u.count a) % 2 = (u.count b) % 2 := by
        obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hu_in.2
        clear hS' hu_memS' hu_pref hu_len hu_ne hu_Fi hu_in hcount_b heven
        induction T with
        | nil => simp
        | cons y ys ih =>
          rw [List.flatten_cons, List.count_append, List.count_append]
          have hy_no_c : c ∉ y := fun hc => hc_not_u (List.mem_append_left _ hc)
          have hys_no_c : c ∉ ys.flatten := fun hc => hc_not_u (List.mem_append_right _ hc)
          have hy_mod : y.count a % 2 = y.count b % 2 := by
            rcases hT y (List.mem_cons_self ..) with (hy | hy) | hy
            · have hy' : y = [b, a] := hy
              rw [hy']; simp [hab, hab.symm]
            · have hy' : y = [a, a] := hy
              rw [hy']; simp [hab]
            · have hy' : y = [a, a, c] := hy
              rw [hy'] at hy_no_c
              exact absurd (by simp) hy_no_c
          have ih' := ih (fun z hz => hT z (List.mem_cons_of_mem y hz)) hys_no_c
          omega
      obtain ⟨r, hr⟩ := heven
      omega

/-- **Table 1 Row 3b (`main.tex:726-728`)**: for any `a : α`, `{aa}* ∈ ℒ_{(∩, *)} \ ℒ_{(·, ᶜ)}`. -/
theorem table1_row3b (a : α) :
    ({[a, a]}∗ : Language α) ∈ langClass α {Op.inter, Op.star} ∧
      ({[a, a]}∗ : Language α) ∉ langClass α {Op.concat, Op.compl} := by
  refine ⟨mem_langClass_star (by simp) (singleton_mem_langClass [a, a]), fun h => ?_⟩
  have hsf : ({List.replicate 2 a}∗ : Language α) ∈ langClass α {Op.union, Op.concat, Op.compl} :=
    langClass_mono (by intro x hx; simp at hx ⊢; tauto) h
  exact pow_kstar_notMem_starFree a (by omega) hsf

private theorem bool_submonoid_eq_top {S : Language Bool} (hS : S∗ = S)
    (h0 : [false] ∈ S) (h1 : [true] ∈ S) : S = ⊤ := by
  ext w
  simp only [mem_lang_top, iff_true]
  induction w with
  | nil => exact (kstar_eq_self_iff.mp hS).1
  | cons c cs ih =>
    have hc : [c] ∈ S := by cases c <;> assumption
    exact (kstar_eq_self_iff.mp hS).2 [c] hc cs ih

/-- **Table 1 Row 3c (`main.tex:733-739`)**: for `a ≠ b`,
`M = {a, ab}* ∩ {aa, ab, ba, bb}*` belongs to `ℒ_{(∩, *)}` and separates it from both
`ℒ_{(*, ᶜ)}` and `ℒ_{(∪, *)}`. -/
theorem table1_row3c {a b : α} (hab : a ≠ b) :
    let L₁ : Language α := {[a]} + {[a, b]}
    let L₂ : Language α := {[a, a]} + {[a, b]} + {[b, a]} + {[b, b]}
    L₁∗ ⊓ L₂∗ ∈ langClass α {Op.inter, Op.star} ∧
      L₁∗ ⊓ L₂∗ ∉ langClass α {Op.star, Op.compl} ∧
      L₁∗ ⊓ L₂∗ ∉ langClass α {Op.union, Op.star} := by
  intro L₁ L₂
  have hL₁_fin : Set.Finite (L₁ : Set (List α)) :=
    (Set.finite_singleton _).union (Set.finite_singleton _)
  have hL₂_fin : Set.Finite (L₂ : Set (List α)) :=
    (((Set.finite_singleton _).union (Set.finite_singleton _)).union
      (Set.finite_singleton _)).union (Set.finite_singleton _)
  have hmem : L₁∗ ⊓ L₂∗ ∈ langClass α {Op.inter, Op.star} :=
    mem_langClass_inter (by simp)
      (mem_langClass_star (by simp) (mem_langClass_of_finite hL₁_fin))
      (mem_langClass_star (by simp) (mem_langClass_of_finite hL₂_fin))
  -- Helper properties of `L₁∗` and `L₂∗`.
  have hL₁_head : ∀ w ∈ L₁∗, w ≠ [] → w.head? = some a := by
    intro w hw hne
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    induction S with
    | nil => exact absurd rfl hne
    | cons y ys ih =>
      rcases hS y (List.mem_cons_self ..) with hy | hy
      · have hy' : y = [a] := hy; rw [hy']; rfl
      · have hy' : y = [a, b] := hy; rw [hy']; rfl
  have hL₂_even : ∀ w ∈ L₂∗, Even w.length := by
    intro w hw
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    clear hw
    induction S with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatten_cons, List.length_append]
      have hy2 : y.length = 2 := by
        rcases hS y (List.mem_cons_self ..) with ((hy | hy) | hy) | hy <;>
          · have hy' : y = _ := hy; rw [hy']; rfl
      rw [hy2]
      exact (even_two).add (ih fun z hz => hS z (List.mem_cons_of_mem y hz))
  -- Every word `w_n = a (ab)^n a` lies in `L₁∗ ⊓ L₂∗` and is irreducible there.
  let word : ℕ → List α := fun n => a :: (List.replicate n [a, b]).flatten ++ [a]
  have hword_len : ∀ n, (word n).length = 2 * n + 2 := by
    intro n
    have hflat : (List.replicate n [a, b]).flatten.length = 2 * n := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
        simp; omega
    simp only [word, List.cons_append, List.length_cons, List.length_append, List.length_nil,
      hflat]
  have hword_mem : ∀ n, word n ∈ L₁∗ ⊓ L₂∗ := by
    intro n
    constructor
    · change ([a] ++ (List.replicate n [a, b]).flatten) ++ [a] ∈ L₁∗
      have hA : [a] ∈ L₁∗ := mem_kstar_of_mem (Or.inl rfl)
      have hAB : (List.replicate n [a, b]).flatten ∈ L₁∗ :=
        flatten_replicate_mem_kstar (Or.inr rfl) n
      exact (kstar_eq_self_iff.mp (kstar_idem L₁)).2 _
        ((kstar_eq_self_iff.mp (kstar_idem L₁)).2 _ hA _ hAB) _ hA
    · have hshift : ∀ k : ℕ, a :: (List.replicate k [a, b]).flatten ++ [a] =
          [a, a] ++ (List.replicate k [b, a]).flatten := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
          have hstep : (List.replicate m [a, b]).flatten ++ [a] =
              a :: (List.replicate m [b, a]).flatten := by
            have := congrArg List.tail ih
            simpa only [List.cons_append, List.nil_append, List.tail_cons] using this
          simp only [List.cons_append, List.nil_append, hstep]
      change a :: (List.replicate n [a, b]).flatten ++ [a] ∈ L₂∗
      rw [hshift n]
      have hAA : [a, a] ∈ L₂∗ := mem_kstar_of_mem (Or.inl (Or.inl (Or.inl rfl)))
      have hBA : (List.replicate n [b, a]).flatten ∈ L₂∗ :=
        flatten_replicate_mem_kstar (Or.inl (Or.inr rfl)) n
      exact (kstar_eq_self_iff.mp (kstar_idem L₂)).2 _ hAA _ hBA
  have hword_get : ∀ (n k : ℕ) (hk : 2 * k + 2 < (word n).length),
      (word n)[2 * k + 2]'hk = b := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [hword_len] at hk
      omega
    | succ m ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [word, List.replicate_succ, List.flatten_cons, List.cons_append,
          List.nil_append, Nat.mul_zero, Nat.zero_add]
        rfl
      | succ j =>
        have hlt_m : 2 * j + 2 < (word m).length := by
          rw [hword_len] at hk ⊢; omega
        have hget_m := ih j hlt_m
        have hcmp : (word (m + 1))[2 * (j + 1) + 2]'hk = (word m)[2 * j + 2]'hlt_m := by
          have h1 : word (m + 1) = [a, a, b] ++ (word m).drop 1 := by
            simp only [word, List.replicate_succ, List.flatten_cons, List.cons_append,
              List.nil_append, List.drop_succ_cons, List.drop_zero]
          have h2 : (word (m + 1))[2 * (j + 1) + 2]'hk =
              ([a, a, b] ++ (word m).drop 1)[2 * (j + 1) + 2]'(h1 ▸ hk) := by simp [h1]
          rw [h2, List.getElem_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil, List.getElem_drop]
          congr 1; omega
        rw [hcmp, hget_m]
  have hword_irred : ∀ n u v, u ∈ L₁∗ ⊓ L₂∗ → v ∈ L₁∗ ⊓ L₂∗ →
      u ≠ [] → v ≠ [] → u ++ v ≠ word n := by
    intro n u v hu hv hune hvne huv
    obtain ⟨r, hr⟩ := hL₂_even u hu.2
    have hulen_pos : 0 < u.length := List.length_pos_iff.mpr hune
    have hvlen_pos : 0 < v.length := List.length_pos_iff.mpr hvne
    have hsum : u.length + v.length = 2 * n + 2 := by
      have := congrArg List.length huv
      rw [List.length_append, hword_len] at this
      exact this
    have hr_pos : 1 ≤ r := by omega
    let k := r - 1
    have hulen : u.length = 2 * k + 2 := by omega
    have hlt : 2 * k + 2 < (word n).length := by rw [hword_len]; omega
    have hfirst_b : (word n)[2 * k + 2]'hlt = b := hword_get n k hlt
    have hvhead_b : v[0]'hvlen_pos = b := by
      have hget : (u ++ v)[u.length]'(by rw [List.length_append]; omega) = v[0]'hvlen_pos := by
        rw [List.getElem_append_right (le_refl _)]
        simp
      rw [← hget]
      have hidx_eq : u.length = 2 * k + 2 := hulen
      simpa only [huv, hidx_eq] using hfirst_b
    have hvhead_a : v.head? = some a := hL₁_head v hv.1 hvne
    cases v with
    | nil => exact absurd rfl hvne
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hvhead_a
      simp only [List.getElem_cons_zero] at hvhead_b
      exact hab (hvhead_a.symm.trans hvhead_b)
  -- Helper: `L₁∗ ⊓ L₂∗` is not `F∗` for any finite `F`, and not in `ℒ_{(∪, *)}`.
  have hnot_us : L₁∗ ⊓ L₂∗ ∉ langClass α {Op.union, Op.star} := by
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
    have hwm : word M ∈ F₀ + ⨆ i : Fin k, (F i)∗ := hEq ▸ hword_mem M
    rcases hwm with hw0 | hw_sup
    · have := hM₀ (word M) hw0; rw [hword_len] at this; omega
    · obtain ⟨i, hwi⟩ := Language.mem_iSup.mp hw_sup
      obtain ⟨T, hT_eq, hT_mem⟩ := Language.mem_kstar.mp hwi
      let T' := T.filter (· ≠ [])
      have hT'_flat : T'.flatten = word M := by
        rw [hT_eq]
        exact flatten_filter_ne_nil T
      cases hT' : T' with
      | nil =>
        rw [hT', List.flatten_nil] at hT'_flat
        simp [word] at hT'_flat
      | cons u us =>
        have hu_memT' : u ∈ T' := hT' ▸ List.mem_cons_self ..
        have hu_ne : u ≠ [] := of_decide_eq_true (List.mem_filter.mp hu_memT').2
        have hu_Fi : u ∈ F i := hT_mem u (List.mem_filter.mp hu_memT').1
        have hu_len : u.length ≤ M := hM i u hu_Fi
        have hu_in : u ∈ L₁∗ ⊓ L₂∗ :=
          hEq ▸ Or.inr (Language.mem_iSup.mpr ⟨i, mem_kstar_of_mem hu_Fi⟩)
        have hus_in : us.flatten ∈ L₁∗ ⊓ L₂∗ := by
          rw [hEq]
          refine Or.inr (Language.mem_iSup.mpr
            ⟨i, Language.mem_kstar.mpr ⟨us, rfl, fun z hz => ?_⟩⟩)
          have hz_memT' : z ∈ T' := hT' ▸ List.mem_cons_of_mem u hz
          exact hT_mem z (List.mem_filter.mp hz_memT').1
        have huv : u ++ us.flatten = word M := by
          simpa only [hT', List.flatten_cons] using hT'_flat
        have hus_ne : us.flatten ≠ [] := by
          intro hnil
          rw [hnil, List.append_nil] at huv
          have := congrArg List.length huv
          rw [hword_len] at this
          omega
        exact hword_irred M u us.flatten hu_in hus_in hu_ne hus_ne huv
  -- Now prove `L₁∗ ⊓ L₂∗ ∉ ℒ_{(*, ᶜ)}` by pulling back along `Bool → α`.
  have hnot_sc : L₁∗ ⊓ L₂∗ ∉ langClass α {Op.star, Op.compl} := by
    intro hsc
    let f : Bool → α := fun x => bif x then b else a
    have hf : Function.Injective f := by
      intro x y h
      cases x <;> cases y
      · rfl
      · exact absurd h hab
      · exact absurd h.symm hab
      · rfl
    have hpb : pullback f (L₁∗ ⊓ L₂∗) ∈ langClass Bool {Op.star, Op.compl} :=
      pullback_mem_langClass hf hsc
    let M' : Language Bool := pullback f (L₁∗ ⊓ L₂∗)
    have hnil_M' : [] ∈ M' := by
      rw [mem_pullback]
      exact ⟨Language.nil_mem_kstar _, Language.nil_mem_kstar _⟩
    have hf_word : ∀ n, (word n) = (List.map f (false :: (List.replicate n [false, true]).flatten ++
        [false])) := by
      intro n
      have hflat : List.map f (List.replicate n [false, true]).flatten =
          (List.replicate n [a, b]).flatten := by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, List.flatten_cons, List.map_append, ih,
            List.replicate_succ, List.flatten_cons]
          simp [f]
      simp only [word, List.cons_append, List.map_cons, List.map_append, hflat, List.map_nil, f]
      rfl
    have hinf_M' : ¬ Set.Finite (M' : Set (List Bool)) := by
      intro hfin
      let g : ℕ → List Bool := fun n => false :: (List.replicate n [false, true]).flatten ++ [false]
      have hinj : Function.Injective g := by
        intro m n h
        have hlen := congrArg (fun l => (List.map f l).length) h
        dsimp only [g] at hlen
        rw [← hf_word m, ← hf_word n, hword_len, hword_len] at hlen
        omega
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩
      change g n ∈ M'
      rw [mem_pullback, ← hf_word]
      exact hword_mem n
    have hinf_M'c : ¬ Set.Finite ((M'ᶜ : Language Bool) : Set (List Bool)) := by
      intro hfin
      have hinj : Function.Injective (fun n : ℕ => List.replicate (n + 1) true) := by
        intro m n h
        have := congrArg List.length h
        simp only [List.length_replicate] at this
        omega
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩ hmem'
      change List.replicate (n + 1) true ∈ M' at hmem'
      rw [mem_pullback, List.map_replicate] at hmem'
      have hhead := hL₁_head (List.replicate (n + 1) b) hmem'.1 (by simp)
      simp only [List.replicate_succ, List.head?_cons, Option.some.injEq] at hhead
      exact hab hhead.symm
    have h0_not : [false] ∉ M' := by
      intro h0
      rw [mem_pullback] at h0
      have hev := hL₂_even [a] h0.2
      simp at hev
    have h1_not : [true] ∉ M' := by
      intro h1
      rw [mem_pullback] at h1
      have hev := hL₂_even [b] h1.2
      simp at hev
    obtain ⟨F, hF_fin, hcase⟩ := starCompl_normalForm hpb
    rcases hcase with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq
    · exact hinf_M' (by
        change Set.Finite ((pullback f (L₁∗ ⊓ L₂∗) : Language Bool) : Set _)
        rw [hEq]
        exact hF_fin)
    · exact hinf_M'c (by
        change Set.Finite (((pullback f (L₁∗ ⊓ L₂∗))ᶜ : Language Bool) : Set _)
        rw [hEq, compl_compl]
        exact hF_fin)
    · -- Case `M' = F∗`: contradicts irreducibility of `word n` (pulled back)!
      let B := (hF_fin.toFinset.image List.length).sup id
      let g : List Bool := false :: (List.replicate B [false, true]).flatten ++ [false]
      have hg_in : g ∈ F∗ := by
        rw [← hEq, mem_pullback, ← hf_word]
        exact hword_mem B
      obtain ⟨T, hT_eq, hT_mem⟩ := Language.mem_kstar.mp hg_in
      let T' := T.filter (· ≠ [])
      have hT'_flat : T'.flatten = g := by
        rw [hT_eq]
        exact flatten_filter_ne_nil T
      cases hT' : T' with
      | nil =>
        rw [hT', List.flatten_nil] at hT'_flat
        simp [g] at hT'_flat
      | cons u us =>
        have hu_memT' : u ∈ T' := hT' ▸ List.mem_cons_self ..
        have hu_ne : u ≠ [] := of_decide_eq_true (List.mem_filter.mp hu_memT').2
        have hu_F : u ∈ F := hT_mem u (List.mem_filter.mp hu_memT').1
        have hu_len : u.length ≤ B :=
          Finset.le_sup (f := id)
            (Finset.mem_image.mpr ⟨u, hF_fin.mem_toFinset.mpr hu_F, rfl⟩)
        have hu_M' : u.map f ∈ L₁∗ ⊓ L₂∗ := mem_pullback.mp (by
          rw [hEq]; exact mem_kstar_of_mem hu_F)
        have hus_M' : (us.flatten).map f ∈ L₁∗ ⊓ L₂∗ := mem_pullback.mp (by
          rw [hEq]
          refine Language.mem_kstar.mpr ⟨us, rfl, fun z hz => ?_⟩
          have hz_memT' : z ∈ T' := hT' ▸ List.mem_cons_of_mem u hz
          exact hT_mem z (List.mem_filter.mp hz_memT').1)
        have huv : u ++ us.flatten = g := by
          simpa only [hT', List.flatten_cons] using hT'_flat
        have hg_len : g.length = 2 * B + 2 := by
          have := congrArg List.length (hf_word B)
          rw [hword_len, List.length_map] at this
          exact this.symm
        have hus_ne : us.flatten ≠ [] := by
          intro hnil
          rw [hnil, List.append_nil] at huv
          have := congrArg List.length huv
          omega
        have hmap_uv : u.map f ++ (us.flatten).map f = word B := by
          rw [← List.map_append, huv, ← hf_word]
        exact hword_irred B (u.map f) ((us.flatten).map f) hu_M' hus_M'
          (by simpa using hu_ne) (by simpa using hus_ne) hmap_uv
    · have h := hnil_M'
      change [] ∈ pullback f (L₁∗ ⊓ L₂∗) at h
      rw [hEq, mem_lang_compl] at h
      exact h (Language.nil_mem_kstar F)
    · -- Case `M' = ((F∗)ᶜ)∗`: `[false], [true] ∉ M'` implies `[false], [true] ∈ F∗`,
      -- so `F∗ = ⊤`, hence `M' = 1`, contradicting `hinf_M'`.
      have h0_in : [false] ∈ F∗ := by
        by_contra h0
        apply h0_not
        change [false] ∈ pullback f (L₁∗ ⊓ L₂∗)
        rw [hEq]
        exact mem_kstar_of_mem h0
      have h1_in : [true] ∈ F∗ := by
        by_contra h1
        apply h1_not
        change [true] ∈ pullback f (L₁∗ ⊓ L₂∗)
        rw [hEq]
        exact mem_kstar_of_mem h1
      have htop : F∗ = ⊤ := bool_submonoid_eq_top (kstar_idem F) h0_in h1_in
      have hM'_one : (((F∗)ᶜ)∗ : Language Bool) = 1 := by
        rw [htop, compl_top]
        simp
      exact hinf_M' (by
        change Set.Finite ((pullback f (L₁∗ ⊓ L₂∗) : Language Bool) : Set _)
        rw [hEq, hM'_one]
        exact Set.finite_singleton [])
    · have h := hnil_M'
      change [] ∈ pullback f (L₁∗ ⊓ L₂∗) at h
      rw [hEq, mem_lang_compl] at h
      exact h (Language.nil_mem_kstar (F∗)ᶜ)
    · -- Case `M' = ((((F∗)ᶜ)∗)ᶜ)∗`: same argument on `K = ((F∗)ᶜ)∗`.
      have h0_in : [false] ∈ ((F∗)ᶜ)∗ := by
        by_contra h0
        apply h0_not
        change [false] ∈ pullback f (L₁∗ ⊓ L₂∗)
        rw [hEq]
        exact mem_kstar_of_mem h0
      have h1_in : [true] ∈ ((F∗)ᶜ)∗ := by
        by_contra h1
        apply h1_not
        change [true] ∈ pullback f (L₁∗ ⊓ L₂∗)
        rw [hEq]
        exact mem_kstar_of_mem h1
      have htop : ((F∗)ᶜ)∗ = ⊤ := bool_submonoid_eq_top (kstar_idem _) h0_in h1_in
      have hM'_one : (((((F∗)ᶜ)∗)ᶜ)∗ : Language Bool) = 1 := by
        rw [htop, compl_top]
        simp
      exact hinf_M' (by
        change Set.Finite ((pullback f (L₁∗ ⊓ L₂∗) : Language Bool) : Set _)
        rw [hEq, hM'_one]
        exact Set.finite_singleton [])
    · have h := hnil_M'
      change [] ∈ pullback f (L₁∗ ⊓ L₂∗) at h
      rw [hEq, mem_lang_compl] at h
      exact h (Language.nil_mem_kstar ((((F∗)ᶜ)∗)ᶜ))
  exact ⟨hmem, hnot_sc, hnot_us⟩


end

end Papers.arxiv_2608_24244
