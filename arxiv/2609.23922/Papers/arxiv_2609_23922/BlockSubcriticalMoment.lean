module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.BlockSubcriticalSat

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sym

/-!
# Subcritical Lower Bounds: Limiting Unordered-Multiset Moment (Step 2)

This module formalizes Step 2 of `\label{prop:lower2}` ($h\alpha > 1$, $0 < \beta < 1$,
$\beta \le \alpha$) from Jae Oh Woo's paper *"Rényi stability of $B_h$ sets: a two-order phase
diagram and sharp deletion principles"* (`arXiv:2609.23922`), proving
$M_\alpha(U_h(Y^{(q_N)}_{F,N})) \to \mathfrak{M}_{\alpha,\beta,D,h}$ along `blockSatQ F β D`.

## Main declarations

* `Papers.arxiv_2609_23922.tendsto_realRenyiMoment_blockSatQ`:
  convergence $M_\alpha(U_h(Y^{(q_N)}_{F,N})) \to \mathfrak{M}_{\alpha,\beta,D,h}$.

## Source correspondence

* `\label{sec:supcrit}` (Step 2 of `\label{prop:lower2}`), `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

section MomentConvergenceStepTwo

private lemma tupleMultiplicity_replicate' {G : Type*} (h : ℕ) (x : G) :
    tupleMultiplicity (Sym.replicate h x) = 1 := by
  have hsub : Subsingleton { a : Fin h → G // tupleToSym h a = Sym.replicate h x } :=
    ⟨fun a b ↦ Subtype.ext (funext fun i ↦ by
      have ha : a.1 i ∈ Sym.replicate h x := by
        have hmem := (mem_tupleToSym_iff a.1 (a.1 i)).mpr ⟨i, rfl⟩
        rw [a.2] at hmem; exact hmem
      have hb : b.1 i ∈ Sym.replicate h x := by
        have hmem := (mem_tupleToSym_iff b.1 (b.1 i)).mpr ⟨i, rfl⟩
        rw [b.2] at hmem; exact hmem
      rcases eq_or_ne h 0 with rfl | _
      · exact Fin.elim0 i
      · exact (Sym.mem_replicate.mp ha).2.trans (Sym.mem_replicate.mp hb).2.symm)⟩
  have hrep : tupleToSym h (fun _ : Fin h ↦ x) = Sym.replicate h x := by
    apply Sym.ext
    change (↑(List.ofFn fun _ : Fin h ↦ x) : Multiset G) = ↑(Sym.replicate h x)
    rw [List.ofFn_const, Multiset.coe_replicate, Sym.coe_replicate]
  have hne : Nonempty { a : Fin h → G // tupleToSym h a = Sym.replicate h x } :=
    ⟨⟨fun _ ↦ x, hrep⟩⟩
  exact Nat.card_unique

private def lightPart {L : Type*} {h : ℕ} (u : Sym (Option L) h) : Multiset L :=
  (u : Multiset (Option L)).filterMap id

private lemma count_none_add_card_filterMap {L : Type*} [DecidableEq L]
    (m : Multiset (Option L)) :
    Multiset.count none m + (m.filterMap id).card = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rcases a with _ | x
    · rw [Multiset.count_cons_self, Multiset.filterMap_cons_none _ _ rfl, Multiset.card_cons]
      omega
    · have hne : (none : Option L) ≠ some x := by simp
      rw [Multiset.count_cons_of_ne hne, Multiset.filterMap_cons_some id _ _ rfl,
        Multiset.card_cons, Multiset.card_cons]; omega

private lemma multiset_eq_replicate_add_map_some {L : Type*} [DecidableEq L]
    (m : Multiset (Option L)) :
    m = Multiset.replicate (Multiset.count none m) none + (m.filterMap id).map some := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rcases a with _ | x
    · rw [Multiset.count_cons_self, Multiset.filterMap_cons_none _ _ rfl, Multiset.replicate_succ,
        Multiset.cons_add]
      exact congrArg (none ::ₘ ·) ih
    · have hne : (none : Option L) ≠ some x := by simp
      rw [Multiset.count_cons_of_ne hne, Multiset.filterMap_cons_some id _ _ rfl,
        Multiset.map_cons, Multiset.add_cons]
      exact congrArg (some x ::ₘ ·) ih

private lemma filterMap_replicate_add_map_some {L : Type*} (k : ℕ) (t : Multiset L) :
    (Multiset.replicate k (none : Option L) + t.map some).filterMap id = t := by
  have h1 : (Multiset.replicate k (none : Option L)).filterMap id = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Multiset.replicate_succ, Multiset.filterMap_cons_none _ _ rfl, ih]
  have h2 : (t.map (some : L → Option L)).filterMap id = t := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih => rw [Multiset.map_cons, Multiset.filterMap_cons_some id _ _ rfl, ih]
  rw [Multiset.filterMap_add, h1, h2, zero_add]

private lemma tupleMultiplicity_of_nodup_light {L : Type*} {h l : ℕ}
    (_hl : l ≤ h) (T : Finset L) (hT : T.card = l) (u : Sym (Option L) h)
    (hu : (u : Multiset (Option L)) = Multiset.replicate (h - l) none + T.1.map some) :
    tupleMultiplicity u = Nat.descFactorial h l := by
  classical
  let e : Fin l ≃ T := (T.equivFinOfCardEq hT).symm
  have hmem_some : ∀ x : L, some x ∈ u ↔ x ∈ T := fun x ↦ by
    change some x ∈ (u : Multiset (Option L)) ↔ x ∈ T
    rw [hu]
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_map, Option.some.injEq]
    refine ⟨fun hm ↦ ?_, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
    rcases hm with ⟨_, hne⟩ | ⟨y, hy, rfl⟩
    · simp at hne
    · exact hy
  have hcount_some : ∀ x ∈ T, Multiset.count (some x) (u : Multiset (Option L)) = 1 :=
    fun x hx ↦ by
      rw [hu, Multiset.count_add, Multiset.count_replicate,
        ite_eq_right_iff.mpr (fun hne ↦ by simp at hne), zero_add,
        Multiset.count_map_eq_count' some T.1 (Option.some_injective L),
        Multiset.nodup_iff_count_eq_one.mp T.nodup x hx]
  have hex (a : { a : Fin h → Option L // tupleToSym h a = u }) (j : Fin l) :
      ∃! i : Fin h, a.1 i = some (e j).1 := by
    have ha_coe : (↑(List.ofFn a.1) : Multiset (Option L)) = (u : Multiset (Option L)) :=
      congrArg Sym.toMultiset a.2
    have hcnt1 : Multiset.count (some (e j).1) (↑(List.ofFn a.1) : Multiset (Option L)) = 1 := by
      rw [ha_coe]; exact hcount_some (e j).1 (e j).2
    rw [Multiset.coe_count, List.count_ofFn] at hcnt1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcnt1
    have hi_mem : i ∈ Finset.univ.filter fun k : Fin h ↦ a.1 k = some (e j).1 := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi_mem).2, fun i' hi' ↦ ?_⟩
    have hi'_mem : i' ∈ ({i} : Finset (Fin h)) := by
      rw [← hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
    exact Finset.mem_singleton.mp hi'_mem
  let toEmb (a : { a : Fin h → Option L // tupleToSym h a = u }) : Fin l ↪ Fin h :=
    ⟨fun j ↦ (hex a j).choose, fun j₁ j₂ heq ↦ by
      have h1 := (hex a j₁).choose_spec.1
      have h2 := (hex a j₂).choose_spec.1
      dsimp only at heq
      rw [heq] at h1
      exact e.injective (Subtype.ext (Option.some.inj (h1.symm.trans h2)))⟩
  have htoEmb (a : { a : Fin h → Option L // tupleToSym h a = u }) (j : Fin l) :
      a.1 (toEmb a j) = some (e j).1 := (hex a j).choose_spec.1
  let invMap (f : Fin l ↪ Fin h) : { a : Fin h → Option L // tupleToSym h a = u } := by
    let a : Fin h → Option L := fun i ↦
      if hi : ∃ j : Fin l, f j = i then some (e hi.choose).1 else none
    refine ⟨a, Sym.ext ?_⟩
    change (↑(List.ofFn a) : Multiset (Option L)) = (u : Multiset (Option L))
    rw [hu]
    refine Multiset.ext.mpr fun x ↦ ?_
    rcases x with _ | y
    · have ha_none : ∀ i : Fin h, a i = none ↔ i ∉ Finset.univ.image f := fun i ↦ by
        dsimp only [a]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        split_ifs with hi
        · exact ⟨fun hno ↦ by simp at hno, fun hni ↦ False.elim (hni hi)⟩
        · exact ⟨fun _ ↦ hi, fun _ ↦ rfl⟩
      have h0 : Multiset.count (none : Option L) (T.1.map some) = 0 :=
        Multiset.count_eq_zero.mpr fun hm ↦ by
          obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp hm; simp at hz
      rw [Multiset.count_add, Multiset.count_replicate,
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn rfl)), h0, add_zero,
        Multiset.coe_count, List.count_ofFn]
      have hflt : (Finset.univ.filter fun i : Fin h ↦ a i = none) =
          Finset.univ \ Finset.univ.image f := by
        ext i; simp [ha_none]
      rw [hflt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_image_of_injective _ f.injective, Finset.card_univ,
        Fintype.card_fin]
    · rw [Multiset.count_add, Multiset.count_replicate,
        ite_eq_right_iff.mpr (fun hne ↦ by simp at hne), zero_add,
        Multiset.count_map_eq_count' some T.1 (Option.some_injective L),
        Multiset.coe_count, List.count_ofFn]
      by_cases hy : y ∈ T
      · rw [Multiset.nodup_iff_count_eq_one.mp T.nodup y hy]
        let j₀ : Fin l := e.symm ⟨y, hy⟩
        have hej₀ : (e j₀).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
        have hfilt : (Finset.univ.filter fun i : Fin h ↦ a i = some y) = {f j₀} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
          · dsimp only [a] at hi
            split_ifs at hi with hex'
            have heq : hex'.choose = j₀ :=
              e.injective (Subtype.ext ((Option.some.inj hi).trans hej₀.symm))
            exact (heq ▸ hex'.choose_spec).symm
          · subst hi; dsimp only [a]
            have hex' : ∃ j : Fin l, f j = f j₀ := ⟨j₀, rfl⟩
            simp only [hex', ↓reduceDIte, f.injective hex'.choose_spec, hej₀]
        rw [hfilt, Finset.card_singleton]
      · rw [Multiset.count_eq_zero.mpr (by simpa using hy : y ∉ T.1), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro i _ hi; apply hy
        dsimp only [a] at hi; split_ifs at hi with hex'
        exact Option.some.inj hi ▸ (e hex'.choose).2
  have hinv_apply (f : Fin l ↪ Fin h) (i : Fin h) :
      (invMap f).1 i = if hi : ∃ j : Fin l, f j = i then some (e hi.choose).1 else none := rfl
  have hequiv : { a : Fin h → Option L // tupleToSym h a = u } ≃ (Fin l ↪ Fin h) :=
    ⟨toEmb, invMap, fun a ↦ Subtype.ext (funext fun i ↦ by
      rw [hinv_apply]
      by_cases hi : ∃ j : Fin l, toEmb a j = i
      · obtain ⟨j, hj⟩ := hi
        split_ifs with hex'
        · have heq_j : hex'.choose = j := (toEmb a).injective (hex'.choose_spec.trans hj.symm)
          have hspec : a.1 (toEmb a j) = some (e j).1 := htoEmb a j
          rw [hj] at hspec
          rw [heq_j, hspec]
        · exact False.elim (hex' ⟨j, hj⟩)
      · simp only [hi, ↓reduceDIte]
        cases ha_i : a.1 i with
        | none => rfl
        | some y =>
          exfalso
          have hy_u : some y ∈ u := by
            have hm := (mem_tupleToSym_iff a.1 (some y)).mpr ⟨i, ha_i⟩
            rw [a.2] at hm; exact hm
          have hyT : y ∈ T := (hmem_some y).mp hy_u
          let j : Fin l := e.symm ⟨y, hyT⟩
          have hspec : a.1 (toEmb a j) = some (e j).1 := htoEmb a j
          have hej : (e j).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyT⟩)
          rw [hej] at hspec
          have hcnt1 := hcount_some y hyT
          have ha_coe : (↑(List.ofFn a.1) : Multiset (Option L)) = (u : Multiset (Option L)) :=
            congrArg Sym.toMultiset a.2
          rw [← ha_coe, Multiset.coe_count, List.count_ofFn] at hcnt1
          obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcnt1
          have hi_mem : i ∈ ({k₀} : Finset (Fin h)) := by
            rw [← hk₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_i⟩
          have hj_mem : toEmb a j ∈ ({k₀} : Finset (Fin h)) := by
            rw [← hk₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec⟩
          have hi_eq : i = k₀ := Finset.mem_singleton.mp hi_mem
          have hj_eq : toEmb a j = k₀ := Finset.mem_singleton.mp hj_mem
          exact hi ⟨j, hj_eq.trans hi_eq.symm⟩),
    fun f ↦ by
      ext j
      have hspec : (invMap f).1 (toEmb (invMap f) j) = some (e j).1 := htoEmb (invMap f) j
      rw [hinv_apply] at hspec
      by_cases hex' : ∃ j' : Fin l, f j' = toEmb (invMap f) j
      · have hspec' : some (e hex'.choose).1 = some (e j).1 := by
          simpa [hex'] using hspec
        have hjeq := e.injective (Subtype.ext (Option.some.inj hspec'))
        exact congrArg Fin.val (hjeq ▸ hex'.choose_spec).symm
      · simp [hex'] at hspec⟩
  rw [tupleMultiplicity_def, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma tendsto_choose_div_pow (K l : ℕ) (hK : 1 ≤ K) :
    Filter.Tendsto (fun N : ℕ ↦ (Nat.choose (K * N) l : ℝ) / ((K : ℝ) * N) ^ l)
      Filter.atTop (nhds (1 / (l.factorial : ℝ))) := by
  have hdesc : ∀ l : ℕ, Filter.Tendsto
      (fun N : ℕ ↦ (Nat.descFactorial (K * N) l : ℝ) / ((K : ℝ) * N) ^ l)
      Filter.atTop (nhds 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hfac_lim : Filter.Tendsto (fun N : ℕ ↦ 1 - (m : ℝ) / ((K : ℝ) * N))
          Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun N : ℕ ↦ (m : ℝ) / ((K : ℝ) * N)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.const_mul_atTop hK_pos tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub h0
      have hmul := ih.mul hfac_lim
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (m + 1)] with N hN
      have hKN_ge : m ≤ K * N := le_trans (by omega) (Nat.le_mul_of_pos_left N hK)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hKN_pos : (0 : ℝ) < (K : ℝ) * N := mul_pos hK_pos hN_pos
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hKN_ge, Nat.cast_mul, pow_succ]
      field_simp [hKN_pos.ne', hK_pos.ne', hN_pos.ne']
  have hdiv := (hdesc l).div_const (l.factorial : ℝ)
  refine hdiv.congr fun N ↦ ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac_ne : (l.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos l)).ne'
  field_simp [hfac_ne]

/-- Step 2 of `\label{prop:lower2}`: along the budget-saturated sequence `blockSatQ F β D`, the
unordered-$h$-multiset Rényi moment converges to `blockLimMoment α β D h`. -/
theorem tendsto_realRenyiMoment_blockSatQ {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD : 0 < D) :
    Filter.Tendsto
      (fun N : ℕ ↦ if hN : 1 ≤ N then
        realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN (blockSatQ F β D N)) h)
        else 0)
      Filter.atTop (nhds (blockLimMoment α β D h)) := by
  have hα0 : 0 < α := hβ0.trans_le hβα
  have hq_lim := tendsto_blockSatQ_zero F hF hβ0 hβ1 hD
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  rcases lt_trichotomy α 1 with hα_lt | rfl | hα_gt
  · let L : ℝ := Real.exp ((1 - β) * D) - 1
    have hL_pos : 0 < L := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hβ1) hD))
    let q_fn : ℕ → ℝ := blockSatQ F β D
    have hinf_lim : Filter.Tendsto
        (fun N : ℕ ↦ ((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α)
        Filter.atTop (nhds (if α = β then L else 0)) := by
      have hrat := tendsto_blockSatQ_ratio F hF hβ0 hβ1 hD
      have hrat_pow : Filter.Tendsto
          (fun N : ℕ ↦ (q_fn N / (L ^ (1 / β) * ((F.card : ℝ) * N) ^ (-((1 - β) / β)))) ^ α)
          Filter.atTop (nhds 1) := by
        have hct := (Real.continuous_rpow_const hα0.le).continuousAt (x := 1) |>.tendsto
        rw [Real.one_rpow] at hct
        exact hct.comp hrat
      have hpow_M : Filter.Tendsto
          (fun N : ℕ ↦ L ^ (α / β) * ((F.card : ℝ) * N) ^ (1 - α / β))
          Filter.atTop (nhds (if α = β then L else 0)) := by
        by_cases hαβ : α = β
        · subst hαβ
          simp only [ite_true, div_self hβ0.ne', Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
          exact tendsto_const_nhds
        · rw [ite_eq_right_iff.mpr fun hn ↦ False.elim (hαβ hn)]
          have hlt_exp : 0 < α / β - 1 := sub_pos.mpr ((one_lt_div hβ0).mpr (lt_of_le_of_ne hβα
            (Ne.symm hαβ)))
          have hm : Filter.Tendsto (fun N : ℕ ↦ ((F.card : ℝ) * N) ^ (-(α / β - 1)))
              Filter.atTop (nhds 0) :=
            (tendsto_rpow_neg_atTop hlt_exp).comp
              (Filter.Tendsto.const_mul_atTop hF_pos tendsto_natCast_atTop_atTop)
          simpa [neg_sub] using hm.const_mul (L ^ (α / β))
      have hmul := hrat_pow.mul hpow_M
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, _⟩
      have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N := mul_pos hF_pos (Nat.cast_pos.mpr hN1)
      have hexp1 : (1 - β) / β * α = α / β - α := by field_simp [hβ0.ne']
      rw [Real.div_rpow hq0.le (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hFN_pos.le _),
        ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hFN_pos.le, one_div_mul_eq_div,
        neg_mul, hexp1, Real.rpow_neg hFN_pos.le]
      field_simp [(Real.rpow_pos_of_pos hL_pos _).ne']
      have hexp2 : α * (1 - β) / β + (β - α) / β = 1 - α := by field_simp [hβ0.ne']; ring
      rw [mul_assoc (q_fn N ^ α), ← Real.rpow_add hFN_pos, hexp2, mul_comm (q_fn N ^ α)]
    have hsum_lim : Filter.Tendsto (fun N : ℕ ↦
        ∑ l ∈ Finset.range (h + 1),
          ((Nat.choose (F.card * N) l : ℝ) / ((F.card : ℝ) * N) ^ l) *
            (Nat.descFactorial h l : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
            (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l)
        Filter.atTop (nhds (blockLimMoment α β D h)) := by
      have hlim_sum := tendsto_finsetSum (Finset.range (h + 1)) fun l _ ↦ by
        have hc := tendsto_choose_div_pow F.card l hF.card_pos
        have h1q : Filter.Tendsto (fun N : ℕ ↦ (1 - q_fn N) ^ ((h - l : ℕ) * α))
            Filter.atTop (nhds 1) := by
          have h0 : (1 - (0 : ℝ)) ^ ((h - l : ℕ) * α) = 1 := by simp
          have hct := (Real.continuous_rpow_const (q := ((h - l : ℕ) : ℝ) * α)
            (by positivity)).continuousAt (x := 1 - (0 : ℝ)) |>.tendsto
          rw [h0] at hct
          exact hct.comp (tendsto_const_nhds.sub hq_lim)
        exact (((hc.mul_const ((Nat.descFactorial h l : ℝ) ^ α)).mul h1q).mul (hinf_lim.pow l))
      refine hlim_sum.trans_eq (congrArg nhds ?_)
      rw [blockLimMoment_def]; split_ifs with hαβ
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [L]; rw [mul_one, one_div]; ring
      · rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun l _ ↦ by
          rw [zero_pow (Nat.succ_ne_zero l), mul_zero]), zero_add]
        simp
    have hdup_lim : Filter.Tendsto (fun N : ℕ ↦
        ∑ l ∈ Finset.range (h + 1), if l ≤ 1 then (0 : ℝ) else
          (l : ℝ) ^ h * (h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
            ((F.card : ℝ) * N) ^ (-1 : ℝ) *
            (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l)
        Filter.atTop (nhds 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range (h + 1))]
      refine tendsto_finsetSum (Finset.range (h + 1)) fun l _ ↦ ?_
      by_cases hl1 : l ≤ 1
      · simp [hl1]
      · simp only [hl1, ite_false]
        have h1q : Filter.Tendsto (fun N : ℕ ↦ (1 - q_fn N) ^ ((h - l : ℕ) * α))
            Filter.atTop (nhds 1) := by
          have h0' : (1 - (0 : ℝ)) ^ ((h - l : ℕ) * α) = 1 := by simp
          have hct := (Real.continuous_rpow_const (q := ((h - l : ℕ) : ℝ) * α)
            (by positivity)).continuousAt (x := 1 - (0 : ℝ)) |>.tendsto
          rw [h0'] at hct
          exact hct.comp (tendsto_const_nhds.sub hq_lim)
        have hinv : Filter.Tendsto (fun N : ℕ ↦ ((F.card : ℝ) * N) ^ (-1 : ℝ))
            Filter.atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop zero_lt_one).comp
            (Filter.Tendsto.const_mul_atTop hF_pos tendsto_natCast_atTop_atTop)
        simpa using ((((tendsto_const_nhds.mul h1q).mul hinv).mul (hinf_lim.pow l)))
    have hmain_eq : ∀ᶠ N : ℕ in Filter.atTop,
        (if hN : 1 ≤ N then
          realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN (q_fn N)) h) else 0) ≥
        ∑ l ∈ Finset.range (h + 1),
          ((Nat.choose (F.card * N) l : ℝ) / ((F.card : ℝ) * N) ^ l) *
            (Nat.descFactorial h l : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
            (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l ∧
        (if hN : 1 ≤ N then
          realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN (q_fn N)) h) else 0) ≤
        (∑ l ∈ Finset.range (h + 1),
          ((Nat.choose (F.card * N) l : ℝ) / ((F.card : ℝ) * N) ^ l) *
            (Nat.descFactorial h l : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
            (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l) +
        ∑ l ∈ Finset.range (h + 1), if l ≤ 1 then (0 : ℝ) else
          (l : ℝ) ^ h * (h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
            ((F.card : ℝ) * N) ^ (-1 : ℝ) *
            (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      simp only [hN1, ↓reduceDIte]
      rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, hq1⟩
      have h1q_nn : 0 ≤ 1 - q_fn N := sub_nonneg.mpr hq1.le
      have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N := mul_pos hF_pos (Nat.cast_pos.mpr hN1)
      have hr_nn : 0 ≤ q_fn N / ((F.card : ℝ) * N) := div_nonneg hq0.le hFN_pos.le
      rw [blockWeightPMF_eq_of_mem_Icc F hF B hN1 hq0.le hq1.le,
        realRenyiMoment_multisetLaw_separatedBlockPMF hh hF hFM hB hN1 hq0.le hq1.le hα0]
      let LType := ↥F × Fin N
      let Opt := Option LType
      let lval (u : Sym Opt h) : ℕ := h - Multiset.count none (u : Multiset Opt)
      have hlval_lt (u : Sym Opt h) : lval u ∈ Finset.range (h + 1) := by
        have hle : Multiset.count none (u : Multiset Opt) ≤ h :=
          (Multiset.count_le_card none (u : Multiset Opt)).trans_eq u.2
        exact Finset.mem_range.mpr (by dsimp only [lval]; omega)
      have hpart : (∑ u : Sym Opt h,
          ((tupleMultiplicity u : ℝ) * (1 - q_fn N) ^ (Multiset.count none (u : Multiset Opt)) *
            (q_fn N / (F.card * N)) ^ (h - Multiset.count none (u : Multiset Opt))) ^ α) =
          ∑ l ∈ Finset.range (h + 1),
            ((∑ u ∈ Finset.univ.filter fun u : Sym Opt h ↦ lval u = l ∧ (lightPart u).Nodup,
              ((tupleMultiplicity u : ℝ) * (1 - q_fn N) ^ (h - l) *
                (q_fn N / (F.card * N)) ^ l) ^ α) +
            (∑ u ∈ Finset.univ.filter fun u : Sym Opt h ↦ lval u = l ∧ ¬ (lightPart u).Nodup,
              ((tupleMultiplicity u : ℝ) * (1 - q_fn N) ^ (h - l) *
                (q_fn N / (F.card * N)) ^ l) ^ α)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun u _ ↦ hlval_lt u)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hdisj : Disjoint
            (Finset.univ.filter fun u : Sym Opt h ↦ lval u = l ∧ (lightPart u).Nodup)
            (Finset.univ.filter fun u : Sym Opt h ↦ lval u = l ∧ ¬ (lightPart u).Nodup) :=
          Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ h2.2 h1.2
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_congr (by ext u; simp only [Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]; tauto) fun u hu ↦ ?_
        have hlu : lval u = l := by
          simp only [Finset.mem_union, Finset.mem_filter] at hu
          rcases hu with ⟨_, hlu, _⟩ | ⟨_, hlu, _⟩ <;> exact hlu
        have hc_le : Multiset.count none (u : Multiset Opt) ≤ h :=
          (Multiset.count_le_card none (u : Multiset Opt)).trans_eq u.2
        have hlh : l ≤ h := by dsimp only [lval] at hlu; omega
        rw [show Multiset.count none (u : Multiset Opt) = h - l by dsimp only [lval] at hlu; omega,
          show h - (h - l) = l by omega]
      have hnodup_eq (l : ℕ) (hl : l ∈ Finset.range (h + 1)) :
          (∑ u ∈ Finset.univ.filter fun u : Sym Opt h ↦ lval u = l ∧ (lightPart u).Nodup,
            ((tupleMultiplicity u : ℝ) * (1 - q_fn N) ^ (h - l) *
              (q_fn N / (F.card * N)) ^ l) ^ α) =
          ((Nat.choose (F.card * N) l : ℝ) / ((F.card : ℝ) * N) ^ l) *
            (Nat.descFactorial h l : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
            (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l := by
        have hlh : l ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        let S_nd := Finset.univ.filter fun u : Sym Opt h ↦ lval u = l ∧ (lightPart u).Nodup
        let emb (T : { T : Finset LType // T ∈ (Finset.univ : Finset LType).powersetCard l }) :
            Sym Opt h :=
          ⟨Multiset.replicate (h - l) none + T.1.1.map some,
            by simp [(Finset.mem_powersetCard.mp T.2).2, Nat.sub_add_cancel hlh]⟩
        have hemb_inj : Function.Injective emb := fun T₁ T₂ heq ↦ by
          have hm := congrArg (fun u : Sym Opt h ↦ (u : Multiset Opt).filterMap id) heq
          change (Multiset.replicate (h - l) none + T₁.1.1.map some).filterMap id =
            (Multiset.replicate (h - l) none + T₂.1.1.map some).filterMap id at hm
          rw [filterMap_replicate_add_map_some, filterMap_replicate_add_map_some] at hm
          exact Subtype.ext (Finset.val_injective hm)
        have hS_eq : S_nd = ((Finset.univ : Finset LType).powersetCard l).attach.image emb := by
          ext u
          simp only [S_nd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun ⟨hlu, hnd⟩ ↦ ?_, ?_⟩
          · let T : Finset LType := ⟨lightPart u, hnd⟩
            have hTcard : T.card = l := by
              have hc := count_none_add_card_filterMap (u : Multiset Opt)
              have huc : (u : Multiset Opt).card = h := u.2
              change (lightPart u).card = l
              rw [huc] at hc; dsimp only [lval, lightPart] at hlu ⊢; omega
            refine ⟨⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩,
              Finset.mem_attach _ _, Sym.ext ?_⟩
            have hc := count_none_add_card_filterMap (u : Multiset Opt)
            have huc : (u : Multiset Opt).card = h := u.2
            rw [huc] at hc; dsimp only [lval, lightPart, emb] at hlu ⊢
            change Multiset.replicate (h - l) none + (lightPart u).map some = (u : Multiset Opt)
            rw [show h - l = Multiset.count none (u : Multiset Opt) by omega]
            exact (multiset_eq_replicate_add_map_some (u : Multiset Opt)).symm
          · rintro ⟨⟨T, hT⟩, _, rfl⟩
            have hTcard := (Finset.mem_powersetCard.mp hT).2
            have hfp : lightPart (emb ⟨T, hT⟩) = T.1 := filterMap_replicate_add_map_some _ _
            refine ⟨?_, hfp ▸ T.nodup⟩
            have hc := count_none_add_card_filterMap (emb ⟨T, hT⟩ : Multiset Opt)
            have huc : (emb ⟨T, hT⟩ : Multiset Opt).card = h := (emb ⟨T, hT⟩).2
            rw [huc] at hc
            have hcard_l : (lightPart (emb ⟨T, hT⟩)).card = l := by rw [hfp]; exact hTcard
            dsimp only [lval, lightPart] at hcard_l ⊢; omega
        have hcard_S : S_nd.card = Nat.choose (F.card * N) l := by
          rw [hS_eq, Finset.card_image_of_injective _ hemb_inj, Finset.card_attach,
            Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
            Fintype.card_fin]
        have hterm (u : Sym Opt h) (hu : u ∈ S_nd) :
            ((tupleMultiplicity u : ℝ) * (1 - q_fn N) ^ (h - l) *
              (q_fn N / (F.card * N)) ^ l) ^ α =
            (Nat.descFactorial h l : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
              (q_fn N / (F.card * N)) ^ ((l : ℝ) * α) := by
          rw [hS_eq, Finset.mem_image] at hu
          obtain ⟨⟨T, hT⟩, _, rfl⟩ := hu
          rw [tupleMultiplicity_of_nodup_light hlh T (Finset.mem_powersetCard.mp hT).2 _ rfl,
            Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1q_nn _))
              (pow_nonneg hr_nn _),
            Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg h1q_nn _),
            ← Real.rpow_natCast (1 - q_fn N), ← Real.rpow_mul h1q_nn,
            ← Real.rpow_natCast (q_fn N / (F.card * N)), ← Real.rpow_mul hr_nn]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_S]
        have hl_pow : ((F.card : ℝ) * N) ^ l * (q_fn N / ((F.card : ℝ) * N)) ^ ((l : ℝ) * α) =
            (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l := by
          rw [Real.div_rpow hq0.le hFN_pos.le]
          conv_rhs =>
            rw [mul_pow, ← Real.rpow_natCast (((F.card : ℝ) * N) ^ (1 - α)),
              ← Real.rpow_mul hFN_pos.le, ← Real.rpow_natCast (q_fn N ^ α),
              ← Real.rpow_mul hq0.le]
          rw [← Real.rpow_natCast ((F.card : ℝ) * N),
            div_eq_mul_inv, mul_comm ((q_fn N) ^ ((l : ℝ) * α)),
            ← Real.rpow_neg hFN_pos.le, ← mul_assoc, ← Real.rpow_add hFN_pos,
            show (l : ℝ) + -((l : ℝ) * α) = (1 - α) * l by ring, mul_comm (l : ℝ) α]
        calc (Nat.choose (F.card * N) l : ℝ) *
              ((Nat.descFactorial h l : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                (q_fn N / (F.card * N)) ^ ((l : ℝ) * α))
            = ((Nat.choose (F.card * N) l : ℝ) / ((F.card : ℝ) * N) ^ l) *
                (Nat.descFactorial h l : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                (((F.card : ℝ) * N) ^ l * (q_fn N / (F.card * N)) ^ ((l : ℝ) * α)) := by
              field_simp [(pow_pos hFN_pos l).ne']
          _ = _ := by rw [hl_pow]
      have hdup_le (l : ℕ) (_ : l ∈ Finset.range (h + 1)) :
          (∑ u ∈ Finset.univ.filter fun u : Sym Opt h ↦ lval u = l ∧ ¬ (lightPart u).Nodup,
            ((tupleMultiplicity u : ℝ) * (1 - q_fn N) ^ (h - l) *
              (q_fn N / (F.card * N)) ^ l) ^ α) ≤
          if l ≤ 1 then (0 : ℝ) else
            (l : ℝ) ^ h * (h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
              ((F.card : ℝ) * N) ^ (-1 : ℝ) *
              (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l := by
        by_cases hl1 : l ≤ 1
        · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hl1)]
          have hemp : (Finset.univ.filter fun u : Sym Opt h ↦
              lval u = l ∧ ¬ (lightPart u).Nodup) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro u _ ⟨hlu, hnd⟩; apply hnd
            rw [Multiset.nodup_iff_count_le_one]; intro x
            have hcard_l : (lightPart u).card = l := by
              have hc := count_none_add_card_filterMap (u : Multiset Opt)
              have huc : (u : Multiset Opt).card = h := u.2
              rw [huc] at hc; dsimp only [lval, lightPart] at hlu ⊢; omega
            exact (Multiset.count_le_card x _).trans (hcard_l ▸ hl1)
          rw [hemp, Finset.sum_empty]
        · rw [ite_eq_right_iff.mpr fun hn ↦ False.elim (hl1 hn)]
          have hl2 : 2 ≤ l := by omega
          let S_dup := Finset.univ.filter fun u : Sym Opt h ↦ lval u = l ∧ ¬ (lightPart u).Nodup
          let enc (p : (Fin (l - 1) → LType) × (Fin h → Option (Fin (l - 1)))) : Sym Opt h :=
            tupleToSym h fun i ↦ (p.2 i).map p.1
          have hS_sub : S_dup ⊆ Finset.univ.image enc := by
            intro u hu
            obtain ⟨hlu, hnd⟩ := (Finset.mem_filter.mp hu).2
            have hcard_l : (lightPart u).card = l := by
              have hc := count_none_add_card_filterMap (u : Multiset Opt)
              have huc : (u : Multiset Opt).card = h := u.2
              rw [huc] at hc; dsimp only [lval, lightPart] at hlu ⊢; omega
            have hlt_fs : (lightPart u).toFinset.card < l := by
              rw [← hcard_l]
              exact lt_of_le_of_ne (Multiset.toFinset_card_le _)
                (fun heq ↦ hnd ((Multiset.toFinset_card_eq_card_iff_nodup).mp heq))
            have hne_fs : (lightPart u).toFinset.Nonempty := by
              obtain ⟨x, hx⟩ :=
                Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (lightPart u).card)
              exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
            obtain ⟨x₀, _⟩ := hne_fs
            let b : Fin (l - 1) → LType := fun j ↦
              if hj : j.1 < (lightPart u).toFinset.card
              then ((lightPart u).toFinset.equivFin.symm ⟨j.1, hj⟩).1
              else x₀
            have hb_surj : ∀ x ∈ lightPart u, ∃ j : Fin (l - 1), b j = x := fun x hx ↦ by
              let k := (lightPart u).toFinset.equivFin ⟨x, Multiset.mem_toFinset.mpr hx⟩
              have hk_lt : k.1 < l - 1 := by omega
              refine ⟨⟨k.1, hk_lt⟩, ?_⟩
              dsimp only [b]; simp only [k.2, ↓reduceDIte]
              exact congrArg Subtype.val
                ((lightPart u).toFinset.equivFin.symm_apply_apply
                  ⟨x, Multiset.mem_toFinset.mpr hx⟩)
            obtain ⟨a, ha⟩ : ∃ a : Fin h → Opt, tupleToSym h a = u := by
              have hpos : 0 < tupleMultiplicity u :=
                Nat.lt_of_lt_of_le zero_lt_one (tupleMultiplicity_pos u)
              rw [tupleMultiplicity_def, Nat.card_pos_iff] at hpos
              rcases hpos with ⟨⟨a, ha⟩, _⟩; exact ⟨a, ha⟩
            let c : Fin h → Option (Fin (l - 1)) := fun i ↦
              if hx : ∃ j : Fin (l - 1), some (b j) = a i then some hx.choose else none
            refine Finset.mem_image.mpr ⟨(b, c), Finset.mem_univ _, ?_⟩
            rw [← ha]; exact congrArg (tupleToSym h) (funext fun i ↦ by
              dsimp only [c]
              split_ifs with hx
              · exact hx.choose_spec
              · cases hai : a i with
                | none => rfl
                | some x =>
                  exfalso
                  have hmem : some x ∈ (u : Multiset Opt) := by
                    have hm := (mem_tupleToSym_iff a (some x)).mpr ⟨i, hai⟩
                    rw [ha] at hm; exact hm
                  obtain ⟨j, hj⟩ := hb_surj x
                    ((Multiset.mem_filterMap id (u : Multiset Opt)).mpr ⟨some x, hmem, rfl⟩)
                  exact hx ⟨j, by rw [hj, hai]⟩)
          have hcard_dup : S_dup.card ≤ l ^ h * (F.card * N) ^ (l - 1) := by
            refine (Finset.card_le_card hS_sub).trans (Finset.card_image_le.trans ?_)
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_option,
              Fintype.card_fin, Fintype.card_fin, show l - 1 + 1 = l by omega, mul_comm]
          have hpt_le (u : Sym Opt h) :
              ((tupleMultiplicity u : ℝ) * (1 - q_fn N) ^ (h - l) *
                (q_fn N / (F.card * N)) ^ l) ^ α ≤
              (h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                (q_fn N / (F.card * N)) ^ ((l : ℝ) * α) := by
            have hfac : (tupleMultiplicity u : ℝ) ≤ h.factorial :=
              Nat.cast_le.mpr (tupleMultiplicity_le_factorial u)
            rw [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1q_nn _))
                (pow_nonneg hr_nn _),
              Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg h1q_nn _),
              ← Real.rpow_natCast (1 - q_fn N), ← Real.rpow_mul h1q_nn,
              ← Real.rpow_natCast (q_fn N / (F.card * N)), ← Real.rpow_mul hr_nn]
            gcongr
          calc ∑ u ∈ S_dup, ((tupleMultiplicity u : ℝ) * (1 - q_fn N) ^ (h - l) *
                (q_fn N / (F.card * N)) ^ l) ^ α
              ≤ ∑ _u ∈ S_dup, ((h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                  (q_fn N / (F.card * N)) ^ ((l : ℝ) * α)) :=
                Finset.sum_le_sum fun u _ ↦ hpt_le u
            _ = (S_dup.card : ℝ) * ((h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                  (q_fn N / (F.card * N)) ^ ((l : ℝ) * α)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((l ^ h * (F.card * N) ^ (l - 1) : ℕ) : ℝ) *
                  ((h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                    (q_fn N / (F.card * N)) ^ ((l : ℝ) * α)) :=
                mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard_dup) (by positivity)
            _ = (l : ℝ) ^ h * (h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                  ((F.card : ℝ) * N) ^ (-1 : ℝ) *
                  (((F.card : ℝ) * N) ^ (1 - α) * (q_fn N) ^ α) ^ l := by
                push_cast
                rw [Real.div_rpow hq0.le hFN_pos.le, Real.rpow_neg_one,
                  show ((F.card : ℝ) * N) ^ (l - 1) = ((F.card : ℝ) * N) ^ l *
                    ((F.card : ℝ) * N)⁻¹ by
                    conv_rhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
                    field_simp [hFN_pos.ne']]
                conv_rhs =>
                  rw [mul_pow, ← Real.rpow_natCast (((F.card : ℝ) * N) ^ (1 - α)),
                    ← Real.rpow_mul hFN_pos.le, ← Real.rpow_natCast (q_fn N ^ α),
                    ← Real.rpow_mul hq0.le]
                rw [← Real.rpow_natCast ((F.card : ℝ) * N) l]
                have hpow_l : ((F.card : ℝ) * N) ^ (l : ℝ) / ((F.card : ℝ) * N) ^ ((l : ℝ) * α) =
                    ((F.card : ℝ) * N) ^ ((1 - α) * (l : ℝ)) := by
                  rw [← Real.rpow_sub hFN_pos]; congr 1; ring
                have hq_c : (q_fn N) ^ (α * (l : ℝ)) = (q_fn N) ^ ((l : ℝ) * α) := by
                  rw [mul_comm]
                rw [hq_c]
                calc (l : ℝ) ^ h * (((F.card : ℝ) * N) ^ (l : ℝ) * ((F.card : ℝ) * N)⁻¹) *
                      ((h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                        ((q_fn N) ^ ((l : ℝ) * α) / ((F.card : ℝ) * N) ^ ((l : ℝ) * α)))
                    = (l : ℝ) ^ h * (h.factorial : ℝ) ^ α * (1 - q_fn N) ^ ((h - l : ℕ) * α) *
                        ((F.card : ℝ) * N)⁻¹ *
                        ((((F.card : ℝ) * N) ^ (l : ℝ) / ((F.card : ℝ) * N) ^ ((l : ℝ) * α)) *
                          (q_fn N) ^ ((l : ℝ) * α)) := by ring
                  _ = _ := by rw [hpow_l]
      rw [hpart]
      refine ⟨Finset.sum_le_sum fun l hl ↦ ?_, ?_⟩
      · rw [hnodup_eq l hl]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
      · rw [Finset.sum_add_distrib]
        exact add_le_add (Finset.sum_le_sum fun l hl ↦ (hnodup_eq l hl).le)
          (Finset.sum_le_sum fun l hl ↦ hdup_le l hl)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_lim
      (by simpa using hsum_lim.add hdup_lim) (hmain_eq.mono fun _ h ↦ h.1)
      (hmain_eq.mono fun _ h ↦ h.2)
  · have hαβ : (1 : ℝ) ≠ β := hβ1.ne'
    rw [blockLimMoment_def, ite_eq_right_iff.mpr fun hn ↦ False.elim (hαβ hn)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    simp only [hN1, ↓reduceDIte]
    rw [realRenyiMoment_def, renyiMoment_def,
      tsum_congr fun u ↦ by rw [ENNReal.rpow_one], PMF.tsum_coe, ENNReal.toReal_one]
  · have hαβ : α ≠ β := (hβ1.trans hα_gt).ne'
    rw [blockLimMoment_def, ite_eq_right_iff.mpr fun hn ↦ False.elim (hαβ hn)]
    have hlb_lim : Filter.Tendsto (fun N : ℕ ↦ (1 - blockSatQ F β D N) ^ ((h : ℝ) * α))
        Filter.atTop (nhds 1) := by
      have h0 : (1 - (0 : ℝ)) ^ ((h : ℝ) * α) = 1 := by simp
      have hct := (Real.continuous_rpow_const (q := (h : ℝ) * α) (by positivity)).continuousAt
        (x := 1 - (0 : ℝ)) |>.tendsto
      rw [h0] at hct
      exact hct.comp (tendsto_const_nhds.sub hq_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      simp only [hN1, ↓reduceDIte]
      rcases Set.mem_Ioo.mp (blockSatQ_mem_Ioo F β D N) with ⟨hq0, hq1⟩
      have h1q_nn : 0 ≤ 1 - blockSatQ F β D N := sub_nonneg.mpr hq1.le
      have hr_nn : 0 ≤ blockSatQ F β D N / ((F.card : ℝ) * N) :=
        div_nonneg hq0.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [blockWeightPMF_eq_of_mem_Icc F hF B hN1 hq0.le hq1.le,
        realRenyiMoment_multisetLaw_separatedBlockPMF hh hF hFM hB hN1 hq0.le hq1.le hα0]
      let Opt := Option (↥F × Fin N)
      let u0 : Sym Opt h := Sym.replicate h none
      have hterm_eq : (1 - blockSatQ F β D N) ^ ((h : ℝ) * α) =
          ((tupleMultiplicity u0 : ℝ) *
            (1 - blockSatQ F β D N) ^ Multiset.count none (u0 : Multiset Opt) *
            (blockSatQ F β D N / (F.card * N)) ^
              (h - Multiset.count none (u0 : Multiset Opt))) ^ α := by
        dsimp only [u0]
        rw [tupleMultiplicity_replicate', Sym.coe_replicate, Multiset.count_replicate,
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn rfl)),
          Nat.sub_self, Nat.cast_one, one_mul, pow_zero, mul_one,
          ← Real.rpow_natCast (1 - blockSatQ F β D N), ← Real.rpow_mul h1q_nn]
      rw [hterm_eq]
      exact Finset.single_le_sum (f := fun u : Sym Opt h ↦
        ((tupleMultiplicity u : ℝ) *
          (1 - blockSatQ F β D N) ^ Multiset.count none (u : Multiset Opt) *
          (blockSatQ F β D N / (F.card * N)) ^
            (h - Multiset.count none (u : Multiset Opt))) ^ α)
        (fun u _ ↦ by positivity) (Finset.mem_univ u0)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      simp only [hN1, ↓reduceDIte]
      rw [realRenyiMoment_def]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (renyiMoment_le_one_of_one_lt _ hα_gt)

end MomentConvergenceStepTwo

end Papers.arxiv_2609_23922
end
