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

public import Papers.arxiv_2608_24244.ConcatHierarchy
public import Papers.arxiv_2608_24244.TwoOpStructure

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Unary Two-Operation Hierarchy and Star-Free Tools (Theorem 9)

This module formalizes the unary comparison results of Section 3.1 (`main.tex:784-840`) of
Martin Kutrib and Matthias Wendlandt, *Subregular Expressions and Their Expressive Power*
(`arXiv:2608.24244`), together with reusable star-free and cofinite lemmas used across Sections
3.1 and 4.

## Main results

* `unary_starFree_eq_fin_union_cofin`, `unary_concatCompl_eq_fin_union_cofin`: over unary
  alphabets, both `ℒ_{(·, ᶜ)}` and `ℒ_{(∪, ·, ᶜ)}` coincide with `FIN ∪ COFIN`
  (`main.tex:798-800, 1339`).
* `leftQuotient_mem_starFree`, `pow_kstar_notMem_starFree`: star-free languages are closed under
  left quotients, and `{a^k}*` (`k ≥ 2`) is not star-free over any alphabet.
* `cofinLangs_subset_concatStar`, `singleton_char_kstar_mem_concatCompl`: cofinite languages lie
  in `ℒ_{(·, *)}` and `{c}*` lies in `ℒ_{(·, ᶜ)}` over finite alphabets.
* `unary_concatCompl_ssubset_concatStar`, `unary_concatCompl_ssubset_starCompl`: strict unary
  inclusions (`main.tex:800-810`).
* `unary_nonempty_notMem_unionStar`, `unary_concatCompl_incomparable_unionStar`,
  `unary_cofin_mem_nil_subset_unionStar`: disproof of the literal unary inclusion
  `ℒ_{(·, ᶜ)} ⊂ ℒ_{(∪, *)}` (`main.tex:804-806`, Fig. 1 `main.tex:622-624`) via `a⁺ = 1ᶜ`,
  incomparability in the unary case, and the sharp repair restricting to cofinite languages
  containing `λ`.
* `unary_interStar_ssubset_unionStar`, `unary_interStar_ssubset_concatStar`,
  `unary_interStar_ssubset_starCompl`: Theorem 9 (`main.tex:819-835`).
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_24244

universe u

section UnaryTwoOp

variable {α : Type u}

/-- Every word over a unary alphabet `[Unique α]` is `List.replicate w.length default`. -/
theorem unary_eq_replicate [Unique α] (w : List α) :
    w = List.replicate w.length (default : α) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_replicate]
  exact Subsingleton.elim _ _

/-- A unary language is cofinite iff it contains all words of length `≥ N` for some `N`. -/
theorem unary_cofinite_iff [Unique α] {L : Language α} :
    Set.Finite (Lᶜ : Set (List α)) ↔
      ∃ N : ℕ, ∀ n ≥ N, List.replicate n (default : α) ∈ L := by
  constructor
  · intro hfin
    by_cases hne : (Lᶜ : Set (List α)).Nonempty
    · let S : Finset (List α) := hfin.toFinset
      let N : ℕ := (S.sup List.length) + 1
      refine ⟨N, fun n hn => ?_⟩
      by_contra hnot
      have hmem : List.replicate n (default : α) ∈ S := hfin.mem_toFinset.mpr hnot
      have hle : (List.replicate n (default : α)).length ≤ S.sup List.length :=
        Finset.le_sup (f := List.length) hmem
      simp only [List.length_replicate] at hle
      omega
    · refine ⟨0, fun n _ => ?_⟩
      by_contra hnot
      exact hne ⟨List.replicate n default, hnot⟩
  · rintro ⟨N, hN⟩
    have hsub : (Lᶜ : Set (List α)) ⊆
        (fun n => List.replicate n (default : α)) '' Set.Iio N := by
      intro w hw
      refine ⟨w.length, ?_, (unary_eq_replicate w).symm⟩
      by_contra hge
      have hge' : N ≤ w.length := by
        simp only [Set.mem_Iio, not_lt] at hge
        exact hge
      exact hw (unary_eq_replicate w ▸ hN w.length hge')
    exact ((Set.finite_Iio N).image _).subset hsub

private lemma unary_mul_fin_union_cofin [Unique α] {L₁ L₂ : Language α}
    (h₁ : Set.Finite (L₁ : Set (List α)) ∨ Set.Finite (L₁ᶜ : Set (List α)))
    (h₂ : Set.Finite (L₂ : Set (List α)) ∨ Set.Finite (L₂ᶜ : Set (List α))) :
    Set.Finite ((L₁ * L₂ : Language α) : Set (List α)) ∨
      Set.Finite (((L₁ * L₂ : Language α)ᶜ : Language α) : Set (List α)) := by
  by_cases he₁ : (L₁ : Set (List α)).Nonempty
  · by_cases he₂ : (L₂ : Set (List α)).Nonempty
    · rcases h₁ with h₁ | h₁
      · rcases h₂ with h₂ | h₂
        · exact Or.inl (h₁.image2 (· ++ ·) h₂)
        · obtain ⟨u, hu⟩ := he₁
          obtain ⟨N, hN⟩ := unary_cofinite_iff.mp h₂
          let ku := u.length
          have hku : u = List.replicate ku (default : α) := unary_eq_replicate u
          refine Or.inr (unary_cofinite_iff.mpr ⟨ku + N, fun n hn => ?_⟩)
          have heq : List.replicate n (default : α) =
              u ++ List.replicate (n - ku) default := by
            rw [hku, ← List.replicate_add]
            congr 1; omega
          rw [heq]
          exact Language.append_mem_mul hu (hN (n - ku) (by omega))
      · obtain ⟨v, hv⟩ := he₂
        obtain ⟨N, hN⟩ := unary_cofinite_iff.mp h₁
        let kv := v.length
        have hkv : v = List.replicate kv (default : α) := unary_eq_replicate v
        refine Or.inr (unary_cofinite_iff.mpr ⟨N + kv, fun n hn => ?_⟩)
        have heq : List.replicate n (default : α) =
            List.replicate (n - kv) default ++ v := by
          rw [hkv, ← List.replicate_add]
          congr 1; omega
        rw [heq]
        exact Language.append_mem_mul (hN (n - kv) (by omega)) hv
    · left
      have h0 : L₁ * L₂ = 0 := by
        ext w
        simp only [Language.mem_mul, Language.notMem_zero, iff_false, not_exists, not_and]
        intro _ _ y hy _
        exact he₂ ⟨y, hy⟩
      rw [h0]
      exact Set.finite_empty
  · left
    have h0 : L₁ * L₂ = 0 := by
      ext w
      simp only [Language.mem_mul, Language.notMem_zero, iff_false, not_exists, not_and]
      intro x hx _ _ _
      exact he₁ ⟨x, hx⟩
    rw [h0]
    exact Set.finite_empty

/-- Over a unary alphabet, star-free languages coincide with `FIN ∪ COFIN` (`main.tex:1339`). -/
theorem unary_starFree_eq_fin_union_cofin [Unique α] :
    langClass α {Op.union, Op.concat, Op.compl} = finLangs α ∪ cofinLangs α := by
  refine Set.Subset.antisymm ?_ ?_
  · intro L hL
    have hres : Set.Finite (L : Set (List α)) ∨ Set.Finite (Lᶜ : Set (List α)) :=
      langClass_induction
        (P := fun M => Set.Finite (M : Set (List α)) ∨ Set.Finite (Mᶜ : Set (List α)))
        (fun _ hM => Or.inl hM)
        (fun _ M₁ M₂ ih₁ ih₂ => by
          rcases ih₁ with h₁ | h₁
          · rcases ih₂ with h₂ | h₂
            · exact Or.inl (h₁.union h₂)
            · exact Or.inr (h₂.subset fun x hx h2 => hx (Or.inr h2))
          · exact Or.inr (h₁.subset fun x hx h1 => hx (Or.inl h1)))
        (fun h => by simp at h)
        (fun _ M ih => by
          rcases ih with h | h
          · refine Or.inr ?_
            have hcc : ((Mᶜ : Language α)ᶜ : Set (List α)) = (M : Set (List α)) :=
              Language.compl_compl M
            rw [hcc]; exact h
          · exact Or.inl h)
        (fun _ _ _ ih₁ ih₂ => unary_mul_fin_union_cofin ih₁ ih₂)
        (fun h => by simp at h)
        hL
    exact hres.elim (fun h => Or.inl (mem_finLangs_iff.mpr h))
      (fun h => Or.inr (mem_cofinLangs_iff.mpr h))
  · rw [← langClass_union_compl_eq_fin_union_cofin]
    exact langClass_mono (by intro x hx; simp at hx ⊢; tauto)

/-- Over a unary alphabet, `ℒ_{(·, ᶜ)} = FIN ∪ COFIN` (`main.tex:798-800`). -/
theorem unary_concatCompl_eq_fin_union_cofin [Unique α] :
    langClass α {Op.concat, Op.compl} = finLangs α ∪ cofinLangs α := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← unary_starFree_eq_fin_union_cofin]
    exact langClass_mono (by intro x hx; simp at hx ⊢; tauto)
  · rintro L (hL | hL)
    · exact mem_langClass_of_finite (mem_finLangs_iff.mp hL)
    · rw [← Language.compl_compl L]
      exact mem_langClass_compl (by simp) (mem_langClass_of_finite (mem_cofinLangs_iff.mp hL))

/-- `ℒ_{(∪, ·, ᶜ)}` is closed under Brzozowski left quotients `w ↦ x :: w`. -/
theorem leftQuotient_mem_starFree (x : α) {L : Language α}
    (hL : L ∈ langClass α {Op.union, Op.concat, Op.compl}) :
    ({ w : List α | x :: w ∈ L } : Language α) ∈
      langClass α {Op.union, Op.concat, Op.compl} := by
  obtain ⟨e, rfl⟩ := mem_langClass_iff.mp hL
  clear hL
  induction e with
  | lit F =>
    rw [SubregularExpr.eval_lit]
    exact mem_langClass_of_finite
      (F.finite_toSet.preimage fun _ _ _ _ h => (List.cons.inj h).2)
  | union _ e₁ e₂ ih₁ ih₂ =>
    rw [SubregularExpr.eval_union]
    exact mem_langClass_union (by simp) ih₁ ih₂
  | inter h => exact absurd h (by simp)
  | star h => exact absurd h (by simp)
  | compl _ e₁ ih =>
    rw [SubregularExpr.eval_compl]
    exact mem_langClass_compl (by simp) ih
  | concat _ e₁ e₂ ih₁ ih₂ =>
    rw [SubregularExpr.eval_concat]
    have he₂ : e₂.eval ∈ langClass α {Op.union, Op.concat, Op.compl} :=
      mem_langClass_iff.mpr ⟨e₂, rfl⟩
    let d₁ : Language α := { w : List α | x :: w ∈ e₁.eval }
    let d₂ : Language α := { w : List α | x :: w ∈ e₂.eval }
    by_cases hnil : [] ∈ e₁.eval
    · have hEq : ({ w : List α | x :: w ∈ e₁.eval * e₂.eval } : Language α) =
          d₁ * e₂.eval + d₂ := by
        ext w
        constructor
        · intro hw
          obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hw
          cases u with
          | nil =>
            right
            have hwv : x :: w = v := by simpa only [List.nil_append] using huv.symm
            change x :: w ∈ e₂.eval
            rw [hwv]
            exact hv
          | cons c cs =>
            left
            simp only [List.cons_append, List.cons.injEq] at huv
            refine Language.mem_mul.mpr ⟨cs, ?_, v, hv, huv.2⟩
            change x :: cs ∈ e₁.eval
            rw [← huv.1]
            exact hu
        · rintro (hw | hw)
          · obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
            exact Language.mem_mul.mpr ⟨x :: u, hu, v, hv, rfl⟩
          · exact Language.mem_mul.mpr ⟨[], hnil, x :: w, hw, rfl⟩
      rw [hEq]
      exact mem_langClass_union (by simp) (mem_langClass_concat (by simp) ih₁ he₂) ih₂
    · have hEq : ({ w : List α | x :: w ∈ e₁.eval * e₂.eval } : Language α) =
          d₁ * e₂.eval := by
        ext w
        constructor
        · intro hw
          obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hw
          cases u with
          | nil => exact absurd hu hnil
          | cons c cs =>
            simp only [List.cons_append, List.cons.injEq] at huv
            refine Language.mem_mul.mpr ⟨cs, ?_, v, hv, huv.2⟩
            change x :: cs ∈ e₁.eval
            rw [← huv.1]
            exact hu
        · intro hw
          obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
          exact Language.mem_mul.mpr ⟨x :: u, hu, v, hv, rfl⟩
      rw [hEq]
      exact mem_langClass_concat (by simp) ih₁ he₂

/-- For any alphabet `α`, any symbol `a : α`, and any `k ≥ 2`, `{a^k}*` is not in
`ℒ_{(∪, ·, ᶜ)}` (and in particular not in `ℒ_{(·, ᶜ)}` or `Cslib.Language.IsStarFree`). -/
theorem pow_kstar_notMem_starFree (a : α) {k : ℕ} (hk : 2 ≤ k) :
    ({List.replicate k a}∗ : Language α) ∉ langClass α {Op.union, Op.concat, Op.compl} := by
  intro hmem
  let f : Unit → α := fun _ => a
  have hf : Function.Injective f := fun _ _ _ => rfl
  have hpb : pullback f ({List.replicate k a}∗ : Language α) ∈
      langClass Unit {Op.union, Op.concat, Op.compl} :=
    pullback_mem_langClass hf hmem
  rw [unary_starFree_eq_fin_union_cofin] at hpb
  have hmem_iff : ∀ n : ℕ, List.replicate n () ∈ pullback f ({List.replicate k a}∗ : Language α) ↔
      k ∣ n := by
    intro n
    rw [mem_pullback, List.map_replicate]
    constructor
    · intro h
      obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp h
      have hlen : n = (S.map List.length).sum := by
        have := congrArg List.length hS
        simpa only [List.length_replicate, List.length_flatten] using this
      rw [hlen]
      clear hS hlen
      induction S with
      | nil => exact dvd_zero k
      | cons y ys ih =>
        rw [List.map_cons, List.sum_cons]
        have hy : y = List.replicate k a := hSmem y (List.mem_cons_self ..)
        rw [hy, List.length_replicate]
        exact dvd_add (dvd_refl k) (ih fun z hz => hSmem z (List.mem_cons_of_mem y hz))
    · rintro ⟨m, rfl⟩
      rw [replicate_mul_eq_flatten_replicate a k m]
      exact flatten_replicate_mem_kstar rfl m
  rcases hpb with hfin | hcofin
  · have hinj : Function.Injective (fun m : ℕ => List.replicate (k * m) ()) := by
      intro m n h
      have := congrArg List.length h
      simp only [List.length_replicate] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Set.infinite_range_of_injective hinj
      ((mem_finLangs_iff.mp hfin).subset
        (by rintro _ ⟨m, rfl⟩; exact (hmem_iff (k * m)).mpr ⟨m, rfl⟩))
  · obtain ⟨N, hN⟩ := unary_cofinite_iff.mp (mem_cofinLangs_iff.mp hcofin)
    have hdvd : k ∣ (k * N + 1) := (hmem_iff (k * N + 1)).mp (hN (k * N + 1) (by nlinarith))
    have h1 : k ∣ 1 := (Nat.dvd_add_right ⟨N, rfl⟩).mp hdvd
    have hle : k ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one h1
    omega

/-- Every cofinite language over a finite alphabet belongs to `ℒ_{(·, *)}`. -/
theorem cofinLangs_subset_concatStar [Finite α] :
    cofinLangs α ⊆ langClass α {Op.concat, Op.star} := by
  classical
  cases nonempty_fintype α
  intro L hL
  have hLfin : Set.Finite (Lᶜ : Set (List α)) := mem_cofinLangs_iff.mp hL
  let S : Finset (List α) := hLfin.toFinset
  let N : ℕ := S.sup List.length + 1
  have hNpos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hlarge : ∀ w : List α, N ≤ w.length → w ∈ L := fun w hw => by
    by_contra hnot
    have hmem : w ∈ S := hLfin.mem_toFinset.mpr hnot
    have hle : w.length ≤ S.sup List.length := Finset.le_sup (f := List.length) hmem
    omega
  have hfin_len : ∀ m : ℕ, Set.Finite { w : List α | w.length < m } := by
    intro m
    have hsub : { w : List α | w.length < m } ⊆
        ⋃ (k : Fin m), Set.range (fun f : Fin k.1 → α => List.ofFn f) := by
      intro w hw
      refine Set.mem_iUnion.mpr ⟨⟨w.length, hw⟩, ?_⟩
      exact ⟨fun i => w[i], List.ofFn_getElem⟩
    exact (Set.finite_iUnion fun k : Fin m => Set.finite_range _).subset hsub
  let F : Language α := { w : List α | w ∈ L ∧ w.length < 2 * N }
  let B : Language α := { w : List α | N ≤ w.length ∧ w.length < 2 * N }
  have hF_fin : Set.Finite (F : Set (List α)) :=
    (hfin_len (2 * N)).subset fun _ h => h.2
  have hB_fin : Set.Finite (B : Set (List α)) :=
    (hfin_len (2 * N)).subset fun _ h => h.2
  have hEq : L = F * B∗ := by
    apply le_antisymm
    · intro w hw
      induction hlen : w.length using Nat.strong_induction_on generalizing w with
      | _ n ih =>
        by_cases hlt : n < 2 * N
        · rw [← List.append_nil w]
          exact Language.append_mem_mul ⟨hw, hlen ▸ hlt⟩ (Language.nil_mem_kstar B)
        · let u := w.take (n - N)
          let v := w.drop (n - N)
          have huv : u ++ v = w := List.take_append_drop (n - N) w
          have hulen : u.length = n - N := by
            simp only [u, List.length_take, hlen]; omega
          have hvlen : v.length = N := by
            simp only [v, List.length_drop, hlen]; omega
          have huL : u ∈ L := hlarge u (by omega)
          have hu_mem : u ∈ F * B∗ := ih u.length (by omega) (w := u) huL rfl
          obtain ⟨f, hf, s, hs, hfs⟩ := Language.mem_mul.mp hu_mem
          have hvB : v ∈ B := ⟨by omega, by omega⟩
          rw [← huv, ← hfs, List.append_assoc]
          exact Language.append_mem_mul hf
            ((kstar_eq_self_iff.mp (kstar_idem B)).2 s hs v (mem_kstar_of_mem hvB))
    · intro w hw
      obtain ⟨f, hf, s, hs, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hs
      cases T with
      | nil =>
        rw [List.flatten_nil, List.append_nil]
        exact hf.1
      | cons y ys =>
        have hyB : y ∈ B := hT y (List.mem_cons_self ..)
        apply hlarge
        simp only [List.length_append, List.flatten_cons]
        have := hyB.1
        omega
  rw [hEq]
  exact mem_langClass_concat (by simp) (mem_langClass_of_finite hF_fin)
    (mem_langClass_star (by simp) (mem_langClass_of_finite hB_fin))

/-- Helper: `{[c]}∗` belongs to `ℒ_{(·, ᶜ)}` over any finite alphabet `α`. -/
theorem singleton_char_kstar_mem_concatCompl [Finite α] (c : α) :
    ({[c]}∗ : Language α) ∈ langClass α {Op.concat, Op.compl} := by
  classical
  cases nonempty_fintype α
  let other : Language α := { w : List α | ∃ d : α, d ≠ c ∧ w = [d] }
  have hother_fin : Set.Finite (other : Set (List α)) := by
    have hsub : Set.Subset (other : Set (List α)) ((fun d : α => [d]) '' Set.univ) := by
      rintro _ ⟨d, _, rfl⟩; exact ⟨d, trivial, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  have hEq : ({[c]}∗ : Language α) = (⊤ * other * ⊤)ᶜ := by
    ext w
    rw [mem_lang_compl]
    constructor
    · intro hw hmul
      obtain ⟨u, hu, _, _, rfl⟩ := Language.mem_mul.mp hmul
      obtain ⟨_, _, y, ⟨d, hdc, rfl⟩, rfl⟩ := Language.mem_mul.mp hu
      obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp hw
      have hd_in : d ∈ S.flatten := by
        rw [← hS]
        simp only [List.mem_append, List.mem_singleton, true_or, or_true]
      obtain ⟨z, hz, hdz⟩ := List.mem_flatten.mp hd_in
      have hz' : z = [c] := hSmem z hz
      rw [hz', List.mem_singleton] at hdz
      exact hdc hdz
    · intro hnot
      have hall : ∀ d ∈ w, d = c := by
        intro d hd
        by_contra hdc
        obtain ⟨u, v, rfl⟩ := List.append_of_mem hd
        apply hnot
        have h1 : u ++ [d] ∈ ⊤ * other :=
          Language.append_mem_mul (mem_lang_top u) ⟨d, hdc, rfl⟩
        have h2 : (u ++ [d]) ++ v ∈ ⊤ * other * ⊤ :=
          Language.append_mem_mul h1 (mem_lang_top v)
        simpa only [List.append_assoc, List.singleton_append] using h2
      have hwrep : w = List.replicate w.length c := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_replicate]
        exact hall w[i] (List.getElem_mem hi)
      rw [hwrep, show w.length = 1 * w.length by omega, replicate_mul_eq_flatten_replicate]
      exact flatten_replicate_mem_kstar rfl w.length
  rw [hEq]
  exact mem_langClass_compl (by simp)
    (mem_langClass_concat (by simp)
      (mem_langClass_concat (by simp) (top_mem_langClass (by simp))
        (mem_langClass_of_finite hother_fin))
      (top_mem_langClass (by simp)))

/-- Unary inclusion `ℒ_{(·, ᶜ)} ⊂ ℒ_{(·, *)}` (`main.tex:800-802`). -/
theorem unary_concatCompl_ssubset_concatStar [Unique α] :
    langClass α {Op.concat, Op.compl} ⊂ langClass α {Op.concat, Op.star} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · rw [unary_concatCompl_eq_fin_union_cofin]
    rintro L (hfin | hcofin)
    · exact mem_langClass_of_finite (mem_finLangs_iff.mp hfin)
    · exact cofinLangs_subset_concatStar hcofin
  · let a : α := default
    have hmem : ({[a, a]}∗ : Language α) ∈ langClass α {Op.concat, Op.compl} := by
      rw [hEq]
      exact mem_langClass_star (by simp) (singleton_mem_langClass [a, a])
    exact pow_kstar_notMem_starFree a (k := 2) (le_refl 2)
      (langClass_mono (by intro x hx; simp at hx ⊢; tauto) hmem)

/-- Unary inclusion `ℒ_{(·, ᶜ)} ⊂ ℒ_{(*, ᶜ)}` (`main.tex:808-810`). -/
theorem unary_concatCompl_ssubset_starCompl [Unique α] :
    langClass α {Op.concat, Op.compl} ⊂ langClass α {Op.star, Op.compl} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · rw [unary_concatCompl_eq_fin_union_cofin]
    rintro L (hfin | hcofin)
    · exact mem_langClass_of_finite (mem_finLangs_iff.mp hfin)
    · rw [← Language.compl_compl L]
      exact mem_langClass_compl (by simp)
        (mem_langClass_of_finite (mem_cofinLangs_iff.mp hcofin))
  · let a : α := default
    have hmem : ({[a, a]}∗ : Language α) ∈ langClass α {Op.concat, Op.compl} := by
      rw [hEq]
      exact mem_langClass_star (by simp) (singleton_mem_langClass [a, a])
    exact pow_kstar_notMem_starFree a (k := 2) (le_refl 2)
      (langClass_mono (by intro x hx; simp at hx ⊢; tauto) hmem)

/-- **Disproof of literal unary `ℒ_{(·, ᶜ)} ⊂ ℒ_{(∪, *)}`** (`main.tex:804-806`, Fig. 1
`main.tex:622-624`): over a unary alphabet, `a⁺ = (1 : Language α)ᶜ` is cofinite (hence in
`ℒ_{(·, ᶜ)}`), yet `a⁺ ∉ ℒ_{(∪, *)}` because every infinite language in `ℒ_{(∪, *)}` contains
the empty word `λ`. -/
theorem unary_nonempty_notMem_unionStar [Unique α] :
    ((1 : Language α)ᶜ ∈ langClass α {Op.concat, Op.compl}) ∧
      ((1 : Language α)ᶜ ∉ langClass α {Op.union, Op.star}) := by
  refine ⟨mem_langClass_compl (by simp) one_mem_langClass, fun hmem => ?_⟩
  have hinf : ¬ Set.Finite (((1 : Language α)ᶜ : Language α) : Set (List α)) := by
    intro hfin
    let f : ℕ → List α := fun n => List.replicate (n + 1) default
    have hinj : Function.Injective f := by
      intro m n h
      have := congrArg List.length h
      simp only [f, List.length_replicate] at this
      omega
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩ h1
    have hnil : List.replicate (n + 1) (default : α) = [] := (Language.mem_one _).mp h1
    simp only [List.replicate_succ, reduceCtorEq] at hnil
  have hnil : [] ∈ (1 : Language α)ᶜ := nil_mem_of_infinite_mem_unionStar hmem hinf
  exact hnil Language.nil_mem_one

/-- Over a unary alphabet, `ℒ_{(·, ᶜ)}` and `ℒ_{(∪, *)}` are in fact pairwise incomparable
(contrasting with `main.tex:804-806`). -/
theorem unary_concatCompl_incomparable_unionStar [Unique α] :
    ¬ (langClass α {Op.concat, Op.compl} ⊆ langClass α {Op.union, Op.star}) ∧
      ¬ (langClass α {Op.union, Op.star} ⊆ langClass α {Op.concat, Op.compl}) := by
  refine ⟨fun hsub => unary_nonempty_notMem_unionStar.2 (hsub unary_nonempty_notMem_unionStar.1),
    fun hsub => ?_⟩
  let a : α := default
  have hmem : ({[a, a]}∗ : Language α) ∈ langClass α {Op.concat, Op.compl} :=
    hsub (mem_langClass_star (by simp) (singleton_mem_langClass [a, a]))
  exact pow_kstar_notMem_starFree a (k := 2) (le_refl 2)
    (langClass_mono (by intro x hx; simp at hx ⊢; tauto) hmem)

/-- **Sharp repair of `main.tex:804-806`**: over a unary alphabet, every cofinite language
containing `λ` belongs to `ℒ_{(∪, *)}`. -/
theorem unary_cofin_mem_nil_subset_unionStar [Unique α] {L : Language α}
    (hcofin : L ∈ cofinLangs α) (hnil : [] ∈ L) :
    L ∈ langClass α {Op.union, Op.star} := by
  obtain ⟨N₀, hN₀⟩ := unary_cofinite_iff.mp (mem_cofinLangs_iff.mp hcofin)
  let N : ℕ := max N₀ 1
  have hN : ∀ n ≥ N, List.replicate n (default : α) ∈ L :=
    fun n hn => hN₀ n (le_trans (le_max_left N₀ 1) hn)
  have hNpos : 1 ≤ N := le_max_right N₀ 1
  let F₀ : Language α := { w : List α | w ∈ L ∧ w.length < N }
  let B : Language α := { w : List α | N ≤ w.length ∧ w.length < 2 * N }
  have hF₀_fin : Set.Finite (F₀ : Set (List α)) := by
    have hsub : Set.Subset (F₀ : Set (List α))
        ((fun n => List.replicate n (default : α)) '' Set.Iio N) := by
      intro w hw
      exact ⟨w.length, hw.2, (unary_eq_replicate w).symm⟩
    exact ((Set.finite_Iio N).image _).subset hsub
  have hB_fin : Set.Finite (B : Set (List α)) := by
    have hsub : Set.Subset (B : Set (List α))
        ((fun n => List.replicate n (default : α)) '' Set.Iio (2 * N)) := by
      intro w hw
      exact ⟨w.length, hw.2, (unary_eq_replicate w).symm⟩
    exact ((Set.finite_Iio (2 * N)).image _).subset hsub
  have hEq : L = F₀ + B∗ := by
    apply le_antisymm
    · intro w hw
      by_cases hlt : w.length < N
      · exact Or.inl ⟨hw, hlt⟩
      · right
        have hge : N ≤ w.length := by omega
        clear hlt
        induction hlen : w.length using Nat.strong_induction_on generalizing w with
        | _ n ih =>
          by_cases h2 : n < 2 * N
          · exact mem_kstar_of_mem ⟨by omega, by omega⟩
          · let u := List.replicate (n - N) (default : α)
            let v := List.replicate N (default : α)
            have hwuv : w = u ++ v := by
              rw [unary_eq_replicate w, hlen, ← List.replicate_add]
              congr 1; omega
            have hu : u ∈ B∗ := ih (n - N) (by omega) (w := u) (hN (n - N) (by omega))
              (by simp [u]; omega) (by simp [u])
            have hv : v ∈ B∗ := mem_kstar_of_mem ⟨by simp [v], by simp [v]; omega⟩
            rw [hwuv]
            exact (kstar_eq_self_iff.mp (kstar_idem B)).2 u hu v hv
    · intro w hw
      rcases hw with hw | hw
      · exact hw.1
      · obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hw
        cases T with
        | nil =>
          rw [List.flatten_nil]
          exact hnil
        | cons y ys =>
          have hyB : y ∈ B := hT y (List.mem_cons_self ..)
          rw [unary_eq_replicate (y :: ys).flatten]
          apply hN
          simp only [List.flatten_cons, List.length_append]
          have := hyB.1
          omega
  rw [hEq]
  exact mem_langClass_union (by simp) (mem_langClass_of_finite hF₀_fin)
    (mem_langClass_star (by simp) (mem_langClass_of_finite hB_fin))

/-- **Theorem 9 (part 1, `main.tex:819-835`)**: for unary languages, `ℒ_{(∩, *)} ⊂ ℒ_{(∪, *)}`. -/
theorem unary_interStar_ssubset_unionStar [Unique α] :
    langClass α {Op.inter, Op.star} ⊂ langClass α {Op.union, Op.star} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · intro L hL
    rcases mem_interStar_unary_iff.mp hL with hfin | ⟨F, hF, rfl⟩
    · exact mem_langClass_of_finite hfin
    · exact mem_langClass_star (by simp) (mem_langClass_of_finite hF)
  · let a : α := default
    have hnot := not_unionStar_normalForm_literal a
    have hmem : ({[a]} + {[a, a]}∗ : Language α) ∈ langClass α {Op.inter, Op.star} := by
      rw [hEq]
      exact hnot.1
    have hsub := kstar_eq_self_of_infinite_mem_interStar hmem hnot.2.1
    have hcontra : ∃ (k : ℕ) (M : Fin k → Language α),
        ({[a]} + {[a, a]}∗ : Language α) = ⨆ i, (M i)∗ := by
      refine ⟨1, fun _ => {[a]} + {[a, a]}∗, ?_⟩
      ext x
      rw [Language.mem_iSup]
      exact ⟨fun hx => ⟨0, hsub.symm ▸ hx⟩, fun ⟨_, hi⟩ => hsub ▸ hi⟩
    exact hnot.2.2 hcontra

/-- **Theorem 9 (part 2, `main.tex:819-835`)**: for unary languages, `ℒ_{(∩, *)} ⊂ ℒ_{(·, *)}`. -/
theorem unary_interStar_ssubset_concatStar [Unique α] :
    langClass α {Op.inter, Op.star} ⊂ langClass α {Op.concat, Op.star} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · intro L hL
    rcases mem_interStar_unary_iff.mp hL with hfin | ⟨F, hF, rfl⟩
    · exact mem_langClass_of_finite hfin
    · exact mem_langClass_star (by simp) (mem_langClass_of_finite hF)
  · have hmem : (1 : Language α)ᶜ ∈ langClass α {Op.inter, Op.star} := by
      rw [hEq]
      exact cofinLangs_subset_concatStar (by
        have hcc : (((1 : Language α)ᶜ : Language α)ᶜ : Set (List α)) =
            ((1 : Language α) : Set (List α)) := Language.compl_compl 1
        rw [mem_cofinLangs_iff, hcc]
        exact Set.finite_singleton [])
    have hinf : ¬ Set.Finite (((1 : Language α)ᶜ : Language α) : Set (List α)) := by
      intro hfin
      have hinj : Function.Injective (fun n : ℕ => List.replicate (n + 1) (default : α)) := by
        intro m n h
        have := congrArg List.length h
        simp only [List.length_replicate] at this
        omega
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩ h1
      have hnil : List.replicate (n + 1) (default : α) = [] := (Language.mem_one _).mp h1
      simp only [List.replicate_succ, reduceCtorEq] at hnil
    have hsub := kstar_eq_self_of_infinite_mem_interStar hmem hinf
    have hnil : [] ∈ (1 : Language α)ᶜ := hsub ▸ Language.nil_mem_kstar _
    exact hnil Language.nil_mem_one

/-- **Theorem 9 (part 3, `main.tex:819-835`)**: for unary languages, `ℒ_{(∩, *)} ⊂ ℒ_{(*, ᶜ)}`. -/
theorem unary_interStar_ssubset_starCompl [Unique α] :
    langClass α {Op.inter, Op.star} ⊂ langClass α {Op.star, Op.compl} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · intro L hL
    rcases mem_interStar_unary_iff.mp hL with hfin | ⟨F, hF, rfl⟩
    · exact mem_langClass_of_finite hfin
    · exact mem_langClass_star (by simp) (mem_langClass_of_finite hF)
  · have hmem : (1 : Language α)ᶜ ∈ langClass α {Op.inter, Op.star} := by
      rw [hEq]
      exact mem_langClass_compl (by simp) one_mem_langClass
    have hinf : ¬ Set.Finite (((1 : Language α)ᶜ : Language α) : Set (List α)) := by
      intro hfin
      have hinj : Function.Injective (fun n : ℕ => List.replicate (n + 1) (default : α)) := by
        intro m n h
        have := congrArg List.length h
        simp only [List.length_replicate] at this
        omega
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩ h1
      have hnil : List.replicate (n + 1) (default : α) = [] := (Language.mem_one _).mp h1
      simp only [List.replicate_succ, reduceCtorEq] at hnil
    have hsub := kstar_eq_self_of_infinite_mem_interStar hmem hinf
    have hnil : [] ∈ (1 : Language α)ᶜ := hsub ▸ Language.nil_mem_kstar _
    exact hnil Language.nil_mem_one

end UnaryTwoOp

end Papers.arxiv_2608_24244
