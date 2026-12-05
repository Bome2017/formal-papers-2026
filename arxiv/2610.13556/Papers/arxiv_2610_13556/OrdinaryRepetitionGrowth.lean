module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.OrdinaryRepetition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Growth and Slope Comparison Under Repetition

Formalization of **Theorem 4.9(b)** (, lines 1159–1161 and
1216–1231) of Jiang, Jiang, Li, Wang, and Zhang (`arXiv:2610.13556`): equating the
profile-preserving minimum repair distance on $mG$ with `intRepairCost G k (wordCounts W)`,
proving linear growth $|B(mG) - m\Lambda(G)| \le D$, and proving $\Lambda(G) \ge F_{\chi(G)}(G)$.

## Main declarations

- `Papers.arxiv_2610_13556.wordCounts`: empirical word multiplicity vector on $m$ copies of `V`.
- `Papers.arxiv_2610_13556.minProperDistWithProfile_repGraph_eq_intRepairCost`,
  `Papers.arxiv_2610_13556.intRepairCost_le_villainy_repGraph`: bridge between
  `villainy (repGraph m G)` and integer transport cost `intRepairCost G k`.
- `Papers.arxiv_2610_13556.ordinary_repetition_linear_growth`: **Theorem 4.9(b)**
  $|B(mG) - m\Lambda(G)| \le D$.
- `Papers.arxiv_2610_13556.fixingNumber_le_ordinaryRepSlope`: slope inequality
  $\Lambda(G) \ge F_{\chi(G)}(G)$.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  -  (**Theorem 4.9(b)**, lines 1159–1161 and 1216–1231):
    `minProperDistWithProfile_repGraph_eq_intRepairCost`,
    `ordinary_repetition_linear_growth`, `fixingNumber_le_ordinaryRepSlope`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section Theorem49b

private lemma intRepairCost_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : (V → Fin k) → ℕ) :
    intRepairCost G k x = sInf (intRepairSet G k x) := rfl

private lemma repairRadiusOf_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (p : Fin k → ℕ) :
    repairRadiusOf G k p = (wordClass G k p).sup (minProperDistWithProfile G k p) := rfl

private lemma colorable_chromaticNumber_toNat {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.Colorable G.chromaticNumber.toNat :=
  have := Fintype.ofFinite V
  colorable_of_chromaticNumber_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card)

private lemma sum_fiber_const_g {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (g : α → β) (h : α → M) (k : β → M) (hconst : ∀ a, h a = k (g a)) :
    ∑ a : α, h a = ∑ b : β, #(univ.filter fun a : α ↦ g a = b) • k b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := g) (fun _ _ ↦ mem_univ _)]
  exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_congr rfl fun a ha ↦
    (hconst a).trans (congrArg k (mem_filter.mp ha).2)).trans (Finset.sum_const _)

private lemma sum_list_map_toFinset_g {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (l : List α), l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: t, hl => by
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hl.1)]
    rw [sum_list_map_toFinset_g f t hl.2]

private lemma sum_toList_map_g {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  simp [sum_list_map_toFinset_g f s.toList s.nodup_toList]

private lemma card_fin_get_eq_count_g {β : Type*} [DecidableEq β] (l : List β) (b : β) :
    #(univ.filter fun i : Fin l.length ↦ l[i] = b) = l.count b := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [Finset.card_filter, Fin.sum_univ_succ, List.length_cons, List.count_cons,
      beq_iff_eq, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have htail : (∑ i : Fin t.length, if t[i.1] = b then 1 else 0) = t.count b := by
      rw [← ih, Finset.card_filter]; rfl
    rw [htail]; exact Nat.add_comm _ _

private lemma exists_partition_of_sum_eq_g {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (c : β → ℕ) (hsum : ∑ b : β, c b = #s) :
    ∃ f : s → β, ∀ b : β, #(univ.filter fun x : s ↦ f x = b) = c b := by
  classical
  let l : List β := (univ : Finset β).toList.flatMap fun b ↦ List.replicate (c b) b
  have hlen : l.length = #s := by
    simp only [l, List.length_flatMap, List.length_replicate]
    exact (sum_toList_map_g univ c).trans hsum
  let e : s ≃ Fin l.length := s.equivFin.trans (finCongr hlen.symm)
  refine ⟨fun x ↦ l[e x], fun b ↦ ?_⟩
  rw [Finset.card_equiv e (t := univ.filter fun i : Fin l.length ↦ l[i] = b) (fun _ ↦ by simp),
    card_fin_get_eq_count_g]
  simp only [l, List.count_flatMap, List.count_replicate, beq_iff_eq, Function.comp_def]
  rw [sum_toList_map_g univ (fun x ↦ if x = b then c x else 0), Finset.sum_ite_eq' univ b c]
  simp

private lemma rat_num_mul_div_den_eq_g (q : ℚ) {d : ℕ} (hdvd : q.den ∣ d) :
    ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * q := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne, ← Rat.mul_den_eq_num,
    mul_assoc, mul_div_cancel₀ _ hden_ne, mul_comm]

private lemma card_fiber_pair_eq {d : ℕ} {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (g₁ : ↥(univ : Finset (Fin d)) → α) (g₂ : ↥(univ : Finset (Fin d)) → β)
    (c₁ : α → ℕ) (hg₁ : ∀ a, #(univ.filter fun s ↦ g₁ s = a) = c₁ a) (a : α) :
    ∑ b : β, #(univ.filter fun s ↦ g₁ s = a ∧ g₂ s = b) = c₁ a := by
  rw [← hg₁ a, Finset.card_eq_sum_card_fiberwise (s := univ.filter fun s ↦ g₁ s = a)
    (t := univ) (f := g₂) (fun _ _ ↦ mem_univ _)]
  exact Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card
    (Finset.ext fun s ↦ by simp only [mem_filter, and_assoc])

private lemma rat_clear_den_sum_eq {d : ℕ} {ι : Type*} [Fintype ι] (q : ι → ℚ)
    (hq : ∑ i, q i = 1)
    (hqc : ∀ i, (((q i).num * ((d / (q i).den : ℕ) : ℤ)).toNat : ℝ) = (d : ℝ) * (q i : ℝ)) :
    ∑ i, ((q i).num * ((d / (q i).den : ℕ) : ℤ)).toNat = d :=
  Nat.cast_injective (R := ℝ) (by
    simp only [Nat.cast_sum, hqc, ← Finset.mul_sum]
    rw [show (∑ i, (q i : ℝ)) = 1 by exact_mod_cast hq, mul_one])

/-- Empirical word multiplicity vector of a word `W : Fin m × V → Fin k` on $m$ copies of `V`. -/
def wordCounts {m k : ℕ} {V : Type*} [Fintype V] (W : Fin m × V → Fin k)
    (w : V → Fin k) : ℕ :=
  #(univ.filter fun i : Fin m ↦ (fun v ↦ W (i, v)) = w)

lemma sum_wordCounts {m k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (W : Fin m × V → Fin k) :
    ∑ w : V → Fin k, wordCounts W w = m := by
  simpa [wordCounts] using
    (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m)))
      (t := (univ : Finset (V → Fin k))) (f := fun i ↦ fun v ↦ W (i, v))
      (fun _ _ ↦ mem_univ _)).symm

lemma sum_wordCounts_smul_profile {m k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (W : Fin m × V → Fin k) : ∑ w : V → Fin k, wordCounts W w • profile w = profile W := by
  ext c; rw [profile_repGraph W]
  simpa [wordCounts, smul_eq_mul] using
    (sum_fiber_const_g (fun i : Fin m ↦ fun v ↦ W (i, v))
      (fun i : Fin m ↦ profile (fun v ↦ W (i, v)) c) (fun w ↦ profile w c) (fun _ ↦ rfl)).symm

lemma exists_word_with_wordCounts {m k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {x : (V → Fin k) → ℕ} (hxsum : ∑ w : V → Fin k, x w = m) :
    ∃ W : Fin m × V → Fin k, wordCounts W = x := by
  obtain ⟨f, hf⟩ := exists_partition_of_sum_eq_g (univ : Finset (Fin m)) x (by simpa using hxsum)
  refine ⟨fun iv ↦ f ⟨iv.1, mem_univ _⟩ iv.2, funext fun w ↦ ?_⟩; dsimp [wordCounts]; rw [← hf w]
  exact Finset.card_bij (fun i _ ↦ ⟨i, mem_univ _⟩)
    (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun s hs ↦ ⟨s.1, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hs).2⟩, rfl⟩)

/-- On `repGraph m G`, the profile-preserving minimum repair distance of `W` equals the minimum
integer transport cost `intRepairCost G k (wordCounts W)`. -/
theorem minProperDistWithProfile_repGraph_eq_intRepairCost {m k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (W : Fin m × V → Fin k)
    (hp : profile W ∈ feasibleProfilesOf (repGraph m G) k) :
    intRepairFeasible G k (wordCounts W) ∧
      minProperDistWithProfile (repGraph m G) k (profile W) W =
        intRepairCost G k (wordCounts W) := by
  classical
  obtain ⟨y₀, hy₀, hd₀⟩ := exists_properClassOf_hammingDist_eq hp W
  let yi₀ : Fin m → G.Coloring (Fin k) :=
    fun i ↦ Coloring.mk (fun v ↦ y₀ (i, v)) fun {u v} huv ↦ y₀.valid ⟨rfl, huv⟩
  let f₀ := fun i : Fin m ↦ ((fun v ↦ W (i, v)), yi₀ i)
  let z₀ := fun wy : (V → Fin k) × G.Coloring (Fin k) ↦ #(univ.filter fun i ↦ f₀ i = wy)
  have hz₀_tr : IsIntTransport G k (wordCounts W) z₀ := ⟨fun w ↦ by
    dsimp [z₀, f₀, wordCounts]; convert (Finset.card_eq_sum_card_fiberwise
      (s := univ.filter fun i : Fin m ↦ (fun v ↦ W (i, v)) = w)
      (t := (univ : Finset (G.Coloring (Fin k)))) (f := yi₀) (fun _ _ ↦ mem_univ _)).symm
      using 2 with c_col; congr 1; ext i; simp, fun c ↦ by
    have hsum := sum_fiber_const_g f₀
      (fun i ↦ ((profile (yi₀ i : V → Fin k) c : ℤ) - (profile (fun v ↦ W (i, v)) c : ℤ)))
      (fun wy ↦ ((profile (wy.2 : V → Fin k) c : ℤ) - (profile wy.1 c : ℤ))) (fun _ ↦ rfl)
    have hy_prof := congrFun ((mem_properClassOf_iff (repGraph m G) k _ y₀).mp hy₀) c
    rw [profile_repGraph y₀, Finset.sum_apply] at hy_prof; simp only [nsmul_eq_mul] at hsum
    rw [← hsum, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      show (∑ i : Fin m, profile (yi₀ i : V → Fin k) c) = profile W c from hy_prof,
      profile_repGraph W, Finset.sum_apply, sub_self]⟩
  have hz₀_cost : ∑ wy, hammingDist wy.1 (wy.2 : V → Fin k) * z₀ wy = hammingDist W y₀ := by
    have hsum := sum_fiber_const_g f₀ (fun i ↦ hammingDist (fun v ↦ W (i, v)) (yi₀ i : V → Fin k))
      (fun wy ↦ hammingDist wy.1 (wy.2 : V → Fin k)) (fun _ ↦ rfl)
    simp only [smul_eq_mul, mul_comm] at hsum
    refine hsum.symm.trans ?_
    simp only [hammingDist, Finset.card_filter, yi₀]
    rw [Fintype.sum_prod_type]
    rfl
  rw [intRepairCost_def]
  refine ⟨⟨z₀, hz₀_tr⟩, le_antisymm (le_csInf ⟨_, z₀, hz₀_tr, rfl⟩ ?_)
    (hd₀ ▸ hz₀_cost ▸ Nat.sInf_le (s := intRepairSet G k (wordCounts W)) ⟨z₀, hz₀_tr, rfl⟩)⟩
  rintro _ ⟨z, hz, rfl⟩; choose gw hgw using fun w : V → Fin k ↦
    exists_partition_of_sum_eq_g (univ.filter fun i : Fin m ↦ (fun v ↦ W (i, v)) = w)
      (fun c_col : G.Coloring (Fin k) ↦ z (w, c_col)) (by simpa [wordCounts] using hz.1 w)
  let target := fun i : Fin m ↦ gw (fun v ↦ W (i, v)) ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  let y : (repGraph m G).Coloring (Fin k) :=
    Coloring.mk (fun iv ↦ target iv.1 iv.2) fun {x y} hxy ↦ by
      rcases hxy with ⟨hi, hadj⟩; rcases x with ⟨i, _⟩; rcases y with ⟨j, _⟩
      dsimp at hi hadj; subst hi; exact (target i).valid hadj
  have hcard_fiber : ∀ wy,
      #(univ.filter fun i : Fin m ↦ ((fun v ↦ W (i, v)), target i) = wy) = z wy := by
    rintro ⟨w, c_col⟩; rw [← hgw w c_col]; refine Finset.card_bij
      (fun i hi ↦ ⟨i, mem_filter.mpr ⟨mem_univ i, (Prod.mk.inj (mem_filter.mp hi).2).1⟩⟩)
      (fun i hi ↦ by
        rcases Prod.mk.inj (mem_filter.mp hi).2 with ⟨hw, hti⟩
        exact mem_filter.mpr ⟨mem_univ _, (by dsimp [target]; subst hw; rfl :
          target i = gw w ⟨i, mem_filter.mpr ⟨mem_univ i, hw⟩⟩) ▸ hti⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun s hs ↦ by
        rcases s with ⟨i, hi⟩; have hw : (fun v ↦ W (i, v)) = w := (mem_filter.mp hi).2
        have h1 : target i = gw w ⟨i, hi⟩ := by dsimp [target]; subst hw; rfl
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, Prod.ext hw (h1.trans (mem_filter.mp hs).2)⟩, rfl⟩)
  have hy_mem : y ∈ properClassOf (repGraph m G) k (profile W) := by
    rw [mem_properClassOf_iff]; ext c
    have h1 := sum_fiber_const_g (fun i : Fin m ↦ ((fun v ↦ W (i, v)), target i))
      (fun i ↦ (profile (fun v ↦ y (i, v)) c : ℤ) - (profile (fun v ↦ W (i, v)) c : ℤ))
      (fun wy ↦ (profile (wy.2 : V → Fin k) c : ℤ) - (profile wy.1 c : ℤ)) (fun _ ↦ rfl)
    simp only [nsmul_eq_mul, hcard_fiber, hz.2 c] at h1
    have hy_p : profile (y : Fin m × V → Fin k) c = ∑ i : Fin m, profile (fun v ↦ y (i, v)) c := by
      rw [profile_repGraph y, Finset.sum_apply]
    have hW_p : profile W c = ∑ i : Fin m, profile (fun v ↦ W (i, v)) c := by
      rw [profile_repGraph W, Finset.sum_apply]
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← hy_p, ← hW_p] at h1
    exact Int.ofNat_inj.mp (by omega)
  have hdist_y : hammingDist W y = ∑ wy, hammingDist wy.1 (wy.2 : V → Fin k) * z wy := by
    have hsum := sum_fiber_const_g (fun i : Fin m ↦ ((fun v ↦ W (i, v)), target i))
      (fun i ↦ hammingDist (fun v ↦ W (i, v)) (target i : V → Fin k))
      (fun wy ↦ hammingDist wy.1 (wy.2 : V → Fin k)) (fun _ ↦ rfl)
    simp only [smul_eq_mul, hcard_fiber] at hsum
    have hsum' : ∑ i : Fin m, hammingDist (fun v ↦ W (i, v)) (target i : V → Fin k) =
        ∑ wy, hammingDist wy.1 (wy.2 : V → Fin k) * z wy := by
      simpa [mul_comm] using hsum
    refine (by
      simp only [hammingDist, Finset.card_filter]; rw [Fintype.sum_prod_type]; rfl :
      hammingDist W y = _).trans hsum'
  exact (minProperDistWithProfile_le W hy_mem).trans_eq hdist_y

/-- Any integer-feasible source count vector `x` of sum $m \ge 1$ has `intRepairCost G k x`
bounded above by $B(mG)$. -/
theorem intRepairCost_le_villainy_repGraph {m k : ℕ} (hm : 1 ≤ m) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hk : G.chromaticNumber.toNat = k)
    {x : (V → Fin k) → ℕ} (hxsum : ∑ w : V → Fin k, x w = m)
    (hfeas : intRepairFeasible G k x) : intRepairCost G k x ≤ villainy (repGraph m G) := by
  classical
  obtain ⟨W, hW_cnt⟩ := exists_word_with_wordCounts hxsum; obtain ⟨z, hz⟩ := hfeas
  have hp_mem : profile W ∈ feasibleProfilesOf (repGraph m G) k := by
    rw [← sum_wordCounts_smul_profile W, hW_cnt]
    obtain ⟨f, hf⟩ := exists_partition_of_sum_eq_g (univ : Finset (Fin m)) z
      (by simpa [Fintype.sum_prod_type, ← hxsum] using Finset.sum_congr rfl fun w _ ↦ hz.1 w)
    rw [feasibleProfilesOf_repGraph]; refine ⟨fun i ↦ profile ((f ⟨i, mem_univ _⟩).2 : V → Fin k),
      fun i ↦ (mem_feasibleProfilesOf_iff G k _).mpr ⟨_, rfl⟩, funext fun c ↦ ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := sum_fiber_const_g (fun s : ↥(univ : Finset (Fin m)) ↦ f s)
      (fun s ↦ profile ((f s).2 : V → Fin k) c) (fun wy ↦ profile (wy.2 : V → Fin k) c)
      (fun _ ↦ rfl); simp only [smul_eq_mul, hf] at h1
    rw [show (∑ i : Fin m, profile ((f ⟨i, mem_univ _⟩).2 : V → Fin k) c) =
      ∑ wy, z wy * profile (wy.2 : V → Fin k) c from (Finset.sum_coe_sort univ _).symm.trans h1]
    have hcol_c := hz.2 c; simp only [mul_sub, Finset.sum_sub_distrib] at hcol_c
    rw [show (∑ wy : (V → Fin k) × G.Coloring (Fin k), (z wy : ℤ) * (profile wy.1 c : ℤ)) =
      ∑ w : V → Fin k, (x w : ℤ) * (profile w c : ℤ) by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [← Finset.sum_mul]; congr 1; exact_mod_cast hz.1 w] at hcol_c
    exact Int.ofNat_inj.mp (by push_cast; linarith)
  by_cases hV : IsEmpty V
  · rw [intRepairCost_def]
    refine (Nat.sInf_le (s := intRepairSet G k x) ⟨z, hz, rfl⟩).trans ?_
    have hzero : ∀ wy : (V → Fin k) × G.Coloring (Fin k),
        hammingDist wy.1 (wy.2 : V → Fin k) * z wy = 0 := fun wy ↦ by
      have hd0 : hammingDist wy.1 (wy.2 : V → Fin k) = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ ↦ isEmptyElim v)
      rw [hd0, zero_mul]
    exact (Finset.sum_eq_zero fun wy _ ↦ hzero wy).le.trans (Nat.zero_le _)
  · have : Nonempty V := not_isEmpty_iff.mp hV
    have : Nonempty (Fin m × V) := ⟨⟨⟨0, hm⟩, Classical.arbitrary V⟩⟩
    rw [villainy_eq_sup_of_chromaticNumber_toNat (repGraph m G)
      (by rw [chromaticNumber_repGraph hm G, hk]), ← hW_cnt,
      ← (minProperDistWithProfile_repGraph_eq_intRepairCost G W hp_mem).2]
    exact le_trans minProperDistWithProfile_le_repairRadiusOf (Finset.le_sup hp_mem)

private lemma exists_isIntTransport_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {d : ℕ} {dx : (V → Fin k) → ℕ} {dlam : G.Coloring (Fin k) → ℕ}
    (hdx : ∑ w : V → Fin k, dx w = d) (hdlam : ∑ y : G.Coloring (Fin k), dlam y = d)
    (hprof : ∑ y : G.Coloring (Fin k), dlam y • profile (y : V → Fin k) =
      ∑ w : V → Fin k, dx w • profile w) : ∃ zd, IsIntTransport G k dx zd := by
  classical
  obtain ⟨fw, hfw⟩ := exists_partition_of_sum_eq_g (univ : Finset (Fin d)) dx (by simpa using hdx)
  obtain ⟨fy, hfy⟩ :=
    exists_partition_of_sum_eq_g (univ : Finset (Fin d)) dlam (by simpa using hdlam)
  let zd := fun wy : (V → Fin k) × G.Coloring (Fin k) ↦
    #(univ.filter fun s : ↥(univ : Finset (Fin d)) ↦ fw s = wy.1 ∧ fy s = wy.2)
  have hrow : ∀ w, ∑ y : G.Coloring (Fin k), zd (w, y) = dx w :=
    fun w ↦ card_fiber_pair_eq fw fy dx hfw w
  have hcol_sum : ∀ y, ∑ w : V → Fin k, zd (w, y) = dlam y := fun y ↦
    (Finset.sum_congr rfl fun w _ ↦ congrArg Finset.card
      (Finset.ext fun s ↦ by simp only [mem_filter, and_comm])).trans
      (card_fiber_pair_eq fy fw dlam hfy y)
  refine ⟨zd, hrow, fun c ↦ ?_⟩; have hprof_c := congrArg (Nat.cast (R := ℤ)) (congrFun hprof c)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    mul_sub, Finset.sum_sub_distrib] at hprof_c ⊢
  rw [show (∑ wy : (V → Fin k) × G.Coloring (Fin k),
      (zd wy : ℤ) * (profile (wy.2 : V → Fin k) c : ℤ)) =
      ∑ y : G.Coloring (Fin k), (dlam y : ℤ) * (profile (y : V → Fin k) c : ℤ) by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [← Finset.sum_mul]; congr 1; exact_mod_cast hcol_sum y,
    show (∑ wy : (V → Fin k) × G.Coloring (Fin k), (zd wy : ℤ) * (profile wy.1 c : ℤ)) =
      ∑ w : V → Fin k, (dx w : ℤ) * (profile w c : ℤ) by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [← Finset.sum_mul]; congr 1; exact_mod_cast hrow w]; linarith

private lemma rat_clear_den_nonneg {ι : Type*} (q : ι → ℚ) (hq0 : ∀ i, 0 ≤ q i)
    {d : ℕ} (hdvd : ∀ i, (q i).den ∣ d) :
    ∀ i, (((((q i).num * ((d / (q i).den : ℕ) : ℤ)).toNat : ℕ)) : ℝ) = (d : ℝ) * (q i : ℝ) :=
  fun i ↦ by
    have hnat : (((q i).num * ((d / (q i).den : ℕ) : ℤ)).toNat : ℤ) =
        (q i).num * ((d / (q i).den : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (mul_nonneg (Rat.num_nonneg.mpr (hq0 i)) (Nat.cast_nonneg _))
    exact_mod_cast (by
      rw [← Int.cast_natCast, hnat]; exact rat_num_mul_div_den_eq_g (q i) (hdvd i) :
      ((((q i).num * ((d / (q i).den : ℕ) : ℤ)).toNat : ℕ) : ℚ) = (d : ℚ) * q i)

private lemma normalized_wordCounts_mem_fracSourceSet {m k : ℕ} (hm : 1 ≤ m)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Fin m × V → Fin k)
    (hfeas : intRepairFeasible G k (wordCounts W)) :
    (fun w ↦ (wordCounts W w : ℝ) / (m : ℝ)) ∈ fracSourceSet G k := by
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum : ∑ w : V → Fin k, (wordCounts W w : ℝ) / (m : ℝ) = 1 := by
    rw [← Finset.sum_div, show (∑ w : V → Fin k, (wordCounts W w : ℝ)) = (m : ℝ) by
      exact_mod_cast sum_wordCounts W, div_self hm_posR.ne']
  obtain ⟨z, hz⟩ := hfeas; refine (exists_isFracTransport_iff_mem_fracSourceSet G k
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) hm_posR.le) hsum).mp
    ⟨fun wy ↦ (z wy : ℝ) / (m : ℝ), fun _ ↦ div_nonneg (Nat.cast_nonneg _) hm_posR.le,
      fun w ↦ by simp only [← Finset.sum_div]; congr 1; exact_mod_cast hz.1 w, fun c ↦ ?_⟩
  rw [← div_eq_zero_iff.mpr (Or.inl (by exact_mod_cast hz.2 c :
    (∑ wy, (z wy : ℝ) * ((profile (wy.2 : V → Fin k) c : ℝ) - (profile wy.1 c : ℝ))) = 0)),
    Finset.sum_div]; exact Finset.sum_congr rfl fun wy _ ↦ by ring

/-- **Theorem 4.9(b) (linear growth)**: for every finite graph `G`, there exists a constant
$D \ge 0$ depending only on `G` such that $|B(mG) - m\Lambda(G)| \le D$ for all $m \ge 0$. -/
theorem ordinary_repetition_linear_growth {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
      |(villainy (repGraph m G) : ℝ) - (m : ℝ) * ordinaryRepSlope G| ≤ D := by
  by_cases hV : IsEmpty V
  · exact ⟨0, le_rfl, fun m ↦ by
      rw [Nat.eq_zero_of_le_zero ((villainy_le_card (repGraph m G)).trans
        (by simp [Fintype.card_eq_zero])), ordinaryRepSlope_eq_zero_of_isEmpty G]; simp⟩
  · classical
    have : Nonempty V := not_isEmpty_iff.mp hV; let k := G.chromaticNumber.toNat
    have hcol : G.Colorable k := colorable_chromaticNumber_toNat G; let y₀ := Classical.choice hcol
    obtain ⟨xQ, lamQ, hxQ0, hxQsum, hlamQ0, hlamQsum, hprofQ, hslopeQ⟩ :=
      exists_rational_optimal_fracSource G
    let d := (∏ w : V → Fin k, (xQ w).den) * (∏ y : G.Coloring (Fin k), (lamQ y).den)
    have hd_pos : 1 ≤ d := Nat.mul_pos
      (Finset.prod_pos fun w _ ↦ (xQ w).pos) (Finset.prod_pos fun y _ ↦ (lamQ y).pos)
    let dx := fun w ↦ ((xQ w).num * ((d / (xQ w).den : ℕ) : ℤ)).toNat
    let dlam := fun y ↦ ((lamQ y).num * ((d / (lamQ y).den : ℕ) : ℤ)).toNat
    have hdx_cast := rat_clear_den_nonneg (d := d) xQ hxQ0 fun w ↦
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (mem_univ w)) _
    have hdlam_cast := rat_clear_den_nonneg (d := d) lamQ hlamQ0 fun y ↦
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (mem_univ y)) _
    have hdx_sum : ∑ w : V → Fin k, dx w = d := rat_clear_den_sum_eq xQ hxQsum hdx_cast
    have hdlam_sum : ∑ y : G.Coloring (Fin k), dlam y = d :=
      rat_clear_den_sum_eq lamQ hlamQsum hdlam_cast
    obtain ⟨zd, hzd⟩ := exists_isIntTransport_of_eq G k hdx_sum hdlam_sum (funext fun c ↦
      Nat.cast_injective (R := ℝ) (by
        have hc := congrFun hprofQ c
        simp only [dlam, dx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum,
          Nat.cast_mul, hdlam_cast, hdx_cast] at hc ⊢
        have h1 : (∑ y : G.Coloring (Fin k),
            (d : ℝ) * (lamQ y : ℝ) * (profile (y : V → Fin k) c : ℝ)) =
            (d : ℝ) * ∑ y : G.Coloring (Fin k),
              (lamQ y : ℝ) * (profile (y : V → Fin k) c : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : (∑ w : V → Fin k,
            (d : ℝ) * (xQ w : ℝ) * (profile w c : ℝ)) =
            (d : ℝ) * ∑ w : V → Fin k, (xQ w : ℝ) * (profile w c : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, h2]; exact congrArg ((d : ℝ) * ·) hc))
    let xR := fun w ↦ (xQ w : ℝ)
    obtain ⟨_, ustar, _, hustar_dual, _, hustar_eq⟩ := exists_isFracTransport_optimal G k
      (exists_isFracTransport_of_nonneg_of_eq G k (fun w ↦ Rat.cast_nonneg.mpr (hxQ0 w))
        (fun y ↦ Rat.cast_nonneg.mpr (hlamQ0 y))
        (by exact_mod_cast hlamQsum.trans hxQsum.symm) hprofQ)
    let D := max (graverProximityBound G k : ℝ)
      ((d : ℝ) * |ordinaryRepSlope G - ustar (.inl (y₀ : V → Fin k))|)
    have hD_nn : 0 ≤ D := le_max_of_le_left (Nat.cast_nonneg _); refine ⟨D, hD_nn, fun m ↦ ?_⟩
    by_cases hm0 : m = 0
    · subst hm0; rw [Nat.eq_zero_of_le_zero ((villainy_le_card (repGraph 0 G)).trans (by simp))]
      simpa using hD_nn
    · have hm_pos : 1 ≤ m := by omega
      have : Nonempty (Fin m × V) := ⟨⟨⟨0, hm_pos⟩, Classical.arbitrary V⟩⟩
      have hupper : (villainy (repGraph m G) : ℝ) ≤ (m : ℝ) * ordinaryRepSlope G + D := by
        rw [villainy_eq_sup_of_chromaticNumber_toNat (repGraph m G)
          (congrArg ENat.toNat (chromaticNumber_repGraph hm_pos G))]
        have hp_ne : (feasibleProfilesOf (repGraph m G) k).Nonempty :=
          (feasibleProfilesOf_nonempty_iff (repGraph m G) k).mpr (repGraph_colorable hcol)
        obtain ⟨p, hp_mem, hp_max⟩ :=
          Finset.exists_mem_eq_sup' hp_ne (repairRadiusOf (repGraph m G) k)
        obtain ⟨W₀, hW₀⟩ := wordClass_nonempty_of_mem_allProfiles
          (feasibleProfilesOf_subset_allProfiles (repGraph m G) k hp_mem)
        obtain ⟨W, hW_mem, hW_max⟩ :=
          Finset.exists_mem_eq_sup' ⟨W₀, hW₀⟩ (minProperDistWithProfile (repGraph m G) k p)
        have hWp : profile W = p := (mem_wordClass_iff (repGraph m G) k p W).mp hW_mem
        rw [← Finset.sup'_eq_sup hp_ne, hp_max, repairRadiusOf_def,
          ← Finset.sup'_eq_sup ⟨W₀, hW₀⟩ (minProperDistWithProfile (repGraph m G) k p),
          hW_max, ← hWp]
        obtain ⟨hfeas_W, hcost_W⟩ :=
          minProperDistWithProfile_repGraph_eq_intRepairCost G W (hWp ▸ hp_mem)
        rw [hcost_W]; have hprox := (intRepairCost_sub_fracRepairCost_bounds G k hfeas_W).2
        let xNorm := fun w ↦ (wordCounts W w : ℝ) / (m : ℝ)
        have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have hPhi_le : fracRepairCost G k (fun w ↦ (wordCounts W w : ℝ)) ≤
            (m : ℝ) * ordinaryRepSlope G := by
          rw [show (fun w ↦ (wordCounts W w : ℝ)) = (m : ℝ) • xNorm from
            funext fun w ↦ by simp [xNorm, mul_div_cancel₀ _ hm_posR.ne'],
            fracRepairCost_smul_pos G k hm_posR]
          exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_fracRepairCost_image G k)
            ⟨xNorm, normalized_wordCounts_mem_fracSourceSet hm_pos G W hfeas_W, rfl⟩) hm_posR.le
        linarith [show (graverProximityBound G k : ℝ) ≤ D from le_max_left _ _]
      have hlower : (m : ℝ) * ordinaryRepSlope G - D ≤ (villainy (repGraph m G) : ℝ) := by
        let q := m / d; let r := m % d; have hqr : q * d + r = m := Nat.div_add_mod' m d
        let xm := fun w ↦ q * dx w + r * if w = (y₀ : V → Fin k) then 1 else 0
        have hxm_sum : ∑ w : V → Fin k, xm w = m := by
          simp only [xm, Finset.sum_add_distrib, ← Finset.mul_sum, hdx_sum, Finset.sum_ite_eq',
            mem_univ, ↓reduceIte, mul_one, hqr]
        have hxm_feas : intRepairFeasible G k xm :=
          ⟨fun wy ↦ q * zd wy + if wy = ((y₀ : V → Fin k), y₀) then r else 0, fun w ↦ by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hzd.1 w, xm]; congr 1
            simp only [Prod.mk.injEq]; by_cases hw : w = (y₀ : V → Fin k) <;> simp [hw], fun c ↦ by
            simp only [Nat.cast_add, Nat.cast_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
              ← Finset.mul_sum, hzd.2 c, mul_zero, zero_add]; simp⟩
        have hcost_leR : (intRepairCost G k xm : ℝ) ≤ (villainy (repGraph m G) : ℝ) := by
          exact_mod_cast intRepairCost_le_villainy_repGraph hm_pos G rfl hxm_sum hxm_feas
        have hprox_low := (intRepairCost_sub_fracRepairCost_bounds G k hxm_feas).1
        have hdual_le := dual_le_fracRepairCost
          (let ⟨z, hz⟩ := hxm_feas; ⟨_, isIntTransport_toFrac hz⟩) hustar_dual
        have hxm_dot : (∑ w : V → Fin k, (xm w : ℝ) * ustar (.inl w)) =
            (m : ℝ) * ordinaryRepSlope G -
              (r : ℝ) * (ordinaryRepSlope G - ustar (.inl (y₀ : V → Fin k))) := by
          have hxmR : ∀ w, (xm w : ℝ) = (q : ℝ) * ((d : ℝ) * xR w) +
              (r : ℝ) * (if w = (y₀ : V → Fin k) then 1 else 0) := fun w ↦ by
            dsimp [xm]; rw [Nat.cast_add, Nat.cast_mul, hdx_cast w]; split_ifs <;> simp [xR]
          have hsum_split : (∑ w : V → Fin k,
              ((q : ℝ) * ((d : ℝ) * xR w) + (r : ℝ) * if w = (y₀ : V → Fin k) then 1 else 0) *
                ustar (.inl w)) =
              (q : ℝ) * (d : ℝ) * (∑ w : V → Fin k, xR w * ustar (.inl w)) +
                (r : ℝ) * ustar (.inl (y₀ : V → Fin k)) := by
            simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              mem_univ, ↓reduceIte, one_mul, mul_assoc, ← Finset.mul_sum]
          simp only [hxmR]
          rw [hsum_split, hustar_eq.trans hslopeQ,
            show (m : ℝ) = (q : ℝ) * (d : ℝ) + (r : ℝ) by exact_mod_cast hqr.symm]
          ring
        have herr_le : (r : ℝ) * (ordinaryRepSlope G - ustar (.inl (y₀ : V → Fin k))) ≤ D :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
            exact (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.mod_lt m hd_pos).le)
              (abs_nonneg _)).trans (le_max_right _ _))
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 4.9(b) (slope comparison)**: $\Lambda(G) \ge F_{\chi(G)}(G)$ for every finite
graph `G`. -/
theorem fixingNumber_le_ordinaryRepSlope {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (fixingNumber G G.chromaticNumber.toNat : ℝ) ≤ ordinaryRepSlope G := by
  by_cases hV : IsEmpty V
  · rw [Nat.eq_zero_of_le_zero ((fixingNumber_le_card G _).trans (by simp [Fintype.card_eq_zero])),
      Nat.cast_zero]; exact ordinaryRepSlope_nonneg G
  · classical
    have : Nonempty V := not_isEmpty_iff.mp hV; let k := G.chromaticNumber.toNat
    have hcol : G.Colorable k := colorable_chromaticNumber_toNat G; have hk_pos : 1 ≤ k := by
      by_contra hlt; obtain ⟨y⟩ := ((by omega : k = 0) ▸ hcol : G.Colorable 0)
      exact Fin.elim0 (y (Classical.arbitrary V))
    obtain ⟨D, _, hgrowth⟩ := ordinary_repetition_linear_growth G; by_contra hlt; push Not at hlt
    let δ : ℝ := (fixingNumber G k : ℝ) - ordinaryRepSlope G
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨q₀, hq₀⟩ := exists_nat_gt (D / ((k : ℝ) * δ))
    let q := q₀ + 1; have hqk_pos : 1 ≤ q * k := Nat.mul_pos (by omega) hk_pos
    have : Nonempty (Fin (q * k) × V) := ⟨⟨⟨0, hqk_pos⟩, Classical.arbitrary V⟩⟩
    have hweak_le : ((q * k) * fixingNumber G k : ℝ) ≤ (villainy (repGraph (q * k) G) : ℝ) := by
      have h1 := (paletteWeakVillainy_repGraph_eq_of_dvd hk_pos (dvd_mul_left k q) hcol).symm
      have h2 := paletteWeakVillainy_chromaticNumber (repGraph (q * k) G)
      rw [congrArg ENat.toNat (chromaticNumber_repGraph hqk_pos G)] at h2
      exact_mod_cast (h1.trans h2).le.trans (weakVillainy_le_villainy _)
    have hup := (abs_le.mp (hgrowth (q * k))).2; have h1 : D < (q : ℝ) * ((k : ℝ) * δ) :=
      (div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hk_pos) hδ_pos)).mp
        (lt_trans hq₀ (by dsimp [q]; push_cast; linarith))
    simp only [Nat.cast_mul, δ] at hup hweak_le h1; linarith

end Theorem49b

end Papers.arxiv_2610_13556
