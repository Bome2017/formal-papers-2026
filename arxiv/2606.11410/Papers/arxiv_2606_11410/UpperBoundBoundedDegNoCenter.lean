module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11410.UpperBoundBoundedDegAux

/-!
# Upper Bound for Bounded-Degree Unbalanced Trees: Non-Centered Reductions & Heavy Case

Formalization of Steps 2–3 (`lines 558–570`), Hall sufficiency (`lines 572–576`), and Step 5B
(`lines 613–622`) of `Proposition \ref{mainlem3}`, Case 2, in Shagnik Das, Bruce Reed, and
Jozef Skokan, *On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- `exists_copy_compl_of_red_same_side`: Case 2, Step 2 (`lines 558–563`).
- `exists_copy_of_blue_large_union`: Case 2, Step 3 (`lines 564–568`).
- `exists_copy_compl_of_hall_leaf_parents`: Case 2, Hall sufficiency (`lines 572–576`).
- `exists_copy_compl_case_heavy`: Case 2, Step 5B (`lines 613–622`).

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Proposition `\ref{mainlem3}`, Case 2 (`lines 550–576`, `613–622`).

## Formalization Notes

In `RamseyUnbalancedTrees.tex`:
- On `line 620`, `I_2 - s^*` and `C` are prose typos for `I_1 - s^*` and `D` respectively;
  furthermore, on `line 621`, `L'` fails not because `L'` can only contain leaves of `s^*`, but
  because avoiding `N_{G_b}(N_{G_b}(v^*) \cap D) \cap C` prevents `L'` from containing any leaf
  outside `N(s^*)` unless `D \subseteq U`, while `|N(s^*) \cap L_2| \le t_2 / 4 < |L'|` forces
  `L'` to contain a leaf outside `N(s^*)` as well as a leaf of `s^*`.

## Axioms

Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

section BoundedDegNoCenter

/-! ### 1. Arithmetic, Subset-Sum, Average-Prefix, and Bridge Helpers -/

private lemma sixty_four_mul_log_sq_add_lt {t₁ t₂ : ℕ} (h500 : 500 * t₁ ≤ t₂)
    (ht₂ : 150000 ≤ t₂) :
    64 * (Real.log (t₂ : ℝ)) ^ 2 + 5 * (t₁ : ℝ) < (t₂ : ℝ) := by
  have ht₂r : (150000 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  let u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (t₂ : ℝ))))
  have hu16 : u ^ 16 = (t₂ : ℝ) := by
    have h0 : 0 ≤ (t₂ : ℝ) := by linarith
    have h1 := Real.sq_sqrt h0
    have h2 := Real.sq_sqrt (Real.sqrt_nonneg (t₂ : ℝ))
    have h3 := Real.sq_sqrt (Real.sqrt_nonneg (Real.sqrt (t₂ : ℝ)))
    have h4 := Real.sq_sqrt (Real.sqrt_nonneg (Real.sqrt (Real.sqrt (t₂ : ℝ))))
    calc u ^ 16 = (((u ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = (t₂ : ℝ) := by rw [h4, h3, h2, h1]
  have hu_pos : 0 < u := by
    by_contra hle; push Not at hle
    have : u ^ 16 ≤ 0 := by rw [le_antisymm hle (Real.sqrt_nonneg _)]; norm_num
    linarith
  have hu_ge : (21 / 10 : ℝ) ≤ u := by
    by_contra hlt; push Not at hlt
    have hpow : u ^ 16 < ((21 / 10 : ℝ)) ^ 16 := pow_lt_pow_left₀ hlt hu_pos.le (by decide)
    norm_num at hpow; linarith
  have hlog_u : Real.log (t₂ : ℝ) < 16 * u := by
    have h1 : Real.log (t₂ : ℝ) = (16 : ℕ) * Real.log u := by rw [← hu16, Real.log_pow]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    push_cast at h1; linarith
  have hlog_sq : 64 * (Real.log (t₂ : ℝ)) ^ 2 < 16384 * u ^ 2 := by
    have hpow2 : (Real.log (t₂ : ℝ)) ^ 2 < (16 * u) ^ 2 :=
      pow_lt_pow_left₀ hlog_u (Real.log_nonneg (by linarith)) (by decide)
    linarith
  have hu14 : (32000 : ℝ) < u ^ 14 := by
    have hpow14 : ((21 / 10 : ℝ)) ^ 14 ≤ u ^ 14 := pow_le_pow_left₀ (by positivity) hu_ge 14
    norm_num at hpow14; linarith
  have h16384_lt : 16384 * u ^ 2 < (52 / 100 : ℝ) * (t₂ : ℝ) := by
    rw [← hu16]
    have h1 : 16384 * u ^ 2 < (52 / 100 : ℝ) * (32000 * u ^ 2) := by
      nlinarith [sq_pos_of_pos hu_pos]
    have h2 : (52 / 100 : ℝ) * (32000 * u ^ 2) < (52 / 100 : ℝ) * (u ^ 14 * u ^ 2) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hu14 (sq_pos_of_pos hu_pos)) (by positivity)
    have h3 : u ^ 14 * u ^ 2 = u ^ 16 := by ring
    linarith
  linarith

private lemma exists_subset_sum_between_of_le {W : Type*} (𝒞' : Finset W) (w : W → ℕ)
    {B M : ℕ} (hB_sum : B ≤ ∑ y ∈ 𝒞', w y) (h_le : ∀ y ∈ 𝒞', w y ≤ M) (h2B : 2 * B ≤ M) :
    ∃ 𝒮 ⊆ 𝒞', B ≤ ∑ y ∈ 𝒮, w y ∧ ∑ y ∈ 𝒮, w y ≤ M := by
  classical
  by_cases hB0 : B = 0
  · exact ⟨∅, Finset.empty_subset _, by omega, by simp⟩
  · by_cases hex : ∃ y₀ ∈ 𝒞', B ≤ w y₀
    · obtain ⟨y₀, hy₀, hwy₀⟩ := hex
      exact ⟨{y₀}, Finset.singleton_subset_iff.mpr hy₀, by simpa using hwy₀,
        by simpa using h_le y₀ hy₀⟩
    · push Not at hex
      have haux : ∀ 𝒯 : Finset W, (∀ y ∈ 𝒯, w y < B) → B ≤ ∑ y ∈ 𝒯, w y →
          ∃ 𝒮 ⊆ 𝒯, B ≤ ∑ y ∈ 𝒮, w y ∧ ∑ y ∈ 𝒮, w y < 2 * B := by
        intro 𝒯; induction 𝒯 using Finset.induction_on with
        | empty => intro _ hle; simp at hle; omega
        | @insert x 𝒯 hx ih =>
          intro hlt hsum
          by_cases h𝒯 : B ≤ ∑ y ∈ 𝒯, w y
          · obtain ⟨𝒮, h𝒮sub, h𝒮1, h𝒮2⟩ :=
              ih (fun y hy ↦ hlt y (Finset.mem_insert_of_mem hy)) h𝒯
            exact ⟨𝒮, h𝒮sub.trans (Finset.subset_insert x 𝒯), h𝒮1, h𝒮2⟩
          · have hx_lt := hlt x (Finset.mem_insert_self x 𝒯)
            exact ⟨insert x 𝒯, Finset.Subset.rfl, hsum, by rw [Finset.sum_insert hx]; omega⟩
      obtain ⟨𝒮, h𝒮sub, h𝒮1, h𝒮2⟩ := haux 𝒞' hex hB_sum
      exact ⟨𝒮, h𝒮sub, h𝒮1, by omega⟩

lemma antitone_prefix_sum_mul_ge {m q : ℕ} (hqm : q ≤ m) (f : Fin m → ℕ) (hf : Antitone f) :
    q * (∑ i : Fin m, f i) ≤
      m * (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < q), f i) := by
  let P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < q)
  let Q : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ q ≤ i.1)
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have hp := (Finset.mem_filter.mp h1).2
    have hq := (Finset.mem_filter.mp h2).2
    omega
  have hunion : P ∪ Q = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, Q]
    exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge i.1 q⟩
  have hPcard : P.card = q := by
    have hbij : P.card = (Finset.range q).card :=
      Finset.card_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans_le hqm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
    rwa [Finset.card_range] at hbij
  have hQcard : Q.card = m - q := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hPcard] at h1; omega
  have hPQ : P.card * (∑ j ∈ Q, f j) ≤ Q.card * (∑ i ∈ P, f i) := by
    calc P.card * (∑ j ∈ Q, f j)
        = ∑ _i ∈ P, ∑ j ∈ Q, f j := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ P, ∑ _j ∈ Q, f i := Finset.sum_le_sum fun i hi ↦
          Finset.sum_le_sum fun j hj ↦
            hf (Fin.le_def.mpr (Nat.le_trans (Nat.le_of_lt (Finset.mem_filter.mp hi).2)
              (Finset.mem_filter.mp hj).2))
      _ = ∑ i ∈ P, Q.card * f i := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_const, smul_eq_mul]
      _ = Q.card * (∑ i ∈ P, f i) := (Finset.mul_sum P f Q.card).symm
  have hsplit : ∑ i : Fin m, f i = ∑ i ∈ P, f i + ∑ j ∈ Q, f j := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [hPcard, hQcard] at hPQ
  calc q * (∑ i : Fin m, f i)
      = q * (∑ i ∈ P, f i) + q * (∑ j ∈ Q, f j) := by rw [hsplit, Nat.mul_add]
    _ ≤ q * (∑ i ∈ P, f i) + (m - q) * (∑ i ∈ P, f i) := Nat.add_le_add_left hPQ _
    _ = (q + (m - q)) * (∑ i ∈ P, f i) := (Nat.add_mul _ _ _).symm
    _ = m * (∑ i ∈ P, f i) := by rw [Nat.add_sub_of_le hqm]

private lemma card_neighborSet_le_quarter_add_two_mul {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c) (s : W) :
    (T.neighborSet s).ncard ≤ t₂ / 4 + 2 * t₁ := by
  let L₂ := treeLeavesInPart₂ T I₂
  have hsub : T.neighborSet s ⊆ (T.neighborSet s ∩ L₂) ∪ (I₂ \ L₂) ∪ I₁ := fun w hw ↦ by
    rcases Set.eq_univ_iff_forall.mp hcov w with hw₁ | hw₂
    · exact Or.inr hw₁
    · by_cases hwL : w ∈ L₂
      · exact Or.inl (Or.inl ⟨hw, hwL⟩)
      · exact Or.inl (Or.inr ⟨hw₂, hwL⟩)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ((T.neighborSet s ∩ L₂) ∪ (I₂ \ L₂) ∪ I₁).ncard ≤
      (T.neighborSet s ∩ L₂).ncard + (I₂ \ L₂).ncard + I₁.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  have hno_s : ((T.neighborSet s ∩ L₂).ncard : ℝ) ≤ (t₂ : ℝ) / 4 := by
    have := hno_center s; rw [isTreeCenter_iff] at this; exact le_of_not_gt this
  have hL_nat : (T.neighborSet s ∩ L₂).ncard ≤ t₂ / 4 := by
    have h4 : (4 * ((T.neighborSet s ∩ L₂).ncard : ℝ)) ≤ (t₂ : ℝ) := by linarith
    have h4n : 4 * (T.neighborSet s ∩ L₂).ncard ≤ t₂ := by exact_mod_cast h4
    omega
  have hsdiff := hT.card_sdiff_treeLeavesInPart₂_le ht₁ hBip hcov hc₁ hc₂
  dsimp only [L₂] at h1 h2 hL_nat hsdiff
  omega

lemma nonsingleton_bridge_card_le {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {t₁ : ℕ} {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hc₁ : I₁.ncard = t₁) (s : W) {𝒞 : Finset W}
    (h𝒞 : ∀ y ∈ 𝒞, T.Adj s y ∧ 2 ≤ (T.bridgeReachSet y s).ncard) :
    𝒞.card ≤ t₁ := by
  classical
  have hne : ∀ y ∈ 𝒞, (T.bridgeReachSet y s ∩ I₁).Nonempty := fun y hy ↦ by
    have h2 : 1 < (T.bridgeReachSet y s).ncard := (h𝒞 y hy).2
    obtain ⟨z, hz, hzy⟩ := Set.exists_ne_of_one_lt_ncard h2 y
    have htree_y := hT.isTree_induce_bridgeReachSet y s
    let p := htree_y.uniquePath ⟨y, T.self_mem_bridgeReachSet y s⟩ ⟨z, hz⟩
    cases p with
    | nil => exact False.elim (hzy rfl)
    | @cons _ w _ hyw _ =>
      rcases hBip.mem_of_adj (show T.Adj y w.1 from hyw) with ⟨hy₁, _⟩ | ⟨_, hw₁⟩
      · exact ⟨y, T.self_mem_bridgeReachSet y s, hy₁⟩
      · exact ⟨w.1, w.2, hw₁⟩
  let f : 𝒞 → I₁ := fun y ↦ ⟨(hne y.1 y.2).some, (hne y.1 y.2).some_mem.2⟩
  have hf_inj : Function.Injective f := fun y₁ y₂ heq ↦ by
    have h1 : (f y₁).1 ∈ T.bridgeReachSet y₁.1 s := (hne y₁.1 y₁.2).some_mem.1
    have h2 : (f y₂).1 ∈ T.bridgeReachSet y₂.1 s := (hne y₂.1 y₂.2).some_mem.1
    rw [congrArg Subtype.val heq] at h1
    by_contra hne_y
    exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet s
      (i := ⟨y₁.1, (h𝒞 y₁.1 y₁.2).1⟩) (j := ⟨y₂.1, (h𝒞 y₂.1 y₂.2).1⟩)
      (fun h ↦ hne_y (Subtype.ext (Subtype.mk.inj h)))) h1 h2
  have hle := Nat.card_le_card_of_injective f hf_inj
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq, hc₁] at hle

lemma isTree_singleton {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (x : W) :
    (T.induce ({x} : Set W)).IsTree := by
  refine ⟨⟨fun a b ↦ ?_⟩, hT.isAcyclic.induce _⟩
  rw [show a = ⟨x, Set.mem_singleton x⟩ from Subtype.ext (Set.mem_singleton_iff.mp a.2),
    show b = ⟨x, Set.mem_singleton x⟩ from Subtype.ext (Set.mem_singleton_iff.mp b.2)]

lemma t₁_ge_300_of_prefix_bound {t₁ t₂ Δ c_ns s_all s_top : ℕ}
    (ht₁ : 1 ≤ t₁) (hΔ_pos : 1 ≤ Δ) (hc : c_ns ≤ t₁) (hΔ : Δ ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hs : (3 * t₂ + 3) / 4 ≤ s_all) (htop : s_top ≤ t₁ + Δ + (Δ + 149) / 150 - 1)
    (hmul : Δ * s_all ≤ c_ns * s_top) : 300 ≤ t₁ := by
  by_contra hlt; push Not at hlt
  set q := (Δ + 149) / 150
  have h4 : 3 * t₂ ≤ 4 * ((3 * t₂ + 3) / 4) := by omega
  have hq150 : 150 * q ≤ Δ + 149 := by dsimp only [q]; omega
  have h150 : 150 * s_top ≤ 150 * t₁ + 151 * Δ := by omega
  have h1 : 150 * (Δ * (1500 * t₁)) ≤ 150 * (4 * (Δ * s_all)) := by
    have : 1500 * t₁ ≤ 4 * s_all := by omega
    nlinarith
  have h2 : 150 * (4 * (Δ * s_all)) ≤ 150 * (4 * (c_ns * s_top)) := by gcongr
  have h3 : 150 * (4 * (c_ns * s_top)) ≤ 4 * t₁ * (150 * t₁ + 151 * Δ) := by
    calc 150 * (4 * (c_ns * s_top))
        = 4 * c_ns * (150 * s_top) := by ring
      _ ≤ 4 * t₁ * (150 * t₁ + 151 * Δ) := by gcongr
  have hcomb : 225000 * (Δ * t₁) ≤ 600 * (t₁ * t₁) + 604 * (Δ * t₁) := by
    calc 225000 * (Δ * t₁) = 150 * (Δ * (1500 * t₁)) := by ring
      _ ≤ 150 * (4 * (Δ * s_all)) := h1
      _ ≤ 150 * (4 * (c_ns * s_top)) := h2
      _ ≤ 4 * t₁ * (150 * t₁ + 151 * Δ) := h3
      _ = 600 * (t₁ * t₁) + 604 * (Δ * t₁) := by ring
  have ht1_le : t₁ ≤ 299 := by omega
  have hsq : t₁ * t₁ ≤ 299 * (Δ * t₁) := by nlinarith
  have hpos : 0 < Δ * t₁ := Nat.mul_pos hΔ_pos ht₁
  omega

private lemma mem_biUnion_bridgeReachSet_iff_of_adj {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (s : W) {𝒮 : Finset W} (h𝒮 : ∀ y ∈ 𝒮, T.Adj s y)
    {z p : W} (hz : z ≠ s) (hps : p ≠ s) (hpz : T.Adj p z) :
    (z ∈ ⋃ y ∈ (𝒮 : Set W), T.bridgeReachSet y s) ↔
      (p ∈ ⋃ y ∈ (𝒮 : Set W), T.bridgeReachSet y s) := by
  have hc_z : z ∈ ({s}ᶜ : Set W) := hz
  rw [← hT.biUnion_bridgeReachSet_neighborSet s] at hc_z
  obtain ⟨y, hsy, hzy⟩ := Set.mem_iUnion₂.mp hc_z
  have hpy : p ∈ T.bridgeReachSet y s := by
    rw [mem_bridgeReachSet] at hzy ⊢
    refine hzy.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hpz.symm, fun heq ↦ ?_⟩))
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1⟩ | ⟨h1, _⟩
    exacts [hps h1, hz h1]
  have hmem : ∀ u, u ∈ T.bridgeReachSet y s →
      ((u ∈ ⋃ y' ∈ (𝒮 : Set W), T.bridgeReachSet y' s) ↔ y ∈ 𝒮) := fun u hu ↦ by
    refine ⟨fun h ↦ ?_, fun hy𝒮 ↦ Set.mem_biUnion hy𝒮 hu⟩
    obtain ⟨y', hy'𝒮, huy'⟩ := Set.mem_iUnion₂.mp h
    by_cases hyy' : y = y'
    · exact hyy' ▸ hy'𝒮
    · exact False.elim (Set.disjoint_left.mp
        (hT.pairwise_disjoint_bridgeReachSet_neighborSet s
          (i := ⟨y, hsy⟩) (j := ⟨y', h𝒮 y' hy'𝒮⟩) (fun h' ↦ hyy' (Subtype.mk.inj h')))
        hu huy')
  exact (hmem z hzy).trans (hmem p hpy).symm

private lemma ncard_biUnion_bridgeReachSet_inter {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (s : W) {𝒮 : Finset W} (h𝒮 : ∀ y ∈ 𝒮, T.Adj s y) (A : Set W) :
    ((⋃ y ∈ (𝒮 : Set W), T.bridgeReachSet y s) ∩ A).ncard =
      ∑ y ∈ 𝒮, (T.bridgeReachSet y s ∩ A).ncard := by
  classical
  have := Fintype.ofFinite W
  let g : W → Finset W := fun y ↦ (T.bridgeReachSet y s ∩ A).toFinset
  have hdisj : Set.PairwiseDisjoint (𝒮 : Set W) (fun y ↦ T.bridgeReachSet y s) :=
    fun y₁ hy₁ y₂ hy₂ hne ↦ hT.pairwise_disjoint_bridgeReachSet_neighborSet s
      (i := ⟨y₁, h𝒮 y₁ hy₁⟩) (j := ⟨y₂, h𝒮 y₂ hy₂⟩) (fun h ↦ hne (Subtype.mk.inj h))
  have heq : (⋃ y ∈ (𝒮 : Set W), T.bridgeReachSet y s) ∩ A =
      ((𝒮.biUnion g : Finset W) : Set W) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_coe,
      Finset.mem_biUnion, Set.mem_toFinset, g]
    exact ⟨fun ⟨⟨y, hy, hzy⟩, hzA⟩ ↦ ⟨y, hy, hzy, hzA⟩,
      fun ⟨y, hy, hzy, hzA⟩ ↦ ⟨⟨y, hy, hzy⟩, hzA⟩⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_biUnion fun y₁ hy₁ y₂ hy₂ hne ↦
    Set.disjoint_toFinset.mpr ((hdisj hy₁ hy₂ hne).mono Set.inter_subset_left
      Set.inter_subset_left)]
  exact Finset.sum_congr rfl fun y _ ↦ (Set.ncard_eq_toFinset_card' _).symm

/-! ### 2. Shared Centroid-Star Extension (`Step 2` & `Step 3`) -/

private lemma exists_copy_from_centroid_star {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {X Y : Finset (Fin n)} (hdisjXY : Disjoint X Y)
    (s : W) (𝒮 rest : Finset W)
    (hrest_iff : ∀ y : W, y ∈ rest ↔ T.Adj s y ∧ y ∉ 𝒮)
    {u : Fin n} (huX : u ∈ X)
    (targetS targetRest : Finset (Fin n))
    (htgt_disj : targetS = X ∧ targetRest = Y ∨ targetS = Y ∧ targetRest = X)
    (h𝒮_deg : 𝒮.card ≤ (H.neighborFinset u ∩ targetS).card)
    (hrest_deg : rest.card ≤ (H.neighborFinset u ∩ targetRest).card)
    (inX : Set W) (target : W → Set (Fin n))
    (htarget_X : ∀ z, z ∈ inX → target z = (X : Set (Fin n)))
    (htarget_Y : ∀ z, z ∉ inX → target z = (Y : Set (Fin n)))
    (hs_in : u ∈ target s)
    (hy_inS : ∀ y ∈ 𝒮, (targetS : Set (Fin n)) ⊆ target y)
    (hy_rest : ∀ y ∈ rest, (targetRest : Set (Fin n)) ⊆ target y)
    (hboundX : ∀ z ∉ insert s (T.neighborSet s), z ∈ inX → ∀ p : W, T.Adj p z →
      ∀ v_p ∈ target p, inX.ncard - 1 < (H.neighborSet v_p ∩ target z).ncard)
    (hboundY : ∀ z ∉ insert s (T.neighborSet s), z ∉ inX → ∀ p : W, T.Adj p z →
      ∀ v_p ∈ target p, (inXᶜ : Set W).ncard - 1 < (H.neighborSet v_p ∩ target z).ncard) :
    T ⊑ H := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨M_S, hMS_sub, hMS_card⟩ := Finset.exists_subset_card_eq h𝒮_deg
  obtain ⟨M_R, hMR_sub, hMR_card⟩ := Finset.exists_subset_card_eq hrest_deg
  let e_S : 𝒮 ≃ M_S := Fintype.equivOfCardEq (by simp [hMS_card])
  let e_R : rest ≃ M_R := Fintype.equivOfCardEq (by simp [hMR_card])
  let S₀ : Set W := insert s (T.neighborSet s)
  have hS₀_tree : (T.induce S₀).IsTree :=
    IsTree.isTree_induce_insert_subset_neighborSet hT s (Set.Subset.refl _)
  have hS_univ_tree : (T.induce (Set.univ : Set W)).IsTree := by
    have hiso : T ≃g T.induce (Set.univ : Set W) :=
      { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩, invFun := Subtype.val,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact hiso.isTree_iff.mp hT
  let φ₀_fun : S₀ → Fin n := fun x ↦
    if hxs : x.1 = s then u
    else if hx𝒮 : x.1 ∈ 𝒮 then (e_S ⟨x.1, hx𝒮⟩).1
    else (e_R ⟨x.1, (hrest_iff x.1).mpr
      ⟨(Set.mem_insert_iff.mp x.2).resolve_left hxs, hx𝒮⟩⟩).1
  have hdisj_SR : Disjoint targetS targetRest := by
    rcases htgt_disj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hdisjXY, hdisjXY.symm]
  have hφ₀_inj : Function.Injective φ₀_fun := by
    intro a b hab
    by_cases has : a.1 = s <;> by_cases hbs : b.1 = s
    · exact Subtype.ext (has.trans hbs.symm)
    · simp only [φ₀_fun, has, hbs, ↓reduceDIte] at hab
      split_ifs at hab with hb𝒮
      · exact False.elim (H.notMem_neighborFinset_self u
          (hab ▸ (Finset.mem_inter.mp (hMS_sub (e_S _).2)).1))
      · exact False.elim (H.notMem_neighborFinset_self u
          (hab ▸ (Finset.mem_inter.mp (hMR_sub (e_R _).2)).1))
    · simp only [φ₀_fun, has, hbs, ↓reduceDIte] at hab
      split_ifs at hab with ha𝒮
      · exact False.elim (H.notMem_neighborFinset_self u
          (hab.symm ▸ (Finset.mem_inter.mp (hMS_sub (e_S _).2)).1))
      · exact False.elim (H.notMem_neighborFinset_self u
          (hab.symm ▸ (Finset.mem_inter.mp (hMR_sub (e_R _).2)).1))
    · simp only [φ₀_fun, has, hbs, ↓reduceDIte] at hab
      by_cases ha𝒮 : a.1 ∈ 𝒮 <;> by_cases hb𝒮 : b.1 ∈ 𝒮 <;>
        simp only [ha𝒮, hb𝒮, ↓reduceDIte] at hab
      · exact Subtype.ext (congrArg (Subtype.val : ↥𝒮 → W) (e_S.injective (Subtype.ext hab)))
      · exact False.elim (Finset.disjoint_left.mp hdisj_SR
          (Finset.mem_inter.mp (hMS_sub (e_S _).2)).2
          (hab ▸ (Finset.mem_inter.mp (hMR_sub (e_R _).2)).2))
      · exact False.elim (Finset.disjoint_left.mp hdisj_SR
          (Finset.mem_inter.mp (hMS_sub (e_S _).2)).2
          (hab.symm ▸ (Finset.mem_inter.mp (hMR_sub (e_R _).2)).2))
      · exact Subtype.ext (congrArg (Subtype.val : ↥rest → W) (e_R.injective (Subtype.ext hab)))
  have hφ₀_adj : ∀ {a b : S₀}, (T.induce S₀).Adj a b → H.Adj (φ₀_fun a) (φ₀_fun b) := by
    intro a b hab
    have hab' : T.Adj a.1 b.1 := hab
    rcases Set.mem_insert_iff.mp a.2 with has | hsa <;>
      rcases Set.mem_insert_iff.mp b.2 with hbs | hsb
    · rw [has, hbs] at hab'; exact False.elim (T.loopless.irrefl s hab')
    · have hne : b.1 ≠ s := hsb.ne.symm
      simp only [φ₀_fun, has, hne, ↓reduceDIte]
      split_ifs with hb𝒮
      · exact (H.mem_neighborFinset u _).mp (Finset.mem_inter.mp (hMS_sub (e_S _).2)).1
      · exact (H.mem_neighborFinset u _).mp (Finset.mem_inter.mp (hMR_sub (e_R _).2)).1
    · have hne : a.1 ≠ s := hsa.ne.symm
      simp only [φ₀_fun, hne, hbs, ↓reduceDIte]
      split_ifs with ha𝒮
      · exact ((H.mem_neighborFinset u _).mp (Finset.mem_inter.mp (hMS_sub (e_S _).2)).1).symm
      · exact ((H.mem_neighborFinset u _).mp (Finset.mem_inter.mp (hMR_sub (e_R _).2)).1).symm
    · exfalso
      let c₁ : T.Walk s b.1 := .cons hsa (.cons hab' .nil)
      let c₂ : T.Walk s b.1 := .cons hsb .nil
      have hc₁ : c₁.IsPath := .cons (.cons .nil (by simp [hab'.ne])) (by simp [hsa.ne, hsb.ne])
      have hc₂ : c₂.IsPath := .cons .nil (by simp [hsb.ne])
      have heq := congrArg Walk.length
        (Subtype.mk.inj ((hT.isAcyclic.subsingleton_path s b.1).elim ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩))
      change 2 = 1 at heq; omega
  let φ₀ : (T.induce S₀).Copy H := ⟨⟨φ₀_fun, hφ₀_adj⟩, hφ₀_inj⟩
  have hφ₀_side : ∀ x : S₀, φ₀ x ∈ target x.1 := fun x ↦ by
    by_cases hxs : x.1 = s
    · change φ₀_fun x ∈ target x.1
      simp only [φ₀_fun, hxs, ↓reduceDIte]; exact hxs ▸ hs_in
    · have hsx : T.Adj s x.1 := (Set.mem_insert_iff.mp x.2).resolve_left hxs
      change φ₀_fun x ∈ target x.1
      by_cases hx𝒮 : x.1 ∈ 𝒮
      · simp only [φ₀_fun, hxs, hx𝒮, ↓reduceDIte]
        exact hy_inS x.1 hx𝒮 (Finset.mem_inter.mp (hMS_sub (e_S _).2)).2
      · simp only [φ₀_fun, hxs, hx𝒮, ↓reduceDIte]
        exact hy_rest x.1 ((hrest_iff x.1).mpr ⟨hsx, hx𝒮⟩)
          (Finset.mem_inter.mp (hMR_sub (e_R _).2)).2
  obtain ⟨ψ, _⟩ := exists_extend_forest_copy_greedy hT hS₀_tree hS_univ_tree
    (Set.subset_univ _) φ₀ target
    (fun z ⟨_, hz₀⟩ p _ hpz v_p hu₀ hu_not ↦ by
      have hv_side : v_p ∈ target p :=
        if hp₀ : p ∈ S₀ then hu₀ hp₀ ▸ hφ₀_side ⟨p, hp₀⟩ else hu_not hp₀
      have h_over : {x : S₀ | φ₀ x ∈ target z}.ncard +
          {x ∈ ((Set.univ : Set W) \ S₀) \ {z} | ¬ Disjoint (target x) (target z)}.ncard ≤
          (if z ∈ inX then inX.ncard else (inXᶜ : Set W).ncard) - 1 := by
        let Tset : Set W := if z ∈ inX then inX else inXᶜ
        have hTset_sub : Subtype.val '' {x : S₀ | φ₀ x ∈ target z} ∪
            {x ∈ ((Set.univ : Set W) \ S₀) \ {z} | ¬ Disjoint (target x) (target z)} ⊆
            Tset \ {z} := by
          rintro a (⟨x, hx, hxa⟩ | ⟨⟨⟨_, hx₀⟩, hxz⟩, hnd⟩)
          · subst hxa; refine ⟨?_, fun h ↦ hz₀ (h ▸ x.2)⟩
            have hxs := hφ₀_side x
            by_cases hzX : z ∈ inX
            · have hxX : x.1 ∈ inX := by
                by_contra hxnot
                rw [htarget_X z hzX] at hx; rw [htarget_Y x.1 hxnot] at hxs
                exact Finset.disjoint_left.mp hdisjXY hx hxs
              simpa [Tset, hzX] using hxX
            · have hxnot : x.1 ∉ inX := fun hxX ↦ by
                rw [htarget_Y z hzX] at hx; rw [htarget_X x.1 hxX] at hxs
                exact Finset.disjoint_left.mp hdisjXY hxs hx
              simpa [Tset, hzX] using hxnot
          · refine ⟨?_, hxz⟩
            by_cases hzX : z ∈ inX
            · have haX : a ∈ inX := by
                by_contra hanot
                rw [htarget_Y a hanot, htarget_X z hzX] at hnd
                exact hnd (Finset.disjoint_coe.mpr hdisjXY.symm)
              simpa [Tset, hzX] using haX
            · have hanot : a ∉ inX := fun haX ↦ by
                rw [htarget_X a haX, htarget_Y z hzX] at hnd
                exact hnd (Finset.disjoint_coe.mpr hdisjXY)
              simpa [Tset, hzX] using hanot
        have hdisj_ab : Disjoint (Subtype.val '' {x : S₀ | φ₀ x ∈ target z})
            {x ∈ ((Set.univ : Set W) \ S₀) \ {z} | ¬ Disjoint (target x) (target z)} :=
          Set.disjoint_left.mpr fun _ ⟨x, _, hxa⟩ hx ↦ hx.1.1.2 (hxa ▸ x.2)
        have hz_Tset : z ∈ Tset := by by_cases hzX : z ∈ inX <;> simp [Tset, hzX]
        have hsdiff_T := bdeg_ncard_sdiff_singleton hz_Tset
        have h1 := Set.ncard_le_ncard hTset_sub (Set.toFinite _)
        rw [Set.ncard_union_eq hdisj_ab (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective _ Subtype.val_injective] at h1
        have hTcard : Tset.ncard = if z ∈ inX then inX.ncard else (inXᶜ : Set W).ncard := by
          by_cases hzX : z ∈ inX <;> simp [Tset, hzX]
        omega
      by_cases hzX : z ∈ inX
      · simp only [hzX, ↓reduceIte] at h_over
        exact h_over.trans_lt (hboundX z hz₀ hzX p hpz v_p hv_side)
      · simp only [hzX, ↓reduceIte] at h_over
        exact h_over.trans_lt (hboundY z hz₀ hzX p hpz v_p hv_side))
  let e_univ : W ≃ (Set.univ : Set W) := (Equiv.Set.univ W).symm
  exact ⟨⟨⟨fun w ↦ ψ (e_univ w), fun h ↦ ψ.toHom.map_adj h⟩,
    fun a b h ↦ e_univ.injective (ψ.injective h)⟩⟩

/-- **Proposition 3.2, Case 2, Step 2 (`lines 558–563`)**: if some vertex `u ∈ X` has at least
`⌈Δ / 150⌉` red (`Gᶜ`) neighbors inside `X`, then `T ⊑ Gᶜ`. -/
theorem exists_copy_compl_of_red_same_side {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hdisjXY : Disjoint X Y)
    {Δ : ℕ} (hΔ : Δ ≤ t₁)
    (hXdeg : ∀ x ∈ X, t₂ - 2 * Δ ≤ (Gᶜ.neighborFinset x ∩ Y).card)
    (hYdeg : ∀ y ∈ Y, t₂ - 2 * Δ ≤ (Gᶜ.neighborFinset y ∩ X).card)
    {u : Fin n} (huX : u ∈ X) (hu_red : (Δ + 149) / 150 ≤ (Gᶜ.neighborFinset u ∩ X).card)
    (s : W) (hs_diff : ∀ y : W, T.Adj s y → (T.bridgeReachSet y s).ncard ≤ (t₁ + t₂) / 2)
    (𝒞_pos : Finset W) (h𝒞_sub : ∀ y ∈ 𝒞_pos, T.Adj s y) (h𝒞_card : 𝒞_pos.card ≤ t₁)
    (h𝒞_le : ∀ y ∈ 𝒞_pos, (T.bridgeReachSet y s ∩ I₁).ncard ≤ (T.bridgeReachSet y s ∩ I₂).ncard)
    (h𝒞_sum : 300 * t₁ ≤ ∑ y ∈ 𝒞_pos,
      ((T.bridgeReachSet y s ∩ I₂).ncard - (T.bridgeReachSet y s ∩ I₁).ncard)) :
    T ⊑ Gᶜ := by
  classical
  have := Fintype.ofFinite W
  let q : ℕ := (Δ + 149) / 150
  let w : W → ℕ := fun y ↦ (T.bridgeReachSet y s ∩ I₂).ncard - (T.bridgeReachSet y s ∩ I₁).ncard
  let m : ℕ := 𝒞_pos.card
  obtain ⟨σ, hσ_anti⟩ := bdeg_exists_antitone_fin_equiv
    (fun i : Fin m ↦ w ((Finset.equivFin 𝒞_pos).symm i).1)
  let e_pos : Fin m ≃ 𝒞_pos := σ.trans (Finset.equivFin 𝒞_pos).symm
  let k : ℕ := min q m
  let 𝒞' : Finset W := (Finset.univ.filter fun i : Fin m ↦ i.1 < k).image (fun i ↦ (e_pos i).1)
  have h𝒞'_sub : 𝒞' ⊆ 𝒞_pos := fun y hy ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact (e_pos i).2
  have h𝒞'_card : 𝒞'.card ≤ q := by
    refine Finset.card_image_le.trans ?_
    have hbij : (Finset.univ.filter fun i : Fin m ↦ i.1 < k).card ≤ (Finset.range q).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hi).2
          (min_le_left q m)))
        (fun _ _ _ _ h ↦ Fin.ext h)
    rwa [Finset.card_range] at hbij
  have h𝒞'_sum : 2 * Δ ≤ ∑ y ∈ 𝒞', w y := by
    by_cases hmq : m ≤ q
    · have hk : k = m := min_eq_right hmq
      have h𝒞'_eq : 𝒞' = 𝒞_pos := by
        ext y; simp only [𝒞', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hk]
        exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (e_pos i).2,
          fun hy ↦ ⟨e_pos.symm ⟨y, hy⟩, (e_pos.symm ⟨y, hy⟩).2, by simp⟩⟩
      rw [h𝒞'_eq]; change 300 * t₁ ≤ ∑ y ∈ 𝒞_pos, w y at h𝒞_sum; omega
    · have hqm : q ≤ m := by omega
      have hk : k = q := min_eq_left hqm
      have hm_pos : 0 < m := by omega
      have hsum_eq : ∑ y ∈ 𝒞', w y =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < q), w (e_pos i).1 := by
        dsimp only [𝒞']; simp only [hk]
        exact Finset.sum_image fun a _ b _ h ↦ e_pos.injective (Subtype.ext h)
      have hpre := antitone_prefix_sum_mul_ge hqm (fun i : Fin m ↦ w (e_pos i).1) hσ_anti
      have htot : ∑ i : Fin m, w (e_pos i).1 = ∑ y ∈ 𝒞_pos, w y :=
        (Equiv.sum_comp e_pos (fun y : 𝒞_pos ↦ w y.1)).trans (Finset.sum_coe_sort 𝒞_pos w)
      change 300 * t₁ ≤ ∑ y ∈ 𝒞_pos, w y at h𝒞_sum
      have hmul : q * (300 * m) ≤ m * (∑ y ∈ 𝒞', w y) := by
        calc q * (300 * m)
            ≤ q * (300 * t₁) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left 300 h𝒞_card)
          _ ≤ q * (∑ i : Fin m, w (e_pos i).1) := Nat.mul_le_mul_left q (htot ▸ h𝒞_sum)
          _ ≤ m * (∑ y ∈ 𝒞', w y) := by rwa [hsum_eq]
      have hdiv : 300 * q ≤ ∑ y ∈ 𝒞', w y := Nat.le_of_mul_le_mul_left (by linarith) hm_pos
      have hq_ge : 2 * Δ ≤ 300 * q := by dsimp only [q]; omega
      exact hq_ge.trans hdiv
  have hw_le : ∀ y ∈ 𝒞', w y ≤ (t₁ + t₂) / 2 := fun y hy ↦ by
    have hy_nbr : T.Adj s y := h𝒞_sub y (h𝒞'_sub hy)
    exact (Nat.sub_le _ _).trans ((Set.ncard_le_ncard Set.inter_subset_left
      (Set.toFinite _)).trans (hs_diff y hy_nbr))
  obtain ⟨𝒮, h𝒮_sub_𝒞', h𝒮_lo, h𝒮_hi⟩ :=
    exists_subset_sum_between_of_le 𝒞' w h𝒞'_sum hw_le (by omega : 2 * (2 * Δ) ≤ (t₁ + t₂) / 2)
  have h𝒮_sub : 𝒮 ⊆ 𝒞_pos := h𝒮_sub_𝒞'.trans h𝒞'_sub
  have h𝒮_nbr : ∀ y ∈ 𝒮, T.Adj s y := fun y hy ↦ h𝒞_sub y (h𝒮_sub hy)
  let rest : Finset W := (T.neighborSet s).toFinset \ 𝒮
  have hrest_iff : ∀ y : W, y ∈ rest ↔ T.Adj s y ∧ y ∉ 𝒮 := fun y ↦ by
    simp [rest, mem_neighborSet]
  have h𝒮_card : 𝒮.card ≤ (Gᶜ.neighborFinset u ∩ X).card :=
    (Finset.card_le_card h𝒮_sub_𝒞').trans (h𝒞'_card.trans hu_red)
  have hrest_card : rest.card ≤ (Gᶜ.neighborFinset u ∩ Y).card := by
    have h1 : rest.card ≤ (T.neighborSet s).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun y hy ↦ (hrest_iff y).mp hy |>.1) (Set.toFinite _)
    have h2 := card_neighborSet_le_quarter_add_two_mul hT ht₁ hBip hcov hc₁ hc₂ hno_center s
    have h3 := hXdeg u huX; omega
  let J₁ : Set W := if s ∈ I₁ then I₁ else I₂
  let J₂ : Set W := if s ∈ I₁ then I₂ else I₁
  have hJBip : T.IsBipartiteWith J₁ J₂ := by
    by_cases hs1 : s ∈ I₁ <;> simp [J₁, J₂, hs1, hBip, hBip.symm]
  have hJcov : J₁ ∪ J₂ = Set.univ := by
    by_cases hs1 : s ∈ I₁
    · simp only [J₁, J₂, hs1, ↓reduceIte]; exact hcov
    · simp only [J₁, J₂, hs1, ↓reduceIte]; rw [Set.union_comm]; exact hcov
  have hsJ₁ : s ∈ J₁ := by
    by_cases hs1 : s ∈ I₁
    · simp [J₁, hs1]
    · simp only [J₁, hs1, ↓reduceIte]; exact (Set.eq_univ_iff_forall.mp hcov s).resolve_left hs1
  let K_𝒮 : Set W := ⋃ y ∈ (𝒮 : Set W), T.bridgeReachSet y s
  let inX : Set W := (J₁ \ K_𝒮) ∪ (J₂ ∩ K_𝒮)
  let target : W → Set (Fin n) := fun z ↦ if z ∈ inX then (X : Set (Fin n)) else (Y : Set (Fin n))
  have hs_not_K : s ∉ K_𝒮 := fun hsK ↦ by
    obtain ⟨y, hy𝒮, hsy⟩ := Set.mem_iUnion₂.mp hsK
    exact (hT.isTree.isBridge_of_adj (h𝒮_nbr y hy𝒮)).notMem_bridgeReachSet_swap hsy
  have hK_I₁_card : (K_𝒮 ∩ I₁).ncard = ∑ y ∈ 𝒮, (T.bridgeReachSet y s ∩ I₁).ncard :=
    ncard_biUnion_bridgeReachSet_inter hT.isTree s h𝒮_nbr I₁
  have hK_I₂_card : (K_𝒮 ∩ I₂).ncard = ∑ y ∈ 𝒮, (T.bridgeReachSet y s ∩ I₂).ncard :=
    ncard_biUnion_bridgeReachSet_inter hT.isTree s h𝒮_nbr I₂
  have hf𝒮_eq : (K_𝒮 ∩ I₂).ncard - (K_𝒮 ∩ I₁).ncard = ∑ y ∈ 𝒮, w y := by
    rw [hK_I₂_card, hK_I₁_card]
    have hadd : ∑ y ∈ 𝒮, (T.bridgeReachSet y s ∩ I₁).ncard + ∑ y ∈ 𝒮, w y =
        ∑ y ∈ 𝒮, (T.bridgeReachSet y s ∩ I₂).ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy ↦ by have := h𝒞_le y (h𝒮_sub hy); dsimp only [w]; omega
    omega
  have hK_le : (K_𝒮 ∩ I₁).ncard ≤ (K_𝒮 ∩ I₂).ncard := by
    rw [hK_I₁_card, hK_I₂_card]; exact Finset.sum_le_sum fun y hy ↦ h𝒞_le y (h𝒮_sub hy)
  have hinX_eq : inX.ncard = (J₁ \ K_𝒮).ncard + (J₂ ∩ K_𝒮).ncard :=
    Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2)
      (Set.toFinite _) (Set.toFinite _)
  have hinY_eq : (inXᶜ : Set W).ncard = (J₁ ∩ K_𝒮).ncard + (J₂ \ K_𝒮).ncard := by
    have heq : inXᶜ = (J₁ ∩ K_𝒮) ∪ (J₂ \ K_𝒮) := by
      ext z; simp only [Set.mem_compl_iff, inX, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
      rcases Set.eq_univ_iff_forall.mp hJcov z with hz1 | hz2
      · have := Set.disjoint_left.mp hJBip.disjoint hz1; tauto
      · have := Set.disjoint_right.mp hJBip.disjoint hz2; tauto
    have hdisj_c : Disjoint (J₁ ∩ K_𝒮) (J₂ \ K_𝒮) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [heq, Set.ncard_union_eq hdisj_c (Set.toFinite _) (Set.toFinite _)]
  have hJ₁s : (J₁ \ K_𝒮).ncard + (J₁ ∩ K_𝒮).ncard = J₁.ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left : J₁ ∩ K_𝒮 ⊆ J₁) (Set.toFinite J₁)
    rwa [show J₁ \ (J₁ ∩ K_𝒮) = J₁ \ K_𝒮 from by ext; simp] at h
  have hJ₂s : (J₂ \ K_𝒮).ncard + (J₂ ∩ K_𝒮).ncard = J₂.ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left : J₂ ∩ K_𝒮 ⊆ J₂) (Set.toFinite J₂)
    rwa [show J₂ \ (J₂ ∩ K_𝒮) = J₂ \ K_𝒮 from by ext; simp] at h
  have hinX_le : inX.ncard ≤ t₂ - 2 * Δ := by
    by_cases hs1 : s ∈ I₁ <;> simp only [J₁, J₂, hs1, ↓reduceIte] at hinX_eq hJ₁s hJ₂s
    · rw [hc₁] at hJ₁s; rw [hc₂] at hJ₂s
      rw [Set.inter_comm I₂ K_𝒮] at hinX_eq
      rw [Set.inter_comm I₁ K_𝒮] at hJ₁s; rw [Set.inter_comm I₂ K_𝒮] at hJ₂s; omega
    · rw [hc₂] at hJ₁s; rw [hc₁] at hJ₂s
      rw [Set.inter_comm I₁ K_𝒮] at hinX_eq
      rw [Set.inter_comm I₂ K_𝒮] at hJ₁s; rw [Set.inter_comm I₁ K_𝒮] at hJ₂s; omega
  have hinYc_le : (inXᶜ : Set W).ncard ≤ t₂ - 2 * Δ := by
    by_cases hs1 : s ∈ I₁ <;> simp only [J₁, J₂, hs1, ↓reduceIte] at hinY_eq hJ₁s hJ₂s
    · rw [hc₁] at hJ₁s; rw [hc₂] at hJ₂s
      rw [Set.inter_comm I₁ K_𝒮] at hinY_eq
      rw [Set.inter_comm I₁ K_𝒮] at hJ₁s; rw [Set.inter_comm I₂ K_𝒮] at hJ₂s; omega
    · rw [hc₂] at hJ₁s; rw [hc₁] at hJ₂s
      rw [Set.inter_comm I₂ K_𝒮] at hinY_eq
      rw [Set.inter_comm I₂ K_𝒮] at hJ₁s; rw [Set.inter_comm I₁ K_𝒮] at hJ₂s; omega
  have hs_inX : s ∈ inX := Or.inl ⟨hsJ₁, hs_not_K⟩
  refine exists_copy_from_centroid_star hT.isTree Gᶜ hdisjXY s 𝒮 rest hrest_iff huX X Y
    (Or.inl ⟨rfl, rfl⟩) h𝒮_card hrest_card inX target
    (fun z hz ↦ by simp only [target, hz, ↓reduceIte])
    (fun z hz ↦ by simp only [target, hz, ↓reduceIte])
    (by simp only [target, hs_inX, ↓reduceIte, Finset.mem_coe, huX])
    (fun y hy𝒮 z hz ↦ by
      have hy_in : y ∈ inX := Or.inr ⟨hJBip.mem_of_mem_adj hsJ₁ (h𝒮_nbr y hy𝒮),
        Set.mem_biUnion hy𝒮 (T.self_mem_bridgeReachSet y s)⟩
      simpa [target, hy_in] using hz)
    (fun y hyR z hz ↦ by
      obtain ⟨hsy, hny⟩ := (hrest_iff y).mp hyR
      have hnotJ₁ := Set.disjoint_right.mp hJBip.disjoint (hJBip.mem_of_mem_adj hsJ₁ hsy)
      have hnotK : y ∉ K_𝒮 := fun hyK ↦ by
        obtain ⟨y', hy'𝒮, hyy'⟩ := Set.mem_iUnion₂.mp hyK
        exact hny (by
          by_cases heq : y = y'
          · exact heq ▸ hy'𝒮
          · exact False.elim (Set.disjoint_left.mp
              (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet s
                (i := ⟨y, hsy⟩) (j := ⟨y', h𝒮_nbr y' hy'𝒮⟩) (fun h' ↦ heq (Subtype.mk.inj h')))
              (T.self_mem_bridgeReachSet y s) hyy'))
      have hnot_in : y ∉ inX := by simp [inX, hnotJ₁, hnotK]
      simpa [target, hnot_in] using hz)
    (fun z hz₀ hzX p hpz v_p hv_p ↦ by
      have hne_s : z ≠ s := fun h ↦ hz₀ (by subst h; exact Set.mem_insert z _)
      have hps : p ≠ s := fun h ↦ hz₀ (Set.mem_insert_of_mem s (h ▸ hpz))
      have hKp := mem_biUnion_bridgeReachSet_iff_of_adj hT.isTree s h𝒮_nbr hne_s hps hpz
      change z ∈ K_𝒮 ↔ p ∈ K_𝒮 at hKp
      have h_opp : z ∈ inX ↔ p ∉ inX := by
        rcases hJBip.mem_of_adj hpz with ⟨hp1, hz2⟩ | ⟨hp2, hz1⟩
        · have hp2' := Set.disjoint_left.mp hJBip.disjoint hp1
          have hz1' := Set.disjoint_right.mp hJBip.disjoint hz2
          simp only [inX, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, hz1', hz2, hp1, hp2',
            false_and, true_and, false_or, or_false, hKp, not_not]
        · have hp1' := Set.disjoint_right.mp hJBip.disjoint hp2
          have hz2' := Set.disjoint_left.mp hJBip.disjoint hz1
          simp only [inX, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, hz1, hz2', hp1', hp2,
            true_and, false_and, or_false, false_or, hKp]
      have hp_not : p ∉ inX := h_opp.mp hzX
      have hvY : v_p ∈ Y := by simpa [target, hp_not] using hv_p
      have hRHS : t₂ - 2 * Δ ≤ (Gᶜ.neighborSet v_p ∩ target z).ncard := by
        have hsub : ((Gᶜ.neighborFinset v_p ∩ X : Finset (Fin n)) : Set (Fin n)) ⊆
            Gᶜ.neighborSet v_p ∩ target z := fun w hw ↦ by
          simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hw
          exact ⟨hw.1, by simpa [target, hzX] using hw.2⟩
        exact (hYdeg v_p hvY).trans
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
      have hinX_pos : 1 ≤ inX.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hzX⟩
      omega)
    (fun z hz₀ hzX p hpz v_p hv_p ↦ by
      have hne_s : z ≠ s := fun h ↦ hz₀ (by subst h; exact Set.mem_insert z _)
      have hps : p ≠ s := fun h ↦ hz₀ (Set.mem_insert_of_mem s (h ▸ hpz))
      have hKp := mem_biUnion_bridgeReachSet_iff_of_adj hT.isTree s h𝒮_nbr hne_s hps hpz
      change z ∈ K_𝒮 ↔ p ∈ K_𝒮 at hKp
      have h_opp : z ∈ inX ↔ p ∉ inX := by
        rcases hJBip.mem_of_adj hpz with ⟨hp1, hz2⟩ | ⟨hp2, hz1⟩
        · have hp2' := Set.disjoint_left.mp hJBip.disjoint hp1
          have hz1' := Set.disjoint_right.mp hJBip.disjoint hz2
          simp only [inX, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, hz1', hz2, hp1, hp2',
            false_and, true_and, false_or, or_false, hKp, not_not]
        · have hp1' := Set.disjoint_right.mp hJBip.disjoint hp2
          have hz2' := Set.disjoint_left.mp hJBip.disjoint hz1
          simp only [inX, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, hz1, hz2', hp1', hp2,
            true_and, false_and, or_false, false_or, hKp]
      have hpX : p ∈ inX := not_not.mp fun hp ↦ hzX (h_opp.mpr hp)
      have hvX : v_p ∈ X := by simpa [target, hpX] using hv_p
      have hRHS : t₂ - 2 * Δ ≤ (Gᶜ.neighborSet v_p ∩ target z).ncard := by
        have hsub : ((Gᶜ.neighborFinset v_p ∩ Y : Finset (Fin n)) : Set (Fin n)) ⊆
            Gᶜ.neighborSet v_p ∩ target z := fun w hw ↦ by
          simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hw
          exact ⟨hw.1, by simpa [target, hzX] using hw.2⟩
        exact (hXdeg v_p hvX).trans
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
      have hinYc_pos : 1 ≤ (inXᶜ : Set W).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hzX⟩
      omega)

/-- **Proposition 3.2, Case 2, Step 3 (`lines 564–568`)**: if both `G[X]` and `G[Y]` have
minimum degree at least `t₂ - Δ - ⌈Δ / 150⌉`, `v ∈ X` has at least `Δ` blue neighbors in `Y`,
and `Δ` components of `T - s` have union size at least `t₁ + Δ + ⌈Δ / 150⌉`, then `T ⊑ G`. -/
theorem exists_copy_of_blue_large_union {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hdisjXY : Disjoint X Y)
    {Δ : ℕ} (hΔ_le : Δ ≤ t₁)
    (hXdeg : ∀ x ∈ X, t₂ - Δ - ((Δ + 149) / 150) ≤ (G.neighborFinset x ∩ X).card)
    (hYdeg : ∀ y ∈ Y, t₂ - Δ - ((Δ + 149) / 150) ≤ (G.neighborFinset y ∩ Y).card)
    {v : Fin n} (hvX : v ∈ X) (hv_cross : Δ ≤ (G.neighborFinset v ∩ Y).card)
    (s : W) (hs_diff : ∀ y : W, T.Adj s y → (T.bridgeReachSet y s).ncard ≤ (t₁ + t₂) / 2)
    (𝒞' : Finset W) (h𝒞'_sub : ∀ y ∈ 𝒞', T.Adj s y) (h𝒞'_card : 𝒞'.card ≤ Δ)
    (h𝒞'_sum : t₁ + Δ + ((Δ + 149) / 150) ≤ ∑ y ∈ 𝒞', (T.bridgeReachSet y s).ncard) :
    T ⊑ G := by
  classical
  have := Fintype.ofFinite W
  let q : ℕ := (Δ + 149) / 150
  have hq_le : q ≤ t₁ := by dsimp only [q]; omega
  obtain ⟨𝒮, h𝒮_sub, h𝒮_lo, h𝒮_hi⟩ := exists_subset_sum_between_of_le 𝒞'
    (fun y ↦ (T.bridgeReachSet y s).ncard) h𝒞'_sum (fun y hy ↦ hs_diff y (h𝒞'_sub y hy)) (by omega)
  have h𝒮_nbr : ∀ y ∈ 𝒮, T.Adj s y := fun y hy ↦ h𝒞'_sub y (h𝒮_sub hy)
  let rest : Finset W := (T.neighborSet s).toFinset \ 𝒮
  have hrest_iff : ∀ y : W, y ∈ rest ↔ T.Adj s y ∧ y ∉ 𝒮 := fun y ↦ by
    simp [rest, mem_neighborSet]
  have h𝒮_card : 𝒮.card ≤ (G.neighborFinset v ∩ Y).card :=
    (Finset.card_le_card h𝒮_sub).trans (h𝒞'_card.trans hv_cross)
  have hrest_card : rest.card ≤ (G.neighborFinset v ∩ X).card := by
    have h1 : rest.card ≤ (T.neighborSet s).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun y hy ↦ (hrest_iff y).mp hy |>.1) (Set.toFinite _)
    have h2 := card_neighborSet_le_quarter_add_two_mul hT ht₁ hBip hcov hc₁ hc₂ hno_center s
    have h3 := hXdeg v hvX; omega
  let K_𝒮 : Set W := ⋃ y ∈ (𝒮 : Set W), T.bridgeReachSet y s
  let inX : Set W := K_𝒮ᶜ
  let target : W → Set (Fin n) := fun z ↦ if z ∈ inX then (X : Set (Fin n)) else (Y : Set (Fin n))
  have hs_not_K : s ∉ K_𝒮 := fun hsK ↦ by
    obtain ⟨y, hy𝒮, hsy⟩ := Set.mem_iUnion₂.mp hsK
    exact (hT.isTree.isBridge_of_adj (h𝒮_nbr y hy𝒮)).notMem_bridgeReachSet_swap hsy
  have hK_card : K_𝒮.ncard = ∑ y ∈ 𝒮, (T.bridgeReachSet y s).ncard := by
    have := ncard_biUnion_bridgeReachSet_inter hT.isTree s h𝒮_nbr Set.univ
    simpa only [Set.inter_univ] using this
  have hKc_card : inX.ncard + (inXᶜ : Set W).ncard = t₁ + t₂ := by
    have h1 := Set.ncard_add_ncard_compl K_𝒮 (Set.toFinite _)
    rw [hT.card_eq, add_comm] at h1
    dsimp only [inX]; rwa [compl_compl]
  have hKc_le : (inXᶜ : Set W).ncard = K_𝒮.ncard := by dsimp only [inX]; rw [compl_compl]
  refine exists_copy_from_centroid_star hT.isTree G hdisjXY s 𝒮 rest hrest_iff hvX Y X
    (Or.inr ⟨rfl, rfl⟩) h𝒮_card hrest_card inX target
    (fun z hz ↦ by simp only [target, hz, ↓reduceIte])
    (fun z hz ↦ by simp only [target, hz, ↓reduceIte])
    (by simp only [target, inX, Set.mem_compl_iff, hs_not_K, not_false_eq_true, ↓reduceIte,
      Finset.mem_coe, hvX])
    (fun y hy𝒮 z hz ↦ by
      have hyK : y ∉ inX := not_not.mpr (Set.mem_biUnion hy𝒮 (T.self_mem_bridgeReachSet y s))
      simpa [target, hyK] using hz)
    (fun y hyR z hz ↦ by
      obtain ⟨hsy, hny⟩ := (hrest_iff y).mp hyR
      have hy_in : y ∈ inX := fun hyK ↦ by
        obtain ⟨y', hy'𝒮, hyy'⟩ := Set.mem_iUnion₂.mp hyK
        exact hny (by
          by_cases heq : y = y'
          · exact heq ▸ hy'𝒮
          · exact False.elim (Set.disjoint_left.mp
              (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet s
                (i := ⟨y, hsy⟩) (j := ⟨y', h𝒮_nbr y' hy'𝒮⟩) (fun h' ↦ heq (Subtype.mk.inj h')))
              (T.self_mem_bridgeReachSet y s) hyy'))
      simpa [target, hy_in] using hz)
    (fun z hz₀ hzX p hpz v_p hv_p ↦ by
      have hne_s : z ≠ s := fun h ↦ hz₀ (by subst h; exact Set.mem_insert z _)
      have hps : p ≠ s := fun h ↦ hz₀ (Set.mem_insert_of_mem s (h ▸ hpz))
      have hKp := mem_biUnion_bridgeReachSet_iff_of_adj hT.isTree s h𝒮_nbr hne_s hps hpz
      change z ∈ K_𝒮 ↔ p ∈ K_𝒮 at hKp
      have h_same : z ∈ inX ↔ p ∈ inX := by simp [inX, hKp]
      have hpX : p ∈ inX := h_same.mp hzX
      have hvX' : v_p ∈ X := by simpa [target, hpX] using hv_p
      have hRHS : t₂ - Δ - q ≤ (G.neighborSet v_p ∩ target z).ncard := by
        have hsub : ((G.neighborFinset v_p ∩ X : Finset (Fin n)) : Set (Fin n)) ⊆
            G.neighborSet v_p ∩ target z := fun w hw ↦ by
          simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hw
          exact ⟨hw.1, by simpa [target, hzX] using hw.2⟩
        exact (hXdeg v_p hvX').trans
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
      have hinX_pos : 1 ≤ inX.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hzX⟩
      omega)
    (fun z hz₀ hzX p hpz v_p hv_p ↦ by
      have hne_s : z ≠ s := fun h ↦ hz₀ (by subst h; exact Set.mem_insert z _)
      have hps : p ≠ s := fun h ↦ hz₀ (Set.mem_insert_of_mem s (h ▸ hpz))
      have hKp := mem_biUnion_bridgeReachSet_iff_of_adj hT.isTree s h𝒮_nbr hne_s hps hpz
      change z ∈ K_𝒮 ↔ p ∈ K_𝒮 at hKp
      have h_same : z ∈ inX ↔ p ∈ inX := by simp [inX, hKp]
      have hp_not : p ∉ inX := fun h ↦ hzX (h_same.mpr h)
      have hvY : v_p ∈ Y := by simpa [target, hp_not] using hv_p
      have hRHS : t₂ - Δ - q ≤ (G.neighborSet v_p ∩ target z).ncard := by
        have hsub : ((G.neighborFinset v_p ∩ Y : Finset (Fin n)) : Set (Fin n)) ⊆
            G.neighborSet v_p ∩ target z := fun w hw ↦ by
          simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hw
          exact ⟨hw.1, by simpa [target, hzX] using hw.2⟩
        exact (hYdeg v_p hvY).trans
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
      have hKc_pos : 1 ≤ (inXᶜ : Set W).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hzX⟩
      omega)

/-! ### 3. Hall Sufficiency Criterion (`lines 572–576`) -/

/-- **Proposition 3.2, Case 2, Hall Criterion (`lines 572–576`)**: if `φ : (T.induce L₂ᶜ).Copy Gᶜ`
maps `I₁ → C` and every `v ∈ D` has `Gᶜ`-neighbors in `C` whose `φ`-preimages carry at least `Δ`
leaves of `L₂`, then `φ` extends to `T ⊑ Gᶜ`. -/
theorem exists_copy_compl_of_hall_leaf_parents {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₂ n : ℕ} {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ) (hc₂ : I₂.ncard = t₂)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C D : Finset (Fin n)} (hdisj : Disjoint C D) (hcovCD : C ∪ D = Finset.univ)
    (hD_ge : t₂ ≤ D.card)
    {Δ : ℕ} (hC_cross : ∀ x ∈ C, (G.neighborFinset x ∩ D).card ≤ Δ)
    (φ : (T.induce ((treeLeavesInPart₂ T I₂)ᶜ : Set W)).Copy Gᶜ)
    (hφ₁ : ∀ x : ((treeLeavesInPart₂ T I₂)ᶜ : Set W), x.1 ∈ I₁ → φ x ∈ C)
    (h_good : ∀ v ∈ D, ∃ Pv : Finset W,
      (∀ p ∈ Pv, p ∈ I₁ ∧ ∃ h : p ∈ (treeLeavesInPart₂ T I₂)ᶜ,
        φ ⟨p, h⟩ ∈ Gᶜ.neighborFinset v ∩ C) ∧
      Δ ≤ ∑ p ∈ Pv, (T.neighborSet p ∩ treeLeavesInPart₂ T I₂).ncard) :
    T ⊑ Gᶜ := by
  classical
  have := Fintype.ofFinite W
  let L₂ := treeLeavesInPart₂ T I₂
  let S_full := (L₂ᶜ : Set W)
  have hall := (exists_extend_tree_copy_of_hall hBip (Set.Subset.refl L₂) φ).mpr
  refine ⟨(hall ?_).choose⟩
  rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
  let U : Set (Fin n) :=
    {z : Fin n | ∃ p : S_full, (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ Gᶜ.Adj (φ p) z}
  let P_U : Set S_full := (φ : S_full → Fin n) ⁻¹' U
  have hlt' : U.ncard < L'.ncard + P_U.ncard := hlt
  have hℓ₀L₂ : ℓ₀ ∈ L₂ := hL'sub hℓ₀
  let p₀ : S_full := ⟨leafParent T ℓ₀, fun hp ↦
    Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2) hp.2⟩
  have hp₀C : φ p₀ ∈ C := hφ₁ p₀ (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2)
  have hUD_ge : D.card - Δ ≤ (U ∩ (D : Set (Fin n))).ncard := by
    have hsplit := bdeg_card_compl_inter_add G hdisj hp₀C
    have hle := hC_cross (φ p₀) hp₀C
    have hsub : ((Gᶜ.neighborFinset (φ p₀) ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆
        U ∩ (D : Set (Fin n)) := fun z hz ↦ by
      simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
      exact ⟨⟨p₀, ⟨ℓ₀, hℓ₀, adj_leafParent_of_isLeaf hℓ₀L₂.1⟩, hz.1⟩, hz.2⟩
    have hc := Set.ncard_coe_finset (Gᶜ.neighborFinset (φ p₀) ∩ D) ▸
      Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hU_split := bdeg_ncard_inter_add_compl hdisj hcovCD U
  let S_I₁ : Set S_full := {x : S_full | x.1 ∈ I₁}
  let S_I₂ : Set S_full := {x : S_full | x.1 ∈ I₂}
  have hpre_split : (P_U ∩ S_I₁).ncard + (P_U ∩ S_I₂).ncard = P_U.ncard := by
    have hdisjP : Disjoint (P_U ∩ S_I₁) (P_U ∩ S_I₂) := Set.disjoint_left.mpr fun _ h1 h2 ↦
      Set.disjoint_left.mp hBip.disjoint h1.2 h2.2
    have hunionP : (P_U ∩ S_I₁) ∪ (P_U ∩ S_I₂) = P_U := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, S_I₁, S_I₂, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hxP ↦ ?_⟩
      rcases Set.eq_univ_iff_forall.mp hcov x.1 with h1 | h2
      exacts [Or.inl ⟨hxP, h1⟩, Or.inr ⟨hxP, h2⟩]
    rw [← Set.ncard_union_eq hdisjP (Set.toFinite _) (Set.toFinite _), hunionP]
  have hpre_C : (P_U ∩ S_I₁).ncard ≤ (U ∩ (C : Set (Fin n))).ncard := by
    rw [← Set.ncard_image_of_injective (P_U ∩ S_I₁) φ.injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨x, ⟨hxU, hxI₁⟩, rfl⟩
    exact ⟨hxU, hφ₁ x hxI₁⟩
  have hSI₂_eq : S_I₂.ncard = (I₂ \ L₂).ncard := by
    have himg : Subtype.val '' S_I₂ = I₂ \ L₂ := Set.ext fun w ↦
      ⟨fun ⟨x, hx₂, hxw⟩ ↦ ⟨hxw ▸ hx₂, hxw ▸ x.2⟩, fun ⟨hw₂, hwS⟩ ↦ ⟨⟨w, hwS⟩, hw₂, rfl⟩⟩
    rw [← Set.ncard_image_of_injective S_I₂ Subtype.val_injective, himg]
  have hpre_D : (P_U ∩ S_I₂).ncard ≤ (I₂ \ L₂).ncard :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hSI₂_eq.le
  have hI₂_split : L₂.ncard + (I₂ \ L₂).ncard = t₂ := by
    rw [add_comm]
    exact (Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_right (Set.toFinite I₂)).trans hc₂
  have hL'_split : L'.ncard + (L₂ \ L').ncard = L₂.ncard := by
    rw [add_comm]; exact Set.ncard_sdiff_add_ncard_of_subset hL'sub (Set.toFinite L₂)
  have hUD_lt_D : (U ∩ (D : Set (Fin n))).ncard < D.card := by omega
  obtain ⟨v, hvD, hv_notU⟩ : ∃ v ∈ D, v ∉ U := by
    by_contra hnone; push Not at hnone
    have hD_sub : (D : Set (Fin n)) ⊆ U ∩ (D : Set (Fin n)) := fun z hz ↦ ⟨hnone z hz, hz⟩
    have hle := Set.ncard_le_ncard hD_sub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hle; omega
  have hL'_diff_lt : (L₂ \ L').ncard < Δ := by omega
  obtain ⟨Pv, hPv_sub, hPv_sum⟩ := h_good v hvD
  let leafSetOf : W → Finset W := fun p ↦ (T.neighborSet p ∩ L₂).toFinset
  have hdisj_leaf : Set.PairwiseDisjoint (Pv : Set W) leafSetOf := fun p₁ _ p₂ _ hne ↦ by
    dsimp only [Function.onFun, leafSetOf]; rw [Set.disjoint_toFinset]
    exact Set.disjoint_left.mpr fun ℓ ⟨h1, hℓL₂⟩ ⟨h2, _⟩ ↦
      hne (hℓL₂.1.eq_of_adj h1.symm h2.symm)
  have hbi_sub : Pv.biUnion leafSetOf ⊆ (L₂ \ L').toFinset := by
    intro ℓ hℓ
    obtain ⟨p, hpPv, hℓp⟩ := Finset.mem_biUnion.mp hℓ
    obtain ⟨_, hpS, hp_nbr⟩ := hPv_sub p hpPv
    obtain ⟨hpℓ, hℓL₂⟩ := Set.mem_toFinset.mp hℓp
    refine Set.mem_toFinset.mpr ⟨hℓL₂, fun hℓL' ↦ hv_notU ?_⟩
    exact ⟨⟨p, hpS⟩, ⟨ℓ, hℓL', hpℓ.symm⟩,
      ((Gᶜ.mem_neighborFinset v _).mp (Finset.mem_inter.mp hp_nbr).1).symm⟩
  have hsum_le : ∑ p ∈ Pv, (T.neighborSet p ∩ L₂).ncard ≤ (L₂ \ L').ncard := by
    calc ∑ p ∈ Pv, (T.neighborSet p ∩ L₂).ncard
        = ∑ p ∈ Pv, (leafSetOf p).card :=
          Finset.sum_congr rfl fun p _ ↦ Set.ncard_eq_toFinset_card' (T.neighborSet p ∩ L₂)
      _ = (Pv.biUnion leafSetOf).card := (Finset.card_biUnion hdisj_leaf).symm
      _ ≤ (L₂ \ L').toFinset.card := Finset.card_le_card hbi_sub
      _ = (L₂ \ L').ncard := (Set.ncard_eq_toFinset_card' (L₂ \ L')).symm
  change Δ ≤ ∑ p ∈ Pv, (T.neighborSet p ∩ L₂).ncard at hPv_sum
  omega

/-! ### 4. Step 5B: Heavy Leaf-Parent Avoidance (`lines 613–622`) -/

/-- **Proposition 3.2, Case 2, Step 5B (`lines 613–622`)**: when the light leaf-parents in `I₁`
have total leaf-degree strictly less than `t₂ / 2` and every `Δ` bridge components at `s` sum to
less than `3 * t₁`, embedding a heavy parent `s* ∈ I₁ \ {s}` into `v* ∈ C` and avoiding
`N_G(N_G(v*) ∩ D) ∩ C` yields `T ⊑ Gᶜ`. -/
theorem exists_copy_compl_case_heavy {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂) (ht₂_big : 150000 ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D)
    {Δ : ℕ} (hΔ_le : Δ ≤ t₁) (hD_ge : t₂ ≤ D.card) (hC_ge : t₂ - Δ ≤ C.card)
    (hC_cross : ∀ x ∈ C, (G.neighborFinset x ∩ D).card ≤ Δ)
    (hD_cross : ∀ y ∈ D, (G.neighborFinset y ∩ C).card ≤ Δ)
    (s : W) (hs_diff : ∀ y : W, T.Adj s y → (T.bridgeReachSet y s).ncard ≤ (t₁ + t₂) / 2)
    (hsmall : ∀ 𝒮 : Finset W, (∀ y ∈ 𝒮, T.Adj s y) → 𝒮.card ≤ Δ →
      ∑ y ∈ 𝒮, (T.bridgeReachSet y s).ncard < 3 * t₁)
    (P : Finset W) (hP : ∀ p, p ∈ P ↔ p ∈ I₁ ∧
      ((T.neighborSet p ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) ≤
        (t₂ : ℝ) / (8 * Real.log (t₂ : ℝ)))
    (hheavy : ∑ p ∈ P, ((T.neighborSet p ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) < (t₂ : ℝ) / 2) :
    T ⊑ Gᶜ := by
  classical
  have := Fintype.ofFinite W
  let L₂ := treeLeavesInPart₂ T I₂
  let S_full := (L₂ᶜ : Set W)
  let b : ℝ := (t₂ : ℝ) / (8 * Real.log (t₂ : ℝ))
  let H : Finset W := I₁.toFinset \ P
  have hlog_sq : 64 * (Real.log (t₂ : ℝ)) ^ 2 + 5 * (t₁ : ℝ) < (t₂ : ℝ) :=
    sixty_four_mul_log_sq_add_lt h500 ht₂_big
  have hlog_pos : 0 < Real.log (t₂ : ℝ) := by
    have : (1 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (by omega : 1 < t₂)
    exact Real.log_pos this
  let leafSetOf : W → Finset W := fun p ↦ (T.neighborSet p ∩ L₂).toFinset
  have hdisj_leaf : Set.PairwiseDisjoint (I₁ : Set W) leafSetOf := fun p₁ _ p₂ _ hne ↦ by
    dsimp only [Function.onFun, leafSetOf]; rw [Set.disjoint_toFinset]
    exact Set.disjoint_left.mpr fun ℓ ⟨h1, hℓL₂⟩ ⟨h2, _⟩ ↦
      hne (hℓL₂.1.eq_of_adj h1.symm h2.symm)
  have hsum_I₁ : ∑ p ∈ I₁.toFinset, (T.neighborSet p ∩ L₂).ncard = L₂.ncard := by
    have hbi : I₁.toFinset.biUnion leafSetOf = L₂.toFinset := by
      ext ℓ; simp only [Finset.mem_biUnion, Set.mem_toFinset, mem_neighborSet,
        Set.mem_inter_iff, leafSetOf]
      refine ⟨fun ⟨_, _, _, hℓ⟩ ↦ hℓ, fun hℓ ↦
        ⟨leafParent T ℓ, leafParent_mem_part₁ hBip hℓ.1 hℓ.2,
          (adj_leafParent_of_isLeaf hℓ.1).symm, hℓ⟩⟩
    rw [Set.ncard_eq_toFinset_card' L₂, ← hbi, Finset.card_biUnion
      (fun p₁ hp₁ p₂ hp₂ hne ↦ hdisj_leaf (Set.mem_toFinset.mp hp₁)
        (Set.mem_toFinset.mp hp₂) hne)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      dsimp only [leafSetOf]; exact Set.ncard_eq_toFinset_card' (T.neighborSet p ∩ L₂)
  have hsplit_PH : P ∪ H = I₁.toFinset ∧ Disjoint P H := by
    refine ⟨?_, disjoint_sdiff_self_right⟩
    ext p; simp only [H, Finset.mem_union, Finset.mem_sdiff, Set.mem_toFinset]
    exact ⟨fun h ↦ h.elim (fun hp ↦ (hP p).mp hp |>.1) And.left,
      fun hp ↦ by by_cases hpP : p ∈ P <;> [exact Or.inl hpP; exact Or.inr ⟨hp, hpP⟩]⟩
  have hL₂_ge : t₂ + 1 - t₁ ≤ L₂.ncard :=
    le_ncard_treeLeavesInPart₂ hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
  have hsum_H_gt : (t₂ : ℝ) / 2 - (t₁ : ℝ) <
      ∑ p ∈ H, ((T.neighborSet p ∩ L₂).ncard : ℝ) := by
    have hnat : ∑ p ∈ P, (T.neighborSet p ∩ L₂).ncard +
        ∑ p ∈ H, (T.neighborSet p ∩ L₂).ncard = L₂.ncard := by
      rw [← Finset.sum_union hsplit_PH.2, hsplit_PH.1]; exact hsum_I₁
    have hreal : ∑ p ∈ P, ((T.neighborSet p ∩ L₂).ncard : ℝ) +
        ∑ p ∈ H, ((T.neighborSet p ∩ L₂).ncard : ℝ) = (L₂.ncard : ℝ) := by exact_mod_cast hnat
    have hL₂r : (t₂ : ℝ) - (t₁ : ℝ) + 1 ≤ (L₂.ncard : ℝ) := by
      have : t₂ + 1 ≤ L₂.ncard + t₁ := by omega
      have h2 : (t₂ : ℝ) + 1 ≤ (L₂.ncard : ℝ) + (t₁ : ℝ) := by exact_mod_cast this
      linarith
    linarith
  let H' : Finset W := H.erase s
  have hno_s : ((T.neighborSet s ∩ L₂).ncard : ℝ) ≤ (t₂ : ℝ) / 4 := by
    have := hno_center s; rw [isTreeCenter_iff] at this; exact le_of_not_gt this
  have hsum_H'_gt : (t₂ : ℝ) / 4 - (t₁ : ℝ) <
      ∑ p ∈ H', ((T.neighborSet p ∩ L₂).ncard : ℝ) := by
    by_cases hsH : s ∈ H
    · have h1 := Finset.add_sum_erase H (fun p ↦ ((T.neighborSet p ∩ L₂).ncard : ℝ)) hsH
      linarith
    · rw [show H' = H from Finset.erase_eq_of_notMem hsH]
      have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
      linarith
  have hH'_ne : H'.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_H'_gt
    have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have ht1r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
    linarith
  have hH_gt : ∀ p ∈ H, b < ((T.neighborSet p ∩ L₂).ncard : ℝ) := fun p hp ↦ by
    have hp_mem := Finset.mem_sdiff.mp hp
    by_contra hle; push Not at hle
    exact hp_mem.2 ((hP p).mpr ⟨Set.mem_toFinset.mp hp_mem.1, hle⟩)
  have hcomp_ex : ∀ p ∈ H', ∃ y ∈ T.neighborSet s, p ∈ T.bridgeReachSet y s := fun p hp ↦ by
    have hp_ne : p ∈ ({s}ᶜ : Set W) := (Finset.mem_erase.mp hp).1
    rw [← hT.isTree.biUnion_bridgeReachSet_neighborSet s] at hp_ne
    obtain ⟨y, hy, hpy⟩ := Set.mem_iUnion₂.mp hp_ne
    exact ⟨y, hy, hpy⟩
  let compOf : W → W := fun p ↦ if hp : p ∈ H' then (hcomp_ex p hp).choose else s
  let 𝒞_H : Finset W := H'.image compOf
  have h𝒞_H_sub : ∀ y ∈ 𝒞_H, T.Adj s y := fun y hy ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    dsimp only [compOf]; simp only [hp, ↓reduceDIte]
    exact (hcomp_ex p hp).choose_spec.1
  have hs_not_leaf : ¬ T.IsLeaf s :=
    not_isLeaf_of_centroid hT.isTree (by rw [hT.fintypeCard_eq]; omega)
      (by simpa [hT.fintypeCard_eq] using hs_diff)
  have hleaf_in_bridge : ∀ p ∈ H',
      T.neighborSet p ∩ L₂ ⊆ T.bridgeReachSet (compOf p) s := fun p hp ℓ ⟨hpℓ, hℓL₂⟩ ↦ by
    have hp_ne : p ≠ s := (Finset.mem_erase.mp hp).1
    have hp_br : p ∈ T.bridgeReachSet (compOf p) s := by
      dsimp only [compOf]; simp only [hp, ↓reduceDIte]; exact (hcomp_ex p hp).choose_spec.2
    have hℓ_ne : ℓ ≠ s := fun hℓs ↦ hs_not_leaf (hℓs ▸ hℓL₂.1)
    rw [mem_bridgeReachSet] at hp_br ⊢
    refine hp_br.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hpℓ, fun heq ↦ ?_⟩))
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1⟩ | ⟨h1, _⟩
    exacts [hℓ_ne h1, hp_ne h1]
  have h𝒞_H_ge : ∀ y ∈ 𝒞_H, b < ((T.bridgeReachSet y s).ncard : ℝ) := fun y hy ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hle : (T.neighborSet p ∩ L₂).ncard ≤ (T.bridgeReachSet (compOf p) s).ncard :=
      Set.ncard_le_ncard (hleaf_in_bridge p hp) (Set.toFinite _)
    have hler : ((T.neighborSet p ∩ L₂).ncard : ℝ) ≤
        ((T.bridgeReachSet (compOf p) s).ncard : ℝ) := by exact_mod_cast hle
    exact lt_of_lt_of_le (hH_gt p (Finset.erase_subset s H hp)) hler
  have hΔ_le_𝒞H : Δ ≤ 𝒞_H.card := by
    by_contra hlt; push Not at hlt
    have hsmall_H := hsmall 𝒞_H h𝒞_H_sub hlt.le
    have hsum_le_𝒞H : ∑ p ∈ H', (T.neighborSet p ∩ L₂).ncard ≤
        ∑ y ∈ 𝒞_H, (T.bridgeReachSet y s).ncard := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem compOf hp)]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      let F_y := H'.filter fun p ↦ compOf p = y
      have hbi_sub : F_y.biUnion leafSetOf ⊆ (T.bridgeReachSet y s).toFinset := fun ℓ hℓ ↦ by
        obtain ⟨p, hp, hℓp⟩ := Finset.mem_biUnion.mp hℓ
        obtain ⟨hpH', hpy⟩ := Finset.mem_filter.mp hp
        exact Set.mem_toFinset.mpr (hpy ▸ hleaf_in_bridge p hpH' (Set.mem_toFinset.mp hℓp))
      have hdisj_Fy : Set.PairwiseDisjoint (F_y : Set W) leafSetOf := fun p₁ hp₁ p₂ hp₂ hne ↦
        hdisj_leaf (Set.mem_toFinset.mp (Finset.sdiff_subset (Finset.erase_subset s H
          (Finset.mem_filter.mp hp₁).1)))
          (Set.mem_toFinset.mp (Finset.sdiff_subset (Finset.erase_subset s H
          (Finset.mem_filter.mp hp₂).1))) hne
      calc ∑ p ∈ F_y, (T.neighborSet p ∩ L₂).ncard
          = ∑ p ∈ F_y, (leafSetOf p).card :=
            Finset.sum_congr rfl fun p _ ↦ Set.ncard_eq_toFinset_card' _
        _ = (F_y.biUnion leafSetOf).card := (Finset.card_biUnion hdisj_Fy).symm
        _ ≤ (T.bridgeReachSet y s).toFinset.card := Finset.card_le_card hbi_sub
        _ = (T.bridgeReachSet y s).ncard := (Set.ncard_eq_toFinset_card' _).symm
    have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have hreal : (∑ p ∈ H', ((T.neighborSet p ∩ L₂).ncard : ℝ)) < 3 * (t₁ : ℝ) := by
      have : ∑ p ∈ H', (T.neighborSet p ∩ L₂).ncard < 3 * t₁ := lt_of_le_of_lt hsum_le_𝒞H hsmall_H
      exact_mod_cast this
    linarith
  obtain ⟨𝒮, h𝒮_sub, h𝒮_card⟩ := Finset.exists_subset_card_eq hΔ_le_𝒞H
  have h𝒮_small : (∑ y ∈ 𝒮, ((T.bridgeReachSet y s).ncard : ℝ)) < 3 * (t₁ : ℝ) := by
    exact_mod_cast hsmall 𝒮 (fun y hy ↦ h𝒞_H_sub y (h𝒮_sub hy)) h𝒮_card.le
  have hΔ_lt_log : (Δ : ℝ) < 8 * Real.log (t₂ : ℝ) := by
    by_cases hΔ0 : Δ = 0
    · rw [hΔ0, Nat.cast_zero]; positivity
    · have hΔ_pos : 0 < Δ := Nat.pos_of_ne_zero hΔ0
      have h𝒮_ne : 𝒮.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_gt : (Δ : ℝ) * b < ∑ y ∈ 𝒮, ((T.bridgeReachSet y s).ncard : ℝ) := by
        have h1 : (Δ : ℝ) * b = ∑ _y ∈ 𝒮, b := by rw [Finset.sum_const, h𝒮_card, nsmul_eq_mul]
        rw [h1]
        exact Finset.sum_lt_sum (fun y hy ↦ (h𝒞_H_ge y (h𝒮_sub hy)).le)
          ⟨h𝒮_ne.choose, h𝒮_ne.choose_spec, h𝒞_H_ge _ (h𝒮_sub h𝒮_ne.choose_spec)⟩
      have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
      have hmul_lt : (Δ : ℝ) * b < (t₂ : ℝ) := by linarith
      have ht2_pos : (0 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (by omega : 0 < t₂)
      have hmul_eq : (Δ : ℝ) * b = (t₂ : ℝ) * ((Δ : ℝ) / (8 * Real.log (t₂ : ℝ))) := by
        dsimp only [b]; ring
      rw [hmul_eq] at hmul_lt
      have hdiv : (Δ : ℝ) / (8 * Real.log (t₂ : ℝ)) < 1 :=
        lt_of_mul_lt_mul_left (by simpa using hmul_lt) ht2_pos.le
      exact (div_lt_one (by positivity)).mp hdiv
  have hΔ_sq_lt : Δ * Δ + 5 * t₁ < t₂ := by
    have h1 : (Δ : ℝ) ^ 2 < (8 * Real.log (t₂ : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hΔ_lt_log (Nat.cast_nonneg Δ) (by decide)
    have h2 : (Δ : ℝ) ^ 2 + 5 * (t₁ : ℝ) < (t₂ : ℝ) := by linarith
    have h3 : ((Δ * Δ + 5 * t₁ : ℕ) : ℝ) < (t₂ : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  obtain ⟨sStar, hsStar_H'⟩ := hH'_ne
  have hsStar_H : sStar ∈ H := Finset.erase_subset s H hsStar_H'
  have hsStar_I₁ : sStar ∈ I₁ := Set.mem_toFinset.mp (Finset.sdiff_subset hsStar_H)
  have hsStar_leaves : Δ < (T.neighborSet sStar ∩ L₂).ncard := by
    have h1 := hH_gt sStar hsStar_H
    have h64 : (8 * Real.log (t₂ : ℝ)) ^ 2 < (t₂ : ℝ) := by
      have ht1nn : 0 ≤ (t₁ : ℝ) := Nat.cast_nonneg t₁; linarith
    have h2 : 8 * Real.log (t₂ : ℝ) < b := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    exact_mod_cast hΔ_lt_log.trans (h2.trans h1)
  obtain ⟨vStar, hvStar_C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  let Avoid : Finset (Fin n) := (G.neighborFinset vStar ∩ D).biUnion fun y ↦ G.neighborFinset y ∩ C
  have hAvoid_card : Avoid.card ≤ Δ * Δ := by
    calc Avoid.card
        ≤ ∑ y ∈ G.neighborFinset vStar ∩ D, (G.neighborFinset y ∩ C).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ G.neighborFinset vStar ∩ D, Δ := Finset.sum_le_sum fun y hy ↦
          hD_cross y (Finset.mem_inter.mp hy).2
      _ = (G.neighborFinset vStar ∩ D).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (hC_cross vStar hvStar_C)
  have hI₁_sub : I₁ ⊆ S_full := fun w hw hwL ↦ Set.disjoint_left.mp hBip.disjoint hw hwL.2
  have hsStar_S : sStar ∈ S_full := hI₁_sub hsStar_I₁
  have hS_full_tree : (T.induce S_full).IsTree :=
    IsTree.induce_compl_of_subset_leafSet hT.isTree (treeLeavesInPart₂_subset_leafSet T I₂)
      ⟨sStar, hsStar_S⟩
  let φ₀ : (T.induce ({sStar} : Set W)).Copy Gᶜ :=
    ⟨⟨fun _ ↦ vStar, fun {a b} h ↦ False.elim (T.ne_of_adj h (a.2.trans b.2.symm))⟩,
      fun a b _ ↦ Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
        (Set.mem_singleton_iff.mp b.2).symm)⟩
  let C' : Finset (Fin n) := C \ Avoid
  have hC'_ge : C.card - Δ * Δ ≤ C'.card := by
    have h1 := Finset.card_sdiff_add_card_inter C Avoid
    have h2 : (C ∩ Avoid).card ≤ Δ * Δ :=
      (Finset.card_le_card Finset.inter_subset_right).trans hAvoid_card
    dsimp only [C']; omega
  let target : W → Set (Fin n) := fun w ↦
    if w = sStar then {vStar} else if w ∈ I₁ then (C' : Set (Fin n)) else (D : Set (Fin n))
  have hI₂_sdiff : (I₂ \ L₂).ncard ≤ t₁ - 1 :=
    hT.card_sdiff_treeLeavesInPart₂_le ht₁ hBip hcov hc₁ hc₂
  obtain ⟨φ, hφ_ext, hφ_t⟩ := exists_extend_forest_copy_greedy hT.isTree
    (isTree_singleton hT.isTree sStar) hS_full_tree
    (Set.singleton_subset_iff.mpr hsStar_S) φ₀ target
    (fun w ⟨hwS, hw_not⟩ p hpS hpw u hu₀ hu_not ↦ by
      have hne_w : w ≠ sStar := fun h ↦ hw_not (h ▸ Set.mem_singleton sStar)
      have hu_side : u ∈ target p :=
        if hp₀ : p ∈ ({sStar} : Set W) then by
          rw [hu₀ hp₀, show φ₀ ⟨p, hp₀⟩ = vStar from rfl]
          simp [target, Set.mem_singleton_iff.mp hp₀]
        else hu_not hp₀
      by_cases hwI₁ : w ∈ I₁
      · have hpI₂ : p ∈ I₂ := hBip.mem_of_mem_adj hwI₁ hpw.symm
        have hp_not1 : p ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hpI₂
        have hp_ne : p ≠ sStar := fun h ↦ hp_not1 (h ▸ hsStar_I₁)
        have huD : u ∈ D := by simpa [target, hp_ne, hp_not1] using hu_side
        have hLHS_le : {x : ({sStar} : Set W) | φ₀ x ∈ target w}.ncard +
            {x ∈ (S_full \ {sStar}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤ t₁ := by
          have h1 : {x : ({sStar} : Set W) | φ₀ x ∈ target w}.ncard ≤ 1 := by
            have := Set.ncard_le_ncard (Set.subset_univ {x : ({sStar} : Set W) | φ₀ x ∈ target w})
              (Set.toFinite _)
            rw [Set.ncard_univ, Nat.card_coe_set_eq, Set.ncard_singleton] at this; exact this
          have h2 : {x ∈ (S_full \ {sStar}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
              t₁ - 1 := by
            have hsub : {x ∈ (S_full \ {sStar}) \ {w} | ¬ Disjoint (target x) (target w)} ⊆
                I₁ \ {sStar} := fun x ⟨⟨⟨_, hxs⟩, _⟩, hnd⟩ ↦ by
              have hx_ne : x ≠ sStar := fun h ↦ hxs (h ▸ Set.mem_singleton sStar)
              refine ⟨?_, hx_ne⟩
              by_contra hx1
              apply hnd; simp only [target, hx_ne, hne_w, hwI₁, hx1, ↓reduceIte]
              exact Finset.disjoint_coe.mpr (hpart.1.symm.mono (Finset.Subset.refl D)
                Finset.sdiff_subset)
            have hsdiff := bdeg_ncard_sdiff_singleton hsStar_I₁; rw [hc₁] at hsdiff
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by omega)
          omega
        have hRHS_ge : C.card - Δ * Δ - Δ ≤ (Gᶜ.neighborSet u ∩ target w).ncard := by
          have hGc_C : C.card - Δ ≤ (Gᶜ.neighborFinset u ∩ C).card := by
            have h1 := bdeg_card_compl_inter_add G hpart.1.symm huD
            have h2 := hD_cross u huD; omega
          have hC'_nbr : C.card - Δ - Δ * Δ ≤ (Gᶜ.neighborFinset u ∩ C').card := by
            have hsplit := Finset.card_sdiff_add_card_inter (Gᶜ.neighborFinset u ∩ C) Avoid
            have hsub_eq : (Gᶜ.neighborFinset u ∩ C) \ Avoid = Gᶜ.neighborFinset u ∩ C' := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_inter, C']; tauto
            have hle_av : ((Gᶜ.neighborFinset u ∩ C) ∩ Avoid).card ≤ Δ * Δ :=
              (Finset.card_le_card Finset.inter_subset_right).trans hAvoid_card
            rw [hsub_eq] at hsplit; omega
          have hsub_u : ((Gᶜ.neighborFinset u ∩ C' : Finset (Fin n)) : Set (Fin n)) ⊆
              Gᶜ.neighborSet u ∩ target w := fun z hz ↦ by
            simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
            exact ⟨hz.1, by simpa [target, hne_w, hwI₁] using hz.2⟩
          have hnc := Set.ncard_coe_finset (Gᶜ.neighborFinset u ∩ C') ▸
            Set.ncard_le_ncard hsub_u (Set.toFinite _)
          omega
        omega
      · have hwI₂ : w ∈ I₂ := (Set.eq_univ_iff_forall.mp hcov w).resolve_left hwI₁
        have hpI₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hwI₂ hpw.symm
        have huC : u ∈ C := by
          by_cases hps : p = sStar
          · exact (by simpa [target, hps] using hu_side : u = vStar) ▸ hvStar_C
          · have h1 : u ∈ C' := by simpa [target, hps, hpI₁] using hu_side
            exact Finset.sdiff_subset h1
        have hLHS_le : {x : ({sStar} : Set W) | φ₀ x ∈ target w}.ncard +
            {x ∈ (S_full \ {sStar}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
            t₁ - 1 := by
          have h1 : {x : ({sStar} : Set W) | φ₀ x ∈ target w}.ncard = 0 := by
            rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
            intro x hx
            have hxD : φ₀ x ∈ D := by simpa [target, hne_w, hwI₁] using hx
            have hval : φ₀ x = vStar := rfl
            exact Finset.disjoint_left.mp hpart.1 hvStar_C (hval ▸ hxD)
          have h2 : {x ∈ (S_full \ {sStar}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
              t₁ - 1 := by
            have hsub : {x ∈ (S_full \ {sStar}) \ {w} | ¬ Disjoint (target x) (target w)} ⊆
                I₂ \ L₂ := fun x ⟨⟨⟨hxS, hxs⟩, _⟩, hnd⟩ ↦ by
              have hx_ne : x ≠ sStar := fun h ↦ hxs (h ▸ Set.mem_singleton sStar)
              refine ⟨(Set.eq_univ_iff_forall.mp hcov x).resolve_left fun hx₁ ↦ ?_, hxS⟩
              apply hnd; simp only [target, hx_ne, hne_w, hwI₁, hx₁, ↓reduceIte]
              exact Finset.disjoint_coe.mpr
                (hpart.1.mono Finset.sdiff_subset (Finset.Subset.refl D))
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hI₂_sdiff
          omega
        have hRHS_ge : D.card - Δ ≤ (Gᶜ.neighborSet u ∩ target w).ncard := by
          have hGc_D : D.card - Δ ≤ (Gᶜ.neighborFinset u ∩ D).card := by
            have h1 := bdeg_card_compl_inter_add G hpart.1 huC
            have h2 := hC_cross u huC; omega
          have hsub_u : ((Gᶜ.neighborFinset u ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆
              Gᶜ.neighborSet u ∩ target w := fun z hz ↦ by
            simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
            exact ⟨hz.1, by simpa [target, hne_w, hwI₁] using hz.2⟩
          exact hGc_D.trans (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_u (Set.toFinite _))
        omega)
  have hφ_sStar : φ ⟨sStar, hsStar_S⟩ = vStar := hφ_ext ⟨sStar, Set.mem_singleton sStar⟩
  have hφ_I₁ : ∀ x : S_full, x.1 ∈ I₁ → φ x ∈ C := fun x hx₁ ↦ by
    by_cases hxs : x.1 = sStar
    · rw [show x = ⟨sStar, hsStar_S⟩ from Subtype.ext hxs, hφ_sStar]; exact hvStar_C
    · have hc' : φ x ∈ C' := by
        simpa [target, hxs, hx₁] using hφ_t x (fun h ↦ hxs (Set.mem_singleton_iff.mp h))
      exact Finset.sdiff_subset hc'
  have hφ_I₁_not : ∀ x : S_full, x.1 ∈ I₁ → x.1 ≠ sStar → φ x ∈ C' := fun x hx₁ hxs ↦ by
    simpa [target, hxs, hx₁] using hφ_t x (fun h ↦ hxs (Set.mem_singleton_iff.mp h))
  have hall := (exists_extend_tree_copy_of_hall hBip (Set.Subset.refl L₂) φ).mpr
  refine ⟨(hall ?_).choose⟩
  rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
  let U : Set (Fin n) :=
    {z : Fin n | ∃ p : S_full, (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ Gᶜ.Adj (φ p) z}
  let P_U : Set S_full := (φ : S_full → Fin n) ⁻¹' U
  have hlt' : U.ncard < L'.ncard + P_U.ncard := hlt
  have hℓ₀L₂ : ℓ₀ ∈ L₂ := hL'sub hℓ₀
  let p₀ : S_full := ⟨leafParent T ℓ₀, fun hp ↦
    Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2) hp.2⟩
  have hp₀C : φ p₀ ∈ C := hφ_I₁ p₀ (leafParent_mem_part₁ hBip hℓ₀L₂.1 hℓ₀L₂.2)
  have hUD_ge : D.card - Δ ≤ (U ∩ (D : Set (Fin n))).ncard := by
    have hsplit := bdeg_card_compl_inter_add G hpart.1 hp₀C
    have hle := hC_cross (φ p₀) hp₀C
    have hsub : ((Gᶜ.neighborFinset (φ p₀) ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆
        U ∩ (D : Set (Fin n)) := fun z hz ↦ by
      simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
      exact ⟨⟨p₀, ⟨ℓ₀, hℓ₀, adj_leafParent_of_isLeaf hℓ₀L₂.1⟩, hz.1⟩, hz.2⟩
    have hc := Set.ncard_coe_finset (Gᶜ.neighborFinset (φ p₀) ∩ D) ▸
      Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hU_split := bdeg_ncard_inter_add_compl hpart.1 hpart.2.1 U
  let S_I₁ : Set S_full := {x : S_full | x.1 ∈ I₁}
  let S_I₂ : Set S_full := {x : S_full | x.1 ∈ I₂}
  have hpre_split : (P_U ∩ S_I₁).ncard + (P_U ∩ S_I₂).ncard = P_U.ncard := by
    have hdisjP : Disjoint (P_U ∩ S_I₁) (P_U ∩ S_I₂) := Set.disjoint_left.mpr fun _ h1 h2 ↦
      Set.disjoint_left.mp hBip.disjoint h1.2 h2.2
    have hunionP : (P_U ∩ S_I₁) ∪ (P_U ∩ S_I₂) = P_U := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, S_I₁, S_I₂, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hxP ↦ ?_⟩
      rcases Set.eq_univ_iff_forall.mp hcov x.1 with h1 | h2
      exacts [Or.inl ⟨hxP, h1⟩, Or.inr ⟨hxP, h2⟩]
    rw [← Set.ncard_union_eq hdisjP (Set.toFinite _) (Set.toFinite _), hunionP]
  have hpre_C : (P_U ∩ S_I₁).ncard ≤ (U ∩ (C : Set (Fin n))).ncard := by
    rw [← Set.ncard_image_of_injective (P_U ∩ S_I₁) φ.injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨x, ⟨hxU, hxI₁⟩, rfl⟩; exact ⟨hxU, hφ_I₁ x hxI₁⟩
  have hSI₂_eq : S_I₂.ncard = (I₂ \ L₂).ncard := by
    have himg : Subtype.val '' S_I₂ = I₂ \ L₂ := Set.ext fun w ↦
      ⟨fun ⟨x, hx₂, hxw⟩ ↦ ⟨hxw ▸ hx₂, hxw ▸ x.2⟩, fun ⟨hw₂, hwS⟩ ↦ ⟨⟨w, hwS⟩, hw₂, rfl⟩⟩
    rw [← Set.ncard_image_of_injective S_I₂ Subtype.val_injective, himg]
  have hpre_D : (P_U ∩ S_I₂).ncard ≤ (I₂ \ L₂).ncard :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hSI₂_eq.le
  have hI₂_split : L₂.ncard + (I₂ \ L₂).ncard = t₂ := by
    rw [add_comm]
    exact (Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_right (Set.toFinite I₂)).trans hc₂
  have hL'_split : L'.ncard + (L₂ \ L').ncard = L₂.ncard := by
    rw [add_comm]; exact Set.ncard_sdiff_add_ncard_of_subset hL'sub (Set.toFinite L₂)
  have hUD_lt_D : (U ∩ (D : Set (Fin n))).ncard < D.card := by omega
  have hL'_diff_lt : (L₂ \ L').ncard < Δ := by omega
  have hex_sStar : ∃ ℓ ∈ L', ℓ ∈ T.neighborSet sStar ∩ L₂ := by
    by_contra hnone; push Not at hnone
    have hsub : T.neighborSet sStar ∩ L₂ ⊆ L₂ \ L' := fun ℓ hℓ ↦ ⟨hℓ.2, fun hℓ' ↦ hnone ℓ hℓ' hℓ⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _); omega
  have hex_other : ∃ ℓ ∈ L', ℓ ∉ T.neighborSet sStar ∩ L₂ := by
    by_contra hnone; push Not at hnone
    have hle := Set.ncard_le_ncard (fun ℓ hℓ ↦ hnone ℓ hℓ : L' ⊆ T.neighborSet sStar ∩ L₂)
      (Set.toFinite _)
    have hno_sStar : ((T.neighborSet sStar ∩ L₂).ncard : ℝ) ≤ (t₂ : ℝ) / 4 := by
      have := hno_center sStar; rw [isTreeCenter_iff] at this; exact le_of_not_gt this
    have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have hler : (L'.ncard : ℝ) ≤ ((T.neighborSet sStar ∩ L₂).ncard : ℝ) := by exact_mod_cast hle
    have hger : (t₂ : ℝ) - 2 * (t₁ : ℝ) < (L'.ncard : ℝ) := by
      have : t₂ < L'.ncard + 2 * t₁ := by omega
      have h2 : (t₂ : ℝ) < (L'.ncard : ℝ) + 2 * (t₁ : ℝ) := by exact_mod_cast this
      linarith
    linarith
  obtain ⟨ℓ_s, hℓs_L', hℓs_nbr⟩ := hex_sStar
  obtain ⟨ℓ_o, hℓo_L', hℓo_not⟩ := hex_other
  have hℓo_L₂ : ℓ_o ∈ L₂ := hL'sub hℓo_L'
  let p₁ : S_full := ⟨leafParent T ℓ_o, fun hp ↦
    Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓo_L₂.1 hℓo_L₂.2) hp.2⟩
  have hp₁_ne : p₁.1 ≠ sStar := fun heq ↦
    hℓo_not ⟨heq ▸ (adj_leafParent_of_isLeaf hℓo_L₂.1).symm, hℓo_L₂⟩
  have hp₁_C' : φ p₁ ∈ C' := hφ_I₁_not p₁ (leafParent_mem_part₁ hBip hℓo_L₂.1 hℓo_L₂.2) hp₁_ne
  have hD_sub_U : (D : Set (Fin n)) ⊆ U ∩ (D : Set (Fin n)) := fun y hyD ↦ by
    refine ⟨?_, hyD⟩
    by_cases hyG : G.Adj vStar y
    · refine ⟨p₁, ⟨ℓ_o, hℓo_L', adj_leafParent_of_isLeaf hℓo_L₂.1⟩, ?_⟩
      have hne_p₁ : φ p₁ ≠ y := fun h ↦
        Finset.disjoint_left.mp hpart.1 (Finset.sdiff_subset hp₁_C') (h ▸ hyD)
      refine ⟨hne_p₁, fun hG ↦ (Finset.mem_sdiff.mp hp₁_C').2 ?_⟩
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset vStar y).mpr hyG, hyD⟩,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y (φ p₁)).mpr hG.symm,
          Finset.sdiff_subset hp₁_C'⟩⟩
    · have hne_v : vStar ≠ y := fun h ↦ Finset.disjoint_left.mp hpart.1 hvStar_C (h ▸ hyD)
      exact ⟨⟨sStar, hsStar_S⟩, ⟨ℓ_s, hℓs_L', hℓs_nbr.1.symm⟩,
        hφ_sStar.symm ▸ ⟨hne_v, hyG⟩⟩
  have hle_D := Set.ncard_le_ncard hD_sub_U (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle_D; omega

end BoundedDegNoCenter

end Papers.arxiv_2606_11410

