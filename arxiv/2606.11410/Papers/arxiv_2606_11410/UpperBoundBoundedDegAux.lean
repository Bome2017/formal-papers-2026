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

public import Papers.arxiv_2606_11410.CommonBipartite

/-!
# Bounded-Degree Upper Bound Helpers and Hoeffding Concentration

Shared partition-degree helpers and finite-space Hoeffding concentration bounds for Section 3.3
(`Proposition \ref{mainlem3}`, lines 525–622) of Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- `bdeg_part_degrees`, `bdeg_degree_add_compl`, `bdeg_card_compl_inter_add`,
  `bdeg_ncard_inter_add_compl`, `bdeg_exists_antitone_fin_equiv`: partition and degree helpers.
- `hoeffding_fin10_count_lt`: finite-space Hoeffding concentration on `Fin r → Fin 10`.
- `twenty_five_mul_log_sq_add_lt`: logarithmic threshold bound `25 * (log t₂)² + 5 * t₁ < t₂`.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Proposition `\ref{mainlem3}` (`lines 244–245`, `lines 525–622`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Partition Degree Bounds, Hoeffding MGF, and Subtree Embedding Helpers -/

section BoundedDegHelpers

/-- Reindexes a subgraph copy across an equality of vertex sets. -/
def copyCastBD {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) : (T.induce B).Copy G := by
  subst hAB; exact φ

lemma copyCastBD_apply {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) (x : B) :
    copyCastBD hAB φ x = φ ⟨x.1, hAB ▸ x.2⟩ := by subst hAB; rfl

lemma bdeg_part_degrees {n t₁ t₂ : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {C D : Finset (Fin n)}
    (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂) (hn : n = 2 * t₂ - 1) :
    C.card + D.card = 2 * t₂ - 1 ∧
    t₂ ≤ D.card ∧
    t₂ - 2 * t₁ ≤ C.card ∧
    (∀ x ∈ C, t₂ - 2 * t₁ ≤ (Gᶜ.neighborFinset x ∩ D).card ∧
      (G.neighborFinset x ∩ D).card ≤ t₁ ∧
      t₂ - 2 * t₁ ≤ (G.neighborFinset x ∩ C).card) ∧
    (∀ y ∈ D, t₂ - 2 * t₁ ≤ (Gᶜ.neighborFinset y ∩ C).card ∧
      (G.neighborFinset y ∩ C).card ≤ t₁ ∧
      t₂ - 2 * t₁ ≤ (G.neighborFinset y ∩ D).card) := by
  have hsum : C.card + D.card = 2 * t₂ - 1 := by
    rw [← Finset.card_union_of_disjoint hpart.1, hpart.2.1, Finset.card_univ, Fintype.card_fin, hn]
  have hnat_of_real : ∀ k : ℕ, (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (k : ℝ) → t₂ - 2 * t₁ ≤ k := by
    intro k hk
    have h2 : n ≤ 2 * k + 4 * t₁ := by
      exact_mod_cast (show (n : ℝ) ≤ 2 * (k : ℝ) + 4 * (t₁ : ℝ) by linarith)
    omega
  rw [isApproxExtremalPartition_iff] at hpart
  have hC : ∀ x ∈ C, t₂ - 2 * t₁ ≤ (Gᶜ.neighborFinset x ∩ D).card ∧
      (G.neighborFinset x ∩ D).card ≤ t₁ ∧ t₂ - 2 * t₁ ≤ (G.neighborFinset x ∩ C).card :=
    fun x hx ↦ by
      obtain ⟨h1, h2, h3⟩ := hpart.2.2.1 x hx
      exact ⟨hnat_of_real _ h1, h2, hnat_of_real _ h3⟩
  have hD : ∀ y ∈ D, t₂ - 2 * t₁ ≤ (Gᶜ.neighborFinset y ∩ C).card ∧
      (G.neighborFinset y ∩ C).card ≤ t₁ ∧ t₂ - 2 * t₁ ≤ (G.neighborFinset y ∩ D).card :=
    fun y hy ↦ by
      obtain ⟨h1, h2, h3⟩ := hpart.2.2.2 y hy
      exact ⟨hnat_of_real _ h1, h2, hnat_of_real _ h3⟩
  have hC_ge : t₂ - 2 * t₁ ≤ C.card := by
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    exact (hD y₀ hy₀).1.trans (Finset.card_le_card Finset.inter_subset_right)
  exact ⟨hsum, by omega, hC_ge, hC, hD⟩

lemma bdeg_degree_add_compl {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    G.degree v + Gᶜ.degree v = n - 1 := by
  classical
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := Finset.disjoint_left.mpr
    fun u h1 h2 ↦ ((Gᶜ.mem_neighborFinset v u).mp h2).2 ((G.mem_neighborFinset v u).mp h1)
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext u; simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.elim (fun hG ↦ hG.ne.symm) (fun hGc ↦ hGc.1.symm),
      fun hne ↦ (em (G.Adj v u)).elim Or.inl fun hnot ↦ Or.inr ⟨hne.symm, hnot⟩⟩
  rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

lemma bdeg_sdiff_compl_inter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {A B : Finset (Fin n)} (hdisj : Disjoint A B) {x : Fin n} (hx : x ∈ A) :
    B \ Gᶜ.neighborFinset x = G.neighborFinset x ∩ B := by
  ext y; simp only [Finset.mem_sdiff, mem_neighborFinset, compl_adj, Finset.mem_inter]
  refine ⟨fun ⟨hyB, hnot⟩ ↦ ?_, fun ⟨hadj, hyB⟩ ↦ ⟨hyB, fun h ↦ h.2 hadj⟩⟩
  have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hyB)
  by_cases hadj : G.Adj x y
  · exact ⟨hadj, hyB⟩
  · exact False.elim (hnot ⟨hne, hadj⟩)

lemma bdeg_card_compl_inter_add {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {A B : Finset (Fin n)} (hdisj : Disjoint A B) {x : Fin n} (hx : x ∈ A) :
    (Gᶜ.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ B).card = B.card := by
  rw [← bdeg_sdiff_compl_inter G hdisj hx, Finset.inter_comm]
  exact Finset.card_inter_add_card_sdiff B (Gᶜ.neighborFinset x)

lemma bdeg_sum_inter_comm {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A B : Finset (Fin n)) :
    ∑ x ∈ A, (G.neighborFinset x ∩ B).card = ∑ y ∈ B, (G.neighborFinset y ∩ A).card := by
  have hL : ∑ x ∈ A, (G.neighborFinset x ∩ B).card =
      ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [mem_neighborFinset]
  have hR : ∑ y ∈ B, (G.neighborFinset y ∩ A).card =
      ∑ y ∈ B, ∑ x ∈ A, if G.Adj x y then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [mem_neighborFinset, G.adj_comm]
  rw [hL, hR, Finset.sum_comm]

lemma bdeg_ncard_inter_add_compl {n : ℕ} {C D : Finset (Fin n)}
    (hdisj : Disjoint C D) (hcov : C ∪ D = Finset.univ) (U : Set (Fin n)) :
    (U ∩ (D : Set (Fin n))).ncard + (U ∩ (C : Set (Fin n))).ncard = U.ncard := by
  have hdisj_U : Disjoint (U ∩ (D : Set (Fin n))) (U ∩ (C : Set (Fin n))) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Finset.disjoint_left.mp hdisj h2.2 h1.2
  have hunion_U : (U ∩ (D : Set (Fin n))) ∪ (U ∩ (C : Set (Fin n))) = U := by
    ext z; simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hzU ↦ ?_⟩
    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ z) with hzC | hzD
    exacts [Or.inr ⟨hzU, hzC⟩, Or.inl ⟨hzU, hzD⟩]
  rw [← Set.ncard_union_eq hdisj_U (Set.toFinite _) (Set.toFinite _), hunion_U]

lemma bdeg_ncard_preimage_le {W V : Type*} [Finite W] {T : SimpleGraph W}
    {G : SimpleGraph V} {S : Set W} (φ : (T.induce S).Copy G) (U : Set V) :
    ((φ : S → V) ⁻¹' U).ncard ≤ S.ncard := by
  have h1 : ((φ : S → V) ⁻¹' U).ncard ≤ (Set.univ : Set S).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rwa [Set.ncard_univ, Nat.card_coe_set_eq] at h1

lemma bdeg_ncard_sdiff_singleton {W : Type*} [Finite W] {S : Set W} {w : W}
    (hw : w ∈ S) : (S \ {w}).ncard + 1 = S.ncard := by
  have h := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hw) (Set.toFinite S)
  rwa [Set.ncard_singleton] at h

lemma bdeg_exists_antitone_fin_equiv {m : ℕ} (w : Fin m → ℕ) :
    ∃ σ : Fin m ≃ Fin m, Antitone (w ∘ σ) := by
  induction m with
  | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    let e₀ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
    obtain ⟨σ', hσ'⟩ := ih (fun j : Fin m ↦ w (e₀ j.succ))
    let lift : Fin (m + 1) ≃ Fin (m + 1) :=
      { toFun := Fin.cases 0 (fun j ↦ (σ' j).succ)
        invFun := Fin.cases 0 (fun j ↦ (σ'.symm j).succ)
        left_inv := Fin.cases rfl (fun j ↦ by simp)
        right_inv := Fin.cases rfl (fun j ↦ by simp) }
    refine ⟨lift.trans e₀, fun a b hab ↦ ?_⟩
    cases a using Fin.cases with
    | zero => exact hi₀ _ (Finset.mem_univ _)
    | succ a =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Nat.not_le.mpr (Fin.succ_pos a))
      | succ b => exact hσ' (Fin.succ_le_succ_iff.mp hab)

/-- Elementary 1D MGF inequality for a `{0, 1}` Bernoulli variable with `P(X = 1) = 9/10`:
`(1 / 10) + (9 / 10) * exp(-t) ≤ exp(-(9 / 10) * t + (9 / 20) * t^2)` for all `t ≥ 0`. -/
lemma one_tenth_add_nine_tenths_exp_neg_le {t : ℝ} (ht : 0 ≤ t) :
    (1 / 10 : ℝ) + (9 / 10 : ℝ) * Real.exp (-t) ≤
      Real.exp (-(9 / 10 : ℝ) * t + (9 / 20 : ℝ) * t ^ 2) := by
  have hexp_neg : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    have hsum3 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg ht 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have hpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
    have hmul :
        Real.exp (-t) * (1 + t + t ^ 2 / 2) ≤ (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) := by
      calc Real.exp (-t) * (1 + t + t ^ 2 / 2)
          ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_left hsum3 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) := by nlinarith [sq_nonneg (t ^ 2)]
    exact le_of_mul_le_mul_right hmul hpos
  have hlin : (1 / 10 : ℝ) + (9 / 10 : ℝ) * Real.exp (-t) ≤
      1 + (-(9 / 10 : ℝ) * t + (9 / 20 : ℝ) * t ^ 2) := by linarith
  have hexp := Real.add_one_le_exp (-(9 / 10 : ℝ) * t + (9 / 20 : ℝ) * t ^ 2)
  linarith

/-- Finite-space Hoeffding concentration on `Fin r → Fin 10` for independent `{0, ℓ_i}` variables
(`P(ω i = 0) = 1/10`, `P(ω i ≠ 0) = 9/10`): when `0 ≤ ℓ_i ≤ b`, `t₂ / 2 ≤ ∑ i, ℓ_i`,
`b = t₂ / (8 * Real.log t₂)`, `500 * t₁ ≤ t₂`, and `62500 ≤ t₂`, fewer than `10^r / (2 * t₂)`
outcomes `ω : Fin r → Fin 10` have `∑ i, X_i(ω) < t₁`. -/
lemma hoeffding_fin10_count_lt {r t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (ht₂_big : 62500 ≤ t₂) (ℓ : Fin r → ℕ)
    (hℓ_le : ∀ i : Fin r, (ℓ i : ℝ) ≤ (t₂ : ℝ) / (8 * Real.log (t₂ : ℝ)))
    (hL_ge : (t₂ : ℝ) / 2 ≤ ∑ i : Fin r, (ℓ i : ℝ)) :
    ((Finset.univ.filter fun ω : Fin r → Fin 10 ↦
        (∑ i : Fin r, if ω i = 0 then (0 : ℝ) else (ℓ i : ℝ)) < (t₁ : ℝ)).card : ℝ) *
      (2 * (t₂ : ℝ)) < (10 : ℝ) ^ r := by
  classical
  have ht₂r : (62500 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂_big
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hlog_pos : 0 < Real.log (t₂ : ℝ) := Real.log_pos (by linarith)
  let b : ℝ := (t₂ : ℝ) / (8 * Real.log (t₂ : ℝ))
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let L : ℝ := ∑ i : Fin r, (ℓ i : ℝ)
  have hL_pos : 0 < L := by linarith
  let y : ℝ := (9 / 10 : ℝ) * L - (t₁ : ℝ)
  have hy_ge : (4 / 5 : ℝ) * L < y := by dsimp [y]; linarith
  have hy_pos : 0 < y := by linarith
  let lam : ℝ := y / ((9 / 10 : ℝ) * b * L)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  let X : Fin r → (Fin r → Fin 10) → ℝ :=
    fun i ω ↦ if ω i = 0 then (0 : ℝ) else (ℓ i : ℝ)
  let Bad : Finset (Fin r → Fin 10) :=
    Finset.univ.filter fun ω ↦ (∑ i : Fin r, X i ω) < (t₁ : ℝ)
  have hmarkov : (Bad.card : ℝ) * Real.exp (-lam * (t₁ : ℝ)) ≤
      ∑ ω : Fin r → Fin 10, Real.exp (-lam * ∑ i : Fin r, X i ω) := by
    calc (Bad.card : ℝ) * Real.exp (-lam * (t₁ : ℝ))
        = ∑ _ω ∈ Bad, Real.exp (-lam * (t₁ : ℝ)) := by simp
      _ ≤ ∑ ω ∈ Bad, Real.exp (-lam * ∑ i : Fin r, X i ω) := by
          refine Finset.sum_le_sum fun ω hω ↦ Real.exp_le_exp.mpr ?_
          have hlt : (∑ i : Fin r, X i ω) < (t₁ : ℝ) := (Finset.mem_filter.mp hω).2
          nlinarith
      _ ≤ ∑ ω ∈ (Finset.univ : Finset (Fin r → Fin 10)),
            Real.exp (-lam * ∑ i : Fin r, X i ω) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ (Real.exp_pos _).le
  have hmgf_prod : ∑ ω : Fin r → Fin 10, Real.exp (-lam * ∑ i : Fin r, X i ω) ≤
      (10 : ℝ) ^ r * Real.exp (-lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L) := by
    have hsplit : ∀ ω : Fin r → Fin 10,
        Real.exp (-lam * ∑ i : Fin r, X i ω) = ∏ i : Fin r, Real.exp (-lam * X i ω) := by
      intro ω; rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hsplit]
    rw [← Fintype.prod_sum
      (fun i (j : Fin 10) ↦ Real.exp (-lam * (if j = 0 then (0 : ℝ) else (ℓ i : ℝ))))]
    have heach : ∀ i : Fin r,
        (∑ j : Fin 10, Real.exp (-lam * (if j = 0 then (0 : ℝ) else (ℓ i : ℝ)))) ≤
          10 * Real.exp (-(9 / 10 : ℝ) * lam * (ℓ i : ℝ) +
            (9 / 20 : ℝ) * lam ^ 2 * b * (ℓ i : ℝ)) := by
      intro i
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, mul_zero, Real.exp_zero, Fin.succ_ne_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1d := one_tenth_add_nine_tenths_exp_neg_le (t := lam * (ℓ i : ℝ)) (by positivity)
      have hℓi_le : (ℓ i : ℝ) ≤ b := hℓ_le i
      have hexp_mono : Real.exp (-(9 / 10 : ℝ) * (lam * (ℓ i : ℝ)) +
          (9 / 20 : ℝ) * (lam * (ℓ i : ℝ)) ^ 2) ≤
          Real.exp (-(9 / 10 : ℝ) * lam * (ℓ i : ℝ) +
            (9 / 20 : ℝ) * lam ^ 2 * b * (ℓ i : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (lam * (ℓ i : ℝ)) ^ 2 ≤ lam ^ 2 * b * (ℓ i : ℝ) := by
          calc (lam * (ℓ i : ℝ)) ^ 2 = (lam ^ 2 * (ℓ i : ℝ)) * (ℓ i : ℝ) := by ring
            _ ≤ (lam ^ 2 * (ℓ i : ℝ)) * b :=
              mul_le_mul_of_nonneg_left hℓi_le
                (mul_nonneg (sq_nonneg lam) (Nat.cast_nonneg (ℓ i)))
            _ = lam ^ 2 * b * (ℓ i : ℝ) := by ring
        linarith
      have hscale : (1 + (9 : ℝ) * Real.exp (-lam * (ℓ i : ℝ))) =
          10 * (1 / 10 + 9 / 10 * Real.exp (-(lam * (ℓ i : ℝ)))) := by
        rw [neg_mul]; ring
      linarith [h1d, hexp_mono, hscale]
    have hprod_le :
        ∏ i : Fin r, ∑ j : Fin 10, Real.exp (-lam * (if j = 0 then (0 : ℝ) else (ℓ i : ℝ))) ≤
          ∏ i : Fin r, (10 * Real.exp (-(9 / 10 : ℝ) * lam * (ℓ i : ℝ) +
            (9 / 20 : ℝ) * lam ^ 2 * b * (ℓ i : ℝ))) := by
      have hgen : ∀ s : Finset (Fin r),
          ∏ i ∈ s, ∑ j : Fin 10, Real.exp (-lam * (if j = 0 then (0 : ℝ) else (ℓ i : ℝ))) ≤
            ∏ i ∈ s, (10 * Real.exp (-(9 / 10 : ℝ) * lam * (ℓ i : ℝ) +
              (9 / 20 : ℝ) * lam ^ 2 * b * (ℓ i : ℝ))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (heach a) ih
            (Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
            (by positivity)
      exact hgen Finset.univ
    calc ∏ i : Fin r, ∑ j : Fin 10, Real.exp (-lam * (if j = 0 then (0 : ℝ) else (ℓ i : ℝ)))
        ≤ ∏ i : Fin r, (10 * Real.exp (-(9 / 10 : ℝ) * lam * (ℓ i : ℝ) +
            (9 / 20 : ℝ) * lam ^ 2 * b * (ℓ i : ℝ))) := hprod_le
      _ = (10 : ℝ) ^ r * Real.exp (-lam * ((9 / 10 : ℝ) * L) +
            (9 / 20 : ℝ) * lam ^ 2 * b * L) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum]
          congr 2
          simp only [L, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have hquad : -lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L + lam * (t₁ : ℝ) =
      -(5 / 9 : ℝ) * y ^ 2 / (b * L) := by
    dsimp [lam, y]; field_simp; ring
  have hexp_bound : (4 / 3 : ℝ) * Real.log (t₂ : ℝ) ≤ (5 / 9 : ℝ) * y ^ 2 / (b * L) := by
    have hb_le : b ≤ (2 / (8 * Real.log (t₂ : ℝ))) * L := by
      dsimp [b]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdenom : b * L ≤ (2 / (8 * Real.log (t₂ : ℝ))) * L ^ 2 := by
      nlinarith
    have hy2 : ((4 / 5 : ℝ) * L) ^ 2 ≤ y ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy_ge.le 2
    have hcancel : (4 / 3 : ℝ) * Real.log (t₂ : ℝ) * ((2 / (8 * Real.log (t₂ : ℝ))) * L ^ 2) ≤
        (5 / 9 : ℝ) * (((4 / 5 : ℝ) * L) ^ 2) := by
      have hne : Real.log (t₂ : ℝ) ≠ 0 := hlog_pos.ne'
      have heq : (4 / 3 : ℝ) * Real.log (t₂ : ℝ) * ((2 / (8 * Real.log (t₂ : ℝ))) * L ^ 2) =
          (1 / 3 : ℝ) * L ^ 2 := by
        calc (4 / 3 : ℝ) * Real.log (t₂ : ℝ) * ((2 / (8 * Real.log (t₂ : ℝ))) * L ^ 2)
            = (1 / 3 : ℝ) * (Real.log (t₂ : ℝ) / Real.log (t₂ : ℝ)) * L ^ 2 := by ring
          _ = (1 / 3 : ℝ) * 1 * L ^ 2 := by rw [div_self hne]
          _ = (1 / 3 : ℝ) * L ^ 2 := by ring
      rw [heq]; nlinarith [sq_nonneg L]
    rw [le_div_iff₀ (by positivity)]
    calc (4 / 3 : ℝ) * Real.log (t₂ : ℝ) * (b * L)
        ≤ (4 / 3 : ℝ) * Real.log (t₂ : ℝ) * ((2 / (8 * Real.log (t₂ : ℝ))) * L ^ 2) :=
          mul_le_mul_of_nonneg_left hdenom (by positivity)
      _ ≤ (5 / 9 : ℝ) * (((4 / 5 : ℝ) * L) ^ 2) := hcancel
      _ ≤ (5 / 9 : ℝ) * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
  have ht₂_lt_exp : 2 * (t₂ : ℝ) < Real.exp ((4 / 3 : ℝ) * Real.log (t₂ : ℝ)) := by
    have hpow : (2 * (t₂ : ℝ)) ^ 3 < (Real.exp ((4 / 3 : ℝ) * Real.log (t₂ : ℝ))) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have h4 : (3 : ℕ) * ((4 / 3 : ℝ) * Real.log (t₂ : ℝ)) = (4 : ℕ) * Real.log (t₂ : ℝ) := by
        push_cast; ring
      rw [h4, Real.exp_nat_mul, Real.exp_log (by linarith)]
      have h1 : (2 * (t₂ : ℝ)) ^ 3 = 8 * (t₂ : ℝ) ^ 3 := by ring
      have h2 : (t₂ : ℝ) ^ 4 = (t₂ : ℝ) * (t₂ : ℝ) ^ 3 := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    exact lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le hpow
  have hbad_lt : (Bad.card : ℝ) ≤ (10 : ℝ) ^ r * Real.exp (-(4 / 3 : ℝ) * Real.log (t₂ : ℝ)) := by
    have h1 : (Bad.card : ℝ) ≤
        (10 : ℝ) ^ r * Real.exp (-lam * ((9 / 10 : ℝ) * L) +
          (9 / 20 : ℝ) * lam ^ 2 * b * L + lam * (t₁ : ℝ)) := by
      have hmul := hmarkov.trans hmgf_prod
      have h2 : (Bad.card : ℝ) = ((Bad.card : ℝ) * Real.exp (-lam * (t₁ : ℝ))) *
          Real.exp (lam * (t₁ : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        have hzero : -lam * (t₁ : ℝ) + lam * (t₁ : ℝ) = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]
      rw [h2]
      calc ((Bad.card : ℝ) * Real.exp (-lam * (t₁ : ℝ))) * Real.exp (lam * (t₁ : ℝ))
          ≤ ((10 : ℝ) ^ r * Real.exp (-lam * ((9 / 10 : ℝ) * L) +
              (9 / 20 : ℝ) * lam ^ 2 * b * L)) * Real.exp (lam * (t₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = (10 : ℝ) ^ r * Real.exp (-lam * ((9 / 10 : ℝ) * L) +
              (9 / 20 : ℝ) * lam ^ 2 * b * L + lam * (t₁ : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]
    have hexp_le : -lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L + lam * (t₁ : ℝ) ≤
        -(4 / 3 : ℝ) * Real.log (t₂ : ℝ) := by
      have hsub_eq : -lam * ((9 / 10 : ℝ) * L) + (9 / 20 : ℝ) * lam ^ 2 * b * L + lam * (t₁ : ℝ) =
          -((5 / 9 : ℝ) * y ^ 2 / (b * L)) := by
        rw [hquad]; ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
  calc (Bad.card : ℝ) * (2 * (t₂ : ℝ))
      < ((10 : ℝ) ^ r * Real.exp (-(4 / 3 : ℝ) * Real.log (t₂ : ℝ))) *
          Real.exp ((4 / 3 : ℝ) * Real.log (t₂ : ℝ)) :=
        mul_lt_mul_of_nonneg_of_pos' hbad_lt ht₂_lt_exp (by positivity) (by positivity)
    _ = (10 : ℝ) ^ r := by
        rw [mul_assoc, ← Real.exp_add]
        have hzero : -(4 / 3 : ℝ) * Real.log (t₂ : ℝ) + (4 / 3 : ℝ) * Real.log (t₂ : ℝ) = 0 := by
          ring
        rw [hzero, Real.exp_zero, mul_one]

/-- Upper bound `40 * (Real.log t₂)^2 + 5 * t₁ < t₂` for `500 * t₁ ≤ t₂` and `62500 ≤ t₂`. -/
lemma forty_mul_log_sq_add_lt {t₁ t₂ : ℕ} (h500 : 500 * t₁ ≤ t₂)
    (ht₂ : 62500 ≤ t₂) :
    40 * (Real.log (t₂ : ℝ)) ^ 2 + 5 * (t₁ : ℝ) < (t₂ : ℝ) := by
  have ht₂r : (62500 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  let u₁ : ℝ := Real.sqrt (t₂ : ℝ)
  let u₂ : ℝ := Real.sqrt u₁
  let u₃ : ℝ := Real.sqrt u₂
  let u : ℝ := Real.sqrt u₃
  have hu₁ : u₁ ^ 2 = (t₂ : ℝ) := Real.sq_sqrt (by linarith)
  have hu₂ : u₂ ^ 2 = u₁ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu₃ : u₃ ^ 2 = u₂ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu : u ^ 2 = u₃ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu16 : u ^ 16 = (t₂ : ℝ) := by
    calc u ^ 16 = (((u ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = (t₂ : ℝ) := by rw [hu, hu₃, hu₂, hu₁]
  have hu_pos : 0 < u := by
    by_contra hle; push Not at hle
    have : u ^ 16 ≤ 0 := by
      have heq : u = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      rw [heq]; norm_num
    linarith
  have hu_ge : (195 / 100 : ℝ) ≤ u := by
    by_contra hlt; push Not at hlt
    have hpow : u ^ 16 < ((195 / 100 : ℝ)) ^ 16 := pow_lt_pow_left₀ hlt hu_pos.le (by decide)
    norm_num at hpow; linarith
  have hlog_u : Real.log (t₂ : ℝ) < 16 * u := by
    have h1 : Real.log (t₂ : ℝ) = (16 : ℕ) * Real.log u := by
      rw [← hu16, Real.log_pow]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    push_cast at h1; linarith
  have hlog_nn : 0 ≤ Real.log (t₂ : ℝ) := Real.log_nonneg (by linarith)
  have hlog_sq : 40 * (Real.log (t₂ : ℝ)) ^ 2 < 10240 * u ^ 2 := by
    have hpow2 : (Real.log (t₂ : ℝ)) ^ 2 < (16 * u) ^ 2 :=
      pow_lt_pow_left₀ hlog_u hlog_nn (by decide)
    linarith
  have hu14 : (11400 : ℝ) < u ^ 14 := by
    have hpow14 : ((195 / 100 : ℝ)) ^ 14 ≤ u ^ 14 :=
      pow_le_pow_left₀ (by positivity) hu_ge 14
    norm_num at hpow14; linarith
  have h10240_lt : 10240 * u ^ 2 < (91 / 100 : ℝ) * (t₂ : ℝ) := by
    rw [← hu16]
    have h1 : 10240 * u ^ 2 < (91 / 100 : ℝ) * (11400 * u ^ 2) := by
      nlinarith [sq_nonneg u, sq_pos_of_pos hu_pos]
    have h2 : (91 / 100 : ℝ) * (11400 * u ^ 2) < (91 / 100 : ℝ) * (u ^ 14 * u ^ 2) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hu14 (sq_pos_of_pos hu_pos)) (by positivity)
    have h3 : u ^ 14 * u ^ 2 = u ^ 16 := by ring
    linarith
  linarith [hlog_sq, h10240_lt, h500r]

end BoundedDegHelpers


end Papers.arxiv_2606_11410
