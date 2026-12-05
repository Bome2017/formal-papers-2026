module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Tianyu Huang, Xiangzhou Liu,
   Chaoliang Tang, Zongqun Xu,
   "Quasi-kernels in Hereditary Classes and Applications to Break Digraphs",
   arXiv:2606.16571, https://arxiv.org/abs/2606.16571. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.CliqueCover
public import PaperLib.Combinatorics.Digraph.Kernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hereditary Quasi-Kernel Amplification and the `√n` Closed Out-Neighborhood Bound

This module formalizes Section 6 (and Theorem 1.4) of Jiangdong Ai, Tianyu Huang, Xiangzhou Liu,
Chaoliang Tang, and Zongqun Xu, *"Quasi-kernels in Hereditary Classes and Applications to Break
Digraphs"* (`arXiv:2606.16571`), under standard Lean axioms.

In the paper's conventions, all digraphs are finite and loopless, a *quasi-kernel* of a digraph `D`
is an independent (`Digraph.IsStableSet`) vertex subset `Q` reaching every vertex of `D` by a
directed path of length at most `2` (`D.IsStepKernel 2 Q`), and $N_D^+[Q]$ is the closed out-image
`D.closedOutImage Q`.

1. **Hereditary exponent amplification**: if `𝒢` is a hereditary class of digraphs
   (`Digraph.IsHereditaryDigraphClass 𝒢`), `c ∈ [0, 1]`, and every nonempty finite digraph
   `H ∈ 𝒢` on `n` vertices admits a `2`-kernel `Q` with `|Q| ≥ n ^ c`, then every finite digraph
   `D ∈ 𝒢` on `n` vertices admits a `2`-kernel `Q` with
   `|D.closedOutImage Q| ≥ n ^ ((1 + c) / 2)`.
2. **Unconditional `√n` bound for arbitrary finite loopless digraphs**: specializing the hereditary
   amplification theorem to `Digraph.isHereditaryDigraphClass_isLoopless` at `c = 0` via the
   Chvátal–Lovász theorem (`Digraph.IsLoopless.exists_isStepKernel_two`) shows that every finite
   loopless digraph `D` on `n` vertices admits a `2`-kernel `Q` satisfying
   `|D.closedOutImage Q| ≥ √n`, improving Spiro's `n ^ (1 / 3)` lower bound toward the `n / 2`
   Large Quasi-Kernel Conjecture (`Digraph.LargeClosedQuasiKernelConjecture`) and unconditionally
   establishing the `n / 2` bound for `n ≤ 6`.
3. **Hypothesis-sharpness and concrete witnesses**: sharpness of `D.IsLoopless` on
   `(⊤ : Digraph (Fin 1))`, sharpness of `0 ≤ c` at `c = -1` in the exponent amplification
   theorem, exact evaluation on `Digraph.cycleFinThree` (where every `2`-kernel has closed
   out-image of size `2 = ⌈√3⌉`), and evaluation on the directed `4`-cycle `cycleFinFour` (where
   no singleton is a `2`-kernel and `{0, 2}` is a `2`-kernel of size `2 = √4` with closed
   out-image of size `4`).

## Main declarations

- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_ge_rpow`
- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_ge_rpow_fin`
- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_ge_rpow_of_fin`
- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_ge_sqrt`
- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_ge_sqrt_fin`
- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_ge_rpow_one_third`
- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_gt_rpow_one_third`
- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_ge_half_of_card_le_six`
- `Papers.arxiv_2606_16571.exists_quasiKernel_closedOutImage_ge_sqrt_of_conjecture`
- `Papers.arxiv_2606_16571.not_exists_isStepKernel_two_top_fin_one`
- `Papers.arxiv_2606_16571.not_exists_quasiKernel_closedOutImage_ge_rpow_neg_one`
- `Papers.arxiv_2606_16571.cycleFinThree_closedOutImage_eq_two_of_isStepKernel_two`
- `Papers.arxiv_2606_16571.cycleFinFour`,
  `Papers.arxiv_2606_16571.isOriented_cycleFinFour`,
  `Papers.arxiv_2606_16571.isLoopless_cycleFinFour`,
  `Papers.arxiv_2606_16571.not_isStepKernel_two_cycleFinFour_singleton`,
  `Papers.arxiv_2606_16571.isStepKernel_two_cycleFinFour_pair_zero_two`

## Source correspondence

- `main-3.tex` (`arXiv:2606.16571`, Section 6, lines 825–960, and
  Section 1, lines 141–146):
  - Theorem 6.1:
    `exists_quasiKernel_closedOutImage_ge_rpow`,
    `exists_quasiKernel_closedOutImage_ge_rpow_fin`,
    `exists_quasiKernel_closedOutImage_ge_rpow_of_fin`.
  - Corollary 6.2 & Theorem 1.4:
    `exists_quasiKernel_closedOutImage_ge_sqrt`,
    `exists_quasiKernel_closedOutImage_ge_sqrt_fin`.
  - Comparison with Spiro's `n ^ (1 / 3)` theorem and the `n / 2` Large Quasi-Kernel Conjecture
    (Section 1 lines 126–135, Section 6 lines 829–840):
    `exists_quasiKernel_closedOutImage_ge_rpow_one_third`,
    `exists_quasiKernel_closedOutImage_gt_rpow_one_third`,
    `exists_quasiKernel_closedOutImage_ge_half_of_card_le_six`,
    `exists_quasiKernel_closedOutImage_ge_sqrt_of_conjecture`.
-/

public section

namespace Papers.arxiv_2606_16571

/-! ### 1. Hereditary Amplification of Closed Out-Images of Quasi-Kernels -/

section Amplification

/-- Real-analytic amplification inequality underlying the induction step: for `1 ≤ k` and
`c ∈ [0, 1]` with `α = (1 + c) / 2`, one has `k ^ α ≤ (k - k ^ α) ^ α + k ^ c`. -/
private lemma rpow_le_rpow_sub_rpow_add {k c : ℝ} (hk : 1 ≤ k) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    k ^ ((1 + c) / 2) ≤ (k - k ^ ((1 + c) / 2)) ^ ((1 + c) / 2) + k ^ c := by
  set α : ℝ := (1 + c) / 2
  have hk_pos : 0 < k := by linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_le_one : α ≤ 1 := by dsimp [α]; linarith
  set x : ℝ := k ^ (α - 1)
  have hx_le_one : x ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hk (by linarith : α - 1 ≤ 0)).trans_eq (Real.rpow_zero k)
  have h1x_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx_le_one
  have h1x_le_one : 1 - x ≤ 1 := by
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hk_pos (α - 1)
    linarith
  have h1x_rpow : 1 - x ≤ (1 - x) ^ α := by
    rcases eq_or_lt_of_le h1x_nonneg with h0 | hpos
    · rw [← h0, Real.zero_rpow hα_pos.ne']
    · calc
        1 - x = (1 - x) ^ (1 : ℝ) := (Real.rpow_one (1 - x)).symm
        _ ≤ (1 - x) ^ α := Real.rpow_le_rpow_of_exponent_ge hpos h1x_le_one hα_le_one
  have hkx : k * x = k ^ α := by
    calc
      k * x = k ^ (1 : ℝ) * k ^ (α - 1) := by rw [Real.rpow_one]
      _ = k ^ (1 + (α - 1)) := (Real.rpow_add hk_pos 1 (α - 1)).symm
      _ = k ^ α := by congr 1; ring
  have hk_sub : k - k ^ α = k * (1 - x) := by
    calc
      k - k ^ α = k - k * x := by rw [hkx]
      _ = k * (1 - x) := by ring
  have hkαx : k ^ α * x = k ^ c := by
    calc
      k ^ α * x = k ^ (α + (α - 1)) := (Real.rpow_add hk_pos α (α - 1)).symm
      _ = k ^ c := by congr 1; dsimp [α]; ring
  calc
    k ^ α = k ^ α * (1 - x) + k ^ α * x := by ring
    _ ≤ k ^ α * (1 - x) ^ α + k ^ c := by
      have hmul := mul_le_mul_of_nonneg_left h1x_rpow (Real.rpow_nonneg hk_pos.le α)
      linarith
    _ = (k * (1 - x)) ^ α + k ^ c := by rw [Real.mul_rpow hk_pos.le h1x_nonneg]
    _ = (k - k ^ α) ^ α + k ^ c := by rw [hk_sub]

/-- Splicing a `2`-kernel `Q₀_sub` of the induced subdigraph on `(D.closedOutImage Q)ᶜ` with a
stable set `Q` yields a `2`-kernel `Q' = Q₀ ∪ (Q \ D.outImage Q₀)` of `D` whose closed out-image
contains the disjoint union of the lifted closed out-image of `Q₀_sub` and `Q`. -/
private lemma splice_isStepKernel_and_subset {V : Type*} {D : Digraph V} {Q : Set V}
    (hQ_st : D.IsStableSet Q) {Q₀_sub : Set ((D.closedOutImage Q)ᶜ : Set V)}
    (hQ₀ : (D.induce (D.closedOutImage Q)ᶜ).IsStepKernel 2 Q₀_sub) :
    let Q₀ : Set V := Subtype.val '' Q₀_sub
    let Q' : Set V := Q₀ ∪ (Q \ D.outImage Q₀)
    let I₀ : Set V := Subtype.val '' ((D.induce (D.closedOutImage Q)ᶜ).closedOutImage Q₀_sub)
    D.IsStepKernel 2 Q' ∧ Disjoint I₀ Q ∧ I₀ ∪ Q ⊆ D.closedOutImage Q' := by
  intro Q₀ Q' I₀
  obtain ⟨hQ₀_st, hQ₀_cov⟩ := hQ₀.image_val_of_induce
  have hQ₀_compl : Q₀ ⊆ (D.closedOutImage Q)ᶜ := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hQ'_st : D.IsStableSet Q' := by
    rintro a (ha₀ | ⟨haQ, _⟩) b (hb₀ | ⟨hbQ, hb_nout⟩) hab
    · exact hQ₀_st ha₀ hb₀ hab
    · exact hb_nout ⟨a, ha₀, hab⟩
    · exact hQ₀_compl hb₀ (.inr ⟨a, haQ, hab⟩)
    · exact hQ_st haQ hbQ hab
  have hQ_sub_cl : Q ⊆ D.closedOutImage Q' := fun x hxQ ↦ by
    by_cases hx : x ∈ D.outImage Q₀
    · obtain ⟨z, hz, hzx⟩ := hx
      exact .inr ⟨z, .inl hz, hzx⟩
    · exact .inl (.inr ⟨hxQ, hx⟩)
  have hcov_Q'C : D.StepCovers 2 Q' (D.closedOutImage Q) :=
    (Digraph.stepCovers_one_iff.mpr hQ_sub_cl).trans (Digraph.stepCovers_one_iff.mpr le_rfl)
  have hcov_Q'Q₂ : D.StepCovers 2 Q' (D.closedOutImage Q)ᶜ :=
    hQ₀_cov.mono_left Set.subset_union_left
  have hQ'_cov : D.StepCovers 2 Q' Set.univ := fun w _ ↦ by
    by_cases hw : w ∈ D.closedOutImage Q
    · exact hcov_Q'C hw
    · exact hcov_Q'Q₂ hw
  have hI₀_compl : I₀ ⊆ (D.closedOutImage Q)ᶜ := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hdisj : Disjoint I₀ Q :=
    Set.disjoint_left.mpr fun x hxI hxQ ↦ hI₀_compl hxI (D.subset_closedOutImage Q hxQ)
  have hI₀_sub_cl : I₀ ⊆ D.closedOutImage Q' := by
    rintro _ ⟨x, hx | ⟨y, hy, hyx⟩, rfl⟩
    · exact .inl (.inl ⟨x, hx, rfl⟩)
    · exact .inr ⟨y.1, .inl ⟨y, hy, rfl⟩, Digraph.induce_adj.mp hyx⟩
  exact ⟨⟨hQ'_st, hQ'_cov⟩, hdisj, Set.union_subset hI₀_sub_cl hQ_sub_cl⟩

/-- **Hereditary quasi-kernel closed out-neighborhood amplification**: let `𝒢` be a hereditary
class of digraphs and `c ∈ [0, 1]`. If every nonempty finite digraph `H ∈ 𝒢` admits a `2`-kernel
`Q` with `|Q| ≥ |V(H)| ^ c`, then every finite digraph `D ∈ 𝒢` admits a `2`-kernel `Q` whose
closed out-image satisfies `|D.closedOutImage Q| ≥ |V(D)| ^ ((1 + c) / 2)`. -/
theorem exists_quasiKernel_closedOutImage_ge_rpow
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hQ_ge : ∀ ⦃W : Type⦄ [Finite W] [Nonempty W] (H : Digraph W), 𝒢 H →
      ∃ Q : Set W, H.IsStepKernel 2 Q ∧ (Nat.card W : ℝ) ^ c ≤ (Q.ncard : ℝ))
    {V : Type} [Finite V] (D : Digraph V) (hD : 𝒢 D) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Nat.card V : ℝ) ^ ((1 + c) / 2) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  suffices hmain : ∀ (k : ℕ) {W : Type} [Finite W] (E : Digraph W),
      Nat.card W = k → 𝒢 E →
      ∃ Q : Set W, E.IsStepKernel 2 Q ∧
        (k : ℝ) ^ ((1 + c) / 2) ≤ ((E.closedOutImage Q).ncard : ℝ) from
    hmain (Nat.card V) D rfl hD
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro W _ E hcard hE
    set α : ℝ := (1 + c) / 2
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hα_le_one : α ≤ 1 := by dsimp [α]; linarith
    by_cases hne : Nonempty W
    · have hk_pos_nat : 1 ≤ k := hcard ▸ Nat.card_pos
      have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos_nat
      obtain ⟨Q, hQ, hQ_card⟩ := hQ_ge E hE
      rw [hcard] at hQ_card
      set C : Set W := E.closedOutImage Q
      by_cases hC_ge : (k : ℝ) ^ α ≤ (C.ncard : ℝ)
      · exact ⟨Q, hQ, hC_ge⟩
      · push Not at hC_ge
        obtain ⟨w₀⟩ := hne
        obtain ⟨q₀, hq₀, -⟩ := hQ.stepCovers (Set.mem_univ w₀)
        have hC_pos : 1 ≤ C.ncard :=
          (Set.ncard_pos (Set.toFinite C)).mpr ⟨q₀, E.subset_closedOutImage Q hq₀⟩
        set Q₂ : Set W := Cᶜ
        have hsum : C.ncard + Q₂.ncard = k := (Set.ncard_add_ncard_compl C).trans hcard
        have hQ₂_lt : Q₂.ncard < k := by omega
        obtain ⟨Q₀_sub, hQ₀, hQ₀_card⟩ :=
          ih Q₂.ncard hQ₂_lt (E.induce Q₂) (Nat.card_coe_set_eq Q₂) (h𝒢.induce E Q₂ hE)
        obtain ⟨hQ', hdisj, hsub⟩ := splice_isStepKernel_and_subset hQ.isStableSet hQ₀
        set Q₀ : Set W := Subtype.val '' Q₀_sub
        set Q' : Set W := Q₀ ∪ (Q \ E.outImage Q₀)
        set I₀ : Set W := Subtype.val '' ((E.induce Q₂).closedOutImage Q₀_sub)
        have hI₀_card : I₀.ncard = ((E.induce Q₂).closedOutImage Q₀_sub).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
        have hncard_ge : I₀.ncard + Q.ncard ≤ (E.closedOutImage Q').ncard := by
          rw [← Set.ncard_union_eq hdisj (Set.toFinite I₀) (Set.toFinite Q)]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have hkα_le_k : (k : ℝ) ^ α ≤ (k : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hk_one hα_le_one).trans_eq (Real.rpow_one (k : ℝ))
        have hsum_real : (C.ncard : ℝ) + (Q₂.ncard : ℝ) = (k : ℝ) := by exact_mod_cast hsum
        have hsub_le_Q₂ : (k : ℝ) - (k : ℝ) ^ α ≤ (Q₂.ncard : ℝ) := by linarith
        refine ⟨Q', hQ', ?_⟩
        calc
          (k : ℝ) ^ α ≤ ((k : ℝ) - (k : ℝ) ^ α) ^ α + (k : ℝ) ^ c :=
            rpow_le_rpow_sub_rpow_add hk_one hc₀ hc₁
          _ ≤ (Q₂.ncard : ℝ) ^ α + (Q.ncard : ℝ) :=
            add_le_add (Real.rpow_le_rpow (by linarith) hsub_le_Q₂ hα_pos.le) hQ_card
          _ ≤ (((E.induce Q₂).closedOutImage Q₀_sub).ncard : ℝ) + (Q.ncard : ℝ) := by linarith
          _ = (I₀.ncard : ℝ) + (Q.ncard : ℝ) := by rw [hI₀_card]
          _ ≤ ((E.closedOutImage Q').ncard : ℝ) := by exact_mod_cast hncard_ge
    · have : IsEmpty W := not_nonempty_iff.mp hne
      have hk0 : k = 0 := by rw [← hcard]; exact Nat.card_of_isEmpty
      refine ⟨∅, ⟨Digraph.isStableSet_empty E, fun w ↦ isEmptyElim w⟩, ?_⟩
      rw [hk0, Nat.cast_zero, Real.zero_rpow hα_pos.ne', Digraph.closedOutImage_empty,
        Set.ncard_empty, Nat.cast_zero]

/-- `Fin n` specialization of `exists_quasiKernel_closedOutImage_ge_rpow`. -/
theorem exists_quasiKernel_closedOutImage_ge_rpow_fin
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hQ_ge : ∀ ⦃W : Type⦄ [Finite W] [Nonempty W] (H : Digraph W), 𝒢 H →
      ∃ Q : Set W, H.IsStepKernel 2 Q ∧ (Nat.card W : ℝ) ^ c ≤ (Q.ncard : ℝ))
    (n : ℕ) (D : Digraph (Fin n)) (hD : 𝒢 D) :
    ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧
      (n : ℝ) ^ ((1 + c) / 2) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  simpa [Nat.card_fin] using exists_quasiKernel_closedOutImage_ge_rpow h𝒢 hc₀ hc₁ hQ_ge D hD

/-- `Fin n`-to-`Fin n` formulation of hereditary quasi-kernel amplification: because a hereditary
digraph class is closed under isomorphism, assuming `|Q| ≥ m ^ c` only for digraphs on `Fin m`
(`1 ≤ m`) already suffices to deduce `|D.closedOutImage Q| ≥ n ^ ((1 + c) / 2)` on `Fin n`. -/
theorem exists_quasiKernel_closedOutImage_ge_rpow_of_fin
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hQ_ge : ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ (H : Digraph (Fin m)), 𝒢 H →
      ∃ Q : Set (Fin m), H.IsStepKernel 2 Q ∧ (m : ℝ) ^ c ≤ (Q.ncard : ℝ))
    (n : ℕ) (D : Digraph (Fin n)) (hD : 𝒢 D) :
    ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧
      (n : ℝ) ^ ((1 + c) / 2) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  refine exists_quasiKernel_closedOutImage_ge_rpow_fin h𝒢 hc₀ hc₁ (fun W _ _ H hH ↦ ?_) n D hD
  let _ : Fintype W := Fintype.ofFinite W
  let e : W ≃ Fin (Nat.card W) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  let φ : H.Iso (H.mapEquiv e) := H.isoMapEquiv e
  obtain ⟨Q', hQ', hcard⟩ := hQ_ge Nat.card_pos (H.mapEquiv e) (h𝒢.isDigraphClass φ hH)
  have hcoe : (φ.symm : Fin (Nat.card W) → W) = e.symm := rfl
  refine ⟨φ.symm '' Q', (Digraph.Iso.isStepKernel_image_iff φ.symm).mpr hQ', ?_⟩
  rwa [hcoe, Set.ncard_image_of_injective _ e.symm.injective]

end Amplification

/-! ### 2. The General `√n` Closed Out-Neighborhood Bound and Conjecture Comparisons -/

section SqrtBound

/-- **General `√n` closed out-neighborhood bound for quasi-kernels**: every finite loopless digraph
`D` admits a `2`-kernel `Q` whose closed out-image satisfies
`√|V(D)| ≤ |D.closedOutImage Q|`. -/
theorem exists_quasiKernel_closedOutImage_ge_sqrt
    {V : Type} [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      Real.sqrt (Nat.card V : ℝ) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  have h0 : ∀ ⦃W : Type⦄ [Finite W] [Nonempty W] (H : Digraph W), H.IsLoopless →
      ∃ Q : Set W, H.IsStepKernel 2 Q ∧ (Nat.card W : ℝ) ^ (0 : ℝ) ≤ (Q.ncard : ℝ) := by
    intro W _ hne H hH
    obtain ⟨Q, hQ⟩ := hH.exists_isStepKernel_two
    obtain ⟨w₀⟩ := hne
    obtain ⟨q₀, hq₀, -⟩ := hQ.stepCovers (Set.mem_univ w₀)
    have hpos : 1 ≤ Q.ncard := (Set.ncard_pos (Set.toFinite Q)).mpr ⟨q₀, hq₀⟩
    refine ⟨Q, hQ, ?_⟩
    rw [Real.rpow_zero]
    exact_mod_cast hpos
  obtain ⟨Q, hQ, hbound⟩ := exists_quasiKernel_closedOutImage_ge_rpow
    Digraph.isHereditaryDigraphClass_isLoopless le_rfl zero_le_one h0 D hD
  refine ⟨Q, hQ, ?_⟩
  rw [Real.sqrt_eq_rpow]
  rw [add_zero] at hbound
  exact hbound

/-- `Fin n` specialization of `exists_quasiKernel_closedOutImage_ge_sqrt`: every loopless digraph
`D` on `Fin n` admits a `2`-kernel `Q` with `√n ≤ |D.closedOutImage Q|`. -/
theorem exists_quasiKernel_closedOutImage_ge_sqrt_fin
    {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsLoopless) :
    ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧
      Real.sqrt (n : ℝ) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  simpa [Nat.card_fin] using exists_quasiKernel_closedOutImage_ge_sqrt hD

/-- For every natural number `n`, `(n : ℝ) ^ (1 / 3) ≤ √n`. -/
private lemma rpow_one_third_le_sqrt_nat (n : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num), Real.sqrt_zero]
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- Recovery of Spiro's `|V(D)| ^ (1 / 3)` lower bound as a direct corollary of
`exists_quasiKernel_closedOutImage_ge_sqrt`. -/
theorem exists_quasiKernel_closedOutImage_ge_rpow_one_third
    {V : Type} [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Nat.card V : ℝ) ^ ((1 : ℝ) / 3) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  obtain ⟨Q, hQ, hsqrt⟩ := exists_quasiKernel_closedOutImage_ge_sqrt hD
  exact ⟨Q, hQ, (rpow_one_third_le_sqrt_nat (Nat.card V)).trans hsqrt⟩

/-- Strict improvement over `|V(D)| ^ (1 / 3)` for every finite loopless digraph on at least `2`
vertices. -/
theorem exists_quasiKernel_closedOutImage_gt_rpow_one_third
    {V : Type} [Finite V] {D : Digraph V} (hD : D.IsLoopless) (hcard : 2 ≤ Nat.card V) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Nat.card V : ℝ) ^ ((1 : ℝ) / 3) < ((D.closedOutImage Q).ncard : ℝ) := by
  obtain ⟨Q, hQ, hsqrt⟩ := exists_quasiKernel_closedOutImage_ge_sqrt hD
  have hgt1 : (1 : ℝ) < (Nat.card V : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hcard)
  have hlt : (Nat.card V : ℝ) ^ ((1 : ℝ) / 3) < Real.sqrt (Nat.card V : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hgt1 (by norm_num)
  exact ⟨Q, hQ, hlt.trans_le hsqrt⟩

/-- Combining `√|V(D)| ≤ |D.closedOutImage Q|` with integrality of `ncard` unconditionally resolves
the `|V(D)| / 2` Large Quasi-Kernel Conjecture bound for every finite loopless digraph on at most
`6` vertices (`⌈√n⌉ ≥ n / 2` for `0 ≤ n ≤ 6`). -/
theorem exists_quasiKernel_closedOutImage_ge_half_of_card_le_six
    {V : Type} [Finite V] {D : Digraph V} (hD : D.IsLoopless) (hcard : Nat.card V ≤ 6) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  obtain ⟨Q, hQ, hsqrt⟩ := exists_quasiKernel_closedOutImage_ge_sqrt hD
  set n : ℕ := Nat.card V
  set m : ℕ := (D.closedOutImage Q).ncard
  have hsq_real : (n : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    calc
      (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
      _ ≤ (m : ℝ) * (m : ℝ) := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt
  have hsq : n ≤ m * m := by exact_mod_cast hsq_real
  have h2m : n ≤ 2 * m := by
    by_cases hm : m ≤ 2
    · interval_cases m <;> omega
    · omega
  have h2m_real : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
  exact ⟨Q, hQ, by linarith⟩

/-- Conversely, for `4 ≤ n`, `√n ≤ n / 2`, so `Digraph.LargeClosedQuasiKernelConjecture` dominates
the `√n` bound on all digraphs of order `n ≥ 4`. -/
theorem exists_quasiKernel_closedOutImage_ge_sqrt_of_conjecture
    (hConj : Digraph.LargeClosedQuasiKernelConjecture) {n : ℕ} (hn : 4 ≤ n)
    {D : Digraph (Fin n)} (hD : D.IsLoopless) :
    ∃ Q : Set (Fin n), D.IsStepKernel 2 Q ∧
      Real.sqrt (n : ℝ) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  obtain ⟨Q, hQ, hhalf⟩ := hConj n D hD
  have h4n : (4 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right n hn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  exact ⟨Q, hQ, hsqrt_le.trans hhalf⟩

end SqrtBound

/-! ### 3. Hypothesis-Sharpness and Concrete Witnesses -/

section Witnesses

/-- **Sharpness of `D.IsLoopless`**: the `1`-vertex complete digraph `(⊤ : Digraph (Fin 1))` has a
self-loop and admits no `2`-kernel. -/
theorem not_exists_isStepKernel_two_top_fin_one :
    ¬ (⊤ : Digraph (Fin 1)).IsLoopless ∧
      ¬ ∃ Q : Set (Fin 1), (⊤ : Digraph (Fin 1)).IsStepKernel 2 Q := by
  refine ⟨fun h ↦ h 0 trivial, ?_⟩
  rintro ⟨Q, hQ⟩
  obtain ⟨q, hq, -⟩ := hQ.stepCovers (Set.mem_univ (0 : Fin 1))
  exact hQ.isStableSet hq hq trivial

/-- **Sharpness of `0 ≤ c` in hereditary amplification**: at `c = -1`, every nonempty finite
loopless digraph `H` still satisfies `|V(H)| ^ (-1) ≤ 1 ≤ |Q|` for some `2`-kernel `Q`, yet on
`Empty` one has `(Nat.card Empty : ℝ) ^ ((1 + (-1)) / 2) = 1 > 0 = |(⊥.closedOutImage Q).ncard|`. -/
theorem not_exists_quasiKernel_closedOutImage_ge_rpow_neg_one :
    (∀ ⦃W : Type⦄ [Finite W] [Nonempty W] (H : Digraph W), H.IsLoopless →
      ∃ Q : Set W, H.IsStepKernel 2 Q ∧ (Nat.card W : ℝ) ^ (-1 : ℝ) ≤ (Q.ncard : ℝ)) ∧
    ¬ ∃ Q : Set Empty, (⊥ : Digraph Empty).IsStepKernel 2 Q ∧
      (Nat.card Empty : ℝ) ^ ((1 + (-1 : ℝ)) / 2) ≤
        (((⊥ : Digraph Empty).closedOutImage Q).ncard : ℝ) := by
  refine ⟨?_, ?_⟩
  · intro W _ _ H hH
    obtain ⟨Q, hQ⟩ := hH.exists_isStepKernel_two
    obtain ⟨w₀⟩ := ‹Nonempty W›
    obtain ⟨q₀, hq₀, -⟩ := hQ.stepCovers (Set.mem_univ w₀)
    have hQ1 : (1 : ℝ) ≤ (Q.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite Q)).mpr ⟨q₀, hq₀⟩
    have hW1 : (1 : ℝ) ≤ (Nat.card W : ℝ) := by exact_mod_cast Nat.card_pos
    have hrpow_le : (Nat.card W : ℝ) ^ (-1 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num : (-1 : ℝ) ≤ 0)).trans_eq
        (Real.rpow_zero _)
    exact ⟨Q, hQ, hrpow_le.trans hQ1⟩
  · rintro ⟨Q, -, hle⟩
    have hQ0 : Q = ∅ := Set.eq_empty_of_isEmpty Q
    rw [hQ0, Nat.card_of_isEmpty, Nat.cast_zero, Digraph.closedOutImage_empty,
      Set.ncard_empty, Nat.cast_zero] at hle
    norm_num at hle

/-- On the directed `3`-cycle `Digraph.cycleFinThree`, every `2`-kernel `Q` is a singleton and has
`(Digraph.cycleFinThree.closedOutImage Q).ncard = 2`, attaining `⌈√3⌉ = 2`. -/
theorem cycleFinThree_closedOutImage_eq_two_of_isStepKernel_two
    {Q : Set (Fin 3)} (hQ : Digraph.cycleFinThree.IsStepKernel 2 Q) :
    (∃ v : Fin 3, Q = {v}) ∧
      (Digraph.cycleFinThree.closedOutImage Q).ncard = 2 ∧
      Real.sqrt 3 < ((Digraph.cycleFinThree.closedOutImage Q).ncard : ℝ) := by
  obtain ⟨v, hv, -⟩ := hQ.stepCovers (Set.mem_univ (0 : Fin 3))
  have hQ_eq : Q = {v} := by
    refine Set.Subset.antisymm (fun u hu ↦ ?_) (Set.singleton_subset_iff.mpr hv)
    by_contra huv
    have hadj_or : Digraph.cycleFinThree.Adj u v ∨ Digraph.cycleFinThree.Adj v u := by
      fin_cases u <;> fin_cases v <;> simp_all
    exact hadj_or.elim (hQ.isStableSet hu hv) (hQ.isStableSet hv hu)
  have hncard : (Digraph.cycleFinThree.closedOutImage Q).ncard = 2 := by
    subst hQ_eq
    fin_cases v
    · exact Digraph.ncard_closedOutImage_cycleFinThree_singleton_zero.2
    · dsimp
      have heq : Digraph.cycleFinThree.closedOutImage {1} = {1, 2} := by
        ext w; fin_cases w <;> simp
      rw [heq]; exact Set.ncard_pair (by decide)
    · dsimp
      have heq : Digraph.cycleFinThree.closedOutImage {2} = {2, 0} := by
        ext w; fin_cases w <;> simp
      rw [heq]; exact Set.ncard_pair (by decide)
  have hlt : Real.sqrt 3 < ((Digraph.cycleFinThree.closedOutImage Q).ncard : ℝ) := by
    rw [hncard, Nat.cast_ofNat]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨⟨v, hQ_eq⟩, hncard, hlt⟩

/-- The directed `4`-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
@[expose] def cycleFinFour : Digraph (Fin 4) where
  Adj u v := v = u + 1

/-- Definitional unfolding of `cycleFinFour`. -/
lemma cycleFinFour_def : cycleFinFour = ⟨fun (u v : Fin 4) ↦ v = u + 1⟩ := rfl

/-- Adjacency characterization for `cycleFinFour`. -/
@[simp, grind =]
theorem cycleFinFour_adj (u v : Fin 4) : cycleFinFour.Adj u v ↔ v = u + 1 := .rfl

/-- `cycleFinFour` is an oriented digraph. -/
theorem isOriented_cycleFinFour : cycleFinFour.IsOriented := by
  intro u v huv hvu
  fin_cases u <;> fin_cases v <;> simp_all

/-- `cycleFinFour` is loopless. -/
theorem isLoopless_cycleFinFour : cycleFinFour.IsLoopless :=
  isOriented_cycleFinFour.isLoopless

/-- No singleton `{v}` is a `2`-kernel of `cycleFinFour` (since `v + 3` lies at directed distance
`3` from `v`). -/
theorem not_isStepKernel_two_cycleFinFour_singleton (v : Fin 4) :
    ¬ cycleFinFour.IsStepKernel 2 ({v} : Set (Fin 4)) := by
  intro h
  rcases (Digraph.stepCovers_two_iff.mp h.stepCovers) (v + 3) (Set.mem_univ _) with
    h0 | ⟨x, hx, h1⟩ | ⟨x, hx, u, h1, h2⟩
  · simp only [Set.mem_singleton_iff] at h0
    fin_cases v <;> revert h0 <;> decide
  · rw [Set.mem_singleton_iff.mp hx, cycleFinFour_adj] at h1
    fin_cases v <;> revert h1 <;> decide
  · rw [Set.mem_singleton_iff.mp hx, cycleFinFour_adj] at h1
    rw [cycleFinFour_adj, h1] at h2
    fin_cases v <;> revert h2 <;> decide

/-- On `cycleFinFour`, the antipodal pair `{0, 2}` is a `2`-kernel of cardinality `2 = √4` whose
closed out-image is all of `Fin 4` (cardinality `4 ≥ √4`). -/
theorem isStepKernel_two_cycleFinFour_pair_zero_two :
    cycleFinFour.IsStepKernel 2 ({0, 2} : Set (Fin 4)) ∧
      ({0, 2} : Set (Fin 4)).ncard = 2 ∧
      (cycleFinFour.closedOutImage ({0, 2} : Set (Fin 4))).ncard = 4 ∧
      Real.sqrt 4 ≤ ((cycleFinFour.closedOutImage ({0, 2} : Set (Fin 4))).ncard : ℝ) := by
  have hcl : cycleFinFour.closedOutImage ({0, 2} : Set (Fin 4)) = Set.univ := by
    ext w
    fin_cases w <;> simp
  have hker1 : cycleFinFour.IsStepKernel 1 ({0, 2} : Set (Fin 4)) := by
    rw [Digraph.isStepKernel_one_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, hcl⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at huv
  have hncard_cl : (cycleFinFour.closedOutImage ({0, 2} : Set (Fin 4))).ncard = 4 := by
    rw [hcl, Set.ncard_univ, Nat.card_fin]
  refine ⟨hker1.mono_deg (by decide), Set.ncard_pair (by decide), hncard_cl, ?_⟩
  rw [hncard_cl, Nat.cast_ofNat]
  exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

end Witnesses

end Papers.arxiv_2606_16571
