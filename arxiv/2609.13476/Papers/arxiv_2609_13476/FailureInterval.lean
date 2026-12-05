module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyar Afrasyab, "Edge-addition monotonicity
   of positive p-energy fails for every p >= 1", arXiv:2609.13476,
   https://arxiv.org/abs/2609.13476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Data.List.SignVariations
public import Papers.arxiv_2609_13476.ChainConstruction

import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Generalized Descartes Rule and the 17-Vertex Full Failure Interval

This module formalizes in Lean with standard axioms Section 6 of Koyar Afrasyab, *"Edge-addition
monotonicity of positive $p$-energy fails for every $p \ge 1$"* (`arXiv:2609.13476`), proving the
generalized Descartes rule of signs (`lem:descartes`), isolating the exact spectrum and rational
moment certificates of the 17-vertex pair $(G_0, G_1) = (G_{5,5}^{(0)}, G_{5,5}^{(1)})$, and
characterizing its complete failure interval $(\alpha, \beta)$ on $p \ge 1$ (`thm:fullinterval`).

## Main declarations

- **Generalized Descartes rule (`lem:descartes`)**:
  - `Papers.arxiv_2609_13476.card_zeros_rpow_sum_le_signVariations`,
    `Papers.arxiv_2609_13476.finite_zeros_rpow_sum`,
    `Papers.arxiv_2609_13476.ncard_zeros_rpow_sum_le_signVariations`.
- **17-vertex graph pair $(G_0, G_1)$ and equitable block reduction**:
  - `Papers.arxiv_2609_13476.seventeenGraphZero`,
    `Papers.arxiv_2609_13476.seventeenGraphOne`,
    `Papers.arxiv_2609_13476.seventeenEvenBlock`,
    `Papers.arxiv_2609_13476.seventeenOddBlock`,
    `Papers.arxiv_2609_13476.seventeenCubicZero`,
    `Papers.arxiv_2609_13476.seventeenCubicOne`,
    `Papers.arxiv_2609_13476.charpoly_adjMatrix_seventeenGraphZero`,
    `Papers.arxiv_2609_13476.charpoly_adjMatrix_seventeenGraphOne`.
- **Spectral roots, rational bounds, exponential polynomial, and moment certificates**:
  - `Papers.arxiv_2609_13476.seventeenNegA`, `Papers.arxiv_2609_13476.seventeenNegB`,
    `Papers.arxiv_2609_13476.seventeenNegC`,
    `Papers.arxiv_2609_13476.seventeenPosSmallZero`,
    `Papers.arxiv_2609_13476.seventeenPosLargeZero`,
    `Papers.arxiv_2609_13476.seventeenPosSmallOne`,
    `Papers.arxiv_2609_13476.seventeenPosLargeOne`,
    `Papers.arxiv_2609_13476.posEnergy_seventeenGraphOne_sub_seventeenGraphZero`,
    `Papers.arxiv_2609_13476.posEnergy_seventeenGraph_two_gt`,
    `Papers.arxiv_2609_13476.posEnergy_seventeenGraph_three_lt`,
    `Papers.arxiv_2609_13476.posEnergy_seventeenGraph_four_gt`.
- **Full failure interval (`thm:fullinterval`)**:
  - `Papers.arxiv_2609_13476.seventeenFailureAlpha`,
    `Papers.arxiv_2609_13476.seventeenFailureBeta`,
    `Papers.arxiv_2609_13476.existsUnique_seventeenGraph_failure_interval`,
    `Papers.arxiv_2609_13476.posEnergy_seventeenGraphOne_lt_iff`.

## Source correspondence

- Generalized Descartes rule (`main.tex`, Lemma 2 , lines 480–509):
  `card_zeros_rpow_sum_le_signVariations`, `finite_zeros_rpow_sum`,
  `ncard_zeros_rpow_sum_le_signVariations`.
- 17-vertex pair $G_0, G_1$, equitable characteristic polynomials
  `\eqref{eq:char0}`--`\eqref{eq:char1}`, negative root equations `\eqref{eq:a}`--`\eqref{eq:b}`,
  positive eigenvalue ordering `\eqref{eq:ordering}`, exponential-polynomial difference
  (`\eqref{eq:exp-poly}`), and rational sign certificates `\eqref{eq:delta3}`,
  `\eqref{eq:delta3cert}`, `\eqref{eq:delta2}`, `\eqref{eq:delta2cert}`, `\eqref{eq:delta4}`,
  `\eqref{eq:delta4cert}` (`main.tex`, lines 427–478, 511–593).
- Full failure interval characterization (`main.tex`, Theorem 2 ,
  lines 596–619): `existsUnique_seventeenGraph_failure_interval`,
  `posEnergy_seventeenGraphOne_lt_iff`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial Matrix Topology

namespace Papers.arxiv_2609_13476

/-! ### 1. Generalized Descartes Rule of Signs (`lem:descartes`) -/

section GeneralizedDescartes

private lemma continuous_fin_sum {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : ∀ j, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j : Fin m, f j x) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun j ↦ hf j.succ))

private lemma sign_mul_pos {x a : ℝ} (ha : 0 < a) :
    SignType.sign (x * a) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, mul_neg_of_neg_of_pos hx ha]
  · simp
  · simp [hx, mul_pos hx ha]

private lemma card_pos_zeros_rpow_sum_zero_base :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℝ) (δ : Fin m → ℝ),
      (∀ i, c i ≠ 0) → (∀ j, 0 < δ j) → StrictMono δ →
      ∀ (S : Finset ℝ), (∀ x ∈ S, 0 < x ∧ c 0 + ∑ j : Fin m, c j.succ * x ^ δ j = 0) →
      S.card ≤ (List.ofFn c).signVariations
  | 0, c, δ, hc, _, _, S, hS => by
    have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hc 0 (by simpa using (hS x hx).2)
    simp [hS_empty]
  | m + 1, c, δ, hc, hδ_pos, hδ_mono, S, hS => by
    have ih := card_pos_zeros_rpow_sum_zero_base m
    let f : ℝ → ℝ := fun x ↦ c 0 + ∑ j : Fin (m + 1), c j.succ * x ^ δ j
    let f' : ℝ → ℝ := fun x ↦ ∑ j : Fin (m + 1), (c j.succ * δ j) * x ^ (δ j - 1)
    have hf_cont : ContinuousOn f (Set.Ici 0) :=
      continuousOn_const.add (Continuous.continuousOn (continuous_fin_sum fun j ↦
        continuous_const.mul (Real.continuous_rpow_const (hδ_pos j).le)))
    have hf_zero : f 0 = c 0 := by simp [f, Real.zero_rpow (hδ_pos _).ne']
    have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := fun x hx ↦ by
      have hd : HasDerivAt (fun y ↦ c 0 + ∑ j : Fin (m + 1), c j.succ * y ^ δ j)
          (0 + ∑ j : Fin (m + 1), c j.succ * (1 * δ j * x ^ (δ j - 1))) x :=
        (hasDerivAt_const x (c 0)).add (HasDerivAt.fun_sum fun j _ ↦
          (hasDerivAt_id x |>.rpow_const (Or.inl hx.ne')).const_mul (c j.succ))
      convert hd using 1; simp only [f', zero_add, one_mul, mul_assoc]
    have hderiv_zeros_le : ∀ (T : Finset ℝ), (∀ w ∈ T, 0 < w ∧ deriv f w = 0) →
        T.card ≤ (List.ofFn (Fin.tail c)).signVariations := fun T hT ↦ by
      let c' : Fin (m + 1) → ℝ := fun j ↦ c j.succ * δ j
      let δ' : Fin m → ℝ := fun j ↦ δ j.succ - δ 0
      have hsub := ih c' δ' (fun j ↦ mul_ne_zero (hc j.succ) (hδ_pos j).ne')
        (fun j ↦ sub_pos.mpr (hδ_mono j.succ_pos))
        (fun i j hij ↦ sub_lt_sub_right (hδ_mono (Fin.succ_lt_succ_iff.mpr hij)) _) T
        fun w hw ↦ by
        obtain ⟨hw_pos, hw_deriv⟩ := hT w hw; refine ⟨hw_pos, ?_⟩
        have hf'w : f' w = 0 := by rwa [(hf_deriv w hw_pos).deriv] at hw_deriv
        have hfac : f' w = w ^ (δ 0 - 1) * (c' 0 + ∑ j : Fin m, c' j.succ * w ^ δ' j) := by
          rw [mul_add, Finset.mul_sum]; simp only [f', Fin.sum_univ_succ, c', δ']
          congr 1; · ring
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hexp : δ j.succ - 1 = (δ 0 - 1) + (δ j.succ - δ 0) := by ring
            rw [hexp, Real.rpow_add hw_pos]; ring
        rw [hfac, mul_eq_zero] at hf'w
        exact hf'w.resolve_left (Real.rpow_pos_of_pos hw_pos _).ne'
      have hsign_eq :
          (List.ofFn c').map SignType.sign = (List.ofFn (Fin.tail c)).map SignType.sign := by
        simp only [List.map_ofFn]; congr 1; funext j; exact sign_mul_pos (hδ_pos j)
      rwa [List.signVariations_congr hsign_eq] at hsub
    by_cases hS_empty : S = ∅
    · simp [hS_empty]
    have hS_pos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS_empty)
    let k := S.card
    let z : Fin k → ℝ := S.orderEmbOfFin rfl
    have hz_pos : ∀ i, 0 < z i := fun i ↦ (hS (z i) (S.orderEmbOfFin_mem rfl i)).1
    have hz_zero : ∀ i, f (z i) = 0 := fun i ↦ (hS (z i) (S.orderEmbOfFin_mem rfl i)).2
    have hrolle_step :
        ∀ j : Fin (k - 1), ∃ w ∈ Set.Ioo (z ⟨j.val, by omega⟩) (z ⟨j.val + 1, by omega⟩),
          deriv f w = 0 := fun j ↦
      exists_deriv_eq_zero
        ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
        (hf_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (hz_pos _).le)))
        ((hz_zero _).trans (hz_zero _).symm)
    choose w hw_Ioo hw_deriv using hrolle_step
    have hw_strict : StrictMono w := fun i j hij ↦ lt_of_lt_of_le (hw_Ioo i).2
      (((S.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr hij)).trans (hw_Ioo j).1.le)
    let T : Finset ℝ := Finset.univ.image w
    have hT_card : T.card = k - 1 := by
      rw [Finset.card_image_of_injective _ hw_strict.injective, Finset.card_fin]
    have hT_zeros : ∀ y ∈ T, 0 < y ∧ deriv f y = 0 := fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(hz_pos _).trans (hw_Ioo j).1, hw_deriv j⟩
    have hofFn_eq : List.ofFn c = c 0 :: c 1 :: List.ofFn (fun j : Fin m ↦ c j.succ.succ) := by
      rw [List.ofFn_succ, List.ofFn_succ]; rfl
    have htail_eq :
        List.ofFn (Fin.tail c) = c 1 :: List.ofFn (fun j : Fin m ↦ c j.succ.succ) := by
      rw [List.ofFn_succ]; rfl
    by_cases hsign : SignType.sign (c 0) = SignType.sign (c 1)
    · have hc0_ne : c 0 ≠ 0 := hc 0
      have hextra : ∃ w₀ ∈ Set.Ioo 0 (z ⟨0, hS_pos⟩), deriv f w₀ = 0 := by
        have htend_rem : Filter.Tendsto
            (fun x : ℝ ↦ c 1 + ∑ j : Fin m, c j.succ.succ * x ^ (δ j.succ - δ 0))
            (𝓝[>] 0) (𝓝 (c 1)) := by
          have hcont_rem : Continuous fun x : ℝ ↦
              ∑ j : Fin m, c j.succ.succ * x ^ (δ j.succ - δ 0) :=
            continuous_fin_sum fun j ↦ continuous_const.mul
              (Real.continuous_rpow_const (sub_pos.mpr (hδ_mono j.succ_pos)).le)
          have hval0 : (∑ j : Fin m, c j.succ.succ * (0 : ℝ) ^ (δ j.succ - δ 0)) = 0 := by
            simp [Real.zero_rpow (sub_pos.mpr (hδ_mono _)).ne']
          simpa [hval0] using tendsto_const_nhds.add
            ((hcont_rem.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
        have hpos_val : ∃ x₁ ∈ Set.Ioo 0 (z ⟨0, hS_pos⟩), 0 < c 0 * (f x₁ - f 0) := by
          have hmem : ∀ᶠ x in 𝓝[>] 0, x ∈ Set.Ioo 0 (z ⟨0, hS_pos⟩) ∧
              0 < c 0 * (c 1 + ∑ j : Fin m, c j.succ.succ * x ^ (δ j.succ - δ 0)) := by
            refine Filter.Eventually.and (Ioo_mem_nhdsGT (hz_pos ⟨0, hS_pos⟩)) ?_
            have hc01 : 0 < c 0 * c 1 := by
              rcases lt_trichotomy (c 0) 0 with hc0_lt | hc0_eq | hc0_gt
              · exact mul_pos_of_neg_of_neg hc0_lt
                  (sign_eq_neg_one_iff.mp (hsign.symm.trans (sign_eq_neg_one_iff.mpr hc0_lt)))
              · exact absurd hc0_eq hc0_ne
              · exact mul_pos hc0_gt
                  (sign_eq_one_iff.mp (hsign.symm.trans (sign_eq_one_iff.mpr hc0_gt)))
            exact (tendsto_const_nhds.mul htend_rem).eventually (Ioi_mem_nhds hc01)
          obtain ⟨x₁, hx₁_mem, _⟩ := (hmem.and self_mem_nhdsWithin).exists
          refine ⟨x₁, hx₁_mem.1, ?_⟩
          have hf_sub : f x₁ - f 0 = x₁ ^ δ 0 *
              (c 1 + ∑ j : Fin m, c j.succ.succ * x₁ ^ (δ j.succ - δ 0)) := by
            rw [hf_zero]; simp only [f, add_sub_cancel_left, Fin.sum_univ_succ,
              Fin.succ_zero_eq_one]; rw [mul_add, Finset.mul_sum]; congr 1
            · ring
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hexp : δ j.succ = δ 0 + (δ j.succ - δ 0) := by ring
              rw [hexp, Real.rpow_add hx₁_mem.1.1]; ring
          rw [hf_sub, mul_left_comm]
          exact mul_pos (Real.rpow_pos_of_pos hx₁_mem.1.1 _) hx₁_mem.2
        obtain ⟨x₁, hx₁, hx₁_sign⟩ := hpos_val
        have hz0_pos : 0 < z ⟨0, hS_pos⟩ := hz_pos ⟨0, hS_pos⟩
        have hcont0 : ContinuousOn f (Set.Icc 0 (z ⟨0, hS_pos⟩)) :=
          hf_cont.mono Set.Icc_subset_Ici_self
        have hc0_sq : 0 < c 0 * (f 0 - f (z ⟨0, hS_pos⟩)) := by
          rw [hf_zero, hz_zero, sub_zero]; exact mul_self_pos.mpr hc0_ne
        rcases lt_or_gt_of_ne hc0_ne with hc0_neg | hc0_pos
        · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
            isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hz0_pos.le) hcont0
          have hw₀_lt1 : f w₀ < f 0 :=
            (hw₀_min (Set.Ioo_subset_Icc_self hx₁)).trans_lt (by nlinarith)
          have hw₀_lt2 : f w₀ < f (z ⟨0, hS_pos⟩) := hw₀_lt1.trans (by nlinarith)
          have hw₀_Ioo : w₀ ∈ Set.Ioo 0 (z ⟨0, hS_pos⟩) :=
            ⟨lt_of_le_of_ne hw₀_mem.1 fun h ↦ by subst h; exact hw₀_lt1.ne rfl,
             lt_of_le_of_ne hw₀_mem.2 fun h ↦ by subst h; exact hw₀_lt2.ne rfl⟩
          exact ⟨w₀, hw₀_Ioo,
            (hw₀_min.isLocalMin (Icc_mem_nhds hw₀_Ioo.1 hw₀_Ioo.2)).deriv_eq_zero⟩
        · obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
            isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hz0_pos.le) hcont0
          have hw₀_gt1 : f 0 < f w₀ :=
            (by nlinarith : f 0 < f x₁).trans_le (hw₀_max (Set.Ioo_subset_Icc_self hx₁))
          have hw₀_gt2 : f (z ⟨0, hS_pos⟩) < f w₀ := (by nlinarith : f _ < f 0).trans hw₀_gt1
          have hw₀_Ioo : w₀ ∈ Set.Ioo 0 (z ⟨0, hS_pos⟩) :=
            ⟨lt_of_le_of_ne hw₀_mem.1 fun h ↦ by subst h; exact hw₀_gt1.ne' rfl,
             lt_of_le_of_ne hw₀_mem.2 fun h ↦ by subst h; exact hw₀_gt2.ne' rfl⟩
          exact ⟨w₀, hw₀_Ioo,
            (hw₀_max.isLocalMax (Icc_mem_nhds hw₀_Ioo.1 hw₀_Ioo.2)).deriv_eq_zero⟩
      obtain ⟨w₀, hw₀_Ioo, hw₀_deriv⟩ := hextra
      have hw₀_notMem : w₀ ∉ T := by
        intro hmem; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
        have hlt1 : z ⟨0, hS_pos⟩ ≤ z ⟨j.val, by omega⟩ :=
          (S.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        linarith [hw₀_Ioo.2, (hw_Ioo j).1]
      have hbound := hderiv_zeros_le (insert w₀ T) fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact ⟨hw₀_Ioo.1, hw₀_deriv⟩
        · exact hT_zeros y hyT
      have hT'_card : (insert w₀ T).card = k := by
        rw [Finset.card_insert_of_notMem hw₀_notMem, hT_card]; omega
      have hsv : (List.ofFn c).signVariations = (List.ofFn (Fin.tail c)).signVariations := by
        rw [hofFn_eq, htail_eq, List.signVariations_cons_cons_of_ne_zero _ (hc 0) (hc 1),
          ite_eq_left_iff.mpr (absurd hsign ·), add_zero]
      omega
    · have hbound := hderiv_zeros_le T hT_zeros
      have hsv : (List.ofFn c).signVariations = (List.ofFn (Fin.tail c)).signVariations + 1 := by
        rw [hofFn_eq, htail_eq, List.signVariations_cons_cons_of_ne_zero _ (hc 0) (hc 1),
          ite_eq_right_iff.mpr (absurd · hsign)]
      omega

private lemma card_pos_zeros_rpow_sum_le_signVariations {r : ℕ} (hr : 1 ≤ r) {c ρ : Fin r → ℝ}
    (hρ : StrictMono ρ) (hc : ∀ i, c i ≠ 0) {S : Finset ℝ}
    (hS : ∀ x ∈ S, 0 < x ∧ (∑ i : Fin r, c i * x ^ ρ i) = 0) :
    S.card ≤ (List.ofFn c).signVariations := by
  cases r with
  | zero => omega
  | succ m =>
    refine card_pos_zeros_rpow_sum_zero_base m c (fun j ↦ ρ j.succ - ρ 0) hc
      (fun j ↦ sub_pos.mpr (hρ j.succ_pos))
      (fun i j hij ↦ sub_lt_sub_right (hρ (Fin.succ_lt_succ_iff.mpr hij)) _) S fun x hx ↦ ?_
    obtain ⟨hx_pos, hsum⟩ := hS x hx; refine ⟨hx_pos, ?_⟩
    have hpow_ne : x ^ ρ 0 ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have hfac : ∑ i : Fin (m + 1), c i * x ^ ρ i =
        x ^ ρ 0 * (c 0 + ∑ j : Fin m, c j.succ * x ^ (ρ j.succ - ρ 0)) := by
      rw [mul_add, Finset.mul_sum, Fin.sum_univ_succ]; congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : ρ j.succ = ρ 0 + (ρ j.succ - ρ 0) := by ring
        rw [hexp, Real.rpow_add hx_pos]; ring
    rw [hfac, mul_eq_zero] at hsum; exact hsum.resolve_left hpow_ne

/-- **Generalized Descartes rule (`lem:descartes`)**: for `1 ≤ r`, `0 < a_0 < ... < a_{r-1}`, and
nonzero coefficients `c_i ≠ 0`, any finite set of real zeros of `s ↦ ∑ i, c_i * a_i ^ s` has
cardinality at most the number of sign variations of `(c_0, ..., c_{r-1})`. -/
theorem card_zeros_rpow_sum_le_signVariations {r : ℕ} (hr : 1 ≤ r) {c a : Fin r → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_mono : StrictMono a) (hc : ∀ i, c i ≠ 0)
    {S : Finset ℝ} (hS : ∀ s ∈ S, (∑ i : Fin r, c i * (a i) ^ s) = 0) :
    S.card ≤ (List.ofFn c).signVariations := by
  let S' : Finset ℝ := S.image Real.exp
  rw [← Finset.card_image_of_injective S Real.exp_injective]
  refine card_pos_zeros_rpow_sum_le_signVariations hr (ρ := fun i ↦ Real.log (a i))
    (fun _ _ hij ↦ Real.log_lt_log (ha_pos _) (ha_mono hij)) hc fun x hx ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨Real.exp_pos s, ?_⟩
  have heq : ∑ i : Fin r, c i * (Real.exp s) ^ Real.log (a i) =
      ∑ i : Fin r, c i * (a i) ^ s := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Real.exp_mul, mul_comm s (Real.log (a i)), Real.exp_mul, Real.exp_log (ha_pos i)]
  rw [heq]; exact hS s hs

/-- The real zero set of `s ↦ ∑ i, c_i * a_i ^ s` is finite whenever `1 ≤ r`,
`0 < a_0 < ... < a_{r-1}`, and every `c_i ≠ 0`. -/
theorem finite_zeros_rpow_sum {r : ℕ} (hr : 1 ≤ r) {c a : Fin r → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_mono : StrictMono a) (hc : ∀ i, c i ≠ 0) :
    {s : ℝ | (∑ i : Fin r, c i * (a i) ^ s) = 0}.Finite := by
  by_contra hinf
  obtain ⟨S, hS_sub, hS_card⟩ := (Set.Infinite.exists_subset_card_eq (Set.not_finite.mp hinf)
    ((List.ofFn c).signVariations + 1))
  have hle := card_zeros_rpow_sum_le_signVariations hr ha_pos ha_mono hc fun s hs ↦ hS_sub hs
  omega

/-- Cardinality bound (`Set.ncard`) for the full real zero set of `s ↦ ∑ i, c_i * a_i ^ s`. -/
theorem ncard_zeros_rpow_sum_le_signVariations {r : ℕ} (hr : 1 ≤ r) {c a : Fin r → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_mono : StrictMono a) (hc : ∀ i, c i ≠ 0) :
    {s : ℝ | (∑ i : Fin r, c i * (a i) ^ s) = 0}.ncard ≤ (List.ofFn c).signVariations := by
  have hfin := finite_zeros_rpow_sum hr ha_pos ha_mono hc
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_zeros_rpow_sum_le_signVariations hr ha_pos ha_mono hc fun s hs ↦
    (Set.Finite.mem_toFinset hfin).mp hs

end GeneralizedDescartes

/-! ### 2. The $17$-Vertex Pair $(G_0, G_1)$ and Equitable Block Reduction -/

section SeventeenGraphs

/-- The $17$-vertex graph $G_0 = G_{5,5}^{(0)} = H_{5,5,3}^{(0)}$ on `ChainVertex 3 5`. -/
abbrev seventeenGraphZero : SimpleGraph (ChainVertex 3 5) := chainGraphZero 5 5 3

/-- The $17$-vertex graph $G_1 = G_{5,5}^{(1)} = G_0 + uv = H_{5,5,3}^{(1)}$. -/
abbrev seventeenGraphOne : SimpleGraph (ChainVertex 3 5) := chainGraphOne 5 5 3

/-- `ChainVertex 3 5` has cardinality `17`. -/
theorem card_chainVertex_three_five : Fintype.card (ChainVertex 3 5) = 17 := by
  rw [card_chainVertex]

/-- The $17$-vertex graph $G_0$ is connected. -/
theorem connected_seventeenGraphZero : seventeenGraphZero.Connected :=
  connected_chainGraphZero (by omega) (by omega) (by omega)

/-- The endpoint vertices `chainU` and `chainV` are nonadjacent in $G_0$. -/
theorem not_adj_seventeenGraphZero_chainU_chainV :
    ¬ seventeenGraphZero.Adj chainU chainV :=
  not_adj_chainGraphZero_chainU_chainV 5 5 3

/-- The symmetric (reflection-even) $3 \times 3$ quotient block $P_t$ on `(0+4, 1+3, 2)`. -/
noncomputable def seventeenEvenBlock (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i.val = 0 ∧ j.val = 0 then t
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then Real.sqrt 5
    else if (i.val = 1 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 2) then 4
    else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 5 * Real.sqrt 2
    else 0

/-- The antisymmetric (reflection-odd) $2 \times 2$ quotient block $M_t$ on `(0-4, 1-3)`. -/
noncomputable def seventeenOddBlock (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i.val = 0 ∧ j.val = 0 then -t
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then Real.sqrt 5
    else if i.val = 1 ∧ j.val = 1 then 4
    else 0

/-- The cubic factor $f_0(X) = X^3 - 8 X^2 - 39 X + 20$ of $\chi_{G_0}(X)$. -/
noncomputable def seventeenCubicZero : ℝ[X] :=
  Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 - 39 * Polynomial.X + 20

/-- The cubic factor $f_1(X) = X^3 - 9 X^2 - 31 X + 54$ of $\chi_{G_1}(X)$. -/
noncomputable def seventeenCubicOne : ℝ[X] :=
  Polynomial.X ^ 3 - 9 * Polynomial.X ^ 2 - 31 * Polynomial.X + 54

private noncomputable def seventeenBasis : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    if (i.val = 0 ∧ (j.val = 0 ∨ j.val = 3)) ∨ (i.val = 1 ∧ (j.val = 1 ∨ j.val = 4)) then 1
    else if i.val = 2 ∧ j.val = 2 then Real.sqrt 2
    else if (i.val = 3 ∧ j.val = 1) ∨ (i.val = 4 ∧ j.val = 0) then 1
    else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then -1
    else 0

private noncomputable def seventeenBasisInv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    if (i.val = 0 ∧ (j.val = 0 ∨ j.val = 4)) ∨ (i.val = 1 ∧ (j.val = 1 ∨ j.val = 3)) then 1 / 2
    else if i.val = 2 ∧ j.val = 2 then Real.sqrt 2 / 2
    else if (i.val = 3 ∧ j.val = 0) ∨ (i.val = 4 ∧ j.val = 1) then 1 / 2
    else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then -(1 / 2)
    else 0

private lemma seventeenBasis_det_ne_zero : seventeenBasis.det ≠ 0 := fun hdet ↦ by
  have hmul : seventeenBasis * seventeenBasisInv = 1 := by
    have hsqrt2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
    simp only [seventeenBasis, seventeenBasisInv, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num; exact hsqrt2
  have h1 : (seventeenBasis * seventeenBasisInv).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, hdet, zero_mul] at h1; exact zero_ne_one h1

private noncomputable def seventeenQuotientModel (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun p q : Fin 5 ↦
    if (p.val = 0 ∧ q.val = 4) ∨ (p.val = 4 ∧ q.val = 0) then t
    else if (p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0) ∨
        (p.val = 3 ∧ q.val = 4) ∨ (p.val = 4 ∧ q.val = 3) then Real.sqrt 5
    else if (p.val = 1 ∧ q.val = 1) ∨ (p.val = 2 ∧ q.val = 2) ∨ (p.val = 3 ∧ q.val = 3) then 4
    else if (p.val = 1 ∧ q.val = 2) ∨ (p.val = 2 ∧ q.val = 1) ∨
        (p.val = 2 ∧ q.val = 3) ∨ (p.val = 3 ∧ q.val = 2) then 5
    else 0

private lemma chainQuotientMatrix_three_five_eq (t : ℝ) :
    chainQuotientMatrix 3 5 5 t = seventeenQuotientModel t := by
  have h0b (j : Fin 3) : chainQuotientMatrix 3 5 5 t 0 ⟨j.val + 1, by omega⟩ =
      if j.val = 0 then Real.sqrt 5 else 0 := by simp [chainQuotientMatrix_zero_block]
  have hb0 (i : Fin 3) : chainQuotientMatrix 3 5 5 t ⟨i.val + 1, by omega⟩ 0 =
      if i.val = 0 then Real.sqrt 5 else 0 := by simp [chainQuotientMatrix_block_zero]
  have h4b (j : Fin 3) : chainQuotientMatrix 3 5 5 t 4 ⟨j.val + 1, by omega⟩ =
      if j.val = 2 then Real.sqrt 5 else 0 := by
    simpa using chainQuotientMatrix_last_block (k := 3) (n := 5) (d := 5) t j
  have hb4 (i : Fin 3) : chainQuotientMatrix 3 5 5 t ⟨i.val + 1, by omega⟩ 4 =
      if i.val = 2 then Real.sqrt 5 else 0 := by
    simpa using chainQuotientMatrix_block_last (k := 3) (n := 5) (d := 5) t i
  have hbb (i j : Fin 3) :
      chainQuotientMatrix 3 5 5 t ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
        if i = j then 4 else if (SimpleGraph.pathGraph 3).Adj i j then 5 else 0 := by
    rw [chainQuotientMatrix_block_block]; norm_num
  ext p q; rw [seventeenQuotientModel, Matrix.of_apply]
  fin_cases p <;> fin_cases q <;>
    first
    | exact chainQuotientMatrix_zero_zero 3 5 5 t
    | exact chainQuotientMatrix_zero_last 3 5 5 t
    | exact chainQuotientMatrix_last_zero 3 5 5 t
    | exact chainQuotientMatrix_last_last 3 5 5 t
    | simpa using h0b 0 | simpa using h0b 1 | simpa using h0b 2
    | simpa using hb0 0 | simpa using hb0 1 | simpa using hb0 2
    | simpa using h4b 0 | simpa using h4b 1 | simpa using h4b 2
    | simpa using hb4 0 | simpa using hb4 1 | simpa using hb4 2
    | simpa [SimpleGraph.pathGraph_adj] using hbb 0 0
    | simpa [SimpleGraph.pathGraph_adj] using hbb 0 1
    | simpa [SimpleGraph.pathGraph_adj] using hbb 0 2
    | simpa [SimpleGraph.pathGraph_adj] using hbb 1 0
    | simpa [SimpleGraph.pathGraph_adj] using hbb 1 1
    | simpa [SimpleGraph.pathGraph_adj] using hbb 1 2
    | simpa [SimpleGraph.pathGraph_adj] using hbb 2 0
    | simpa [SimpleGraph.pathGraph_adj] using hbb 2 1
    | simpa [SimpleGraph.pathGraph_adj] using hbb 2 2

private noncomputable def seventeenBlockModel (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (seventeenEvenBlock t) 0 0 (seventeenOddBlock t))

private lemma seventeenBlockModel_apply (t : ℝ) (i j : Fin 5) :
    seventeenBlockModel t i j =
      if i.val = 0 ∧ j.val = 0 then t
      else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then Real.sqrt 5
      else if (i.val = 1 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 2) then 4
      else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 5 * Real.sqrt 2
      else if i.val = 3 ∧ j.val = 3 then -t
      else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then Real.sqrt 5
      else if i.val = 4 ∧ j.val = 4 then 4
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [seventeenBlockModel, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv,
      Fin.addCases, seventeenEvenBlock, seventeenOddBlock]

private lemma chainQuotientMatrix_mul_seventeenBasis (t : ℝ) :
    chainQuotientMatrix 3 5 5 t * seventeenBasis =
      seventeenBasis * seventeenBlockModel t := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [chainQuotientMatrix_three_five_eq]; ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [seventeenQuotientModel, seventeenBlockModel_apply, seventeenBasis, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith [h2]

/-- Block factorization of the $5 \times 5$ quotient characteristic polynomial for $G_t$:
`(chainQuotientMatrix 3 5 5 t).charpoly =
  (seventeenEvenBlock t).charpoly * (seventeenOddBlock t).charpoly`. -/
theorem charpoly_chainQuotientMatrix_three_five (t : ℝ) :
    (chainQuotientMatrix 3 5 5 t).charpoly =
      (seventeenEvenBlock t).charpoly * (seventeenOddBlock t).charpoly := by
  rw [Matrix.charpoly_eq_of_mul_eq_mul seventeenBasis_det_ne_zero
    (chainQuotientMatrix_mul_seventeenBasis t),
    seventeenBlockModel, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma charpoly_seventeenEvenBlock (t : ℝ) :
    (seventeenEvenBlock t).charpoly =
      Polynomial.X ^ 3 - (8 + Polynomial.C t) * Polynomial.X ^ 2 +
        (8 * Polynomial.C t - 39) * Polynomial.X + (34 * Polynomial.C t + 20) := by
  have h5 : Polynomial.C (Real.sqrt 5) ^ 2 = (5 : ℝ[X]) := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  have h2 : Polynomial.C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.isValue,
    Fin.reduceEq, not_false_eq_true, seventeenEvenBlock, Matrix.of_apply]
  norm_num [Polynomial.C_ofNat]
  linear_combination -25 * (Polynomial.X - Polynomial.C t) * h2 - (Polynomial.X - 4) * h5

/-- Characteristic polynomial of the even block `seventeenEvenBlock 0` is `seventeenCubicZero`. -/
theorem charpoly_seventeenEvenBlock_zero :
    (seventeenEvenBlock 0).charpoly = seventeenCubicZero := by
  rw [charpoly_seventeenEvenBlock, map_zero]; simp only [seventeenCubicZero]; ring

/-- Characteristic polynomial of the even block `seventeenEvenBlock 1` is `seventeenCubicOne`. -/
theorem charpoly_seventeenEvenBlock_one :
    (seventeenEvenBlock 1).charpoly = seventeenCubicOne := by
  rw [charpoly_seventeenEvenBlock, map_one]; simp only [seventeenCubicOne]; ring

/-- Characteristic polynomial of the odd block `seventeenOddBlock 0` is `(X - 5) * (X + 1)`. -/
theorem charpoly_seventeenOddBlock_zero :
    (seventeenOddBlock 0).charpoly = (Polynomial.X - 5) * (Polynomial.X + 1) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [seventeenOddBlock, Matrix.of_apply]; norm_num [Polynomial.C_ofNat]; ring

/-- Characteristic polynomial of the odd block `seventeenOddBlock 1` is `X^2 - 3 * X - 9`. -/
theorem charpoly_seventeenOddBlock_one :
    (seventeenOddBlock 1).charpoly = Polynomial.X ^ 2 - 3 * Polynomial.X - 9 := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [seventeenOddBlock, Matrix.of_apply]; norm_num [Polynomial.C_ofNat]; ring

/-- Exact characteristic polynomial of $G_0 = G_{5,5}^{(0)}$ (`main.tex`, eq. `\eqref{eq:char0}`):
`((seventeenGraphZero.adjMatrix ℝ).charpoly) = (X + 1) ^ 13 * (X - 5) * seventeenCubicZero`. -/
theorem charpoly_adjMatrix_seventeenGraphZero [DecidableRel seventeenGraphZero.Adj] :
    (seventeenGraphZero.adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 13 * (Polynomial.X - 5) * seventeenCubicZero := by
  rw [charpoly_adjMatrix_chainGraphZero_self (k := 3) (n := 5) (by omega) (by omega),
    charpoly_chainQuotientMatrix_three_five, charpoly_seventeenEvenBlock_zero,
    charpoly_seventeenOddBlock_zero]
  norm_num; ring

/-- Exact characteristic polynomial of $G_1 = G_{5,5}^{(1)}$ (`main.tex`, eq. `\eqref{eq:char1}`):
`((seventeenGraphOne.adjMatrix ℝ).charpoly) =`
`(X + 1) ^ 12 * (X^2 - 3*X - 9) * seventeenCubicOne`. -/
theorem charpoly_adjMatrix_seventeenGraphOne [DecidableRel seventeenGraphOne.Adj] :
    (seventeenGraphOne.adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 12 * (Polynomial.X ^ 2 - 3 * Polynomial.X - 9) *
        seventeenCubicOne := by
  rw [charpoly_adjMatrix_chainGraphOne_self (k := 3) (n := 5) (by omega) (by omega),
    charpoly_chainQuotientMatrix_three_five, charpoly_seventeenEvenBlock_one,
    charpoly_seventeenOddBlock_one]
  norm_num; ring

end SeventeenGraphs

/-! ### 3. Spectral Roots, Ordering, Exponential Polynomial, and Moment Certificates -/

section SeventeenSpectrum

private lemma cubic_roots_splits_vieta (p : ℝ[X]) (a₂ a₁ a₀ r₁ r₂ r₃ : ℝ)
    (hp : p = Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀)
    (hr₁ : p.eval r₁ = 0) (hr₂ : p.eval r₂ = 0) (hr₃ : p.eval r₃ = 0)
    (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃) :
    p.roots = {r₁, r₂, r₃} ∧
      p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) ∧
      r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = a₂ ^ 2 - 2 * a₁ ∧
      r₁ ^ 3 + r₂ ^ 3 + r₃ ^ 3 = -a₂ ^ 3 + 3 * a₂ * a₁ - 3 * a₀ ∧
      r₁ ^ 4 + r₂ ^ 4 + r₃ ^ 4 =
        (a₂ ^ 2 - 2 * a₁) ^ 2 - 2 * (a₁ ^ 2 - 2 * a₀ * a₂) := by
  have hlt : (Polynomial.C a₂ * Polynomial.X ^ 2 +
      (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) : ℝ[X]).degree < (3 : ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_C_mul_X_pow_le 2 a₂).trans_lt (by norm_num))
      ((Polynomial.degree_add_le _ _).trans_lt (max_lt
        ((Polynomial.degree_C_mul_X_le a₁).trans_lt (by norm_num))
        (Polynomial.degree_C_le.trans_lt (by norm_num)))))
  have hmon : p.Monic := by
    rw [hp, add_assoc, add_assoc]; exact Polynomial.monic_X_pow_add (R := ℝ) (n := 3) hlt
  have hnat : p.natDegree = 3 := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [hp, add_assoc, add_assoc, Polynomial.degree_add_eq_left_of_degree_lt
      (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]
  let S : Finset ℝ := {r₁, r₂, r₃}
  have hcard : S.card = 3 := by simp [S, Finset.card_insert_of_notMem, h₁₂, h₁₃, h₂₃]
  have hroots : p.roots = {r₁, r₂, r₃} := by
    have hS : p.roots = S.val := by
      refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_
        (by rw [hnat, hcard]) hmon.ne_zero
      intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    simpa [S, Multiset.insert_eq_cons, h₁₂, h₁₃, h₂₃] using hS
  have hsplit : p.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, hnat]; simp [Multiset.insert_eq_cons]
  have hfac : p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) := by
    have hprod := hsplit.eq_prod_roots
    rw [hmon.leadingCoeff, map_one, one_mul, hroots] at hprod
    simpa [Multiset.insert_eq_cons, mul_assoc] using hprod
  have hpoly : p = Polynomial.X ^ 3 + Polynomial.C (-(r₁ + r₂ + r₃)) * Polynomial.X ^ 2 +
      Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * Polynomial.X +
      Polynomial.C (-(r₁ * r₂ * r₃)) := by
    calc p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := hfac
      _ = _ := by simp only [map_neg, map_add, map_mul]; ring
  have hcoeff (n : ℕ) := congrArg (fun q : ℝ[X] ↦ q.coeff n) (hp.symm.trans hpoly)
  have hs1 : r₁ + r₂ + r₃ = -a₂ := by
    have h2 := hcoeff 2
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h2
    norm_num at h2; linarith
  have hs2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = a₁ := by
    have h1 := hcoeff 1
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h1
    norm_num at h1; linarith
  have hs3 : r₁ * r₂ * r₃ = -a₀ := by
    have h0 := hcoeff 0; simp at h0; linarith
  have hp2 : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = a₂ ^ 2 - 2 * a₁ := by
    linear_combination (r₁ + r₂ + r₃ - a₂) * hs1 - 2 * hs2
  have hp3 : r₁ ^ 3 + r₂ ^ 3 + r₃ ^ 3 = -a₂ ^ 3 + 3 * a₂ * a₁ - 3 * a₀ := by
    calc r₁ ^ 3 + r₂ ^ 3 + r₃ ^ 3
        = (r₁ + r₂ + r₃) ^ 3 - 3 * (r₁ + r₂ + r₃) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) +
            3 * (r₁ * r₂ * r₃) := by ring
      _ = -a₂ ^ 3 + 3 * a₂ * a₁ - 3 * a₀ := by rw [hs1, hs2, hs3]; ring
  have hp4 : r₁ ^ 4 + r₂ ^ 4 + r₃ ^ 4 =
      (a₂ ^ 2 - 2 * a₁) ^ 2 - 2 * (a₁ ^ 2 - 2 * a₀ * a₂) := by
    calc r₁ ^ 4 + r₂ ^ 4 + r₃ ^ 4
        = (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) ^ 2 -
            2 * ((r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2 -
              2 * (r₁ * r₂ * r₃) * (r₁ + r₂ + r₃)) := by ring
      _ = (a₂ ^ 2 - 2 * a₁) ^ 2 - 2 * (a₁ ^ 2 - 2 * a₀ * a₂) := by
          rw [hp2, hs1, hs2, hs3]; ring
  exact ⟨hroots, hfac, hp2, hp3, hp4⟩

private lemma seventeenCubicZero_eval (x : ℝ) :
    seventeenCubicZero.eval x = x ^ 3 - 8 * x ^ 2 - 39 * x + 20 := by
  simp [seventeenCubicZero]

private lemma seventeenCubicOne_eval (x : ℝ) :
    seventeenCubicOne.eval x = x ^ 3 - 9 * x ^ 2 - 31 * x + 54 := by
  simp [seventeenCubicOne]

private lemma exists_root_Ioo_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hab : a < b) (hopp : (f a < 0 ∧ 0 < f b) ∨ (f b < 0 ∧ 0 < f a)) :
    ∃ r ∈ Set.Ioo a b, f r = 0 := by
  rcases hopp with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by subst h; linarith⟩, hr0⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by subst h; linarith⟩, hr0⟩

private lemma continuous_cubic_eval (a₂ a₁ a₀ : ℝ) :
    Continuous fun x : ℝ ↦ x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ :=
  (((continuous_pow 3).add (continuous_const.mul (continuous_pow 2))).add
    (continuous_const.mul continuous_id)).add continuous_const

private lemma exists_seventeenCubicZero_roots :
    ∃ a x₀ X₀ : ℝ,
      seventeenCubicZero.eval (-a) = 0 ∧ seventeenCubicZero.eval x₀ = 0 ∧
      seventeenCubicZero.eval X₀ = 0 ∧
      753 / 200 < a ∧ a < 4 ∧ 0 < x₀ ∧ x₀ < 1 ∧ 56 / 5 < X₀ ∧ X₀ < 12 := by
  have hcont : Continuous fun x : ℝ ↦ seventeenCubicZero.eval x := by
    simp_rw [seventeenCubicZero_eval]
    simpa [sub_eq_add_neg, add_assoc] using continuous_cubic_eval (-8) (-39) 20
  obtain ⟨ra, hra, hra0⟩ :=
    exists_root_Ioo_of_continuousOn hcont (by norm_num : (-4 : ℝ) < -753 / 200) (Or.inl
      ⟨by rw [seventeenCubicZero_eval]; norm_num, by rw [seventeenCubicZero_eval]; norm_num⟩)
  obtain ⟨x₀, hx₀, hx₀0⟩ :=
    exists_root_Ioo_of_continuousOn hcont (by norm_num : (0 : ℝ) < 1) (Or.inr
      ⟨by rw [seventeenCubicZero_eval]; norm_num, by rw [seventeenCubicZero_eval]; norm_num⟩)
  obtain ⟨X₀, hX₀, hX₀0⟩ :=
    exists_root_Ioo_of_continuousOn hcont (by norm_num : (56 / 5 : ℝ) < 12) (Or.inl
      ⟨by rw [seventeenCubicZero_eval]; norm_num, by rw [seventeenCubicZero_eval]; norm_num⟩)
  exact ⟨-ra, x₀, X₀, by simpa using hra0, hx₀0, hX₀0,
    by linarith [hra.2], by linarith [hra.1], hx₀.1, hx₀.2, hX₀.1, hX₀.2⟩

private lemma exists_seventeenCubicOne_roots :
    ∃ b x₁ X₁ : ℝ,
      seventeenCubicOne.eval (-b) = 0 ∧ seventeenCubicOne.eval x₁ = 0 ∧
      seventeenCubicOne.eval X₁ = 0 ∧
      3 < b ∧ b < 454 / 125 ∧ 1 < x₁ ∧ x₁ < 2 ∧ 56 / 5 < X₁ ∧ X₁ < 13 := by
  have hcont : Continuous fun x : ℝ ↦ seventeenCubicOne.eval x := by
    simp_rw [seventeenCubicOne_eval]
    simpa [sub_eq_add_neg, add_assoc] using continuous_cubic_eval (-9) (-31) 54
  obtain ⟨rb, hrb, hrb0⟩ :=
    exists_root_Ioo_of_continuousOn hcont (by norm_num : (-454 / 125 : ℝ) < -3) (Or.inl
      ⟨by rw [seventeenCubicOne_eval]; norm_num, by rw [seventeenCubicOne_eval]; norm_num⟩)
  obtain ⟨x₁, hx₁, hx₁0⟩ :=
    exists_root_Ioo_of_continuousOn hcont (by norm_num : (1 : ℝ) < 2) (Or.inr
      ⟨by rw [seventeenCubicOne_eval]; norm_num, by rw [seventeenCubicOne_eval]; norm_num⟩)
  obtain ⟨X₁, hX₁, hX₁0⟩ :=
    exists_root_Ioo_of_continuousOn hcont (by norm_num : (56 / 5 : ℝ) < 13) (Or.inl
      ⟨by rw [seventeenCubicOne_eval]; norm_num, by rw [seventeenCubicOne_eval]; norm_num⟩)
  exact ⟨-rb, x₁, X₁, by simpa using hrb0, hx₁0, hX₁0,
    by linarith [hrb.2], by linarith [hrb.1], hx₁.1, hx₁.2, hX₁.1, hX₁.2⟩

/-- Absolute value `a ∈ (753/200, 4)` of the unique negative root `-a` of `seventeenCubicZero`. -/
noncomputable def seventeenNegA : ℝ :=
  Classical.choose exists_seventeenCubicZero_roots

/-- Smaller positive root `x_0 ∈ (0, 1)` of `seventeenCubicZero`. -/
noncomputable def seventeenPosSmallZero : ℝ :=
  Classical.choose (Classical.choose_spec exists_seventeenCubicZero_roots)

/-- Larger positive root `X_0 ∈ (56/5, 12)` of `seventeenCubicZero`. -/
noncomputable def seventeenPosLargeZero : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_seventeenCubicZero_roots))

/-- Absolute value `b ∈ (3, 454/125)` of the unique negative root `-b` of `seventeenCubicOne`. -/
noncomputable def seventeenNegB : ℝ :=
  Classical.choose exists_seventeenCubicOne_roots

/-- Smaller positive root `x_1 ∈ (1, 2)` of `seventeenCubicOne`. -/
noncomputable def seventeenPosSmallOne : ℝ :=
  Classical.choose (Classical.choose_spec exists_seventeenCubicOne_roots)

/-- Larger positive root `X_1 ∈ (56/5, 13)` of `seventeenCubicOne`. -/
noncomputable def seventeenPosLargeOne : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_seventeenCubicOne_roots))

/-- Absolute value `c = 3 * (√5 - 1) / 2` of the negative root of `X^2 - 3*X - 9`. -/
noncomputable def seventeenNegC : ℝ :=
  3 * (Real.sqrt 5 - 1) / 2

private lemma seventeenZero_roots_spec :
    seventeenCubicZero.eval (-seventeenNegA) = 0 ∧
      seventeenCubicZero.eval seventeenPosSmallZero = 0 ∧
      seventeenCubicZero.eval seventeenPosLargeZero = 0 ∧
      753 / 200 < seventeenNegA ∧ seventeenNegA < 4 ∧
      0 < seventeenPosSmallZero ∧ seventeenPosSmallZero < 1 ∧
      56 / 5 < seventeenPosLargeZero ∧ seventeenPosLargeZero < 12 :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec exists_seventeenCubicZero_roots))

private lemma seventeenOne_roots_spec :
    seventeenCubicOne.eval (-seventeenNegB) = 0 ∧
      seventeenCubicOne.eval seventeenPosSmallOne = 0 ∧
      seventeenCubicOne.eval seventeenPosLargeOne = 0 ∧
      3 < seventeenNegB ∧ seventeenNegB < 454 / 125 ∧
      1 < seventeenPosSmallOne ∧ seventeenPosSmallOne < 2 ∧
      56 / 5 < seventeenPosLargeOne ∧ seventeenPosLargeOne < 13 :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec exists_seventeenCubicOne_roots))

/-- Root equation for `seventeenNegA` (`main.tex`, eq. `\eqref{eq:a}`):
`a^3 + 8 * a^2 - 39 * a - 20 = 0`. -/
theorem seventeenNegA_eq :
    seventeenNegA ^ 3 + 8 * seventeenNegA ^ 2 - 39 * seventeenNegA - 20 = 0 := by
  have ha := seventeenZero_roots_spec.1
  rw [seventeenCubicZero_eval] at ha
  linarith [show seventeenNegA ^ 3 + 8 * seventeenNegA ^ 2 - 39 * seventeenNegA - 20 =
    -((-seventeenNegA) ^ 3 - 8 * (-seventeenNegA) ^ 2 - 39 * (-seventeenNegA) + 20) by ring]

/-- Rational bounds `753 / 200 < seventeenNegA < 4`. -/
theorem seventeenNegA_bounds : 753 / 200 < seventeenNegA ∧ seventeenNegA < 4 :=
  ⟨seventeenZero_roots_spec.2.2.2.1, seventeenZero_roots_spec.2.2.2.2.1⟩

/-- Root equation for `seventeenNegB` (`main.tex`, eq. `\eqref{eq:b}`):
`b^3 + 9 * b^2 - 31 * b - 54 = 0`. -/
theorem seventeenNegB_eq :
    seventeenNegB ^ 3 + 9 * seventeenNegB ^ 2 - 31 * seventeenNegB - 54 = 0 := by
  have hb := seventeenOne_roots_spec.1
  rw [seventeenCubicOne_eval] at hb
  linarith [show seventeenNegB ^ 3 + 9 * seventeenNegB ^ 2 - 31 * seventeenNegB - 54 =
    -((-seventeenNegB) ^ 3 - 9 * (-seventeenNegB) ^ 2 - 31 * (-seventeenNegB) + 54) by ring]

/-- Rational bounds `3 < seventeenNegB < 454 / 125`. -/
theorem seventeenNegB_bounds : 3 < seventeenNegB ∧ seventeenNegB < 454 / 125 :=
  ⟨seventeenOne_roots_spec.2.2.2.1, seventeenOne_roots_spec.2.2.2.2.1⟩

/-- Rational bounds `559 / 250 < √5 < 2237 / 1000`. -/
theorem sqrt_five_bounds : 559 / 250 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 559 / 250)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma seventeenCubicZero_spec_bundle :
    seventeenCubicZero.roots =
      {-seventeenNegA, seventeenPosSmallZero, seventeenPosLargeZero} ∧
      (-seventeenNegA) ^ 2 + seventeenPosSmallZero ^ 2 + seventeenPosLargeZero ^ 2 = 142 ∧
      (-seventeenNegA) ^ 3 + seventeenPosSmallZero ^ 3 + seventeenPosLargeZero ^ 3 = 1388 ∧
      (-seventeenNegA) ^ 4 + seventeenPosSmallZero ^ 4 + seventeenPosLargeZero ^ 4 = 16482 := by
  obtain ⟨ha, hx, hX, ha1, _, hx1, hx2, hX1, _⟩ := seventeenZero_roots_spec
  have h := cubic_roots_splits_vieta seventeenCubicZero (-8) (-39) 20
    (-seventeenNegA) seventeenPosSmallZero seventeenPosLargeZero
    (by simp only [seventeenCubicZero, map_neg, map_ofNat]; ring)
    ha hx hX (by linarith) (by linarith) (by linarith)
  refine ⟨h.1, ?_, ?_, ?_⟩ <;> [rw [h.2.2.1]; rw [h.2.2.2.1]; rw [h.2.2.2.2]] <;> norm_num

private lemma seventeenCubicOne_spec_bundle :
    seventeenCubicOne.roots =
      {-seventeenNegB, seventeenPosSmallOne, seventeenPosLargeOne} ∧
      seventeenCubicOne = (Polynomial.X - Polynomial.C (-seventeenNegB)) *
        (Polynomial.X - Polynomial.C seventeenPosSmallOne) *
        (Polynomial.X - Polynomial.C seventeenPosLargeOne) ∧
      (-seventeenNegB) ^ 2 + seventeenPosSmallOne ^ 2 + seventeenPosLargeOne ^ 2 = 143 ∧
      (-seventeenNegB) ^ 3 + seventeenPosSmallOne ^ 3 + seventeenPosLargeOne ^ 3 = 1404 ∧
      (-seventeenNegB) ^ 4 + seventeenPosSmallOne ^ 4 + seventeenPosLargeOne ^ 4 = 16583 := by
  obtain ⟨hb, hx, hX, hb1, _, hx1, hx2, hX1, _⟩ := seventeenOne_roots_spec
  have h := cubic_roots_splits_vieta seventeenCubicOne (-9) (-31) 54
    (-seventeenNegB) seventeenPosSmallOne seventeenPosLargeOne
    (by simp only [seventeenCubicOne, map_neg, map_ofNat]; ring)
    hb hx hX (by linarith) (by linarith) (by linarith)
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩ <;> [rw [h.2.2.1]; rw [h.2.2.2.1]; rw [h.2.2.2.2]] <;> norm_num

private lemma oddQuadOne_roots :
    (Polynomial.X ^ 2 - 3 * Polynomial.X - 9 : ℝ[X]).roots =
      {-seventeenNegC, (3 + 3 * Real.sqrt 5) / 2} := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : -seventeenNegC ≠ (3 + 3 * Real.sqrt 5) / 2 := by
    simp only [seventeenNegC]; linarith [sqrt_five_bounds.1]
  have hne0 : (Polynomial.X ^ 2 - 3 * Polynomial.X - 9 : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have hdeg : (Polynomial.X ^ 2 - 3 * Polynomial.X - 9 : ℝ[X]).natDegree ≤ 2 := by
    have h1 := Polynomial.natDegree_sub_le (Polynomial.X ^ 2 - 3 * Polynomial.X : ℝ[X]) 9
    have h2 := Polynomial.natDegree_sub_le (Polynomial.X ^ 2 : ℝ[X]) (3 * Polynomial.X)
    have hd2 : (Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have hd1 : (3 * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by simp
    have hd0 : (9 : ℝ[X]).natDegree = 0 := Polynomial.natDegree_ofNat 9
    omega
  let S : Finset ℝ := {-seventeenNegC, (3 + 3 * Real.sqrt 5) / 2}
  have hroots : (Polynomial.X ^ 2 - 3 * Polynomial.X - 9 : ℝ[X]).roots = S.val := by
    refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero (fun r hr ↦ ?_)
      (by simpa [S, hne] using hdeg) hne0
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;>
      [simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_ofNat, seventeenNegC];
       simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_ofNat]] <;> linarith [h5]
  rw [hroots]; simp [S, hne]

private lemma roots_charpoly_seventeenGraphZero [DecidableRel seventeenGraphZero.Adj] :
    (seventeenGraphZero.adjMatrix ℝ).charpoly.roots =
      13 • ({(-1 : ℝ)} : Multiset ℝ) +
        {5, -seventeenNegA, seventeenPosSmallZero, seventeenPosLargeZero} := by
  have hp1_ne : (Polynomial.X + 1 : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have hX5_ne : (Polynomial.X - 5 : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have hc0_ne : seventeenCubicZero ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h
    rw [seventeenCubicZero_eval, Polynomial.eval_zero] at this; norm_num at this
  rw [charpoly_adjMatrix_seventeenGraphZero,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 13 hp1_ne) hX5_ne) hc0_ne),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 13 hp1_ne) hX5_ne), Polynomial.roots_pow,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
    show (Polynomial.X - 5 : ℝ[X]) = Polynomial.X - Polynomial.C 5 by rw [← Polynomial.C_ofNat],
    Polynomial.roots_X_add_C, Polynomial.roots_X_sub_C, seventeenCubicZero_spec_bundle.1]
  simp only [Multiset.insert_eq_cons, Multiset.singleton_add, add_assoc]

private lemma roots_charpoly_seventeenGraphOne [DecidableRel seventeenGraphOne.Adj] :
    (seventeenGraphOne.adjMatrix ℝ).charpoly.roots =
      12 • ({(-1 : ℝ)} : Multiset ℝ) +
        {-seventeenNegC, (3 + 3 * Real.sqrt 5) / 2,
          -seventeenNegB, seventeenPosSmallOne, seventeenPosLargeOne} := by
  have hp1_ne : (Polynomial.X + 1 : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have hQ_ne : (Polynomial.X ^ 2 - 3 * Polynomial.X - 9 : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have hc1_ne : seventeenCubicOne ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h
    rw [seventeenCubicOne_eval, Polynomial.eval_zero] at this; norm_num at this
  rw [charpoly_adjMatrix_seventeenGraphOne,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 12 hp1_ne) hQ_ne) hc1_ne),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 12 hp1_ne) hQ_ne), Polynomial.roots_pow,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
    Polynomial.roots_X_add_C, oddQuadOne_roots, seventeenCubicOne_spec_bundle.1]
  simp only [Multiset.insert_eq_cons, Multiset.singleton_add, Multiset.cons_add, add_assoc]

/-- Strict ordering of the six positive eigenvalues of $G_0$ and $G_1$ (`main.tex`,
`\eqref{eq:ordering}`):
`0 < x_0 < x_1 < (3 + 3*√5)/2 < 5 < X_0 < X_1`. -/
theorem seventeenPosEigenvalues_strict_ordering :
    0 < seventeenPosSmallZero ∧
      seventeenPosSmallZero < seventeenPosSmallOne ∧
      seventeenPosSmallOne < (3 + 3 * Real.sqrt 5) / 2 ∧
      (3 + 3 * Real.sqrt 5) / 2 < 5 ∧
      5 < seventeenPosLargeZero ∧
      seventeenPosLargeZero < seventeenPosLargeOne := by
  obtain ⟨_, _, hX0_eq, _, _, hx0_pos, hx0_lt, hX0_gt, hX0_lt⟩ := seventeenZero_roots_spec
  obtain ⟨_, _, _, _, _, hx1_gt, hx1_lt, _, _⟩ := seventeenOne_roots_spec
  obtain ⟨hs5_lo, hs5_hi⟩ := sqrt_five_bounds
  have hX0_lt_X1 : seventeenPosLargeZero < seventeenPosLargeOne := by
    by_contra hle; push Not at hle
    have hdiff_neg :
        seventeenCubicOne.eval seventeenPosLargeZero -
          seventeenCubicZero.eval seventeenPosLargeZero < 0 := by
      rw [seventeenCubicOne_eval, seventeenCubicZero_eval]
      have hfac : (seventeenPosLargeZero ^ 3 - 9 * seventeenPosLargeZero ^ 2 -
            31 * seventeenPosLargeZero + 54) -
          (seventeenPosLargeZero ^ 3 - 8 * seventeenPosLargeZero ^ 2 -
            39 * seventeenPosLargeZero + 20) =
          -(seventeenPosLargeZero - 4) ^ 2 + 50 := by ring
      rw [hfac]
      have hsq : (36 / 5 : ℝ) ^ 2 < (seventeenPosLargeZero - 4) ^ 2 := by nlinarith
      linarith
    rw [hX0_eq, sub_zero] at hdiff_neg
    have hf1_val :
        seventeenCubicOne.eval seventeenPosLargeZero =
          (seventeenPosLargeZero + seventeenNegB) *
          (seventeenPosLargeZero - seventeenPosSmallOne) *
          (seventeenPosLargeZero - seventeenPosLargeOne) := by
      rw [seventeenCubicOne_spec_bundle.2.1]
      simp [Polynomial.eval_mul, Polynomial.eval_sub, sub_neg_eq_add]
    have hnonneg : 0 ≤ seventeenCubicOne.eval seventeenPosLargeZero := by
      rw [hf1_val]
      exact mul_nonneg (mul_nonneg (by linarith [seventeenNegB_bounds.1]) (by linarith))
        (sub_nonneg.mpr hle)
    linarith
  exact ⟨hx0_pos, hx0_lt.trans hx1_gt, by linarith, by linarith, by linarith, hX0_lt_X1⟩

/-- Exponential-polynomial formula for `posEnergy G_1 p - posEnergy G_0 p` for every real `p`
(`main.tex`, eq. `\eqref{eq:exp-poly}`):
`-(x_0 ^ p) + x_1 ^ p + ((3 + 3 * √5) / 2) ^ p - 5 ^ p - X_0 ^ p + X_1 ^ p`. -/
theorem posEnergy_seventeenGraphOne_sub_seventeenGraphZero (p : ℝ) :
    posEnergy seventeenGraphOne p - posEnergy seventeenGraphZero p =
      -(seventeenPosSmallZero ^ p) + seventeenPosSmallOne ^ p +
        ((3 + 3 * Real.sqrt 5) / 2) ^ p - (5 : ℝ) ^ p -
        seventeenPosLargeZero ^ p + seventeenPosLargeOne ^ p := by
  classical
  have hord := seventeenPosEigenvalues_strict_ordering
  have ha_neg : -seventeenNegA < 0 := by linarith [seventeenNegA_bounds.1]
  have hb_neg : -seventeenNegB < 0 := by linarith [seventeenNegB_bounds.1]
  have hc_neg : -seventeenNegC < 0 := by
    simp only [seventeenNegC]; linarith [sqrt_five_bounds.1]
  have h0_sum : posEnergy seventeenGraphZero p =
      seventeenPosSmallZero ^ p + seventeenPosLargeZero ^ p + (5 : ℝ) ^ p := by
    rw [posEnergy_eq_sum_charpoly_roots, roots_charpoly_seventeenGraphZero]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, nsmul_eq_mul, show ¬ (0 : ℝ) < -1 by norm_num, ↓reduceIte,
      show (0 : ℝ) < 5 by norm_num, not_lt_of_gt ha_neg, hord.1,
      show 0 < seventeenPosLargeZero by linarith]; ring
  have h1_sum : posEnergy seventeenGraphOne p =
      seventeenPosSmallOne ^ p + seventeenPosLargeOne ^ p + ((3 + 3 * Real.sqrt 5) / 2) ^ p := by
    rw [posEnergy_eq_sum_charpoly_roots, roots_charpoly_seventeenGraphOne]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, nsmul_eq_mul, show ¬ (0 : ℝ) < -1 by norm_num, ↓reduceIte,
      not_lt_of_gt hc_neg, not_lt_of_gt hb_neg, show 0 < (3 + 3 * Real.sqrt 5) / 2 by linarith,
      show 0 < seventeenPosSmallOne by linarith, show 0 < seventeenPosLargeOne by linarith]; ring
  rw [h1_sum, h0_sum]; ring

private lemma negEnergy_seventeenGraphZero_of_nat (m : ℕ) :
    negEnergy seventeenGraphZero (m : ℝ) = 13 + seventeenNegA ^ m := by
  classical
  have hord := seventeenPosEigenvalues_strict_ordering
  have ha_neg : -seventeenNegA < 0 := by linarith [seventeenNegA_bounds.1]
  rw [negEnergy_eq_sum_charpoly_roots, roots_charpoly_seventeenGraphZero]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, nsmul_eq_mul, show (-1 : ℝ) < 0 by norm_num, ha_neg,
    show ¬ (5 : ℝ) < 0 by norm_num, not_lt_of_gt hord.1,
    not_lt_of_gt (show 0 < seventeenPosLargeZero by linarith), ↓reduceIte, neg_neg,
    Real.rpow_natCast, one_pow, mul_one]; ring

private lemma negEnergy_seventeenGraphOne_of_nat (m : ℕ) :
    negEnergy seventeenGraphOne (m : ℝ) = 12 + seventeenNegB ^ m + seventeenNegC ^ m := by
  classical
  have hord := seventeenPosEigenvalues_strict_ordering
  have hb_neg : -seventeenNegB < 0 := by linarith [seventeenNegB_bounds.1]
  have hc_neg : -seventeenNegC < 0 := by
    simp only [seventeenNegC]; linarith [sqrt_five_bounds.1]
  rw [negEnergy_eq_sum_charpoly_roots, roots_charpoly_seventeenGraphOne]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, nsmul_eq_mul, show (-1 : ℝ) < 0 by norm_num, hb_neg, hc_neg,
    not_lt_of_gt (show 0 < (3 + 3 * Real.sqrt 5) / 2 by linarith),
    not_lt_of_gt (show 0 < seventeenPosSmallOne by linarith),
    not_lt_of_gt (show 0 < seventeenPosLargeOne by linarith),
    ↓reduceIte, neg_neg, Real.rpow_natCast, one_pow, mul_one]; ring

private lemma trace_adjMatrix_pow_eq_sum_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    ((G.adjMatrix ℝ) ^ m).trace =
      (((G.adjMatrix ℝ).charpoly.roots).map fun x : ℝ ↦ x ^ m).sum := by
  rw [SimpleGraph.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow,
    SimpleGraph.roots_charpoly_adjMatrix_real, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl

private lemma trace_adjMatrix_pow_seventeenGraphZero (m : ℕ)
    [DecidableRel seventeenGraphZero.Adj] :
    ((seventeenGraphZero.adjMatrix ℝ) ^ m).trace =
      13 * (-1 : ℝ) ^ m + 5 ^ m +
        ((-seventeenNegA) ^ m + seventeenPosSmallZero ^ m + seventeenPosLargeZero ^ m) := by
  rw [trace_adjMatrix_pow_eq_sum_charpoly_roots, roots_charpoly_seventeenGraphZero]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, nsmul_eq_mul]; ring

private lemma trace_adjMatrix_pow_seventeenGraphOne (m : ℕ)
    [DecidableRel seventeenGraphOne.Adj] :
    ((seventeenGraphOne.adjMatrix ℝ) ^ m).trace =
      12 * (-1 : ℝ) ^ m + ((-seventeenNegC) ^ m + ((3 + 3 * Real.sqrt 5) / 2) ^ m) +
        ((-seventeenNegB) ^ m + seventeenPosSmallOne ^ m + seventeenPosLargeOne ^ m) := by
  rw [trace_adjMatrix_pow_eq_sum_charpoly_roots, roots_charpoly_seventeenGraphOne]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, nsmul_eq_mul]; ring

private lemma oddQuadOne_power_sums :
    ((-seventeenNegC) ^ 2 + ((3 + 3 * Real.sqrt 5) / 2) ^ 2 = 27) ∧
      ((-seventeenNegC) ^ 3 + ((3 + 3 * Real.sqrt 5) / 2) ^ 3 = 108) ∧
      ((-seventeenNegC) ^ 4 + ((3 + 3 * Real.sqrt 5) / 2) ^ 4 = 567) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : (-seventeenNegC) + (3 + 3 * Real.sqrt 5) / 2 = 3 := by simp [seventeenNegC]; ring
  have hs2 : (-seventeenNegC) * ((3 + 3 * Real.sqrt 5) / 2) = -9 := by
    simp only [seventeenNegC]; linarith [h5]
  have h2 : (-seventeenNegC) ^ 2 + ((3 + 3 * Real.sqrt 5) / 2) ^ 2 = 27 := by
    nlinarith [hs1, hs2]
  have h3 : (-seventeenNegC) ^ 3 + ((3 + 3 * Real.sqrt 5) / 2) ^ 3 = 108 := by
    nlinarith [hs1, hs2, h2]
  have h4 : (-seventeenNegC) ^ 4 + ((3 + 3 * Real.sqrt 5) / 2) ^ 4 = 567 := by
    nlinarith [hs1, hs2, h2]
  exact ⟨h2, h3, h4⟩

/-- Second spectral moment difference (`main.tex`, Section 6):
`((seventeenGraphOne.adjMatrix ℝ) ^ 2).trace - ((seventeenGraphZero.adjMatrix ℝ) ^ 2).trace = 2`.
Also implies `seventeenGraphOne.edgeFinset.card = seventeenGraphZero.edgeFinset.card + 1`. -/
theorem trace_adjMatrix_sq_seventeenGraph_sub
    [DecidableRel seventeenGraphZero.Adj] [DecidableRel seventeenGraphOne.Adj] :
    ((seventeenGraphOne.adjMatrix ℝ) ^ 2).trace -
      ((seventeenGraphZero.adjMatrix ℝ) ^ 2).trace = 2 := by
  rw [trace_adjMatrix_pow_seventeenGraphOne, trace_adjMatrix_pow_seventeenGraphZero,
    seventeenCubicOne_spec_bundle.2.2.1, seventeenCubicZero_spec_bundle.2.1,
    oddQuadOne_power_sums.1]; norm_num

/-- Exact third-moment trace equality (`main.tex`, Section 6):
`((seventeenGraphOne.adjMatrix ℝ) ^ 3).trace = ((seventeenGraphZero.adjMatrix ℝ) ^ 3).trace`,
so adding `uv` creates no new triangles (`triangleCount`). -/
theorem trace_adjMatrix_cube_seventeenGraph_eq
    [DecidableRel seventeenGraphZero.Adj] [DecidableRel seventeenGraphOne.Adj] :
    ((seventeenGraphOne.adjMatrix ℝ) ^ 3).trace =
      ((seventeenGraphZero.adjMatrix ℝ) ^ 3).trace := by
  rw [trace_adjMatrix_pow_seventeenGraphOne, trace_adjMatrix_pow_seventeenGraphZero,
    seventeenCubicOne_spec_bundle.2.2.2.1, seventeenCubicZero_spec_bundle.2.2.1,
    oddQuadOne_power_sums.2.1]; norm_num

/-- Adding the edge `s(chainU, chainV)` to $G_0$ creates no new triangle
(`main.tex`, Section 6). -/
theorem triangleCount_seventeenGraphOne_eq
    [DecidableRel seventeenGraphZero.Adj] [DecidableRel seventeenGraphOne.Adj] :
    seventeenGraphOne.triangleCount = seventeenGraphZero.triangleCount := by
  have h1 := seventeenGraphOne.trace_adjMatrix_cube_eq_six_mul_triangleCount
  have h0 := seventeenGraphZero.trace_adjMatrix_cube_eq_six_mul_triangleCount
  have htr : ((seventeenGraphOne.adjMatrix ℝ) ^ 3).trace =
      ((seventeenGraphZero.adjMatrix ℝ) ^ 3).trace := trace_adjMatrix_cube_seventeenGraph_eq
  rw [h1, h0] at htr
  exact_mod_cast (by linarith : (seventeenGraphOne.triangleCount : ℝ) =
    (seventeenGraphZero.triangleCount : ℝ))

/-- Fourth spectral moment difference (`main.tex`, Section 6):
`((seventeenGraphOne.adjMatrix ℝ) ^ 4).trace -`
`((seventeenGraphZero.adjMatrix ℝ) ^ 4).trace = 42`. -/
theorem trace_adjMatrix_pow_four_seventeenGraph_sub
    [DecidableRel seventeenGraphZero.Adj] [DecidableRel seventeenGraphOne.Adj] :
    ((seventeenGraphOne.adjMatrix ℝ) ^ 4).trace -
      ((seventeenGraphZero.adjMatrix ℝ) ^ 4).trace = 42 := by
  rw [trace_adjMatrix_pow_seventeenGraphOne, trace_adjMatrix_pow_seventeenGraphZero,
    seventeenCubicOne_spec_bundle.2.2.2.2, seventeenCubicZero_spec_bundle.2.2.2,
    oddQuadOne_power_sums.2.2]; norm_num

/-- Exact value of $\Delta(2)$ (`main.tex`, eq. `\eqref{eq:delta2}`):
`posEnergy seventeenGraphOne 2 - posEnergy seventeenGraphZero 2 =`
`seventeenNegA ^ 2 - seventeenNegB ^ 2 + (9 * √5 - 21) / 2`. -/
theorem posEnergy_seventeenGraph_two_eq :
    posEnergy seventeenGraphOne 2 - posEnergy seventeenGraphZero 2 =
      seventeenNegA ^ 2 - seventeenNegB ^ 2 + (9 * Real.sqrt 5 - 21) / 2 := by
  classical
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 := posEnergy_two_add_negEnergy_two_eq_trace_sq seventeenGraphZero
  have h1 := posEnergy_two_add_negEnergy_two_eq_trace_sq seventeenGraphOne
  have hn0 : negEnergy seventeenGraphZero 2 = 13 + seventeenNegA ^ 2 := by
    simpa using negEnergy_seventeenGraphZero_of_nat 2
  have hn1 : negEnergy seventeenGraphOne 2 = 12 + seventeenNegB ^ 2 + seventeenNegC ^ 2 := by
    simpa using negEnergy_seventeenGraphOne_of_nat 2
  have hc2 : seventeenNegC ^ 2 = (27 - 9 * Real.sqrt 5) / 2 := by
    simp only [seventeenNegC]; linarith [h5]
  linarith [trace_adjMatrix_sq_seventeenGraph_sub]

/-- Rational sign certificate at $p = 2$ (`main.tex`, eq. `\eqref{eq:delta2cert}`):
`545801 / 10 ^ 6 < posEnergy seventeenGraphOne 2 - posEnergy seventeenGraphZero 2`. -/
theorem posEnergy_seventeenGraph_two_gt :
    (545801 : ℝ) / 10 ^ 6 < posEnergy seventeenGraphOne 2 - posEnergy seventeenGraphZero 2 := by
  rw [posEnergy_seventeenGraph_two_eq]
  obtain ⟨ha_lo, _⟩ := seventeenNegA_bounds; obtain ⟨hb_lo, hb_hi⟩ := seventeenNegB_bounds
  obtain ⟨hs5_lo, _⟩ := sqrt_five_bounds
  have ha2 : (753 / 200 : ℝ) ^ 2 < seventeenNegA ^ 2 := by nlinarith
  have hb2 : seventeenNegB ^ 2 < (454 / 125 : ℝ) ^ 2 := by nlinarith
  linarith

/-- Exact value of $\Delta(3)$ (`main.tex`, eq. `\eqref{eq:delta3}`):
`posEnergy seventeenGraphOne 3 - posEnergy seventeenGraphZero 3 =`
`-55 + 27 * √5 + seventeenNegB ^ 3 - seventeenNegA ^ 3`. -/
theorem posEnergy_seventeenGraph_three_eq :
    posEnergy seventeenGraphOne 3 - posEnergy seventeenGraphZero 3 =
      -55 + 27 * Real.sqrt 5 + seventeenNegB ^ 3 - seventeenNegA ^ 3 := by
  classical
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 := posEnergy_three_sub_negEnergy_three_eq_trace_cube seventeenGraphZero
  have h1 := posEnergy_three_sub_negEnergy_three_eq_trace_cube seventeenGraphOne
  have hn0 : negEnergy seventeenGraphZero 3 = 13 + seventeenNegA ^ 3 := by
    simpa using negEnergy_seventeenGraphZero_of_nat 3
  have hn1 : negEnergy seventeenGraphOne 3 = 12 + seventeenNegB ^ 3 + seventeenNegC ^ 3 := by
    simpa using negEnergy_seventeenGraphOne_of_nat 3
  have hc3 : seventeenNegC ^ 3 = -54 + 27 * Real.sqrt 5 := by
    simp only [seventeenNegC]
    rw [show (3 * (Real.sqrt 5 - 1) / 2) ^ 3 = (27 * (Real.sqrt 5 ^ 2 * Real.sqrt 5 -
      3 * Real.sqrt 5 ^ 2 + 3 * Real.sqrt 5 - 1)) / 8 by ring, h5]; ring
  linarith [trace_adjMatrix_cube_seventeenGraph_eq]

/-- Rational sign certificate at $p = 3$ (`main.tex`, eq. `\eqref{eq:delta3cert}`):
`posEnergy seventeenGraphOne 3 - posEnergy seventeenGraphZero 3 < -59470157 / 10 ^ 9`. -/
theorem posEnergy_seventeenGraph_three_lt :
    posEnergy seventeenGraphOne 3 - posEnergy seventeenGraphZero 3 <
      -(59470157 : ℝ) / 10 ^ 9 := by
  rw [posEnergy_seventeenGraph_three_eq]
  obtain ⟨ha_lo, _⟩ := seventeenNegA_bounds; obtain ⟨hb_lo, hb_hi⟩ := seventeenNegB_bounds
  obtain ⟨_, hs5_hi⟩ := sqrt_five_bounds
  have ha3 := pow_lt_pow_left₀ ha_lo (by norm_num) (by norm_num : 3 ≠ 0)
  have hb3 := pow_lt_pow_left₀ hb_hi (by linarith) (by norm_num : 3 ≠ 0)
  norm_num at ha3 hb3; linarith

/-- Exact value of $\Delta(4)$ (`main.tex`, eq. `\eqref{eq:delta4}`):
`posEnergy seventeenGraphOne 4 - posEnergy seventeenGraphZero 4 =`
`43 + seventeenNegA ^ 4 - seventeenNegB ^ 4 - seventeenNegC ^ 4`. -/
theorem posEnergy_seventeenGraph_four_eq :
    posEnergy seventeenGraphOne 4 - posEnergy seventeenGraphZero 4 =
      43 + seventeenNegA ^ 4 - seventeenNegB ^ 4 - seventeenNegC ^ 4 := by
  classical
  have h0 := posEnergy_four_add_negEnergy_four_eq_trace_pow_four seventeenGraphZero
  have h1 := posEnergy_four_add_negEnergy_four_eq_trace_pow_four seventeenGraphOne
  have hn0 : negEnergy seventeenGraphZero 4 = 13 + seventeenNegA ^ 4 := by
    simpa using negEnergy_seventeenGraphZero_of_nat 4
  have hn1 : negEnergy seventeenGraphOne 4 = 12 + seventeenNegB ^ 4 + seventeenNegC ^ 4 := by
    simpa using negEnergy_seventeenGraphOne_of_nat 4
  linarith [trace_adjMatrix_pow_four_seventeenGraph_sub]

/-- Rational sign certificate at $p = 4$ (`main.tex`, eq. `\eqref{eq:delta4cert}`):
`929118595792143 / 16000000000000 < posEnergy seventeenGraphOne 4 -`
`posEnergy seventeenGraphZero 4`. -/
theorem posEnergy_seventeenGraph_four_gt :
    (929118595792143 : ℝ) / 16000000000000 <
      posEnergy seventeenGraphOne 4 - posEnergy seventeenGraphZero 4 := by
  rw [posEnergy_seventeenGraph_four_eq]
  obtain ⟨ha_lo, _⟩ := seventeenNegA_bounds; obtain ⟨hb_lo, hb_hi⟩ := seventeenNegB_bounds
  obtain ⟨hs5_lo, hs5_hi⟩ := sqrt_five_bounds
  have hc_pos : 0 ≤ seventeenNegC := by simp only [seventeenNegC]; linarith
  have hc_hi : seventeenNegC < 3 * (2237 / 1000 - 1) / 2 := by simp only [seventeenNegC]; linarith
  have ha4 := pow_lt_pow_left₀ ha_lo (by norm_num) (by norm_num : 4 ≠ 0)
  have hb4 := pow_lt_pow_left₀ hb_hi (by linarith) (by norm_num : 4 ≠ 0)
  have hc4 := pow_lt_pow_left₀ hc_hi hc_pos (by norm_num : 4 ≠ 0)
  norm_num at ha4 hb4 hc4; linarith

end SeventeenSpectrum

/-! ### 4. Complete Failure Interval Characterization (`thm:fullinterval`) -/

section FullInterval

private noncomputable def seventeenDiff (p : ℝ) : ℝ :=
  posEnergy seventeenGraphOne p - posEnergy seventeenGraphZero p

private lemma seventeenDiff_eq_rpow_sum (p : ℝ) :
    seventeenDiff p =
      ∑ i : Fin 6,
        (![(-1 : ℝ), 1, 1, -1, -1, 1] i) *
          (![seventeenPosSmallZero, seventeenPosSmallOne, (3 + 3 * Real.sqrt 5) / 2,
              5, seventeenPosLargeZero, seventeenPosLargeOne] i) ^ p := by
  rw [seventeenDiff, posEnergy_seventeenGraphOne_sub_seventeenGraphZero, Fin.sum_univ_six]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma continuous_seventeenDiff : Continuous seventeenDiff := by
  have hord := seventeenPosEigenvalues_strict_ordering
  change Continuous fun p ↦ posEnergy seventeenGraphOne p - posEnergy seventeenGraphZero p
  simp_rw [posEnergy_seventeenGraphOne_sub_seventeenGraphZero]
  exact (((((Real.continuous_const_rpow hord.1.ne').neg.add
    (Real.continuous_const_rpow (by linarith))).add
    (Real.continuous_const_rpow (by linarith))).sub
    (Real.continuous_const_rpow (by norm_num))).sub
    (Real.continuous_const_rpow (by linarith))).add
    (Real.continuous_const_rpow (by linarith))

private lemma seventeenDiff_zero : seventeenDiff 0 = 0 := by
  rw [seventeenDiff, posEnergy_seventeenGraphOne_sub_seventeenGraphZero]
  norm_num [Real.rpow_zero]

private lemma seventeenDiff_atMostThreeZeros :
    ∀ S : Finset ℝ, (∀ s ∈ S, seventeenDiff s = 0) → S.card ≤ 3 := by
  intro S hS
  have hord := seventeenPosEigenvalues_strict_ordering
  let c : Fin 6 → ℝ := ![-1, 1, 1, -1, -1, 1]
  let a : Fin 6 → ℝ :=
    ![seventeenPosSmallZero, seventeenPosSmallOne, (3 + 3 * Real.sqrt 5) / 2,
      5, seventeenPosLargeZero, seventeenPosLargeOne]
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> dsimp [a] <;> linarith
  have ha_mono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [a] <;> linarith
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ by fin_cases i <;> dsimp [c] <;> norm_num
  have hbound := card_zeros_rpow_sum_le_signVariations (r := 6) (by omega) ha_pos ha_mono hc_ne
    (S := S) fun s hs ↦ by rw [← seventeenDiff_eq_rpow_sum]; exact hS s hs
  have hsv : (List.ofFn c).signVariations = 3 := by
    have hlist : List.ofFn c = [(-1 : ℝ), 1, 1, -1, -1, 1] := rfl
    rw [hlist,
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton,
      sign_neg (by norm_num : (-1 : ℝ) < 0), sign_pos (by norm_num : (0 : ℝ) < 1)]
    norm_num
  omega

private lemma exists_alpha_beta_seventeenDiff :
    ∃ α ∈ Set.Ioo (2 : ℝ) 3, ∃ β ∈ Set.Ioo (3 : ℝ) 4,
      seventeenDiff α = 0 ∧ seventeenDiff β = 0 := by
  have h2 : 0 < seventeenDiff 2 := by
    have := posEnergy_seventeenGraph_two_gt
    change (545801 : ℝ) / 10 ^ 6 < seventeenDiff 2 at this; linarith
  have h3 : seventeenDiff 3 < 0 := by
    have := posEnergy_seventeenGraph_three_lt
    change seventeenDiff 3 < -(59470157 : ℝ) / 10 ^ 9 at this; linarith
  have h4 : 0 < seventeenDiff 4 := by
    have := posEnergy_seventeenGraph_four_gt
    change (929118595792143 : ℝ) / 16000000000000 < seventeenDiff 4 at this; linarith
  obtain ⟨α, hα, hα0⟩ := exists_root_Ioo_of_continuousOn continuous_seventeenDiff
    (by norm_num : (2 : ℝ) < 3) (Or.inr ⟨h3, h2⟩)
  obtain ⟨β, hβ, hβ0⟩ := exists_root_Ioo_of_continuousOn continuous_seventeenDiff
    (by norm_num : (3 : ℝ) < 4) (Or.inl ⟨h3, h4⟩)
  exact ⟨α, hα, β, hβ, hα0, hβ0⟩

/-- The lower failure threshold $\alpha \in (2, 3)$ for the $17$-vertex pair $(G_0, G_1)$. -/
noncomputable def seventeenFailureAlpha : ℝ :=
  Classical.choose exists_alpha_beta_seventeenDiff

/-- The upper failure threshold $\beta \in (3, 4)$ for the $17$-vertex pair $(G_0, G_1)$. -/
noncomputable def seventeenFailureBeta : ℝ :=
  Classical.choose (Classical.choose_spec exists_alpha_beta_seventeenDiff).2

/-- Threshold bounds and zero equations for `seventeenFailureAlpha` and
`seventeenFailureBeta`. -/
theorem seventeenFailureAlpha_beta_spec :
    seventeenFailureAlpha ∈ Set.Ioo (2 : ℝ) 3 ∧
      seventeenFailureBeta ∈ Set.Ioo (3 : ℝ) 4 ∧
      posEnergy seventeenGraphOne seventeenFailureAlpha =
        posEnergy seventeenGraphZero seventeenFailureAlpha ∧
      posEnergy seventeenGraphOne seventeenFailureBeta =
        posEnergy seventeenGraphZero seventeenFailureBeta := by
  have hα := (Classical.choose_spec exists_alpha_beta_seventeenDiff).1
  have hβ := (Classical.choose_spec (Classical.choose_spec exists_alpha_beta_seventeenDiff).2).1
  have heq := (Classical.choose_spec (Classical.choose_spec exists_alpha_beta_seventeenDiff).2).2
  exact ⟨hα, hβ, sub_eq_zero.mp heq.1, sub_eq_zero.mp heq.2⟩

private lemma seventeenDiff_eq_zero_iff (s : ℝ) :
    seventeenDiff s = 0 ↔ s = 0 ∨ s = seventeenFailureAlpha ∨ s = seventeenFailureBeta := by
  have hspec := seventeenFailureAlpha_beta_spec
  have hα0 : seventeenDiff seventeenFailureAlpha = 0 := sub_eq_zero.mpr hspec.2.2.1
  have hβ0 : seventeenDiff seventeenFailureBeta = 0 := sub_eq_zero.mpr hspec.2.2.2
  constructor
  · intro hs
    by_contra hnot; push Not at hnot
    let S : Finset ℝ := {0, seventeenFailureAlpha, seventeenFailureBeta, s}
    have hcard : S.card = 4 := by
      simp [S, Finset.card_insert_of_notMem, hnot.1.symm, hnot.2.1.symm, hnot.2.2.symm,
        show (0 : ℝ) ≠ seventeenFailureAlpha by linarith [hspec.1.1],
        show (0 : ℝ) ≠ seventeenFailureBeta by linarith [hspec.2.1.1],
        show seventeenFailureAlpha ≠ seventeenFailureBeta by linarith [hspec.1.2, hspec.2.1.1]]
    have hle := seventeenDiff_atMostThreeZeros S fun x hx ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> first | exact seventeenDiff_zero | assumption
    omega
  · rintro (rfl | rfl | rfl) <;> first | exact seventeenDiff_zero | assumption

/-- Uniqueness of `seventeenFailureAlpha` in `(2, 3)`. -/
theorem existsUnique_seventeenFailureAlpha :
    ∃! α : ℝ, α ∈ Set.Ioo (2 : ℝ) 3 ∧
      posEnergy seventeenGraphOne α = posEnergy seventeenGraphZero α := by
  refine ⟨seventeenFailureAlpha, ⟨seventeenFailureAlpha_beta_spec.1,
    seventeenFailureAlpha_beta_spec.2.2.1⟩, ?_⟩
  rintro x ⟨hxIoo, hxeq⟩
  rcases (seventeenDiff_eq_zero_iff x).mp (sub_eq_zero.mpr hxeq) with rfl | rfl | rfl
  · linarith [hxIoo.1]
  · rfl
  · linarith [hxIoo.2, seventeenFailureAlpha_beta_spec.2.1.1]

/-- Uniqueness of `seventeenFailureBeta` in `(3, 4)`. -/
theorem existsUnique_seventeenFailureBeta :
    ∃! β : ℝ, β ∈ Set.Ioo (3 : ℝ) 4 ∧
      posEnergy seventeenGraphOne β = posEnergy seventeenGraphZero β := by
  refine ⟨seventeenFailureBeta, ⟨seventeenFailureAlpha_beta_spec.2.1,
    seventeenFailureAlpha_beta_spec.2.2.2⟩, ?_⟩
  rintro x ⟨hxIoo, hxeq⟩
  rcases (seventeenDiff_eq_zero_iff x).mp (sub_eq_zero.mpr hxeq) with rfl | rfl | rfl
  · linarith [hxIoo.1]
  · linarith [hxIoo.1, seventeenFailureAlpha_beta_spec.1.2]
  · rfl

private lemma seventeenDiff_same_sign_of_no_zero {a b : ℝ}
    (hno : ∀ r ∈ Set.uIcc a b, r ≠ 0 ∧ r ≠ seventeenFailureAlpha ∧ r ≠ seventeenFailureBeta)
    (ha_ne : seventeenDiff a ≠ 0) (hb : 0 < seventeenDiff b) : 0 < seventeenDiff a := by
  by_contra hle; push Not at hle
  obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_uIcc continuous_seventeenDiff.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨(lt_of_le_of_ne hle ha_ne).le, hb.le⟩))
  rw [seventeenDiff_eq_zero_iff] at hr0
  have hru := hno r hr_mem
  rcases hr0 with rfl | rfl | rfl <;> [exact hru.1 rfl; exact hru.2.1 rfl; exact hru.2.2 rfl]

private lemma seventeenDiff_neg_of_Ioo {p : ℝ} (hα : seventeenFailureAlpha < p)
    (hβ : p < seventeenFailureBeta) : seventeenDiff p < 0 := by
  by_contra hge; push Not at hge
  have hspec := seventeenFailureAlpha_beta_spec
  have hne : seventeenDiff p ≠ 0 := by
    rw [ne_eq, seventeenDiff_eq_zero_iff]
    rintro (rfl | rfl | rfl) <;> linarith [hspec.1.1]
  have h3 : seventeenDiff 3 < 0 := by
    have := posEnergy_seventeenGraph_three_lt
    change seventeenDiff 3 < -(59470157 : ℝ) / 10 ^ 9 at this; linarith
  obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_uIcc continuous_seventeenDiff.continuousOn
    (Set.mem_uIcc.mpr (Or.inr ⟨h3.le, (lt_of_le_of_ne hge hne.symm).le⟩))
  rw [seventeenDiff_eq_zero_iff] at hr0
  rcases Set.mem_uIcc.mp hr_mem with ⟨hrp, hr3⟩ | ⟨hr3, hrp⟩ <;>
    rcases hr0 with rfl | rfl | rfl <;> linarith [hspec.1.1, hspec.1.2, hspec.2.1.1]

/-- Direct full failure interval characterization on `p ≥ 1` (`main.tex`, Theorem 2):
`posEnergy seventeenGraphOne p < posEnergy seventeenGraphZero p` if and only if
`seventeenFailureAlpha < p ∧ p < seventeenFailureBeta`. -/
theorem posEnergy_seventeenGraphOne_lt_iff {p : ℝ} (hp : 1 ≤ p) :
    posEnergy seventeenGraphOne p < posEnergy seventeenGraphZero p ↔
      seventeenFailureAlpha < p ∧ p < seventeenFailureBeta := by
  have hspec := seventeenFailureAlpha_beta_spec
  rw [← sub_lt_zero]
  change seventeenDiff p < 0 ↔ seventeenFailureAlpha < p ∧ p < seventeenFailureBeta
  refine ⟨fun hlt ↦ ?_, fun ⟨hα, hβ⟩ ↦ seventeenDiff_neg_of_Ioo hα hβ⟩
  by_contra hnot; push Not at hnot
  have h2 : 0 < seventeenDiff 2 := by
    have := posEnergy_seventeenGraph_two_gt
    change (545801 : ℝ) / 10 ^ 6 < seventeenDiff 2 at this; linarith
  have h4 : 0 < seventeenDiff 4 := by
    have := posEnergy_seventeenGraph_four_gt
    change (929118595792143 : ℝ) / 16000000000000 < seventeenDiff 4 at this; linarith
  rcases le_or_gt p seventeenFailureAlpha with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt_α
    · exact absurd (sub_eq_zero.mpr hspec.2.2.1 : seventeenDiff seventeenFailureAlpha = 0) hlt.ne
    · have hpos := seventeenDiff_same_sign_of_no_zero (a := p) (b := 2) (fun r hr ↦ by
        rcases Set.mem_uIcc.mp hr with ⟨hrp, hr2⟩ | ⟨hr2, hrp⟩ <;>
          refine ⟨by linarith, by linarith [hspec.1.1],
            by linarith [hspec.1.2, hspec.2.1.1]⟩) hlt.ne h2
      linarith
  · have hle_β : seventeenFailureBeta ≤ p := hnot hgt
    rcases eq_or_lt_of_le hle_β with rfl | hlt_β
    · exact absurd (sub_eq_zero.mpr hspec.2.2.2 : seventeenDiff seventeenFailureBeta = 0) hlt.ne
    · have hpos := seventeenDiff_same_sign_of_no_zero (a := p) (b := 4) (fun r hr ↦ by
        rcases Set.mem_uIcc.mp hr with ⟨hrp, hr4⟩ | ⟨hr4, hrp⟩ <;>
          refine ⟨by linarith [hspec.2.1.1], by linarith [hspec.1.2, hspec.2.1.1],
            by linarith [hspec.2.1.2]⟩) hlt.ne h4
      linarith

/-- **Theorem 2 (`thm:fullinterval`)**: for the $17$-vertex pair $(G_0, G_1)$ there exist unique
numbers `α ∈ (2, 3)` and `β ∈ (3, 4)` such that for every `p ≥ 1`,
`posEnergy seventeenGraphOne p < posEnergy seventeenGraphZero p ↔ α < p ∧ p < β`. -/
theorem existsUnique_seventeenGraph_failure_interval :
    ∃! ab : ℝ × ℝ, ab.1 ∈ Set.Ioo 2 3 ∧ ab.2 ∈ Set.Ioo 3 4 ∧
      ∀ p : ℝ, 1 ≤ p →
        (posEnergy seventeenGraphOne p < posEnergy seventeenGraphZero p ↔
          ab.1 < p ∧ p < ab.2) := by
  refine ⟨(seventeenFailureAlpha, seventeenFailureBeta),
    ⟨seventeenFailureAlpha_beta_spec.1, seventeenFailureAlpha_beta_spec.2.1,
      fun p hp ↦ posEnergy_seventeenGraphOne_lt_iff hp⟩, ?_⟩
  rintro ⟨α, β⟩ ⟨⟨hα2, hα3⟩, ⟨hβ3, hβ4⟩, hiff⟩
  have hneg : ∀ p : ℝ, α < p → p < β → seventeenDiff p < 0 := fun p hpα hpβ ↦
    sub_lt_zero.mpr ((hiff p (by linarith)).mpr ⟨hpα, hpβ⟩)
  have hnonneg : ∀ p : ℝ, 1 ≤ p → (p < α ∨ β < p) → 0 ≤ seventeenDiff p := fun p hp hnot ↦ by
    rw [seventeenDiff, sub_nonneg, ← not_lt]
    intro hlt; have := (hiff p hp).mp hlt; rcases hnot with h | h <;> linarith
  have hα_eq : posEnergy seventeenGraphOne α = posEnergy seventeenGraphZero α := by
    refine sub_eq_zero.mp (le_antisymm ?_ ?_)
    · exact neg_nonneg.mp (ge_of_tendsto continuous_seventeenDiff.neg.continuousWithinAt
        (Filter.Eventually.mono (Ioo_mem_nhdsGT (by linarith : α < β)) fun p hp ↦
          neg_nonneg.mpr (hneg p hp.1 hp.2).le))
    · exact ge_of_tendsto continuous_seventeenDiff.continuousWithinAt
        (Filter.Eventually.mono (Ioo_mem_nhdsLT (by linarith : (1 : ℝ) < α)) fun p hp ↦
          hnonneg p hp.1.le (Or.inl hp.2))
  have hβ_eq : posEnergy seventeenGraphOne β = posEnergy seventeenGraphZero β := by
    refine sub_eq_zero.mp (le_antisymm ?_ ?_)
    · exact neg_nonneg.mp (ge_of_tendsto continuous_seventeenDiff.neg.continuousWithinAt
        (Filter.Eventually.mono (Ioo_mem_nhdsLT (by linarith : α < β)) fun p hp ↦
          neg_nonneg.mpr (hneg p hp.1 hp.2).le))
    · exact ge_of_tendsto continuous_seventeenDiff.continuousWithinAt
        (Filter.Eventually.mono (Ioo_mem_nhdsGT (by linarith : β < β + 1)) fun p hp ↦
          hnonneg p (by linarith [hp.1]) (Or.inr hp.1))
  have hα_uniq := existsUnique_seventeenFailureAlpha.unique ⟨⟨hα2, hα3⟩, hα_eq⟩
    ⟨seventeenFailureAlpha_beta_spec.1, seventeenFailureAlpha_beta_spec.2.2.1⟩
  have hβ_uniq := existsUnique_seventeenFailureBeta.unique ⟨⟨hβ3, hβ4⟩, hβ_eq⟩
    ⟨seventeenFailureAlpha_beta_spec.2.1, seventeenFailureAlpha_beta_spec.2.2.2⟩
  ext <;> [exact hα_uniq; exact hβ_uniq]

end FullInterval

end Papers.arxiv_2609_13476
