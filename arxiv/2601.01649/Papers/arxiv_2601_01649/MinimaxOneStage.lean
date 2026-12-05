module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2601_01649.MinimaxDefs
public import Papers.arxiv_2601_01649.MinimaxSplit
public import Papers.arxiv_2601_01649.MinimaxVariance
public import Papers.arxiv_2601_01649.ProbabilityTools
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OSFM Client Drift, Lemmas 2 & 4, and One-Stage Convergence (Lemma 3 / Lemma 5)

This module proves the client drift bounds (`main.tex:1628-1635`), the pointwise virtual-sequence
epoch bounds for `A₁` and `A₂` (Lemmas `lem:A1_codaplus` / `lem:B1_v` and `lem:B2_alpha`,
`main.tex:873-890, 1453-1610`), and the one-stage convergence lemma (`lem:one_stage_codaplus`,
`main.tex:891-900, 1613-1670`) in both general (`1 ≤ M ≤ G₀` with exact finite-population term)
and full-group (`M = G₀`) forms, plus the expected stage duality gap inequality used in Theorem 1
(`thm:coda_plus`).
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

section DriftAndPointwiseEpochs

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Exact primal displacement of the group prefix `osfmGroupPrefix` after `r ≤ K` groups. -/
theorem osfmGroupPrefix_fst_sub {P : FederatedMinimaxObj V Z} (center : V) (γ η : ℝ) {I : ℕ}
    (hM1 : 1 ≤ P.M) (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) (r : ℕ)
    (hr : r ≤ P.K) :
    (P.osfmGroupPrefix center γ η ω v₀ α₀ r).1 - v₀ =
      -(η * (P.M : ℝ)⁻¹) • ∑ k : Fin P.K, if k.1 < r then
        ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
          let st := P.osfmLocalIter center γ η k m (ω.2 k m) grp.1 grp.2 t.1
          P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0 := by
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  induction r with
  | zero =>
    rw [P.osfmGroupPrefix_zero]
    simp only [sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, smul_zero]
  | succ q ih =>
    have hqK : q < P.K := Nat.lt_of_succ_le hr
    have ihq := ih hqK.le
    let kq : Fin P.K := ⟨q, hqK⟩
    let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ q
    have hround : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).1 - grp.1 =
        -(η * (P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
          let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
          P.stageSampleGradV center γ kq m st.1 st.2 (ω.2 kq m t) := by
      have hdef : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).1 =
          ((P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 kq).1,
            (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).1 := by
        rw [P.osfmGroupPrefix_succ_of_lt center γ η ω v₀ α₀ hqK]
      rw [hdef]
      have hsub_avg : ((P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 kq).1,
            (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).1 - grp.1 =
          ((P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 kq).1,
            ((P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).1 - grp.1) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, (ω.1 kq).2,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
      rw [hsub_avg]
      have hloc : ∀ m ∈ (ω.1 kq).1,
          (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).1 - grp.1 =
          -(η • ∑ t : Fin I,
            let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
            P.stageSampleGradV center γ kq m st.1 st.2 (ω.2 kq m t)) := fun m _ => by
        simpa only [Fin.is_lt, ↓reduceIte] using
          P.osfmLocalIter_fst_sub center γ η kq m (ω.2 kq m) grp.1 grp.2 I le_rfl
      rw [Finset.sum_congr rfl hloc, Finset.sum_neg_distrib, ← Finset.smul_sum, smul_neg,
        smul_smul, neg_smul, mul_comm]
    have hsum : (∑ k : Fin P.K, if k.1 < q + 1 then
          ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
            let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
            let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
            P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0) =
        (∑ k : Fin P.K, if k.1 < q then
          ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
            let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
            let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
            P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0) +
        ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
          let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
          P.stageSampleGradV center γ kq m st.1 st.2 (ω.2 kq m t) := by
      have hterm : ∀ k : Fin P.K,
          (if k.1 < q + 1 then
            ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
              let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
              let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
              P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0) =
          (if k.1 < q then
            ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
              let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
              let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
              P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0) +
          (if k = kq then
            ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
              let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
              P.stageSampleGradV center γ kq m st.1 st.2 (ω.2 kq m t) else 0) := fun k => by
        by_cases hk : k.1 < q
        · have hk1 : k.1 < q + 1 := Nat.lt_succ_of_lt hk
          have hkne : k ≠ kq := fun h => by subst h; exact Nat.lt_irrefl q hk
          simp only [hk, hk1, hkne, ↓reduceIte, add_zero]
        · by_cases hkeq : k = kq
          · subst hkeq
            simp only [kq, grp, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
          · have hkne_val : k.1 ≠ q := fun h => hkeq (Fin.ext h)
            have hk1 : ¬ k.1 < q + 1 := by omega
            simp only [hk, hk1, hkeq, ↓reduceIte, add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have htel : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).1 - v₀ =
        ((P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).1 - grp.1) + (grp.1 - v₀) := by abel
    rw [htel, hround, ihq, hsum, smul_add, add_comm]

/-- Exact dual displacement of the group prefix `osfmGroupPrefix` after `r ≤ K` groups. -/
theorem osfmGroupPrefix_snd_sub {P : FederatedMinimaxObj V Z} (center : V) (γ η : ℝ) {I : ℕ}
    (hM1 : 1 ≤ P.M) (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) (r : ℕ)
    (hr : r ≤ P.K) :
    (P.osfmGroupPrefix center γ η ω v₀ α₀ r).2 - α₀ =
      (η * (P.M : ℝ)⁻¹) * ∑ k : Fin P.K, if k.1 < r then
        ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
          let st := P.osfmLocalIter center γ η k m (ω.2 k m) grp.1 grp.2 t.1
          P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0 := by
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  induction r with
  | zero =>
    rw [P.osfmGroupPrefix_zero]
    simp only [sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  | succ q ih =>
    have hqK : q < P.K := Nat.lt_of_succ_le hr
    have ihq := ih hqK.le
    let kq : Fin P.K := ⟨q, hqK⟩
    let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ q
    have hround : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).2 - grp.2 =
        (η * (P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
          let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
          P.stageSampleGradAlpha center γ kq m st.1 st.2 (ω.2 kq m t) := by
      have hdef : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).2 =
          ((P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 kq).1,
            (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).2 := by
        rw [P.osfmGroupPrefix_succ_of_lt center γ η ω v₀ α₀ hqK]
      rw [hdef]
      have hsub_avg : ((P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 kq).1,
            (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).2 - grp.2 =
          ((P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 kq).1,
            ((P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).2 - grp.2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, (ω.1 kq).2, nsmul_eq_mul, mul_sub]
        have h1 : (P.M : ℝ)⁻¹ * ((P.M : ℝ) * grp.2) = grp.2 := by field_simp [hMpos.ne']
        rw [h1]
      rw [hsub_avg]
      have hloc : ∀ m ∈ (ω.1 kq).1,
          (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).2 - grp.2 =
          η * ∑ t : Fin I,
            let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
            P.stageSampleGradAlpha center γ kq m st.1 st.2 (ω.2 kq m t) := fun m _ => by
        simpa only [Fin.is_lt, ↓reduceIte] using
          P.osfmLocalIter_snd_sub center γ η kq m (ω.2 kq m) grp.1 grp.2 I le_rfl
      rw [Finset.sum_congr rfl hloc, ← Finset.mul_sum]
      ring
    have hsum : (∑ k : Fin P.K, if k.1 < q + 1 then
          ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
            let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
            let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
            P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0) =
        (∑ k : Fin P.K, if k.1 < q then
          ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
            let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
            let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
            P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0) +
        ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
          let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
          P.stageSampleGradAlpha center γ kq m st.1 st.2 (ω.2 kq m t) := by
      have hterm : ∀ k : Fin P.K,
          (if k.1 < q + 1 then
            ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
              let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
              let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
              P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0) =
          (if k.1 < q then
            ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
              let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
              let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
              P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0) +
          (if k = kq then
            ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
              let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
              P.stageSampleGradAlpha center γ kq m st.1 st.2 (ω.2 kq m t) else 0) := fun k => by
        by_cases hk : k.1 < q
        · have hk1 : k.1 < q + 1 := Nat.lt_succ_of_lt hk
          have hkne : k ≠ kq := fun h => by subst h; exact Nat.lt_irrefl q hk
          simp only [hk, hk1, hkne, ↓reduceIte, add_zero]
        · by_cases hkeq : k = kq
          · subst hkeq
            simp only [kq, grp, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
          · have hkne_val : k.1 ≠ q := fun h => hkeq (Fin.ext h)
            have hk1 : ¬ k.1 < q + 1 := by omega
            simp only [hk, hk1, hkeq, ↓reduceIte, add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, mul_add]
    linarith

/-- Pointwise client drift bound inside an OSFM epoch (`eq:divergence`, `main.tex:1628-1635`):
`‖st.1 - ep.1‖² + (st.2 - ep.2)² ≤ 2 η² K² I² G²`. -/
theorem osfm_client_drift_sq_le {P : FederatedMinimaxObj V Z} (center : V) (γ η G : ℝ)
    {E I : ℕ} (hM1 : 1 ≤ P.M) (hη : 0 ≤ η) (v₀ : V) (α₀ : ℝ)
    (hG : OsfmStageGradBound P center γ η E I G v₀ α₀)
    (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (e : Fin E) (k : Fin P.K)
    (m : Fin P.G₀) (hm : m ∈ ((ω e).1 k).1) (t : Fin I) :
    let ep := P.osfmEpochIter center γ η ω v₀ α₀ e.1
    let st := P.osfmClientIterate center γ η ω v₀ α₀ e k m t
    ‖st.1 - ep.1‖ ^ 2 + (st.2 - ep.2) ^ 2 ≤
      2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 := by
  intro ep st
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hGnn : 0 ≤ G := hG.hG_nonneg
  let grp := P.osfmGroupPrefix center γ η (ω e) ep.1 ep.2 k.1
  have hgv : ∀ (j : Fin P.K) (m' : Fin P.G₀), m' ∈ ((ω e).1 j).1 → ∀ (s : Fin I),
      ‖P.stageSampleGradV center γ j m'
        (P.osfmClientIterate center γ η ω v₀ α₀ e j m' s).1
        (P.osfmClientIterate center γ η ω v₀ α₀ e j m' s).2 ((ω e).2 j m' s)‖ ≤ G :=
    fun j m' hm' s => by
      have hsq := hG.bound_v ω e j m' hm' s
      have h := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hGnn] at h
      exact h
  have hgα : ∀ (j : Fin P.K) (m' : Fin P.G₀), m' ∈ ((ω e).1 j).1 → ∀ (s : Fin I),
      |P.stageSampleGradAlpha center γ j m'
        (P.osfmClientIterate center γ η ω v₀ α₀ e j m' s).1
        (P.osfmClientIterate center γ η ω v₀ α₀ e j m' s).2 ((ω e).2 j m' s)| ≤ G :=
    fun j m' hm' s => by
      have hsq := hG.bound_alpha ω e j m' hm' s
      have h := sq_le_sq.mp hsq
      rw [abs_of_nonneg hGnn] at h
      exact h
  have hcard_lt : ∀ (n r : ℕ), r ≤ n →
      ((Finset.univ.filter (fun j : Fin n => j.1 < r)).card : ℝ) = (r : ℝ) := fun n r hr => by
    have hcard : (Finset.univ.filter (fun j : Fin n => j.1 < r)).card = r := by
      have hbij : (Finset.univ.filter (fun j : Fin n => j.1 < r)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa only [Fin.mk.injEq] using h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  have hidx : (k.1 : ℝ) * (I : ℝ) + (t.1 : ℝ) ≤ (P.K : ℝ) * (I : ℝ) := by
    have hnat : k.1 * I + t.1 ≤ P.K * I := by
      calc k.1 * I + t.1 ≤ k.1 * I + I := Nat.add_le_add_left t.2.le _
        _ = (k.1 + 1) * I := by ring
        _ ≤ P.K * I := Nat.mul_le_mul_right I k.2
    exact_mod_cast hnat
  have hdrift_v : ‖st.1 - ep.1‖ ≤ η * (P.K : ℝ) * (I : ℝ) * G := by
    have h1 : ‖grp.1 - ep.1‖ ≤ η * (k.1 : ℝ) * (I : ℝ) * G := by
      rw [osfmGroupPrefix_fst_sub center γ η hM1 (ω e) ep.1 ep.2 k.1 k.2.le, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hη (inv_nonneg.mpr hMpos.le))]
      calc η * (P.M : ℝ)⁻¹ * ‖∑ j : Fin P.K, if j.1 < k.1 then
              ∑ m' ∈ ((ω e).1 j).1, ∑ s : Fin I,
                let g := P.osfmGroupPrefix center γ η (ω e) ep.1 ep.2 j.1
                let u := P.osfmLocalIter center γ η j m' ((ω e).2 j m') g.1 g.2 s.1
                P.stageSampleGradV center γ j m' u.1 u.2 ((ω e).2 j m' s) else 0‖
          ≤ η * (P.M : ℝ)⁻¹ * ∑ j : Fin P.K, if j.1 < k.1 then
              ∑ _m' ∈ ((ω e).1 j).1, ∑ _s : Fin I, G else 0 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
            by_cases hj : j.1 < k.1
            · simp only [hj, ↓reduceIte]
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m' hm' => ?_)
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
              have hceq := P.osfmClientIterate_eq center γ η ω v₀ α₀ e j m' s
              rw [← hceq]
              exact hgv j m' hm' s
            · simp only [hj, ↓reduceIte, norm_zero, le_refl]
        _ = η * (k.1 : ℝ) * (I : ℝ) * G := by
            have hinner : ∀ j : Fin P.K,
                (if j.1 < k.1 then ∑ _m' ∈ ((ω e).1 j).1, ∑ _s : Fin I, G else 0) =
                if j.1 < k.1 then (P.M : ℝ) * (I : ℝ) * G else 0 := fun j => by
              by_cases hj : j.1 < k.1
              · simp only [hj, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  ((ω e).1 j).2, nsmul_eq_mul, mul_assoc]
              · simp only [hj, ↓reduceIte]
            simp_rw [hinner]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt P.K k.1 k.2.le]
            field_simp [hMpos.ne']
    have h2 : ‖st.1 - grp.1‖ ≤ η * (t.1 : ℝ) * G := by
      have hst : st = P.osfmLocalIter center γ η k m ((ω e).2 k m) grp.1 grp.2 t.1 :=
        P.osfmClientIterate_eq center γ η ω v₀ α₀ e k m t
      rw [hst, P.osfmLocalIter_fst_sub center γ η k m ((ω e).2 k m) grp.1 grp.2 t.1 t.2.le,
        norm_neg, norm_smul, Real.norm_of_nonneg hη]
      calc η * ‖∑ s : Fin I, if s.1 < t.1 then
              let u := P.osfmLocalIter center γ η k m ((ω e).2 k m) grp.1 grp.2 s.1
              P.stageSampleGradV center γ k m u.1 u.2 ((ω e).2 k m s) else 0‖
          ≤ η * ∑ s : Fin I, if s.1 < t.1 then G else 0 := by
            refine mul_le_mul_of_nonneg_left ?_ hη
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
            by_cases hs : s.1 < t.1
            · simp only [hs, ↓reduceIte]
              have hceq := P.osfmClientIterate_eq center γ η ω v₀ α₀ e k m s
              rw [← hceq]
              exact hgv k m hm s
            · simp only [hs, ↓reduceIte, norm_zero, le_refl]
        _ = η * (t.1 : ℝ) * G := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt I t.1 t.2.le]
            ring
    have htri : ‖st.1 - ep.1‖ ≤ ‖st.1 - grp.1‖ + ‖grp.1 - ep.1‖ := by
      have heq : st.1 - ep.1 = (st.1 - grp.1) + (grp.1 - ep.1) := by abel
      rw [heq]; exact norm_add_le _ _
    have hcomb : η * (t.1 : ℝ) * G + η * (k.1 : ℝ) * (I : ℝ) * G ≤
        η * (P.K : ℝ) * (I : ℝ) * G := by
      have : η * G * ((k.1 : ℝ) * (I : ℝ) + (t.1 : ℝ)) ≤ η * G * ((P.K : ℝ) * (I : ℝ)) :=
        mul_le_mul_of_nonneg_left hidx (mul_nonneg hη hGnn)
      linarith
    linarith
  have hdrift_α : |st.2 - ep.2| ≤ η * (P.K : ℝ) * (I : ℝ) * G := by
    have h1 : |grp.2 - ep.2| ≤ η * (k.1 : ℝ) * (I : ℝ) * G := by
      rw [osfmGroupPrefix_snd_sub center γ η hM1 (ω e) ep.1 ep.2 k.1 k.2.le, abs_mul,
        abs_of_nonneg (mul_nonneg hη (inv_nonneg.mpr hMpos.le))]
      calc η * (P.M : ℝ)⁻¹ * |∑ j : Fin P.K, if j.1 < k.1 then
              ∑ m' ∈ ((ω e).1 j).1, ∑ s : Fin I,
                let g := P.osfmGroupPrefix center γ η (ω e) ep.1 ep.2 j.1
                let u := P.osfmLocalIter center γ η j m' ((ω e).2 j m') g.1 g.2 s.1
                P.stageSampleGradAlpha center γ j m' u.1 u.2 ((ω e).2 j m' s) else 0|
          ≤ η * (P.M : ℝ)⁻¹ * ∑ j : Fin P.K, if j.1 < k.1 then
              ∑ _m' ∈ ((ω e).1 j).1, ∑ _s : Fin I, G else 0 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
            by_cases hj : j.1 < k.1
            · simp only [hj, ↓reduceIte]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m' hm' => ?_)
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
              have hceq := P.osfmClientIterate_eq center γ η ω v₀ α₀ e j m' s
              rw [← hceq]
              exact hgα j m' hm' s
            · simp only [hj, ↓reduceIte, abs_zero, le_refl]
        _ = η * (k.1 : ℝ) * (I : ℝ) * G := by
            have hinner : ∀ j : Fin P.K,
                (if j.1 < k.1 then ∑ _m' ∈ ((ω e).1 j).1, ∑ _s : Fin I, G else 0) =
                if j.1 < k.1 then (P.M : ℝ) * (I : ℝ) * G else 0 := fun j => by
              by_cases hj : j.1 < k.1
              · simp only [hj, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  ((ω e).1 j).2, nsmul_eq_mul, mul_assoc]
              · simp only [hj, ↓reduceIte]
            simp_rw [hinner]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt P.K k.1 k.2.le]
            field_simp [hMpos.ne']
    have h2 : |st.2 - grp.2| ≤ η * (t.1 : ℝ) * G := by
      have hst : st = P.osfmLocalIter center γ η k m ((ω e).2 k m) grp.1 grp.2 t.1 :=
        P.osfmClientIterate_eq center γ η ω v₀ α₀ e k m t
      rw [hst, P.osfmLocalIter_snd_sub center γ η k m ((ω e).2 k m) grp.1 grp.2 t.1 t.2.le,
        abs_mul, abs_of_nonneg hη]
      calc η * |∑ s : Fin I, if s.1 < t.1 then
              let u := P.osfmLocalIter center γ η k m ((ω e).2 k m) grp.1 grp.2 s.1
              P.stageSampleGradAlpha center γ k m u.1 u.2 ((ω e).2 k m s) else 0|
          ≤ η * ∑ s : Fin I, if s.1 < t.1 then G else 0 := by
            refine mul_le_mul_of_nonneg_left ?_ hη
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
            by_cases hs : s.1 < t.1
            · simp only [hs, ↓reduceIte]
              have hceq := P.osfmClientIterate_eq center γ η ω v₀ α₀ e k m s
              rw [← hceq]
              exact hgα k m hm s
            · simp only [hs, ↓reduceIte, abs_zero, le_refl]
        _ = η * (t.1 : ℝ) * G := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt I t.1 t.2.le]
            ring
    have htri : |st.2 - ep.2| ≤ |st.2 - grp.2| + |grp.2 - ep.2| := by
      have heq : st.2 - ep.2 = (st.2 - grp.2) + (grp.2 - ep.2) := by ring
      rw [heq]; exact abs_add_le _ _
    have hcomb : η * (t.1 : ℝ) * G + η * (k.1 : ℝ) * (I : ℝ) * G ≤
        η * (P.K : ℝ) * (I : ℝ) * G := by
      have : η * G * ((k.1 : ℝ) * (I : ℝ) + (t.1 : ℝ)) ≤ η * G * ((P.K : ℝ) * (I : ℝ)) :=
        mul_le_mul_of_nonneg_left hidx (mul_nonneg hη hGnn)
      linarith
    linarith
  have hsq_v : ‖st.1 - ep.1‖ ^ 2 ≤ (η * (P.K : ℝ) * (I : ℝ) * G) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdrift_v 2
  have hsq_α : (st.2 - ep.2) ^ 2 ≤ (η * (P.K : ℝ) * (I : ℝ) * G) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdrift_α 2
  nlinarith

/-- Pointwise epoch drift bound between actual and anchor primal gradients:
`‖Ḡ - Ḡ₀‖² ≤ 18 ℓ² η² K² I² G²`. -/
theorem osfm_avgGradV_sub_anchor_sq_le {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (η G : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (hη : 0 ≤ η) (v₀ : V) (α₀ : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀)
    (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (e : Fin E) :
    let ep := P.osfmEpochIter center (2 * (ℓ : ℝ)) η ω v₀ α₀ e.1
    ‖P.osfmEpochAvgGradV center (2 * (ℓ : ℝ)) η (ω e) ep.1 ep.2 -
      P.osfmEpochAnchorGradV center (2 * (ℓ : ℝ)) (ω e) ep.1 ep.2‖ ^ 2 ≤
      18 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 := by
  intro ep
  set γ : ℝ := 2 * (ℓ : ℝ)
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hKMI : (0 : ℝ) < (P.K : ℝ) * (P.M : ℝ) * (I : ℝ) := by positivity
  set B : ℝ := Real.sqrt (18 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2)
  have hBsq : B ^ 2 = 18 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hnorm_le : ‖P.osfmEpochAvgGradV center γ η (ω e) ep.1 ep.2 -
      P.osfmEpochAnchorGradV center γ (ω e) ep.1 ep.2‖ ≤ B := by
    rw [P.osfmEpochAvgGradV_eq, P.osfmEpochAnchorGradV_eq, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKMI.le)]
    calc ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹ *
            ‖∑ k : Fin P.K, (∑ m ∈ ((ω e).1 k).1, ∑ t : Fin I,
                let grp := P.osfmGroupPrefix center γ η (ω e) ep.1 ep.2 k.1
                let st := P.osfmLocalIter center γ η k m ((ω e).2 k m) grp.1 grp.2 t.1
                P.stageSampleGradV center γ k m st.1 st.2 ((ω e).2 k m t)) -
              ∑ k : Fin P.K, ∑ m ∈ ((ω e).1 k).1, ∑ t : Fin I,
                P.stageSampleGradV center γ k m ep.1 ep.2 ((ω e).2 k m t)‖
        ≤ ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹ *
            ∑ k : Fin P.K, ∑ _m ∈ ((ω e).1 k).1, ∑ _t : Fin I, B := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hKMI.le)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun t _ => ?_)
          have hceq := P.osfmClientIterate_eq center γ η ω v₀ α₀ e k m t
          have hlip := hA.stageSampleGradV_lip center k m ((ω e).2 k m t)
            (P.osfmClientIterate center γ η ω v₀ α₀ e k m t).1 ep.1
            (P.osfmClientIterate center γ η ω v₀ α₀ e k m t).2 ep.2
          have hdrift := osfm_client_drift_sq_le center γ η G hA.hM1 hη v₀ α₀ hG ω e k m hm t
          have hsq : ‖P.stageSampleGradV center γ k m
              (P.osfmClientIterate center γ η ω v₀ α₀ e k m t).1
              (P.osfmClientIterate center γ η ω v₀ α₀ e k m t).2 ((ω e).2 k m t) -
              P.stageSampleGradV center γ k m ep.1 ep.2 ((ω e).2 k m t)‖ ^ 2 ≤ B ^ 2 := by
            rw [hBsq]
            nlinarith [sq_nonneg (ℓ : ℝ)]
          have h := sq_le_sq.mp hsq
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), hceq] at h
          exact h
      _ = B := by
          have hsum : ∑ k : Fin P.K, ∑ _m ∈ ((ω e).1 k).1, ∑ _t : Fin I, B =
              ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ((ω e).1 _).2,
              nsmul_eq_mul]
            ring
          rw [hsum]
          field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  rw [← hBsq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Pointwise epoch drift bound between actual and anchor dual gradients:
`(Ḡ_α - Ḡ_{0,α})² ≤ 2 ℓ² η² K² I² G²`. -/
theorem osfm_avgGradAlpha_sub_anchor_sq_le {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (η G : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (hη : 0 ≤ η) (v₀ : V) (α₀ : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀)
    (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (e : Fin E) :
    let ep := P.osfmEpochIter center (2 * (ℓ : ℝ)) η ω v₀ α₀ e.1
    (P.osfmEpochAvgGradAlpha center (2 * (ℓ : ℝ)) η (ω e) ep.1 ep.2 -
      P.osfmEpochAnchorGradAlpha center (2 * (ℓ : ℝ)) (ω e) ep.1 ep.2) ^ 2 ≤
      2 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 := by
  intro ep
  set γ : ℝ := 2 * (ℓ : ℝ)
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hKMI : (0 : ℝ) < (P.K : ℝ) * (P.M : ℝ) * (I : ℝ) := by positivity
  set B : ℝ := Real.sqrt (2 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2)
  have hBsq : B ^ 2 = 2 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 :=
    Real.sq_sqrt (by positivity)
  have habs_le : |P.osfmEpochAvgGradAlpha center γ η (ω e) ep.1 ep.2 -
      P.osfmEpochAnchorGradAlpha center γ (ω e) ep.1 ep.2| ≤ B := by
    rw [P.osfmEpochAvgGradAlpha_eq, P.osfmEpochAnchorGradAlpha_eq, ← mul_sub,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hKMI.le)]
    calc ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹ *
            |(∑ k : Fin P.K, ∑ m ∈ ((ω e).1 k).1, ∑ t : Fin I,
                let grp := P.osfmGroupPrefix center γ η (ω e) ep.1 ep.2 k.1
                let st := P.osfmLocalIter center γ η k m ((ω e).2 k m) grp.1 grp.2 t.1
                P.stageSampleGradAlpha center γ k m st.1 st.2 ((ω e).2 k m t)) -
              ∑ k : Fin P.K, ∑ m ∈ ((ω e).1 k).1, ∑ t : Fin I,
                P.stageSampleGradAlpha center γ k m ep.1 ep.2 ((ω e).2 k m t)|
        ≤ ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹ *
            ∑ k : Fin P.K, ∑ _m ∈ ((ω e).1 k).1, ∑ _t : Fin I, B := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hKMI.le)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm => ?_)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
          have hceq := P.osfmClientIterate_eq center γ η ω v₀ α₀ e k m t
          have hlip := hA.stageSampleGradAlpha_lip center γ k m ((ω e).2 k m t)
            (P.osfmClientIterate center γ η ω v₀ α₀ e k m t).1 ep.1
            (P.osfmClientIterate center γ η ω v₀ α₀ e k m t).2 ep.2
          have hdrift := osfm_client_drift_sq_le center γ η G hA.hM1 hη v₀ α₀ hG ω e k m hm t
          have hsq : |P.stageSampleGradAlpha center γ k m
              (P.osfmClientIterate center γ η ω v₀ α₀ e k m t).1
              (P.osfmClientIterate center γ η ω v₀ α₀ e k m t).2 ((ω e).2 k m t) -
              P.stageSampleGradAlpha center γ k m ep.1 ep.2 ((ω e).2 k m t)| ^ 2 ≤ B ^ 2 := by
            rw [sq_abs, hBsq]
            nlinarith [sq_nonneg (ℓ : ℝ)]
          have h := sq_le_sq.mp hsq
          rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), hceq] at h
          exact h
      _ = B := by
          have hsum : ∑ k : Fin P.K, ∑ _m ∈ ((ω e).1 k).1, ∑ _t : Fin I, B =
              ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ((ω e).1 _).2,
              nsmul_eq_mul]
            ring
          rw [hsum]
          field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  rw [← sq_abs, ← hBsq]
  exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2

/-- Pointwise primal epoch inequality (Lemma 2 / `lem:A1_codaplus` / `lem:B1_v`,
`main.tex:873-890, 1453-1580`). -/
theorem osfm_epoch_A1_bound {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (η : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (hη : 0 < η) (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ v : V) (α₀ : ℝ) (e : Fin E) :
    let γ := 2 * (ℓ : ℝ)
    let τ := η * (P.K : ℝ) * (I : ℝ)
    let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
    let st' := P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)
    let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
    let vt' := P.osfmVirtualVTilde center γ η ω v₀ α₀ (e.1 + 1)
    let g0 := P.stageGlobalGradV center γ st.1 st.2
    let G0 := P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2
    let Gbar := P.osfmEpochAvgGradV center γ η (ω e) st.1 st.2
    ⟪g0, st'.1 - v⟫ ≤
      (1 / (2 * τ)) * (‖st.1 - v‖ ^ 2 - ‖st'.1 - v‖ ^ 2) +
      (1 / (2 * τ)) * (‖vt - v‖ ^ 2 - ‖vt' - v‖ ^ 2) -
      (1 / (6 * τ)) * ‖st'.1 - st.1‖ ^ 2 +
      (3 * τ / 2) * ‖G0 - g0‖ ^ 2 +
      (3 * τ + 3 / (4 * (ℓ : ℝ))) * ‖G0 - Gbar‖ ^ 2 +
      ((ℓ : ℝ) / 3) * ‖v - st.1‖ ^ 2 +
      ⟪g0 - G0, st.1 - vt⟫ := by
  intro γ τ st st' vt vt' g0 G0 Gbar
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hτ : 0 < τ := by positivity
  have hℓ : 0 < (ℓ : ℝ) := hA.hℓ_pos
  have hstep : st'.1 - st.1 = -τ • Gbar := by
    have he : st' = P.osfmEpochStep center γ η (ω e) st.1 st.2 :=
      P.osfmEpochIter_succ_of_lt center γ η ω v₀ α₀ e.2
    rw [he]
    exact P.osfmEpochStep_fst_sub center γ η hA.hK hA.hM1 hI (ω e) st.1 st.2
  have hvstep : vt' - vt = -τ • (g0 - G0) := by
    have he : vt' = vt - τ • (g0 - G0) :=
      P.osfmVirtualVTilde_succ_of_lt center γ η ω v₀ α₀ e.2
    rw [he, neg_smul]
    abel
  have hpol1 : ⟪Gbar, st'.1 - v⟫ =
      (1 / (2 * τ)) * (‖st.1 - v‖ ^ 2 - ‖st'.1 - v‖ ^ 2 - ‖st'.1 - st.1‖ ^ 2) := by
    have h1 : ‖st.1 - v‖ ^ 2 = ‖(st'.1 - v) - (st'.1 - st.1)‖ ^ 2 := by
      congr 1; abel_nf
    rw [h1, norm_sub_sq_real, hstep, neg_smul, inner_neg_right, real_inner_smul_right,
      real_inner_comm (st'.1 - v) Gbar]
    field_simp [hτ.ne']
    ring
  have hpol2 : ⟪g0 - G0, vt - v⟫ =
      (1 / (2 * τ)) * (‖vt - v‖ ^ 2 - ‖vt' - v‖ ^ 2) + (τ / 2) * ‖G0 - g0‖ ^ 2 := by
    have h1 : ‖vt' - v‖ ^ 2 = ‖(vt - v) + (vt' - vt)‖ ^ 2 := by
      congr 1; abel_nf
    rw [h1, norm_add_sq_real, hvstep, neg_smul, inner_neg_right, real_inner_smul_right,
      norm_neg, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow, norm_sub_rev g0 G0,
      real_inner_comm (vt - v) (g0 - G0)]
    field_simp [hτ.ne']
    ring
  have hy1 : ⟪g0 - Gbar, st'.1 - st.1⟫ ≤
      (3 * τ / 4) * ‖g0 - Gbar‖ ^ 2 + (1 / (3 * τ)) * ‖st'.1 - st.1‖ ^ 2 := by
    have h := inner_le_young (g0 - Gbar) (st'.1 - st.1) (c := 2 / (3 * τ)) (by positivity)
    have hc1 : 1 / (2 * (2 / (3 * τ))) = 3 * τ / 4 := by field_simp [hτ.ne']; ring
    have hc2 : (2 / (3 * τ)) / 2 = 1 / (3 * τ) := by field_simp [hτ.ne']
    rw [hc1, hc2] at h
    exact h
  have hwt : ‖g0 - Gbar‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖G0 - g0‖ ^ 2 + 4 * ‖G0 - Gbar‖ ^ 2 := by
    have heq : g0 - Gbar = -(G0 - g0) + (G0 - Gbar) := by abel
    rw [heq]
    have h := norm_add_sq_le_weighted (-(G0 - g0)) (G0 - Gbar) (by norm_num : (0 : ℝ) < 1 / 3)
    rw [norm_neg] at h
    linarith
  have hy2 : ⟪G0 - Gbar, st.1 - v⟫ ≤
      (3 / (4 * (ℓ : ℝ))) * ‖G0 - Gbar‖ ^ 2 + ((ℓ : ℝ) / 3) * ‖v - st.1‖ ^ 2 := by
    have h := inner_le_young (G0 - Gbar) (st.1 - v) (c := 2 * (ℓ : ℝ) / 3) (by positivity)
    have hc1 : 1 / (2 * (2 * (ℓ : ℝ) / 3)) = 3 / (4 * (ℓ : ℝ)) := by field_simp [hℓ.ne']; ring
    have hc2 : (2 * (ℓ : ℝ) / 3) / 2 = (ℓ : ℝ) / 3 := by ring
    rw [hc1, hc2, norm_sub_rev st.1 v] at h
    exact h
  have hlin : ⟪g0, st'.1 - v⟫ =
      ⟪Gbar, st'.1 - v⟫ + ⟪g0 - Gbar, st'.1 - st.1⟫ +
      ⟪g0 - G0, st.1 - vt⟫ + ⟪g0 - G0, vt - v⟫ + ⟪G0 - Gbar, st.1 - v⟫ := by
    have h1 : ⟪g0, st'.1 - v⟫ = ⟪Gbar, st'.1 - v⟫ + ⟪g0 - Gbar, st'.1 - v⟫ := by
      rw [← inner_add_left, add_sub_cancel]
    have h2 : ⟪g0 - Gbar, st'.1 - v⟫ =
        ⟪g0 - Gbar, st'.1 - st.1⟫ + ⟪g0 - Gbar, st.1 - v⟫ := by
      rw [← inner_add_right]; congr 1; abel
    have h3 : ⟪g0 - Gbar, st.1 - v⟫ = ⟪g0 - G0, st.1 - v⟫ + ⟪G0 - Gbar, st.1 - v⟫ := by
      rw [← inner_add_left]; congr 1; abel
    have h4 : ⟪g0 - G0, st.1 - v⟫ = ⟪g0 - G0, st.1 - vt⟫ + ⟪g0 - G0, vt - v⟫ := by
      rw [← inner_add_right]; congr 1; abel
    linarith
  have hcoef_step : -(1 / (2 * τ)) + 1 / (3 * τ) = -(1 / (6 * τ)) := by
    field_simp [hτ.ne']; ring
  nlinarith

/-- Pointwise dual epoch inequality (Lemma 4 / `lem:B2_alpha`, `main.tex:1581-1610`). -/
theorem osfm_epoch_A2_bound {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (η : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (hη : 0 < η) (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ α : ℝ) (e : Fin E) :
    let γ := 2 * (ℓ : ℝ)
    let τ := η * (P.K : ℝ) * (I : ℝ)
    let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
    let st' := P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)
    let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
    let atilde' := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ (e.1 + 1)
    let g0 := P.stageGlobalGradAlpha center γ st.1 st.2
    let G0 := P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2
    let Gbar := P.osfmEpochAvgGradAlpha center γ η (ω e) st.1 st.2
    g0 * (α - st'.2) ≤
      (1 / (2 * τ)) * ((st.2 - α) ^ 2 - (st'.2 - α) ^ 2) +
      (1 / (2 * τ)) * ((atilde - α) ^ 2 - (atilde' - α) ^ 2) -
      (1 / (6 * τ)) * (st'.2 - st.2) ^ 2 +
      (3 * τ / 2) * (G0 - g0) ^ 2 +
      (3 * τ + 3 / (4 * μ₂)) * (G0 - Gbar) ^ 2 +
      (μ₂ / 3) * (st.2 - α) ^ 2 +
      (G0 - g0) * (st.2 - atilde) := by
  intro γ τ st st' atilde atilde' g0 G0 Gbar
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hτ : 0 < τ := by positivity
  have hμ : 0 < μ₂ := hA.hμ2_pos
  have hstep : st'.2 - st.2 = τ * Gbar := by
    have he : st' = P.osfmEpochStep center γ η (ω e) st.1 st.2 :=
      P.osfmEpochIter_succ_of_lt center γ η ω v₀ α₀ e.2
    rw [he]
    exact P.osfmEpochStep_snd_sub center γ η hA.hK hA.hM1 hI (ω e) st.1 st.2
  have hastep : atilde' = atilde + τ * (g0 - G0) :=
    P.osfmVirtualAlphaTilde_succ_of_lt center γ η ω v₀ α₀ e.2
  have hpol1 : Gbar * (α - st'.2) =
      (1 / (2 * τ)) * ((st.2 - α) ^ 2 - (st'.2 - α) ^ 2 - (st'.2 - st.2) ^ 2) := by
    have hG : Gbar = (st'.2 - st.2) / τ := by field_simp [hτ.ne']; linarith
    rw [hG]; field_simp [hτ.ne']; ring
  have hpol2 : (G0 - g0) * (atilde - α) =
      (1 / (2 * τ)) * ((atilde - α) ^ 2 - (atilde' - α) ^ 2) + (τ / 2) * (G0 - g0) ^ 2 := by
    rw [hastep]; field_simp [hτ.ne']; ring
  have hy1 : (Gbar - g0) * (st'.2 - st.2) ≤
      (3 * τ / 4) * (Gbar - g0) ^ 2 + (1 / (3 * τ)) * (st'.2 - st.2) ^ 2 := by
    have h := inner_le_young (Gbar - g0) (st'.2 - st.2) (c := 2 / (3 * τ)) (by positivity)
    rw [RCLike.inner_apply, conj_trivial, mul_comm, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
      sq_abs] at h
    have hc1 : 1 / (2 * (2 / (3 * τ))) = 3 * τ / 4 := by field_simp [hτ.ne']; ring
    have hc2 : (2 / (3 * τ)) / 2 = 1 / (3 * τ) := by field_simp [hτ.ne']
    rw [hc1, hc2] at h
    exact h
  have hwt : (Gbar - g0) ^ 2 ≤ (4 / 3 : ℝ) * (G0 - g0) ^ 2 + 4 * (G0 - Gbar) ^ 2 := by
    nlinarith [sq_nonneg ((G0 - g0) + 3 * (G0 - Gbar))]
  have hy2 : (Gbar - G0) * (st.2 - α) ≤
      (3 / (4 * μ₂)) * (G0 - Gbar) ^ 2 + (μ₂ / 3) * (st.2 - α) ^ 2 := by
    have h := inner_le_young (Gbar - G0) (st.2 - α) (c := 2 * μ₂ / 3) (by positivity)
    rw [RCLike.inner_apply, conj_trivial, mul_comm, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
      sq_abs] at h
    have hc1 : 1 / (2 * (2 * μ₂ / 3)) = 3 / (4 * μ₂) := by field_simp [hμ.ne']; ring
    have hc2 : (2 * μ₂ / 3) / 2 = μ₂ / 3 := by ring
    have hsq : (Gbar - G0) ^ 2 = (G0 - Gbar) ^ 2 := by ring
    rw [hc1, hc2, hsq] at h
    exact h
  have hlin : g0 * (α - st'.2) =
      Gbar * (α - st'.2) + (Gbar - g0) * (st'.2 - st.2) +
      (G0 - g0) * (st.2 - atilde) + (G0 - g0) * (atilde - α) + (Gbar - G0) * (st.2 - α) := by
    ring
  have hcoef_step : -(1 / (2 * τ)) + 1 / (3 * τ) = -(1 / (6 * τ)) := by
    field_simp [hτ.ne']; ring
  nlinarith

/-- Strictly smaller epoch index differs from `e`. -/
private theorem fin_mk_ne_of_lt {E q : ℕ} {e : Fin E} (hq : q < e.1) :
    (⟨q, lt_trans hq e.2⟩ : Fin E) ≠ e :=
  fun h => Nat.ne_of_lt hq (congrArg Fin.val h)

/-- Updating epoch sample `ω` at coordinate `e` does not change `osfmEpochIter` at any step
`r ≤ e.1`. -/
theorem osfmEpochIter_update_of_le {P : FederatedMinimaxObj V Z} (center : V) (γ η : ℝ)
    {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) (e : Fin E)
    (x : OsfmEpochSample P.K P.G₀ P.M I Z) (r : ℕ) (hr : r ≤ e.1) :
    P.osfmEpochIter center γ η (Function.update ω e x) v₀ α₀ r =
      P.osfmEpochIter center γ η ω v₀ α₀ r := by
  induction r with
  | zero => rw [P.osfmEpochIter_zero, P.osfmEpochIter_zero]
  | succ q ih =>
    have hq : q < e.1 := Nat.lt_of_succ_le hr
    rw [P.osfmEpochIter_succ_of_lt _ _ _ _ _ _ (lt_trans hq e.2),
      P.osfmEpochIter_succ_of_lt _ _ _ _ _ _ (lt_trans hq e.2), ih hq.le,
      Function.update_of_ne (fin_mk_ne_of_lt hq)]

/-- Updating epoch sample `ω` at coordinate `e` does not change `osfmVirtualVTilde` at any step
`r ≤ e.1`. -/
theorem osfmVirtualVTilde_update_of_le {P : FederatedMinimaxObj V Z} (center : V) (γ η : ℝ)
    {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) (e : Fin E)
    (x : OsfmEpochSample P.K P.G₀ P.M I Z) (r : ℕ) (hr : r ≤ e.1) :
    P.osfmVirtualVTilde center γ η (Function.update ω e x) v₀ α₀ r =
      P.osfmVirtualVTilde center γ η ω v₀ α₀ r := by
  induction r with
  | zero => rw [P.osfmVirtualVTilde_zero, P.osfmVirtualVTilde_zero]
  | succ q ih =>
    have hq : q < e.1 := Nat.lt_of_succ_le hr
    rw [P.osfmVirtualVTilde_succ_of_lt _ _ _ _ _ _ (lt_trans hq e.2),
      P.osfmVirtualVTilde_succ_of_lt _ _ _ _ _ _ (lt_trans hq e.2), ih hq.le,
      osfmEpochIter_update_of_le center γ η ω v₀ α₀ e x q hq.le,
      Function.update_of_ne (fin_mk_ne_of_lt hq)]

/-- Updating epoch sample `ω` at coordinate `e` does not change `osfmVirtualAlphaTilde` at any
step `r ≤ e.1`. -/
theorem osfmVirtualAlphaTilde_update_of_le {P : FederatedMinimaxObj V Z} (center : V) (γ η : ℝ)
    {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) (e : Fin E)
    (x : OsfmEpochSample P.K P.G₀ P.M I Z) (r : ℕ) (hr : r ≤ e.1) :
    P.osfmVirtualAlphaTilde center γ η (Function.update ω e x) v₀ α₀ r =
      P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ r := by
  induction r with
  | zero => rw [P.osfmVirtualAlphaTilde_zero, P.osfmVirtualAlphaTilde_zero]
  | succ q ih =>
    have hq : q < e.1 := Nat.lt_of_succ_le hr
    rw [P.osfmVirtualAlphaTilde_succ_of_lt _ _ _ _ _ _ (lt_trans hq e.2),
      P.osfmVirtualAlphaTilde_succ_of_lt _ _ _ _ _ _ (lt_trans hq e.2), ih hq.le,
      osfmEpochIter_update_of_le center γ η ω v₀ α₀ e x q hq.le,
      Function.update_of_ne (fin_mk_ne_of_lt hq)]

end DriftAndPointwiseEpochs

section OneStageLemma

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Deterministic pointwise one-stage inequality for OSFM valid for every noise realization `ω`
and every comparison point `(v, α)` simultaneously. -/
theorem osfm_one_stage_pointwise {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (η G : ℝ) {E I : ℕ}
    (hE : 1 ≤ E) (hI : 1 ≤ I) (hη : 0 < η)
    (hstep : η * (P.K : ℝ) * (I : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (v₀ v : V) (α₀ α : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀)
    (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) :
    let γ := 2 * (ℓ : ℝ)
    let τ := η * (P.K : ℝ) * (I : ℝ)
    let out := P.osfmAvgOutput center γ η ω v₀ α₀
    P.stageGlobalObj center γ out.1 α - P.stageGlobalObj center γ v out.2 ≤
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) * (‖v₀ - v‖ ^ 2 + (α₀ - α) ^ 2) +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      ((E : ℝ)⁻¹) * ∑ e : Fin E,
        let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
        let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
        let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
        let g0v := P.stageGlobalGradV center γ st.1 st.2
        let G0v := P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2
        let g0α := P.stageGlobalGradAlpha center γ st.1 st.2
        let G0α := P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2
        ((3 * τ / 2) * ‖G0v - g0v‖ ^ 2 + (3 * τ / 2) * (G0α - g0α) ^ 2 +
          ⟪g0v - G0v, st.1 - vt⟫ + (G0α - g0α) * (st.2 - atilde)) := by
  intro γ τ out
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hτ : 0 < τ := by positivity
  have hℓ := hA.hℓ_pos
  have hμ := hA.hμ2_pos
  have hμle := hA.hμ2_le
  have hstep' : τ * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1 := hstep
  have hstep_v : (3 * (ℓ : ℝ) + 3 * (ℓ : ℝ) ^ 2 / μ₂) / 2 ≤ 1 / (6 * τ) := by
    rw [le_div_iff₀ (by positivity)]
    have heq : (3 * (ℓ : ℝ) + 3 * (ℓ : ℝ) ^ 2 / μ₂) / 2 * (6 * τ) =
        τ * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) := by ring
    linarith [hstep']
  have h18ℓ : τ * (18 * (ℓ : ℝ)) ≤ 1 := by
    have hge : 18 * (ℓ : ℝ) ≤ 9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂ := by
      have h1 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 / μ₂ := by rw [le_div_iff₀ hμ]; nlinarith
      have h9 : 9 * (ℓ : ℝ) ≤ 9 * (ℓ : ℝ) ^ 2 / μ₂ := by
        rw [mul_div_assoc]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hge hτ.le
    linarith [hstep']
  have hstep_α : 2 * (ℓ : ℝ) ≤ 1 / (6 * τ) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : 2 * (ℓ : ℝ) * (6 * τ) ≤ τ * (18 * (ℓ : ℝ)) := by nlinarith
    linarith [h18ℓ]
  have h3τ_ℓ : 3 * τ + 3 / (4 * (ℓ : ℝ)) ≤ 1 / (ℓ : ℝ) := by
    have h1 : 3 * τ ≤ 1 / (6 * (ℓ : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 / (6 * (ℓ : ℝ)) + 3 / (4 * (ℓ : ℝ)) = 11 / (12 * (ℓ : ℝ)) := by
      field_simp [hℓ.ne']; ring
    have h3 : 11 / (12 * (ℓ : ℝ)) ≤ 1 / (ℓ : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hℓ]; linarith
    linarith
  have h3τ_μ : 3 * τ + 3 / (4 * μ₂) ≤ 1 / μ₂ := by
    have h1 : 3 * τ ≤ 1 / (6 * μ₂) := by
      have h18μ : τ * (18 * μ₂) ≤ 1 := by nlinarith
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 / (6 * μ₂) + 3 / (4 * μ₂) = 11 / (12 * μ₂) := by
      field_simp [hμ.ne']; ring
    have h3 : 11 / (12 * μ₂) ≤ 1 / μ₂ := by
      rw [div_le_div_iff₀ (by positivity) hμ]; linarith
    linarith
  have hepoch : ∀ e : Fin E,
      let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
      let st' := P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)
      let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
      let vt' := P.osfmVirtualVTilde center γ η ω v₀ α₀ (e.1 + 1)
      let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
      let atilde' := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ (e.1 + 1)
      let g0v := P.stageGlobalGradV center γ st.1 st.2
      let G0v := P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2
      let g0α := P.stageGlobalGradAlpha center γ st.1 st.2
      let G0α := P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2
      ⟪g0v, st'.1 - v⟫ + g0α * (α - st'.2) +
        ((3 * (ℓ : ℝ) + 3 * (ℓ : ℝ) ^ 2 / μ₂) / 2) * ‖st'.1 - st.1‖ ^ 2 +
        2 * (ℓ : ℝ) * (st'.2 - st.2) ^ 2 -
        ((ℓ : ℝ) / 3) * ‖v - st.1‖ ^ 2 - (μ₂ / 3) * (st.2 - α) ^ 2 ≤
      (1 / (2 * τ)) * ((‖st.1 - v‖ ^ 2 - ‖st'.1 - v‖ ^ 2) +
        (‖vt - v‖ ^ 2 - ‖vt' - v‖ ^ 2) +
        ((st.2 - α) ^ 2 - (st'.2 - α) ^ 2) +
        ((atilde - α) ^ 2 - (atilde' - α) ^ 2)) +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      ((3 * τ / 2) * ‖G0v - g0v‖ ^ 2 + (3 * τ / 2) * (G0α - g0α) ^ 2 +
        ⟪g0v - G0v, st.1 - vt⟫ + (G0α - g0α) * (st.2 - atilde)) := fun e => by
    have hA1 := osfm_epoch_A1_bound hA center η hI hη ω v₀ v α₀ e
    have hA2 := osfm_epoch_A2_bound hA center η hI hη ω v₀ α₀ α e
    have hdV := osfm_avgGradV_sub_anchor_sq_le hA center η G hI hη.le v₀ α₀ hG ω e
    have hdα := osfm_avgGradAlpha_sub_anchor_sq_le hA center η G hI hη.le v₀ α₀ hG ω e
    set st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
    set st' := P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)
    set G0v := P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2
    set GbarV := P.osfmEpochAvgGradV center γ η (ω e) st.1 st.2
    set G0α := P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2
    set Gbarα := P.osfmEpochAvgGradAlpha center γ η (ω e) st.1 st.2
    have hstep_v_term : ((3 * (ℓ : ℝ) + 3 * (ℓ : ℝ) ^ 2 / μ₂) / 2) * ‖st'.1 - st.1‖ ^ 2 -
        (1 / (6 * τ)) * ‖st'.1 - st.1‖ ^ 2 ≤ 0 :=
      sub_nonpos.mpr (mul_le_mul_of_nonneg_right hstep_v (sq_nonneg _))
    have hstep_α_term : 2 * (ℓ : ℝ) * (st'.2 - st.2) ^ 2 -
        (1 / (6 * τ)) * (st'.2 - st.2) ^ 2 ≤ 0 :=
      sub_nonpos.mpr (mul_le_mul_of_nonneg_right hstep_α (sq_nonneg _))
    have hdrift_v_term : (3 * τ + 3 / (4 * (ℓ : ℝ))) * ‖G0v - GbarV‖ ^ 2 ≤
        18 * (ℓ : ℝ) * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 := by
      rw [norm_sub_rev G0v GbarV]
      have h1 : (3 * τ + 3 / (4 * (ℓ : ℝ))) * ‖GbarV - G0v‖ ^ 2 ≤
          (1 / (ℓ : ℝ)) * ‖GbarV - G0v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h3τ_ℓ (sq_nonneg _)
      have h2 : (1 / (ℓ : ℝ)) * ‖GbarV - G0v‖ ^ 2 ≤
          (1 / (ℓ : ℝ)) * (18 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2) :=
        mul_le_mul_of_nonneg_left hdV (by positivity)
      have h3 : (1 / (ℓ : ℝ)) * (18 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2) =
          18 * (ℓ : ℝ) * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 := by
        field_simp [hℓ.ne']
      linarith
    have hdrift_α_term : (3 * τ + 3 / (4 * μ₂)) * (G0α - Gbarα) ^ 2 ≤
        (2 * (ℓ : ℝ) ^ 2 / μ₂) * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 := by
      have hsq : (G0α - Gbarα) ^ 2 = (Gbarα - G0α) ^ 2 := by ring
      rw [hsq]
      have h1 : (3 * τ + 3 / (4 * μ₂)) * (Gbarα - G0α) ^ 2 ≤
          (1 / μ₂) * (Gbarα - G0α) ^ 2 :=
        mul_le_mul_of_nonneg_right h3τ_μ (sq_nonneg _)
      have h2 : (1 / μ₂) * (Gbarα - G0α) ^ 2 ≤
          (1 / μ₂) * (2 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2) :=
        mul_le_mul_of_nonneg_left hdα (by positivity)
      have h3 : (1 / μ₂) * (2 * (ℓ : ℝ) ^ 2 * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2) =
          (2 * (ℓ : ℝ) ^ 2 / μ₂) * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 := by
        field_simp [hμ.ne']
      linarith
    have hdrift_comb : 18 * (ℓ : ℝ) * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 +
        (2 * (ℓ : ℝ) ^ 2 / μ₂) * η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 ≤
        (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
          36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 := by
      have hcoeff : 18 * (ℓ : ℝ) + 2 * (ℓ : ℝ) ^ 2 / μ₂ ≤
          (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) * 36 := by
        have hpos : 0 ≤ (ℓ : ℝ) ^ 2 / μ₂ := by positivity
        have h1 : (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) * 36 =
            54 * ((ℓ : ℝ) ^ 2 / μ₂) + 54 * (ℓ : ℝ) := by field_simp [hμ.ne']; ring
        have h2 : 2 * (ℓ : ℝ) ^ 2 / μ₂ = 2 * ((ℓ : ℝ) ^ 2 / μ₂) := mul_div_assoc _ _ _
        linarith
      have hfac : 0 ≤ η ^ 2 * (P.K : ℝ) ^ 2 * (I : ℝ) ^ 2 * G ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcoeff hfac
      linarith
    linarith
  refine le_trans (minimax_one_stage_split hA center η hE ω v₀ v α₀ α) ?_
  have hsum_le := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun e _ => hepoch e) (inv_nonneg.mpr hEpos.le)
  refine le_trans hsum_le ?_
  have htel : ∀ f : ℕ → ℝ, ∑ e : Fin E, (f e.1 - f (e.1 + 1)) = f 0 - f E := fun f => by
    rw [Fin.sum_univ_eq_sum_range (fun r => f r - f (r + 1)) E]
    exact Finset.sum_range_sub' f E
  have htel_bound : ∑ e : Fin E,
      ((‖(P.osfmEpochIter center γ η ω v₀ α₀ e.1).1 - v‖ ^ 2 -
        ‖(P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).1 - v‖ ^ 2) +
      (‖P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1 - v‖ ^ 2 -
        ‖P.osfmVirtualVTilde center γ η ω v₀ α₀ (e.1 + 1) - v‖ ^ 2) +
      (((P.osfmEpochIter center γ η ω v₀ α₀ e.1).2 - α) ^ 2 -
        ((P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).2 - α) ^ 2) +
      ((P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1 - α) ^ 2 -
        (P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ (e.1 + 1) - α) ^ 2)) ≤
      2 * (‖v₀ - v‖ ^ 2 + (α₀ - α) ^ 2) := by
    simp only [Finset.sum_add_distrib]
    rw [htel (fun r => ‖(P.osfmEpochIter center γ η ω v₀ α₀ r).1 - v‖ ^ 2),
      htel (fun r => ‖P.osfmVirtualVTilde center γ η ω v₀ α₀ r - v‖ ^ 2),
      htel (fun r => ((P.osfmEpochIter center γ η ω v₀ α₀ r).2 - α) ^ 2),
      htel (fun r => (P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ r - α) ^ 2),
      P.osfmEpochIter_zero, P.osfmVirtualVTilde_zero, P.osfmVirtualAlphaTilde_zero]
    nlinarith [sq_nonneg ‖(P.osfmEpochIter center γ η ω v₀ α₀ E).1 - v‖,
      sq_nonneg ‖P.osfmVirtualVTilde center γ η ω v₀ α₀ E - v‖,
      sq_nonneg ((P.osfmEpochIter center γ η ω v₀ α₀ E).2 - α),
      sq_nonneg (P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ E - α)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hconst_avg : (E : ℝ)⁻¹ * ((E : ℝ) *
      ((3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2)) =
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 := by
    field_simp [hEpos.ne']
  have htel_coef : (E : ℝ)⁻¹ * ((1 / (2 * τ)) * (2 * (‖v₀ - v‖ ^ 2 + (α₀ - α) ^ 2))) =
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) * (‖v₀ - v‖ ^ 2 + (α₀ - α) ^ 2) := by
    simp only [τ]
    field_simp [hEpos.ne', hη.ne', hKpos.ne', hIpos.ne']
  have htel_le : (E : ℝ)⁻¹ * ((1 / (2 * τ)) * ∑ e : Fin E,
      ((‖(P.osfmEpochIter center γ η ω v₀ α₀ e.1).1 - v‖ ^ 2 -
        ‖(P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).1 - v‖ ^ 2) +
      (‖P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1 - v‖ ^ 2 -
        ‖P.osfmVirtualVTilde center γ η ω v₀ α₀ (e.1 + 1) - v‖ ^ 2) +
      (((P.osfmEpochIter center γ η ω v₀ α₀ e.1).2 - α) ^ 2 -
        ((P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).2 - α) ^ 2) +
      ((P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1 - α) ^ 2 -
        (P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ (e.1 + 1) - α) ^ 2))) ≤
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) * (‖v₀ - v‖ ^ 2 + (α₀ - α) ^ 2) := by
    rw [← htel_coef]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htel_bound (by positivity))
      (inv_nonneg.mpr hEpos.le)
  linarith

/-- Vanishing of the primal and dual martingale expectations in one OSFM stage. -/
private theorem osfm_stage_martingale_eq_zero {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (γ η : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (v₀ : V) (α₀ : ℝ) (e : Fin E) :
    pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
      let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
      let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
      let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
      ⟪P.stageGlobalGradV center γ st.1 st.2 -
        P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2, st.1 - vt⟫ +
      (P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2 -
        P.stageGlobalGradAlpha center γ st.1 st.2) * (st.2 - atilde)) = 0 := by
  rw [P.osfmStageNoisePMF_eq, pmfExp_pi_cond_update _ e]
  have hinner : ∀ ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z,
      pmfExp (P.osfmEpochDist I hA.hMG) (fun x =>
        let st := P.osfmEpochIter center γ η (Function.update ω e x) v₀ α₀ e.1
        let vt := P.osfmVirtualVTilde center γ η (Function.update ω e x) v₀ α₀ e.1
        let atilde := P.osfmVirtualAlphaTilde center γ η (Function.update ω e x) v₀ α₀ e.1
        ⟪P.stageGlobalGradV center γ st.1 st.2 -
          P.osfmEpochAnchorGradV center γ (Function.update ω e x e) st.1 st.2, st.1 - vt⟫ +
        (P.osfmEpochAnchorGradAlpha center γ (Function.update ω e x e) st.1 st.2 -
          P.stageGlobalGradAlpha center γ st.1 st.2) * (st.2 - atilde)) = 0 := fun ω => by
    have hsimp : ∀ x,
        (let st := P.osfmEpochIter center γ η (Function.update ω e x) v₀ α₀ e.1
         let vt := P.osfmVirtualVTilde center γ η (Function.update ω e x) v₀ α₀ e.1
         let atilde := P.osfmVirtualAlphaTilde center γ η (Function.update ω e x) v₀ α₀ e.1
         ⟪P.stageGlobalGradV center γ st.1 st.2 -
           P.osfmEpochAnchorGradV center γ (Function.update ω e x e) st.1 st.2, st.1 - vt⟫ +
         (P.osfmEpochAnchorGradAlpha center γ (Function.update ω e x e) st.1 st.2 -
           P.stageGlobalGradAlpha center γ st.1 st.2) * (st.2 - atilde)) =
        (let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
         let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
         let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
         ⟪P.stageGlobalGradV center γ st.1 st.2 -
           P.osfmEpochAnchorGradV center γ x st.1 st.2, st.1 - vt⟫ +
         (st.2 - atilde) * (P.osfmEpochAnchorGradAlpha center γ x st.1 st.2 -
           P.stageGlobalGradAlpha center γ st.1 st.2)) := fun x => by
      simp only [osfmEpochIter_update_of_le center γ η ω v₀ α₀ e x e.1 le_rfl,
        osfmVirtualVTilde_update_of_le center γ η ω v₀ α₀ e x e.1 le_rfl,
        osfmVirtualAlphaTilde_update_of_le center γ η ω v₀ α₀ e x e.1 le_rfl, Function.update_self]
      ring
    simp_rw [hsimp]
    set st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
    set vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
    set atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
    rw [pmfExp_add, ← inner_pmfExpVec_left, pmfExpVec_sub, pmfExpVec_const,
      osfm_anchorGradV_unbiased hA center γ hI st.1 st.2, sub_self, inner_zero_left, zero_add,
      pmfExp_const_mul, pmfExp_sub, osfm_anchorGradAlpha_unbiased hA center γ hI st.1 st.2,
      pmfExp_const, sub_self, mul_zero]
  simp_rw [hinner, pmfExp_zero]

/-- Shared expectation wrapper turning any per-epoch anchor-gradient variance ceiling `V_anc` into
a one-stage OSFM bound for arbitrary random `(v(ω), α(ω))`. -/
private theorem osfm_one_stage_expect_of_var {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ V_anc : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (η G : ℝ) {E I : ℕ}
    (hE : 1 ≤ E) (hI : 1 ≤ I) (hη : 0 < η)
    (hstep : η * (P.K : ℝ) * (I : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (v₀ : V) (α₀ : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀)
    (hvarV : ∀ v α, pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => ‖P.osfmEpochAnchorGradV center (2 * (ℓ : ℝ)) ω v α -
        P.stageGlobalGradV center (2 * (ℓ : ℝ)) v α‖ ^ 2) ≤ V_anc)
    (hvarα : ∀ v α, pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => (P.osfmEpochAnchorGradAlpha center (2 * (ℓ : ℝ)) ω v α -
        P.stageGlobalGradAlpha center (2 * (ℓ : ℝ)) v α) ^ 2) ≤ V_anc)
    (vRand : (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) → V)
    (αRand : (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) → ℝ) :
    pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
      let out := P.osfmAvgOutput center (2 * (ℓ : ℝ)) η ω v₀ α₀
      P.stageGlobalObj center (2 * (ℓ : ℝ)) out.1 (αRand ω) -
        P.stageGlobalObj center (2 * (ℓ : ℝ)) (vRand ω) out.2) ≤
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) *
        pmfExp (P.osfmStageNoisePMF E I hA.hMG)
          (fun ω => ‖v₀ - vRand ω‖ ^ 2 + (α₀ - αRand ω) ^ 2) +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      3 * (η * (P.K : ℝ) * (I : ℝ)) * V_anc := by
  set γ : ℝ := 2 * (ℓ : ℝ)
  set τ : ℝ := η * (P.K : ℝ) * (I : ℝ)
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hτ : 0 < τ := by positivity
  have hpt : ∀ ω,
      (let out := P.osfmAvgOutput center γ η ω v₀ α₀
       P.stageGlobalObj center γ out.1 (αRand ω) - P.stageGlobalObj center γ (vRand ω) out.2) ≤
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) * (‖v₀ - vRand ω‖ ^ 2 + (α₀ - αRand ω) ^ 2) +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      ((E : ℝ)⁻¹) * ∑ e : Fin E,
        (let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
         let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
         let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
         let g0v := P.stageGlobalGradV center γ st.1 st.2
         let G0v := P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2
         let g0α := P.stageGlobalGradAlpha center γ st.1 st.2
         let G0α := P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2
         (3 * τ / 2) * ‖G0v - g0v‖ ^ 2 + (3 * τ / 2) * (G0α - g0α) ^ 2 +
           (⟪g0v - G0v, st.1 - vt⟫ + (G0α - g0α) * (st.2 - atilde))) := fun ω => by
    have h := osfm_one_stage_pointwise hA center η G hE hI hη hstep v₀ (vRand ω) α₀ (αRand ω) hG ω
    simpa only [add_assoc] using h
  refine le_trans (pmfExp_mono _ hpt) ?_
  simp only [pmfExp_add, pmfExp_const_mul, pmfExp_const, pmfExp_sum]
  have hepoch_var : ∀ e : Fin E,
      pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
        let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
        let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
        let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
        let g0v := P.stageGlobalGradV center γ st.1 st.2
        let G0v := P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2
        let g0α := P.stageGlobalGradAlpha center γ st.1 st.2
        let G0α := P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2
        (3 * τ / 2) * ‖G0v - g0v‖ ^ 2 + (3 * τ / 2) * (G0α - g0α) ^ 2 +
          (⟪g0v - G0v, st.1 - vt⟫ + (G0α - g0α) * (st.2 - atilde))) ≤
      3 * τ * V_anc := fun e => by
    simp only [pmfExp_add, pmfExp_const_mul,
      osfm_stage_martingale_eq_zero hA center γ η hI v₀ α₀ e, add_zero]
    have hv : pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
        let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
        ‖P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2 -
          P.stageGlobalGradV center γ st.1 st.2‖ ^ 2) ≤ V_anc := by
      rw [P.osfmStageNoisePMF_eq, pmfExp_pi_cond_update _ e]
      calc pmfExp (Cslib.Probability.PMF.pi fun _ : Fin E => P.osfmEpochDist I hA.hMG) (fun ω =>
              pmfExp (P.osfmEpochDist I hA.hMG) (fun x =>
                let st := P.osfmEpochIter center γ η (Function.update ω e x) v₀ α₀ e.1
                ‖P.osfmEpochAnchorGradV center γ (Function.update ω e x e) st.1 st.2 -
                  P.stageGlobalGradV center γ st.1 st.2‖ ^ 2))
          ≤ pmfExp (Cslib.Probability.PMF.pi fun _ : Fin E => P.osfmEpochDist I hA.hMG)
              (fun _ => V_anc) := by
            refine pmfExp_mono _ fun ω => ?_
            have hupd : ∀ x,
                (let st := P.osfmEpochIter center γ η (Function.update ω e x) v₀ α₀ e.1
                 ‖P.osfmEpochAnchorGradV center γ (Function.update ω e x e) st.1 st.2 -
                   P.stageGlobalGradV center γ st.1 st.2‖ ^ 2) =
                ‖P.osfmEpochAnchorGradV center γ x
                  (P.osfmEpochIter center γ η ω v₀ α₀ e.1).1
                  (P.osfmEpochIter center γ η ω v₀ α₀ e.1).2 -
                 P.stageGlobalGradV center γ
                  (P.osfmEpochIter center γ η ω v₀ α₀ e.1).1
                  (P.osfmEpochIter center γ η ω v₀ α₀ e.1).2‖ ^ 2 := fun x => by
              simp only [osfmEpochIter_update_of_le center γ η ω v₀ α₀ e x e.1 le_rfl,
                Function.update_self]
            simp_rw [hupd]
            exact hvarV _ _
        _ = V_anc := pmfExp_const _ _
    have hα : pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
        let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
        (P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2 -
          P.stageGlobalGradAlpha center γ st.1 st.2) ^ 2) ≤ V_anc := by
      rw [P.osfmStageNoisePMF_eq, pmfExp_pi_cond_update _ e]
      calc pmfExp (Cslib.Probability.PMF.pi fun _ : Fin E => P.osfmEpochDist I hA.hMG) (fun ω =>
              pmfExp (P.osfmEpochDist I hA.hMG) (fun x =>
                let st := P.osfmEpochIter center γ η (Function.update ω e x) v₀ α₀ e.1
                (P.osfmEpochAnchorGradAlpha center γ (Function.update ω e x e) st.1 st.2 -
                  P.stageGlobalGradAlpha center γ st.1 st.2) ^ 2))
          ≤ pmfExp (Cslib.Probability.PMF.pi fun _ : Fin E => P.osfmEpochDist I hA.hMG)
              (fun _ => V_anc) := by
            refine pmfExp_mono _ fun ω => ?_
            have hupd : ∀ x,
                (let st := P.osfmEpochIter center γ η (Function.update ω e x) v₀ α₀ e.1
                 (P.osfmEpochAnchorGradAlpha center γ (Function.update ω e x e) st.1 st.2 -
                   P.stageGlobalGradAlpha center γ st.1 st.2) ^ 2) =
                (P.osfmEpochAnchorGradAlpha center γ x
                  (P.osfmEpochIter center γ η ω v₀ α₀ e.1).1
                  (P.osfmEpochIter center γ η ω v₀ α₀ e.1).2 -
                 P.stageGlobalGradAlpha center γ
                  (P.osfmEpochIter center γ η ω v₀ α₀ e.1).1
                  (P.osfmEpochIter center γ η ω v₀ α₀ e.1).2) ^ 2 := fun x => by
              simp only [osfmEpochIter_update_of_le center γ η ω v₀ α₀ e x e.1 le_rfl,
                Function.update_self]
            simp_rw [hupd]
            exact hvarα _ _
        _ = V_anc := pmfExp_const _ _
    nlinarith
  have hsum_var : (E : ℝ)⁻¹ * ∑ e : Fin E,
      pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
        let st := P.osfmEpochIter center γ η ω v₀ α₀ e.1
        let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e.1
        let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e.1
        let g0v := P.stageGlobalGradV center γ st.1 st.2
        let G0v := P.osfmEpochAnchorGradV center γ (ω e) st.1 st.2
        let g0α := P.stageGlobalGradAlpha center γ st.1 st.2
        let G0α := P.osfmEpochAnchorGradAlpha center γ (ω e) st.1 st.2
        (3 * τ / 2) * ‖G0v - g0v‖ ^ 2 + (3 * τ / 2) * (G0α - g0α) ^ 2 +
          (⟪g0v - G0v, st.1 - vt⟫ + (G0α - g0α) * (st.2 - atilde))) ≤
      3 * τ * V_anc := by
    calc (E : ℝ)⁻¹ * ∑ e : Fin E, _
        ≤ (E : ℝ)⁻¹ * ∑ _e : Fin E, (3 * τ * V_anc) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hepoch_var e)
            (inv_nonneg.mpr hEpos.le)
      _ = 3 * τ * V_anc := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hEpos.ne']
  simp only [pmfExp_add, pmfExp_const_mul] at hsum_var
  linarith

/-- General one-stage OSFM convergence bound for all `1 ≤ M ≤ G₀` with random comparison pair
`(v(ω), α(ω))` and within-group client heterogeneity `D_in`, capturing the exact finite-population
client-sampling variance term `3 η I finPopFactor G₀ M D_in²`. -/
theorem osfm_one_stage_general_random {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ D_in : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (hD : IntraGroupHeterogeneity P D_in) (center : V) (η G : ℝ) {E I : ℕ}
    (hE : 1 ≤ E) (hI : 1 ≤ I) (hη : 0 < η)
    (hstep : η * (P.K : ℝ) * (I : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (v₀ : V) (α₀ : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀)
    (vRand : (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) → V)
    (αRand : (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) → ℝ) :
    pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
      let out := P.osfmAvgOutput center (2 * (ℓ : ℝ)) η ω v₀ α₀
      P.stageGlobalObj center (2 * (ℓ : ℝ)) out.1 (αRand ω) -
        P.stageGlobalObj center (2 * (ℓ : ℝ)) (vRand ω) out.2) ≤
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) *
        pmfExp (P.osfmStageNoisePMF E I hA.hMG)
          (fun ω => ‖v₀ - vRand ω‖ ^ 2 + (α₀ - αRand ω) ^ 2) +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      3 * η * σ ^ 2 / (P.M : ℝ) +
      3 * η * (I : ℝ) * finPopFactor P.G₀ P.M * D_in ^ 2 := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have h := osfm_one_stage_expect_of_var hA center η G hE hI hη hstep v₀ α₀ hG
    (fun v α => osfm_anchorGradV_var_le_general hA hD center (2 * (ℓ : ℝ)) hI v α)
    (fun v α => osfm_anchorGradAlpha_var_le_general hA hD center (2 * (ℓ : ℝ)) hI v α)
    vRand αRand
  have hcalc : 3 * (η * (P.K : ℝ) * (I : ℝ)) *
      (σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) + finPopFactor P.G₀ P.M * D_in ^ 2 / (P.K : ℝ)) =
      3 * η * σ ^ 2 / (P.M : ℝ) + 3 * η * (I : ℝ) * finPopFactor P.G₀ P.M * D_in ^ 2 := by
    field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  linarith

/-- General one-stage OSFM convergence bound for fixed `(v, α)` and any `1 ≤ M ≤ G₀`. -/
theorem osfm_one_stage_general {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ D_in : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (hD : IntraGroupHeterogeneity P D_in) (center : V) (η G : ℝ) {E I : ℕ}
    (hE : 1 ≤ E) (hI : 1 ≤ I) (hη : 0 < η)
    (hstep : η * (P.K : ℝ) * (I : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (v₀ v : V) (α₀ α : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀) :
    pmfExpInf (P.osfmOutputPMF center (2 * (ℓ : ℝ)) η E I hA.hMG v₀ α₀)
      (fun out => P.stageGlobalObj center (2 * (ℓ : ℝ)) out.1 α -
        P.stageGlobalObj center (2 * (ℓ : ℝ)) v out.2) ≤
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) * (‖v₀ - v‖ ^ 2 + (α₀ - α) ^ 2) +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      3 * η * σ ^ 2 / (P.M : ℝ) +
      3 * η * (I : ℝ) * finPopFactor P.G₀ P.M * D_in ^ 2 := by
  rw [P.pmfExpInf_osfmOutputPMF]
  simpa only [pmfExp_const] using
    osfm_one_stage_general_random hA hD center η G hE hI hη hstep v₀ α₀ hG (fun _ => v) (fun _ => α)

/-- Lemma 3 / Lemma 5 (`lem:one_stage_codaplus`, `main.tex:891-900, 1613-1670`) in full-group
participation (`M = G₀`, requiring no intra-group heterogeneity assumption) with arbitrary random
comparison point `(v(ω), α(ω))`. -/
theorem osfm_one_stage_fullGroup_random {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (hfull : P.M = P.G₀)
    (center : V) (η G : ℝ) {E I : ℕ}
    (hE : 1 ≤ E) (hI : 1 ≤ I) (hη : 0 < η)
    (hstep : η * (P.K : ℝ) * (I : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (v₀ : V) (α₀ : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀)
    (vRand : (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) → V)
    (αRand : (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) → ℝ) :
    pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
      let out := P.osfmAvgOutput center (2 * (ℓ : ℝ)) η ω v₀ α₀
      P.stageGlobalObj center (2 * (ℓ : ℝ)) out.1 (αRand ω) -
        P.stageGlobalObj center (2 * (ℓ : ℝ)) (vRand ω) out.2) ≤
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) *
        pmfExp (P.osfmStageNoisePMF E I hA.hMG)
          (fun ω => ‖v₀ - vRand ω‖ ^ 2 + (α₀ - αRand ω) ^ 2) +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      3 * η * σ ^ 2 / (P.M : ℝ) := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have h := osfm_one_stage_expect_of_var hA center η G hE hI hη hstep v₀ α₀ hG
    (fun v α => osfm_anchorGradV_var_le_fullGroup hA hfull center (2 * (ℓ : ℝ)) hI v α)
    (fun v α => osfm_anchorGradAlpha_var_le_fullGroup hA hfull center (2 * (ℓ : ℝ)) hI v α)
    vRand αRand
  have hcalc : 3 * (η * (P.K : ℝ) * (I : ℝ)) * (σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))) =
      3 * η * σ ^ 2 / (P.M : ℝ) := by
    field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  linarith

/-- Lemma 3 / Lemma 5 (`lem:one_stage_codaplus`, `main.tex:891-900, 1613-1670`) for fixed `(v, α)`
under full-group participation (`M = G₀`). -/
theorem osfm_one_stage_fullGroup {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (hfull : P.M = P.G₀)
    (center : V) (η G : ℝ) {E I : ℕ}
    (hE : 1 ≤ E) (hI : 1 ≤ I) (hη : 0 < η)
    (hstep : η * (P.K : ℝ) * (I : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (v₀ v : V) (α₀ α : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀) :
    pmfExpInf (P.osfmOutputPMF center (2 * (ℓ : ℝ)) η E I hA.hMG v₀ α₀)
      (fun out => P.stageGlobalObj center (2 * (ℓ : ℝ)) out.1 α -
        P.stageGlobalObj center (2 * (ℓ : ℝ)) v out.2) ≤
      (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) * (‖v₀ - v‖ ^ 2 + (α₀ - α) ^ 2) +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      3 * η * σ ^ 2 / (P.M : ℝ) := by
  rw [P.pmfExpInf_osfmOutputPMF]
  simpa only [pmfExp_const] using
    osfm_one_stage_fullGroup_random hA hfull center η G hE hI hη hstep v₀ α₀ hG
      (fun _ => v) (fun _ => α)

/-- Expected stage duality gap bound (`main.tex:1705-1725`) obtained by instantiating
`osfm_one_stage_fullGroup_random` at random best responses `(v̂_s(ᾱ), α̂_s(v̄))` and applying
Lemma `lem:Yan1`. -/
theorem osfm_one_stage_gap_fullGroup {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (hfull : P.M = P.G₀)
    (center : V) (η G : ℝ) {E I : ℕ}
    (hE : 1 ≤ E) (hI : 1 ≤ I) (hη : 0 < η)
    (hstep : η * (P.K : ℝ) * (I : ℝ) * (9 * (ℓ : ℝ) + 9 * (ℓ : ℝ) ^ 2 / μ₂) ≤ 1)
    (v₀ : V) (α₀ : ℝ)
    (hG : OsfmStageGradBound P center (2 * (ℓ : ℝ)) η E I G v₀ α₀) :
    let γ := 2 * (ℓ : ℝ)
    let T := (E : ℝ) * (P.K : ℝ) * (I : ℝ)
    (1 - 4 / (η * T * μ₂)) *
      pmfExpInf (P.osfmOutputPMF center γ η E I hA.hMG v₀ α₀)
        (fun out => FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ) out.1 out.2) ≤
      (4 / (η * T * μ₂)) *
        FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ) v₀ α₀ +
      (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) + 3 * (ℓ : ℝ) / 2) *
        36 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * G ^ 2 +
      3 * η * σ ^ 2 / (P.M : ℝ) := by
  intro γ T
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hTpos : 0 < T := by positivity
  have hμpos := hA.hμ2_pos
  let vRand : (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) → V := fun ω =>
    (hA.best_v_stage_exists center (P.osfmAvgOutput center γ η ω v₀ α₀).2).choose
  let αRand : (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) → ℝ := fun ω =>
    (hA.best_alpha_exists (P.osfmAvgOutput center γ η ω v₀ α₀).1).choose
  have hvRand : ∀ ω, IsMinOn (fun v => P.stageGlobalObj center γ v
      (P.osfmAvgOutput center γ η ω v₀ α₀).2) Set.univ (vRand ω) :=
    fun ω => (hA.best_v_stage_exists center (P.osfmAvgOutput center γ η ω v₀ α₀).2).choose_spec
  have hαRand : ∀ ω, IsMaxOn (P.stageGlobalObj center γ
      (P.osfmAvgOutput center γ η ω v₀ α₀).1) Set.univ (αRand ω) := fun ω a _ => by
    change P.stageGlobalObj center γ (P.osfmAvgOutput center γ η ω v₀ α₀).1 a ≤
      P.stageGlobalObj center γ (P.osfmAvgOutput center γ η ω v₀ α₀).1 (αRand ω)
    rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq]
    exact add_le_add_left
      ((hA.best_alpha_exists (P.osfmAvgOutput center γ η ω v₀ α₀).1).choose_spec (Set.mem_univ a))
      ((γ / 2) * ‖(P.osfmAvgOutput center γ η ω v₀ α₀).1 - center‖ ^ 2)
  have hgap_eq : ∀ ω,
      P.stageGlobalObj center γ (P.osfmAvgOutput center γ η ω v₀ α₀).1 (αRand ω) -
        P.stageGlobalObj center γ (vRand ω) (P.osfmAvgOutput center γ η ω v₀ α₀).2 =
      FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ)
        (P.osfmAvgOutput center γ η ω v₀ α₀).1 (P.osfmAvgOutput center γ η ω v₀ α₀).2 := fun ω =>
    (FederatedMinimaxObj.minimaxGap_eq_of_extr (hαRand ω) (hvRand ω)).symm
  have hmain := osfm_one_stage_fullGroup_random hA hfull center η G hE hI hη hstep v₀ α₀ hG
    vRand αRand
  change pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
      P.stageGlobalObj center γ (P.osfmAvgOutput center γ η ω v₀ α₀).1 (αRand ω) -
        P.stageGlobalObj center γ (vRand ω) (P.osfmAvgOutput center γ η ω v₀ α₀).2) ≤ _ at hmain
  simp_rw [hgap_eq] at hmain
  have hyan : ∀ ω, ‖v₀ - vRand ω‖ ^ 2 + (α₀ - αRand ω) ^ 2 ≤
      (4 / μ₂) * (FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ) v₀ α₀ +
        FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ)
          (P.osfmAvgOutput center γ η ω v₀ α₀).1 (P.osfmAvgOutput center γ η ω v₀ α₀).2) :=
    fun ω => by
      have hsq : (α₀ - αRand ω) ^ 2 = (αRand ω - α₀) ^ 2 := by ring
      rw [norm_sub_rev v₀ (vRand ω), hsq]
      exact yan_lemma1_stageGap hA center v₀ (P.osfmAvgOutput center γ η ω v₀ α₀).1 (vRand ω)
        α₀ (P.osfmAvgOutput center γ η ω v₀ α₀).2 (αRand ω) (hvRand ω) (hαRand ω)
  have hyan_exp : pmfExp (P.osfmStageNoisePMF E I hA.hMG)
        (fun ω => ‖v₀ - vRand ω‖ ^ 2 + (α₀ - αRand ω) ^ 2) ≤
      (4 / μ₂) * (FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ) v₀ α₀ +
        pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
          FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ)
            (P.osfmAvgOutput center γ η ω v₀ α₀).1 (P.osfmAvgOutput center γ η ω v₀ α₀).2)) := by
    have h1 := pmfExp_mono (P.osfmStageNoisePMF E I hA.hMG) hyan
    simpa only [pmfExp_const_mul, pmfExp_add, pmfExp_const] using h1
  have hcoef : (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) * (4 / μ₂) = 4 / (η * T * μ₂) := by
    simp only [T]
    field_simp [hη.ne', hEpos.ne', hKpos.ne', hIpos.ne', hμpos.ne']
  rw [P.pmfExpInf_osfmOutputPMF]
  have hmul : (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ))) *
        pmfExp (P.osfmStageNoisePMF E I hA.hMG)
          (fun ω => ‖v₀ - vRand ω‖ ^ 2 + (α₀ - αRand ω) ^ 2) ≤
      (4 / (η * T * μ₂)) * (FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ) v₀ α₀ +
        pmfExp (P.osfmStageNoisePMF E I hA.hMG) (fun ω =>
          FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center γ)
            (P.osfmAvgOutput center γ η ω v₀ α₀).1 (P.osfmAvgOutput center γ η ω v₀ α₀).2)) := by
    rw [← hcoef, mul_assoc (1 / (η * (E : ℝ) * (P.K : ℝ) * (I : ℝ)))]
    exact mul_le_mul_of_nonneg_left hyan_exp (by positivity)
  linarith

end OneStageLemma

end Papers.arxiv_2601_01649
