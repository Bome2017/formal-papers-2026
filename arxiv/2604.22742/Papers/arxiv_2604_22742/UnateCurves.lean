module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.UnateBasics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Monotonic Threshold Curves, Random Minors, and Boundary Linearity

This module formalizes Appendix D.1–D.2 (`appendix/s.unate.tex`) and Section 5.2
(`monotonicity/s.unate.tex`) curve machinery of arXiv:2604.22742:

* `MonoCurve`, `unate_level_curve` (**Lemma D.2**), `monoCurve_length_le_two`
  (**Observation D.3**), `monoCurve_exists_uniform_subseq` (**Theorem D.4**)
* `regions_to_curve` (**Lemma 5.5**)
* `concatVec`, `unate_random_minor` (**Lemma D.5**), `boundary_is_line` (**Lemma D.7**),
  `sign_symmetric_minors` (**Claim 5.6**)
-/

public section

open scoped BigOperators
open MeasureTheory Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Monotonic Curves Parametrized by `s = (p + q) / 2` (Lemmas D.2, D.3, and 5.5) -/

/-- A monotonic curve `T` from `(0, 0)` to `(1, 1)` in `[0, 1]^2`, canonically parametrized by
`s = (p + q) / 2 ∈ [0, 1]`: `s ↦ (p s, 2s - p s)` with both `p` and `q(s) = 2s - p s`
non-decreasing on `[0, 1]`. -/
@[ext]
structure MonoCurve where
  /-- First coordinate `p(s)` at diagonal parameter `s = (p + q) / 2 ∈ [0, 1]`. -/
  p : ℝ → ℝ
  /-- `p` is non-decreasing on `[0, 1]`. -/
  p_mono : MonotoneOn p (Set.Icc 0 1)
  /-- `q(s) = 2s - p(s)` is non-decreasing on `[0, 1]`. -/
  q_mono : MonotoneOn (fun s => 2 * s - p s) (Set.Icc 0 1)
  /-- Starts at `(0, 0)`. -/
  p_zero : p 0 = 0
  /-- Ends at `(1, 1)`. -/
  p_one : p 1 = 1

/-- Second coordinate `q(s) = 2s - p(s)` of a `MonoCurve`. -/
@[expose] def MonoCurve.q (T : MonoCurve) (s : ℝ) : ℝ := 2 * s - T.p s

theorem MonoCurve.q_eq (T : MonoCurve) (s : ℝ) : T.q s = 2 * s - T.p s := rfl

/-- Point `(p(s), q(s)) ∈ [0, 1]^2` on `T`. -/
@[expose] def MonoCurve.pt (T : MonoCurve) (s : ℝ) : ℝ × ℝ := (T.p s, T.q s)

theorem MonoCurve.pt_eq (T : MonoCurve) (s : ℝ) : T.pt s = (T.p s, T.q s) := rfl

/-- `P ∈ [0, 1]^2` lies strictly above-left of `T` (same side as `(0, 1)`). -/
@[expose] def MonoCurve.lt (P : ℝ × ℝ) (T : MonoCurve) : Prop :=
  P.1 < T.p ((P.1 + P.2) / 2)

theorem MonoCurve.lt_iff (P : ℝ × ℝ) (T : MonoCurve) :
    MonoCurve.lt P T ↔ P.1 < T.p ((P.1 + P.2) / 2) := Iff.rfl

/-- `P ∈ [0, 1]^2` lies strictly below-right of `T` (same side as `(1, 0)`). -/
@[expose] def MonoCurve.gt (P : ℝ × ℝ) (T : MonoCurve) : Prop :=
  T.p ((P.1 + P.2) / 2) < P.1

theorem MonoCurve.gt_iff (P : ℝ × ℝ) (T : MonoCurve) :
    MonoCurve.gt P T ↔ T.p ((P.1 + P.2) / 2) < P.1 := Iff.rfl

/-- `P ∈ [0, 1]^2` lies on `T`. -/
@[expose] def MonoCurve.mem (P : ℝ × ℝ) (T : MonoCurve) : Prop :=
  P.1 = T.p ((P.1 + P.2) / 2)

theorem MonoCurve.mem_iff (P : ℝ × ℝ) (T : MonoCurve) :
    MonoCurve.mem P T ↔ P.1 = T.p ((P.1 + P.2) / 2) := Iff.rfl

theorem MonoCurve.p_mem_Icc (T : MonoCurve) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    T.p s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨T.p_zero ▸ T.p_mono ⟨le_rfl, zero_le_one⟩ hs hs.1,
   T.p_one ▸ T.p_mono hs ⟨zero_le_one, le_rfl⟩ hs.2⟩

theorem MonoCurve.q_mem_Icc (T : MonoCurve) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    T.q s ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : T.q 0 = 0 := by simp [MonoCurve.q, T.p_zero]
  have h1 : T.q 1 = 1 := by simp [MonoCurve.q, T.p_one]; norm_num
  exact ⟨h0 ▸ T.q_mono ⟨le_rfl, zero_le_one⟩ hs hs.1,
    h1 ▸ T.q_mono hs ⟨zero_le_one, le_rfl⟩ hs.2⟩

theorem MonoCurve.lipschitz_p (T : MonoCurve) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : |T.p s - T.p t| ≤ 2 * |s - t| := by
  rcases le_total s t with hst | hts
  · have hp := T.p_mono hs ht hst
    have hq := T.q_mono hs ht hst
    rw [abs_of_nonpos (sub_nonpos.2 hp), abs_of_nonpos (sub_nonpos.2 hst)]; linarith
  · have hp := T.p_mono ht hs hts
    have hq := T.q_mono ht hs hts
    rw [abs_of_nonneg (sub_nonneg.2 hp), abs_of_nonneg (sub_nonneg.2 hts)]; linarith

theorem MonoCurve.lt_of_lt_gt {T : MonoCurve} {A P : ℝ × ℝ}
    (hA : A.1 ∈ Set.Icc (0 : ℝ) 1 ∧ A.2 ∈ Set.Icc (0 : ℝ) 1)
    (hP : P.1 ∈ Set.Icc (0 : ℝ) 1 ∧ P.2 ∈ Set.Icc (0 : ℝ) 1)
    (hAT : T.mem A) (h1 : P.1 < A.1) (h2 : A.2 < P.2) : MonoCurve.lt P T := by
  have hsA : (A.1 + A.2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hA.1.1, hA.2.1], by linarith [hA.1.2, hA.2.2]⟩
  have hsP : (P.1 + P.2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hP.1.1, hP.2.1], by linarith [hP.1.2, hP.2.2]⟩
  dsimp only [MonoCurve.lt]
  rcases le_total ((A.1 + A.2) / 2) ((P.1 + P.2) / 2) with hle | hle
  · have := T.p_mono hsA hsP hle; rw [← hAT] at this; linarith
  · have := T.q_mono hsP hsA hle; dsimp only at this; rw [← hAT] at this; linarith

theorem MonoCurve.gt_of_gt_lt {T : MonoCurve} {A P : ℝ × ℝ}
    (hA : A.1 ∈ Set.Icc (0 : ℝ) 1 ∧ A.2 ∈ Set.Icc (0 : ℝ) 1)
    (hP : P.1 ∈ Set.Icc (0 : ℝ) 1 ∧ P.2 ∈ Set.Icc (0 : ℝ) 1)
    (hAT : T.mem A) (h1 : A.1 < P.1) (h2 : P.2 < A.2) : MonoCurve.gt P T := by
  have hsA : (A.1 + A.2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hA.1.1, hA.2.1], by linarith [hA.1.2, hA.2.2]⟩
  have hsP : (P.1 + P.2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hP.1.1, hP.2.1], by linarith [hP.1.2, hP.2.2]⟩
  dsimp only [MonoCurve.gt]
  rcases le_total ((P.1 + P.2) / 2) ((A.1 + A.2) / 2) with hle | hle
  · have := T.p_mono hsP hsA hle; rw [← hAT] at this; linarith
  · have := T.q_mono hsA hsP hle; dsimp only at this; rw [← hAT] at this; linarith

/-- **Observation D.3** (`appendix/s.unate.tex:106-117`): every monotonic curve in `[0, 1]^2`
has total polygonal variation (arc length) at most `2`. -/
theorem monoCurve_length_le_two (T : MonoCurve) {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (htm : t ⟨m, by omega⟩ = 1) (ht_mono : Monotone t) :
    ∑ k : Fin m,
      Real.sqrt ((T.p (t k.succ) - T.p (t k.castSucc)) ^ 2 +
        (T.q (t k.succ) - T.q (t k.castSucc)) ^ 2) ≤ 2 := by
  have htI (j : Fin (m + 1)) : t j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht0 ▸ ht_mono (Fin.zero_le j), htm ▸ ht_mono (Fin.le_last j)⟩
  calc ∑ k : Fin m,
          Real.sqrt ((T.p (t k.succ) - T.p (t k.castSucc)) ^ 2 +
            (T.q (t k.succ) - T.q (t k.castSucc)) ^ 2)
      ≤ ∑ k : Fin m, ((T.p (t k.succ) - T.p (t k.castSucc)) +
            (T.q (t k.succ) - T.q (t k.castSucc))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hle : t k.castSucc ≤ t k.succ := ht_mono (by simp [Fin.le_def])
        have hdp : 0 ≤ T.p (t k.succ) - T.p (t k.castSucc) :=
          sub_nonneg.2 (T.p_mono (htI _) (htI _) hle)
        have hdq : 0 ≤ T.q (t k.succ) - T.q (t k.castSucc) :=
          sub_nonneg.2 (T.q_mono (htI _) (htI _) hle)
        have hsq : (T.p (t k.succ) - T.p (t k.castSucc)) ^ 2 +
            (T.q (t k.succ) - T.q (t k.castSucc)) ^ 2 ≤
            ((T.p (t k.succ) - T.p (t k.castSucc)) +
              (T.q (t k.succ) - T.q (t k.castSucc))) ^ 2 := by
          nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg hdp hdq))
    _ = ∑ k : Fin m, (2 * t k.succ - 2 * t k.castSucc) :=
        Finset.sum_congr rfl fun k _ => by dsimp only [MonoCurve.q]; ring
    _ = 2 * t ⟨m, by omega⟩ - 2 * t 0 := by
        have htel : ∀ (k : ℕ) (g : Fin (k + 1) → ℝ),
            ∑ j : Fin k, (g j.succ - g j.castSucc) = g ⟨k, by omega⟩ - g 0 := by
          intro k
          induction k with
          | zero => intro g; simp
          | succ k ih =>
            intro g
            rw [Fin.sum_univ_castSucc]
            have hsc (j : Fin k) : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
            simp_rw [hsc]
            rw [ih (fun j => g j.castSucc)]
            have h1 : g ⟨k + 1, by omega⟩ = g (Fin.last k).succ := by congr 1
            have h2 : g (⟨k, by omega⟩ : Fin (k + 1)).castSucc = g (Fin.last k).castSucc := by
              congr 1
            have h0 : g (Fin.castSucc (0 : Fin (k + 1))) = g 0 := by congr 1
            rw [h1, h2, h0]; ring
        exact htel m (fun j => 2 * t j)
    _ = 2 := by rw [ht0, htm]; ring

private theorem unate_level_exists_p {n : ℕ} {f : (Fin n → Bool) → Bool} (_hf : IsUnate f)
    {ε : ℝ} (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p ∈ Set.Icc (max 0 (2 * s - 1)) (min 1 (2 * s)),
      (p = max 0 (2 * s - 1) ∧ ε ≤ unateExpect f (max 0 (2 * s - 1)) (2 * s - max 0 (2 * s - 1))) ∨
      (p = min 1 (2 * s) ∧ unateExpect f (min 1 (2 * s)) (2 * s - min 1 (2 * s)) ≤ ε) ∨
      (max 0 (2 * s - 1) < p ∧ p < min 1 (2 * s) ∧ unateExpect f p (2 * s - p) = ε) := by
  have hab : max 0 (2 * s - 1) ≤ min 1 (2 * s) :=
    max_le (le_min zero_le_one (mul_nonneg zero_le_two hs.1))
      (le_min (sub_le_iff_le_add.2 (by rw [two_mul]; exact add_le_add hs.2 hs.2))
        (sub_le_self _ zero_le_one))
  have hcont : Continuous (fun p : ℝ => unateExpect f p (2 * s - p)) := by
    simp only [unateExpect_eq_prodAverage, prodAverage_eq_sum, prodWeight_eq_prod, unateParam_apply]
    have hterm (x : Fin n → Bool) :
        Continuous (fun p : ℝ => (∏ i : Fin n,
          if x i = true then (if i ∈ domUp f then p else 2 * s - p)
          else 1 - (if i ∈ domUp f then p else 2 * s - p)) * boolReal f x) := by
      refine Continuous.mul ?_ continuous_const
      have hp : ∀ t : Finset (Fin n), Continuous (fun p : ℝ => ∏ i ∈ t,
          if x i = true then (if i ∈ domUp f then p else 2 * s - p)
          else 1 - (if i ∈ domUp f then p else 2 * s - p)) := fun t => by
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i t hi ih =>
          simp_rw [Finset.prod_insert hi]
          refine Continuous.mul ?_ ih
          by_cases hx : x i = true <;> by_cases hup : i ∈ domUp f <;>
            simp only [hx, hup, ↓reduceIte]
          · exact continuous_id
          · exact continuous_const.sub continuous_id
          · exact continuous_const.sub continuous_id
          · exact continuous_const.sub (continuous_const.sub continuous_id)
      exact hp Finset.univ
    have hs' : ∀ u : Finset (Fin n → Bool), Continuous (fun p : ℝ => ∑ x ∈ u, (∏ i : Fin n,
        if x i = true then (if i ∈ domUp f then p else 2 * s - p)
        else 1 - (if i ∈ domUp f then p else 2 * s - p)) * boolReal f x) := fun u => by
      induction u using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert x u hx ih => simp_rw [Finset.sum_insert hx]; exact (hterm x).add ih
    exact hs' Finset.univ
  by_cases h1 : ε ≤ unateExpect f (max 0 (2 * s - 1)) (2 * s - max 0 (2 * s - 1))
  · exact ⟨max 0 (2 * s - 1), ⟨le_rfl, hab⟩, Or.inl ⟨rfl, h1⟩⟩
  · by_cases h2 : unateExpect f (min 1 (2 * s)) (2 * s - min 1 (2 * s)) ≤ ε
    · exact ⟨min 1 (2 * s), ⟨hab, le_rfl⟩, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
    · have h1' : unateExpect f (max 0 (2 * s - 1)) (2 * s - max 0 (2 * s - 1)) < ε :=
        lt_of_not_ge h1
      have h2' : ε < unateExpect f (min 1 (2 * s)) (2 * s - min 1 (2 * s)) :=
        lt_of_not_ge h2
      obtain ⟨p, hpI, hpeq⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨h1'.le, h2'.le⟩
      have hpa : max 0 (2 * s - 1) < p :=
        lt_of_le_of_ne hpI.1 fun h => h1'.ne (h ▸ hpeq)
      have hpb : p < min 1 (2 * s) :=
        lt_of_le_of_ne hpI.2 fun h => h2'.ne' (h ▸ hpeq)
      exact ⟨p, hpI, Or.inr (Or.inr ⟨hpa, hpb, hpeq⟩)⟩

private noncomputable def unateLevelP {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f)
    (ε : ℝ) (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc (0 : ℝ) 1 then (unate_level_exists_p hf (ε := ε) s hs).choose else 0

private theorem unateLevelP_spec {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f)
    (ε : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unateLevelP hf ε s ∈ Set.Icc (max 0 (2 * s - 1)) (min 1 (2 * s)) ∧
      ((unateLevelP hf ε s = max 0 (2 * s - 1) ∧
          ε ≤ unateExpect f (max 0 (2 * s - 1)) (2 * s - max 0 (2 * s - 1))) ∨
       (unateLevelP hf ε s = min 1 (2 * s) ∧
          unateExpect f (min 1 (2 * s)) (2 * s - min 1 (2 * s)) ≤ ε) ∨
       (max 0 (2 * s - 1) < unateLevelP hf ε s ∧ unateLevelP hf ε s < min 1 (2 * s) ∧
          unateExpect f (unateLevelP hf ε s) (2 * s - unateLevelP hf ε s) = ε)) := by
  simp only [unateLevelP, hs, ↓reduceDIte]
  exact (unate_level_exists_p hf (ε := ε) s hs).choose_spec

/-- **Lemma D.2** (`appendix/s.unate.tex:78-103`): for every idempotent unate `f` and
`ε ∈ (0, 1)`, the `ε`-level set of `E_{p, q}[f]` (extended horizontally along the bottom/top
edges to `(0, 0)` and `(1, 1)`) forms a monotonic curve `T : MonoCurve` with exact separation
properties above and below `T`. -/
theorem unate_level_curve {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f)
    (hid : IsIdempotent f) {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1) :
    ∃ T : MonoCurve,
      (∀ P : ℝ × ℝ, P.1 ∈ Set.Icc 0 1 → P.2 ∈ Set.Icc 0 1 →
        MonoCurve.lt P T → unateExpect f P.1 P.2 ≤ ε) ∧
      (∀ P : ℝ × ℝ, P.1 ∈ Set.Icc 0 1 → P.2 ∈ Set.Icc 0 1 →
        MonoCurve.gt P T → ε ≤ unateExpect f P.1 P.2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < T.p s → T.p s < 1 → 0 < T.q s → T.q s < 1 →
        unateExpect f (T.p s) (T.q s) = ε) := by
  let a (s : ℝ) : ℝ := max 0 (2 * s - 1)
  let b (s : ℝ) : ℝ := min 1 (2 * s)
  let pFun : ℝ → ℝ := unateLevelP hf ε
  have hp_spec (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      pFun s ∈ Set.Icc (a s) (b s) ∧
        ((pFun s = a s ∧ ε ≤ unateExpect f (a s) (2 * s - a s)) ∨
         (pFun s = b s ∧ unateExpect f (b s) (2 * s - b s) ≤ ε) ∨
         (a s < pFun s ∧ pFun s < b s ∧ unateExpect f (pFun s) (2 * s - pFun s) = ε)) :=
    unateLevelP_spec hf ε hs
  have ha_mono : Monotone a := fun s₁ s₂ h => max_le_max_left 0 (by linarith)
  have hb_mono : Monotone b := fun s₁ s₂ h => min_le_min_left 1 (by linarith)
  have hp_Icc (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      pFun s ∈ Set.Icc (0 : ℝ) 1 ∧ 2 * s - pFun s ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := (hp_spec s hs).1
    exact ⟨⟨(le_max_left 0 _).trans h1.1, h1.2.trans (min_le_left 1 _)⟩,
      ⟨by linarith [h1.2.trans (min_le_right 1 _)],
       by linarith [(le_max_right 0 _).trans h1.1]⟩⟩
  have hp_mono : MonotoneOn pFun (Set.Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    have ⟨hI1, hc1⟩ := hp_spec s₁ hs₁
    have ⟨hI2, hc2⟩ := hp_spec s₂ hs₂
    by_contra hgt; push Not at hgt
    have hnot_a1 : pFun s₁ ≠ a s₁ := fun h => by
      have := ha_mono hlt.le; linarith only [h, hI2.1, hgt, this]
    have hnot_b2 : pFun s₂ ≠ b s₂ := fun h => by
      have := hb_mono hlt.le; linarith only [h, hI1.2, hgt, this]
    have hE1 : unateExpect f (pFun s₁) (2 * s₁ - pFun s₁) ≤ ε := by
      rcases hc1 with ⟨h, _⟩ | ⟨h, hE⟩ | ⟨_, _, hE⟩
      · exact absurd h hnot_a1
      · rwa [h]
      · exact hE.le
    have hE2 : ε ≤ unateExpect f (pFun s₂) (2 * s₂ - pFun s₂) := by
      rcases hc2 with ⟨h, hE⟩ | ⟨h, _⟩ | ⟨_, _, hE⟩
      · rwa [h]
      · exact absurd h hnot_b2
      · exact hE.ge
    have ⟨hp1I, hq1I⟩ := hp_Icc s₁ hs₁
    have ⟨hp2I, hq2I⟩ := hp_Icc s₂ hs₂
    have hstrict : unateExpect f (pFun s₂) (2 * s₂ - pFun s₂) <
        unateExpect f (pFun s₁) (2 * s₁ - pFun s₁) := by
      calc unateExpect f (pFun s₂) (2 * s₂ - pFun s₂)
          ≤ unateExpect f (pFun s₂) (2 * s₁ - pFun s₁) :=
            unateExpect_mono hf hp2I.1 le_rfl hp2I.2 hq1I.1 (by linarith only [hlt, hgt]) hq2I.2
        _ < unateExpect f (pFun s₁) (2 * s₁ - pFun s₁) :=
            unateExpect_strictMono_p hf hid hq1I.1 hq1I.2 hp2I hp1I hgt
    linarith only [hE1, hE2, hstrict]
  have hq_mono : MonotoneOn (fun s => 2 * s - pFun s) (Set.Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    have ⟨hI1, hc1⟩ := hp_spec s₁ hs₁
    have ⟨hI2, hc2⟩ := hp_spec s₂ hs₂
    by_contra hgt; push Not at hgt
    have hnot_b1 : pFun s₁ ≠ b s₁ := fun h => by
      have h1 : 2 * s₁ - b s₁ = max 0 (2 * s₁ - 1) := by
        dsimp only [b]; rcases le_total 1 (2 * s₁) with hle' | hle'
        · rw [min_eq_left hle', max_eq_right (by linarith)]
        · rw [min_eq_right hle', max_eq_left (by linarith)]; ring
      have h2 : max 0 (2 * s₁ - 1) ≤ max 0 (2 * s₂ - 1) := ha_mono hlt.le
      have h3 : max 0 (2 * s₂ - 1) ≤ 2 * s₂ - b s₂ := by
        dsimp only [b]; rcases le_total 1 (2 * s₂) with hle' | hle'
        · rw [min_eq_left hle', max_eq_right (by linarith)]
        · rw [min_eq_right hle', max_eq_left (by linarith)]; linarith
      linarith only [h, h1, h2, h3, hI2.2, hgt]
    have hnot_a2 : pFun s₂ ≠ a s₂ := fun h => by
      have h1 : 2 * s₂ - a s₂ = min 1 (2 * s₂) := by
        dsimp only [a]; rcases le_total 0 (2 * s₂ - 1) with hle' | hle'
        · rw [max_eq_right hle', min_eq_left (by linarith)]; ring
        · rw [max_eq_left hle', min_eq_right (by linarith)]; ring
      have h2 : min 1 (2 * s₁) ≤ min 1 (2 * s₂) := hb_mono hlt.le
      have h3 : 2 * s₁ - a s₁ ≤ min 1 (2 * s₁) := by
        dsimp only [a]; rcases le_total 0 (2 * s₁ - 1) with hle' | hle'
        · rw [max_eq_right hle', min_eq_left (by linarith)]; linarith
        · rw [max_eq_left hle', min_eq_right (by linarith)]; linarith
      linarith only [h, h1, h2, h3, hI1.1, hgt]
    have hE1 : ε ≤ unateExpect f (pFun s₁) (2 * s₁ - pFun s₁) := by
      rcases hc1 with ⟨h, hE⟩ | ⟨h, _⟩ | ⟨_, _, hE⟩
      · rwa [h]
      · exact absurd h hnot_b1
      · exact hE.ge
    have hE2 : unateExpect f (pFun s₂) (2 * s₂ - pFun s₂) ≤ ε := by
      rcases hc2 with ⟨h, _⟩ | ⟨h, hE⟩ | ⟨_, _, hE⟩
      · exact absurd h hnot_a2
      · rwa [h]
      · exact hE.le
    have ⟨hp1I, hq1I⟩ := hp_Icc s₁ hs₁
    have ⟨hp2I, hq2I⟩ := hp_Icc s₂ hs₂
    have hstrict : unateExpect f (pFun s₁) (2 * s₁ - pFun s₁) <
        unateExpect f (pFun s₂) (2 * s₂ - pFun s₂) := by
      calc unateExpect f (pFun s₁) (2 * s₁ - pFun s₁)
          < unateExpect f (pFun s₂) (2 * s₁ - pFun s₁) :=
            unateExpect_strictMono_p hf hid hq1I.1 hq1I.2 hp1I hp2I (by linarith only [hlt, hgt])
        _ ≤ unateExpect f (pFun s₂) (2 * s₂ - pFun s₂) :=
            unateExpect_mono hf hp2I.1 le_rfl hp2I.2 hq2I.1 hgt.le hq1I.2
    linarith only [hE1, hE2, hstrict]
  have hp0 : pFun 0 = 0 := by
    have hI := (hp_spec 0 ⟨le_rfl, zero_le_one⟩).1
    simp only [a, b, Set.mem_Icc] at hI; norm_num at hI; exact le_antisymm hI.2 hI.1
  have hp1 : pFun 1 = 1 := by
    have hI := (hp_spec 1 ⟨zero_le_one, le_rfl⟩).1
    simp only [a, b, Set.mem_Icc] at hI; norm_num at hI; exact le_antisymm hI.2 hI.1
  refine ⟨⟨pFun, hp_mono, hq_mono, hp0, hp1⟩, ?_, ?_, ?_⟩
  · intro P hP1 hP2 hlt
    let s := (P.1 + P.2) / 2
    have hlt' : P.1 < pFun s := hlt
    have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [s]; linarith only [hP1.1, hP2.1],
       by dsimp only [s]; linarith only [hP1.2, hP2.2]⟩
    have ⟨_, hc⟩ := hp_spec s hs
    have hP_ge_a : a s ≤ P.1 := max_le hP1.1 (by dsimp only [s]; linarith only [hP2.2])
    have hnot_a : pFun s ≠ a s := fun h => by linarith only [hlt', hP_ge_a, h]
    have hE_le : unateExpect f (pFun s) (2 * s - pFun s) ≤ ε := by
      rcases hc with ⟨h, _⟩ | ⟨h, hE⟩ | ⟨_, _, hE⟩
      · exact absurd h hnot_a
      · rwa [h]
      · exact hE.le
    have hP_le : unateExpect f P.1 P.2 ≤ unateExpect f (pFun s) (2 * s - pFun s) := by
      have ⟨hpI, hqI⟩ := hp_Icc s hs
      have hP2_eq : P.2 = 2 * s - P.1 := by dsimp [s]; ring
      rw [hP2_eq]
      exact unateExpect_mono hf hP1.1 hlt'.le hpI.2 hqI.1 (by linarith only [hlt'])
        (by linarith only [hP2.2, hP2_eq])
    exact hP_le.trans hE_le
  · intro P hP1 hP2 hgt
    let s := (P.1 + P.2) / 2
    have hgt' : pFun s < P.1 := hgt
    have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [s]; linarith only [hP1.1, hP2.1],
       by dsimp only [s]; linarith only [hP1.2, hP2.2]⟩
    have ⟨_, hc⟩ := hp_spec s hs
    have hP_le_b : P.1 ≤ b s := le_min hP1.2 (by dsimp only [s]; linarith only [hP2.1])
    have hnot_b : pFun s ≠ b s := fun h => by linarith only [hgt', hP_le_b, h]
    have hE_ge : ε ≤ unateExpect f (pFun s) (2 * s - pFun s) := by
      rcases hc with ⟨h, hE⟩ | ⟨h, _⟩ | ⟨_, _, hE⟩
      · rwa [h]
      · exact absurd h hnot_b
      · exact hE.ge
    have hP_ge : unateExpect f (pFun s) (2 * s - pFun s) ≤ unateExpect f P.1 P.2 := by
      have ⟨hpI, hqI⟩ := hp_Icc s hs
      have hP2_eq : P.2 = 2 * s - P.1 := by dsimp [s]; ring
      rw [hP2_eq]
      exact unateExpect_mono hf hpI.1 hgt'.le hP1.2 (by linarith only [hP2.1, hP2_eq])
        (by linarith only [hgt']) hqI.2
    exact hE_ge.trans hP_ge
  · intro s hs hp_pos hp_lt1 hq_pos hq_lt1
    have hq_pos' : 0 < 2 * s - pFun s := hq_pos
    have hq_lt1' : 2 * s - pFun s < 1 := hq_lt1
    have ⟨_, hc⟩ := hp_spec s hs
    have hpa : a s < pFun s := max_lt hp_pos (by linarith only [hq_lt1'])
    have hpb : pFun s < b s := lt_min hp_lt1 (by linarith only [hq_pos'])
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hE⟩
    · linarith only [h, hpa]
    · linarith only [h, hpb]
    · exact hE

/-- **Compactness for `MonoCurve` (Arzelà–Ascoli for `2`-Lipschitz monotonic curves, Theorem D.4)**:
every sequence of `MonoCurve`s has a uniformly convergent subsequence whose limit is a
`MonoCurve`. -/
theorem monoCurve_exists_uniform_subseq (T : ℕ → MonoCurve) :
    ∃ (Tlim : MonoCurve) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |(T (φ k)).p s - Tlim.p s| < ε := by
  -- Enumerate rationals via `exists_surjective_nat ℚ`.
  obtain ⟨e, he_surj⟩ := exists_surjective_nat ℚ
  let q_pt (m : ℕ) : ℝ := max 0 (min 1 (e m : ℝ))
  have hq_Icc (m : ℕ) : q_pt m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  -- Recursively extract nested subsequences converging at `q_pt 0, q_pt 1, ...`!
  have hstep : ∀ (ψ : ℕ → ℕ) (m : ℕ), StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L ∈ Set.Icc (0 : ℝ) 1,
        Filter.Tendsto (fun k => (T (ψ (σ k))).p (q_pt m)) Filter.atTop (nhds L) := by
    intro ψ m _
    obtain ⟨L, hLI, σ, hσ, htend⟩ :=
      isCompact_Icc.tendsto_subseq (fun k => (T (ψ k)).p_mem_Icc (hq_Icc m))
    exact ⟨σ, hσ, L, hLI, htend⟩
  -- Build the nested sequence `buildSeq m : ℕ → ℕ` by recursion on `m`.
  let buildSeq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      ⟨prev.1 ∘ (hstep prev.1 m prev.2).choose,
       prev.2.comp (hstep prev.1 m prev.2).choose_spec.1⟩
  -- Diagonal subsequence `φ k := (buildSeq k).1 k`.
  -- Verify `buildSeq (m + 1)` is a subsequence of `buildSeq m` and `φ` is strictly increasing!
  have hsub_step (m : ℕ) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ (buildSeq (m + 1)).1 = (buildSeq m).1 ∘ σ :=
    ⟨(hstep (buildSeq m).1 m (buildSeq m).2).choose,
      (hstep (buildSeq m).1 m (buildSeq m).2).choose_spec.1, rfl⟩
  have hsub_le : ∀ {m r : ℕ}, m ≤ r →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ (buildSeq r).1 = (buildSeq m).1 ∘ σ := by
    intro m r hmr
    induction r with
    | zero =>
      have hm : m = 0 := Nat.le_zero.1 hmr
      subst hm; exact ⟨id, strictMono_id, rfl⟩
    | succ r ih =>
      rcases Nat.eq_or_lt_of_le hmr with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨σ₁, hσ₁, heq1⟩ := ih (Nat.lt_succ_iff.1 hlt)
        obtain ⟨σ₂, hσ₂, heq2⟩ := hsub_step r
        exact ⟨σ₁ ∘ σ₂, hσ₁.comp hσ₂, by rw [heq2, heq1]; rfl⟩
  let φ : ℕ → ℕ := fun k => (buildSeq k).1 k
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨σ, hσ, heq⟩ := hsub_step k
    have hle : k + 1 ≤ σ (k + 1) := hσ.id_le (k + 1)
    have hlt : k < σ (k + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle
    dsimp only [φ]; rw [heq, Function.comp_apply]
    exact (buildSeq k).2 hlt
  -- At every `q_pt m`, `(T (φ k)).p (q_pt m)` converges!
  have hconv_q (m : ℕ) : ∃ L ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun k => (T (φ k)).p (q_pt m)) Filter.atTop (nhds L) := by
    obtain ⟨L, hLI, htend⟩ := (hstep (buildSeq m).1 m (buildSeq m).2).choose_spec.2
    refine ⟨L, hLI, ?_⟩
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := htend ε hε
    refine ⟨max (m + 1) K, fun k hk => ?_⟩
    have hkm : m + 1 ≤ k := le_trans (le_max_left _ _) hk
    obtain ⟨σ, hσ, heq⟩ := hsub_le hkm
    have hσk : K ≤ σ k := le_trans (le_trans (le_max_right _ _) hk) (hσ.id_le k)
    have hφk : φ k = (buildSeq (m + 1)).1 (σ k) := by dsimp only [φ]; rw [heq]; rfl
    rw [hφk]; exact hK (σ k) hσk
  -- Density of `{q_pt m}` in `[0, 1]` + uniform `2`-Lipschitzness ⇒ Cauchy at EVERY `s ∈ [0, 1]`!
  have hdense (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
      ∃ m : ℕ, |s - q_pt m| < δ := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - δ < s + δ by linarith)
    -- Clamp `q` inside `[0, 1]`.
    obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show max 0 (s - δ) < min 1 (s + δ) by
      exact lt_min (max_lt zero_lt_one (by linarith [hs.2]))
        (max_lt (by linarith [hs.1]) (by linarith)))
    obtain ⟨m, hm⟩ := he_surj q'
    refine ⟨m, ?_⟩
    have hq'0 : (0 : ℝ) ≤ (q' : ℝ) := (le_max_left 0 _).trans hq'1.le
    have hq'1' : (q' : ℝ) ≤ 1 := hq'2.le.trans (min_le_left 1 _)
    have heq : q_pt m = (q' : ℝ) := by
      simp only [q_pt, hm, min_eq_right hq'1', max_eq_right hq'0]
    rw [heq, abs_lt]
    exact ⟨by linarith [lt_of_lt_of_le hq'2 (min_le_right 1 _)],
      by linarith [lt_of_le_of_lt (le_max_right 0 _) hq'1]⟩
  -- For every `s ∈ [0, 1]`, `(T (φ k)).p s` is Cauchy, hence converges to a limit `pLim s`!
  have hconv_all (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∃ L : ℝ, Filter.Tendsto (fun k => (T (φ k)).p s) Filter.atTop (nhds L) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨m, hm⟩ := hdense s hs (show 0 < ε / 6 by positivity)
    obtain ⟨L, _, htend⟩ := hconv_q m
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 htend (ε / 6) (by positivity)
    refine ⟨K, fun i hi j hj => ?_⟩
    have h1 := (T (φ i)).lipschitz_p hs (hq_Icc m)
    have h2 := (T (φ j)).lipschitz_p hs (hq_Icc m)
    have h3 := hK i hi; have h4 := hK j hj
    rw [Real.dist_eq] at h3 h4 ⊢
    have htri : |(T (φ i)).p s - (T (φ j)).p s| ≤
        |(T (φ i)).p s - (T (φ i)).p (q_pt m)| +
        |(T (φ i)).p (q_pt m) - L| + |L - (T (φ j)).p (q_pt m)| +
        |(T (φ j)).p (q_pt m) - (T (φ j)).p s| := by
      have ha := abs_sub_le ((T (φ i)).p s) ((T (φ i)).p (q_pt m)) ((T (φ j)).p s)
      have hb := abs_sub_le ((T (φ i)).p (q_pt m)) L ((T (φ j)).p s)
      have hc := abs_sub_le L ((T (φ j)).p (q_pt m)) ((T (φ j)).p s)
      linarith
    rw [abs_sub_comm L ((T (φ j)).p (q_pt m)),
      abs_sub_comm ((T (φ j)).p (q_pt m)) ((T (φ j)).p s)] at htri
    linarith
  let pLim : ℝ → ℝ := fun s => if hs : s ∈ Set.Icc (0 : ℝ) 1 then (hconv_all s hs).choose else 0
  have hpLim_tend (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Filter.Tendsto (fun k => (T (φ k)).p s) Filter.atTop (nhds (pLim s)) := by
    simp only [pLim, hs, ↓reduceDIte]; exact (hconv_all s hs).choose_spec
  have hpLim_mono : MonotoneOn pLim (Set.Icc 0 1) := fun s₁ hs₁ s₂ hs₂ hle =>
    le_of_tendsto_of_tendsto (hpLim_tend s₁ hs₁) (hpLim_tend s₂ hs₂)
      (Filter.Eventually.of_forall fun k => (T (φ k)).p_mono hs₁ hs₂ hle)
  have hqLim_mono : MonotoneOn (fun s => 2 * s - pLim s) (Set.Icc 0 1) := fun s₁ hs₁ s₂ hs₂ hle =>
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hpLim_tend s₁ hs₁))
      (tendsto_const_nhds.sub (hpLim_tend s₂ hs₂))
      (Filter.Eventually.of_forall fun k => (T (φ k)).q_mono hs₁ hs₂ hle)
  have hpLim_0 : pLim 0 = 0 :=
    tendsto_nhds_unique (hpLim_tend 0 ⟨le_rfl, zero_le_one⟩)
      (by simp [MonoCurve.p_zero])
  have hpLim_1 : pLim 1 = 1 :=
    tendsto_nhds_unique (hpLim_tend 1 ⟨zero_le_one, le_rfl⟩)
      (by simp [MonoCurve.p_one])
  let Tlim : MonoCurve := ⟨pLim, hpLim_mono, hqLim_mono, hpLim_0, hpLim_1⟩
  refine ⟨Tlim, φ, hφ_strict, fun ε hε => ?_⟩
  -- Uniform convergence on `[0, 1]` from pointwise convergence on a finite `1 / M`-grid!
  let M : ℕ := max 1 (Nat.ceil (8 / ε))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hgrid_pt (r : Fin (M + 1)) : ((r.val : ℝ) / (M : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ r.isLt)⟩
  have hgrid_K (r : Fin (M + 1)) :
      ∃ K : ℕ, ∀ k ≥ K, |(T (φ k)).p ((r.val : ℝ) / (M : ℝ)) -
        Tlim.p ((r.val : ℝ) / (M : ℝ))| < ε / 2 := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (hpLim_tend _ (hgrid_pt r)) (ε / 2) (by positivity)
    exact ⟨K, fun k hk => by simpa [Real.dist_eq, Tlim] using hK k hk⟩
  choose Kgrid hKgrid using hgrid_K
  let Kmax := Finset.univ.sup Kgrid
  refine ⟨Kmax, fun k hk s hs => ?_⟩
  let r_nat : ℕ := min M (Nat.floor (s * (M : ℝ)))
  let r : Fin (M + 1) := ⟨r_nat, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hdist_s : |s - (r.val : ℝ) / (M : ℝ)| ≤ (M : ℝ)⁻¹ := by
    have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
    by_cases hs1 : s = 1
    · subst hs1
      have hrM : r.val = M := by
        dsimp only [r, r_nat]; rw [one_mul, Nat.floor_natCast, min_self]
      rw [hrM, div_self hM_posR.ne', sub_self, abs_zero]; positivity
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
      have hfl_lt : Nat.floor (s * (M : ℝ)) < M :=
        (Nat.floor_lt (mul_nonneg hs.1 hM_posR.le)).2 (by nlinarith)
      have hr_eq : r.val = Nat.floor (s * (M : ℝ)) := min_eq_right hfl_lt.le
      rw [hr_eq]
      have h1 : (Nat.floor (s * (M : ℝ)) : ℝ) ≤ s * (M : ℝ) :=
        Nat.floor_le (mul_nonneg hs.1 hM_posR.le)
      have h2 : s * (M : ℝ) < (Nat.floor (s * (M : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀ hM_posR).2 h1))]
      have hsub : s - (Nat.floor (s * (M : ℝ)) : ℝ) / (M : ℝ) =
          (s * (M : ℝ) - (Nat.floor (s * (M : ℝ)) : ℝ)) / (M : ℝ) := by
        field_simp [hM_posR.ne']
      rw [hsub, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hM_posR.le
  have hinv_lt : 2 * (M : ℝ)⁻¹ ≤ ε / 4 := by
    have h1 : 8 / ε ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hM_posR (by norm_num)]
    have := (div_le_iff₀ hε).1 h1; linarith
  have h1 := (T (φ k)).lipschitz_p hs (hgrid_pt r)
  have h2 := Tlim.lipschitz_p hs (hgrid_pt r)
  have h3 := hKgrid r k (le_trans (Finset.le_sup (Finset.mem_univ r)) hk)
  have htri : |(T (φ k)).p s - Tlim.p s| ≤
      |(T (φ k)).p s - (T (φ k)).p ((r.val : ℝ) / (M : ℝ))| +
      |(T (φ k)).p ((r.val : ℝ) / (M : ℝ)) - Tlim.p ((r.val : ℝ) / (M : ℝ))| +
      |Tlim.p ((r.val : ℝ) / (M : ℝ)) - Tlim.p s| := by
    have ha := abs_sub_le ((T (φ k)).p s) ((T (φ k)).p ((r.val : ℝ) / (M : ℝ))) (Tlim.p s)
    have hb := abs_sub_le ((T (φ k)).p ((r.val : ℝ) / (M : ℝ))) (Tlim.p ((r.val : ℝ) / (M : ℝ)))
      (Tlim.p s)
    linarith
  rw [abs_sub_comm (Tlim.p ((r.val : ℝ) / (M : ℝ))) _] at htri
  linarith

/-- **Lemma 5.5** (`monotonicity/s.unate.tex:172-181`, `appendix/s.unate.tex:142-210`):
given an idempotent unate minion `M` satisfying the 2D sharp-threshold condition, there exist a
sequence `{f_k} ⊆ M` and a monotonic curve `T : MonoCurve` such that for every `P ∈ [0, 1]^2`:
`P < T → E_P[f_k] → 0` and `P > T → E_P[f_k] → 1`. -/
theorem regions_to_curve {M : Minion Bool Bool} (hun : IsUnateMinion M)
    (hid : IsIdempotentMinion M)
    (hsharp : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      M.mem hn f ∧
        (volume : Measure (ℝ × ℝ)).real
          {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
            unateExpect f P.1 P.2 ∈ Set.Ioo ε (1 - ε)} < ε) :
    ∃ (nn : ℕ → ℕ) (hn : ∀ k, 0 < nn k) (ff : ∀ k, (Fin (nn k) → Bool) → Bool) (T : MonoCurve),
      (∀ k, M.mem (hn k) (ff k)) ∧
      (∀ P : ℝ × ℝ, P.1 ∈ Set.Icc 0 1 → P.2 ∈ Set.Icc 0 1 →
        MonoCurve.lt P T →
        Filter.Tendsto (fun k => unateExpect (ff k) P.1 P.2) Filter.atTop (nhds 0)) ∧
      (∀ P : ℝ × ℝ, P.1 ∈ Set.Icc 0 1 → P.2 ∈ Set.Icc 0 1 →
        MonoCurve.gt P T →
        Filter.Tendsto (fun k => unateExpect (ff k) P.1 P.2) Filter.atTop (nhds 1)) := by
  -- For each `k : ℕ`, take `f_k ∈ M` for `ε_k = 1 / (k + 3)` and its `1/2`-level curve `T_k`.
  have hpick (k : ℕ) : ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool) (Tk : MonoCurve),
      M.mem hn f ∧
      (volume : Measure (ℝ × ℝ)).real
        {P : ℝ × ℝ | P.1 ∈ Set.Icc 0 1 ∧ P.2 ∈ Set.Icc 0 1 ∧
          unateExpect f P.1 P.2 ∈ Set.Ioo (((k + 3 : ℕ) : ℝ)⁻¹) (1 - ((k + 3 : ℕ) : ℝ)⁻¹)} <
        ((k + 3 : ℕ) : ℝ)⁻¹ ∧
      (∀ P : ℝ × ℝ, P.1 ∈ Set.Icc 0 1 → P.2 ∈ Set.Icc 0 1 →
        MonoCurve.lt P Tk → unateExpect f P.1 P.2 ≤ 1 / 2) ∧
      (∀ P : ℝ × ℝ, P.1 ∈ Set.Icc 0 1 → P.2 ∈ Set.Icc 0 1 →
        MonoCurve.gt P Tk → 1 / 2 ≤ unateExpect f P.1 P.2) := by
    let ε : ℝ := ((k + 3 : ℕ) : ℝ)⁻¹
    obtain ⟨n, hn, f, hf, hvol⟩ := hsharp ε (by positivity)
    obtain ⟨Tk, hlt, hgt, _⟩ := unate_level_curve (hun hn f hf) (hid hn f hf) (ε := 1 / 2)
      (by norm_num) (by norm_num)
    exact ⟨n, hn, f, Tk, hf, hvol, hlt, hgt⟩
  choose nn₀ hn₀ ff₀ TT hmem₀ hvol₀ hlt₀ hgt₀ using hpick
  obtain ⟨Tlim, φ, hφ_mono, hφ_unif⟩ := monoCurve_exists_uniform_subseq TT
  refine ⟨fun k => nn₀ (φ k), fun k => hn₀ (φ k), fun k => ff₀ (φ k), Tlim,
    fun k => hmem₀ (φ k), ?_, ?_⟩
  · -- `P < Tlim → E_P[f_{φ k}] → 0`.
    intro P hP1 hP2 hPlt
    let s₀ := (P.1 + P.2) / 2
    have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [s₀]; linarith [hP1.1, hP2.1], by dsimp only [s₀]; linarith [hP1.2, hP2.2]⟩
    let η : ℝ := Tlim.p s₀ - P.1
    have hη_pos : 0 < η := sub_pos.2 hPlt
    obtain ⟨K₁, hK₁⟩ := hφ_unif (η / 2) (by positivity)
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let K₂ : ℕ := max K₁ (max (Nat.ceil (1 / δ)) (Nat.ceil (4 / η ^ 2)))
    refine ⟨K₂, fun k hk => ?_⟩
    have hφk_ge1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
    have hφk_ge2 : max (Nat.ceil (1 / δ)) (Nat.ceil (4 / η ^ 2)) ≤ φ k :=
      le_trans (le_trans (le_max_right _ _) hk) (hφ_mono.id_le k)
    let εk : ℝ := ((φ k + 3 : ℕ) : ℝ)⁻¹
    have hεk_lt_δ : εk < δ := by
      dsimp only [εk]; rw [inv_lt_comm₀ (by positivity) hδ]
      have h1 : 1 / δ ≤ (φ k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hφk_ge2)
      rw [one_div] at h1; push_cast; linarith
    have hεk_lt_box : εk < (η / 2) ^ 2 := by
      dsimp only [εk]; rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : 4 / η ^ 2 ≤ (φ k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hφk_ge2)
      have h2 : ((η / 2) ^ 2)⁻¹ = 4 / η ^ 2 := by field_simp [hη_pos.ne']; ring
      rw [h2]; push_cast; linarith
    have hεk_lt_half : εk < 1 / 2 := by
      dsimp only [εk]
      have h2 : (2 : ℝ) < ((φ k + 3 : ℕ) : ℝ) := by push_cast; linarith
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by norm_num)]
      exact h2
    -- Show `E_P[ff₀ (φ k)] ≤ εk` by contradiction using the rectangle `[P.1, P.1 + η/2] × [P.2 -
    -- η/2, P.2]`.
    have hE_le : unateExpect (ff₀ (φ k)) P.1 P.2 ≤ εk := by
      by_contra hgt; push Not at hgt
      have hclose := hK₁ k hφk_ge1 s₀ hs₀
      have hPk_gt : P.1 + η / 2 < (TT (φ k)).p s₀ := by
        have := (abs_lt.1 hclose).1; dsimp only [η] at *; linarith
      have hQk_lt : (TT (φ k)).q s₀ < P.2 - η / 2 := by
        dsimp only [MonoCurve.q, s₀] at *; linarith
      have hPk_le1 : (TT (φ k)).p s₀ ≤ 1 := ((TT (φ k)).p_mem_Icc hs₀).2
      have hQk_ge0 : 0 ≤ (TT (φ k)).q s₀ := ((TT (φ k)).q_mem_Icc hs₀).1
      -- Define the sub-box `B := Icc P.1 (P.1 + η/2) ×ˢ Icc (P.2 - η/2) P.2 ⊆ [0, 1]^2`.
      let B : Set (ℝ × ℝ) := Set.Icc P.1 (P.1 + η / 2) ×ˢ Set.Icc (P.2 - η / 2) P.2
      have hB_sub : B ⊆ {Q : ℝ × ℝ | Q.1 ∈ Set.Icc 0 1 ∧ Q.2 ∈ Set.Icc 0 1 ∧
          unateExpect (ff₀ (φ k)) Q.1 Q.2 ∈ Set.Ioo εk (1 - εk)} := by
        rintro ⟨p', q'⟩ ⟨hp', hq'⟩
        have hp'I : p' ∈ Set.Icc (0 : ℝ) 1 := ⟨hP1.1.trans hp'.1, hp'.2.trans (by linarith)⟩
        have hq'I : q' ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(show (0 : ℝ) ≤ P.2 - η / 2 by linarith).trans hq'.1, hq'.2.trans hP2.2⟩
        refine ⟨hp'I, hq'I, ?_, ?_⟩
        · exact lt_of_lt_of_le hgt
            (unateExpect_mono (hun _ _ (hmem₀ (φ k))) hP1.1 hp'.1 hp'I.2 hq'I.1 hq'.2 hP2.2)
        · have hlt_Tk : MonoCurve.lt (p', q') (TT (φ k)) :=
            MonoCurve.lt_of_lt_gt (A := ((TT (φ k)).p s₀, (TT (φ k)).q s₀))
              ⟨((TT (φ k)).p_mem_Icc hs₀), ((TT (φ k)).q_mem_Icc hs₀)⟩
              ⟨hp'I, hq'I⟩ (by dsimp only [MonoCurve.mem, MonoCurve.q]; ring_nf)
              (lt_of_le_of_lt hp'.2 hPk_gt) (lt_of_lt_of_le hQk_lt hq'.1)
          have hle_half := hlt₀ (φ k) (p', q') hp'I hq'I hlt_Tk
          linarith
      have hB_area : (volume : Measure (ℝ × ℝ)).real B = (η / 2) ^ 2 := by
        rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          Real.volume_Icc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
        ring
      have hfin : (volume : Measure (ℝ × ℝ))
          {Q : ℝ × ℝ | Q.1 ∈ Set.Icc 0 1 ∧ Q.2 ∈ Set.Icc 0 1 ∧
            unateExpect (ff₀ (φ k)) Q.1 Q.2 ∈ Set.Ioo εk (1 - εk)} ≠ ⊤ := by
        refine ((measure_mono
          (s := {Q : ℝ × ℝ | Q.1 ∈ Set.Icc 0 1 ∧ Q.2 ∈ Set.Icc 0 1 ∧
            unateExpect (ff₀ (φ k)) Q.1 Q.2 ∈ Set.Ioo εk (1 - εk)})
          (t := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
          fun Q h => ⟨h.1, h.2.1⟩).trans_lt ?_).ne
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hle := measureReal_mono hB_sub hfin
      rw [hB_area] at hle
      linarith [hvol₀ (φ k)]
    have hE_nn : 0 ≤ unateExpect (ff₀ (φ k)) P.1 P.2 :=
      unateExpect_nonneg _ hP1.1 hP1.2 hP2.1 hP2.2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hE_nn]
    exact lt_of_le_of_lt hE_le hεk_lt_δ
  · -- `P > Tlim → E_P[f_{φ k}] → 1`.
    intro P hP1 hP2 hPgt
    let s₀ := (P.1 + P.2) / 2
    have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [s₀]; linarith [hP1.1, hP2.1], by dsimp only [s₀]; linarith [hP1.2, hP2.2]⟩
    let η : ℝ := P.1 - Tlim.p s₀
    have hη_pos : 0 < η := sub_pos.2 hPgt
    obtain ⟨K₁, hK₁⟩ := hφ_unif (η / 2) (by positivity)
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let K₂ : ℕ := max K₁ (max (Nat.ceil (1 / δ)) (Nat.ceil (4 / η ^ 2)))
    refine ⟨K₂, fun k hk => ?_⟩
    have hφk_ge1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
    have hφk_ge2 : max (Nat.ceil (1 / δ)) (Nat.ceil (4 / η ^ 2)) ≤ φ k :=
      le_trans (le_trans (le_max_right _ _) hk) (hφ_mono.id_le k)
    let εk : ℝ := ((φ k + 3 : ℕ) : ℝ)⁻¹
    have hεk_lt_δ : εk < δ := by
      dsimp only [εk]; rw [inv_lt_comm₀ (by positivity) hδ]
      have h1 : 1 / δ ≤ (φ k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hφk_ge2)
      rw [one_div] at h1; push_cast; linarith
    have hεk_lt_box : εk < (η / 2) ^ 2 := by
      dsimp only [εk]; rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : 4 / η ^ 2 ≤ (φ k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hφk_ge2)
      have h2 : ((η / 2) ^ 2)⁻¹ = 4 / η ^ 2 := by field_simp [hη_pos.ne']; ring
      rw [h2]; push_cast; linarith
    have hεk_lt_half : εk < 1 / 2 := by
      dsimp only [εk]
      have h2 : (2 : ℝ) < ((φ k + 3 : ℕ) : ℝ) := by push_cast; linarith
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by norm_num)]
      exact h2
    have hE_ge : 1 - εk ≤ unateExpect (ff₀ (φ k)) P.1 P.2 := by
      by_contra hlt; push Not at hlt
      have hclose := hK₁ k hφk_ge1 s₀ hs₀
      have hPk_lt : (TT (φ k)).p s₀ < P.1 - η / 2 := by
        have := (abs_lt.1 hclose).2; dsimp only [η] at *; linarith
      have hQk_gt : P.2 + η / 2 < (TT (φ k)).q s₀ := by
        dsimp only [MonoCurve.q, s₀] at *; linarith
      have hPk_ge0 : 0 ≤ (TT (φ k)).p s₀ := ((TT (φ k)).p_mem_Icc hs₀).1
      have hQk_le1 : (TT (φ k)).q s₀ ≤ 1 := ((TT (φ k)).q_mem_Icc hs₀).2
      let B : Set (ℝ × ℝ) := Set.Icc (P.1 - η / 2) P.1 ×ˢ Set.Icc P.2 (P.2 + η / 2)
      have hB_sub : B ⊆ {Q : ℝ × ℝ | Q.1 ∈ Set.Icc 0 1 ∧ Q.2 ∈ Set.Icc 0 1 ∧
          unateExpect (ff₀ (φ k)) Q.1 Q.2 ∈ Set.Ioo εk (1 - εk)} := by
        rintro ⟨p', q'⟩ ⟨hp', hq'⟩
        have hp'I : p' ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(show (0 : ℝ) ≤ P.1 - η / 2 by linarith).trans hp'.1, hp'.2.trans hP1.2⟩
        have hq'I : q' ∈ Set.Icc (0 : ℝ) 1 := ⟨hP2.1.trans hq'.1, hq'.2.trans (by linarith)⟩
        refine ⟨hp'I, hq'I, ?_, ?_⟩
        · have hgt_Tk : MonoCurve.gt (p', q') (TT (φ k)) :=
            MonoCurve.gt_of_gt_lt (A := ((TT (φ k)).p s₀, (TT (φ k)).q s₀))
              ⟨((TT (φ k)).p_mem_Icc hs₀), ((TT (φ k)).q_mem_Icc hs₀)⟩
              ⟨hp'I, hq'I⟩ (by dsimp only [MonoCurve.mem, MonoCurve.q]; ring_nf)
              (lt_of_lt_of_le hPk_lt hp'.1) (lt_of_le_of_lt hq'.2 hQk_gt)
          have hge_half := hgt₀ (φ k) (p', q') hp'I hq'I hgt_Tk
          linarith
        · exact lt_of_le_of_lt
            (unateExpect_mono (hun _ _ (hmem₀ (φ k))) hp'I.1 hp'.2 hP1.2 hP2.1 hq'.1 hq'I.2) hlt
      have hB_area : (volume : Measure (ℝ × ℝ)).real B = (η / 2) ^ 2 := by
        rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          Real.volume_Icc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
        ring
      have hfin : (volume : Measure (ℝ × ℝ))
          {Q : ℝ × ℝ | Q.1 ∈ Set.Icc 0 1 ∧ Q.2 ∈ Set.Icc 0 1 ∧
            unateExpect (ff₀ (φ k)) Q.1 Q.2 ∈ Set.Ioo εk (1 - εk)} ≠ ⊤ := by
        refine ((measure_mono
          (s := {Q : ℝ × ℝ | Q.1 ∈ Set.Icc 0 1 ∧ Q.2 ∈ Set.Icc 0 1 ∧
            unateExpect (ff₀ (φ k)) Q.1 Q.2 ∈ Set.Ioo εk (1 - εk)})
          (t := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
          fun Q h => ⟨h.1, h.2.1⟩).trans_lt ?_).ne
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hle := measureReal_mono hB_sub hfin
      rw [hB_area] at hle
      linarith [hvol₀ (φ k)]
    have hE_le1 : unateExpect (ff₀ (φ k)) P.1 P.2 ≤ 1 :=
      unateExpect_le_one _ hP1.1 hP1.2 hP2.1 hP2.2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hE_le1)]
    linarith

/-! ### Random Unate Minors (Lemma D.5), Sign-Symmetric Minors (Claim 5.6), and Linearity -/

/-- Concatenate `x : Fin w → Bool` and `y : Fin h → Bool` into `Fin (w + h) → Bool`. -/
@[expose] def concatVec {w h : ℕ} (x : Fin w → Bool) (y : Fin h → Bool) :
    Fin (w + h) → Bool :=
  Fin.append x y

theorem concatVec_eq_append {w h : ℕ} (x : Fin w → Bool) (y : Fin h → Bool) :
    concatVec x y = Fin.append x y := rfl

/-- **Lemma D.5** (`appendix/s.unate.tex:218-237`): for any unate `f : {0, 1}^n → {0, 1}` and
`w, h ≥ 1` (`m = w + h`), `f` has a minor `g` of arity `w + h` that evaluates to `1` whenever
`E_{|x|/w, |y|/h}[f] > 1 - 2^{-m}` and to `0` whenever `E_{|x|/w, |y|/h}[f] < 2^{-m}`. -/
theorem unate_random_minor {n w h : ℕ} (hw : 0 < w) (hh : 0 < h) (f : (Fin n → Bool) → Bool) :
    ∃ π : Fin n → Fin (w + h),
      ∀ (x : Fin w → Bool) (y : Fin h → Bool),
        (1 - (2 : ℝ)⁻¹ ^ (w + h) <
            unateExpect f ((weight x : ℝ) / (w : ℝ)) ((weight y : ℝ) / (h : ℝ)) →
          minor f π (concatVec x y) = true) ∧
        (unateExpect f ((weight x : ℝ) / (w : ℝ)) ((weight y : ℝ) / (h : ℝ)) <
            (2 : ℝ)⁻¹ ^ (w + h) →
          minor f π (concatVec x y) = false) := by
  -- Random `π` assigns `i ∈ domUp f` uniformly in `Fin w` (via `Fin.castAdd h`),
  -- and `i ∉ domUp f` uniformly in `Fin h` (via `Fin.natAdd w`).
  let Dom (i : Fin n) : Type := if i ∈ domUp f then Fin w else Fin h
  let _instDom (i : Fin n) : Fintype (Dom i) := by dsimp only [Dom]; split_ifs <;> infer_instance
  have hcast_inj : ∀ {α β : Type} (he : α = β) {a b : α}, cast he a = cast he b → a = b := by
    rintro α _ rfl a b h; exact h
  let toMap (σ : ∀ i : Fin n, Dom i) : Fin n → Fin (w + h) := fun i =>
    if hi : i ∈ domUp f then Fin.castAdd h (cast (by simp [Dom, hi]) (σ i))
    else Fin.natAdd w (cast (by simp [Dom, hi]) (σ i))
  let N_card : ℕ := ∏ i : Fin n, Fintype.card (Dom i)
  have hN_eq : Fintype.card (∀ i : Fin n, Dom i) = N_card := Fintype.card_pi
  have hcard_i (i : Fin n) : Fintype.card (Dom i) = if i ∈ domUp f then w else h := by
    dsimp [Dom]; split_ifs <;> simp
  have hN_pos : 0 < N_card := Finset.prod_pos fun i _ => by rw [hcard_i i]; split_ifs <;> omega
  -- For any fixed `(x, y)`, the uniform average of `boolReal (minor f (toMap σ)) (concatVec x y)`
  -- over `σ : ∀ i, Dom i` equals `unateExpect f (|x|/w) (|y|/h)`!
  have havg (x : Fin w → Bool) (y : Fin h → Bool) :
      (N_card : ℝ)⁻¹ * ∑ σ : ∀ i : Fin n, Dom i, boolReal (minor f (toMap σ)) (concatVec x y) =
        unateExpect f ((weight x : ℝ) / (w : ℝ)) ((weight y : ℝ) / (h : ℝ)) := by
    let r : Fin n → ℝ := unateParam f ((weight x : ℝ) / (w : ℝ)) ((weight y : ℝ) / (h : ℝ))
    have hfiber (z : Fin n → Bool) :
        ((Finset.univ.filter fun σ : ∀ i : Fin n, Dom i =>
            concatVec x y ∘ toMap σ = z).card : ℝ) * (N_card : ℝ)⁻¹ =
          prodWeight r z := by
      have hcard : (Finset.univ.filter fun σ : ∀ i : Fin n, Dom i =>
            concatVec x y ∘ toMap σ = z).card =
          ∏ i : Fin n, (Finset.univ.filter fun d : Dom i =>
            concatVec x y (if hi : i ∈ domUp f then Fin.castAdd h (cast (by simp [Dom, hi]) d)
              else Fin.natAdd w (cast (by simp [Dom, hi]) d)) = z i).card := by
        let Fi (i : Fin n) : Finset (Dom i) := Finset.univ.filter fun d : Dom i =>
          concatVec x y (if hi : i ∈ domUp f then Fin.castAdd h (cast (by simp [Dom, hi]) d)
            else Fin.natAdd w (cast (by simp [Dom, hi]) d)) = z i
        have heq : (Finset.univ.filter fun σ : ∀ i : Fin n, Dom i =>
            concatVec x y ∘ toMap σ = z) = Fintype.piFinset Fi := by
          ext σ; simp [Fi, toMap, Fintype.mem_piFinset, funext_iff]
        rw [heq, Fintype.card_piFinset]
      rw [hcard, Nat.cast_prod, show (N_card : ℝ) = ∏ i : Fin n, (Fintype.card (Dom i) : ℝ) by
          dsimp [N_card]; rw [Nat.cast_prod],
        ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      simp only [prodWeight_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ domUp f
      · have hci : Fintype.card (Dom i) = w := by rw [hcard_i i]; simp only [hi, ↓reduceIte]
        have heq_f : (Finset.univ.filter fun d : Dom i =>
              concatVec x y (if hi' : i ∈ domUp f then Fin.castAdd h (cast (by simp [Dom, hi']) d)
                else Fin.natAdd w (cast (by simp [Dom, hi']) d)) = z i).card =
            (Finset.univ.filter fun j : Fin w => x j = z i).card := by
          refine Finset.card_bij (fun d _ => cast (by simp [Dom, hi]) d) ?_ ?_ ?_
          · intro d hd
            have h1 := (Finset.mem_filter.1 hd).2
            simp only [hi, ↓reduceDIte, concatVec, Fin.append_left] at h1
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
          · intro d₁ _ d₂ _ h
            exact hcast_inj (by simp [Dom, hi]) h
          · intro j hj
            refine ⟨cast (by simp [Dom, hi]) j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp only [hi, ↓reduceDIte, concatVec, Fin.append_left, cast_cast, cast_eq]
              exact (Finset.mem_filter.1 hj).2
            · simp
        rw [hci, heq_f]; dsimp only [r]; rw [unateParam_apply]; simp only [hi, ↓reduceIte]
        have hw_ne : (w : ℝ) ≠ 0 := by positivity
        cases hzi : z i
        · have hf_card : (Finset.univ.filter fun j : Fin w => x j = false).card = w - weight x := by
            have hsum := Finset.card_filter_add_card_filter_not (s :=
              (Finset.univ : Finset (Fin w)))
              (fun j => x j = true)
            simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hsum
            change weight x + (Finset.univ.filter fun j : Fin w => x j = false).card = w at hsum
            omega
          rw [hf_card, Nat.cast_sub (by simpa using weight_le x)]
          simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hw_ne]
        · simp only [↓reduceIte, weight, div_eq_mul_inv]
      · have hci : Fintype.card (Dom i) = h := by rw [hcard_i i]; simp only [hi, ↓reduceIte]
        have heq_f : (Finset.univ.filter fun d : Dom i =>
              concatVec x y (if hi' : i ∈ domUp f then Fin.castAdd h (cast (by simp [Dom, hi']) d)
                else Fin.natAdd w (cast (by simp [Dom, hi']) d)) = z i).card =
            (Finset.univ.filter fun j : Fin h => y j = z i).card := by
          refine Finset.card_bij (fun d _ => cast (by simp [Dom, hi]) d) ?_ ?_ ?_
          · intro d hd
            have h1 := (Finset.mem_filter.1 hd).2
            simp only [hi, ↓reduceDIte, concatVec, Fin.append_right] at h1
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
          · intro d₁ _ d₂ _ h
            exact hcast_inj (by simp [Dom, hi]) h
          · intro j hj
            refine ⟨cast (by simp [Dom, hi]) j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp only [hi, ↓reduceDIte, concatVec, Fin.append_right, cast_cast, cast_eq]
              exact (Finset.mem_filter.1 hj).2
            · simp
        rw [hci, heq_f]; dsimp only [r]; rw [unateParam_apply]; simp only [hi, ↓reduceIte]
        have hh_ne : (h : ℝ) ≠ 0 := by positivity
        cases hzi : z i
        · have hf_card : (Finset.univ.filter fun j : Fin h => y j = false).card = h - weight y := by
            have hsum := Finset.card_filter_add_card_filter_not (s :=
              (Finset.univ : Finset (Fin h)))
              (fun j => y j = true)
            simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hsum
            change weight y + (Finset.univ.filter fun j : Fin h => y j = false).card = h at hsum
            omega
          rw [hf_card, Nat.cast_sub (by simpa using weight_le y)]
          simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hh_ne]
        · simp only [↓reduceIte, weight, div_eq_mul_inv]
    calc (N_card : ℝ)⁻¹ * ∑ σ : ∀ i : Fin n, Dom i, boolReal (minor f (toMap σ)) (concatVec x y)
        = (N_card : ℝ)⁻¹ * ∑ z : Fin n → Bool,
            ∑ σ with concatVec x y ∘ toMap σ = z, boolReal f z := by
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun σ => concatVec x y ∘ toMap σ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun σ hσ => ?_
          have hEq : concatVec x y ∘ toMap σ = z := (Finset.mem_filter.1 hσ).2
          change boolReal f (concatVec x y ∘ toMap σ) = boolReal f z
          rw [hEq]
      _ = ∑ z : Fin n → Bool,
            ((Finset.univ.filter fun σ : ∀ i : Fin n, Dom i =>
              concatVec x y ∘ toMap σ = z).card : ℝ) * (N_card : ℝ)⁻¹ * boolReal f z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = unateExpect f ((weight x : ℝ) / (w : ℝ)) ((weight y : ℝ) / (h : ℝ)) := by
          simp_rw [hfiber]; rfl
  -- Union bound over all `2^(w + h)` pairs `(x, y)`!
  let bad (σ : ∀ i : Fin n, Dom i) (p : (Fin w → Bool) × (Fin h → Bool)) : ℝ :=
    if (1 - (2 : ℝ)⁻¹ ^ (w + h) <
          unateExpect f ((weight p.1 : ℝ) / (w : ℝ)) ((weight p.2 : ℝ) / (h : ℝ)) ∧
        minor f (toMap σ) (concatVec p.1 p.2) = false) ∨
       (unateExpect f ((weight p.1 : ℝ) / (w : ℝ)) ((weight p.2 : ℝ) / (h : ℝ)) <
          (2 : ℝ)⁻¹ ^ (w + h) ∧
        minor f (toMap σ) (concatVec p.1 p.2) = true) then 1 else 0
  have hbad_lt (p : (Fin w → Bool) × (Fin h → Bool)) :
      (N_card : ℝ)⁻¹ * ∑ σ : ∀ i : Fin n, Dom i, bad σ p < (2 : ℝ)⁻¹ ^ (w + h) := by
    by_cases h1 : 1 - (2 : ℝ)⁻¹ ^ (w + h) <
        unateExpect f ((weight p.1 : ℝ) / (w : ℝ)) ((weight p.2 : ℝ) / (h : ℝ))
    · have hnot2 : ¬ unateExpect f ((weight p.1 : ℝ) / (w : ℝ)) ((weight p.2 : ℝ) / (h : ℝ)) <
          (2 : ℝ)⁻¹ ^ (w + h) := by
        have hle : (2 : ℝ)⁻¹ ^ (w + h) ≤ 1 / 2 := by
          calc (2 : ℝ)⁻¹ ^ (w + h) ≤ (2 : ℝ)⁻¹ ^ 1 :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            _ = 1 / 2 := by norm_num
        linarith
      have heq : (N_card : ℝ)⁻¹ * ∑ σ : ∀ i : Fin n, Dom i, bad σ p =
          1 - (N_card : ℝ)⁻¹ * ∑ σ, boolReal (minor f (toMap σ)) (concatVec p.1 p.2) := by
        have hpt (σ : ∀ i : Fin n, Dom i) :
            bad σ p = 1 - boolReal (minor f (toMap σ)) (concatVec p.1 p.2) := by
          simp only [bad, h1, hnot2, true_and, false_and, or_false]
          cases hm : minor f (toMap σ) (concatVec p.1 p.2) <;> simp [hm]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hN_eq,
          nsmul_eq_mul, mul_one, mul_sub]
        rw [inv_mul_cancel₀ (by positivity)]
      rw [heq, havg p.1 p.2]; linarith
    · by_cases h2 : unateExpect f ((weight p.1 : ℝ) / (w : ℝ)) ((weight p.2 : ℝ) / (h : ℝ)) <
          (2 : ℝ)⁻¹ ^ (w + h)
      · have heq : ∑ σ : ∀ i : Fin n, Dom i, bad σ p =
            ∑ σ, boolReal (minor f (toMap σ)) (concatVec p.1 p.2) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [bad, h1, h2, false_and, true_and, false_or]
          cases hm : minor f (toMap σ) (concatVec p.1 p.2) <;> simp [hm]
        rw [heq, havg p.1 p.2]; exact h2
      · have h0 : ∑ σ : ∀ i : Fin n, Dom i, bad σ p = 0 :=
          Finset.sum_eq_zero fun σ _ => by
            simp only [bad, h1, h2, false_and, or_self, ↓reduceIte]
        rw [h0, mul_zero]; positivity
  have htot_lt : (N_card : ℝ)⁻¹ *
      ∑ σ : ∀ i : Fin n, Dom i, ∑ p : (Fin w → Bool) × (Fin h → Bool), bad σ p < 1 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hne : (Finset.univ : Finset ((Fin w → Bool) × (Fin h → Bool))).Nonempty :=
      ⟨(fun _ => false, fun _ => false), Finset.mem_univ _⟩
    calc ∑ p : (Fin w → Bool) × (Fin h → Bool), (N_card : ℝ)⁻¹ * ∑ σ, bad σ p
        < ∑ _p : (Fin w → Bool) × (Fin h → Bool), (2 : ℝ)⁻¹ ^ (w + h) :=
          Finset.sum_lt_sum_of_nonempty hne fun p _ => hbad_lt p
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat, inv_pow, mul_inv_cancel₀ (by positivity)]
  have hex_σ : ∃ σ : ∀ i : Fin n, Dom i, ∑ p : (Fin w → Bool) × (Fin h → Bool), bad σ p < 1 := by
    by_contra hall; push Not at hall
    have hge : 1 ≤ (N_card : ℝ)⁻¹ *
        ∑ σ : ∀ i : Fin n, Dom i, ∑ p : (Fin w → Bool) × (Fin h → Bool), bad σ p := by
      calc (1 : ℝ) = (N_card : ℝ)⁻¹ * ∑ _σ : ∀ i : Fin n, Dom i, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, hN_eq, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hall σ) (by positivity)
    linarith
  obtain ⟨σ, hσ⟩ := hex_σ
  refine ⟨toMap σ, fun x y => ?_⟩
  have hbad0 : bad σ (x, y) = 0 := by
    by_contra hne
    have h1 : bad σ (x, y) = 1 := by dsimp [bad] at hne ⊢; split_ifs at hne ⊢ <;> tauto
    have hle : (1 : ℝ) ≤ ∑ p : (Fin w → Bool) × (Fin h → Bool), bad σ p := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun p => bad σ p)
        (fun p _ => by dsimp [bad]; split_ifs <;> norm_num) (Finset.mem_univ (x, y))
    linarith
  constructor
  · intro h1; by_contra hnt
    have hf0 : minor f (toMap σ) (concatVec x y) = false := Bool.eq_false_iff.2 hnt
    have : bad σ (x, y) = 1 := by simp only [bad, h1, hf0, and_self, true_or, ↓reduceIte]
    linarith
  · intro h2; by_contra hnf
    have ht1 : minor f (toMap σ) (concatVec x y) = true := Bool.eq_true_of_not_eq_false hnf
    have : bad σ (x, y) = 1 := by simp only [bad, h2, ht1, and_self, or_true, ↓reduceIte]
    linarith

/-- **Lemma D.7** (`appendix/s.unate.tex:241-254`): if every minor of `g : {0, 1}^{w + h} → {0, 1}`
is unate, `x ≤ x''`, `y ≤ y''`, `|x''| - |x|` and `|y''| - |y|` are even, and
`g(x, y) = g(x'', y'') = a`, then there exist intermediate `x ≤ x' ≤ x''` and `y ≤ y' ≤ y''`
with midpoint Hamming weights and `g(x', y') = a`. -/
theorem boundary_is_line {w h : ℕ} {g : (Fin (w + h) → Bool) → Bool}
    (hmin_un : ∀ {m : ℕ} (π : Fin (w + h) → Fin m), IsUnate (minor g π))
    {x x'' : Fin w → Bool} {y y'' : Fin h → Bool}
    (hx : x ≤ x'') (hy : y ≤ y'')
    (hevx : Even (weight x'' - weight x)) (hevy : Even (weight y'' - weight y))
    {a : Bool} (h1 : g (concatVec x y) = a) (h2 : g (concatVec x'' y'') = a) :
    ∃ (x' : Fin w → Bool) (y' : Fin h → Bool),
      x ≤ x' ∧ x' ≤ x'' ∧ y ≤ y' ∧ y' ≤ y'' ∧
      2 * weight x' = weight x + weight x'' ∧
      2 * weight y' = weight y + weight y'' ∧
      g (concatVec x' y') = a := by
  let Dx : Finset (Fin w) := Finset.univ.filter fun i => x i = false ∧ x'' i = true
  let Dy : Finset (Fin h) := Finset.univ.filter fun j => y j = false ∧ y'' j = true
  have hDx_card : Dx.card = weight x'' - weight x := by
    have hsub : (Finset.univ.filter fun i : Fin w => x i = true) ⊆
        Finset.univ.filter fun i : Fin w => x'' i = true := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hx i; rw [hi] at this; exact Bool.eq_true_of_true_le this
    have heq : Dx = (Finset.univ.filter fun i : Fin w => x'' i = true) \
        (Finset.univ.filter fun i : Fin w => x i = true) := by
      ext i; simp only [Dx, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      cases x i <;> cases x'' i <;> simp
    rw [heq, Finset.card_sdiff_of_subset hsub]; rfl
  have hDy_card : Dy.card = weight y'' - weight y := by
    have hsub : (Finset.univ.filter fun j : Fin h => y j = true) ⊆
        Finset.univ.filter fun j : Fin h => y'' j = true := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := hy j; rw [hj] at this; exact Bool.eq_true_of_true_le this
    have heq : Dy = (Finset.univ.filter fun j : Fin h => y'' j = true) \
        (Finset.univ.filter fun j : Fin h => y j = true) := by
      ext j; simp only [Dy, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      cases y j <;> cases y'' j <;> simp
    rw [heq, Finset.card_sdiff_of_subset hsub]; rfl
  obtain ⟨kx, hkx⟩ := hevx
  obtain ⟨ky, hky⟩ := hevy
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq (by omega : kx ≤ Dx.card)
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq (by omega : ky ≤ Dy.card)
  -- Identify coordinates into 4 groups in `Fin 4`:
  -- `0`: constant-`false` coords; `1`: constant-`true` coords; `2`: `X ∪ Y`; `3`: `(Dx \ X) ∪ (Dy \
  -- Y)`.
  let π : Fin (w + h) → Fin 4 := Fin.addCases
    (fun i => if x i = x'' i then (if x i = true then 1 else 0) else if i ∈ X then 2 else 3)
    (fun j => if y j = y'' j then (if y j = true then 1 else 0) else if j ∈ Y then 2 else 3)
  let g' : (Fin 4 → Bool) → Bool := minor g π
  have hg'_un : IsUnate g' := hmin_un π
  let x1 : Fin w → Bool := fun i => if i ∈ X then true else x i
  let y1 : Fin h → Bool := fun j => if j ∈ Y then true else y j
  let x2 : Fin w → Bool := fun i => if i ∈ X then false else x'' i
  let y2 : Fin h → Bool := fun j => if j ∈ Y then false else y'' j
  have hbase0 : ![false, true, false, false] ∘ π = concatVec x y := by
    ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Function.comp_apply, π, concatVec, Fin.addCases_left, Fin.append_left]
      by_cases he : x i = x'' i
      · simp only [he, ↓reduceIte]; cases x'' i <;> rfl
      · simp only [he, ↓reduceIte]
        have hx0 : x i = false := by
          cases hxi : x i <;> cases hx2 : x'' i
          · rfl
          · rfl
          · have hle := hx i; simp [hxi, hx2, Bool.le_iff_imp] at hle
          · exact absurd (hxi.trans hx2.symm) he
        rw [hx0]; split_ifs <;> rfl
    · simp only [Function.comp_apply, π, concatVec, Fin.addCases_right, Fin.append_right]
      by_cases he : y j = y'' j
      · simp only [he, ↓reduceIte]; cases y'' j <;> rfl
      · simp only [he, ↓reduceIte]
        have hy0 : y j = false := by
          cases hyj : y j <;> cases hy2 : y'' j
          · rfl
          · rfl
          · have hle := hy j; simp [hyj, hy2, Bool.le_iff_imp] at hle
          · exact absurd (hyj.trans hy2.symm) he
        rw [hy0]; split_ifs <;> rfl
  have hbase1 : ![false, true, true, true] ∘ π = concatVec x'' y'' := by
    ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Function.comp_apply, π, concatVec, Fin.addCases_left, Fin.append_left]
      by_cases he : x i = x'' i
      · simp only [he, ↓reduceIte]; cases x'' i <;> rfl
      · simp only [he, ↓reduceIte]
        have hx1 : x'' i = true := by
          cases hxi : x i <;> cases hx2 : x'' i
          · exact absurd (hxi.trans hx2.symm) he
          · rfl
          · have hle := hx i; simp [hxi, hx2, Bool.le_iff_imp] at hle
          · rfl
        rw [hx1]; split_ifs <;> rfl
    · simp only [Function.comp_apply, π, concatVec, Fin.addCases_right, Fin.append_right]
      by_cases he : y j = y'' j
      · simp only [he, ↓reduceIte]; cases y'' j <;> rfl
      · simp only [he, ↓reduceIte]
        have hy1 : y'' j = true := by
          cases hyj : y j <;> cases hy2 : y'' j
          · exact absurd (hyj.trans hy2.symm) he
          · rfl
          · have hle := hy j; simp [hyj, hy2, Bool.le_iff_imp] at hle
          · rfl
        rw [hy1]; split_ifs <;> rfl
  have hmid1 : ![false, true, true, false] ∘ π = concatVec x1 y1 := by
    ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Function.comp_apply, π, concatVec, Fin.addCases_left, Fin.append_left, x1]
      by_cases hiX : i ∈ X
      · have hD := (Finset.mem_filter.1 (hXsub hiX)).2
        have hne : x i ≠ x'' i := by rw [hD.1, hD.2]; decide
        simp only [hne, hiX, ↓reduceIte]; rfl
      · by_cases he : x i = x'' i
        · simp only [he, hiX, ↓reduceIte]; cases x'' i <;> rfl
        · simp only [he, hiX, ↓reduceIte]
          have hx0 : x i = false := by
            cases hxi : x i <;> cases hx2 : x'' i
            · rfl
            · rfl
            · have hle := hx i; simp [hxi, hx2, Bool.le_iff_imp] at hle
            · exact absurd (hxi.trans hx2.symm) he
          rw [hx0]; rfl
    · simp only [Function.comp_apply, π, concatVec, Fin.addCases_right, Fin.append_right, y1]
      by_cases hjY : j ∈ Y
      · have hD := (Finset.mem_filter.1 (hYsub hjY)).2
        have hne : y j ≠ y'' j := by rw [hD.1, hD.2]; decide
        simp only [hne, hjY, ↓reduceIte]; rfl
      · by_cases he : y j = y'' j
        · simp only [he, hjY, ↓reduceIte]; cases y'' j <;> rfl
        · simp only [he, hjY, ↓reduceIte]
          have hy0 : y j = false := by
            cases hyj : y j <;> cases hy2 : y'' j
            · rfl
            · rfl
            · have hle := hy j; simp [hyj, hy2, Bool.le_iff_imp] at hle
            · exact absurd (hyj.trans hy2.symm) he
          rw [hy0]; rfl
  have hmid2 : ![false, true, false, true] ∘ π = concatVec x2 y2 := by
    ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Function.comp_apply, π, concatVec, Fin.addCases_left, Fin.append_left, x2]
      by_cases hiX : i ∈ X
      · have hD := (Finset.mem_filter.1 (hXsub hiX)).2
        have hne : x i ≠ x'' i := by rw [hD.1, hD.2]; decide
        simp only [hne, hiX, ↓reduceIte]; rfl
      · by_cases he : x i = x'' i
        · simp only [he, hiX, ↓reduceIte]; cases x'' i <;> rfl
        · simp only [he, hiX, ↓reduceIte]
          have hx1 : x'' i = true := by
            cases hxi : x i <;> cases hx2 : x'' i
            · exact absurd (hxi.trans hx2.symm) he
            · rfl
            · have hle := hx i; simp [hxi, hx2, Bool.le_iff_imp] at hle
            · rfl
          rw [hx1]; rfl
    · simp only [Function.comp_apply, π, concatVec, Fin.addCases_right, Fin.append_right, y2]
      by_cases hjY : j ∈ Y
      · have hD := (Finset.mem_filter.1 (hYsub hjY)).2
        have hne : y j ≠ y'' j := by rw [hD.1, hD.2]; decide
        simp only [hne, hjY, ↓reduceIte]; rfl
      · by_cases he : y j = y'' j
        · simp only [he, hjY, ↓reduceIte]; cases y'' j <;> rfl
        · simp only [he, hjY, ↓reduceIte]
          have hy1 : y'' j = true := by
            cases hyj : y j <;> cases hy2 : y'' j
            · exact absurd (hyj.trans hy2.symm) he
            · rfl
            · have hle := hy j; simp [hyj, hy2, Bool.le_iff_imp] at hle
            · rfl
          rw [hy1]; rfl
  -- Check weights and ordering for `(x1, y1)` and `(x2, y2)`.
  have hwt_x1 : weight x1 = weight x + kx := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin w => x i = true) X :=
      Finset.disjoint_left.2 fun i hi1 hi2 => by
        have h1 := (Finset.mem_filter.1 hi1).2
        have h2 := (Finset.mem_filter.1 (hXsub hi2)).2.1
        rw [h1] at h2; exact Bool.false_ne_true h2.symm
    have hun : (Finset.univ.filter fun i : Fin w => x1 i = true) =
        (Finset.univ.filter fun i : Fin w => x i = true) ∪ X := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, x1]
      by_cases hi : i ∈ X <;> simp [hi]
    rw [weight, hun, Finset.card_union_of_disjoint hdisj, hXcard]; rfl
  have hwt_y1 : weight y1 = weight y + ky := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin h => y j = true) Y :=
      Finset.disjoint_left.2 fun j hj1 hj2 => by
        have h1 := (Finset.mem_filter.1 hj1).2
        have h2 := (Finset.mem_filter.1 (hYsub hj2)).2.1
        rw [h1] at h2; exact Bool.false_ne_true h2.symm
    have hun : (Finset.univ.filter fun j : Fin h => y1 j = true) =
        (Finset.univ.filter fun j : Fin h => y j = true) ∪ Y := by
      ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, y1]
      by_cases hj : j ∈ Y <;> simp [hj]
    rw [weight, hun, Finset.card_union_of_disjoint hdisj, hYcard]; rfl
  have hwt_x2 : weight x2 = weight x'' - kx := by
    have hsub : X ⊆ Finset.univ.filter fun i : Fin w => x'' i = true := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (hXsub hi)).2.2⟩
    have hsdiff : (Finset.univ.filter fun i : Fin w => x2 i = true) =
        (Finset.univ.filter fun i : Fin w => x'' i = true) \ X := by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, x2]
      by_cases hi : i ∈ X <;> simp [hi]
    rw [weight, hsdiff, Finset.card_sdiff_of_subset hsub, hXcard]; rfl
  have hwt_y2 : weight y2 = weight y'' - ky := by
    have hsub : Y ⊆ Finset.univ.filter fun j : Fin h => y'' j = true := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (hYsub hj)).2.2⟩
    have hsdiff : (Finset.univ.filter fun j : Fin h => y2 j = true) =
        (Finset.univ.filter fun j : Fin h => y'' j = true) \ Y := by
      ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, y2]
      by_cases hj : j ∈ Y <;> simp [hj]
    rw [weight, hsdiff, Finset.card_sdiff_of_subset hsub, hYcard]; rfl
  have hx_le : weight x ≤ weight x'' := Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := hx i; rw [hi] at this; exact Bool.eq_true_of_true_le this
  have hy_le : weight y ≤ weight y'' := Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := hy j; rw [hj] at this; exact Bool.eq_true_of_true_le this
  have hord1 : x ≤ x1 ∧ x1 ≤ x'' ∧ y ≤ y1 ∧ y1 ≤ y'' :=
    ⟨fun i => by dsimp [x1]; split_ifs <;> [exact Bool.le_true _; exact le_rfl],
     fun i => by
       dsimp [x1]; split_ifs with hi
       · rw [(Finset.mem_filter.1 (hXsub hi)).2.2]
       · exact hx i,
     fun j => by dsimp [y1]; split_ifs <;> [exact Bool.le_true _; exact le_rfl],
     fun j => by
       dsimp [y1]; split_ifs with hj
       · rw [(Finset.mem_filter.1 (hYsub hj)).2.2]
       · exact hy j⟩
  have hord2 : x ≤ x2 ∧ x2 ≤ x'' ∧ y ≤ y2 ∧ y2 ≤ y'' :=
    ⟨fun i => by
       dsimp [x2]; split_ifs with hi
       · rw [(Finset.mem_filter.1 (hXsub hi)).2.1]
       · exact hx i,
     fun i => by dsimp [x2]; split_ifs <;> [exact Bool.false_le _; exact le_rfl],
     fun j => by
       dsimp [y2]; split_ifs with hj
       · rw [(Finset.mem_filter.1 (hYsub hj)).2.1]
       · exact hy j,
     fun j => by dsimp [y2]; split_ifs <;> [exact Bool.false_le _; exact le_rfl]⟩
  -- Use unateness of `g'` at coordinate `2`!
  have hg'0 : g' ![false, true, false, false] = a := by
    change g (![false, true, false, false] ∘ π) = a
    rw [hbase0, h1]
  have hg'1 : g' ![false, true, true, true] = a := by
    change g (![false, true, true, true] ∘ π) = a
    rw [hbase1, h2]
  have hg'm1 : g' ![false, true, true, false] = g (concatVec x1 y1) := by
    change g (![false, true, true, false] ∘ π) = g (concatVec x1 y1)
    rw [hmid1]
  have hg'm2 : g' ![false, true, false, true] = g (concatVec x2 y2) := by
    change g (![false, true, false, true] ∘ π) = g (concatVec x2 y2)
    rw [hmid2]
  rcases hg'_un 2 with hup | hdn
  · cases a
    · have hle := hup ![false, true, true, true]
      have hu0 : Function.update ![false, true, true, true] 2 false =
        ![false, true, false, true] := by
        ext k; fin_cases k <;> rfl
      have hu1 : Function.update ![false, true, true, true] 2 true =
        ![false, true, true, true] := by
        ext k; fin_cases k <;> rfl
      rw [hu0, hu1, hg'1, hg'm2] at hle
      exact ⟨x2, y2, hord2.1, hord2.2.1, hord2.2.2.1, hord2.2.2.2, by omega, by omega,
        Bool.eq_false_of_le_false hle⟩
    · have hle := hup ![false, true, false, false]
      have hu0 : Function.update ![false, true, false, false] 2 false =
        ![false, true, false, false] := by
        ext k; fin_cases k <;> rfl
      have hu1 : Function.update ![false, true, false, false] 2 true =
        ![false, true, true, false] := by
        ext k; fin_cases k <;> rfl
      rw [hu0, hu1, hg'0, hg'm1] at hle
      exact ⟨x1, y1, hord1.1, hord1.2.1, hord1.2.2.1, hord1.2.2.2, by omega, by omega,
        Bool.eq_true_of_true_le hle⟩
  · cases a
    · have hle := hdn ![false, true, false, false]
      have hu0 : Function.update ![false, true, false, false] 2 false =
        ![false, true, false, false] := by
        ext k; fin_cases k <;> rfl
      have hu1 : Function.update ![false, true, false, false] 2 true =
        ![false, true, true, false] := by
        ext k; fin_cases k <;> rfl
      rw [hu0, hu1, hg'0, hg'm1] at hle
      exact ⟨x1, y1, hord1.1, hord1.2.1, hord1.2.2.1, hord1.2.2.2, by omega, by omega,
        Bool.eq_false_of_le_false hle⟩
    · have hle := hdn ![false, true, true, true]
      have hu0 : Function.update ![false, true, true, true] 2 false =
        ![false, true, false, true] := by
        ext k; fin_cases k <;> rfl
      have hu1 : Function.update ![false, true, true, true] 2 true =
        ![false, true, true, true] := by
        ext k; fin_cases k <;> rfl
      rw [hu0, hu1, hg'1, hg'm2] at hle
      exact ⟨x2, y2, hord2.1, hord2.2.1, hord2.2.2.1, hord2.2.2.2, by omega, by omega,
        Bool.eq_true_of_true_le hle⟩

/-- **Claim 5.6** (`monotonicity/s.unate.tex:188-196`, `appendix/s.unate.tex:268-279`):
given `{f_k} ⊆ M` converging sharply along `T : MonoCurve`, for every `w, h ≥ 1` there exists
`g ∈ M` of arity `w + h` matching `T` on every grid point `(i/w, j/h) ∉ T`. -/
theorem sign_symmetric_minors {M : Minion Bool Bool}
    {nn : ℕ → ℕ} {hn : ∀ k, 0 < nn k} {ff : ∀ k, (Fin (nn k) → Bool) → Bool} {T : MonoCurve}
    (hmem : ∀ k, M.mem (hn k) (ff k))
    (hlt : ∀ P : ℝ × ℝ, P.1 ∈ Set.Icc 0 1 → P.2 ∈ Set.Icc 0 1 → MonoCurve.lt P T →
      Filter.Tendsto (fun k => unateExpect (ff k) P.1 P.2) Filter.atTop (nhds 0))
    (hgt : ∀ P : ℝ × ℝ, P.1 ∈ Set.Icc 0 1 → P.2 ∈ Set.Icc 0 1 → MonoCurve.gt P T →
      Filter.Tendsto (fun k => unateExpect (ff k) P.1 P.2) Filter.atTop (nhds 1))
    {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    ∃ g : (Fin (w + h) → Bool) → Bool, M.mem (by omega) g ∧
      ∀ (x : Fin w → Bool) (y : Fin h → Bool),
        (MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
          g (concatVec x y) = true) ∧
        (MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
          g (concatVec x y) = false) := by
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (w + h)
  have hδ : 0 < δ := by positivity
  -- Pick `K` simultaneously large for all `(i, j) ∈ Fin (w + 1) × Fin (h + 1)` off `T`.
  have hK_pair (p : Fin (w + 1) × Fin (h + 1)) :
      ∃ K : ℕ, ∀ k ≥ K,
        (MonoCurve.gt ((p.1.val : ℝ) / (w : ℝ), (p.2.val : ℝ) / (h : ℝ)) T →
          1 - δ < unateExpect (ff k) ((p.1.val : ℝ) / (w : ℝ)) ((p.2.val : ℝ) / (h : ℝ))) ∧
        (MonoCurve.lt ((p.1.val : ℝ) / (w : ℝ), (p.2.val : ℝ) / (h : ℝ)) T →
          unateExpect (ff k) ((p.1.val : ℝ) / (w : ℝ)) ((p.2.val : ℝ) / (h : ℝ)) < δ) := by
    let P : ℝ × ℝ := ((p.1.val : ℝ) / (w : ℝ), (p.2.val : ℝ) / (h : ℝ))
    have hP1 : P.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ p.1.isLt)⟩
    have hP2 : P.2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ p.2.isLt)⟩
    by_cases hG : MonoCurve.gt P T
    · obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (hgt P hP1 hP2 hG) δ hδ
      refine ⟨K, fun k hk => ⟨fun _ => ?_, fun hL => ?_⟩⟩
      · have := (abs_lt.1 (by simpa [Real.dist_eq] using hK k hk)).1; linarith
      · dsimp [MonoCurve.gt, MonoCurve.lt] at hG hL; linarith
    · by_cases hL : MonoCurve.lt P T
      · obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (hlt P hP1 hP2 hL) δ hδ
        refine ⟨K, fun k hk => ⟨fun h => (hG h).elim, fun _ => ?_⟩⟩
        have := (abs_lt.1 (by simpa [Real.dist_eq] using hK k hk)).2; linarith
      · exact ⟨0, fun _ _ => ⟨fun h => (hG h).elim, fun h => (hL h).elim⟩⟩
  choose K_p hK_p using hK_pair
  let K₀ := Finset.univ.sup K_p
  obtain ⟨π, hπ⟩ := unate_random_minor hw hh (ff K₀)
  refine ⟨minor (ff K₀) π, M.minor_closed (hn K₀) (by omega) π (hmem K₀), fun x y => ?_⟩
  let px : Fin (w + 1) := ⟨weight x, Nat.lt_succ_of_le (by simpa using weight_le x)⟩
  let py : Fin (h + 1) := ⟨weight y, Nat.lt_succ_of_le (by simpa using weight_le y)⟩
  have hK0 := hK_p (px, py) K₀ (Finset.le_sup (Finset.mem_univ (px, py)))
  exact ⟨fun hG => (hπ x y).1 (hK0.1 hG), fun hL => (hπ x y).2 (hK0.2 hL)⟩


end Papers.arxiv_2604_22742
