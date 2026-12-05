module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22073.Construction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birkhoff Sum Decompositions and Exact Scale-Separation Identities

Formalizes the exact algebraic decompositions of Section 2.1 of `arXiv:2610.22073`:

- `birkhoffSum`: Birkhoff partial sums `S_n(g)(x) = ∑_{m=0}^{n-1} g(T^[m] x)`.
- Equations (2) and (3) (`birkhoffSum_specialTerm_of_lt_pSeq` and
  `birkhoffSum_specialTerm_of_pSeq_le`): exact window weight formulas for `S_n(f_k)` in the
  regimes `n < p_k` and `p_k ≤ n`.
- Low-scale coboundary telescoping (`birkhoffSum_specialTerm_eq_sub_shift`,
  `partIII_eq_sum_gBlock_sub`): `S_n(f_k) = g_k - U^n g_k` for `d_k ≤ n`.
- Three-scale decomposition (`birkhoffSum_specialFunRaw_eq_split`):
  `S_n(F_raw) =ᵐ[μ] I(n) + II(n) + III(n)` where `F_raw = ∑_{k=2}^∞ f_k = σ f`.
- Equation (7) (`partII_sub_sum_indepZ_eq` and `partY_eq_overlap_sum`):
  `II(n) - ∑_{j=1}^n Z_j = 𝒳(n) - Y(n)` and the simplified overlap representation of `Y(n)`.

## Main declarations

- `Papers.«arxiv-2610.22073».birkhoffSum`
- `Papers.«arxiv-2610.22073».birkhoffSum_specialTerm_of_lt_pSeq`
- `Papers.«arxiv-2610.22073».birkhoffSum_specialTerm_of_pSeq_le`
- `Papers.«arxiv-2610.22073».gBlock`,
  `Papers.«arxiv-2610.22073».birkhoffSum_specialTerm_eq_sub_shift`
- `Papers.«arxiv-2610.22073».partI`, `Papers.«arxiv-2610.22073».partII`,
  `Papers.«arxiv-2610.22073».partIII`, `Papers.«arxiv-2610.22073».partITrunc`
- `Papers.«arxiv-2610.22073».birkhoffSum_specialFunRaw_eq_split`
- `Papers.«arxiv-2610.22073».partX`, `Papers.«arxiv-2610.22073».partY`
- `Papers.«arxiv-2610.22073».partII_sub_sum_indepZ_eq`,
  `Papers.«arxiv-2610.22073».partY_eq_overlap_sum`.

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 2.1 equations (2), (3), and `I(n) + II(n) + III(n)` (lines 277–333):
  `birkhoffSum_specialFunRaw_eq_split`, `birkhoffSum_specialTerm_of_lt_pSeq`,
  `birkhoffSum_specialTerm_of_pSeq_le`.
- Section 2.1 low-scale telescoping (lines 355–363): `gBlock`,
  `birkhoffSum_specialTerm_eq_sub_shift`, `partIII_eq_sum_gBlock_sub`.
- Section 2.1 equation (7) and overlap identity (lines 400–433): `partX`, `partY`,
  `partII_sub_sum_indepZ_eq`, `partY_eq_overlap_sum`.

## Formalization notes

See `Papers/arxiv-2610.22073/README.md` (`## Formalization Notes`):
`birkhoffSum_specialFunRaw_eq_split` holds for
`specialFunRaw = σ • specialFun = ∑_{k=2}^∞ f_k` (line 279 in the source omits the `σ` factor
from line 201 `f = (1/σ) ∑_{k=2}^∞ f_k`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_22073

section AlgebraicSplits

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- Birkhoff sum `S_n(g)(x) = ∑_{m=0}^{n-1} g(T^[m] x)`. -/
def birkhoffSum (g : X → ℝ) (T : X → X) (n : ℕ) (x : X) : ℝ :=
  ∑ m ∈ Finset.range n, g (T^[m] x)

omit [MeasurableSpace X] in
lemma birkhoffSum_def (g : X → ℝ) (T : X → X) (n : ℕ) (x : X) :
    birkhoffSum g T n x = ∑ m ∈ Finset.range n, g (T^[m] x) := rfl

lemma measurable_birkhoffSum {g : X → ℝ} (hg : Measurable g) (hT : Measurable T) (n : ℕ) :
    Measurable (birkhoffSum g T n) :=
  Finset.measurable_sum _ fun m _ ↦ hg.comp (hT.iterate m)

omit [MeasurableSpace X] in
lemma birkhoffSum_const_mul (c : ℝ) (g : X → ℝ) (T : X → X) (n : ℕ) (x : X) :
    birkhoffSum (fun y ↦ c * g y) T n x = c * birkhoffSum g T n x := by
  simp [birkhoffSum, Finset.mul_sum]

/-- Double-sum fiber-counting identity for `∑_{m=0}^{n-1} ∑_{i=1}^p w(m + i)` in both regimes
`n < p` (eq. (2)) and `p ≤ n` (eq. (3)). -/
private lemma double_sum_window_split (w : ℕ → ℝ) {n p : ℕ} (hp : 1 ≤ p) :
    (n < p →
      ∑ m ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 p, w (m + i) =
        ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * w j +
        ∑ j ∈ Finset.Icc n p, (n : ℝ) * w j +
        ∑ j ∈ Finset.Icc (p + 1) (n + p - 1), ((n + p - j : ℕ) : ℝ) * w j) ∧
    (p ≤ n →
      ∑ m ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 p, w (m + i) =
        ∑ j ∈ Finset.Icc 1 (p - 1), (j : ℝ) * w j +
        ∑ j ∈ Finset.Icc p n, (p : ℝ) * w j +
        ∑ j ∈ Finset.Icc (n + 1) (n + p - 1), ((n + p - j : ℕ) : ℝ) * w j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · constructor
    · intro _
      simp
    · intro hpn; omega
  let fiber : ℕ → Finset (ℕ × ℕ) := fun j ↦
    (Finset.range n ×ˢ Finset.Icc 1 p).filter (fun q ↦ q.1 + q.2 = j)
  have hfib : ∑ m ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 p, w (m + i) =
      ∑ j ∈ Finset.Icc 1 (n + p - 1), ((fiber j).card : ℝ) * w j := by
    rw [← Finset.sum_product']
    have hmap : ∀ q ∈ Finset.range n ×ˢ Finset.Icc 1 p,
        q.1 + q.2 ∈ Finset.Icc 1 (n + p - 1) := by
      intro q hq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq
      rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun q ↦ w (q.1 + q.2))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : ∑ q ∈ fiber j, w (q.1 + q.2) = ∑ _ ∈ fiber j, w j :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [(Finset.mem_filter.mp hq).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ j ∈ Finset.Icc 1 (n + p - 1),
      (fiber j).card =
        if j ≤ n then (if j ≤ p then j else p) else (if j ≤ p then n else n + p - j) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hbij : fiber j =
        (Finset.Icc (j - p) (min (n - 1) (j - 1))).image (fun m ↦ (m, j - m)) := by
      ext ⟨m, i⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_image, Prod.mk.injEq, le_min_iff]
      constructor
      · rintro ⟨⟨hm, hi1, hip⟩, hmi⟩
        exact ⟨m, ⟨by omega, by omega, by omega⟩, rfl, by omega⟩
      · rintro ⟨m', ⟨hm1, hm2, hm3⟩, rfl, rfl⟩
        exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.injEq .. |>.mp h).1),
      Nat.card_Icc]
    split_ifs <;> omega
  constructor
  · intro hnp
    have h1 : Finset.Icc 1 (n + p - 1) =
        Finset.Icc 1 (n - 1) ∪ (Finset.Icc n p ∪ Finset.Icc (p + 1) (n + p - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hfib, h1, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_union] at hj1 hj2; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc] at hj1 hj2; omega), ← add_assoc]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        rw [hcard j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        rw [hcard j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        by_cases hjn : j ≤ n
        · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; congr 2; omega
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      rw [hcard j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  · intro hpn
    have h1 : Finset.Icc 1 (n + p - 1) =
        Finset.Icc 1 (p - 1) ∪ (Finset.Icc p n ∪ Finset.Icc (n + 1) (n + p - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hfib, h1, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_union] at hj1 hj2; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc] at hj1 hj2; omega), ← add_assoc]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        rw [hcard j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        rw [hcard j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ite_eq_left_iff.mpr (by omega)]
        by_cases hjp : j ≤ p
        · rw [ite_eq_left_iff.mpr (by omega)]; congr 2; omega
        · rw [ite_eq_right_iff.mpr (by omega)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      rw [hcard j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- **Equation (2)** (`\label{eq: p_k>n}`, line 318): exact decomposition of `S_n(f_k)` when
`n < p_k`. -/
theorem birkhoffSum_specialTerm_of_lt_pSeq (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    {n k : ℕ} (hk : 2 ≤ k) (hnp : n < pSeq k) (x : X) :
    birkhoffSum (specialTerm fam T k) T n x =
      (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * alphaSeq k *
          (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) +
      (∑ j ∈ Finset.Icc n (pSeq k), (n : ℝ) * alphaSeq k *
          (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) +
      (∑ j ∈ Finset.Icc (pSeq k + 1) (n + pSeq k - 1), ((n + pSeq k - j : ℕ) : ℝ) * alphaSeq k *
          (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) := by
  have hp1 : 1 ≤ pSeq k := pSeq_pos hk
  let w : ℕ → ℝ := fun j ↦ alphaSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))
  have hlhs : birkhoffSum (specialTerm fam T k) T n x =
      ∑ m ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 (pSeq k), w (m + i) := by
    simp only [birkhoffSum, specialTerm_def, blockSum_def, fBar_def, w, ← Finset.sum_sub_distrib,
      ← Function.iterate_add_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm i m, ← add_assoc]
    ring_nf
  rw [hlhs, (double_sum_window_split w hp1).1 hnp]
  dsimp [w]
  simp only [← mul_assoc]

/-- **Equation (3)** (`\label{eq: n>=p_k}`, line 322): exact decomposition of `S_n(f_k)` when
`p_k ≤ n`. -/
theorem birkhoffSum_specialTerm_of_pSeq_le (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    {n k : ℕ} (hk : 2 ≤ k) (hpn : pSeq k ≤ n) (x : X) :
    birkhoffSum (specialTerm fam T k) T n x =
      (∑ j ∈ Finset.Icc 1 (pSeq k - 1), (j : ℝ) * alphaSeq k *
          (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) +
      (∑ j ∈ Finset.Icc (pSeq k) n, (pSeq k : ℝ) * alphaSeq k *
          (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) +
      (∑ j ∈ Finset.Icc (n + 1) (n + pSeq k - 1), ((n + pSeq k - j : ℕ) : ℝ) * alphaSeq k *
          (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) := by
  have hp1 : 1 ≤ pSeq k := pSeq_pos hk
  let w : ℕ → ℝ := fun j ↦ alphaSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))
  have hlhs : birkhoffSum (specialTerm fam T k) T n x =
      ∑ m ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 (pSeq k), w (m + i) := by
    simp only [birkhoffSum, specialTerm_def, blockSum_def, fBar_def, w, ← Finset.sum_sub_distrib,
      ← Function.iterate_add_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm i m, ← add_assoc]
    ring_nf
  rw [hlhs, (double_sum_window_split w hp1).2 hpn]
  dsimp [w]
  simp only [← mul_assoc]

/-- Block sum `g_k = ∑_{j=0}^{d_k - 1} ∑_{i=1}^{p_k} U^{i+j} f̄_k` (Section 2.1, line 361). -/
def gBlock (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (k : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range (dSeq k), blockSum fam T k (T^[j] x)

lemma gBlock_def (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (k : ℕ) (x : X) :
    gBlock fam T k x = ∑ j ∈ Finset.range (dSeq k), blockSum fam T k (T^[j] x) := rfl

lemma gBlock_eq_fiber_sum (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    (k : ℕ) (x : X) :
    gBlock fam T k x =
      ∑ l ∈ Finset.Icc 1 (dSeq k + pSeq k - 1),
        alphaSeq k *
          ((((Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k)).filter
            (fun q ↦ q.1 + q.2 = l)).card : ℝ)) * fam.hBar k (T^[l] x) := by
  unfold gBlock
  simp_rw [blockSum_def, fBar_def]
  rw [Finset.sum_comm, ← Finset.sum_product']
  have hmaps : ∀ q ∈ Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k),
      q.1 + q.2 ∈ Finset.Icc 1 (dSeq k + pSeq k - 1) := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun q ↦ alphaSeq k * fam.hBar k (T^[q.1] (T^[q.2] x)))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcongr : ∑ q ∈ (Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k)).filter
        (fun q ↦ q.1 + q.2 = l), alphaSeq k * fam.hBar k (T^[q.1] (T^[q.2] x)) =
      ∑ _ ∈ (Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k)).filter
        (fun q ↦ q.1 + q.2 = l), alphaSeq k * fam.hBar k (T^[l] x) :=
    Finset.sum_congr rfl fun q hq ↦ by
      rw [← Function.iterate_add_apply, (Finset.mem_filter.mp hq).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  ring

lemma fiber_card_gBlock_le (k l : ℕ) :
    (((Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k)).filter
      (fun q ↦ q.1 + q.2 = l)).card) ≤ pSeq k := by
  have hsub : (Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k)).filter
      (fun q ↦ q.1 + q.2 = l) ⊆ (Finset.Icc 1 (pSeq k)).image (fun i ↦ (i, l - i)) := by
    intro ⟨i, j⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
      Finset.mem_image, Prod.mk.injEq] at hq ⊢
    exact ⟨i, ⟨hq.1.1.1, hq.1.1.2⟩, rfl, by omega⟩
  calc ((Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k)).filter
        (fun q ↦ q.1 + q.2 = l)).card
      ≤ ((Finset.Icc 1 (pSeq k)).image (fun i ↦ (i, l - i))).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (pSeq k)).card := Finset.card_image_le
    _ = pSeq k := by simp

/-- Low-scale telescoping identity `S_n(f_k) = g_k - U^n g_k` for `d_k ≤ n` (line 357). -/
theorem birkhoffSum_specialTerm_eq_sub_shift (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    {n k : ℕ} (hdn : dSeq k ≤ n) (x : X) :
    birkhoffSum (specialTerm fam T k) T n x = gBlock fam T k x - gBlock fam T k (T^[n] x) := by
  unfold birkhoffSum gBlock
  simp_rw [specialTerm_def]
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ m ∈ Finset.range n, blockSum fam T k (T^[dSeq k] (T^[m] x)) =
      ∑ m ∈ Finset.Ico (dSeq k) (n + dSeq k), blockSum fam T k (T^[m] x) := by
    have hbij : Finset.Ico (dSeq k) (n + dSeq k) = (Finset.range n).image (fun m ↦ m + dSeq k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h; exact ⟨m - dSeq k, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Function.iterate_add_apply, add_comm]
  have hrhs : ∑ j ∈ Finset.range (dSeq k), blockSum fam T k (T^[j] (T^[n] x)) =
      ∑ m ∈ Finset.Ico n (n + dSeq k), blockSum fam T k (T^[m] x) := by
    have hbij : Finset.Ico n (n + dSeq k) = (Finset.range (dSeq k)).image (fun j ↦ j + n) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h; exact ⟨m - n, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Function.iterate_add_apply]
  rw [hshift, hrhs]
  have hsplit1 : Finset.range n = Finset.range (dSeq k) ∪ Finset.Ico (dSeq k) n := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hsplit2 : Finset.Ico (dSeq k) (n + dSeq k) =
      Finset.Ico (dSeq k) n ∪ Finset.Ico n (n + dSeq k) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit1, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega),
    hsplit2, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1 h2; omega)]
  ring

/-- Low-scale Birkhoff sum `III(n) = ∑_{k : d_k < n} S_n(f_k)` (line 283). -/
def partIII (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (n : ℕ) (x : X) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n), birkhoffSum (specialTerm fam T k) T n x

/-- Middle-scale Birkhoff sum `II(n) = ∑_{k : p_k ≤ n ≤ d_k} S_n(f_k)` (line 284). -/
def partII (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (n : ℕ) (x : X) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
    birkhoffSum (specialTerm fam T k) T n x

/-- High-scale tail Birkhoff sum `I(n) = ∑_{k : p_k > n} S_n(f_k)` (line 285). -/
def partI (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (n : ℕ) (x : X) : ℝ :=
  ∑' k : ℕ, if 2 ≤ k ∧ n < pSeq k then birkhoffSum (specialTerm fam T k) T n x else 0

/-- Truncated high-scale sum `I_K(n) = ∑_{k ∈ Icc 2 K, p_k > n} S_n(f_k)`. -/
def partITrunc (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (n K : ℕ) (x : X) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k), birkhoffSum (specialTerm fam T k) T n x

lemma partITrunc_def (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (n K : ℕ) (x : X) :
    partITrunc fam T n K x =
      ∑ k ∈ (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k),
        birkhoffSum (specialTerm fam T k) T n x := rfl

lemma partIII_eq_sum_gBlock_sub (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    (n : ℕ) (x : X) :
    partIII fam T n x =
      (∑ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n), gBlock fam T k x) -
      (∑ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n), gBlock fam T k (T^[n] x)) := by
  unfold partIII
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact birkhoffSum_specialTerm_eq_sub_shift fam T (Finset.mem_filter.mp hk).2.le x

/-- **Three-scale decomposition** `S_n(F_raw) =ᵐ[μ] I(n) + II(n) + III(n)` (line 279). -/
theorem birkhoffSum_specialFunRaw_eq_split [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) (n : ℕ) :
    birkhoffSum (specialFunRaw fam T) T n =ᵐ[μ]
      fun x ↦ partI fam T n x + partII fam T n x + partIII fam T n x := by
  let g : ℕ → X → ℝ := fun k x ↦ if 2 ≤ k then specialTerm fam T k x else 0
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    dsimp [g]; split_ifs
    · exact measurable_specialTerm fam hT.measurable k
    · exact measurable_const
  have hg_sum : (∑' k, eLpNorm (g k) 2 μ) ≠ ∞ :=
    tsum_eLpNorm_specialTerm_ne_top fam hT
  have hlint_lt : ∫⁻ x, ∑' k, ‖g k x‖ₑ ∂μ < ∞ := by
    rw [lintegral_tsum (fun k ↦ (hg_meas k).eNorm.aemeasurable)]
    have hle : ∀ k, ∫⁻ x, ‖g k x‖ₑ ∂μ ≤ eLpNorm (g k) 2 μ := fun k ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hg_meas k).aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (tsum_le_tsum hle).trans_lt (lt_top_iff_ne_top.mpr hg_sum)
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun k ↦ g k x) := by
    have hae_lt : ∀ᵐ x ∂μ, (∑' k, ‖g k x‖ₑ) < ∞ :=
      ae_lt_top (Measurable.tsum fun k ↦ (hg_meas k).eNorm) hlint_lt.ne
    filter_upwards [hae_lt] with x hx
    have hsum_norm : Summable (fun k ↦ (‖g k x‖ₑ).toReal) := ENNReal.summable_toReal hx.ne
    have heq_norm : (fun k ↦ (‖g k x‖ₑ).toReal) = fun k ↦ ‖g k x‖ := by
      ext k; exact toReal_eNorm (g k x)
    rw [heq_norm] at hsum_norm
    exact hsum_norm.of_norm
  have hae_all : ∀ᵐ x ∂μ, ∀ m ∈ Finset.range n, Summable (fun k ↦ g k (T^[m] x)) :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun m _ ↦
      (hT.iterate m).quasiMeasurePreserving.ae hae_sum
  filter_upwards [hae_all] with x hx
  have hsum_comm : birkhoffSum (specialFunRaw fam T) T n x =
      ∑' k : ℕ, birkhoffSum (g k) T n x := by
    unfold birkhoffSum
    simp_rw [specialFunRaw_def]
    change ∑ m ∈ Finset.range n, ∑' k : ℕ, g k (T^[m] x) =
      ∑' k : ℕ, ∑ m ∈ Finset.range n, g k (T^[m] x)
    exact (Summable.tsum_finsetSum hx).symm
  rw [hsum_comm]
  let N : ℕ := max (n + 2) (kUpperBound n + 1)
  have hsum_b : Summable (fun k ↦ birkhoffSum (g k) T n x) := by
    unfold birkhoffSum
    suffices ∀ s : Finset ℕ, (∀ m ∈ s, Summable (fun k ↦ g k (T^[m] x))) →
        Summable (fun k ↦ ∑ m ∈ s, g k (T^[m] x)) from this (Finset.range n) hx
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      simp_rw [Finset.sum_insert hm]
      exact (hs m (Finset.mem_insert_self m s)).add
        (ih fun m' hm' ↦ hs m' (Finset.mem_insert_of_mem hm'))
  have hsum_I : Summable (fun k : ℕ ↦
      if 2 ≤ k ∧ n < pSeq k then birkhoffSum (specialTerm fam T k) T n x else 0) := by
    refine hsum_b.norm.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk2 : 2 ≤ k := by omega
    have hnp : n < pSeq k := by
      by_contra hle; push Not at hle
      have := k_le_kUpperBound_of_pSeq_le hle; omega
    simp [g, hk2, hnp]
  have hsplit_tsum : ∑' k : ℕ, birkhoffSum (g k) T n x =
      (∑ k ∈ Finset.range N, birkhoffSum (g k) T n x) +
      ∑' k : ℕ, birkhoffSum (g (k + N)) T n x :=
    (hsum_b.sum_add_tsum_nat_add N).symm
  have hsplit_I : partI fam T n x =
      (∑ k ∈ Finset.range N,
        if 2 ≤ k ∧ n < pSeq k then birkhoffSum (specialTerm fam T k) T n x else 0) +
      ∑' k : ℕ,
        if 2 ≤ k + N ∧ n < pSeq (k + N) then
          birkhoffSum (specialTerm fam T (k + N)) T n x
        else 0 := by
    unfold partI
    exact (hsum_I.sum_add_tsum_nat_add N).symm
  have htail_eq : ∑' k : ℕ, birkhoffSum (g (k + N)) T n x =
      ∑' k : ℕ,
        if 2 ≤ k + N ∧ n < pSeq (k + N) then
          birkhoffSum (specialTerm fam T (k + N)) T n x
        else 0 := by
    refine tsum_congr fun k ↦ ?_
    have hk2 : 2 ≤ k + N := by omega
    have hnp : n < pSeq (k + N) := by
      by_contra hle; push Not at hle
      have := k_le_kUpperBound_of_pSeq_le hle; omega
    simp [g, hk2, hnp]
  rw [hsplit_tsum, htail_eq, hsplit_I]
  suffices hfin : ∑ k ∈ Finset.range N, birkhoffSum (g k) T n x =
      (∑ k ∈ Finset.range N,
        if 2 ≤ k ∧ n < pSeq k then birkhoffSum (specialTerm fam T k) T n x else 0) +
      partII fam T n x + partIII fam T n x by
    linarith
  have hII_eq : partII fam T n x =
      ∑ k ∈ Finset.range N,
        if 2 ≤ k ∧ pSeq k ≤ n ∧ n ≤ dSeq k then birkhoffSum (specialTerm fam T k) T n x else 0 := by
    unfold partII
    rw [← Finset.sum_filter]
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hk.1.1, hk.2⟩
    · rw [Finset.mem_filter] at hk
      exact False.elim (hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk.2.1, k_le_kUpperBound_of_pSeq_le hk.2.2.1⟩, hk.2.2⟩))
  have hIII_eq : partIII fam T n x =
      ∑ k ∈ Finset.range N,
        if 2 ≤ k ∧ dSeq k < n then birkhoffSum (specialTerm fam T k) T n x else 0 := by
    unfold partIII
    rw [← Finset.sum_filter]
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hk.1.1, hk.2⟩
    · rw [Finset.mem_filter] at hk
      have hlt_pow : k < dSeq k := Nat.lt_two_pow_self
      exact False.elim (hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk.2.1, by omega⟩, hk.2.2⟩))
  rw [hII_eq, hIII_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk2 : 2 ≤ k
  · have hp_lt_d : pSeq k < dSeq k := pSeq_lt_dSeq hk2
    have hgk : birkhoffSum (g k) T n x = birkhoffSum (specialTerm fam T k) T n x := by
      unfold birkhoffSum; simp [g, hk2]
    rw [hgk]
    by_cases hnp : n < pSeq k
    · have h1 : ¬ (2 ≤ k ∧ pSeq k ≤ n ∧ n ≤ dSeq k) := by omega
      have h2 : ¬ (2 ≤ k ∧ dSeq k < n) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk2, hnp⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      ring
    · by_cases hnd : n ≤ dSeq k
      · have h0 : ¬ (2 ≤ k ∧ n < pSeq k) := by omega
        have h1 : 2 ≤ k ∧ pSeq k ≤ n ∧ n ≤ dSeq k := ⟨hk2, by omega, hnd⟩
        have h2 : ¬ (2 ≤ k ∧ dSeq k < n) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        ring
      · have h0 : ¬ (2 ≤ k ∧ n < pSeq k) := by omega
        have h1 : ¬ (2 ≤ k ∧ pSeq k ≤ n ∧ n ≤ dSeq k) := by omega
        have h2 : 2 ≤ k ∧ dSeq k < n := ⟨hk2, by omega⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        ring
  · have hgk : birkhoffSum (g k) T n x = 0 := by
      unfold birkhoffSum; simp [g, hk2]
    rw [hgk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk2)]
    ring

/-- Boundary remainder `𝒳(n)` in equation (7) (Section 2.1, line 406). -/
def partX (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (n : ℕ) (x : X) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
    ((∑ j ∈ Finset.Icc 1 (pSeq k - 1), (j : ℝ) * alphaSeq k *
        (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) +
     (∑ j ∈ Finset.Icc (n + 1) (n + pSeq k - 1), ((n + pSeq k - j : ℕ) : ℝ) * alphaSeq k *
        (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))))

lemma partX_def (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (n : ℕ) (x : X) :
    partX fam T n x =
      ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
        ((∑ j ∈ Finset.Icc 1 (pSeq k - 1), (j : ℝ) * alphaSeq k *
            (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) +
         (∑ j ∈ Finset.Icc (n + 1) (n + pSeq k - 1), ((n + pSeq k - j : ℕ) : ℝ) * alphaSeq k *
            (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x)))) := rfl

/-- Overlap remainder `Y(n)` in equation (7) (Section 2.1, line 407). -/
def partY (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (n : ℕ) (x : X) : ℝ :=
  (∑ j ∈ Finset.Icc 1 n, indepZ fam T j x) -
  ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
    ∑ j ∈ Finset.Icc (pSeq k) n,
      (pSeq k : ℝ) * alphaSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))

/-- **Equation (7)** (`\label{eq: II(n) minus iid}`, line 402):
`II(n) - ∑_{j=1}^n Z_j = 𝒳(n) - Y(n)`. -/
theorem partII_sub_sum_indepZ_eq (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    (n : ℕ) (x : X) :
    partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x =
      partX fam T n x - partY fam T n x := by
  have hII : partII fam T n x =
      partX fam T n x +
      ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
        ∑ j ∈ Finset.Icc (pSeq k) n,
          (pSeq k : ℝ) * alphaSeq k *
            (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x)) := by
    unfold partII partX
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_filter.mp hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk'.1).1
    rw [birkhoffSum_specialTerm_of_pSeq_le fam T hk2 hk'.2.1 x]
    ring
  unfold partY
  linarith

/-- Simplified overlap expansion of `Y(n)` (Section 2.1, line 430):
`Y(n) = ∑_{j=1}^n ∑_{k : p_k ≤ j ≤ d_k < n} a_k (h̄_k ∘ T^j - h̄_k ∘ T^{j + d_k})`. -/
theorem partY_eq_overlap_sum (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    (n : ℕ) (x : X) :
    partY fam T n x =
      ∑ j ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
          aSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x)) := by
  unfold partY
  have hZ : ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x =
      ∑ j ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
          aSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [indepZ_eq_sum_aSeq]
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hku : kUpperBound j ≤ kUpperBound n := by rw [kUpperBound_def, kUpperBound_def]; gcongr
      exact ⟨⟨hk.1.1, hk.1.2.trans hku⟩, hk.2⟩
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact False.elim (hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk.1.1, k_le_kUpperBound_of_pSeq_le hk.2.1⟩, hk.2⟩))
  have hsub :
      (∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
        ∑ j ∈ Finset.Icc (pSeq k) n,
          (pSeq k : ℝ) * alphaSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) =
      ∑ j ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ n ≤ dSeq k),
          aSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x)) := by
    have hrewrite :
        (∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
          ∑ j ∈ Finset.Icc (pSeq k) n,
            (pSeq k : ℝ) * alphaSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))) =
        ∑ k ∈ Finset.Icc 2 (kUpperBound n),
          ∑ j ∈ Finset.Icc 1 n,
            if pSeq k ≤ j ∧ j ≤ dSeq k ∧ n ≤ dSeq k then
              aSeq k * (fam.hBar k (T^[j] x) - fam.hBar k (T^[j + dSeq k] x))
            else 0 := by
      have ha_eq : ∀ k, (pSeq k : ℝ) * alphaSeq k = aSeq k := fun _ ↦ rfl
      simp_rw [ha_eq]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hkcond : pSeq k ≤ n ∧ n ≤ dSeq k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkcond h)]
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hp1 : 1 ≤ pSeq k := pSeq_pos hk2
        rw [← Finset.sum_filter]
        refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
        · obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hj1, by omega, hkcond.2⟩
        · rw [Finset.mem_filter, Finset.mem_Icc] at hj
          exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hj.2.1, hj.1.2⟩))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkcond)]
        refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
        rw [Finset.mem_Icc] at hj
        rw [ite_eq_right_iff]; intro hcond
        exact absurd ⟨hcond.1.trans hj.2, hcond.2.2⟩ hkcond
    rw [hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hZ, hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hcond : pSeq k ≤ j ∧ j ≤ dSeq k
  · by_cases hdn : dSeq k < n
    · simp [hcond.1, hcond.2, hdn, not_le.mpr hdn]
    · simp [hcond.1, hcond.2, hdn, not_lt.mp hdn]
  · simp only [not_and] at hcond
    by_cases hpj : pSeq k ≤ j
    · have hjd : ¬ j ≤ dSeq k := hcond hpj
      simp [hpj, hjd]
    · simp [hpj]

end AlgebraicSplits

end Papers.arxiv_2610_22073
