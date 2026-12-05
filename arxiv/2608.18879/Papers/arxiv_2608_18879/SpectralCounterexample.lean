module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar,
"Adaptive resolution frames: A multilevel framework in Hilbert spaces",
arXiv:2608.18879 (v1), https://arxiv.org/abs/2608.18879.
Original paper copyright (c) 2026 Jahangir Cheshmavar, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_18879/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2608_18879.BlockIteration

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Infinite-Dimensional Spectral Counterexample to Proposition 2.1(i)

Explicit separable infinite-dimensional `AR`-frame `ce1Frame` on `ℓ²(ℕ, ℓ²(ℤ, ℂ))` for which
Proposition 2.1(ii) (`arLevelShiftCLM`, `arSubEquiv`, `tendsto_arRichardsonSeq`) holds while
Proposition 2.1(i)'s eigenbasis claim fails (`S_0` has empty point spectrum and cannot be
diagonalized by any Hilbert basis), inside `namespace Papers.«arxiv-2608.18879»`.

## Main declarations

- **Counterexample space and frame**:
  `Papers.«arxiv-2608.18879».ce1L2Z`, `Papers.«arxiv-2608.18879».ce1Space`,
  `Papers.«arxiv-2608.18879».separableSpace_ce1Space`, `Papers.«arxiv-2608.18879».ce1Frame`,
  `Papers.«arxiv-2608.18879».ce1Partition`,
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_ce1Frame`,
  `Papers.«arxiv-2608.18879».isOrthogonalLevelDecomp_ce1Frame`,
  `Papers.«arxiv-2608.18879».ce1LevelShift`, `Papers.«arxiv-2608.18879».ce1LevelShift_mapsTo`,
  `Papers.«arxiv-2608.18879».norm_arFrameEquiv_symm_comp_ce1LevelShift_lt_one`.
- **Refutation of eigenbasis diagonalization (Note 1)**:
  `Papers.«arxiv-2608.18879».arLevelFrameCLM_zero_ce1Frame_no_eigenvector`,
  `Papers.«arxiv-2608.18879».not_exists_hilbertBasis_diag_ce1Frame`.

## Source correspondence

Addresses Proposition 2.1 (`\label{Prop.1}`, lines 397--491) of `AR-Frames.tex`
(`arXiv:2608.18879v1`):
- Disproves the un-hypothesized spectral-theorem / orthonormal-eigenbasis step for `S_k` on
  infinite-dimensional resolution subspaces `H_k`.
- Exhibits `ce1Frame` and `ce1LevelShift` satisfying every hypothesis of Proposition 2.1(ii)
  (`arLevelShiftCLM ce1LevelShift_mapsTo`, `norm_arFrameEquiv_symm_comp_ce1LevelShift_lt_one`,
  `tendsto_arRichardsonSeq`).
- Note on Proposition 2.1(i) (`README.md#formalization-notes`, Note 1; `arXiv:2608.18879v1`,
  lines 402--404 and 431--440): since `S_k ≥ A I_{H_k} > 0` is coercive, `S_k` is never compact
  when `H_k` is infinite-dimensional and can have empty point spectrum (`ce1Frame` on the separable
  Hilbert space `ce1Space`, where `S_0` acts as `5/4 I + 1/2 (L + R)` on `ℓ²(ℤ, ℂ)`).
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

section Erratum1Counterexample

/-- Bilateral sequence Hilbert space `ℓ²(ℤ, ℂ)`. -/
abbrev ce1L2Z : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- Separable multilevel Hilbert space `ℓ²(ℕ, ℓ²(ℤ, ℂ))`. -/
abbrev ce1Space : Type := lp (fun _ : ℕ ↦ ce1L2Z) 2

private lemma lp_norm_sq_eq_tsum_ce1 {α : Type*} {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' a, ‖x a‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private def ce1Approx (l : List ((ℕ × ℤ) × (ℚ × ℚ))) : ce1Space :=
  (l.map fun p ↦
    lp.single 2 p.1.1 (lp.single 2 p.1.2 (((p.2.1 : ℂ) + (p.2.2 : ℂ) * Complex.I)))).sum

private lemma exists_rat_complex_dist_lt (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ × ℚ, ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) - z‖ < δ := by
  obtain ⟨q₁, h1a, h1b⟩ := exists_rat_btwn (show z.re - δ / 2 < z.re + δ / 2 by linarith)
  obtain ⟨q₂, h2a, h2b⟩ := exists_rat_btwn (show z.im - δ / 2 < z.im + δ / 2 by linarith)
  refine ⟨(q₁, q₂), ?_⟩
  have hre : ‖(q₁ : ℂ) - (z.re : ℂ)‖ < δ / 2 := by
    rw [show (q₁ : ℂ) - (z.re : ℂ) = (((q₁ : ℝ) - z.re : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
    constructor <;> linarith
  have him : ‖((q₂ : ℂ) - (z.im : ℂ)) * Complex.I‖ < δ / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one,
      show (q₂ : ℂ) - (z.im : ℂ) = (((q₂ : ℝ) - z.im : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
    constructor <;> linarith
  have hdec : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - z =
      ((q₁ : ℂ) - (z.re : ℂ)) + (((q₂ : ℂ) - (z.im : ℂ)) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hdec]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma list_map_toList_sum {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  change (Multiset.map f (s.toList : Multiset α)).sum = (s.1.map f).sum
  rw [Finset.coe_toList]

/-- `ce1Space = ℓ²(ℕ, ℓ²(ℤ, ℂ))` is a separable Hilbert space. -/
theorem separableSpace_ce1Space : TopologicalSpace.SeparableSpace ce1Space := by
  refine ⟨Set.range ce1Approx, Set.countable_range ce1Approx, ?_⟩
  change DenseRange ce1Approx
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨K, hK⟩ :=
    ((lp.hasSum_single hp2 x).eventually (Metric.ball_mem_nhds x (half_pos hε))).exists
  rw [dist_eq_norm] at hK
  rcases K.eq_empty_or_nonempty with hK_empty | hK_nonempty
  · subst hK_empty
    refine ⟨[], ?_⟩
    simp only [Finset.sum_empty] at hK
    rw [dist_comm, dist_eq_norm, show ce1Approx [] = 0 from rfl]
    exact hK.trans (half_lt_self hε)
  have hcardK : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hK_nonempty)
  have hlevel : ∀ k : ℕ, ∃ N : Finset ℤ,
      ‖(∑ n ∈ N, lp.single 2 n ((x k) n)) - x k‖ < ε / (4 * (K.card : ℝ)) := by
    intro k
    have hrad : 0 < ε / (4 * (K.card : ℝ)) := by positivity
    obtain ⟨N, hN⟩ := ((lp.hasSum_single hp2 (x k)).eventually
      (Metric.ball_mem_nhds (x k) hrad)).exists
    rw [dist_eq_norm] at hN
    exact ⟨N, hN⟩
  choose N hN using hlevel
  have hrat : ∀ p : ℕ × ℤ, ∃ q : ℚ × ℚ,
      ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) - (x p.1) p.2‖ <
        ε / (4 * (K.card : ℝ) * ((N p.1).card + 1 : ℝ)) := fun p ↦
    exists_rat_complex_dist_lt ((x p.1) p.2) (by positivity)
  choose q hq using hrat
  let l : List ((ℕ × ℤ) × (ℚ × ℚ)) :=
    (K.toList.map fun k ↦ (N k).toList.map fun n ↦ ((k, n), q (k, n))).flatten
  refine ⟨l, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hc_eq : ce1Approx l = ∑ k ∈ K, lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k
      (∑ n ∈ N k, lp.single (E := fun _ : ℤ ↦ ℂ) 2 n
        (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I)) := by
    have hinner : ∀ k : ℕ,
        ((List.map (fun p : (ℕ × ℤ) × (ℚ × ℚ) ↦ lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 p.1.1
          (lp.single (E := fun _ : ℤ ↦ ℂ) 2 p.1.2
            (((p.2.1 : ℂ) + (p.2.2 : ℂ) * Complex.I))))
          ((N k).toList.map fun n ↦ ((k, n), q (k, n)))).sum) =
          lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k
            (∑ n ∈ N k, lp.single (E := fun _ : ℤ ↦ ℂ) 2 n
              (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I)) := fun k ↦ by
      rw [List.map_map]
      change (List.map (fun n ↦ lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k
          (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n
            (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I))) (N k).toList).sum = _
      rw [list_map_toList_sum (N k)]
      exact (map_sum (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ce1L2Z) 2 k)
        (fun n ↦ lp.single (E := fun _ : ℤ ↦ ℂ) 2 n
          (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I)) (N k)).symm
    rw [ce1Approx, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    simp only [Function.comp_def, hinner]
    exact list_map_toList_sum K _
  have hnorm2 : ‖ce1Approx l - ∑ k ∈ K, lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k (x k)‖ < ε / 2 := by
    rw [hc_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    have hterm : ∀ k ∈ K, ‖lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k
        (∑ n ∈ N k, lp.single (E := fun _ : ℤ ↦ ℂ) 2 n
          (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I)) -
        lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k (x k)‖ < ε / (2 * (K.card : ℝ)) := by
      intro k _
      rw [← lp.single_sub, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      have hqsum : ‖(∑ n ∈ N k, lp.single (E := fun _ : ℤ ↦ ℂ) 2 n
          (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I)) -
          ∑ n ∈ N k, lp.single (E := fun _ : ℤ ↦ ℂ) 2 n ((x k) n)‖ < ε / (4 * (K.card : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans_lt ?_
        have hpt : ∀ n ∈ N k, ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 n
            (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I) -
            lp.single (E := fun _ : ℤ ↦ ℂ) 2 n ((x k) n)‖ <
            ε / (4 * (K.card : ℝ) * ((N k).card + 1 : ℝ)) := by
          intro n _
          rw [← lp.single_sub, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
          exact hq (k, n)
        rcases (N k).eq_empty_or_nonempty with hNe | hNne
        · rw [hNe, Finset.sum_empty]; positivity
        · calc ∑ n ∈ N k, ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 n
                (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I) -
                lp.single (E := fun _ : ℤ ↦ ℂ) 2 n ((x k) n)‖
              < ∑ _n ∈ N k, ε / (4 * (K.card : ℝ) * ((N k).card + 1 : ℝ)) :=
                Finset.sum_lt_sum (fun n hn ↦ (hpt n hn).le)
                  (let ⟨n₀, hn₀⟩ := hNne; ⟨n₀, hn₀, hpt n₀ hn₀⟩)
            _ = (N k).card * (ε / (4 * (K.card : ℝ) * ((N k).card + 1 : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ε / (4 * (K.card : ℝ)) := by
                rw [show (N k).card * (ε / (4 * (K.card : ℝ) * ((N k).card + 1 : ℝ))) =
                  ((N k).card : ℝ) / ((N k).card + 1 : ℝ) * (ε / (4 * (K.card : ℝ))) by
                    field_simp]
                refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr ?_)
                linarith
      calc ‖(∑ n ∈ N k, lp.single 2 n
              (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I)) - x k‖
          ≤ ‖(∑ n ∈ N k, lp.single 2 n
                (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I)) -
                ∑ n ∈ N k, lp.single 2 n ((x k) n)‖ +
              ‖(∑ n ∈ N k, lp.single 2 n ((x k) n)) - x k‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / (4 * (K.card : ℝ)) + ε / (4 * (K.card : ℝ)) := add_lt_add hqsum (hN k)
        _ = ε / (2 * (K.card : ℝ)) := by ring
    calc ∑ k ∈ K, ‖lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k
            (∑ n ∈ N k, lp.single 2 n (((q (k, n)).1 : ℂ) + ((q (k, n)).2 : ℂ) * Complex.I)) -
            lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k (x k)‖
        < ∑ _k ∈ K, ε / (2 * (K.card : ℝ)) :=
          Finset.sum_lt_sum (fun k hk ↦ (hterm k hk).le)
            (let ⟨k₀, hk₀⟩ := hK_nonempty; ⟨k₀, hk₀, hterm k₀ hk₀⟩)
      _ = ε / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  calc ‖ce1Approx l - x‖
      ≤ ‖ce1Approx l - ∑ k ∈ K, lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k (x k)‖ +
          ‖(∑ k ∈ K, lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 k (x k)) - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnorm2 hK
    _ = ε := by ring

private def ce1ShiftLeft : ce1L2Z →L[ℂ] ce1L2Z :=
  LinearMap.mkContinuous
    { toFun y := ⟨fun n : ℤ ↦ y (n + 1), by
        have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        refine memℓp_gen ?_
        rw [hp2]
        exact (Equiv.addRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp y).summable (by norm_num))⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    1 fun y ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg y)
      rw [lp_norm_sq_eq_tsum_ce1, lp_norm_sq_eq_tsum_ce1 y]
      exact ((Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖y n‖ ^ 2)).le

private def ce1Analysis0 : ce1L2Z →L[ℂ] ce1L2Z :=
  ContinuousLinearMap.id ℂ ce1L2Z + (1 / 2 : ℂ) • ce1ShiftLeft

private lemma norm_ce1ShiftLeft_apply (y : ce1L2Z) : ‖ce1ShiftLeft y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_tsum_ce1, lp_norm_sq_eq_tsum_ce1 y]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖y n‖ ^ 2)

/-- Frame family `f (k, n) = single k (e_n + (1/2) e_{n+1})` in `ce1Space = ℓ²(ℕ, ℓ²(ℤ, ℂ))`. -/
def ce1Frame (p : ℕ × ℤ) : ce1Space :=
  lp.single 2 p.1 (lp.single 2 p.2 1 + (1 / 2 : ℂ) • lp.single 2 (p.2 + 1) 1)

/-- Levelwise index partition `ce1Partition k := {p : ℕ × ℤ | p.1 = k}`. -/
def ce1Partition (k : ℕ) : Set (ℕ × ℤ) :=
  {p : ℕ × ℤ | p.1 = k}

private lemma isIndexPartition_ce1Partition : IsIndexPartition ce1Partition := by
  rw [isIndexPartition_iff]
  refine ⟨fun j k hjk ↦ ?_, Set.eq_univ_iff_forall.mpr fun p ↦ Set.mem_iUnion.mpr ⟨p.1, rfl⟩⟩
  rw [Function.onFun, Set.disjoint_left]
  intro p hpj hpk
  exact hjk (hpj.symm.trans hpk)

private lemma inner_ce1Frame (k : ℕ) (n : ℤ) (x : ce1Space) :
    ⟪ce1Frame (k, n), x⟫_ℂ = x k n + (1 / 2 : ℂ) * x k (n + 1) := by
  have hconj : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by apply Complex.ext <;> simp
  rw [ce1Frame, lp.inner_single_left, inner_add_left, inner_smul_left, lp.inner_single_left,
    lp.inner_single_left, RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, mul_one, hconj]

private lemma ce1Frame_level_energy (k : ℕ) (x : ce1Space) :
    Summable (fun n : ℤ ↦ ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2) ∧
      (1 / 4 : ℝ) * ‖x k‖ ^ 2 ≤ ∑' n : ℤ, ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2 ∧
      (∑' n : ℤ, ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2) ≤ (9 / 4 : ℝ) * ‖x k‖ ^ 2 := by
  have heq : (fun n : ℤ ↦ ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2) =
      fun n : ℤ ↦ ‖ce1Analysis0 (x k) n‖ ^ (2 : ℝ≥0∞).toReal := by
    ext n
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, Real.rpow_two, inner_ce1Frame]
    rfl
  have hsum : Summable (fun n : ℤ ↦ ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2) := by
    rw [heq]
    exact (lp.memℓp (ce1Analysis0 (x k))).summable (by norm_num)
  have htsum : (∑' n : ℤ, ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2) = ‖ce1Analysis0 (x k)‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum_ce1]
    congr 1; ext n
    rw [inner_ce1Frame]
    rfl
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hlow : (1 / 2 : ℝ) * ‖x k‖ ≤ ‖ce1Analysis0 (x k)‖ := by
    have htri := norm_sub_norm_le (x k) (-(((1 / 2 : ℂ) • ce1ShiftLeft) (x k)))
    rw [sub_neg_eq_add, norm_neg, smul_apply, norm_smul, hhalf, norm_ce1ShiftLeft_apply] at htri
    calc (1 / 2 : ℝ) * ‖x k‖ = ‖x k‖ - 1 / 2 * ‖x k‖ := by ring
      _ ≤ ‖x k + ((1 / 2 : ℂ) • ce1ShiftLeft) (x k)‖ := htri
      _ = ‖ce1Analysis0 (x k)‖ := rfl
  have hup : ‖ce1Analysis0 (x k)‖ ≤ (3 / 2 : ℝ) * ‖x k‖ := by
    have htri : ‖x k + ((1 / 2 : ℂ) • ce1ShiftLeft) (x k)‖ ≤
        ‖x k‖ + ‖((1 / 2 : ℂ) • ce1ShiftLeft) (x k)‖ := norm_add_le _ _
    rw [smul_apply, norm_smul, hhalf, norm_ce1ShiftLeft_apply] at htri
    exact htri.trans_eq (by ring)
  rw [htsum]
  refine ⟨hsum, ?_, ?_⟩
  · have hsq := pow_le_pow_left₀ (by positivity) hlow 2
    nlinarith
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) hup 2
    nlinarith

/-- `(ce1Frame, fun _ ↦ 1, ce1Partition)` is an `AR`-frame on `ce1Space` with bounds
`A = 1 / 4` and `B = 9 / 4`. -/
theorem isARFrameWithBounds_ce1Frame :
    IsARFrameWithBounds ℂ ce1Frame (fun _ ↦ 1) ce1Partition (1 / 4) (9 / 4) := by
  refine isARFrameWithBounds_iff.mpr
    ⟨fun _ ↦ zero_lt_one, isIndexPartition_ce1Partition, by norm_num, by norm_num, fun x ↦ ?_⟩
  let hlevel_equiv (k : ℕ) : (ℤ ≃ ↥(ce1Partition k)) :=
    { toFun n := ⟨(k, n), rfl⟩
      invFun p := p.1.2
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext p.2.symm rfl) }
  have hsum_lvl : ∀ k : ℕ, Summable (fun i : ↥(ce1Partition k) ↦ 1 * ‖⟪ce1Frame i, x⟫_ℂ‖ ^ 2) :=
    fun k ↦ by
      have h := (hlevel_equiv k).summable_iff (f := fun i : ↥(ce1Partition k) ↦
        ‖⟪ce1Frame i, x⟫_ℂ‖ ^ 2)
      simpa only [one_mul] using h.mp (ce1Frame_level_energy k x).1
  have htsum_lvl : ∀ k : ℕ, (∑' i : ↥(ce1Partition k), 1 * ‖⟪ce1Frame i, x⟫_ℂ‖ ^ 2) =
      ∑' n : ℤ, ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2 := fun k ↦ by
    have h : (∑' n : ℤ, ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2) =
        ∑' i : ↥(ce1Partition k), ‖⟪ce1Frame i, x⟫_ℂ‖ ^ 2 :=
      (hlevel_equiv k).tsum_eq (fun i : ↥(ce1Partition k) ↦ ‖⟪ce1Frame i, x⟫_ℂ‖ ^ 2)
    simpa only [one_mul] using h.symm
  have hx_sum : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa only [h2, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
  have hx_tsum : (∑' k : ℕ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 := (lp_norm_sq_eq_tsum_ce1 x).symm
  have hsum_k : Summable (fun k : ℕ ↦ ∑' i : ↥(ce1Partition k), 1 * ‖⟪ce1Frame i, x⟫_ℂ‖ ^ 2) := by
    simp_rw [htsum_lvl]
    exact Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (ce1Frame_level_energy k x).2.2) (hx_sum.mul_left (9 / 4))
  refine ⟨hsum_lvl, hsum_k, ?_, ?_⟩
  · simp_rw [htsum_lvl]
    calc (1 / 4 : ℝ) * ‖x‖ ^ 2 = ∑' k : ℕ, (1 / 4 : ℝ) * ‖x k‖ ^ 2 := by
          rw [← hx_tsum, tsum_mul_left]
      _ ≤ ∑' k : ℕ, ∑' n : ℤ, ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2 :=
          (hx_sum.mul_left (1 / 4)).tsum_le_tsum (fun k ↦ (ce1Frame_level_energy k x).2.1)
            (by simpa only [htsum_lvl] using hsum_k)
  · simp_rw [htsum_lvl]
    calc ∑' k : ℕ, ∑' n : ℤ, ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2
        ≤ ∑' k : ℕ, (9 / 4 : ℝ) * ‖x k‖ ^ 2 :=
          (by simpa only [htsum_lvl] using hsum_k :
            Summable (fun k ↦ ∑' n : ℤ, ‖⟪ce1Frame (k, n), x⟫_ℂ‖ ^ 2)).tsum_le_tsum
            (fun k ↦ (ce1Frame_level_energy k x).2.2) (hx_sum.mul_left (9 / 4))
      _ = (9 / 4 : ℝ) * ‖x‖ ^ 2 := by rw [← hx_tsum, tsum_mul_left]

/-- The resolution subspaces `arLevelSubspace ℂ ce1Frame ce1Partition k` are pairwise
orthogonal. -/
theorem isOrthogonalLevelDecomp_ce1Frame : IsOrthogonalLevelDecomp ℂ ce1Frame ce1Partition := by
  rw [isOrthogonalLevelDecomp_iff_inner_eq_zero]
  intro k j hkj p hp q hq
  rw [ce1Frame, ce1Frame, lp.inner_single_left]
  have hpq : p.1 ≠ q.1 := by rw [hp, hq]; exact hkj
  have hzero : (lp.single 2 q.1 (lp.single 2 q.2 1 + (1 / 2 : ℂ) • lp.single 2 (q.2 + 1) 1) :
      ℕ → ce1L2Z) p.1 = 0 := lp.single_apply_ne 2 q.1 _ hpq
  change ⟪_, (lp.single 2 q.1 (lp.single 2 q.2 1 + (1 / 2 : ℂ) • lp.single 2 (q.2 + 1) 1) :
    ℕ → ce1L2Z) p.1⟫_ℂ = 0
  rw [hzero, inner_zero_right]

private def ce1LevelShiftFun (x : ce1Space) : ce1Space :=
  ⟨fun k ↦ match k with | 0 => 0 | k + 1 => (1 / 8 : ℂ) • x k, by
    have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    refine memℓp_gen ?_
    rw [hp2]
    have hx2 : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
      simpa only [hp2, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
    have hsum : Summable (fun k : ℕ ↦ ‖(1 / 8 : ℂ) • x k‖ ^ 2) := by
      simp_rw [norm_smul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num, mul_pow]
      exact hx2.mul_left _
    rw [← summable_nat_add_iff 1]
    simpa only [Real.rpow_two] using hsum⟩

private lemma ce1LevelShiftFun_apply_zero (x : ce1Space) : ce1LevelShiftFun x 0 = 0 := rfl

private lemma ce1LevelShiftFun_apply_succ (x : ce1Space) (k : ℕ) :
    ce1LevelShiftFun x (k + 1) = (1 / 8 : ℂ) • x k := rfl

/-- Level-shift operator `T x = (1 / 8) • rightShift x` satisfying `T(H_k) ⊆ H_{k+1}` and
`‖S⁻¹ ∘L T‖ ≤ 1 / 2 < 1`. -/
def ce1LevelShift : ce1Space →L[ℂ] ce1Space :=
  LinearMap.mkContinuous
    { toFun := ce1LevelShiftFun
      map_add' x y := by
        refine Subtype.ext (funext fun k ↦ ?_)
        rw [lp.coeFn_add, Pi.add_apply]
        rcases k with _ | k
        · rw [ce1LevelShiftFun_apply_zero, ce1LevelShiftFun_apply_zero,
            ce1LevelShiftFun_apply_zero, add_zero]
        · rw [ce1LevelShiftFun_apply_succ, ce1LevelShiftFun_apply_succ,
            ce1LevelShiftFun_apply_succ, lp.coeFn_add, Pi.add_apply, smul_add]
      map_smul' c x := by
        refine Subtype.ext (funext fun k ↦ ?_)
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        rcases k with _ | k
        · rw [ce1LevelShiftFun_apply_zero, ce1LevelShiftFun_apply_zero, smul_zero]
        · rw [ce1LevelShiftFun_apply_succ, ce1LevelShiftFun_apply_succ,
            lp.coeFn_smul, Pi.smul_apply, smul_smul, mul_comm, ← smul_smul] }
    (1 / 8) fun x ↦ by
      refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      simp_rw [Real.rpow_two]
      have htsum : (∑' k : ℕ, ‖ce1LevelShiftFun x k‖ ^ 2) = (1 / 8 : ℝ) ^ 2 * ‖x‖ ^ 2 := by
        have hx2 : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
          simpa only [h2, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
        have hsum0 : Summable (fun k : ℕ ↦ ‖(1 / 8 : ℂ) • x k‖ ^ 2) := by
          simp_rw [norm_smul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num, mul_pow]
          exact hx2.mul_left _
        have hsum : Summable (fun k : ℕ ↦ ‖ce1LevelShiftFun x k‖ ^ 2) :=
          (summable_nat_add_iff 1).mp hsum0
        rw [hsum.tsum_eq_zero_add, ce1LevelShiftFun_apply_zero]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        simp_rw [ce1LevelShiftFun_apply_succ, norm_smul,
          show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num, mul_pow, tsum_mul_left,
          ← lp_norm_sq_eq_tsum_ce1 x]
      exact (htsum.trans (mul_pow _ _ _).symm).le

private lemma ce1_mem_level_coord_eq_zero (k : ℕ) {x : ce1Space}
    (hx : x ∈ arLevelSubspace ℂ ce1Frame ce1Partition k) {j : ℕ} (hj : j ≠ k) : x j = 0 := by
  let K : Submodule ℂ ce1Space :=
    { carrier := {y : ce1Space | ∀ j ≠ k, y j = 0}
      add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
      zero_mem' j _ := rfl
      smul_mem' c y hy j hj := by simp [hy j hj] }
  have hKclosed : IsClosed (K : Set ce1Space) := by
    have heq : (K : Set ce1Space) =
        ⋂ m : {m : ℕ // m ≠ k}, (fun y : ce1Space ↦ y m.1) ⁻¹' {0} := by
      ext y
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Subtype.forall]
      rfl
    rw [heq]
    exact isClosed_iInter fun m ↦ isClosed_singleton.preimage
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ce1L2Z) 2 m.1).continuous
  have hsub : arLevelSubspace ℂ ce1Frame ce1Partition k ≤ K := by
    rw [arLevelSubspace_def]
    refine Submodule.topologicalClosure_minimal _ ?_ hKclosed
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩ m hm
    have hp' : p.1 = k := hp
    change (lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 p.1 _ : ℕ → ce1L2Z) m = 0
    exact lp.single_apply_ne (E := fun _ : ℕ ↦ ce1L2Z) 2 p.1 _ (fun h ↦ hm (h.trans hp'))
  exact hsub hx j hj

/-- `ce1LevelShift` maps `arLevelSubspace ℂ ce1Frame ce1Partition k` into level `k + 1`. -/
theorem ce1LevelShift_mapsTo (k : ℕ) :
    ∀ x ∈ arLevelSubspace ℂ ce1Frame ce1Partition k,
      ce1LevelShift x ∈ arLevelSubspace ℂ ce1Frame ce1Partition (k + 1) := by
  intro x hx
  have hsingle : ce1LevelShift x = lp.single 2 (k + 1) ((1 / 8 : ℂ) • x k) := by
    ext m n
    rcases eq_or_ne m (k + 1) with rfl | hm
    · change (ce1LevelShiftFun x (k + 1)) n = ((lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 (k + 1)
        ((1 / 8 : ℂ) • x k) : ℕ → ce1L2Z) (k + 1)) n
      rw [ce1LevelShiftFun_apply_succ, lp.single_apply_self]
    · have h1 : (lp.single 2 (k + 1) ((1 / 8 : ℂ) • x k) : ℕ → ce1L2Z) m = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ ↦ ce1L2Z) 2 (k + 1) _ hm
      change (ce1LevelShiftFun x m) n =
        ((lp.single 2 (k + 1) ((1 / 8 : ℂ) • x k) : ℕ → ce1L2Z) m) n
      rw [h1, lp.coeFn_zero, Pi.zero_apply]
      rcases m with _ | m
      · rw [ce1LevelShiftFun_apply_zero, lp.coeFn_zero, Pi.zero_apply]
      · rw [ce1LevelShiftFun_apply_succ,
          ce1_mem_level_coord_eq_zero k hx (fun h ↦ hm (congrArg Nat.succ h)), smul_zero,
          lp.coeFn_zero, Pi.zero_apply]
  have hmem_level : ∀ y : ce1L2Z,
      lp.single 2 (k + 1) y ∈ arLevelSubspace ℂ ce1Frame ce1Partition (k + 1) := by
    intro y
    by_contra hnot
    let Hk1 := arLevelSubspace ℂ ce1Frame ce1Partition (k + 1)
    let u := Hk1.starProjection (lp.single 2 (k + 1) y)
    let r := lp.single 2 (k + 1) y - u
    have hr_ne : r ≠ 0 := sub_ne_zero.mpr fun h ↦ hnot (h ▸ Hk1.starProjection_apply_mem _)
    have hr_orth : r ∈ Hk1ᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have hu_coord : ∀ j ≠ k + 1, u j = 0 :=
      fun j hj ↦ ce1_mem_level_coord_eq_zero (k + 1) (Hk1.starProjection_apply_mem _) hj
    have hr_coord : ∀ j ≠ k + 1, r j = 0 := fun j hj ↦ by
      have hs : ((lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 (k + 1) y :
          lp (fun _ : ℕ ↦ ce1L2Z) 2) j) = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ ↦ ce1L2Z) 2 (k + 1) y hj
      change ((lp.single (E := fun _ : ℕ ↦ ce1L2Z) 2 (k + 1) y :
        lp (fun _ : ℕ ↦ ce1L2Z) 2) j) - u j = 0
      rw [hs, hu_coord j hj, sub_zero]
    have hinner0 : ∀ p : ℕ × ℤ, ⟪ce1Frame p, r⟫_ℂ = 0 := by
      intro p
      rcases eq_or_ne p.1 (k + 1) with hp | hp
      · exact inner_eq_zero_of_mem_orthogonal_arLevelSubspace hr_orth hp
      · rw [ce1Frame, lp.inner_single_left, hr_coord p.1 hp, inner_zero_right]
    exact hr_ne (isARFrameWithBounds_ce1Frame.eq_zero_of_forall_inner_eq_zero hinner0)
  rw [hsingle]
  exact hmem_level ((1 / 8 : ℂ) • x k)

/-- Norm bound `‖S⁻¹ ∘L ce1LevelShift‖ ≤ 1 / 2 < 1` on `ce1Space`. -/
theorem norm_arFrameEquiv_symm_comp_ce1LevelShift_lt_one :
    ‖((arFrameEquiv isARFrameWithBounds_ce1Frame).symm : ce1Space →L[ℂ] ce1Space) ∘L
      ce1LevelShift‖ < 1 := by
  have hSinv :
      ‖((arFrameEquiv isARFrameWithBounds_ce1Frame).symm : ce1Space →L[ℂ] ce1Space)‖ ≤ 4 := by
    simpa only [show ((1 / 4 : ℝ))⁻¹ = 4 by norm_num] using
      norm_arFrameEquiv_symm_le isARFrameWithBounds_ce1Frame
  have hT : ‖ce1LevelShift‖ ≤ 1 / 8 :=
    LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hprod : ‖((arFrameEquiv isARFrameWithBounds_ce1Frame).symm : ce1Space →L[ℂ] ce1Space) ∘L
      ce1LevelShift‖ ≤ 4 * (1 / 8) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hSinv hT (norm_nonneg _) (by norm_num))
  linarith

private lemma eq_zero_of_shift_eq_mul (w : ℤ → ℂ) {a : ℂ} (ha : a ≠ 0)
    (hstep : ∀ m : ℤ, w (m + 1) = a * w m)
    (hpos : ∀ m : ℤ, Tendsto (fun n : ℕ ↦ ‖w (m + n)‖) atTop (𝓝 0))
    (hneg : ∀ m : ℤ, Tendsto (fun n : ℕ ↦ ‖w (m - n)‖) atTop (𝓝 0)) (m : ℤ) : w m = 0 := by
  by_cases ha1 : 1 ≤ ‖a‖
  · have hle : ∀ n : ℕ, ‖w m‖ ≤ ‖w (m + n)‖ := fun n ↦ by
      have hpow : w (m + n) = a ^ n * w m := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep (m + n), ih, pow_succ', mul_assoc]
      rw [hpow, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ha1)
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto (hpos m) (Eventually.of_forall hle))
      (norm_nonneg _))
  · push Not at ha1
    have ha1' : 1 ≤ ‖a⁻¹‖ := by
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr ha)).mpr ha1.le
    have hback : ∀ k : ℤ, w (k - 1) = a⁻¹ * w k := fun k ↦ by
      have h := hstep (k - 1)
      rw [sub_add_cancel] at h
      rw [h, inv_mul_cancel_left₀ ha]
    have hle : ∀ n : ℕ, ‖w m‖ ≤ ‖w (m - n)‖ := fun n ↦ by
      have hpow : w (m - n) = (a⁻¹) ^ n * w m := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, hback (m - n), ih, pow_succ',
              mul_assoc]
      rw [hpow, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ha1')
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto (hneg m) (Eventually.of_forall hle))
      (norm_nonneg _))

private lemma ce1Frame_S0_apply_zero_coord (x : ce1Space) (m : ℤ) :
    (arLevelAmbientCLM isARFrameWithBounds_ce1Frame.isWeightedBessel ce1Partition 0 x) 0 m =
      (5 / 4 : ℂ) * x 0 m + (1 / 2 : ℂ) * x 0 (m + 1) + (1 / 2 : ℂ) * x 0 (m - 1) := by
  let y : ce1Space := lp.single 2 0 (lp.single 2 m 1)
  have hy_lhs :
      ⟪y, arLevelAmbientCLM isARFrameWithBounds_ce1Frame.isWeightedBessel ce1Partition 0 x⟫_ℂ =
      (arLevelAmbientCLM isARFrameWithBounds_ce1Frame.isWeightedBessel ce1Partition 0 x) 0 m := by
    rw [lp.inner_single_left, lp.inner_single_left]
    simp
  have hsum :=
    hasSum_arLevelAmbientCLM isARFrameWithBounds_ce1Frame.isWeightedBessel ce1Partition 0 x
  have hmap := hsum.map (innerSL ℂ y).toLinearMap (innerSL ℂ y).continuous
  rw [ContinuousLinearMap.coe_coe, innerSL_apply_apply, hy_lhs] at hmap
  let heqv : ℤ ≃ ↥(ce1Partition 0) :=
    { toFun n := ⟨(0, n), rfl⟩
      invFun p := p.1.2
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext p.2.symm rfl) }
  have hsumZ : HasSum (fun n : ℤ ↦ ⟪y, ce1Frame (0, n)⟫_ℂ * ⟪ce1Frame (0, n), x⟫_ℂ)
      ((arLevelAmbientCLM isARFrameWithBounds_ce1Frame.isWeightedBessel ce1Partition 0 x) 0 m) := by
    have h1 := (heqv.hasSum_iff).mpr hmap
    refine h1.congr_fun fun n ↦ ?_
    dsimp [Function.comp_def, heqv]
    rw [one_smul, inner_smul_right, mul_comm]
  have hsingle_ne : ∀ (a b : ℤ), a ≠ b →
      ((lp.single (E := fun _ : ℤ ↦ ℂ) 2 a (1 : ℂ) : ce1L2Z) b) = 0 :=
    fun a b hab ↦ lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 a (1 : ℂ) hab.symm
  have hinner_single : ∀ n : ℤ, ⟪y, ce1Frame (0, n)⟫_ℂ =
      ((lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (1 : ℂ) : ce1L2Z) m) +
        (1 / 2 : ℂ) * ((lp.single (E := fun _ : ℤ ↦ ℂ) 2 (n + 1) (1 : ℂ) : ce1L2Z) m) := by
    intro n
    dsimp only [y]
    rw [ce1Frame, lp.inner_single_left, lp.single_apply_self, lp.inner_single_left,
      RCLike.inner_apply, map_one, mul_one, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
  have hfin : HasSum (fun n : ℤ ↦ ⟪y, ce1Frame (0, n)⟫_ℂ * ⟪ce1Frame (0, n), x⟫_ℂ)
      (∑ n ∈ ({m - 1, m} : Finset ℤ), ⟪y, ce1Frame (0, n)⟫_ℂ * ⟪ce1Frame (0, n), x⟫_ℂ) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hinner_single n, hsingle_ne n m hn.2, hsingle_ne (n + 1) m (by omega),
      mul_zero, add_zero, zero_mul]
  rw [hsumZ.unique hfin, Finset.sum_pair (by omega)]
  have h1 : ⟪y, ce1Frame (0, m - 1)⟫_ℂ = (1 / 2 : ℂ) := by
    rw [hinner_single (m - 1), hsingle_ne (m - 1) m (by omega), sub_add_cancel,
      lp.single_apply_self, mul_one, zero_add]
  have h2 : ⟪y, ce1Frame (0, m)⟫_ℂ = 1 := by
    rw [hinner_single m, lp.single_apply_self, hsingle_ne (m + 1) m (by omega), mul_zero,
      add_zero]
  rw [h1, h2, inner_ce1Frame, inner_ce1Frame, sub_add_cancel]
  ring

private lemma ce1Frame_S0_eigenvector_zero_coord {x : ce1Space} {μ : ℂ}
    (hx : arLevelAmbientCLM isARFrameWithBounds_ce1Frame.isWeightedBessel ce1Partition 0 x =
      μ • x) : x 0 = 0 := by
  let y : ℤ → ℂ := fun m ↦ (x 0) m
  let c : ℂ := 2 * μ - 5 / 2
  have hrec : ∀ m : ℤ, y (m + 1) + y (m - 1) = c * y m := fun m ↦ by
    have hcoord := congrArg (fun z : ce1Space ↦ (z 0) m) hx
    rw [ce1Frame_S0_apply_zero_coord] at hcoord
    change (5 / 4 : ℂ) * y m + (1 / 2 : ℂ) * y (m + 1) + (1 / 2 : ℂ) * y (m - 1) = μ * y m
      at hcoord
    linear_combination 2 * hcoord
  let d : ℂ := c ^ 2 - 4
  have hdeg : 0 < (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℂ).degree := by
    have h2 : (2 : WithBot ℕ) ≤ (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℂ).degree :=
      Polynomial.le_degree_of_ne_zero (by simp)
    exact lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 2) h2
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  have hz2 : z ^ 2 = c ^ 2 - 4 := by
    have hev : Polynomial.eval z (Polynomial.X ^ 2 - Polynomial.C d) = 0 := hz
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hev
    exact hev
  let r₁ : ℂ := (c + z) / 2
  let r₂ : ℂ := (c - z) / 2
  have hsum_r : r₁ + r₂ = c := by simp [r₁, r₂]; ring
  have hprod_r : r₁ * r₂ = 1 := by
    calc r₁ * r₂ = (c ^ 2 - z ^ 2) / 4 := by simp [r₁, r₂]; ring
      _ = 1 := by rw [hz2]; ring
  have hr₁ : r₁ ≠ 0 := left_ne_zero_of_mul_eq_one hprod_r
  have hr₂ : r₂ ≠ 0 := right_ne_zero_of_mul_eq_one hprod_r
  have hs : Summable (fun m : ℤ ↦ ‖x 0 m‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa only [h2, Real.rpow_two] using (lp.memℓp (x 0)).summable (by norm_num)
  have htend_y : ∀ s : ℤ, Tendsto (fun n : ℕ ↦ ‖y (s + n)‖) atTop (𝓝 0) := fun s ↦ by
    have hinj : Injective (fun n : ℕ ↦ s + (n : ℤ)) := fun a b h ↦ by
      have : (a : ℤ) = b := add_left_cancel h
      exact Nat.cast_injective this
    have htz : Tendsto (fun n : ℕ ↦ ‖y (s + n)‖ ^ 2) atTop (𝓝 0) :=
      hs.tendsto_cofinite_zero.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp htz
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have htend_y_neg : ∀ s : ℤ, Tendsto (fun n : ℕ ↦ ‖y (s - n)‖) atTop (𝓝 0) := fun s ↦ by
    have hinj : Injective (fun n : ℕ ↦ s - (n : ℤ)) := fun a b h ↦ by
      have : (a : ℤ) = b := sub_right_injective h
      exact Nat.cast_injective this
    have htz : Tendsto (fun n : ℕ ↦ ‖y (s - n)‖ ^ 2) atTop (𝓝 0) :=
      hs.tendsto_cofinite_zero.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp htz
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  let w : ℤ → ℂ := fun m ↦ y (m + 1) - r₁ * y m
  have hw_step : ∀ m : ℤ, w (m + 1) = r₂ * w m := fun m ↦ by
    simp only [w]
    have h1 := hrec (m + 1)
    rw [show m + 1 - 1 = m by ring] at h1
    calc y (m + 1 + 1) - r₁ * y (m + 1)
        = (c * y (m + 1) - y m) - r₁ * y (m + 1) := by rw [← eq_sub_of_add_eq h1]
      _ = ((r₁ + r₂) * y (m + 1) - (r₁ * r₂) * y m) - r₁ * y (m + 1) := by
          rw [hsum_r, hprod_r, one_mul]
      _ = r₂ * (y (m + 1) - r₁ * y m) := by ring
  have hw_pos : ∀ s : ℤ, Tendsto (fun n : ℕ ↦ ‖w (s + n)‖) atTop (𝓝 0) := fun s ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ ‖y (s + 1 + n)‖ + ‖r₁‖ * ‖y (s + n)‖) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (htend_y (s + 1)).add ((htend_y s).const_mul ‖r₁‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    change ‖y (s + n + 1) - r₁ * y (s + n)‖ ≤ ‖y (s + 1 + n)‖ + ‖r₁‖ * ‖y (s + n)‖
    rw [show s + n + 1 = s + 1 + n by ring]
    exact (norm_sub_le _ _).trans (by rw [norm_mul])
  have hw_neg : ∀ s : ℤ, Tendsto (fun n : ℕ ↦ ‖w (s - n)‖) atTop (𝓝 0) := fun s ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ ‖y (s + 1 - n)‖ + ‖r₁‖ * ‖y (s - n)‖) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using
        (htend_y_neg (s + 1)).add ((htend_y_neg s).const_mul ‖r₁‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    change ‖y (s - n + 1) - r₁ * y (s - n)‖ ≤ ‖y (s + 1 - n)‖ + ‖r₁‖ * ‖y (s - n)‖
    rw [show s - n + 1 = s + 1 - n by ring]
    exact (norm_sub_le _ _).trans (by rw [norm_mul])
  have hy_step : ∀ m : ℤ, y (m + 1) = r₁ * y m := fun m ↦
    sub_eq_zero.mp (eq_zero_of_shift_eq_mul w hr₂ hw_step hw_pos hw_neg m)
  ext m
  exact eq_zero_of_shift_eq_mul y hr₁ hy_step htend_y htend_y_neg m

/-- The `0`-th level operator `arLevelFrameCLM ... 0` has no nonzero eigenvectors at all. -/
theorem arLevelFrameCLM_zero_ce1Frame_no_eigenvector
    (u : ↥(arLevelSubspace ℂ ce1Frame ce1Partition 0)) (μ : ℂ)
    (hu : arLevelFrameCLM isARFrameWithBounds_ce1Frame.isWeightedBessel ce1Partition 0 u = μ • u) :
    u = 0 := by
  have hx : arLevelAmbientCLM isARFrameWithBounds_ce1Frame.isWeightedBessel
      ce1Partition 0 (u : ce1Space) = μ • (u : ce1Space) := by
    rw [← coe_arLevelFrameCLM_apply, hu, SetLike.val_smul]
  have hx0 : (u : ce1Space) 0 = 0 := ce1Frame_S0_eigenvector_zero_coord hx
  ext k n
  rcases eq_or_ne k 0 with rfl | hk
  · rw [hx0]; rfl
  · rw [ce1_mem_level_coord_eq_zero 0 u.2 hk]; rfl

/-- No Hilbert basis of `ce1Space` diagonalizes `arLevelAmbientCLM ... 0`. -/
theorem not_exists_hilbertBasis_diag_ce1Frame {ι : Type*} (b : HilbertBasis ι ℂ ce1Space)
    (σ : ι → ℂ) :
    ¬ ∀ i : ι, arLevelAmbientCLM isARFrameWithBounds_ce1Frame.isWeightedBessel
      ce1Partition 0 (b i) = σ i • b i := by
  intro hdiag
  have h0 : ∀ i : ι, (b i) 0 = 0 := fun i ↦ ce1Frame_S0_eigenvector_zero_coord (hdiag i)
  have hinner : ∀ i : ι, ⟪b i, ce1Frame (0, 0)⟫_ℂ = 0 := fun i ↦ by
    rw [inner_eq_zero_symm, ce1Frame, lp.inner_single_left, h0 i, inner_zero_right]
  have hsum : HasSum (fun _ : ι ↦ (0 : ce1Space)) (ce1Frame (0, 0)) := by
    refine (b.hasSum_repr (ce1Frame (0, 0))).congr_fun fun i ↦ ?_
    simp [b.repr_apply_apply, hinner i]
  have hzero : ce1Frame (0, 0) = 0 := hsum.unique hasSum_zero
  have h1 : (ce1Frame (0, 0) 0) 0 = (1 : ℂ) := by
    change ((lp.single 2 (0 : ℕ) (lp.single 2 (0 : ℤ) 1 +
      (1 / 2 : ℂ) • lp.single 2 ((0 : ℤ) + 1) 1) : ℕ → ce1L2Z) 0 : ℤ → ℂ) 0 = 1
    rw [lp.single_apply_self, lp.coeFn_add, Pi.add_apply, lp.single_apply_self,
      lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 ((0 : ℤ) + 1) 1
        (by omega),
      smul_zero, add_zero]
  rw [hzero] at h1
  norm_num at h1

end Erratum1Counterexample

end Papers.arxiv_2608_18879
