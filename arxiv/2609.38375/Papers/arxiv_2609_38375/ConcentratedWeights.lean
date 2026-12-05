module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38375.Canonicalization
public import Papers.arxiv_2609_38375.Model
public import Papers.arxiv_2609_38375.PepDuality

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Concentrated Weights Lower Bound on the Reduced-Scheme PEP

This module formalizes Subsection "Concentrated weights" (Proposition `\ref{prop-concentration}`)
from Appendix `\ref{app-pep-duality}` of `arXiv:2609.38375v1`
(`appendix_proofs.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.38375».concVertex`: scaled orthonormal basis vertex `ε_i / √2`.
- `Papers.«arxiv-2609.38375».concDomain`: convex hull of `{0}` and `{concVertex T i}`.
- `Papers.«arxiv-2609.38375».concOracle`: smallest-index vertex-or-zero exact LMO on
  `concDomain T`.
- `Papers.«arxiv-2609.38375».totalRowNorm_div_sqrt_two_le_pepPrimalValue`: lower bound
  `totalRowNorm R / √2 ≤ pepPrimalValue R` for `1 ≤ T`.
- `Papers.«arxiv-2609.38375».proposition_concentration`: Proposition `\ref{prop-concentration}`
  (`totalRowNorm R / √2 ≤ pepPrimalValue R` for `2 ≤ T`).

## Source correspondence

- `appendix_proofs.tex`, Proposition `\ref{prop-concentration}`:
  `concVertex`, `concDomain`, `concOracle`, `isExactLMO_concOracle`,
  `proposition_concentration`.

-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_38375

section ConcentratedDomainAndOracle

/-- Scaled orthonormal basis vertex `v_i = ε_i / √2` in `EuclideanSpace ℝ (Fin T)`. -/
def concVertex (T : ℕ) (i : Fin T) : EuclideanSpace ℝ (Fin T) :=
  EuclideanSpace.single i (1 / Real.sqrt 2)

/-- Definitional formula for `concVertex`. -/
lemma concVertex_def (T : ℕ) (i : Fin T) :
    concVertex T i = EuclideanSpace.single i (1 / Real.sqrt 2) := by rfl

/-- Coordinate evaluation of `concVertex`. -/
lemma concVertex_ofLp (T : ℕ) (i j : Fin T) :
    (concVertex T i).ofLp j = if j = i then 1 / Real.sqrt 2 else 0 := by
  rw [concVertex_def, EuclideanSpace.single, PiLp.single_apply]

/-- Inner product of any vector `q` with `concVertex T i`. -/
lemma inner_concVertex_right {T : ℕ} (q : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    inner ℝ q (concVertex T i) = (1 / Real.sqrt 2) * q.ofLp i := by
  rw [concVertex_def, EuclideanSpace.inner_single_right]
  simp

/-- Squared norm of `concVertex T i` is `1 / 2`. -/
lemma norm_sq_concVertex (T : ℕ) (i : Fin T) : ‖concVertex T i‖ ^ 2 = 1 / 2 := by
  rw [concVertex_def, EuclideanSpace.single, PiLp.norm_single,
    Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt zero_le_two]

/-- Norm of `concVertex T i` is at most `1`. -/
lemma norm_concVertex_le_one (T : ℕ) (i : Fin T) : ‖concVertex T i‖ ≤ 1 := by
  have hsq : ‖concVertex T i‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_concVertex]; norm_num
  nlinarith [norm_nonneg (concVertex T i)]

/-- Pairwise distance between any two scaled basis vertices is at most `1`. -/
lemma norm_sub_concVertex_le_one (T : ℕ) (i j : Fin T) :
    ‖concVertex T i - concVertex T j‖ ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · have hinner : inner ℝ (concVertex T i) (concVertex T j) = 0 := by
      rw [inner_concVertex_right, concVertex_ofLp,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij), mul_zero]
    have hsq : ‖concVertex T i - concVertex T j‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sub_sq_real, norm_sq_concVertex, norm_sq_concVertex, hinner]
      norm_num
    nlinarith [norm_nonneg (concVertex T i - concVertex T j)]

/-- Concentrated-weights domain `C = conv({0} ∪ {ε_0 / √2, ..., ε_{T-1} / √2})`. -/
def concDomain (T : ℕ) : Set (EuclideanSpace ℝ (Fin T)) :=
  convexHull ℝ (insert 0 (Set.range (concVertex T)))

/-- Definitional formula for `concDomain`. -/
lemma concDomain_def (T : ℕ) :
    concDomain T = convexHull ℝ (insert 0 (Set.range (concVertex T))) := by rfl

/-- The origin belongs to `concDomain T`. -/
lemma zero_mem_concDomain (T : ℕ) : (0 : EuclideanSpace ℝ (Fin T)) ∈ concDomain T :=
  subset_convexHull ℝ _ (Set.mem_insert 0 _)

/-- Every vertex `concVertex T i` belongs to `concDomain T`. -/
lemma concVertex_mem_concDomain (T : ℕ) (i : Fin T) : concVertex T i ∈ concDomain T :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 ⟨i, rfl⟩)

/-- `concDomain T` is an admissible compact convex domain of diameter at most `1`. -/
theorem isAdmissibleDomain_concDomain (T : ℕ) : IsAdmissibleDomain 1 (concDomain T) := by
  refine ⟨⟨0, zero_mem_concDomain T⟩, ?_, convex_convexHull ℝ _, ?_⟩
  · exact ((Set.finite_range (concVertex T)).insert 0).isCompact_convexHull ℝ
  · rw [concDomain_def, convexHull_diam]
    refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
    rintro x (rfl | ⟨i, rfl⟩) y (rfl | ⟨j, rfl⟩)
    · simp
    · rw [dist_zero_left]; exact norm_concVertex_le_one T j
    · rw [dist_zero_right]; exact norm_concVertex_le_one T i
    · rw [dist_eq_norm]; exact norm_sub_concVertex_le_one T i j

private def concMinInner {T : ℕ} (hT : 0 < T) (q : EuclideanSpace ℝ (Fin T)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun i ↦ inner ℝ q (concVertex T i)

private def concMinIdx {T : ℕ} (hT : 0 < T) (q : EuclideanSpace ℝ (Fin T)) : Fin T :=
  let hs : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  let hit : Finset (Fin T) :=
    Finset.univ.filter fun i ↦ inner ℝ q (concVertex T i) = concMinInner hT q
  have hhit : hit.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hs fun i ↦ inner ℝ q (concVertex T i)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  hit.min' hhit

private lemma concMinInner_le {T : ℕ} (hT : 0 < T) (q : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    concMinInner hT q ≤ inner ℝ q (concVertex T i) :=
  Finset.inf'_le (f := fun k ↦ inner ℝ q (concVertex T k)) (Finset.mem_univ i)

private lemma inner_concVertex_concMinIdx {T : ℕ} (hT : 0 < T) (q : EuclideanSpace ℝ (Fin T)) :
    inner ℝ q (concVertex T (concMinIdx hT q)) = concMinInner hT q := by
  dsimp [concMinIdx]
  set hs : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  set hit : Finset (Fin T) :=
    Finset.univ.filter fun i ↦ inner ℝ q (concVertex T i) = concMinInner hT q
  have hhit : hit.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hs fun i ↦ inner ℝ q (concVertex T i)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  exact (Finset.mem_filter.mp (hit.min'_mem hhit)).2

/-- Smallest-index vertex-or-zero exact LMO on `concDomain T`: returns the smallest-index
minimizing nonzero vertex `concVertex T i` whenever its query pairing is `≤ 0`, and `0`
otherwise. -/
def concOracle (T : ℕ) (q : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  if hT : 0 < T then
    if concMinInner hT q ≤ 0 then concVertex T (concMinIdx hT q) else 0
  else 0

/-- Output of `concOracle T` always lies in `concDomain T`. -/
lemma concOracle_mem (T : ℕ) (q : EuclideanSpace ℝ (Fin T)) :
    concOracle T q ∈ concDomain T := by
  dsimp only [concOracle]
  split_ifs
  · exact concVertex_mem_concDomain T _
  · exact zero_mem_concDomain T
  · exact zero_mem_concDomain T

/-- `concOracle T q` achieves query pairing at most `0 = ⟪q, 0⟫`. -/
lemma concOracle_inner_le_zero (T : ℕ) (q : EuclideanSpace ℝ (Fin T)) :
    inner ℝ q (concOracle T q) ≤ 0 := by
  dsimp only [concOracle]
  split_ifs with hT hm
  · rw [inner_concVertex_concMinIdx]; exact hm
  · simp
  · simp

/-- `concOracle T q` achieves query pairing at most that of any nonzero vertex
`concVertex T i`. -/
lemma concOracle_inner_le_vertex (T : ℕ) (q : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    inner ℝ q (concOracle T q) ≤ inner ℝ q (concVertex T i) := by
  have hT : 0 < T := Nat.zero_lt_of_lt i.2
  dsimp only [concOracle]
  split_ifs with hm
  · rw [inner_concVertex_concMinIdx]; exact concMinInner_le hT q i
  · have hm_pos : 0 < concMinInner hT q := lt_of_not_ge hm
    simpa using hm_pos.le.trans (concMinInner_le hT q i)

/-- `concOracle T` is an exact linear minimization oracle on `concDomain T`. -/
theorem isExactLMO_concOracle (T : ℕ) : IsExactLMO (concDomain T) (concOracle T) := by
  intro q
  refine ⟨concOracle_mem T q, fun w hw ↦ ?_⟩
  rw [concDomain_def] at hw
  refine convexHull_min ?_ (convex_halfSpace_ge ⟨fun _ _ ↦ inner_add_right _ _ _,
    fun _ _ ↦ real_inner_smul_right _ _ _⟩ _) hw
  rintro v (rfl | ⟨i, rfl⟩)
  · simpa using concOracle_inner_le_zero T q
  · exact concOracle_inner_le_vertex T q i

private lemma concOracle_eq_vertex_of_coord_zero {T : ℕ} {q : EuclideanSpace ℝ (Fin T)}
    {k : Fin T} (hk : q.ofLp k = 0) : ∃ i : Fin T, concOracle T q = concVertex T i := by
  have hT : 0 < T := Nat.zero_lt_of_lt k.2
  have hk_inner : inner ℝ q (concVertex T k) ≤ 0 := by
    rw [inner_concVertex_right, hk, mul_zero]
  dsimp only [concOracle]
  split_ifs with hm
  · exact ⟨concMinIdx hT q, rfl⟩
  · exact absurd ((concMinInner_le hT q k).trans hk_inner) hm

end ConcentratedDomainAndOracle

section RecursiveTranscriptAndBound

private lemma ofLp_sum {ι : Type*} {T : ℕ} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin T))
    (k : Fin T) : (∑ r ∈ s, f r).ofLp k = ∑ r ∈ s, (f r).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PiLp.zero_apply]
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private def concTranscriptAux {T : ℕ} (R : ReducedScheme T) :
    ℕ → (Fin T → EuclideanSpace ℝ (Fin T)) × (Fin R.m → EuclideanSpace ℝ (Fin T))
  | 0 => (0, 0)
  | k + 1 =>
      let prev := concTranscriptAux R k
      let gPrev := prev.1
      let vPrev := prev.2
      if hk : k < T then
        let xk : EuclideanSpace ℝ (Fin T) := ∑ r : Fin R.m, R.Gamma ⟨k, hk⟩ r • vPrev r
        let gk : EuclideanSpace ℝ (Fin T) := if xk = 0 then 0 else ‖xk‖⁻¹ • xk
        let g' : Fin T → EuclideanSpace ℝ (Fin T) := fun t ↦ if t.1 = k then gk else gPrev t
        let v' : Fin R.m → EuclideanSpace ℝ (Fin T) := fun r ↦
          if (R.tau r).1 = k then
            concOracle T ((∑ t : Fin T, R.E r t • g' t) + ∑ j : Fin R.m, R.B r j • vPrev j)
          else vPrev r
        (g', v')
      else prev

private def concG {T : ℕ} (R : ReducedScheme T) (t : Fin T) : EuclideanSpace ℝ (Fin T) :=
  (concTranscriptAux R T).1 t

private def concV {T : ℕ} (R : ReducedScheme T) (r : Fin R.m) : EuclideanSpace ℝ (Fin T) :=
  (concTranscriptAux R T).2 r

private def concX {T : ℕ} (R : ReducedScheme T) (t : Fin T) : EuclideanSpace ℝ (Fin T) :=
  ∑ r : Fin R.m, R.Gamma t r • concV R r

private lemma concTranscriptAux_succ_of_lt {T : ℕ} (R : ReducedScheme T) {k : ℕ} (hk : k < T) :
    concTranscriptAux R (k + 1) =
      let prev := concTranscriptAux R k
      let xk : EuclideanSpace ℝ (Fin T) := ∑ r : Fin R.m, R.Gamma ⟨k, hk⟩ r • prev.2 r
      let gk : EuclideanSpace ℝ (Fin T) := if xk = 0 then 0 else ‖xk‖⁻¹ • xk
      let g' : Fin T → EuclideanSpace ℝ (Fin T) := fun t ↦ if t.1 = k then gk else prev.1 t
      (g', fun r ↦ if (R.tau r).1 = k then
        concOracle T ((∑ t : Fin T, R.E r t • g' t) + ∑ j : Fin R.m, R.B r j • prev.2 j)
      else prev.2 r) := by
  rw [concTranscriptAux]
  split_ifs
  rfl

private lemma concTranscriptAux_succ_of_ge {T : ℕ} (R : ReducedScheme T) {k : ℕ} (hk : T ≤ k) :
    concTranscriptAux R (k + 1) = concTranscriptAux R k := by
  rw [concTranscriptAux]
  split_ifs with h
  · omega
  · rfl

private lemma concTranscriptAux_g_eq_of_le {T : ℕ} (R : ReducedScheme T) {m n : ℕ}
    (hmn : m ≤ n) (t : Fin T) (ht : t.1 < m) :
    (concTranscriptAux R n).1 t = (concTranscriptAux R m).1 t := by
  induction n with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hk_le : m ≤ k := Nat.lt_succ_iff.mp hlt
        have hne : t.1 ≠ k := by omega
        by_cases hk : k < T
        · rw [concTranscriptAux_succ_of_lt R hk]; simp [hne, ih hk_le]
        · rw [concTranscriptAux_succ_of_ge R (Nat.le_of_not_lt hk)]; exact ih hk_le

private lemma concTranscriptAux_v_eq_of_le {T : ℕ} (R : ReducedScheme T) {m n : ℕ}
    (hmn : m ≤ n) (r : Fin R.m) (hr : (R.tau r).1 < m) :
    (concTranscriptAux R n).2 r = (concTranscriptAux R m).2 r := by
  induction n with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hk_le : m ≤ k := Nat.lt_succ_iff.mp hlt
        have hne : (R.tau r).1 ≠ k := by omega
        by_cases hk : k < T
        · rw [concTranscriptAux_succ_of_lt R hk]; simp [hne, ih hk_le]
        · rw [concTranscriptAux_succ_of_ge R (Nat.le_of_not_lt hk)]; exact ih hk_le

private lemma concTranscriptAux_invariant {T : ℕ} (hT : 1 ≤ T) (R : ReducedScheme T) :
    ∀ k : ℕ,
      (∀ j : Fin R.m, (R.tau j).1 < k →
        ∃ i : Fin T, (concTranscriptAux R k).2 j = concVertex T i) ∧
      (∀ t : Fin T, t.1 < k → ‖(concTranscriptAux R k).1 t‖ ≤ 1) ∧
      (∀ t : Fin T, t.1 < k → ∀ i : Fin T,
        (∀ j : Fin R.m, (R.tau j).1 < k → ((concTranscriptAux R k).2 j).ofLp i = 0) →
        ((concTranscriptAux R k).1 t).ofLp i = 0) := by
  have hm_lt : R.m < T := by have := R.m_le; omega
  intro k
  induction k with
  | zero =>
      refine ⟨fun j hj ↦ by omega, fun t ht ↦ by omega, fun t ht ↦ by omega⟩
  | succ k ih =>
      rcases ih with ⟨ih_v, ih_gnorm, ih_gsupp⟩
      by_cases hk : k < T
      · let prev := concTranscriptAux R k
        let gPrev := prev.1
        let vPrev := prev.2
        let xk : EuclideanSpace ℝ (Fin T) := ∑ r : Fin R.m, R.Gamma ⟨k, hk⟩ r • vPrev r
        let gk : EuclideanSpace ℝ (Fin T) := if xk = 0 then 0 else ‖xk‖⁻¹ • xk
        let g' : Fin T → EuclideanSpace ℝ (Fin T) := fun t ↦ if t.1 = k then gk else gPrev t
        let v' : Fin R.m → EuclideanSpace ℝ (Fin T) := fun r ↦
          if (R.tau r).1 = k then
            concOracle T ((∑ t : Fin T, R.E r t • g' t) + ∑ j : Fin R.m, R.B r j • vPrev j)
          else vPrev r
        have heq_step : concTranscriptAux R (k + 1) = (g', v') :=
          concTranscriptAux_succ_of_lt R hk
        have hgk_norm : ‖gk‖ ≤ 1 := by
          dsimp [gk]
          split_ifs with h0
          · simp
          · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
        have hgk_supp : ∀ i : Fin T,
            (∀ j : Fin R.m, (R.tau j).1 < k → (vPrev j).ofLp i = 0) → gk.ofLp i = 0 := by
          intro i hi
          have hxk : xk.ofLp i = 0 := by
            have hsum : xk.ofLp i = ∑ r : Fin R.m, (R.Gamma ⟨k, hk⟩ r • vPrev r).ofLp i :=
              ofLp_sum (Finset.univ : Finset (Fin R.m)) _ i
            rw [hsum]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [PiLp.smul_apply, smul_eq_mul]
            by_cases hrk : (R.tau r).1 < k
            · rw [hi r hrk, mul_zero]
            · have hcausal : R.Gamma ⟨k, hk⟩ r = 0 :=
                R.Gamma_causal ⟨k, hk⟩ r (Nat.le_of_not_lt hrk)
              rw [hcausal, zero_mul]
          dsimp [gk]
          split_ifs
          · simp [PiLp.zero_apply]
          · rw [PiLp.smul_apply, smul_eq_mul, hxk, mul_zero]
        have hv_next : ∀ j : Fin R.m, (R.tau j).1 < k + 1 →
            ∃ i : Fin T, v' j = concVertex T i := by
          intro j hj
          dsimp [v']
          split_ifs with hjk
          · classical
            let c : Fin R.m → Fin T := fun r ↦
              if hr : ∃ i : Fin T, vPrev r = concVertex T i then hr.choose else ⟨0, hT⟩
            have hcard : (Finset.univ.image c).card < (Finset.univ : Finset (Fin T)).card := by
              have h1 : (Finset.univ.image c).card ≤ (Finset.univ : Finset (Fin R.m)).card :=
                Finset.card_image_le
              simp only [Finset.card_univ, Fintype.card_fin] at h1 ⊢
              omega
            obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
            have hi₀_prev : ∀ r : Fin R.m, (R.tau r).1 < k → (vPrev r).ofLp i₀ = 0 := by
              intro r hr
              have hvr := ih_v r hr
              have hc_eq : vPrev r = concVertex T (c r) := by
                dsimp [c]
                split_ifs with hvr'
                · exact hvr'.choose_spec
                · exact absurd hvr hvr'
              have hne : i₀ ≠ c r :=
                fun heq ↦ hi₀ (heq ▸ Finset.mem_image_of_mem c (Finset.mem_univ r))
              rw [hc_eq, concVertex_ofLp, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
            let q : EuclideanSpace ℝ (Fin T) :=
              (∑ t : Fin T, R.E j t • g' t) + ∑ r : Fin R.m, R.B j r • vPrev r
            have hq : q.ofLp i₀ = 0 := by
              have hq_add : q.ofLp i₀ =
                  (∑ t : Fin T, R.E j t • g' t).ofLp i₀ +
                    (∑ r : Fin R.m, R.B j r • vPrev r).ofLp i₀ :=
                PiLp.add_apply (fun _ ↦ ℝ) _ _ i₀
              have hE_sum : (∑ t : Fin T, R.E j t • g' t).ofLp i₀ =
                  ∑ t : Fin T, (R.E j t • g' t).ofLp i₀ :=
                ofLp_sum (Finset.univ : Finset (Fin T)) _ i₀
              have hB_sum : (∑ r : Fin R.m, R.B j r • vPrev r).ofLp i₀ =
                  ∑ r : Fin R.m, (R.B j r • vPrev r).ofLp i₀ :=
                ofLp_sum (Finset.univ : Finset (Fin R.m)) _ i₀
              have hE0 : (∑ t : Fin T, (R.E j t • g' t).ofLp i₀) = 0 := by
                refine Finset.sum_eq_zero fun t _ ↦ ?_
                rw [PiLp.smul_apply, smul_eq_mul]
                by_cases htk : (R.tau j).1 < t.1
                · rw [R.E_causal j t htk, zero_mul]
                · have htk' : t.1 ≤ k := by rw [← hjk]; exact Nat.le_of_not_lt htk
                  dsimp [g']
                  split_ifs with hteq
                  · rw [hgk_supp i₀ hi₀_prev, mul_zero]
                  · have htlt : t.1 < k := Nat.lt_of_le_of_ne htk' hteq
                    rw [ih_gsupp t htlt i₀ hi₀_prev, mul_zero]
              have hB0 : (∑ r : Fin R.m, (R.B j r • vPrev r).ofLp i₀) = 0 := by
                refine Finset.sum_eq_zero fun r _ ↦ ?_
                rw [PiLp.smul_apply, smul_eq_mul]
                by_cases hrj : j.1 ≤ r.1
                · rw [R.B_causal j r hrj, zero_mul]
                · have hr_lt : r.1 < j.1 := Nat.lt_of_not_le hrj
                  have htau_lt : (R.tau r).1 < k := hjk ▸ R.tau_strictMono hr_lt
                  rw [hi₀_prev r htau_lt, mul_zero]
              rw [hq_add, hE_sum, hB_sum, hE0, hB0, add_zero]
            exact concOracle_eq_vertex_of_coord_zero hq
          · exact ih_v j (by omega)
        have hgnorm_next : ∀ t : Fin T, t.1 < k + 1 → ‖g' t‖ ≤ 1 := by
          intro t ht
          dsimp [g']
          split_ifs with htk
          · exact hgk_norm
          · exact ih_gnorm t (by omega)
        have hgsupp_next : ∀ t : Fin T, t.1 < k + 1 → ∀ i : Fin T,
            (∀ j : Fin R.m, (R.tau j).1 < k + 1 → (v' j).ofLp i = 0) →
            (g' t).ofLp i = 0 := by
          intro t ht i hi
          have hi_prev : ∀ j : Fin R.m, (R.tau j).1 < k → (vPrev j).ofLp i = 0 := by
            intro j hj
            have hne : (R.tau j).1 ≠ k := by omega
            have hj' := hi j (by omega)
            dsimp [v'] at hj'
            rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hj'
          dsimp [g']
          split_ifs with htk
          · exact hgk_supp i hi_prev
          · exact ih_gsupp t (by omega) i hi_prev
        rw [heq_step]
        exact ⟨hv_next, hgnorm_next, hgsupp_next⟩
      · have heq_step : concTranscriptAux R (k + 1) = concTranscriptAux R k :=
          concTranscriptAux_succ_of_ge R (Nat.le_of_not_lt hk)
        rw [heq_step]
        refine ⟨fun j hj ↦ ih_v j ?_, fun t ht ↦ ih_gnorm t ?_,
          fun t ht i hi ↦ ih_gsupp t ?_ i ?_⟩
        · have := (R.tau j).2; omega
        · omega
        · omega
        · intro j hj; exact hi j (by omega)

private lemma concG_eq_normalize {T : ℕ} (R : ReducedScheme T) (t : Fin T) :
    concG R t = if concX R t = 0 then 0 else ‖concX R t‖⁻¹ • concX R t := by
  have hstab := concTranscriptAux_g_eq_of_le R (Nat.succ_le_of_lt t.2) t (Nat.lt_succ_self t.1)
  rw [concG, hstab, concTranscriptAux_succ_of_lt R t.2]
  simp only [↓reduceIte]
  have hx :
      (∑ r : Fin R.m, R.Gamma ⟨t.1, t.2⟩ r • (concTranscriptAux R t.1).2 r) = concX R t := by
    rw [concX]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change R.Gamma t r • (concTranscriptAux R t.1).2 r = R.Gamma t r • concV R r
    by_cases hrt : (R.tau r).1 < t.1
    · rw [concV, concTranscriptAux_v_eq_of_le R t.2.le r hrt]
    · rw [R.Gamma_causal t r (Nat.le_of_not_lt hrt), zero_smul, zero_smul]
  rw [hx]

private lemma concV_eq_oracle {T : ℕ} (hT : 1 ≤ T) (R : ReducedScheme T) (r : Fin R.m) :
    concV R r = concOracle T
      ((∑ t : Fin T, R.E r t • concG R t) + ∑ j : Fin R.m, R.B r j • concV R j) := by
  have htau_lt : (R.tau r).1 < T := by have := (R.tau r).2; omega
  have hstab := concTranscriptAux_v_eq_of_le R (Nat.succ_le_of_lt htau_lt) r
    (Nat.lt_succ_self (R.tau r).1)
  have hE_eq : (∑ t : Fin T, R.E r t • (concTranscriptAux R ((R.tau r).1 + 1)).1 t) =
      ∑ t : Fin T, R.E r t • concG R t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t.1 ≤ (R.tau r).1
    · rw [concG, concTranscriptAux_g_eq_of_le R (Nat.succ_le_of_lt htau_lt) t (by omega)]
    · rw [R.E_causal r t (Nat.lt_of_not_le ht), zero_smul, zero_smul]
  have hB_eq : (∑ j : Fin R.m, R.B r j • (concTranscriptAux R (R.tau r).1).2 j) =
      ∑ j : Fin R.m, R.B r j • concV R j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < r.1
    · have htau_j : (R.tau j).1 < (R.tau r).1 := R.tau_strictMono hj
      rw [concV, concTranscriptAux_v_eq_of_le R htau_lt.le j htau_j]
    · rw [R.B_causal r j (Nat.le_of_not_lt hj), zero_smul, zero_smul]
  have hg_step : ∀ t : Fin T,
      (if t.1 = (R.tau r).1 then
        let xk := ∑ r' : Fin R.m, R.Gamma ⟨(R.tau r).1, htau_lt⟩ r' •
          (concTranscriptAux R (R.tau r).1).2 r'
        if xk = 0 then 0 else ‖xk‖⁻¹ • xk
      else (concTranscriptAux R (R.tau r).1).1 t) =
        (concTranscriptAux R ((R.tau r).1 + 1)).1 t := by
    intro t
    rw [concTranscriptAux_succ_of_lt R htau_lt]
  rw [concV, hstab, concTranscriptAux_succ_of_lt R htau_lt]
  simp only [↓reduceIte]
  simp_rw [hg_step]
  rw [hE_eq, hB_eq]

private lemma concV_eq_vertex {T : ℕ} (hT : 1 ≤ T) (R : ReducedScheme T) (r : Fin R.m) :
    ∃ i : Fin T, concV R r = concVertex T i := by
  have htau_lt : (R.tau r).1 < T := by have := (R.tau r).2; omega
  exact (concTranscriptAux_invariant hT R T).1 r htau_lt

private lemma isAdmissibleGradientSeq_concG {T : ℕ} (hT : 1 ≤ T) (R : ReducedScheme T) :
    IsAdmissibleGradientSeq 1 (concG R) := by
  intro t
  exact (concTranscriptAux_invariant hT R T).2.1 t t.2

private lemma concX_norm_ge {T : ℕ} (hT : 1 ≤ T) (R : ReducedScheme T) (t : Fin T) :
    rowNorm R t / Real.sqrt 2 ≤ ‖concX R t‖ := by
  classical
  let iOf : Fin R.m → Fin T := fun r ↦ (concV_eq_vertex hT R r).choose
  have hiOf : ∀ r : Fin R.m, concV R r = concVertex T (iOf r) :=
    fun r ↦ (concV_eq_vertex hT R r).choose_spec
  have hcoord (i : Fin T) : (concX R t).ofLp i =
      (1 / Real.sqrt 2) * ∑ r : Fin R.m, if iOf r = i then R.Gamma t r else 0 := by
    have hsum : (concX R t).ofLp i = ∑ r : Fin R.m, (R.Gamma t r • concV R r).ofLp i := by
      rw [concX]; exact ofLp_sum (Finset.univ : Finset (Fin R.m)) _ i
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, hiOf r, concVertex_ofLp]
    by_cases h : iOf r = i
    · simp [h, mul_comm]
    · simp [h, Ne.symm h]
  have hnorm_sq : ‖concX R t‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin T, (∑ r : Fin R.m, if iOf r = i then R.Gamma t r else 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [Real.norm_eq_abs, sq_abs, hcoord, mul_pow, ← Finset.mul_sum]
    congr 1
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hsum_sq : rowNorm R t ^ 2 ≤
      ∑ i : Fin T, (∑ r : Fin R.m, if iOf r = i then R.Gamma t r else 0) ^ 2 := by
    have hstep (i : Fin T) :
        (∑ r : Fin R.m, (if iOf r = i then R.Gamma t r else 0) ^ 2) ≤
          (∑ r : Fin R.m, if iOf r = i then R.Gamma t r else 0) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun r _ ↦ by
        split_ifs <;> [exact R.Gamma_nonneg t r; exact le_rfl]
    calc rowNorm R t ^ 2
        = ∑ r : Fin R.m, R.Gamma t r ^ 2 := rowNorm_sq R t
      _ = ∑ r : Fin R.m, ∑ i : Fin T, if iOf r = i then R.Gamma t r ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ i : Fin T, ∑ r : Fin R.m, (if iOf r = i then R.Gamma t r else 0) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> simp
      _ ≤ ∑ i : Fin T, (∑ r : Fin R.m, if iOf r = i then R.Gamma t r else 0) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hstep i
  have hsq : (rowNorm R t / Real.sqrt 2) ^ 2 ≤ ‖concX R t‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two, hnorm_sq]
    linarith
  have hnonneg : 0 ≤ rowNorm R t / Real.sqrt 2 :=
    div_nonneg (rowNorm_nonneg R t) (Real.sqrt_nonneg 2)
  nlinarith [norm_nonneg (concX R t)]

/-- **Concentrated weights lower bound** (`1 ≤ T` generalization of Proposition
`\ref{prop-concentration}`): for every `T ≥ 1` and reduced scheme `R : ReducedScheme T`,
`totalRowNorm R / √2 ≤ pepPrimalValue R`. -/
theorem totalRowNorm_div_sqrt_two_le_pepPrimalValue {T : ℕ} (hT : 1 ≤ T) (R : ReducedScheme T) :
    totalRowNorm R / Real.sqrt 2 ≤ pepPrimalValue R := by
  have hv : ∀ r : Fin R.m, concV R r ∈ concDomain T := fun r ↦ by
    obtain ⟨i, hi⟩ := concV_eq_vertex hT R r
    rw [hi]
    exact concVertex_mem_concDomain T i
  have hor : ∀ (r : Fin R.m), ∀ w ∈ concDomain T,
      inner ℝ ((∑ t : Fin T, R.E r t • concG R t) + ∑ k : Fin R.m, R.B r k • concV R k)
        (concV R r) ≤
      inner ℝ ((∑ t : Fin T, R.E r t • concG R t) + ∑ k : Fin R.m, R.B r k • concV R k) w := by
    intro r w hw
    rw [concV_eq_oracle hT R r]
    exact (isExactLMO_concOracle T).le _ hw
  obtain ⟨hfeas, hobj⟩ := pepGramMatrix_isPepPrimalFeasible R (isAdmissibleDomain_concDomain T)
    (zero_mem_concDomain T) hv (zero_mem_concDomain T) (isAdmissibleGradientSeq_concG hT R) hor
  have hreg :
      totalRowNorm R / Real.sqrt 2 ≤
        regretAgainst (concG R) (fun t ↦ ∑ r, R.Gamma t r • concV R r) 0 := by
    have hterm (t : Fin T) : rowNorm R t / Real.sqrt 2 ≤ inner ℝ (concG R t) (concX R t - 0) := by
      have hinner : inner ℝ (concG R t) (concX R t - 0) = ‖concX R t‖ := by
        rw [sub_zero, concG_eq_normalize]
        split_ifs with h0
        · simp [h0]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul]
      exact (concX_norm_ge hT R t).trans_eq hinner.symm
    calc totalRowNorm R / Real.sqrt 2
        = ∑ t : Fin T, rowNorm R t / Real.sqrt 2 := by
          rw [totalRowNorm_def, Finset.sum_div]
      _ ≤ ∑ t : Fin T, inner ℝ (concG R t) (concX R t - 0) := Finset.sum_le_sum fun t _ ↦ hterm t
      _ = regretAgainst (concG R) (fun t ↦ ∑ r, R.Gamma t r • concV R r) 0 := by rfl
  exact hreg.trans (hobj ▸ pepPrimalObj_le_pepPrimalValue hfeas)

/-- **Proposition (`\ref{prop-concentration}`)**: for `T ≥ 2` and any reduced scheme
`R : ReducedScheme T`, the primal PEP optimal value satisfies
`totalRowNorm R / √2 ≤ pepPrimalValue R`. -/
theorem proposition_concentration {T : ℕ} (hT : 2 ≤ T) (R : ReducedScheme T) :
    totalRowNorm R / Real.sqrt 2 ≤ pepPrimalValue R :=
  totalRowNorm_div_sqrt_two_le_pepPrimalValue (by omega) R

end RecursiveTranscriptAndBound

end Papers.arxiv_2609_38375
