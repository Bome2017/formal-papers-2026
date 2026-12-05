module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.Construction

import Mathlib.Tactic.Module

/-!
# Main Theorem (Theorem 1.1) and 1D Exact Membership Structure

This module derives **Theorem 1.1 (`main.thm`)** of Abdelkader and Mount,
*"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`), from the constructive
preprocessing theorem `apm_construction` (**Lemma 4.5**) by linking the paper's `ε * diam(K)`
boundary-distance specification directly to the `γ`-canonical erosion `erosion γ (γ ^ 2 * ε) K`,
and also provides the exact `O(n)`-preprocessing / `O(1)`-space / `O(1)`-query 1D counterpart
`main_theorem_dim_one` via a single linear fold over the input halfspaces.

## Main definitions

* `Papers.arxiv_2607_28885.extractInterval1D`

## Main results

* `Papers.arxiv_2607_28885.mem_erosion_of_dist_frontier_gt`
* `Papers.arxiv_2607_28885.gamma_le_diam_of_isCanonicalForm`
* `Papers.arxiv_2607_28885.main_theorem` (**Theorem 1.1**, `main.thm`, `d ≥ 2`)
* `Papers.arxiv_2607_28885.main_theorem_dim_one` (**Theorem 1.1** for `d = 1`)
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology

/-! ### Boundary-Distance Characterization of Erosion and Diameter Bound -/

/-- Boundary-distance characterization of `erosion γ δ K`: if `q ∈ K` lies at Euclidean distance
`> δ / γ` from `frontier K`, then `q ∈ erosion γ δ K`. -/
theorem mem_erosion_of_dist_frontier_gt {d : ℕ} {γ δ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hδ0 : 0 < δ) (hδ : 2 * δ < γ) {q : EuclideanSpace ℝ (Fin d)} (hqK : q ∈ (K : Set _))
    (hdist : ∀ b ∈ frontier (K : Set _), δ / γ < dist q b) :
    q ∈ erosion γ δ K := by
  by_contra hnot
  have hγ := hK.γ_pos
  have hq_ne : q ≠ 0 := fun h0 => hnot (h0 ▸ zero_mem_erosion hK.zero_mem)
  set sK := rayExit K 0 q
  have hsK_ge1 : 1 ≤ sK :=
    (add_smul_mem_iff_le_rayExit hK.zero_mem hq_ne zero_le_one).1 (by simpa using hqK)
  have hsK_pos : 0 < sK := lt_of_lt_of_le zero_lt_one hsK_ge1
  set b : EuclideanSpace ℝ (Fin d) := sK • q
  have hb_fr : b ∈ frontier (K : Set _) := by
    simpa [b] using add_rayExit_smul_mem_frontier hK.zero_mem hq_ne
  have hb_K : b ∈ (K : Set _) := by
    simpa [b] using add_rayExit_smul_mem hK.zero_mem hq_ne
  have hb_norm : ‖b‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hK.subset_closedBall hb_K
  set c_er : ℝ := 1 - 2 * δ / γ
  have hc_pos : 0 < c_er := by dsimp [c_er]; rw [sub_pos, div_lt_one hγ]; exact hδ
  have hsK_lt : sK < c_er⁻¹ := by
    by_contra hge
    push Not at hge
    have hmem : c_er⁻¹ • q ∈ (K : Set _) := by
      have := (add_smul_mem_iff_le_rayExit hK.zero_mem hq_ne (inv_nonneg.2 hc_pos.le)).2 hge
      simpa using this
    exact hnot (mem_erosion_iff.2 ⟨c_er⁻¹ • q, hmem,
      by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩)
  have hinv_gt : c_er < sK⁻¹ := (lt_inv_comm₀ hsK_pos hc_pos).1 hsK_lt
  have hdist_le : dist q b ≤ δ / γ := by
    rw [dist_eq_norm]
    have hdiff : q - b = (sK⁻¹ - 1) • b := by
      dsimp [b]; rw [sub_smul, one_smul, smul_smul, inv_mul_cancel₀ hsK_pos.ne', one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [inv_le_one_of_one_le₀ hsK_ge1])]
    have h1 : -(sK⁻¹ - 1) < 2 * δ / γ := by dsimp [c_er] at hinv_gt; linarith
    calc -(sK⁻¹ - 1) * ‖b‖ ≤ (2 * δ / γ) * (1 / 2) :=
          mul_le_mul h1.le hb_norm (norm_nonneg b) (by positivity)
      _ = δ / γ := by ring
  linarith [hdist b hb_fr]

/-- Diameter lower bound for a `γ`-canonical convex body `K ⊆ ℝᵈ` (`1 ≤ d`): `γ ≤ Metric.diam K`. -/
theorem gamma_le_diam_of_isCanonicalForm {d : ℕ} (hd : 1 ≤ d) {γ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K) :
    γ ≤ Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hd⟩]
      · simp [e, EuclideanSpace.single]
      · intro b _ hb; simp [e, EuclideanSpace.single, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg e]
  have hγ := hK.γ_pos
  have hp : (γ / 2) • e ∈ (K : Set _) := by
    apply hK.closedBall_subset
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hγ).le,
      he_norm, mul_one]
  have hm : (-(γ / 2)) • e ∈ (K : Set _) := by
    apply hK.closedBall_subset
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (half_pos hγ), he_norm, mul_one]
  have hdist : dist ((γ / 2) • e) ((-(γ / 2)) • e) = γ := by
    rw [dist_eq_norm]
    have hsub : (γ / 2) • e - (-(γ / 2)) • e = γ • e := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg hγ.le, he_norm, mul_one]
  calc γ = dist ((γ / 2) • e) ((-(γ / 2)) • e) := hdist.symm
    _ ≤ Metric.diam (K : Set _) := Metric.dist_le_diam_of_mem K.isCompact.isBounded hp hm

/-! ### Theorem 1.1 (`main.thm`): Main Result (`d ≥ 2`) -/

/-- **Theorem 1.1 (`main.thm`, `d ≥ 2`)**:
For every fixed dimension `d ≥ 2` and fatness parameter `γ ∈ (0, 1]`, there exist constants
`C_space, C_query, C_finger, C_build > 0` depending only on `d` and `γ` such that for any
`γ`-canonical convex polytope `K ⊆ ℝᵈ` represented as the intersection of `n` closed halfspaces `H`
and any `0 < ε < 1 / 2`, the constructively built APM data structure `ds` satisfies:
1. **Space**: `ds.spaceWords ≤ C_space * (1 / ε) ^ ((d - 1) / 2)`;
2. **`ε`-APM Correctness & Worst-Case Query Time**: for every `q ∈ ℝᵈ`,
   - if `q ∈ K` and `∀ b ∈ frontier K, ε * diam(K) < dist q b`, then `(ds.query q).answer = true`,
   - if `(ds.query q).answer = true`, then `q ∈ K`,
   - query work is `≤ C_query * (1 + log (1 / ε))`;
3. **Finger Search**: for all `p, q ∈ K` at distance `> ε * diam(K)` from `frontier K` and any
   finger covering `p`, finger search succeeds in work `≤ C_finger * (1 + d_K(p, q))`;
4. **Preprocessing Time**: `ds.constructionOps ≤ C_build * (n + (1 / ε) ^ (2 * d))`
   (matching Lemma 4.5's `O(n + 1 / ε^{O(d)})`; see `README.md` `## Formalization Notes`). -/
theorem main_theorem {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C_space C_query C_finger C_build : ℝ,
      0 < C_space ∧ 0 < C_query ∧ 0 < C_finger ∧ 0 < C_build ∧
      ∀ {ε : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)},
        IsCanonicalForm γ K → (K : Set _) = polytopeOfHalfspaces H → 0 < ε → 2 * ε < 1 →
        let ds := constructAPM (by omega) γ (γ ^ 2 * ε) H
        (ds.constructionOps : ℝ) ≤ C_build * ((H.length : ℝ) + (1 / ε) ^ (2 * d)) ∧
        (ds.spaceWords : ℝ) ≤ C_space * (1 / ε) ^ (((d : ℝ) - 1) / 2) ∧
        (∀ q : EuclideanSpace ℝ (Fin d),
          let res := ds.query q
          (q ∈ (K : Set _) →
            (∀ b ∈ frontier (K : Set (EuclideanSpace ℝ (Fin d))),
              ε * Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) < dist q b) →
            res.answer = true) ∧
          (res.answer = true → q ∈ (K : Set _)) ∧
          ((res.steps * (ds.maxDegree + 1) : ℕ) : ℝ) ≤ C_query * (1 + Real.log (1 / ε))) ∧
        (∀ {p q : EuclideanSpace ℝ (Fin d)},
          p ∈ (K : Set _) →
          (∀ b ∈ frontier (K : Set (EuclideanSpace ℝ (Fin d))),
            ε * Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) < dist p b) →
          q ∈ (K : Set _) →
          (∀ b ∈ frontier (K : Set (EuclideanSpace ℝ (Fin d))),
            ε * Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) < dist q b) →
          ∀ (finger : { x // x ∈ ds.centers }), p ∈ ds.covEllipsoid finger.1 →
            let res := ds.fingerQuery p q finger
            res.answer = true ∧ q ∈ ds.covEllipsoid res.finalVertex.1 ∧
              ((res.steps * (ds.maxDegree + 1) : ℕ) : ℝ) ≤
                C_finger * (1 + hilbertDist K p q)) := by
  obtain ⟨Cs, Cq, Cf, Cb, hCs, hCq, hCf, hCb, hcons⟩ := apm_construction hd hγ0 hγ1
  set fac_sp : ℝ := (1 / γ ^ 2) ^ (((d : ℝ) - 1) / 2)
  set fac_q : ℝ := 1 + Real.log (1 / γ ^ 2)
  set fac_b : ℝ := (1 / γ ^ 2) ^ (2 * d)
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have hγ2_le1 : γ ^ 2 ≤ 1 := by nlinarith
  have hinv_γ2_ge1 : (1 : ℝ) ≤ 1 / γ ^ 2 := (one_le_div hγ2_pos).2 hγ2_le1
  have hlog_γ2_nn : 0 ≤ Real.log (1 / γ ^ 2) := Real.log_nonneg hinv_γ2_ge1
  have hfac_b_ge1 : (1 : ℝ) ≤ fac_b := one_le_pow₀ hinv_γ2_ge1
  refine ⟨Cs * fac_sp, Cq * fac_q, Cf, Cb * fac_b, by positivity, by positivity, hCf,
    by positivity, fun {ε K H} hK hKH hε0 hε1 => ?_⟩
  set δ : ℝ := γ ^ 2 * ε
  have hδ0 : 0 < δ := mul_pos hγ2_pos hε0
  have hδ_lt : 2 * δ < γ := by
    have h1 : 2 * γ ^ 2 * ε = γ * (γ * (2 * ε)) := by ring
    dsimp [δ]; nlinarith
  obtain ⟨hbuild, hspace, _, hquery, hfinger⟩ := hcons hK hKH hδ0 hδ_lt
  have hdiam_ge : γ ≤ Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) :=
    gamma_le_diam_of_isCanonicalForm (by omega) hK
  have hto_er : ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ (K : Set _) →
      (∀ b ∈ frontier (K : Set (EuclideanSpace ℝ (Fin d))),
        ε * Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) < dist x b) →
      x ∈ erosion γ δ K := by
    intro x hxK hdist
    refine mem_erosion_of_dist_frontier_gt hK hδ0 hδ_lt hxK fun b hb => ?_
    have h1 : δ / γ = γ * ε := by dsimp [δ]; field_simp [hγ0.ne']
    have h2 : γ * ε ≤ ε * Metric.diam (K : Set (EuclideanSpace ℝ (Fin d))) := by nlinarith
    linarith [hdist b hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpow : (1 / δ) ^ (2 * d) = fac_b * (1 / ε) ^ (2 * d) := by
      dsimp [δ, fac_b]; rw [← mul_pow]; congr 1; field_simp [hγ2_pos.ne', hε0.ne']
    rw [hpow] at hbuild
    calc ((constructAPM (by omega) γ δ H).constructionOps : ℝ)
        ≤ Cb * ((H.length : ℝ) + fac_b * (1 / ε) ^ (2 * d)) := hbuild
      _ ≤ Cb * (fac_b * (H.length : ℝ) + fac_b * (1 / ε) ^ (2 * d)) := by
          gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) H.length]
      _ = Cb * fac_b * ((H.length : ℝ) + (1 / ε) ^ (2 * d)) := by ring
  · have hpow : (1 / δ) ^ (((d : ℝ) - 1) / 2) = fac_sp * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
      dsimp [δ, fac_sp]
      have : 1 / (γ ^ 2 * ε) = (1 / γ ^ 2) * (1 / ε) := by field_simp [hγ2_pos.ne', hε0.ne']
      rw [this, Real.mul_rpow (by positivity) (by positivity)]
    rw [hpow] at hspace
    calc ((constructAPM (by omega) γ δ H).spaceWords : ℝ)
        ≤ Cs * (fac_sp * (1 / ε) ^ (((d : ℝ) - 1) / 2)) := hspace
      _ = Cs * fac_sp * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by ring
  · intro q
    obtain ⟨hc, hs, hst⟩ := hquery q
    have hlog_le : 1 + Real.log (1 / δ) ≤ fac_q * (1 + Real.log (1 / ε)) := by
      have hsplit : Real.log (1 / δ) = Real.log (1 / γ ^ 2) + Real.log (1 / ε) := by
        have : 1 / δ = (1 / γ ^ 2) * (1 / ε) := by dsimp [δ]; field_simp [hγ2_pos.ne', hε0.ne']
        rw [this, Real.log_mul (by positivity) (by positivity)]
      have hlog_ε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).2 (by linarith))
      rw [hsplit]; dsimp [fac_q]; nlinarith
    refine ⟨fun hqK hdist => hc (hto_er q hqK hdist), hs, ?_⟩
    exact hst.trans (by
      calc Cq * (1 + Real.log (1 / δ)) ≤ Cq * (fac_q * (1 + Real.log (1 / ε))) := by gcongr
        _ = Cq * fac_q * (1 + Real.log (1 / ε)) := by ring)
  · intro p q hpK hpdist hqK hqdist finger hp_finger
    exact hfinger (hto_er p hpK hpdist) (hto_er q hqK hqdist) finger hp_finger

/-! ### 1D Exact Membership Structure (`d = 1`) -/

private noncomputable def extractInterval1DFold (L : List (Halfspace 1)) (lo₀ hi₀ : ℝ) :
    ℝ × ℝ := by
  classical
  exact L.foldl (fun (acc : ℝ × ℝ) (h : Halfspace 1) =>
    if 0 < h.normal.ofLp 0 then
      (acc.1, min acc.2 (h.offset / h.normal.ofLp 0))
    else if h.normal.ofLp 0 < 0 then
      (max acc.1 (h.offset / h.normal.ofLp 0), acc.2)
    else
      acc) (lo₀, hi₀)

/-- Single linear pass over `H : List (Halfspace 1)` extracting the interval `[lo, hi]`
intersected with `[-1/2, 1/2]`: performs `O(H.length)` operations and returns 2 real numbers. -/
noncomputable def extractInterval1D (H : List (Halfspace 1)) : ℝ × ℝ :=
  extractInterval1DFold H (-(1 / 2 : ℝ)) (1 / 2 : ℝ)

private theorem extractInterval1D_fold_spec :
    ∀ (L : List (Halfspace 1)) (lo₀ hi₀ : ℝ),
      let res := extractInterval1DFold L lo₀ hi₀
      (∀ t : ℝ, res.1 ≤ t ↔
        lo₀ ≤ t ∧ ∀ h ∈ L, h.normal.ofLp 0 < 0 → h.offset / h.normal.ofLp 0 ≤ t) ∧
      (∀ t : ℝ, t ≤ res.2 ↔
        t ≤ hi₀ ∧ ∀ h ∈ L, 0 < h.normal.ofLp 0 → t ≤ h.offset / h.normal.ofLp 0) := by
  classical
  intro L
  induction L with
  | nil =>
    intro lo₀ hi₀
    simp [extractInterval1DFold]
  | cons h tl ih =>
    intro lo₀ hi₀
    dsimp only [extractInterval1DFold] at ih
    dsimp only [extractInterval1DFold, List.foldl]
    by_cases hp : 0 < h.normal.ofLp 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      obtain ⟨h1, h2⟩ := ih lo₀ (min hi₀ (h.offset / h.normal.ofLp 0))
      refine ⟨fun t => ?_, fun t => ?_⟩
      · rw [h1 t]
        constructor
        · rintro ⟨hlo, hall⟩
          refine ⟨hlo, fun g hg hgneg => ?_⟩
          rcases List.mem_cons.1 hg with rfl | hgtl
          · linarith
          · exact hall g hgtl hgneg
        · rintro ⟨hlo, hall⟩
          exact ⟨hlo, fun g hg hgneg => hall g (List.mem_cons_of_mem h hg) hgneg⟩
      · rw [h2 t, le_min_iff]
        constructor
        · rintro ⟨⟨hhi, hh⟩, hall⟩
          refine ⟨hhi, fun g hg hgpos => ?_⟩
          rcases List.mem_cons.1 hg with rfl | hgtl
          · exact hh
          · exact hall g hgtl hgpos
        · rintro ⟨hhi, hall⟩
          exact ⟨⟨hhi, hall h (List.mem_cons_self ..) hp⟩,
            fun g hg hgpos => hall g (List.mem_cons_of_mem h hg) hgpos⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      by_cases hn : h.normal.ofLp 0 < 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
        obtain ⟨h1, h2⟩ := ih (max lo₀ (h.offset / h.normal.ofLp 0)) hi₀
        refine ⟨fun t => ?_, fun t => ?_⟩
        · rw [h1 t, max_le_iff]
          constructor
          · rintro ⟨⟨hlo, hh⟩, hall⟩
            refine ⟨hlo, fun g hg hgneg => ?_⟩
            rcases List.mem_cons.1 hg with rfl | hgtl
            · exact hh
            · exact hall g hgtl hgneg
          · rintro ⟨hlo, hall⟩
            exact ⟨⟨hlo, hall h (List.mem_cons_self ..) hn⟩,
              fun g hg hgneg => hall g (List.mem_cons_of_mem h hg) hgneg⟩
        · rw [h2 t]
          constructor
          · rintro ⟨hhi, hall⟩
            refine ⟨hhi, fun g hg hgpos => ?_⟩
            rcases List.mem_cons.1 hg with rfl | hgtl
            · exact absurd hgpos hp
            · exact hall g hgtl hgpos
          · rintro ⟨hhi, hall⟩
            exact ⟨hhi, fun g hg hgpos => hall g (List.mem_cons_of_mem h hg) hgpos⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
        obtain ⟨h1, h2⟩ := ih lo₀ hi₀
        refine ⟨fun t => ?_, fun t => ?_⟩
        · rw [h1 t]
          constructor
          · rintro ⟨hlo, hall⟩
            refine ⟨hlo, fun g hg hgneg => ?_⟩
            rcases List.mem_cons.1 hg with rfl | hgtl
            · exact absurd hgneg hn
            · exact hall g hgtl hgneg
          · rintro ⟨hlo, hall⟩
            exact ⟨hlo, fun g hg hgneg => hall g (List.mem_cons_of_mem h hg) hgneg⟩
        · rw [h2 t]
          constructor
          · rintro ⟨hhi, hall⟩
            refine ⟨hhi, fun g hg hgpos => ?_⟩
            rcases List.mem_cons.1 hg with rfl | hgtl
            · exact absurd hgpos hp
            · exact hall g hgtl hgpos
          · rintro ⟨hhi, hall⟩
            exact ⟨hhi, fun g hg hgpos => hall g (List.mem_cons_of_mem h hg) hgpos⟩

/-- **1D Main Theorem (`d = 1`)**:
For any `γ`-canonical convex polytope `K = polytopeOfHalfspaces H ⊆ ℝ¹`, the linear-time
constructor `extractInterval1D H` produces `[lo, hi]` with `lo ≤ -(γ / 2)` and `γ / 2 ≤ hi`
giving an exact `O(1)`-space, `O(1)`-query membership oracle for `K`. -/
theorem main_theorem_dim_one {γ : ℝ} (hγ0 : 0 < γ)
    {K : ConvexBody (EuclideanSpace ℝ (Fin 1))} {H : List (Halfspace 1)}
    (hK : IsCanonicalForm γ K) (hKH : (K : Set _) = polytopeOfHalfspaces H) :
    let iv := extractInterval1D H
    iv.1 ≤ -(γ / 2) ∧ γ / 2 ≤ iv.2 ∧
      (∀ q : EuclideanSpace ℝ (Fin 1),
        q ∈ (K : Set _) ↔ iv.1 ≤ q.ofLp 0 ∧ q.ofLp 0 ≤ iv.2) := by
  obtain ⟨hlo_iff, hhi_iff⟩ := extractInterval1D_fold_spec H (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  have hinner1 : ∀ (a q : EuclideanSpace ℝ (Fin 1)),
      inner ℝ a q = a.ofLp 0 * q.ofLp 0 := fun a q => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [star_trivial, mul_comm]
  have hiff : ∀ q : EuclideanSpace ℝ (Fin 1),
      q ∈ (K : Set _) ↔
        (extractInterval1D H).1 ≤ q.ofLp 0 ∧ q.ofLp 0 ≤ (extractInterval1D H).2 := by
    intro q
    dsimp only [extractInterval1D]
    rw [hlo_iff (q.ofLp 0), hhi_iff (q.ofLp 0)]
    constructor
    · intro hq
      have hq_ball := hK.subset_closedBall hq
      rw [Metric.mem_closedBall, dist_zero_right] at hq_ball
      have habs : |q.ofLp 0| ≤ 1 / 2 := by
        have hsq : |q.ofLp 0| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have hn : ‖q‖ ^ 2 = |q.ofLp 0| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
          rw [← hn]
          exact pow_le_pow_left₀ (norm_nonneg q) hq_ball 2
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by norm_num)] at hrt
      rw [hKH, mem_polytopeOfHalfspaces_iff] at hq
      refine ⟨⟨(abs_le.1 habs).1, fun h hh hneg => ?_⟩, ⟨(abs_le.1 habs).2, fun h hh hpos => ?_⟩⟩
      · have hle := hq h hh
        rw [hinner1] at hle
        exact (div_le_iff_of_neg hneg).2 (by linarith)
      · have hle := hq h hh
        rw [hinner1] at hle
        exact (le_div_iff₀ hpos).2 (by linarith)
    · rintro ⟨⟨_, hall_neg⟩, ⟨_, hall_pos⟩⟩
      rw [hKH, mem_polytopeOfHalfspaces_iff]
      intro h hh
      rw [hinner1]
      rcases lt_trichotomy (h.normal.ofLp 0) 0 with hneg | hzero | hpos
      · have hle := hall_neg h hh hneg
        have := (div_le_iff_of_neg hneg).1 hle
        linarith
      · have h0 := mem_polytopeOfHalfspaces_iff.1 (hKH ▸ hK.zero_mem) h hh
        rw [inner_zero_right] at h0
        rw [hzero, zero_mul]
        exact h0
      · have hle := hall_pos h hh hpos
        have := (le_div_iff₀ hpos).1 hle
        linarith
  have hneg_mem : WithLp.toLp 2 (fun _ : Fin 1 => -(γ / 2)) ∈ (K : Set _) := by
    apply hK.closedBall_subset
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => -(γ / 2))‖ ^ 2 = (γ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [abs_of_pos hγ0]
    have hrt := Real.sqrt_le_sqrt hsq.le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hγ0).le] at hrt
  have hpos_mem : WithLp.toLp 2 (fun _ : Fin 1 => γ / 2) ∈ (K : Set _) := by
    apply hK.closedBall_subset
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => γ / 2)‖ ^ 2 = (γ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [abs_of_pos hγ0]
    have hrt := Real.sqrt_le_sqrt hsq.le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hγ0).le] at hrt
  exact ⟨((hiff _).1 hneg_mem).1, ((hiff _).1 hpos_mem).2, hiff⟩

end Papers.arxiv_2607_28885
