module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.DirichletDependence

/-!
# Uniform Continuity of Self-Similar Dirichlet Temperature Profiles

Formalizes `Proposition 1.3` in Section 1.3 of `EPanov1.tex` (`arXiv:2608.10732`):
the self-similar Dirichlet temperature profile `u_D ↦ dirichletSolution p u_D` is continuous on
`(u_0, +∞)` with respect to the uniform norm on `[0, +∞)`.

## Main declarations

- `Papers.arxiv_2608_10732.dirichletSolution_uniform_continuous`: uniform continuity of
  `u_D ↦ dirichletSolution p u_D` in the uniform norm on `[0, +∞)` for `u_D ∈ (u_0, +∞)`
  (`Proposition 1.3`).

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 1.3, `Proposition 1.3`: `dirichletSolution_uniform_continuous`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

private lemma continuousAt_stefanF_coord {m : ℕ} (j : Fin m) (c : ℝ) (η₀ : Fin m → ℝ) :
    ContinuousAt (fun η : Fin m → ℝ ↦ stefanF (η j / c)) η₀ :=
  (continuous_stefanF.comp
    ((continuous_apply j : Continuous fun η : Fin m → ℝ ↦ η j).div_const c)).continuousAt

private lemma continuousAt_stefanF_prod_coord {m : ℕ} (j : Fin m) (c : ℝ)
    (q₀ : ℝ × (Fin m → ℝ)) :
    ContinuousAt (fun q : ℝ × (Fin m → ℝ) ↦ stefanF (q.2 j / c)) q₀ :=
  (continuous_stefanF.comp
    (((continuous_apply j : Continuous fun η : Fin m → ℝ ↦ η j).comp
      continuous_snd).div_const c)).continuousAt

/-- Uniform closeness of `selfSimilarTemp p n ξ uD x` on `x ≥ 0` when `(ξ, uD) → (ξ_*, u_*)`
at an interior point `ξ_* ∈ stefanCone n`. -/
private lemma uniform_close_selfSimilarTemp_interior (p : StefanParams) (n : ℕ)
    {ξStar : Fin n → ℝ} (hξStar : ξStar ∈ stefanCone n) (uStar : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ξ : Fin n → ℝ} {uD : ℝ},
      dist ξ ξStar < δ → |uD - uStar| < δ →
      ∀ x : ℝ, 0 ≤ x →
        |selfSimilarTemp p n ξ uD x - selfSimilarTemp p n ξStar uStar x| < ε := by
  have hphase_close : ∀ k : ℕ, ∃ δk > 0, ∀ {ξ : Fin n → ℝ} {uD : ℝ},
      dist ξ ξStar < δk → |uD - uStar| < δk →
      ∀ x : ℝ, 0 ≤ x →
        |dirichletPhaseFormula p n ξ uD k x - dirichletPhaseFormula p n ξStar uStar k x| <
          ε / 2 := by
    intro k
    by_cases hk : k < n
    · let k' : Fin n := ⟨k, hk⟩
      have hdiff_ne : lowerF p ξStar k' - upperF p ξStar k' ≠ 0 := by
        intro h; linarith [upperF_sub_lowerF_pos p hξStar.1 k']
      let c_of : (Fin n → ℝ) → ℝ := fun η ↦
        (p.u (k + 1) - p.u k) / (lowerF p η k' - upperF p η k')
      have hc_cont : ContinuousAt c_of ξStar := by
        dsimp only [c_of]
        refine ContinuousAt.div continuousAt_const ?_ hdiff_ne
        cases k with
        | zero =>
          have : (fun η : Fin n → ℝ ↦ lowerF p η k' - upperF p η k') =
              fun η ↦ stefanF (η ⟨0, hk⟩ / p.a 0) - 1 := by
            ext η; rw [lowerF_eq, upperF_zero]
          rw [this]
          exact (continuousAt_stefanF_coord ⟨0, hk⟩ (p.a 0) ξStar).sub continuousAt_const
        | succ r =>
          have : (fun η : Fin n → ℝ ↦ lowerF p η k' - upperF p η k') =
              fun η ↦ stefanF (η ⟨r + 1, hk⟩ / p.a (r + 1)) -
                stefanF (η ⟨r, Nat.lt_of_succ_lt hk⟩ / p.a (r + 1)) := by
            ext η; rw [lowerF_eq, upperF_succ]
          rw [this]
          exact (continuousAt_stefanF_coord ⟨r + 1, hk⟩ (p.a (r + 1)) ξStar).sub
            (continuousAt_stefanF_coord ⟨r, Nat.lt_of_succ_lt hk⟩ (p.a (r + 1)) ξStar)
      let d_of : (Fin n → ℝ) → ℝ := fun η ↦ c_of η * upperF p η k'
      have hd_cont : ContinuousAt d_of ξStar := by
        dsimp only [d_of]
        refine hc_cont.mul ?_
        cases k with
        | zero =>
          have : (fun η : Fin n → ℝ ↦ upperF p η k') = fun _ ↦ 1 := by
            ext η; rw [upperF_zero]
          rw [this]; exact continuousAt_const
        | succ r =>
          have : (fun η : Fin n → ℝ ↦ upperF p η k') =
              fun η ↦ stefanF (η ⟨r, Nat.lt_of_succ_lt hk⟩ / p.a (r + 1)) := by
            ext η; rw [upperF_succ]
          rw [this]
          exact continuousAt_stefanF_coord ⟨r, Nat.lt_of_succ_lt hk⟩ (p.a (r + 1)) ξStar
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hc_cont (ε / 4) (by linarith)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hd_cont (ε / 4) (by linarith)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {ξ uD} hξ_dist _ x hx ↦ ?_⟩
      rw [dirichletPhaseFormula_lt p ξ uD hk, dirichletPhaseFormula_lt p ξStar uStar hk]
      have hF0 : 0 ≤ stefanF (x / p.a k) :=
        (stefanF_zero ▸ strictMono_stefanF.monotone (div_nonneg hx (p.a_pos k).le))
      have hF1 : stefanF (x / p.a k) ≤ 1 := (stefanF_lt_one _).le
      have hFabs : |stefanF (x / p.a k)| ≤ 1 := abs_le.mpr ⟨by linarith, hF1⟩
      have hc_err := h1 (lt_of_lt_of_le hξ_dist (min_le_left _ _))
      have hd_err := h2 (lt_of_lt_of_le hξ_dist (min_le_right _ _))
      rw [Real.dist_eq] at hc_err hd_err
      have hident :
          p.u k + (p.u (k + 1) - p.u k) / (lowerF p ξ k' - upperF p ξ k') *
              (stefanF (x / p.a k) - upperF p ξ k') -
            (p.u k + (p.u (k + 1) - p.u k) / (lowerF p ξStar k' - upperF p ξStar k') *
              (stefanF (x / p.a k) - upperF p ξStar k')) =
          (c_of ξ - c_of ξStar) * stefanF (x / p.a k) - (d_of ξ - d_of ξStar) := by
        dsimp only [c_of, d_of]; ring
      rw [hident]
      calc
        |(c_of ξ - c_of ξStar) * stefanF (x / p.a k) - (d_of ξ - d_of ξStar)|
          ≤ |(c_of ξ - c_of ξStar) * stefanF (x / p.a k)| + |d_of ξ - d_of ξStar| :=
            abs_sub _ _
        _ = |c_of ξ - c_of ξStar| * |stefanF (x / p.a k)| + |d_of ξ - d_of ξStar| := by
            rw [abs_mul]
        _ ≤ |c_of ξ - c_of ξStar| * 1 + |d_of ξ - d_of ξStar| := by
            gcongr
        _ < ε / 4 + ε / 4 := by linarith
        _ = ε / 2 := by ring
    · cases n with
      | zero =>
        refine ⟨ε / 2, by linarith, fun {_ uD} _ hu_dist x hx ↦ ?_⟩
        rw [dirichletPhaseFormula_zero, dirichletPhaseFormula_zero]
        have hF0 : 0 ≤ stefanF (x / p.a 0) :=
          (stefanF_zero ▸ strictMono_stefanF.monotone (div_nonneg hx (p.a_pos 0).le))
        have hF1 : stefanF (x / p.a 0) ≤ 1 := (stefanF_lt_one _).le
        have h1 : |1 - stefanF (x / p.a 0)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hident : p.u 0 + (uD - p.u 0) * (1 - stefanF (x / p.a 0)) -
            (p.u 0 + (uStar - p.u 0) * (1 - stefanF (x / p.a 0))) =
            (uD - uStar) * (1 - stefanF (x / p.a 0)) := by ring
        rw [hident, abs_mul]
        calc
          |uD - uStar| * |1 - stefanF (x / p.a 0)| ≤ |uD - uStar| * 1 := by gcongr
          _ = |uD - uStar| := mul_one _
          _ < ε / 2 := hu_dist
      | succ m =>
        let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hFpos : stefanF (ξStar last / p.a (m + 1)) ≠ 0 :=
          (stefanF_pos (div_pos (hξStar.2 last) (p.a_pos (m + 1)))).ne'
        let c_of : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun q ↦
          (q.1 - p.u (m + 1)) / stefanF (q.2 last / p.a (m + 1))
        have hc_cont : ContinuousAt c_of (uStar, ξStar) := by
          dsimp only [c_of]
          refine ContinuousAt.div (continuous_fst.continuousAt.sub continuousAt_const)
            (continuousAt_stefanF_prod_coord last (p.a (m + 1)) (uStar, ξStar)) hFpos
        obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hc_cont (ε / 4) (by linarith)
        refine ⟨min (min δ₁ (ε / 4)) (ξStar last / 2),
          lt_min (lt_min hδ₁ (by linarith)) (half_pos (hξStar.2 last)),
          fun {ξ uD} hξ_dist hu_dist x hx ↦ ?_⟩
        rw [dirichletPhaseFormula_succ p ξ uD hk, dirichletPhaseFormula_succ p ξStar uStar hk]
        have hF0 : 0 ≤ stefanF (x / p.a (m + 1)) :=
          (stefanF_zero ▸ strictMono_stefanF.monotone (div_nonneg hx (p.a_pos (m + 1)).le))
        have hF1 : stefanF (x / p.a (m + 1)) ≤ 1 := (stefanF_lt_one _).le
        have hFabs : |stefanF (x / p.a (m + 1))| ≤ 1 := abs_le.mpr ⟨by linarith, hF1⟩
        have hq_dist : dist (uD, ξ) (uStar, ξStar) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
          exact ⟨lt_of_lt_of_le hu_dist ((min_le_left _ _).trans (min_le_left _ _)),
            lt_of_lt_of_le hξ_dist ((min_le_left _ _).trans (min_le_left _ _))⟩
        have hc_err := h1 hq_dist
        rw [Real.dist_eq] at hc_err
        have hξ_last_pos : 0 < ξ last := by
          have hcoord : |ξ last - ξStar last| ≤ dist ξ ξStar := by
            simpa [Real.dist_eq] using dist_le_pi_dist ξ ξStar last
          have hlt := lt_of_le_of_lt hcoord (lt_of_lt_of_le hξ_dist (min_le_right _ _))
          have h1' := (abs_lt.mp hlt).1
          have hpos := hξStar.2 last
          linarith
        have hFξ : stefanF (ξ last / p.a (m + 1)) ≠ 0 :=
          (stefanF_pos (div_pos hξ_last_pos (p.a_pos (m + 1)))).ne'
        have hident :
            p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ last / p.a (m + 1)) *
                (stefanF (x / p.a (m + 1)) - stefanF (ξ last / p.a (m + 1))) -
              (p.u (m + 1) - (uStar - p.u (m + 1)) / stefanF (ξStar last / p.a (m + 1)) *
                (stefanF (x / p.a (m + 1)) - stefanF (ξStar last / p.a (m + 1)))) =
            -(c_of (uD, ξ) - c_of (uStar, ξStar)) * stefanF (x / p.a (m + 1)) +
              (uD - uStar) := by
          dsimp only [c_of]
          field_simp [hFξ, hFpos]; ring
        rw [hident]
        calc
          |-(c_of (uD, ξ) - c_of (uStar, ξStar)) * stefanF (x / p.a (m + 1)) +
              (uD - uStar)|
            ≤ |-(c_of (uD, ξ) - c_of (uStar, ξStar)) * stefanF (x / p.a (m + 1))| +
                |uD - uStar| := abs_add_le _ _
          _ = |c_of (uD, ξ) - c_of (uStar, ξStar)| * |stefanF (x / p.a (m + 1))| +
                |uD - uStar| := by rw [abs_mul, abs_neg]
          _ ≤ |c_of (uD, ξ) - c_of (uStar, ξStar)| * 1 + |uD - uStar| := by gcongr
          _ < ε / 4 + ε / 4 := by
              linarith [lt_of_lt_of_le hu_dist ((min_le_left _ _).trans (min_le_right _ _))]
          _ = ε / 2 := by ring
  choose δ_fn hδ_pos hδ_spec using hphase_close
  let R_bd : ℝ := (∑ j : Fin n, |ξStar j|) + 1
  have hR_eq : R_bd = (∑ j : Fin n, |ξStar j|) + 1 := rfl
  have hphase_cont : ∀ r : ℕ, Continuous (dirichletPhaseFormula p n ξStar uStar r) := by
    intro r
    by_cases hr : r < n
    · have : dirichletPhaseFormula p n ξStar uStar r = fun x ↦
          p.u r + (p.u (r + 1) - p.u r) / (lowerF p ξStar ⟨r, hr⟩ - upperF p ξStar ⟨r, hr⟩) *
            (stefanF (x / p.a r) - upperF p ξStar ⟨r, hr⟩) :=
        funext (dirichletPhaseFormula_lt p ξStar uStar hr)
      rw [this]
      exact continuous_const.add
        (continuous_const.mul ((continuous_stefanF.comp (continuous_id.div_const _)).sub
          continuous_const))
    · cases n with
      | zero =>
        have : dirichletPhaseFormula p 0 ξStar uStar r = fun x ↦
            p.u 0 + (uStar - p.u 0) * (1 - stefanF (x / p.a 0)) :=
          funext (dirichletPhaseFormula_zero p ξStar uStar r)
        rw [this]
        exact continuous_const.add
          (continuous_const.mul (continuous_const.sub
            (continuous_stefanF.comp (continuous_id.div_const _))))
      | succ m =>
        have : dirichletPhaseFormula p (m + 1) ξStar uStar r = fun x ↦
            p.u (m + 1) - (uStar - p.u (m + 1)) /
              stefanF (ξStar ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) *
              (stefanF (x / p.a (m + 1)) -
                stefanF (ξStar ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) :=
          funext (dirichletPhaseFormula_succ p ξStar uStar hr)
        rw [this]
        exact continuous_const.sub
          (continuous_const.mul ((continuous_stefanF.comp (continuous_id.div_const _)).sub
            continuous_const))
  have hphase_uc : ∀ r : Fin (n + 1), ∃ δr > 0, ∀ x ∈ Set.Icc (0 : ℝ) R_bd,
      ∀ y ∈ Set.Icc (0 : ℝ) R_bd, |x - y| < δr →
      |dirichletPhaseFormula p n ξStar uStar r.val x -
        dirichletPhaseFormula p n ξStar uStar r.val y| < ε / 4 := by
    intro r
    have huc : UniformContinuousOn (dirichletPhaseFormula p n ξStar uStar r.val)
        (Set.Icc (0 : ℝ) R_bd) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hphase_cont r.val).continuousOn
    obtain ⟨δr, hδr, hspec⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by linarith)
    exact ⟨δr, hδr, fun x hx y hy hxy ↦ by
      simpa [Real.dist_eq] using hspec x hx y hy (by simpa [Real.dist_eq] using hxy)⟩
  choose δ_ph hδ_ph_pos hδ_ph_spec using hphase_uc
  let δ_ph_min : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ δ_ph
  have hδ_ph_min_pos : 0 < δ_ph_min :=
    (Finset.lt_inf'_iff _).mpr fun r _ ↦ hδ_ph_pos r
  let δ_gap : ℝ :=
    if hn : 0 < n then
      min (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ξStar)
        (Finset.univ.inf' ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
          fun q : Fin n × Fin n ↦ if q.1 = q.2 then 1 else |ξStar q.1 - ξStar q.2| / 4)
    else 1
  have hδ_gap_pos : 0 < δ_gap := by
    dsimp only [δ_gap]
    split_ifs with hn
    · refine lt_min ?_ ?_
      · exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ hξStar.2 j
      · refine (Finset.lt_inf'_iff _).mpr fun q _ ↦ ?_
        split_ifs with hq
        · exact zero_lt_one
        · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hξStar.1.injective.ne hq))) (by norm_num)
    · exact zero_lt_one
  let δ_fn_min : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun k : Fin (n + 1) ↦ δ_fn k.val)
  have hδ_fn_min_pos : 0 < δ_fn_min :=
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k.val
  let δ_all : ℝ := min (min δ_fn_min δ_ph_min) (min δ_gap (1 / 2))
  have hδ_all_pos : 0 < δ_all :=
    lt_min (lt_min hδ_fn_min_pos hδ_ph_min_pos) (lt_min hδ_gap_pos (by norm_num))
  refine ⟨δ_all, hδ_all_pos, fun {ξ uD} hξ_dist hu_dist x hx ↦ ?_⟩
  let k : ℕ := phaseIndex n ξ x
  have hk_le : k ≤ n := phaseIndex_le n ξ x
  have hδ_k : dist ξ ξStar < δ_fn k := by
    have hinf := Finset.inf'_le (fun r : Fin (n + 1) ↦ δ_fn r.val)
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)))
    exact hξ_dist.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans hinf))
  have hu_k : |uD - uStar| < δ_fn k := by
    have hinf := Finset.inf'_le (fun r : Fin (n + 1) ↦ δ_fn r.val)
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)))
    exact hu_dist.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans hinf))
  have h1 := hδ_spec k hδ_k hu_k x hx
  rw [selfSimilarTemp_def]
  change |dirichletPhaseFormula p n ξ uD k x - selfSimilarTemp p n ξStar uStar x| < ε
  by_cases hk_eq : k = phaseIndex n ξStar x
  · have h2 : selfSimilarTemp p n ξStar uStar x = dirichletPhaseFormula p n ξStar uStar k x := by
      rw [selfSimilarTemp_def, hk_eq]
    rw [h2]
    linarith
  · have hex_j : ∃ j : Fin n, |x - ξStar j| < δ_all := by
      by_contra hno
      push Not at hno
      have hsame : k = phaseIndex n ξStar x := by
        simp only [k, phaseIndex_def]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj_coord : |ξ j - ξStar j| < δ_all := by
          have h1' : |ξ j - ξStar j| ≤ dist ξ ξStar := by
            simpa [Real.dist_eq] using dist_le_pi_dist ξ ξStar j
          exact h1'.trans_lt hξ_dist
        have hgap := hno j
        rcases abs_lt.mp hj_coord with ⟨hlo_c, hhi_c⟩
        rcases le_or_gt (ξStar j) x with hge | hlt
        · rw [abs_of_nonneg (by linarith)] at hgap
          exact iff_of_false (by linarith) (not_lt.mpr hge)
        · rw [abs_of_neg (by linarith)] at hgap
          exact iff_of_true (by linarith) hlt
      exact hk_eq hsame
    obtain ⟨j, hj_close⟩ := hex_j
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hj_le_R : ξStar j ≤ R_bd := by
      have h1' : ξStar j ≤ |ξStar j| := le_abs_self _
      have h2' : |ξStar j| ≤ ∑ l : Fin n, |ξStar l| :=
        Finset.single_le_sum (f := fun l : Fin n ↦ |ξStar l|) (fun l _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
      linarith [hR_eq]
    have hx_le_R : x ≤ R_bd := by
      have h0' : ξStar j ≤ ∑ l : Fin n, |ξStar l| :=
        (le_abs_self _).trans
          (Finset.single_le_sum (f := fun l : Fin n ↦ |ξStar l|) (fun l _ ↦ abs_nonneg _)
            (Finset.mem_univ j))
      have h1' := (abs_lt.mp hj_close).2
      have h2' : δ_all ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hR_eq]
    have hj_in : ξStar j ∈ Set.Icc (0 : ℝ) R_bd := ⟨(hξStar.2 j).le, hj_le_R⟩
    have hx_in : x ∈ Set.Icc (0 : ℝ) R_bd := ⟨hx, hx_le_R⟩
    have hother_side : ∀ l : Fin n, l ≠ j →
        ((x < ξ l ↔ l < j) ∧ (x < ξStar l ↔ l < j)) := by
      intro l hlj
      have hgap_inf := Finset.inf'_le
        (fun q : Fin n × Fin n ↦ if q.1 = q.2 then 1 else |ξStar q.1 - ξStar q.2| / 4)
        (Finset.mem_univ (l, j))
      simp only [hlj, ↓reduceIte] at hgap_inf
      have hδ_le_gap : δ_all ≤ |ξStar l - ξStar j| / 4 := by
        have h1' : δ_all ≤ δ_gap := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [δ_gap] at h1'
        rw [dite_eq_left hn_pos] at h1'
        exact h1'.trans ((min_le_right _ _).trans hgap_inf)
      have hl_coord : |ξ l - ξStar l| < δ_all := by
        have h1' : |ξ l - ξStar l| ≤ dist ξ ξStar := by
          simpa [Real.dist_eq] using dist_le_pi_dist ξ ξStar l
        exact h1'.trans_lt hξ_dist
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · have hgt_val : ξStar j < ξStar l := hξStar.1 hlt
        have habs : |ξStar l - ξStar j| = ξStar l - ξStar j := abs_of_pos (sub_pos.mpr hgt_val)
        rw [habs] at hδ_le_gap
        have h1' := (abs_lt.mp hj_close).2
        have h2' := (abs_lt.mp hl_coord).1
        exact ⟨iff_of_true (by linarith) hlt, iff_of_true (by linarith) hlt⟩
      · have hlt_val : ξStar l < ξStar j := hξStar.1 hgt
        have habs : |ξStar l - ξStar j| = ξStar j - ξStar l :=
          (abs_of_neg (sub_neg.mpr hlt_val)).trans (neg_sub _ _)
        rw [habs] at hδ_le_gap
        have h1' := (abs_lt.mp hj_close).1
        have h2' := (abs_lt.mp hl_coord).2
        exact ⟨iff_of_false (by linarith) (not_lt.mpr hgt.le),
          iff_of_false (by linarith) (not_lt.mpr hgt.le)⟩
    have hk_cases : k = j.val ∨ k = j.val + 1 := by
      by_cases hxj : x < ξ j
      · right
        have hsub : (Finset.univ.filter fun l : Fin n ↦ x < ξ l) =
            Finset.univ.filter fun l : Fin n ↦ l.val < j.val + 1 := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlj : l = j
          · subst hlj; exact iff_of_true hxj (Nat.lt_succ_self _)
          · exact (hother_side l hlj).1.trans
              ⟨fun h ↦ Nat.lt_succ_of_lt h, fun h ↦ by
                have : l.val ≠ j.val := fun hv ↦ hlj (Fin.ext hv)
                exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) this⟩
        simp only [k, phaseIndex_def, hsub]
        have hbij : (Finset.univ.filter fun l : Fin n ↦ l.val < j.val + 1).card =
            (Finset.range (j.val + 1)).card := by
          refine Finset.card_bij (fun l _ ↦ l.val) (fun l hl ↦ ?_)
            (fun l₁ _ l₂ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
          · simpa using (Finset.mem_filter.mp hl).2
          · have hr' : r < j.val + 1 := Finset.mem_range.mp hr
            exact ⟨⟨r, hr'.trans_le j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      · left
        have hsub : (Finset.univ.filter fun l : Fin n ↦ x < ξ l) =
            Finset.univ.filter fun l : Fin n ↦ l.val < j.val := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlj : l = j
          · subst hlj; exact iff_of_false hxj (lt_irrefl _)
          · exact (hother_side l hlj).1
        simp only [k, phaseIndex_def, hsub]
        have hbij : (Finset.univ.filter fun l : Fin n ↦ l.val < j.val).card =
            (Finset.range j.val).card := by
          refine Finset.card_bij (fun l _ ↦ l.val) (fun l hl ↦ ?_)
            (fun l₁ _ l₂ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
          · simpa using (Finset.mem_filter.mp hl).2
          · have hr' : r < j.val := Finset.mem_range.mp hr
            exact ⟨⟨r, hr'.trans j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hr'⟩, rfl⟩
        rw [hbij, Finset.card_range]
    let kStar : ℕ := phaseIndex n ξStar x
    have hkStar_le : kStar ≤ n := phaseIndex_le n ξStar x
    have hkStar_cases : kStar = j.val ∨ kStar = j.val + 1 := by
      by_cases hxj : x < ξStar j
      · right
        have hsub : (Finset.univ.filter fun l : Fin n ↦ x < ξStar l) =
            Finset.univ.filter fun l : Fin n ↦ l.val < j.val + 1 := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlj : l = j
          · subst hlj; exact iff_of_true hxj (Nat.lt_succ_self _)
          · exact (hother_side l hlj).2.trans
              ⟨fun h ↦ Nat.lt_succ_of_lt h, fun h ↦ by
                have : l.val ≠ j.val := fun hv ↦ hlj (Fin.ext hv)
                exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) this⟩
        simp only [kStar, phaseIndex_def, hsub]
        have hbij : (Finset.univ.filter fun l : Fin n ↦ l.val < j.val + 1).card =
            (Finset.range (j.val + 1)).card := by
          refine Finset.card_bij (fun l _ ↦ l.val) (fun l hl ↦ ?_)
            (fun l₁ _ l₂ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
          · simpa using (Finset.mem_filter.mp hl).2
          · have hr' : r < j.val + 1 := Finset.mem_range.mp hr
            exact ⟨⟨r, hr'.trans_le j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      · left
        have hsub : (Finset.univ.filter fun l : Fin n ↦ x < ξStar l) =
            Finset.univ.filter fun l : Fin n ↦ l.val < j.val := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlj : l = j
          · subst hlj; exact iff_of_false hxj (lt_irrefl _)
          · exact (hother_side l hlj).2
        simp only [kStar, phaseIndex_def, hsub]
        have hbij : (Finset.univ.filter fun l : Fin n ↦ l.val < j.val).card =
            (Finset.range j.val).card := by
          refine Finset.card_bij (fun l _ ↦ l.val) (fun l hl ↦ ?_)
            (fun l₁ _ l₂ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
          · simpa using (Finset.mem_filter.mp hl).2
          · have hr' : r < j.val := Finset.mem_range.mp hr
            exact ⟨⟨r, hr'.trans j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hr'⟩, rfl⟩
        rw [hbij, Finset.card_range]
    have hval_at_j : ∀ r : ℕ, r = j.val ∨ r = j.val + 1 →
        dirichletPhaseFormula p n ξStar uStar r (ξStar j) = p.u (j.val + 1) := by
      rintro r (rfl | rfl)
      · rw [← selfSimilarTemp_eq_phase p hξStar.1 uStar j.isLt le_rfl fun h0 ↦
          hξStar.1 (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 Nat.one_pos))]
        exact selfSimilarTemp_at_transition p hξStar.1 uStar j
      · by_cases hj1 : j.val + 1 < n
        · rw [dirichletPhaseFormula_lt p ξStar uStar hj1, upperF_succ, lowerF_eq,
            sub_self, mul_zero, add_zero]
        · rcases Nat.exists_eq_succ_of_ne_zero hn_pos.ne' with ⟨m, rfl⟩
          have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.le_of_succ_le_succ (Nat.le_of_not_lt hj1))
              j.isLt)
          subst hjm
          rw [dirichletPhaseFormula_succ p ξStar uStar hj1, sub_self, mul_zero, sub_zero]
    have hδ_ph_k : |x - ξStar j| < δ_ph ⟨k, Nat.lt_succ_of_le hk_le⟩ := by
      have hinf := Finset.inf'_le δ_ph
        (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)))
      exact hj_close.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans hinf))
    have hδ_ph_kStar : |x - ξStar j| < δ_ph ⟨kStar, Nat.lt_succ_of_le hkStar_le⟩ := by
      have hinf := Finset.inf'_le δ_ph
        (Finset.mem_univ (⟨kStar, Nat.lt_succ_of_le hkStar_le⟩ : Fin (n + 1)))
      exact hj_close.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans hinf))
    have herr_k := hδ_ph_spec ⟨k, Nat.lt_succ_of_le hk_le⟩ x hx_in (ξStar j) hj_in hδ_ph_k
    have herr_kStar := hδ_ph_spec ⟨kStar, Nat.lt_succ_of_le hkStar_le⟩ (ξStar j) hj_in x hx_in
      (by rwa [abs_sub_comm])
    rw [selfSimilarTemp_def]
    change |dirichletPhaseFormula p n ξ uD k x - dirichletPhaseFormula p n ξStar uStar kStar x| < ε
    have hmid : dirichletPhaseFormula p n ξStar uStar k (ξStar j) =
        dirichletPhaseFormula p n ξStar uStar kStar (ξStar j) := by
      rw [hval_at_j k hk_cases, hval_at_j kStar hkStar_cases]
    have hrew : dirichletPhaseFormula p n ξ uD k x - dirichletPhaseFormula p n ξStar uStar kStar x =
        (dirichletPhaseFormula p n ξ uD k x - dirichletPhaseFormula p n ξStar uStar k x) +
        ((dirichletPhaseFormula p n ξStar uStar k x -
            dirichletPhaseFormula p n ξStar uStar k (ξStar j)) +
          (dirichletPhaseFormula p n ξStar uStar kStar (ξStar j) -
            dirichletPhaseFormula p n ξStar uStar kStar x)) := by
      rw [hmid]; ring
    have htri1 := abs_add_le
      (dirichletPhaseFormula p n ξ uD k x - dirichletPhaseFormula p n ξStar uStar k x)
      ((dirichletPhaseFormula p n ξStar uStar k x -
          dirichletPhaseFormula p n ξStar uStar k (ξStar j)) +
        (dirichletPhaseFormula p n ξStar uStar kStar (ξStar j) -
          dirichletPhaseFormula p n ξStar uStar kStar x))
    have htri2 := abs_add_le
      (dirichletPhaseFormula p n ξStar uStar k x -
        dirichletPhaseFormula p n ξStar uStar k (ξStar j))
      (dirichletPhaseFormula p n ξStar uStar kStar (ξStar j) -
        dirichletPhaseFormula p n ξStar uStar kStar x)
    rw [hrew]
    linarith

/-- Right-boundary uniform closeness (`Proposition 1.3` step): as
`(ξ, uD) → (Fin.snoc ξ₀ 0, u_{m+1})` with `ξ ∈ stefanCone (m + 1)` and `p.u (m + 1) < uD`,
`selfSimilarTemp p (m + 1) ξ uD` converges uniformly on `[0, +∞)` to
`selfSimilarTemp p m ξ₀ (p.u (m + 1))`. -/
private lemma uniform_close_selfSimilarTemp_boundary (p : StefanParams) (m : ℕ)
    {ξ₀ : Fin m → ℝ} (hξ₀ : ξ₀ ∈ stefanCone m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ξ : Fin (m + 1) → ℝ} {uD : ℝ},
      ξ ∈ stefanCone (m + 1) → p.u (m + 1) < uD →
      dist ξ (Fin.snoc ξ₀ 0) < δ → uD - p.u (m + 1) < δ →
      ∀ x : ℝ, 0 ≤ x →
        |selfSimilarTemp p (m + 1) ξ uD x -
          selfSimilarTemp p m ξ₀ (p.u (m + 1)) x| < ε := by
  obtain ⟨δ₁, hδ₁, h1⟩ :=
    uniform_close_selfSimilarTemp_interior p m hξ₀ (p.u (m + 1)) (by linarith : 0 < ε / 2)
  have hcont0 : ContinuousAt (selfSimilarTemp p m ξ₀ (p.u (m + 1))) 0 :=
    (continuous_selfSimilarTemp p hξ₀.1 (p.u (m + 1))).continuousAt
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 2) (by linarith)
  let ξStar : Fin (m + 1) → ℝ := Fin.snoc ξ₀ 0
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hupper_pos : 0 < upperF p ξStar last := by
    cases m with
    | zero =>
      have : last = ⟨0, Nat.succ_pos 0⟩ := rfl
      rw [this, upperF_zero]; exact zero_lt_one
    | succ r =>
      rw [upperF_succ]
      have hval : ξStar ⟨r, by omega⟩ = ξ₀ ⟨r, Nat.lt_succ_self r⟩ := by
        dsimp only [ξStar]; rw [← Fin.castSucc_mk, Fin.snoc_castSucc]
      rw [hval]
      exact stefanF_pos (div_pos (hξ₀.2 _) (p.a_pos (r + 1)))
  have hden_ne : stefanF (ξStar last / p.a m) - upperF p ξStar last ≠ 0 := by
    have h0 : ξStar last = 0 := by
      dsimp only [ξStar, last]; exact Fin.snoc_last _ _
    rw [h0, zero_div, stefanF_zero]
    linarith
  let c_of : (Fin (m + 1) → ℝ) → ℝ := fun η ↦
    (p.u (m + 1) - p.u m) / (stefanF (η last / p.a m) - upperF p η last)
  have hc_cont : ContinuousAt c_of ξStar := by
    dsimp only [c_of]
    refine ContinuousAt.div continuousAt_const ?_ hden_ne
    cases m with
    | zero =>
      have : (fun η : Fin 1 → ℝ ↦ stefanF (η last / p.a 0) - upperF p η last) =
          fun η ↦ stefanF (η last / p.a 0) - 1 := by
        ext η; have : last = ⟨0, Nat.succ_pos 0⟩ := rfl; rw [this, upperF_zero]
      rw [this]
      exact (continuousAt_stefanF_coord last (p.a 0) ξStar).sub continuousAt_const
    | succ r =>
      have : (fun η : Fin (r + 2) → ℝ ↦ stefanF (η last / p.a (r + 1)) - upperF p η last) =
          fun η ↦ stefanF (η last / p.a (r + 1)) -
            stefanF (η ⟨r, by omega⟩ / p.a (r + 1)) := by
        ext η; rw [upperF_succ]
      rw [this]
      exact (continuousAt_stefanF_coord last (p.a (r + 1)) ξStar).sub
        (continuousAt_stefanF_coord ⟨r, by omega⟩ (p.a (r + 1)) ξStar)
  let d_of : (Fin (m + 1) → ℝ) → ℝ := fun η ↦ c_of η * upperF p η last
  have hd_cont : ContinuousAt d_of ξStar := by
    dsimp only [d_of]
    refine hc_cont.mul ?_
    cases m with
    | zero =>
      have : (fun η : Fin 1 → ℝ ↦ upperF p η last) = fun _ ↦ 1 := by
        ext η; have : last = ⟨0, Nat.succ_pos 0⟩ := rfl; rw [this, upperF_zero]
      rw [this]; exact continuousAt_const
    | succ r =>
      have : (fun η : Fin (r + 2) → ℝ ↦ upperF p η last) =
          fun η ↦ stefanF (η ⟨r, by omega⟩ / p.a (r + 1)) := by
        ext η; rw [upperF_succ]
      rw [this]
      exact continuousAt_stefanF_coord ⟨r, by omega⟩ (p.a (r + 1)) ξStar
  obtain ⟨δ₃a, hδ₃a, h3a⟩ := Metric.continuousAt_iff.mp hc_cont (ε / 8) (by linarith)
  obtain ⟨δ₃b, hδ₃b, h3b⟩ := Metric.continuousAt_iff.mp hd_cont (ε / 8) (by linarith)
  let c_init : (Fin m → ℝ) → ℝ := fun η ↦
    if hm : 0 < m then
      (p.u (m + 1) - p.u m) /
        stefanF (η ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ / p.a m)
    else p.u 1 - p.u 0
  have hc_init_cont : ContinuousAt c_init ξ₀ := by
    dsimp only [c_init]
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte]
      refine ContinuousAt.div continuousAt_const
        (continuousAt_stefanF_coord ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (p.a m) ξ₀) ?_
      exact (stefanF_pos (div_pos (hξ₀.2 _) (p.a_pos m))).ne'
    · simp only [hm, ↓reduceDIte]
      exact continuousAt_const
  obtain ⟨δ₄, hδ₄, h4⟩ := Metric.continuousAt_iff.mp hc_init_cont (ε / 4) (by linarith)
  refine ⟨min (min (min δ₁ δ₂) (min δ₃a δ₃b)) (min δ₄ (ε / 2)),
    lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃a hδ₃b)) (lt_min hδ₄ (by linarith)),
    fun {ξ uD} hξ huD hξ_dist hu_dist x hx ↦ ?_⟩
  by_cases hx_lt : x < ξ last
  · have hidx : phaseIndex (m + 1) ξ x = m + 1 := by
      refine phaseIndex_eq_n_of_lt fun j ↦ ?_
      have hle : ξ last ≤ ξ j :=
        hξ.1.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.isLt))
      exact hx_lt.trans_le hle
    rw [selfSimilarTemp_def, hidx, dirichletPhaseFormula_succ p ξ uD (lt_irrefl _)]
    have hF0 : 0 ≤ stefanF (x / p.a (m + 1)) :=
      stefanF_zero ▸ strictMono_stefanF.monotone (div_nonneg hx (p.a_pos (m + 1)).le)
    have hFlast : 0 < stefanF (ξ last / p.a (m + 1)) :=
      stefanF_pos (div_pos (hξ.2 last) (p.a_pos (m + 1)))
    have hFle : stefanF (x / p.a (m + 1)) ≤ stefanF (ξ last / p.a (m + 1)) :=
      strictMono_stefanF.monotone (div_le_div_of_nonneg_right hx_lt.le (p.a_pos (m + 1)).le)
    have hratio_nonneg : 0 ≤ 1 - stefanF (x / p.a (m + 1)) /
        stefanF (ξ last / p.a (m + 1)) := by
      rw [sub_nonneg, div_le_one hFlast]; exact hFle
    have hratio_le_one : 1 - stefanF (x / p.a (m + 1)) /
        stefanF (ξ last / p.a (m + 1)) ≤ 1 := by
      linarith [div_nonneg hF0 hFlast.le]
    have hdiff_left : |p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ last / p.a (m + 1)) *
        (stefanF (x / p.a (m + 1)) - stefanF (ξ last / p.a (m + 1))) - p.u (m + 1)| < ε / 2 := by
      have hid : p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ last / p.a (m + 1)) *
          (stefanF (x / p.a (m + 1)) - stefanF (ξ last / p.a (m + 1))) - p.u (m + 1) =
          (uD - p.u (m + 1)) * (1 - stefanF (x / p.a (m + 1)) /
            stefanF (ξ last / p.a (m + 1))) := by
        field_simp [hFlast.ne']; ring
      rw [hid, abs_of_nonneg (mul_nonneg (sub_pos.mpr huD).le hratio_nonneg)]
      have h1' : (uD - p.u (m + 1)) * (1 - stefanF (x / p.a (m + 1)) /
          stefanF (ξ last / p.a (m + 1))) ≤ (uD - p.u (m + 1)) * 1 :=
        mul_le_mul_of_nonneg_left hratio_le_one (sub_pos.mpr huD).le
      linarith [lt_of_lt_of_le hu_dist ((min_le_right _ _).trans (min_le_right _ _))]
    have hx_lt_δ₂ : dist x 0 < δ₂ := by
      have hlast_coord : |ξ last - ξStar last| ≤ dist ξ ξStar := by
        simpa [Real.dist_eq] using dist_le_pi_dist ξ ξStar last
      have h0 : ξStar last = 0 := by dsimp only [ξStar, last]; exact Fin.snoc_last _ _
      rw [h0, sub_zero, abs_of_pos (hξ.2 last)] at hlast_coord
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]
      linarith [lt_of_lt_of_le hξ_dist
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))]
    have hdiff_right := h2 hx_lt_δ₂
    rw [selfSimilarTemp_zero p hξ₀ (p.u (m + 1)), Real.dist_eq] at hdiff_right
    calc
      |p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ last / p.a (m + 1)) *
          (stefanF (x / p.a (m + 1)) - stefanF (ξ last / p.a (m + 1))) -
        selfSimilarTemp p m ξ₀ (p.u (m + 1)) x|
        ≤ |p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ last / p.a (m + 1)) *
            (stefanF (x / p.a (m + 1)) - stefanF (ξ last / p.a (m + 1))) - p.u (m + 1)| +
          |p.u (m + 1) - selfSimilarTemp p m ξ₀ (p.u (m + 1)) x| := by
          have : p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ last / p.a (m + 1)) *
              (stefanF (x / p.a (m + 1)) - stefanF (ξ last / p.a (m + 1))) -
              selfSimilarTemp p m ξ₀ (p.u (m + 1)) x =
              (p.u (m + 1) - (uD - p.u (m + 1)) / stefanF (ξ last / p.a (m + 1)) *
                (stefanF (x / p.a (m + 1)) - stefanF (ξ last / p.a (m + 1))) - p.u (m + 1)) +
              (p.u (m + 1) - selfSimilarTemp p m ξ₀ (p.u (m + 1)) x) := by ring
          rw [this]; exact abs_add_le _ _
      _ < ε / 2 + ε / 2 := by
          rw [abs_sub_comm (p.u (m + 1))]; linarith
      _ = ε := by ring
  · push Not at hx_lt
    have hidx_eq : phaseIndex (m + 1) ξ x = phaseIndex m (Fin.init ξ) x := by
      simp only [phaseIndex_def]
      refine Finset.card_bij
        (fun (j : Fin (m + 1)) (hj : j ∈ Finset.univ.filter (fun l ↦ x < ξ l)) ↦
          (⟨j.val, by
            have hlt_x : x < ξ j := (Finset.mem_filter.mp hj).2
            by_contra hge
            have hjeq : j = last := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hge) j.isLt)
            rw [hjeq] at hlt_x
            linarith⟩ : Fin m))
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun (j₁ : Fin (m + 1)) _ (j₂ : Fin (m + 1)) _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ⟨i.castSucc,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    have hk_le : phaseIndex m (Fin.init ξ) x ≤ m := phaseIndex_le m (Fin.init ξ) x
    have hinit_dist_le : dist (Fin.init ξ) ξ₀ ≤ dist ξ ξStar := by
      rw [dist_pi_le_iff (dist_nonneg)]
      intro i
      have : ξ₀ i = ξStar i.castSucc := by dsimp only [ξStar]; rw [Fin.snoc_castSucc]
      rw [this]; simpa [Real.dist_eq, Fin.init] using dist_le_pi_dist ξ ξStar i.castSucc
    have hinit_dist : dist (Fin.init ξ) ξ₀ < δ₁ :=
      hinit_dist_le.trans_lt (hξ_dist.trans_le
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hzero_u : |p.u (m + 1) - p.u (m + 1)| < δ₁ := by
      rw [sub_self, abs_zero]; exact hδ₁
    have hinit_close := h1 hinit_dist hzero_u x hx
    by_cases hk_lt : phaseIndex m (Fin.init ξ) x < m
    · have hk_lt' : phaseIndex m (Fin.init ξ) x < m + 1 := Nat.lt_succ_of_lt hk_lt
      have heq_init : selfSimilarTemp p (m + 1) ξ uD x =
          selfSimilarTemp p m (Fin.init ξ) (p.u (m + 1)) x := by
        rw [selfSimilarTemp_def, selfSimilarTemp_def, hidx_eq,
          dirichletPhaseFormula_lt p ξ uD hk_lt', dirichletPhaseFormula_lt p (Fin.init ξ) _ hk_lt]
        generalize phaseIndex m (Fin.init ξ) x = k at hk_lt hk_lt' ⊢
        have hup_eq : upperF p ξ ⟨k, hk_lt'⟩ = upperF p (Fin.init ξ) ⟨k, hk_lt⟩ := by
          cases k with
          | zero =>
            rw [upperF_zero, upperF_zero]
          | succ r =>
            rw [upperF_succ, upperF_succ]; rfl
        rw [lowerF_eq, lowerF_eq, hup_eq]; rfl
      rw [heq_init]
      linarith
    · have hk_eq : phaseIndex m (Fin.init ξ) x = m := Nat.le_antisymm hk_le (Nat.not_lt.mp hk_lt)
      have hleft_val : selfSimilarTemp p (m + 1) ξ uD x =
          p.u m + c_of ξ * stefanF (x / p.a m) - d_of ξ := by
        rw [selfSimilarTemp_def, hidx_eq, hk_eq,
          dirichletPhaseFormula_lt p ξ uD (Nat.lt_succ_self m)]
        dsimp only [c_of, d_of, last]
        rw [lowerF_eq]
        ring
      have hmid_val : dirichletPhaseFormula p m ξ₀ (p.u (m + 1)) m x =
          p.u m + c_of ξStar * stefanF (x / p.a m) - d_of ξStar := by
        have h0 : ξStar last = 0 := by dsimp only [ξStar, last]; exact Fin.snoc_last _ _
        cases m with
        | zero =>
          rw [dirichletPhaseFormula_zero]
          dsimp only [c_of, d_of, last]
          have hup : upperF p ξStar ⟨0, Nat.succ_pos 0⟩ = 1 := upperF_zero _ _ _
          rw [h0, zero_div, stefanF_zero, hup]
          ring
        | succ r =>
          rw [dirichletPhaseFormula_succ p ξ₀ (p.u (r + 2)) (lt_irrefl _)]
          dsimp only [c_of, d_of, last]
          have hup : upperF p ξStar ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ =
              stefanF (ξStar ⟨r, by omega⟩ / p.a (r + 1)) :=
            upperF_succ _ _ _
          have hval : ξStar ⟨r, by omega⟩ = ξ₀ ⟨r, Nat.lt_succ_self r⟩ := by
            dsimp only [ξStar]; rw [← Fin.castSucc_mk, Fin.snoc_castSucc]
          rw [h0, zero_div, stefanF_zero, hup, hval]
          ring
      have hF0 : 0 ≤ stefanF (x / p.a m) :=
        stefanF_zero ▸ strictMono_stefanF.monotone (div_nonneg hx (p.a_pos m).le)
      have hF1 : stefanF (x / p.a m) ≤ 1 := (stefanF_lt_one _).le
      have hFabs : |stefanF (x / p.a m)| ≤ 1 := abs_le.mpr ⟨by linarith, hF1⟩
      have hc_err := h3a (hξ_dist.trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hd_err := h3b (hξ_dist.trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      rw [Real.dist_eq] at hc_err hd_err
      have hdiff1 : |selfSimilarTemp p (m + 1) ξ uD x -
          dirichletPhaseFormula p m ξ₀ (p.u (m + 1)) m x| < ε / 4 := by
        rw [hleft_val, hmid_val]
        have hid : p.u m + c_of ξ * stefanF (x / p.a m) - d_of ξ -
            (p.u m + c_of ξStar * stefanF (x / p.a m) - d_of ξStar) =
            (c_of ξ - c_of ξStar) * stefanF (x / p.a m) - (d_of ξ - d_of ξStar) := by ring
        rw [hid]
        calc
          |(c_of ξ - c_of ξStar) * stefanF (x / p.a m) - (d_of ξ - d_of ξStar)|
            ≤ |(c_of ξ - c_of ξStar) * stefanF (x / p.a m)| + |d_of ξ - d_of ξStar| :=
              abs_sub _ _
          _ = |c_of ξ - c_of ξStar| * |stefanF (x / p.a m)| + |d_of ξ - d_of ξStar| := by
              rw [abs_mul]
          _ ≤ |c_of ξ - c_of ξStar| * 1 + |d_of ξ - d_of ξStar| := by gcongr
          _ < ε / 8 + ε / 8 := by linarith
          _ = ε / 4 := by ring
      have hc4 := h4 (hinit_dist_le.trans_lt (hξ_dist.trans_le
        ((min_le_right _ _).trans (min_le_left _ _))))
      rw [Real.dist_eq] at hc4
      have hdiff2 : |dirichletPhaseFormula p m ξ₀ (p.u (m + 1)) m x -
          selfSimilarTemp p m (Fin.init ξ) (p.u (m + 1)) x| < ε / 4 := by
        rw [selfSimilarTemp_def, hk_eq]
        cases m with
        | zero =>
          rw [dirichletPhaseFormula_zero, dirichletPhaseFormula_zero, sub_self, abs_zero]
          linarith
        | succ r =>
          rw [dirichletPhaseFormula_succ p ξ₀ _ (lt_irrefl _),
            dirichletPhaseFormula_succ p (Fin.init ξ) _ (lt_irrefl _)]
          have hF_init : 0 < stefanF ((Fin.init ξ) ⟨r, Nat.lt_succ_self r⟩ / p.a (r + 1)) :=
            stefanF_pos (div_pos (hξ.2 _) (p.a_pos (r + 1)))
          have hF_0 : 0 < stefanF (ξ₀ ⟨r, Nat.lt_succ_self r⟩ / p.a (r + 1)) :=
            stefanF_pos (div_pos (hξ₀.2 _) (p.a_pos (r + 1)))
          have hid :
              p.u (r + 1) - (p.u (r + 2) - p.u (r + 1)) /
                stefanF (ξ₀ ⟨r, Nat.lt_succ_self r⟩ / p.a (r + 1)) *
                (stefanF (x / p.a (r + 1)) -
                  stefanF (ξ₀ ⟨r, Nat.lt_succ_self r⟩ / p.a (r + 1))) -
              (p.u (r + 1) - (p.u (r + 2) - p.u (r + 1)) /
                stefanF ((Fin.init ξ) ⟨r, Nat.lt_succ_self r⟩ / p.a (r + 1)) *
                (stefanF (x / p.a (r + 1)) -
                  stefanF ((Fin.init ξ) ⟨r, Nat.lt_succ_self r⟩ / p.a (r + 1)))) =
              -(c_init ξ₀ - c_init (Fin.init ξ)) * stefanF (x / p.a (r + 1)) := by
            dsimp only [c_init]
            simp only [Nat.succ_pos r, ↓reduceDIte, Nat.add_sub_cancel]
            field_simp [hF_0.ne', hF_init.ne']; ring
          rw [hid, abs_mul, abs_neg, abs_sub_comm (c_init ξ₀)]
          calc
            |c_init (Fin.init ξ) - c_init ξ₀| * |stefanF (x / p.a (r + 1))|
              ≤ |c_init (Fin.init ξ) - c_init ξ₀| * 1 := by gcongr
            _ < ε / 4 := by linarith
      have hrew : selfSimilarTemp p (m + 1) ξ uD x - selfSimilarTemp p m ξ₀ (p.u (m + 1)) x =
          (selfSimilarTemp p (m + 1) ξ uD x -
            dirichletPhaseFormula p m ξ₀ (p.u (m + 1)) m x) +
          ((dirichletPhaseFormula p m ξ₀ (p.u (m + 1)) m x -
              selfSimilarTemp p m (Fin.init ξ) (p.u (m + 1)) x) +
            (selfSimilarTemp p m (Fin.init ξ) (p.u (m + 1)) x -
              selfSimilarTemp p m ξ₀ (p.u (m + 1)) x)) := by ring
      have htri1 := abs_add_le
        (selfSimilarTemp p (m + 1) ξ uD x - dirichletPhaseFormula p m ξ₀ (p.u (m + 1)) m x)
        ((dirichletPhaseFormula p m ξ₀ (p.u (m + 1)) m x -
            selfSimilarTemp p m (Fin.init ξ) (p.u (m + 1)) x) +
          (selfSimilarTemp p m (Fin.init ξ) (p.u (m + 1)) x -
            selfSimilarTemp p m ξ₀ (p.u (m + 1)) x))
      have htri2 := abs_add_le
        (dirichletPhaseFormula p m ξ₀ (p.u (m + 1)) m x -
          selfSimilarTemp p m (Fin.init ξ) (p.u (m + 1)) x)
        (selfSimilarTemp p m (Fin.init ξ) (p.u (m + 1)) x -
          selfSimilarTemp p m ξ₀ (p.u (m + 1)) x)
      rw [hrew]
      linarith

/-- `Proposition 1.3`: the self-similar Dirichlet solution `dirichletSolution p uD`
depends continuously in the uniform norm on `[0, +∞)` on the boundary data `uD ∈ (p.u 0, +∞)`. -/
theorem dirichletSolution_uniform_continuous (p : StefanParams) {u₀ : ℝ} (hu₀ : p.u 0 < u₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {uD : ℝ}, p.u 0 < uD → |uD - u₀| < δ →
      ∀ x : ℝ, 0 ≤ x → |dirichletSolution p uD x - dirichletSolution p u₀ x| < ε := by
  let n : ℕ := p.dirichletType u₀
  have hlo : p.u n < u₀ := p.u_dirichletType_lt hu₀
  have hhi : u₀ ≤ p.u (n + 1) := p.le_u_dirichletType_succ u₀
  have hξ₀ : dirichletMinimizer p n u₀ ∈ stefanCone n :=
    dirichletMinimizer_mem_stefanCone p n u₀
  obtain ⟨δ_int, hδ_int, hint⟩ :=
    uniform_close_selfSimilarTemp_interior p n hξ₀ u₀ hε
  have hcont_left : ContinuousWithinAt (dirichletMinimizer p n)
      (Set.Ioc (p.u n) (p.u (n + 1))) u₀ :=
    continuousOn_dirichletMinimizer p n u₀ ⟨hlo, hhi⟩
  obtain ⟨δ_m_left, hδ_m_left, hm_left⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hcont_left δ_int hδ_int
  rcases hhi.lt_or_eq with hlt | hu₀_eq
  · refine ⟨min (min (u₀ - p.u n) (p.u (n + 1) - u₀)) (min δ_m_left δ_int),
      lt_min (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hlt)) (lt_min hδ_m_left hδ_int),
      fun {uD} _ hu_dist x hx ↦ ?_⟩
    rcases abs_lt.mp hu_dist with ⟨hlo_d, hhi_d⟩
    have huD_lo : p.u n < uD := by
      have h1' : min (min (u₀ - p.u n) (p.u (n + 1) - u₀)) (min δ_m_left δ_int) ≤ u₀ - p.u n :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have huD_hi : uD ≤ p.u (n + 1) := by
      have h1' : min (min (u₀ - p.u n) (p.u (n + 1) - u₀)) (min δ_m_left δ_int) ≤
          p.u (n + 1) - u₀ :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have htype : p.dirichletType uD = n := p.dirichletType_eq_of_mem huD_lo huD_hi
    rw [dirichletSolution_def, dirichletSolution_def, htype]
    have hξ_dist : dist (dirichletMinimizer p n uD) (dirichletMinimizer p n u₀) < δ_int :=
      hm_left ⟨huD_lo, huD_hi⟩ (by simpa [Real.dist_eq] using
        (hu_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    exact hint hξ_dist (hu_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))) x hx
  · have hξ₀' : dirichletMinimizer p n (p.u (n + 1)) ∈ stefanCone n := hu₀_eq ▸ hξ₀
    obtain ⟨δ_bnd, hδ_bnd, hbnd⟩ :=
      uniform_close_selfSimilarTemp_boundary p n hξ₀' hε
    have hcont_right := tendsto_dirichletMinimizer_right_u p n
    obtain ⟨δ_m_right, hδ_m_right, hm_right⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hcont_right δ_bnd hδ_bnd
    let δ_all : ℝ := min (min (p.u (n + 1) - p.u n) (p.u (n + 2) - p.u (n + 1)))
      (min (min δ_m_left δ_int) (min δ_m_right δ_bnd))
    have hδ_all : 0 < δ_all :=
      lt_min (lt_min (p.u_sub_pos n) (p.u_sub_pos (n + 1)))
        (lt_min (lt_min hδ_m_left hδ_int) (lt_min hδ_m_right hδ_bnd))
    refine ⟨δ_all, hδ_all, fun {uD} _ hu_dist x hx ↦ ?_⟩
    rcases abs_lt.mp hu_dist with ⟨hlo_d, hhi_d⟩
    rw [hu₀_eq] at hlo_d hhi_d
    by_cases hle_u : uD ≤ p.u (n + 1)
    · have huD_lo : p.u n < uD := by
        have h1' : δ_all ≤ p.u (n + 1) - p.u n := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have htype : p.dirichletType uD = n := p.dirichletType_eq_of_mem huD_lo hle_u
      have hξ_dist : dist (dirichletMinimizer p n uD) (dirichletMinimizer p n (p.u (n + 1))) <
          δ_int := by
        rw [← hu₀_eq]
        exact hm_left ⟨huD_lo, hu₀_eq ▸ hle_u⟩ (by simpa [Real.dist_eq] using
          (hu_dist.trans_le
            ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
      have hu_sub : |uD - p.u (n + 1)| < δ_int := by
        rw [← hu₀_eq]
        exact hu_dist.trans_le
          ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hgoal := hint (hu₀_eq ▸ hξ_dist) (hu₀_eq ▸ hu_sub) x hx
      rw [dirichletSolution_def, dirichletSolution_def, htype]
      exact hgoal
    · push Not at hle_u
      have huD_hi : uD ≤ p.u (n + 2) := by
        have h1' : δ_all ≤ p.u (n + 2) - p.u (n + 1) := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have htype : p.dirichletType uD = n + 1 := p.dirichletType_eq_of_mem hle_u huD_hi
      have hξ_dist : dist (dirichletMinimizer p (n + 1) uD)
          (Fin.snoc (dirichletMinimizer p n (p.u (n + 1))) 0) < δ_bnd :=
        hm_right ⟨hle_u, huD_hi⟩ (by simpa [Real.dist_eq, hu₀_eq] using
          (hu_dist.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hu_sub : uD - p.u (n + 1) < δ_bnd :=
        hhi_d.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hgoal :=
        hbnd (dirichletMinimizer_mem_stefanCone p (n + 1) uD) hle_u hξ_dist hu_sub x hx
      rw [dirichletSolution_def, dirichletSolution_def, htype]
      change |selfSimilarTemp p (n + 1) (dirichletMinimizer p (n + 1) uD) uD x -
        selfSimilarTemp p n (dirichletMinimizer p n u₀) u₀ x| < ε
      rw [hu₀_eq]
      exact hgoal

end Papers.arxiv_2608_10732

end
