module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Lv, Chengjin Ni, Manqin Wang, Shenli
   He, "Global Convergence of Detailed Balanced Mass Action Systems", arXiv:2610.30808 (v1),
   https://arxiv.org/abs/2610.30808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30808.AffineCover

import Mathlib.Topology.Sequences

/-!
# Uniform Affine Approximation of Logarithmic Exponents

Inductive construction of finite affine barrier families with arbitrary pointwise tolerance
(Section 3.1.4 and Section 3.1.7):
for any function `E : ℝ^d → (0, ∞)`, there exist finitely many directions `r_1, ..., r_n ∈ ℝ^d`,
intercept functions `c_1, ..., c_n : ℝ → ℝ`, and `h_0 > 0` such that for all `0 < h < h_0` and
all `|p| ≤ 1`, every branch active at `h^p` satisfies `‖p - r_j‖ < E(r_j)`.

## Main declarations

* `Papers.arxiv_2610_30808.exists_affine_approx_family`: sequential affine approximation on
  `[a, b]^m` with arbitrary tolerance `E` (Lemma 3.12).
* `Papers.arxiv_2610_30808.uniform_active_label_bound`: uniform small-`h` active-label bound
  on `[a, b]^m` (Corollary 3.13).
* `Papers.arxiv_2610_30808.uniform_affine_approximation`: uniform affine approximation on
  `[-1, 1]^d` (Proposition 3.5).

## Source correspondence

* Section 3.1.4, Proposition 3.5 (`main.tex:199-206`).
* Section 3.1.7, Lemma 3.12, Corollary 3.13, Proof of Proposition 3.5 (`main.tex:289-394`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_30808

open Finset Filter Topology

public section

private def liftSlope {m k : ℕ} (U : Finset (Fin m)) (hU : U.card = k) (t : ℝ)
    (σ : Fin k → ℝ) : Fin m → ℝ :=
  fun i ↦ if hi : i ∈ U then σ ((U.orderIsoOfFin hU).symm ⟨i, hi⟩) else t

private lemma liftSlope_mem_closedCube {m k : ℕ} (U : Finset (Fin m)) (hU : U.card = k)
    {a β b t : ℝ} (hat : a ≤ t) (htβ : t ≤ β) (hβb : β ≤ b)
    {σ : Fin k → ℝ} (hσ : σ ∈ closedCube β b) :
    liftSlope U hU t σ ∈ closedCube a b := by
  rw [mem_closedCube]
  intro i
  dsimp [liftSlope]
  split_ifs with hi
  · have h1 := hσ ((U.orderIsoOfFin hU).symm ⟨i, hi⟩)
    exact ⟨le_trans hat (le_trans htβ h1.1), h1.2⟩
  · exact ⟨hat, le_trans htβ hβb⟩

private lemma minExponent_liftSlope {m k : ℕ} (hm : 1 ≤ m) (hkm : k < m)
    (U : Finset (Fin m)) (hU : U.card = k) {β t : ℝ} (htβ : t ≤ β)
    {σ : Fin k → ℝ} (hσ : ∀ j : Fin k, β ≤ σ j) :
    minExponent hm (liftSlope U hU t σ) = t := by
  apply le_antisymm
  · have hnot_univ : U ≠ Finset.univ := by
      intro h
      rw [h, Finset.card_univ, Fintype.card_fin] at hU
      omega
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, i₀ ∉ U := by
      by_contra hall
      push Not at hall
      apply hnot_univ
      ext i
      simp [hall i]
    have hle := minExponent_le hm (liftSlope U hU t σ) i₀
    simpa [liftSlope, hi₀] using hle
  · rw [le_minExponent_iff]
    intro i
    dsimp [liftSlope]
    split_ifs with hi
    · exact le_trans htβ (hσ _)
    · exact le_rfl

private structure TypeStep (m : ℕ) (a b t : ℝ) where
  labels : Finset (AffineLabel m)
  β : ℝ
  nonempty : labels.Nonempty
  t_lt_β : t < β
  β_lt_b : β < b
  slope_mem : ∀ lam ∈ labels, lam.slope ∈ closedCube a b

private lemma lower_bound_on_support {m k' : ℕ} {t β_cur : ℝ} (htβ : t < β_cur)
    {U : Finset (Fin m)} (hU : U.card = k' + 1)
    {η : AffineLabel (k' + 1)} (hη_slope : ∀ j : Fin (k' + 1), β_cur ≤ η.slope j)
    (hη_int : IsLittleOAtZero η.intercept β_cur)
    {h : ℕ → ℝ} (hh0 : ∀ ν, 0 < h ν) (hh : Tendsto h atTop (𝓝 0))
    {pSeq : ℕ → Fin m → ℝ} {p : Fin m → ℝ} (hpSeq : Tendsto pSeq atTop (𝓝 p))
    (hbase_le : ∀ ν,
      affineEval ⟨liftSlope U hU t η.slope, fun r ↦ - r ^ β_cur + η.intercept r⟩
        (h ν) (hPow (h ν) (pSeq ν)) ≤
      affineEval ⟨fun _ ↦ t, fun _ ↦ 0⟩ (h ν) (hPow (h ν) (pSeq ν))) :
    ∀ u ∈ U, β_cur ≤ p u := by
  intro u hu
  by_contra hlt_u
  push Not at hlt_u
  have hslope_pos : 0 < liftSlope U hU t η.slope u - t := by
    dsimp [liftSlope]
    rw [dite_eq_left hu]
    linarith [hη_slope ((U.orderIsoOfFin hU).symm ⟨u, hu⟩)]
  have hev := eventually_hPow_div_ge_of_lt hh0 hh ((tendsto_pi_nhds.1 hpSeq) u) hlt_u
    (2 / (liftSlope U hU t η.slope u - t))
  have hc'_tendsto := isLittleOAtZero_tendsto_div hη_int hh0 hh
  rw [eventually_atTop] at hev
  rw [Metric.tendsto_atTop] at hc'_tendsto
  obtain ⟨N₁, hN₁⟩ := hev
  obtain ⟨N₂, hN₂⟩ := hc'_tendsto (1 / 2) (by norm_num)
  let ν := max N₁ N₂
  have h1 := hN₁ ν (le_max_left _ _)
  have h2 := hN₂ ν (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_lt] at h2
  have hact_ν := hbase_le ν
  simp only [affineEval_apply, dotProduct, hPow_apply] at hact_ν
  have hsum_diff :
      ∑ i : Fin m, liftSlope U hU t η.slope i * (h ν) ^ pSeq ν i -
        ∑ i : Fin m, t * (h ν) ^ pSeq ν i =
        ∑ i ∈ U, (liftSlope U hU t η.slope i - t) * (h ν) ^ pSeq ν i := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    intro i _ hiU
    simp [liftSlope, hiU]
  have hsingle : (liftSlope U hU t η.slope u - t) * (h ν) ^ pSeq ν u ≤
      ∑ i ∈ U, (liftSlope U hU t η.slope i - t) * (h ν) ^ pSeq ν i := by
    refine Finset.single_le_sum
      (f := fun i ↦ (liftSlope U hU t η.slope i - t) * (h ν) ^ pSeq ν i)
      (fun i hi ↦ mul_nonneg ?_ (Real.rpow_nonneg (hh0 ν).le _)) hu
    dsimp [liftSlope]
    rw [dite_eq_left hi]
    linarith [hη_slope ((U.orderIsoOfFin hU).symm ⟨i, hi⟩)]
  have hβ_pos : 0 < (h ν) ^ β_cur := Real.rpow_pos_of_pos (hh0 ν) _
  have hdiv_ineq :
      (liftSlope U hU t η.slope u - t) * ((h ν) ^ pSeq ν u / (h ν) ^ β_cur) ≤
        1 - η.intercept (h ν) / (h ν) ^ β_cur := by
    rw [mul_div_assoc', div_le_iff₀ hβ_pos]
    have hraw : (liftSlope U hU t η.slope u - t) * (h ν) ^ pSeq ν u -
        (h ν) ^ β_cur + η.intercept (h ν) ≤ 0 := by linarith
    calc (liftSlope U hU t η.slope u - t) * (h ν) ^ pSeq ν u
      _ ≤ (h ν) ^ β_cur - η.intercept (h ν) := by linarith
      _ = (1 - η.intercept (h ν) / (h ν) ^ β_cur) * (h ν) ^ β_cur := by
        field_simp [hβ_pos.ne']
  have hmul_ge : 2 ≤ (liftSlope U hU t η.slope u - t) *
      ((h ν) ^ pSeq ν u / (h ν) ^ β_cur) := by
    calc (2 : ℝ) = (liftSlope U hU t η.slope u - t) *
          (2 / (liftSlope U hU t η.slope u - t)) := by
          field_simp [hslope_pos.ne']
      _ ≤ (liftSlope U hU t η.slope u - t) *
          ((h ν) ^ pSeq ν u / (h ν) ^ β_cur) :=
        mul_le_mul_of_nonneg_left h1 hslope_pos.le
  linarith [h2.1]

/-- Sequential affine approximation with arbitrary pointwise tolerance on `[a, b]^m`
(Lemma 3.12): for any `m ≥ 1`, `a < b`, and `E : ℝ^m → ℝ` positive on `[a, b]^m`, there exists a
finite nonempty family `Λ` of affine labels with slopes in `[a, b]^m` and intercepts `o(h^a)`
such that along any `h_ν → 0⁺` and `p^ν → p ∈ [a, b]^m`, every label remaining active at
`h_ν^{p^ν}` satisfies `‖p - r_λ‖ < E(r_λ)`. -/
theorem exists_affine_approx_family :
    ∀ (m : ℕ), 1 ≤ m → ∀ (a b : ℝ), a < b → ∀ (E : (Fin m → ℝ) → ℝ),
      (∀ u ∈ closedCube a b, 0 < E u) →
    ∃ Λ : Finset (AffineLabel m),
      Λ.Nonempty ∧
      (∀ lam ∈ Λ, lam.slope ∈ closedCube a b ∧ IsLittleOAtZero lam.intercept a) ∧
      ∀ (h : ℕ → ℝ) (pSeq : ℕ → Fin m → ℝ) (p : Fin m → ℝ) (lam : AffineLabel m),
        (∀ ν, 0 < h ν) →
        Tendsto h atTop (𝓝 0) →
        Tendsto pSeq atTop (𝓝 p) →
        p ∈ closedCube a b →
        (∀ ν, IsActiveLabel Λ lam (h ν) (hPow (h ν) (pSeq ν))) →
        ‖p - lam.slope‖ < E lam.slope := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm a b hab E hE
    have hlocal : ∀ t ∈ Set.Icc a b,
        ∃ (Λt : Finset (AffineLabel m)) (ηt : ℝ),
          Λt.Nonempty ∧ 0 < ηt ∧
          (⟨fun _ ↦ t, fun _ ↦ 0⟩ : AffineLabel m) ∈ Λt ∧
          (∀ lam ∈ Λt, lam.slope ∈ closedCube a b ∧ minExponent hm lam.slope = t ∧
            IsLittleOAtZero lam.intercept (t + ηt)) ∧
          ∀ (h : ℕ → ℝ) (pSeq : ℕ → Fin m → ℝ) (p : Fin m → ℝ) (lam : AffineLabel m),
            (∀ ν, 0 < h ν) → Tendsto h atTop (𝓝 0) →
            Tendsto pSeq atTop (𝓝 p) → p ∈ closedCube a b →
            minExponent hm p = t →
            (∀ ν, IsActiveLabel Λt lam (h ν) (hPow (h ν) (pSeq ν))) →
            ‖p - lam.slope‖ < E lam.slope := by
      intro t ht
      let baseLam : AffineLabel m := ⟨fun _ ↦ t, fun _ ↦ 0⟩
      by_cases hbase_case : m = 1 ∨ t = b
      · refine ⟨{baseLam}, 1, Finset.singleton_nonempty _, zero_lt_one,
          Finset.mem_singleton_self _, ?_, ?_⟩
        · intro lam hlam
          rw [Finset.mem_singleton] at hlam
          subst hlam
          refine ⟨fun _ ↦ ⟨ht.1, ht.2⟩, ?_, isLittleOAtZero_zero _⟩
          rw [minExponent_def]
          simp [baseLam]
        · intro h pSeq p lam _ _ _ hp hmin hact
          have hlam := Finset.mem_singleton.1 (hact 0).1
          subst hlam
          have hp_eq : p = baseLam.slope := by
            ext i
            rcases hbase_case with hm1 | htb
            · subst hm1
              have h0 : p 0 = t := by
                have hle : p 0 ≤ t := by
                  rw [← hmin, minExponent_def]
                  exact Finset.inf'_le p (Finset.mem_univ 0)
                have hge : t ≤ p 0 := by
                  rw [← hmin]
                  exact minExponent_le hm p 0
                exact le_antisymm hle hge
              have hi0 : i = 0 := Fin.ext (by omega)
              rw [hi0, h0]
            · subst htb
              have hle1 : t ≤ p i := by rw [← hmin]; exact minExponent_le hm p i
              simp [baseLam, le_antisymm (hp i).2 hle1]
          rw [hp_eq, sub_self, norm_zero]
          exact hE _ fun _ ↦ ⟨ht.1, ht.2⟩
      · push Not at hbase_case
        obtain ⟨hm_gt1, htb⟩ := hbase_case
        have hm_one_lt : 0 + 1 < m := by omega
        have htb_lt : t < b := lt_of_le_of_ne ht.2 htb
        let step0 : TypeStep m a b t :=
          { labels := {baseLam}
            β := (t + b) / 2
            nonempty := Finset.singleton_nonempty _
            t_lt_β := by linarith
            β_lt_b := by linarith
            slope_mem := fun lam hlam ↦ by
              rw [Finset.mem_singleton] at hlam
              subst hlam
              exact fun _ ↦ ⟨ht.1, ht.2⟩ }
        let getSubIH : (k : ℕ) → (hk : k + 1 < m) → (β : ℝ) → t < β → β < b →
            (U : Finset (Fin m)) → (hU : U.card = k + 1) →
            {ΛU : Finset (AffineLabel (k + 1)) //
              ΛU.Nonempty ∧
              (∀ η ∈ ΛU, η.slope ∈ closedCube β b ∧ IsLittleOAtZero η.intercept β) ∧
              ∀ (h : ℕ → ℝ) (pSeq : ℕ → Fin (k + 1) → ℝ) (p : Fin (k + 1) → ℝ)
                (η : AffineLabel (k + 1)),
                (∀ ν, 0 < h ν) → Tendsto h atTop (𝓝 0) →
                Tendsto pSeq atTop (𝓝 p) → p ∈ closedCube β b →
                (∀ ν, IsActiveLabel ΛU η (h ν) (hPow (h ν) (pSeq ν))) →
                ‖p - η.slope‖ < E (liftSlope U hU t η.slope)} :=
          fun k hk β htβ hβb U hU ↦
            let hex := ih (k + 1) hk (Nat.succ_pos k) β b hβb
              (fun σ ↦ E (liftSlope U hU t σ))
              (fun σ hσ ↦ hE _ (liftSlope_mem_closedCube U hU ht.1 htβ.le hβb.le hσ))
            ⟨Classical.choose hex, Classical.choose_spec hex⟩
        let nextBeta : TypeStep m a b t → ℝ := fun prev ↦
          let prevSlopes := prev.labels.image AffineLabel.slope
          let minTol : ℝ := (prevSlopes.image E).min' ((prev.nonempty.image _).image _)
          min ((t + prev.β) / 2) (t + minTol / 2)
        let buildNext : (k : ℕ) → k + 1 < m → TypeStep m a b t → TypeStep m a b t :=
          fun k hk prev ↦
            let prevSlopes := prev.labels.image AffineLabel.slope
            have hne_tol : (prevSlopes.image E).Nonempty := (prev.nonempty.image _).image _
            let minTol : ℝ := (prevSlopes.image E).min' hne_tol
            have hminTol_pos : 0 < minTol := by
              rw [Finset.lt_min'_iff]
              intro y hy
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
              obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.1 hr
              exact hE _ (prev.slope_mem lam hlam)
            let β_next : ℝ := nextBeta prev
            have ht_lt_β_next : t < β_next :=
              lt_min (by linarith [prev.t_lt_β]) (by linarith)
            have hβ_next_lt_prev : β_next < prev.β :=
              lt_of_le_of_lt (min_le_left _ _) (by linarith [prev.t_lt_β])
            have hβ_next_lt_b : β_next < b := lt_trans hβ_next_lt_prev prev.β_lt_b
            let labels_next : Finset (AffineLabel m) :=
              ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).attach.biUnion
                fun ⟨U, hU_mem⟩ ↦
                let hU : U.card = k + 1 := (Finset.mem_powersetCard.1 hU_mem).2
                (getSubIH k hk β_next ht_lt_β_next hβ_next_lt_b U hU).1.image fun η ↦
                  ⟨liftSlope U hU t η.slope, fun h ↦ - h ^ β_next + η.intercept h⟩
            have hne_next : labels_next.Nonempty := by
              have hcard_le : k + 1 ≤ (Finset.univ : Finset (Fin m)).card := by
                rw [Finset.card_univ, Fintype.card_fin]
                omega
              have hpow_ne : ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).Nonempty :=
                Finset.powersetCard_nonempty.2 hcard_le
              obtain ⟨U, hU_mem⟩ := hpow_ne
              let hU : U.card = k + 1 := (Finset.mem_powersetCard.1 hU_mem).2
              obtain ⟨η, hη⟩ := (getSubIH k hk β_next ht_lt_β_next hβ_next_lt_b U hU).2.1
              refine ⟨⟨liftSlope U hU t η.slope, fun h ↦ - h ^ β_next + η.intercept h⟩, ?_⟩
              dsimp only [labels_next]
              refine Finset.mem_biUnion.2 ⟨⟨U, hU_mem⟩, Finset.mem_attach _ _, ?_⟩
              exact Finset.mem_image_of_mem _ hη
            { labels := labels_next
              β := β_next
              nonempty := hne_next
              t_lt_β := ht_lt_β_next
              β_lt_b := hβ_next_lt_b
              slope_mem := fun lam hlam ↦ by
                obtain ⟨⟨U, hU_mem⟩, _, hlam_img⟩ := Finset.mem_biUnion.1 hlam
                obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hlam_img
                let hU : U.card = k + 1 := (Finset.mem_powersetCard.1 hU_mem).2
                exact liftSlope_mem_closedCube U hU ht.1 ht_lt_β_next.le hβ_next_lt_b.le
                  ((getSubIH k hk β_next ht_lt_β_next hβ_next_lt_b U hU).2.2.1 η hη).1 }
        let step : ℕ → TypeStep m a b t :=
          Nat.rec step0 fun k prev ↦ if hk : k + 1 < m then buildNext k hk prev else step0
        have hstep_zero : step 0 = step0 := rfl
        have hstep_succ : ∀ k (hk : k + 1 < m), step (k + 1) = buildNext k hk (step k) := by
          intro k hk
          dsimp [step]
          rw [dite_eq_left hk]
        have hstep_β_eq : ∀ k (hk : k + 1 < m), (step (k + 1)).β = nextBeta (step k) := by
          intro k hk
          rw [hstep_succ k hk]
        have hstep_t_lt : ∀ k (hk : k + 1 < m), t < nextBeta (step k) := by
          intro k hk
          rw [← hstep_β_eq k hk]
          exact (step (k + 1)).t_lt_β
        have hstep_lt_b : ∀ k (hk : k + 1 < m), nextBeta (step k) < b := by
          intro k hk
          rw [← hstep_β_eq k hk]
          exact (step (k + 1)).β_lt_b
        have hgetSubIH_eq : ∀ k hk β₁ β₂ (h1 : t < β₁) (h2 : β₁ < b)
            (h1' : t < β₂) (h2' : β₂ < b) U hU, β₁ = β₂ →
            (getSubIH k hk β₁ h1 h2 U hU).1 = (getSubIH k hk β₂ h1' h2' U hU).1 := by
          intro k hk β₁ β₂ h1 h2 h1' h2' U hU hβ
          subst hβ
          rfl
        have hstep_succ_labels : ∀ k (hk : k + 1 < m) (lam : AffineLabel m),
            lam ∈ (step (k + 1)).labels ↔
              ∃ (U : Finset (Fin m)) (hU : U.card = k + 1)
                (η : AffineLabel (k + 1))
                (_ : η ∈ (getSubIH k hk (step (k + 1)).β
                  (step (k + 1)).t_lt_β (step (k + 1)).β_lt_b U hU).1),
                lam = ⟨liftSlope U hU t η.slope,
                  fun r ↦ - r ^ (step (k + 1)).β + η.intercept r⟩ := by
          intro k hk lam
          have hβ_eq : (step (k + 1)).β = nextBeta (step k) := hstep_β_eq k hk
          constructor
          · intro hlam
            rw [hstep_succ k hk] at hlam
            dsimp [buildNext] at hlam
            obtain ⟨⟨U, hU_mem⟩, _, hlam_img⟩ := Finset.mem_biUnion.1 hlam
            obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hlam_img
            let hU : U.card = k + 1 := (Finset.mem_powersetCard.1 hU_mem).2
            have hη' : η ∈ (getSubIH k hk (step (k + 1)).β
                (step (k + 1)).t_lt_β (step (k + 1)).β_lt_b U hU).1 := by
              rwa [hgetSubIH_eq k hk (step (k + 1)).β (nextBeta (step k))
                (step (k + 1)).t_lt_β (step (k + 1)).β_lt_b
                (hstep_t_lt k hk) (hstep_lt_b k hk) U hU hβ_eq]
            refine ⟨U, hU, η, hη', ?_⟩
            congr 1
            simp [hβ_eq]
          · rintro ⟨U, hU, η, hη, rfl⟩
            have hU_mem : U ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1) :=
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hU⟩
            rw [hstep_succ k hk]
            dsimp [buildNext]
            refine Finset.mem_biUnion.2 ⟨⟨U, hU_mem⟩, Finset.mem_attach _ _, ?_⟩
            have hη' : η ∈ (getSubIH k hk (nextBeta (step k))
                (hstep_t_lt k hk) (hstep_lt_b k hk) U hU).1 := by
              rwa [hgetSubIH_eq k hk (nextBeta (step k)) (step (k + 1)).β
                (hstep_t_lt k hk) (hstep_lt_b k hk)
                (step (k + 1)).t_lt_β (step (k + 1)).β_lt_b U hU hβ_eq.symm]
            refine Finset.mem_image.2 ⟨η, hη', ?_⟩
            simp
        have hβ_dec : ∀ k (hk : k + 1 < m), (step (k + 1)).β < (step k).β := by
          intro k hk
          rw [hstep_succ k hk]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith [(step k).t_lt_β])
        have hβ_tol : ∀ k (hk : k + 1 < m), ∀ lam ∈ (step k).labels,
            (step (k + 1)).β - t < E lam.slope := by
          intro k hk lam hlam
          rw [hstep_succ k hk]
          dsimp [buildNext, nextBeta]
          have hne_tol : (((step k).labels.image AffineLabel.slope).image E).Nonempty :=
            ((step k).nonempty.image _).image _
          have hmem_img : E lam.slope ∈ ((step k).labels.image AffineLabel.slope).image E :=
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hlam)
          have hle : (((step k).labels.image AffineLabel.slope).image E).min' hne_tol ≤
              E lam.slope :=
            Finset.min'_le _ _ hmem_img
          have hmin_pos :
              0 < (((step k).labels.image AffineLabel.slope).image E).min' hne_tol := by
            rw [Finset.lt_min'_iff]
            intro y hy
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
            obtain ⟨lam', hlam', rfl⟩ := Finset.mem_image.1 hr
            exact hE _ ((step k).slope_mem lam' hlam')
          calc min ((t + (step k).β) / 2)
                (t + (((step k).labels.image AffineLabel.slope).image E).min' hne_tol / 2) - t
            _ ≤ (t + (((step k).labels.image AffineLabel.slope).image E).min'
                  hne_tol / 2) - t := by
              linarith [min_le_right ((t + (step k).β) / 2)
                (t + (((step k).labels.image AffineLabel.slope).image E).min' hne_tol / 2)]
            _ < (((step k).labels.image AffineLabel.slope).image E).min' hne_tol := by linarith
            _ ≤ E lam.slope := hle
        have hβ_ge_last : ∀ k < m, (step (m - 1)).β ≤ (step k).β := by
          intro k hk
          have hd : ∀ d : ℕ, k + d < m → (step (k + d)).β ≤ (step k).β := by
            intro d
            induction d with
            | zero => intro _; exact le_rfl
            | succ d ihd =>
              intro hkd
              exact le_trans (hβ_dec (k + d) hkd).le (ihd (by omega))
          have hlast : m - 1 = k + (m - 1 - k) := by omega
          rw [hlast]
          exact hd (m - 1 - k) (by omega)
        let Λt : Finset (AffineLabel m) :=
          (Finset.range m).biUnion fun k ↦ (step k).labels
        let ηt : ℝ := ((step (m - 1)).β - t) / 2
        have hηt_pos : 0 < ηt := half_pos (sub_pos.2 (step (m - 1)).t_lt_β)
        have hbase_mem_Λt : baseLam ∈ Λt :=
          Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 hm, Finset.mem_singleton_self _⟩
        refine ⟨Λt, ηt, ⟨baseLam, hbase_mem_Λt⟩, hηt_pos, hbase_mem_Λt, ?_, ?_⟩
        · intro lam hlam
          obtain ⟨k, hk_range, hlam_k⟩ := Finset.mem_biUnion.1 hlam
          have hk : k < m := Finset.mem_range.1 hk_range
          refine ⟨(step k).slope_mem lam hlam_k, ?_, ?_⟩
          · cases k with
            | zero =>
              rw [hstep_zero, Finset.mem_singleton] at hlam_k
              subst hlam_k
              rw [minExponent_def]
              simp [baseLam]
            | succ k' =>
              obtain ⟨U, hU, η, hη, rfl⟩ := (hstep_succ_labels k' hk _).1 hlam_k
              have hσ_ge : ∀ j : Fin (k' + 1), (step (k' + 1)).β ≤ η.slope j := fun j ↦
                ((getSubIH k' hk (step (k' + 1)).β (step (k' + 1)).t_lt_β
                  (step (k' + 1)).β_lt_b U hU).2.2.1 η hη).1 j |>.1
              exact minExponent_liftSlope hm hk U hU (step (k' + 1)).t_lt_β.le hσ_ge
          · have htη_lt : t + ηt < (step k).β := by
              have h1 := hβ_ge_last k hk
              dsimp [ηt]
              linarith [(step (m - 1)).t_lt_β]
            cases k with
            | zero =>
              rw [hstep_zero, Finset.mem_singleton] at hlam_k
              subst hlam_k
              exact isLittleOAtZero_zero _
            | succ k' =>
              obtain ⟨U, hU, η, hη, rfl⟩ := (hstep_succ_labels k' hk _).1 hlam_k
              have hc'_o : IsLittleOAtZero η.intercept (step (k' + 1)).β :=
                ((getSubIH k' hk (step (k' + 1)).β (step (k' + 1)).t_lt_β
                  (step (k' + 1)).β_lt_b U hU).2.2.1 η hη).2
              have hterm1 : IsLittleOAtZero (fun h ↦ - h ^ (step (k' + 1)).β) (t + ηt) := by
                have hneg := isLittleOAtZero_sub (isLittleOAtZero_zero (t + ηt))
                  (isLittleOAtZero_rpow_of_lt htη_lt)
                simpa [zero_sub] using hneg
              have hterm2 : IsLittleOAtZero η.intercept (t + ηt) :=
                isLittleOAtZero_mono htη_lt.le hc'_o
              exact isLittleOAtZero_add hterm1 hterm2
        · -- Stage 2 verification for an active label `lam ∈ Λt`
          intro h pSeq p lam hh0 hh hpSeq hp hmin hact
          obtain ⟨k, hk_range, hlam_k⟩ := Finset.mem_biUnion.1 (hact 0).1
          have hk : k < m := Finset.mem_range.1 hk_range
          have hbase_le : ∀ ν, affineEval lam (h ν) (hPow (h ν) (pSeq ν)) ≤
              affineEval baseLam (h ν) (hPow (h ν) (pSeq ν)) :=
            fun ν ↦ (hact ν).2 baseLam hbase_mem_Λt
          have hp_ge_t : ∀ i : Fin m, t ≤ p i := by
            intro i
            rw [← hmin]
            exact minExponent_le hm p i
          have h_outside_le : ∀ (hk1 : k + 1 < m) (j : Fin m), lam.slope j = t →
              p j ≤ (step (k + 1)).β := by
            intro hk1 j hlam_j
            by_contra hgt
            push Not at hgt
            have hex_comp : ∃ lam' ∈ (step (k + 1)).labels,
                (∀ i : Fin m, t ≤ lam'.slope i) ∧
                (∀ i : Fin m, lam'.slope i ≠ t → (step (k + 1)).β < p i) ∧
                ∃ c'' : ℝ → ℝ, lam'.intercept = (fun r ↦ - r ^ (step (k + 1)).β + c'' r) ∧
                  IsLittleOAtZero c'' (step (k + 1)).β := by
              cases k with
              | zero =>
                let U' : Finset (Fin m) := {j}
                have hU' : U'.card = 0 + 1 := by simp [U']
                let ΛU' := getSubIH 0 hm_one_lt (step 1).β (step 1).t_lt_β (step 1).β_lt_b U' hU'
                obtain ⟨η', hη'⟩ := ΛU'.2.1
                let lam' : AffineLabel m :=
                  ⟨liftSlope U' hU' t η'.slope, fun r ↦ - r ^ (step 1).β + η'.intercept r⟩
                have hlam'_mem : lam' ∈ (step 1).labels :=
                  (hstep_succ_labels 0 hm_one_lt lam').2 ⟨U', hU', η', hη', rfl⟩
                refine ⟨lam', hlam'_mem, ?_, ?_, η'.intercept, rfl, (ΛU'.2.2.1 η' hη').2⟩
                · intro i
                  dsimp [lam', liftSlope, U']
                  split_ifs with hi
                  · exact le_trans (step 1).t_lt_β.le ((ΛU'.2.2.1 η' hη').1 _).1
                  · exact le_rfl
                · intro i hi
                  dsimp [lam', liftSlope, U'] at hi
                  split_ifs at hi with hij
                  · rw [Finset.mem_singleton] at hij
                    subst hij
                    exact hgt
                  · exact absurd rfl hi
              | succ k' =>
                obtain ⟨U, hU, η, hη, rfl⟩ := (hstep_succ_labels k' hk _).1 hlam_k
                let ΛU := getSubIH k' hk (step (k' + 1)).β (step (k' + 1)).t_lt_β
                  (step (k' + 1)).β_lt_b U hU
                have hj_not_U : j ∉ U := by
                  intro hjU
                  dsimp [liftSlope] at hlam_j
                  rw [dite_eq_left hjU] at hlam_j
                  have hge := ((ΛU.2.2.1 η hη).1 ((U.orderIsoOfFin hU).symm ⟨j, hjU⟩)).1
                  linarith [(step (k' + 1)).t_lt_β]
                have hp_U := lower_bound_on_support (step (k' + 1)).t_lt_β hU
                  (fun idx ↦ ((ΛU.2.2.1 η hη).1 idx).1)
                  (ΛU.2.2.1 η hη).2 hh0 hh hpSeq (fun ν ↦ hbase_le ν)
                let U' : Finset (Fin m) := insert j U
                have hU' : U'.card = k' + 1 + 1 := by
                  rw [Finset.card_insert_of_notMem hj_not_U, hU]
                let ΛU' := getSubIH (k' + 1) hk1 (step (k' + 1 + 1)).β
                  (step (k' + 1 + 1)).t_lt_β (step (k' + 1 + 1)).β_lt_b U' hU'
                obtain ⟨η', hη'⟩ := ΛU'.2.1
                let lam' : AffineLabel m :=
                  ⟨liftSlope U' hU' t η'.slope,
                    fun r ↦ - r ^ (step (k' + 1 + 1)).β + η'.intercept r⟩
                have hlam'_mem : lam' ∈ (step (k' + 1 + 1)).labels :=
                  (hstep_succ_labels (k' + 1) hk1 lam').2 ⟨U', hU', η', hη', rfl⟩
                refine ⟨lam', hlam'_mem, ?_, ?_, η'.intercept, rfl, (ΛU'.2.2.1 η' hη').2⟩
                · intro i
                  dsimp [lam', liftSlope]
                  split_ifs with hi
                  · exact le_trans (step (k' + 1 + 1)).t_lt_β.le ((ΛU'.2.2.1 η' hη').1 _).1
                  · exact le_rfl
                · intro i hi
                  dsimp [lam', liftSlope] at hi
                  split_ifs at hi with hiU'
                  · rcases Finset.mem_insert.1 hiU' with rfl | hiU
                    · exact hgt
                    · exact lt_of_lt_of_le (hβ_dec (k' + 1) hk1) (hp_U i hiU)
                  · exact absurd rfl hi
            obtain ⟨lam', hlam'_mem_k1, hlam'_ge_t, hlam'_supp, c'', hlam'_int, hc''_o⟩ := hex_comp
            have hlam'_mem_Λt : lam' ∈ Λt :=
              Finset.mem_biUnion.2 ⟨k + 1, Finset.mem_range.2 hk1, hlam'_mem_k1⟩
            let β_next := (step (k + 1)).β
            have hlam_int_o : IsLittleOAtZero lam.intercept β_next := by
              cases k with
              | zero =>
                rw [hstep_zero, Finset.mem_singleton] at hlam_k
                subst hlam_k
                exact isLittleOAtZero_zero _
              | succ k' =>
                obtain ⟨U, hU, η, hη, rfl⟩ := (hstep_succ_labels k' hk _).1 hlam_k
                let ΛU := getSubIH k' hk (step (k' + 1)).β (step (k' + 1)).t_lt_β
                  (step (k' + 1)).β_lt_b U hU
                have hlt_β : β_next < (step (k' + 1)).β := hβ_dec (k' + 1) hk1
                have hc'_o : IsLittleOAtZero η.intercept (step (k' + 1)).β := (ΛU.2.2.1 η hη).2
                have h1 : IsLittleOAtZero (fun r ↦ - r ^ (step (k' + 1)).β) β_next := by
                  have hneg := isLittleOAtZero_sub (isLittleOAtZero_zero β_next)
                    (isLittleOAtZero_rpow_of_lt hlt_β)
                  simpa [zero_sub] using hneg
                exact isLittleOAtZero_add h1 (isLittleOAtZero_mono hlt_β.le hc'_o)
            have hcomp_tendsto : Tendsto (fun ν ↦
                (∑ i : Fin m, (lam'.slope i - t) * ((h ν) ^ pSeq ν i / (h ν) ^ β_next)) +
                  c'' (h ν) / (h ν) ^ β_next - lam.intercept (h ν) / (h ν) ^ β_next)
                atTop (𝓝 0) := by
              have hsum0 : Tendsto (fun ν ↦
                  ∑ i : Fin m, (lam'.slope i - t) * ((h ν) ^ pSeq ν i / (h ν) ^ β_next))
                  atTop (𝓝 0) := by
                induction (Finset.univ : Finset (Fin m)) using Finset.induction with
                | empty => simp
                | insert i s hi ihs =>
                  simp only [Finset.sum_insert hi]
                  have heach : Tendsto (fun ν ↦
                      (lam'.slope i - t) * ((h ν) ^ pSeq ν i / (h ν) ^ β_next))
                      atTop (𝓝 0) := by
                    by_cases hi0 : lam'.slope i = t
                    · simp [hi0]
                    · simpa using Tendsto.const_mul (lam'.slope i - t)
                        (tendsto_hPow_div_zero_of_gt hh0 hh ((tendsto_pi_nhds.1 hpSeq) i)
                          (hlam'_supp i hi0))
                  simpa using heach.add ihs
              simpa using (hsum0.add (isLittleOAtZero_tendsto_div hc''_o hh0 hh)).sub
                (isLittleOAtZero_tendsto_div hlam_int_o hh0 hh)
            rw [Metric.tendsto_atTop] at hcomp_tendsto
            obtain ⟨N, hN⟩ := hcomp_tendsto (1 / 2) (by norm_num)
            have hN_spec := hN N le_rfl
            rw [Real.dist_eq, sub_zero, abs_lt] at hN_spec
            have hact_N := (hact N).2 lam' hlam'_mem_Λt
            simp only [affineEval_apply, dotProduct, hPow_apply, hlam'_int] at hact_N
            have hβ_pos : 0 < (h N) ^ β_next := Real.rpow_pos_of_pos (hh0 N) _
            have hlam_ge_t : ∀ i : Fin m, t ≤ lam.slope i := by
              intro i
              cases k with
              | zero =>
                rw [hstep_zero, Finset.mem_singleton] at hlam_k
                subst hlam_k
                exact le_rfl
              | succ k' =>
                obtain ⟨U, hU, η, hη, rfl⟩ := (hstep_succ_labels k' hk _).1 hlam_k
                dsimp [liftSlope]
                split_ifs with hiU
                · let ΛU := getSubIH k' hk (step (k' + 1)).β (step (k' + 1)).t_lt_β
                    (step (k' + 1)).β_lt_b U hU
                  exact le_trans (step (k' + 1)).t_lt_β.le ((ΛU.2.2.1 η hη).1 _).1
                · exact le_rfl
            have hsum_lam_ge : ∑ i : Fin m, t * (h N) ^ pSeq N i ≤
                ∑ i : Fin m, lam.slope i * (h N) ^ pSeq N i :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (hlam_ge_t i) (Real.rpow_nonneg (hh0 N).le _)
            have hkey : (h N) ^ β_next ≤
                (∑ i : Fin m, (lam'.slope i - t) * (h N) ^ pSeq N i) +
                  c'' (h N) - lam.intercept (h N) := by
              have hsub_sum :
                  ∑ i : Fin m, lam'.slope i * (h N) ^ pSeq N i -
                    ∑ i : Fin m, t * (h N) ^ pSeq N i =
                    ∑ i : Fin m, (lam'.slope i - t) * (h N) ^ pSeq N i := by
                rw [← Finset.sum_sub_distrib]
                simp_rw [sub_mul]
              linarith
            have hdiv_ge_one : 1 ≤
                (∑ i : Fin m, (lam'.slope i - t) * ((h N) ^ pSeq N i / (h N) ^ β_next)) +
                  c'' (h N) / (h N) ^ β_next - lam.intercept (h N) / (h N) ^ β_next := by
              rw [← div_self hβ_pos.ne']
              simp_rw [div_eq_mul_inv, ← mul_assoc]
              rw [← Finset.sum_mul, ← add_mul, ← sub_mul, ← div_eq_mul_inv]
              exact div_le_div_of_nonneg_right hkey hβ_pos.le
            linarith [hN_spec.2]
          cases k with
          | zero =>
            rw [hstep_zero, Finset.mem_singleton] at hlam_k
            subst hlam_k
            refine (pi_norm_lt_iff (hE _ ((step 0).slope_mem _ (Finset.mem_singleton_self _)))).2
              fun j ↦ ?_
            rw [Real.norm_eq_abs, abs_lt]
            have hle_β1 := h_outside_le hm_one_lt j rfl
            have htol := hβ_tol 0 hm_one_lt baseLam (Finset.mem_singleton_self _)
            dsimp only [Pi.sub_apply, baseLam]
            refine ⟨by linarith [hp_ge_t j], by linarith⟩
          | succ k' =>
            obtain ⟨U, hU, η, hη, rfl⟩ := (hstep_succ_labels k' hk _).1 hlam_k
            have hlam_k' :
                (⟨liftSlope U hU t η.slope,
                  fun r ↦ - r ^ (step (k' + 1)).β + η.intercept r⟩ : AffineLabel m) ∈
                  (step (k' + 1)).labels :=
              (hstep_succ_labels k' hk _).2 ⟨U, hU, η, hη, rfl⟩
            let β_cur := (step (k' + 1)).β
            have ht_lt_β_cur : t < β_cur := (step (k' + 1)).t_lt_β
            have hβ_cur_lt_b : β_cur < b := (step (k' + 1)).β_lt_b
            let ΛU := getSubIH k' hk β_cur ht_lt_β_cur hβ_cur_lt_b U hU
            have hp_U := lower_bound_on_support ht_lt_β_cur hU
              (fun idx ↦ ((ΛU.2.2.1 η hη).1 idx).1) (ΛU.2.2.1 η hη).2 hh0 hh hpSeq
              (fun ν ↦ hbase_le ν)
            let eU : Fin (k' + 1) ≃o U := U.orderIsoOfFin hU
            let pU_Seq : ℕ → Fin (k' + 1) → ℝ := fun ν idx ↦ pSeq ν (eU idx).1
            let pU : Fin (k' + 1) → ℝ := fun idx ↦ p (eU idx).1
            have hpU_tendsto : Tendsto pU_Seq atTop (𝓝 pU) := by
              rw [tendsto_pi_nhds] at hpSeq ⊢
              intro idx
              exact hpSeq (eU idx).1
            have hpU_mem : pU ∈ closedCube β_cur b :=
              fun idx ↦ ⟨hp_U (eU idx).1 (eU idx).2, (hp (eU idx).1).2⟩
            have hη_act : ∀ ν, IsActiveLabel ΛU.1 η (h ν) (hPow (h ν) (pU_Seq ν)) := by
              intro ν
              refine ⟨hη, fun η₂ hη₂ ↦ ?_⟩
              let lam₂ : AffineLabel m :=
                ⟨liftSlope U hU t η₂.slope, fun r ↦ - r ^ β_cur + η₂.intercept r⟩
              have hlam₂_mem : lam₂ ∈ Λt := by
                refine Finset.mem_biUnion.2 ⟨k' + 1, Finset.mem_range.2 hk, ?_⟩
                exact (hstep_succ_labels k' hk lam₂).2 ⟨U, hU, η₂, hη₂, rfl⟩
              have hcomp := (hact ν).2 lam₂ hlam₂_mem
              simp only [affineEval_apply, dotProduct, hPow_apply] at hcomp ⊢
              have hsplit_sum : ∀ (σ : Fin (k' + 1) → ℝ),
                  ∑ i : Fin m, liftSlope U hU t σ i * (h ν) ^ pSeq ν i =
                    (∑ idx : Fin (k' + 1), σ idx * (h ν) ^ pU_Seq ν idx) +
                      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ U),
                        t * (h ν) ^ pSeq ν i := by
                intro σ
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ U)]
                congr 1
                · refine (Finset.sum_bij (fun idx _ ↦ (eU idx).1)
                    (fun idx _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (eU idx).2⟩)
                    (fun idx₁ _ idx₂ _ heq ↦ eU.injective (Subtype.ext heq))
                    (fun i hi ↦ ⟨eU.symm ⟨i, (Finset.mem_filter.1 hi).2⟩,
                      Finset.mem_univ _, by simp⟩)
                    (fun idx _ ↦ ?_)).symm
                  dsimp [liftSlope, pU_Seq]
                  simp [eU]
                · refine Finset.sum_congr rfl fun i hi ↦ ?_
                  have hiU : i ∉ U := (Finset.mem_filter.1 hi).2
                  simp [liftSlope, hiU]
              dsimp [lam₂] at hcomp
              rw [hsplit_sum η.slope, hsplit_sum η₂.slope] at hcomp
              linarith
            have hIH_bound := ΛU.2.2.2 h pU_Seq pU η hh0 hh hpU_tendsto hpU_mem hη_act
            refine (pi_norm_lt_iff (hE _ ((step (k' + 1)).slope_mem _ hlam_k'))).2 fun j ↦ ?_
            dsimp only
            by_cases hjU : j ∈ U
            · let idx := eU.symm ⟨j, hjU⟩
              have hj_eq : (eU idx).1 = j := by simp [idx]
              have hcoord : |p j - liftSlope U hU t η.slope j| = |pU idx - η.slope idx| := by
                dsimp [pU, liftSlope]
                rw [dite_eq_left hjU, hj_eq]
              rw [Real.norm_eq_abs]
              change |p j - liftSlope U hU t η.slope j| < E (liftSlope U hU t η.slope)
              rw [hcoord]
              exact lt_of_le_of_lt (norm_le_pi_norm (pU - η.slope) idx) hIH_bound
            · have hslope_j : liftSlope U hU t η.slope j = t := by simp [liftSlope, hjU]
              rw [Real.norm_eq_abs]
              change |p j - liftSlope U hU t η.slope j| < E (liftSlope U hU t η.slope)
              rw [hslope_j, abs_lt]
              by_cases hk_last : k' + 1 + 1 < m
              · have hle_β2 := h_outside_le hk_last j (by simpa using hslope_j)
                have htol := hβ_tol (k' + 1) hk_last _ hlam_k'
                refine ⟨by linarith [hp_ge_t j], by linarith⟩
              · have hpj_eq : p j = t := by
                  apply le_antisymm _ (hp_ge_t j)
                  by_contra hgt_t
                  push Not at hgt_t
                  obtain ⟨i₀, hi₀⟩ := exists_eq_minExponent hm p
                  have hlt_all : t < p i₀ := by
                    by_cases hi₀U : i₀ ∈ U
                    · exact lt_of_lt_of_le (step (k' + 1)).t_lt_β (hp_U i₀ hi₀U)
                    · have hi₀_eq : i₀ = j := by
                        by_contra hne
                        have hsub : insert i₀ (insert j U) ⊆ Finset.univ := Finset.subset_univ _
                        have hcard1 : (insert j U).card = k' + 2 := by
                          rw [Finset.card_insert_of_notMem hjU, hU]
                        have hcard2 : (insert i₀ (insert j U)).card = k' + 3 := by
                          rw [Finset.card_insert_of_notMem, hcard1]
                          simp [hne, hi₀U]
                        have hle_m := Finset.card_le_card hsub
                        rw [Finset.card_univ, Fintype.card_fin] at hle_m
                        omega
                      subst hi₀_eq
                      exact hgt_t
                  linarith
                rw [hpj_eq, sub_self]
                have hE_pos := hE _ ((step (k' + 1)).slope_mem _ hlam_k')
                exact ⟨by linarith, hE_pos⟩
    -- Stage 3: extend local guarantee to open intervals `I_t = (t - ρ_t, t + ρ_t)`
    have hnbhd : ∀ t ∈ Set.Icc a b,
        ∃ (Λt : Finset (AffineLabel m)) (ρt : ℝ),
          Λt.Nonempty ∧ 0 < ρt ∧
          (⟨fun _ ↦ t, fun _ ↦ 0⟩ : AffineLabel m) ∈ Λt ∧
          (∀ lam ∈ Λt, lam.slope ∈ closedCube a b ∧ minExponent hm lam.slope = t ∧
            IsLittleOAtZero lam.intercept (t + ρt)) ∧
          ∀ (h : ℕ → ℝ) (pSeq : ℕ → Fin m → ℝ) (p : Fin m → ℝ) (lam : AffineLabel m),
            (∀ ν, 0 < h ν) → Tendsto h atTop (𝓝 0) →
            Tendsto pSeq atTop (𝓝 p) → p ∈ closedCube a b →
            minExponent hm p ∈ Set.Ioo (t - ρt) (t + ρt) →
            (∀ ν, IsActiveLabel Λt lam (h ν) (hPow (h ν) (pSeq ν))) →
            ‖p - lam.slope‖ < E lam.slope := by
      intro t ht
      obtain ⟨Λt, ηt, hΛt_ne, hηt_pos, hbase_mem, hΛt_props, hΛt_seq⟩ := hlocal t ht
      let A : AffineLabel m → Set (Fin m → ℝ) := fun lam ↦
        {p ∈ closedCube a b | ∃ (h : ℕ → ℝ) (pSeq : ℕ → Fin m → ℝ),
          (∀ ν, 0 < h ν) ∧ Tendsto h atTop (𝓝 0) ∧ Tendsto pSeq atTop (𝓝 p) ∧
          ∀ ν, IsActiveLabel Λt lam (h ν) (hPow (h ν) (pSeq ν))}
      have hA_closed : ∀ lam : AffineLabel m, IsClosed (A lam) := by
        intro lam
        rw [← isSeqClosed_iff_isClosed]
        intro zSeq z hzSeq hz_lim
        choose hW pW hhW_pos hhW_lim hpW_lim hW_act using fun n ↦ (hzSeq n).2
        have hdiag : ∀ n : ℕ, ∃ ν : ℕ,
            hW n ν < 1 / ((n : ℝ) + 1) ∧ ‖pW n ν - zSeq n‖ < 1 / ((n : ℝ) + 1) := by
          intro n
          have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have h1 := Metric.tendsto_atTop.1 (hhW_lim n) (1 / ((n : ℝ) + 1)) hε
          have h2 := Metric.tendsto_atTop.1 (hpW_lim n) (1 / ((n : ℝ) + 1)) hε
          obtain ⟨N₁, hN₁⟩ := h1
          obtain ⟨N₂, hN₂⟩ := h2
          let ν := max N₁ N₂
          have hh1 := hN₁ ν (le_max_left _ _)
          have hp1 := hN₂ ν (le_max_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_pos (hhW_pos n ν)] at hh1
          rw [dist_eq_norm] at hp1
          exact ⟨ν, hh1, hp1⟩
        choose νSeq hν_h hν_p using hdiag
        refine ⟨(isCompact_closedCube a b).isClosed.isSeqClosed (fun n ↦ (hzSeq n).1) hz_lim,
          fun n ↦ hW n (νSeq n), fun n ↦ pW n (νSeq n),
          fun n ↦ hhW_pos n (νSeq n), ?_, ?_, fun n ↦ hW_act n (νSeq n)⟩
        · rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_pos (hhW_pos n (νSeq n))]
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h1 : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ hn_pos]
            have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
            have h1_lt : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
            nlinarith
          exact lt_trans (hν_h n) h1
        · rw [Metric.tendsto_atTop] at hz_lim ⊢
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := hz_lim (ε / 2) (half_pos hε)
          obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
          refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
          have hz1 := hN₁ n (le_trans (le_max_left _ _) hn)
          rw [dist_eq_norm] at hz1 ⊢
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h2 : 1 / ((n : ℝ) + 1) < ε / 2 := by
            rw [div_lt_iff₀ hn_pos]
            have hN_le : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_trans (le_max_right _ _) hn)
            have h1_lt : 2 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).1 hN₂
            nlinarith
          calc ‖pW n (νSeq n) - z‖
            _ ≤ ‖pW n (νSeq n) - zSeq n‖ + ‖zSeq n - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < 1 / ((n : ℝ) + 1) + ε / 2 := add_lt_add (hν_p n) hz1
            _ < ε / 2 + ε / 2 := add_lt_add_left h2 (ε / 2)
            _ = ε := add_halves ε
      let B : Set (Fin m → ℝ) :=
        ⋃ lam ∈ Λt, {p ∈ A lam | E lam.slope ≤ ‖p - lam.slope‖}
      have hB_closed : IsClosed B := by
        refine Λt.finite_toSet.isClosed_biUnion fun lam _ ↦ ?_
        exact (hA_closed lam).inter (isClosed_le continuous_const
          (continuous_id.sub continuous_const).norm)
      have hB_sub : B ⊆ closedCube a b := by
        intro p hp
        obtain ⟨lam, _, hpA, _⟩ := Set.mem_iUnion₂.1 hp
        exact hpA.1
      have hB_compact : IsCompact B :=
        (isCompact_closedCube a b).of_isClosed_subset hB_closed hB_sub
      have hB_disj : ∀ p ∈ B, minExponent hm p ≠ t := by
        intro p hp hmin
        obtain ⟨lam, _, ⟨hp_cube, h, pSeq, hh0, hh, hpSeq, hact⟩, hge⟩ := Set.mem_iUnion₂.1 hp
        have hlt := hΛt_seq h pSeq p lam hh0 hh hpSeq hp_cube hmin hact
        linarith
      by_cases hB_empty : B = ∅
      · refine ⟨Λt, ηt, hΛt_ne, hηt_pos, hbase_mem, hΛt_props, ?_⟩
        intro h pSeq p lam hh0 hh hpSeq hp_cube _ hact
        by_contra hge
        push Not at hge
        have hpB : p ∈ B := Set.mem_iUnion₂.2 ⟨lam, (hact 0).1,
          ⟨hp_cube, h, pSeq, hh0, hh, hpSeq, hact⟩, hge⟩
        rw [hB_empty] at hpB
        simp at hpB
      · have hB_ne : B.Nonempty := Set.nonempty_iff_ne_empty.2 hB_empty
        have hcont_dist : ContinuousOn (fun p ↦ |minExponent hm p - t|) B :=
          ((continuous_minExponent hm).sub continuous_const).abs.continuousOn
        obtain ⟨p₀, hp₀B, hp₀_min⟩ := hB_compact.exists_isMinOn hB_ne hcont_dist
        have hm₀_pos : 0 < |minExponent hm p₀ - t| :=
          abs_pos.2 (sub_ne_zero.2 (hB_disj p₀ hp₀B))
        let ρt := min ηt (|minExponent hm p₀ - t| / 2)
        have hρt_pos : 0 < ρt := lt_min hηt_pos (half_pos hm₀_pos)
        refine ⟨Λt, ρt, hΛt_ne, hρt_pos, hbase_mem, fun lam hlam ↦ ?_, ?_⟩
        · obtain ⟨h1, h2, h3⟩ := hΛt_props lam hlam
          refine ⟨h1, h2, isLittleOAtZero_mono ?_ h3⟩
          have : ρt ≤ ηt := min_le_left _ _
          linarith
        · intro h pSeq p lam hh0 hh hpSeq hp_cube hmin_Ioo hact
          by_contra hge
          push Not at hge
          have hpB : p ∈ B := Set.mem_iUnion₂.2 ⟨lam, (hact 0).1,
            ⟨hp_cube, h, pSeq, hh0, hh, hpSeq, hact⟩, hge⟩
          have hle_min := hp₀_min hpB
          rw [Set.mem_Ioo] at hmin_Ioo
          have habs_lt : |minExponent hm p - t| < ρt :=
            abs_lt.2 ⟨by linarith [hmin_Ioo.1], by linarith [hmin_Ioo.2]⟩
          have hρ_le : ρt ≤ |minExponent hm p₀ - t| / 2 := min_le_right _ _
          have hle_min' : |minExponent hm p₀ - t| ≤ |minExponent hm p - t| := hle_min
          linarith
    -- Stage 4: finite interval subcover and gluing
    choose Λ_fam ρ_fam hΛ_ne hρ_pos hbase_in hΛ_prop hΛ_Ioo using
      fun (x : Set.Icc a b) ↦ hnbhd x.1 x.2
    let ρ_ext : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc a b then ρ_fam ⟨t, ht⟩ else 1
    have hρ_ext_pos : ∀ t ∈ Set.Icc a b, 0 < ρ_ext t := by
      intro t ht
      dsimp [ρ_ext]
      rw [dite_eq_left ht]
      exact hρ_pos ⟨t, ht⟩
    obtain ⟨N, t, q, hN_pos, ht_strict, ht_Icc, hq0, hqN, hq_mid, hq_sub⟩ :=
      exists_glued_cover hab hρ_ext_pos
    let famJ : ℕ → Finset (AffineLabel m) := fun j ↦
      if hj : j < N then
        (Λ_fam ⟨t j, ht_Icc j hj⟩).image fun lam ↦
          ⟨lam.slope, fun h ↦ lam.intercept h - ∑ l ∈ Finset.range j, h ^ q (l + 1)⟩
      else ∅
    let Λ_all : Finset (AffineLabel m) := (Finset.range N).biUnion famJ
    have hΛ_all_ne : Λ_all.Nonempty := by
      obtain ⟨lam₀, hlam₀⟩ := hΛ_ne ⟨t 0, ht_Icc 0 hN_pos⟩
      have h0N : 0 < N := hN_pos
      refine ⟨⟨lam₀.slope, fun h ↦ lam₀.intercept h - ∑ l ∈ Finset.range 0, h ^ q (l + 1)⟩,
        Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 h0N, ?_⟩⟩
      dsimp only [famJ]
      rw [dite_eq_left h0N]
      exact Finset.mem_image.2 ⟨lam₀, hlam₀, rfl⟩
    refine ⟨Λ_all, hΛ_all_ne, ?_, ?_⟩
    · intro lam hlam
      obtain ⟨j, hj_range, hlam_j⟩ := Finset.mem_biUnion.1 hlam
      have hj : j < N := Finset.mem_range.1 hj_range
      simp only [famJ, hj, ↓reduceDIte] at hlam_j
      obtain ⟨eta, heta, rfl⟩ := Finset.mem_image.1 hlam_j
      obtain ⟨hslope, _, hint_o⟩ := hΛ_prop ⟨t j, ht_Icc j hj⟩ eta heta
      refine ⟨hslope, ?_⟩
      have ha_lt_tρ : a < t j + ρ_fam ⟨t j, ht_Icc j hj⟩ := by
        linarith [(ht_Icc j hj).1, hρ_pos ⟨t j, ht_Icc j hj⟩]
      have hint_a : IsLittleOAtZero eta.intercept a := isLittleOAtZero_mono ha_lt_tρ.le hint_o
      have hshift_a : IsLittleOAtZero (fun h ↦ ∑ l ∈ Finset.range j, h ^ q (l + 1)) a := by
        have hsum_range : ∀ k : ℕ, k ≤ j →
            IsLittleOAtZero (fun h ↦ ∑ l ∈ Finset.range k, h ^ q (l + 1)) a := by
          intro k
          induction k with
          | zero =>
            intro _
            simp only [Finset.range_zero, Finset.sum_empty]
            exact isLittleOAtZero_zero a
          | succ k' ihk =>
            intro hk
            simp only [Finset.sum_range_succ]
            refine isLittleOAtZero_add (ihk (by omega)) (isLittleOAtZero_rpow_of_lt ?_)
            have h1 := (hq_mid k' (by omega)).1
            have h2 := (ht_Icc k' (by omega)).1
            linarith
        exact hsum_range j le_rfl
      exact isLittleOAtZero_sub hint_a hshift_a
    · intro h pSeq p lam hh0 hh hpSeq hp hact
      obtain ⟨j, hj_range, hlam_j⟩ := Finset.mem_biUnion.1 (hact 0).1
      have hj : j < N := Finset.mem_range.1 hj_range
      simp only [famJ, hj, ↓reduceDIte] at hlam_j
      obtain ⟨eta, heta, rfl⟩ := Finset.mem_image.1 hlam_j
      have hμ_ge : q j ≤ minExponent hm p := by
        by_cases hj0 : j = 0
        · subst hj0
          rw [hq0, le_minExponent_iff]
          exact fun i ↦ (hp i).1
        · by_contra hlt
          push Not at hlt
          obtain ⟨i₀, hi₀⟩ := exists_eq_minExponent hm p
          have hpi₀_lt : p i₀ < q j := by linarith
          let base_prev : AffineLabel m := ⟨fun _ ↦ t (j - 1), fun _ ↦ 0⟩
          have hbase_prev_in : base_prev ∈ Λ_fam ⟨t (j - 1), ht_Icc (j - 1) (by omega)⟩ :=
            hbase_in ⟨t (j - 1), ht_Icc (j - 1) (by omega)⟩
          let comp_prev : AffineLabel m :=
            ⟨base_prev.slope, fun r ↦ base_prev.intercept r -
              ∑ l ∈ Finset.range (j - 1), r ^ q (l + 1)⟩
          have hcomp_prev_mem : comp_prev ∈ Λ_all := by
            refine Finset.mem_biUnion.2 ⟨j - 1, Finset.mem_range.2 (by omega), ?_⟩
            simp only [famJ, show j - 1 < N by omega, ↓reduceDIte]
            exact Finset.mem_image_of_mem _ hbase_prev_in
          have hj_eq : j = (j - 1) + 1 := by omega
          have ht_gap : 0 < t j - t (j - 1) :=
            sub_pos.2 (ht_strict (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hj) (by omega))
          have hev := eventually_hPow_div_ge_of_lt hh0 hh ((tendsto_pi_nhds.1 hpSeq) i₀)
            hpi₀_lt (2 / (t j - t (j - 1)))
          have hq_lt_tρ : q j < t j + ρ_fam ⟨t j, ht_Icc j hj⟩ := by
            have h1 := (hq_mid (j - 1) (by omega)).2
            rw [← hj_eq] at h1
            have h2 := hρ_pos ⟨t j, ht_Icc j hj⟩
            linarith
          have heta_o : IsLittleOAtZero eta.intercept (q j) :=
            isLittleOAtZero_mono hq_lt_tρ.le (hΛ_prop ⟨t j, ht_Icc j hj⟩ eta heta).2.2
          have hc_tendsto := isLittleOAtZero_tendsto_div heta_o hh0 hh
          rw [eventually_atTop] at hev
          rw [Metric.tendsto_atTop] at hc_tendsto
          obtain ⟨N₁, hN₁⟩ := hev
          obtain ⟨N₂, hN₂⟩ := hc_tendsto (1 / 2) (by norm_num)
          let ν := max N₁ N₂
          have h1 := hN₁ ν (le_max_left _ _)
          have h2 := hN₂ ν (le_max_right _ _)
          rw [Real.dist_eq, sub_zero, abs_lt] at h2
          have hact_ν := (hact ν).2 comp_prev hcomp_prev_mem
          simp only [affineEval_apply, dotProduct, hPow_apply, comp_prev, base_prev] at hact_ν
          have hsum_shift :
              ∑ l ∈ Finset.range j, (h ν) ^ q (l + 1) =
                (∑ l ∈ Finset.range (j - 1), (h ν) ^ q (l + 1)) + (h ν) ^ q j := by
            conv_lhs => rw [hj_eq, Finset.sum_range_succ]
            rw [← hj_eq]
          have heta_ge_tj : ∀ i : Fin m, t j ≤ eta.slope i := by
            intro i
            have hm_eq := (hΛ_prop ⟨t j, ht_Icc j hj⟩ eta heta).2.1
            dsimp only at hm_eq
            rw [← hm_eq]
            exact minExponent_le hm eta.slope i
          have hsingle : (t j - t (j - 1)) * (h ν) ^ pSeq ν i₀ ≤
              ∑ i : Fin m, (eta.slope i - t (j - 1)) * (h ν) ^ pSeq ν i := by
            calc (t j - t (j - 1)) * (h ν) ^ pSeq ν i₀
              _ ≤ (eta.slope i₀ - t (j - 1)) * (h ν) ^ pSeq ν i₀ :=
                mul_le_mul_of_nonneg_right (by linarith [heta_ge_tj i₀])
                  (Real.rpow_nonneg (hh0 ν).le _)
              _ ≤ ∑ i : Fin m, (eta.slope i - t (j - 1)) * (h ν) ^ pSeq ν i :=
                Finset.single_le_sum
                  (f := fun i ↦ (eta.slope i - t (j - 1)) * (h ν) ^ pSeq ν i)
                  (fun i _ ↦ mul_nonneg (by linarith [heta_ge_tj i])
                    (Real.rpow_nonneg (hh0 ν).le _))
                  (Finset.mem_univ i₀)
          have hq_pos : 0 < (h ν) ^ q j := Real.rpow_pos_of_pos (hh0 ν) _
          have hsub_sum :
              ∑ i : Fin m, eta.slope i * (h ν) ^ pSeq ν i -
                ∑ i : Fin m, t (j - 1) * (h ν) ^ pSeq ν i =
                ∑ i : Fin m, (eta.slope i - t (j - 1)) * (h ν) ^ pSeq ν i := by
            rw [← Finset.sum_sub_distrib]
            simp_rw [sub_mul]
          have hraw : (t j - t (j - 1)) * (h ν) ^ pSeq ν i₀ + eta.intercept (h ν) ≤
              (h ν) ^ q j := by
            rw [hsum_shift] at hact_ν
            linarith [hact_ν, hsub_sum, hsingle]
          have hdiv_ineq :
              (t j - t (j - 1)) * ((h ν) ^ pSeq ν i₀ / (h ν) ^ q j) +
                eta.intercept (h ν) / (h ν) ^ q j ≤ 1 := by
            rw [← div_self hq_pos.ne', ← mul_div_assoc, ← add_div]
            exact div_le_div_of_nonneg_right hraw hq_pos.le
          have hmul_ge : 2 ≤ (t j - t (j - 1)) * ((h ν) ^ pSeq ν i₀ / (h ν) ^ q j) := by
            calc (2 : ℝ) = (t j - t (j - 1)) * (2 / (t j - t (j - 1))) := by
                  field_simp [ht_gap.ne']
              _ ≤ (t j - t (j - 1)) * ((h ν) ^ pSeq ν i₀ / (h ν) ^ q j) :=
                  mul_le_mul_of_nonneg_left h1 ht_gap.le
          linarith [h2.1, hdiv_ineq, hmul_ge]
      have hμ_le : minExponent hm p ≤ q (j + 1) := by
        by_cases hj1 : j + 1 = N
        · rw [hj1, hqN]
          obtain ⟨i₀, hi₀⟩ := exists_eq_minExponent hm p
          rw [← hi₀]
          exact (hp i₀).2
        · have hj1_lt : j + 1 < N := by omega
          by_contra hgt
          push Not at hgt
          have hp_gt : ∀ i : Fin m, q (j + 1) < p i :=
            fun i ↦ lt_of_lt_of_le hgt (minExponent_le hm p i)
          let base_next : AffineLabel m := ⟨fun _ ↦ t (j + 1), fun _ ↦ 0⟩
          have hbase_next_in : base_next ∈ Λ_fam ⟨t (j + 1), ht_Icc (j + 1) hj1_lt⟩ :=
            hbase_in ⟨t (j + 1), ht_Icc (j + 1) hj1_lt⟩
          let comp_next : AffineLabel m :=
            ⟨base_next.slope, fun r ↦ base_next.intercept r -
              ∑ l ∈ Finset.range (j + 1), r ^ q (l + 1)⟩
          have hcomp_next_mem : comp_next ∈ Λ_all := by
            refine Finset.mem_biUnion.2 ⟨j + 1, Finset.mem_range.2 hj1_lt, ?_⟩
            simp only [famJ, hj1_lt, ↓reduceDIte]
            exact Finset.mem_image_of_mem _ hbase_next_in
          have hq_lt_tρ : q (j + 1) < t j + ρ_fam ⟨t j, ht_Icc j hj⟩ := by
            have hq_le : q j ≤ q (j + 1) := by
              by_cases hj0 : j = 0
              · subst hj0
                rw [hq0]
                exact le_trans (ht_Icc 0 hN_pos).1 (hq_mid 0 hj1_lt).1.le
              · have h1 := (hq_mid (j - 1) (by omega)).2
                have hj_eq : j - 1 + 1 = j := by omega
                rw [hj_eq] at h1
                have h2 := (hq_mid j hj1_lt).1
                linarith
            have hmem := hq_sub j hj ⟨hq_le, le_rfl⟩
            dsimp [ρ_ext] at hmem
            rw [dite_eq_left (ht_Icc j hj)] at hmem
            exact hmem.2
          have heta_o : IsLittleOAtZero eta.intercept (q (j + 1)) :=
            isLittleOAtZero_mono hq_lt_tρ.le (hΛ_prop ⟨t j, ht_Icc j hj⟩ eta heta).2.2
          have hcomp_tendsto : Tendsto (fun ν ↦
              (∑ i : Fin m, (t (j + 1) - eta.slope i) * ((h ν) ^ pSeq ν i / (h ν) ^ q (j + 1))) -
                eta.intercept (h ν) / (h ν) ^ q (j + 1)) atTop (𝓝 0) := by
            have hsum0 : Tendsto (fun ν ↦
                ∑ i : Fin m, (t (j + 1) - eta.slope i) * ((h ν) ^ pSeq ν i / (h ν) ^ q (j + 1)))
                atTop (𝓝 0) := by
              induction (Finset.univ : Finset (Fin m)) using Finset.induction with
              | empty => simp
              | insert i s hi ihs =>
                simp only [Finset.sum_insert hi]
                have hterm : Tendsto (fun ν ↦
                    (t (j + 1) - eta.slope i) * ((h ν) ^ pSeq ν i / (h ν) ^ q (j + 1)))
                    atTop (𝓝 0) := by
                  simpa using Tendsto.const_mul (t (j + 1) - eta.slope i)
                    (tendsto_hPow_div_zero_of_gt hh0 hh ((tendsto_pi_nhds.1 hpSeq) i) (hp_gt i))
                simpa using hterm.add ihs
            simpa using hsum0.sub (isLittleOAtZero_tendsto_div heta_o hh0 hh)
          rw [Metric.tendsto_atTop] at hcomp_tendsto
          obtain ⟨N₀, hN₀⟩ := hcomp_tendsto (1 / 2) (by norm_num)
          have hN₀_spec := hN₀ N₀ le_rfl
          rw [Real.dist_eq, sub_zero, abs_lt] at hN₀_spec
          have hact_N₀ := (hact N₀).2 comp_next hcomp_next_mem
          simp only [affineEval_apply, dotProduct, hPow_apply, comp_next, base_next] at hact_N₀
          have hsum_shift :
              ∑ l ∈ Finset.range (j + 1), (h N₀) ^ q (l + 1) =
                (∑ l ∈ Finset.range j, (h N₀) ^ q (l + 1)) + (h N₀) ^ q (j + 1) :=
            Finset.sum_range_succ _ j
          have hsub_sum :
              ∑ i : Fin m, t (j + 1) * (h N₀) ^ pSeq N₀ i -
                ∑ i : Fin m, eta.slope i * (h N₀) ^ pSeq N₀ i =
                ∑ i : Fin m, (t (j + 1) - eta.slope i) * (h N₀) ^ pSeq N₀ i := by
            rw [← Finset.sum_sub_distrib]
            simp_rw [sub_mul]
          have hq_pos : 0 < (h N₀) ^ q (j + 1) := Real.rpow_pos_of_pos (hh0 N₀) _
          have hraw : (h N₀) ^ q (j + 1) ≤
              (∑ i : Fin m, (t (j + 1) - eta.slope i) * (h N₀) ^ pSeq N₀ i) -
                eta.intercept (h N₀) := by
            linarith [hact_N₀, hsum_shift, hsub_sum]
          have hdiv_ge_one : 1 ≤
              (∑ i : Fin m, (t (j + 1) - eta.slope i) *
                ((h N₀) ^ pSeq N₀ i / (h N₀) ^ q (j + 1))) -
                eta.intercept (h N₀) / (h N₀) ^ q (j + 1) := by
            rw [← div_self hq_pos.ne']
            simp_rw [div_eq_mul_inv, ← mul_assoc]
            rw [← Finset.sum_mul, ← sub_mul, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_right hraw hq_pos.le
          linarith [hN₀_spec.2]
      have hμ_in_Ioo : minExponent hm p ∈
          Set.Ioo (t j - ρ_fam ⟨t j, ht_Icc j hj⟩) (t j + ρ_fam ⟨t j, ht_Icc j hj⟩) := by
        have hmem := hq_sub j hj ⟨hμ_ge, hμ_le⟩
        dsimp [ρ_ext] at hmem
        rw [dite_eq_left (ht_Icc j hj)] at hmem
        exact hmem
      refine hΛ_Ioo ⟨t j, ht_Icc j hj⟩ h pSeq p eta hh0 hh hpSeq hp hμ_in_Ioo fun ν ↦ ?_
      refine ⟨heta, fun eta₂ heta₂ ↦ ?_⟩
      let lam₂ : AffineLabel m :=
        ⟨eta₂.slope, fun r ↦ eta₂.intercept r - ∑ l ∈ Finset.range j, r ^ q (l + 1)⟩
      have hlam₂_mem : lam₂ ∈ Λ_all := by
        refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ?_⟩
        simp only [famJ, hj, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ heta₂
      have hcomp := (hact ν).2 lam₂ hlam₂_mem
      simp only [affineEval_apply] at hcomp ⊢
      linarith

/-- Uniform active-label bound on `[a, b]^m` (Corollary 3.13): there exist a finite nonempty
label family `Λ` and `h₀ > 0` such that for every `0 < h < h₀` and every `p ∈ [a, b]^m`, each
label active at `h^p` satisfies `‖p - r_λ‖ < E(r_λ)`. -/
theorem uniform_active_label_bound {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    (E : (Fin m → ℝ) → ℝ) (hE : ∀ u ∈ closedCube a b, 0 < E u) :
    ∃ (Λ : Finset (AffineLabel m)) (h₀ : ℝ),
      Λ.Nonempty ∧ 0 < h₀ ∧
      (∀ lam ∈ Λ, lam.slope ∈ closedCube a b ∧ IsLittleOAtZero lam.intercept a) ∧
      ∀ (h : ℝ), 0 < h → h < h₀ → ∀ p ∈ closedCube a b, ∀ lam : AffineLabel m,
        IsActiveLabel Λ lam h (hPow h p) → ‖p - lam.slope‖ < E lam.slope := by
  obtain ⟨Λ, hΛ_ne, hΛ_prop, hΛ_seq⟩ := exists_affine_approx_family m hm a b hab E hE
  have hh₀_ex : ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (h : ℝ), 0 < h → h < h₀ → ∀ p ∈ closedCube a b, ∀ lam : AffineLabel m,
        IsActiveLabel Λ lam h (hPow h p) → ‖p - lam.slope‖ < E lam.slope := by
    by_contra hno
    push Not at hno
    have hex_bad : ∀ ν : ℕ, ∃ (h : ℝ) (p : Fin m → ℝ) (lam : AffineLabel m),
        0 < h ∧ h < 1 / ((ν : ℝ) + 1) ∧ p ∈ closedCube a b ∧
        IsActiveLabel Λ lam h (hPow h p) ∧ E lam.slope ≤ ‖p - lam.slope‖ := by
      intro ν
      obtain ⟨h, hh0, hh_lt, p, hp, lam, hact, hge⟩ := hno (1 / ((ν : ℝ) + 1)) (by positivity)
      exact ⟨h, p, lam, hh0, hh_lt, hp, hact, hge⟩
    choose hSeq pSeq lamSeq hh0 hh_lt hp_cube hact_seq hge_seq using hex_bad
    obtain ⟨⟨lam, hlam_in⟩, hinf⟩ := Finite.exists_infinite_fiber (fun ν ↦
      (⟨lamSeq ν, And.left (hact_seq ν)⟩ : {x // x ∈ Λ}))
    have hinf_nat : ∀ N : ℕ, ∃ ν ≥ N, lamSeq ν = lam := by
      intro N
      obtain ⟨ν, hν_mem, hν_gt⟩ := (Set.infinite_coe_iff.1 hinf).exists_gt N
      have hν_eq : (⟨lamSeq ν, And.left (hact_seq ν)⟩ : {x // x ∈ Λ}) = ⟨lam, hlam_in⟩ :=
        Set.mem_singleton_iff.1 hν_mem
      exact ⟨ν, hν_gt.le, congrArg Subtype.val hν_eq⟩
    let φ₁ : ℕ → ℕ := Nat.rec (Classical.choose (hinf_nat 0)) fun k prev ↦
      Classical.choose (hinf_nat (prev + 1))
    have hφ₁_strict : StrictMono φ₁ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hinf_nat (φ₁ k + 1))).1
    have hφ₁_lam : ∀ k : ℕ, lamSeq (φ₁ k) = lam := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hinf_nat 0)).2
      | succ k => exact (Classical.choose_spec (hinf_nat (φ₁ k + 1))).2
    obtain ⟨p, hp_mem, φ₂, hφ₂_strict, hp_sub_lim⟩ :=
      (isCompact_closedCube a b).tendsto_subseq (fun k ↦ hp_cube (φ₁ k))
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have hψ_strict : StrictMono ψ := hφ₁_strict.comp hφ₂_strict
    have hh_sub_lim : Tendsto (fun n ↦ hSeq (ψ n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh0 (ψ n))]
      have hψ_ge : n ≤ ψ n := hψ_strict.id_le n
      have hpos : (0 : ℝ) < (ψ n : ℝ) + 1 := by positivity
      have h1 : 1 / ((ψ n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        have hN_le : (N : ℝ) ≤ (ψ n : ℝ) := Nat.cast_le.2 (le_trans hn hψ_ge)
        have h1_lt : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
        nlinarith
      exact lt_trans (hh_lt (ψ n)) h1
    have hlt_lim := hΛ_seq (fun n ↦ hSeq (ψ n)) (fun n ↦ pSeq (ψ n)) p lam
      (fun n ↦ hh0 (ψ n)) hh_sub_lim hp_sub_lim hp_mem
      (fun n ↦ hφ₁_lam (φ₂ n) ▸ hact_seq (ψ n))
    have hge_lim : E lam.slope ≤ ‖p - lam.slope‖ := by
      have hcont : Tendsto (fun n ↦ ‖pSeq (ψ n) - lam.slope‖) atTop (𝓝 ‖p - lam.slope‖) :=
        (hp_sub_lim.sub tendsto_const_nhds).norm
      exact ge_of_tendsto' hcont fun n ↦ by
        have h1 := hge_seq (ψ n)
        dsimp [ψ] at h1
        rw [hφ₁_lam (φ₂ n)] at h1
        exact h1
    linarith
  obtain ⟨h₀, hh₀_pos, hh₀_spec⟩ := hh₀_ex
  exact ⟨Λ, h₀, hΛ_ne, hh₀_pos, hΛ_prop, hh₀_spec⟩

/-- Uniform affine approximation on `[-1, 1]^d` (Proposition 3.5): for any `d ≥ 1` and any
strictly positive tolerance function `E : ℝ^d → ℝ`, there exist `n ≥ 1`, directions
`r_1, ..., r_n ∈ ℝ^d`, intercept functions `c_1, ..., c_n : ℝ → ℝ`, and `h_0 > 0` such that for
every `h ∈ (0, h_0)`, every `p ∈ ℝ^d` with `‖p‖ ≤ 1`, and every active index `j` at `h^p`,
`‖p - r_j‖ < E(r_j)`. -/
theorem uniform_affine_approximation {d : ℕ} (hd : 1 ≤ d)
    (E : (Fin d → ℝ) → ℝ) (hE : ∀ r : Fin d → ℝ, 0 < E r) :
    ∃ (n : ℕ) (r : Fin n → Fin d → ℝ) (c : Fin n → ℝ → ℝ) (h₀ : ℝ),
      1 ≤ n ∧ 0 < h₀ ∧
      ∀ (h : ℝ), 0 < h → h < h₀ → ∀ (p : Fin d → ℝ), ‖p‖ ≤ 1 →
        ∀ j : Fin n,
          (∀ k : Fin n, dotProduct (r j) (hPow h p) + c j h ≤
            dotProduct (r k) (hPow h p) + c k h) →
          ‖p - r j‖ < E (r j) := by
  obtain ⟨Λ, h₀, hΛ_ne, hh₀_pos, _, hunif⟩ :=
    uniform_active_label_bound hd (by norm_num : (-1 : ℝ) < 1) E (fun u _ ↦ hE u)
  let n := Λ.card
  have hn_pos : 1 ≤ n := Finset.card_pos.2 hΛ_ne
  let equiv := Λ.equivFin
  let r : Fin n → Fin d → ℝ := fun j ↦ (equiv.symm j).1.slope
  let c : Fin n → ℝ → ℝ := fun j ↦ (equiv.symm j).1.intercept
  refine ⟨n, r, c, h₀, hn_pos, hh₀_pos, fun h hh0 hhh₀ p hp j hj_min ↦ ?_⟩
  have hp_cube : p ∈ closedCube (-1) 1 := by
    rw [mem_closedCube]
    intro i
    have hpi : |p i| ≤ 1 := (norm_le_pi_norm p i).trans hp
    exact abs_le.1 hpi
  have hact : IsActiveLabel Λ (equiv.symm j).1 h (hPow h p) := by
    refine ⟨(equiv.symm j).2, fun eta heta ↦ ?_⟩
    have hle := hj_min (equiv ⟨eta, heta⟩)
    simpa [r, c] using hle
  exact hunif h hh0 hhh₀ p hp_cube (equiv.symm j).1 hact

end

end Papers.arxiv_2610_30808
