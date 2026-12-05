module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21122.Algorithm
public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.Contrast
public import Papers.arxiv_2608_21122.DiscreteToolkit
public import Papers.arxiv_2608_21122.GridConstants
public import Papers.arxiv_2608_21122.GridPopulation
public import Papers.arxiv_2608_21122.GridProfile
public import Papers.arxiv_2608_21122.SampleTransfer
public import Papers.arxiv_2608_21122.WindowLocalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Grid Transfer, No Detection, and Grid Localization for LABS-Grid

This module formalizes the sample-to-population grid tracking lemmas, grid admissibility on
tracking windows, grid no-detection (`lem:gnodet`), node-level grid detection and localization
(`lem:gloc`), and tracking-independent one-kink re-test localization (`lem:grt`) for LABS-Grid.

## Main declarations

- `gridTrack_rescaled`: sample grid points track rescaled population grid points
  (`\eqref{eq:gridtrack}`).
- `admissibleGridPairs_eq_gridIndexPairs_of_tracks`: every ordered grid pair is admissible on a
  sufficiently large tracking window.
- `grid_no_detection`, `grid_no_detection_of_affine`: Lemma S4.1 (`\ref{lem:gnodet}`).
- `gridRetestLocConst`, `gridTreeTransferZero`, `gridTreeTransferLip`, `gridNodeLocConst`:
  grid transfer and node localization constants.
- `grid_detection_and_localization`: Lemma S4.2 (`\ref{lem:gloc}`).
- `grid_retest_localization`: Lemma S4.3 (`\ref{lem:grt}`).

## Source correspondence

Formalizes Supplement Section S4.3 (`\eqref{eq:gridtrack}`, Lemmas `\ref{lem:gnodet}`,
`\ref{lem:gloc}`, `\ref{lem:grt}`) of Piotr Fryzlewicz, *"LABS: Extending the scope of binary
segmentation via a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open scoped Topology

section GridTrackingAndAdmissibility

private lemma plCandidateSet_nonempty_iff (u v : ℕ) :
    (plCandidateSet u v).Nonempty ↔ v - u ≥ 3 := by
  rw [plCandidateSet_def, Finset.nonempty_Icc]; omega

/-- Sample grid points track rescaled population grid points at scale $C_\star + 1$: if
$(s, e]$ tracks $(\alpha, \beta)$ at scale $C_\star$, $s \le e$, $0 \le \alpha < \beta \le 1$,
$M \ge 2$, and $n \ge 3$, then every sample grid point $g_i$ satisfies
$|g_i - n \gamma_i| \le (C_\star + 1)\bar r_n$ and every ordered pair $(i, j) \in \mathcal{P}_M$
induces a tracking sub-window $(g_i, g_j]$ for $(\gamma_i, \gamma_j)$ at scale $C_\star + 1$. -/
theorem gridTrack_rescaled {n M s e : ℕ} {Cstar α β : ℝ}
    (hM : 2 ≤ M) (hn : 3 ≤ n) (hse : s ≤ e) (_hα0 : 0 ≤ α) (hαβ : α < β) (_hβ1 : β ≤ 1)
    (htr : TracksWindow n Cstar α β s e) :
    (∀ i : Fin M,
      |(gridPoint s e M i : ℝ) - (n : ℝ) * rescaledGridPoint α β M i| ≤ (Cstar + 1) * rBar n) ∧
      ∀ p ∈ gridIndexPairs M,
        TracksWindow n (Cstar + 1) (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2)
          (gridPoint s e M p.1) (gridPoint s e M p.2) := by
  have htr_u := (TracksWindow_def n Cstar α β s e).mp htr
  have hr1 : (1 : ℝ) ≤ rBar n :=
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))).trans (sqrt_le_rBar hn)
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  have hpoint : ∀ i : Fin M,
      |(gridPoint s e M i : ℝ) - (n : ℝ) * rescaledGridPoint α β M i| ≤
        (Cstar + 1) * rBar n := fun i ↦ by
    set w : ℝ := (i.1 : ℝ) / ((M - 1 : ℕ) : ℝ)
    have hw0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) hM1_pos.le
    have hw1 : w ≤ 1 := (div_le_one hM1_pos).mpr (by exact_mod_cast (by omega : i.1 ≤ M - 1))
    set x : ℝ := (s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - (s : ℝ)) / ((M - 1 : ℕ) : ℝ)
    have hdiff : x - (n : ℝ) * rescaledGridPoint α β M i =
        (1 - w) * ((s : ℝ) - (n : ℝ) * α) + w * ((e : ℝ) - (n : ℝ) * β) := by
      dsimp only [x, w]; rw [rescaledGridPoint_def]; field_simp [hM1_pos.ne']; ring
    have hx_err : |x - (n : ℝ) * rescaledGridPoint α β M i| ≤ Cstar * rBar n := by
      rw [hdiff]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1), abs_of_nonneg hw0]
      linarith [mul_le_mul_of_nonneg_left htr_u.1 (sub_nonneg.mpr hw1),
        mul_le_mul_of_nonneg_left htr_u.2.1 hw0]
    have htri := abs_add_le ((gridPoint s e M i : ℝ) - x)
      (x - (n : ℝ) * rescaledGridPoint α β M i)
    rw [sub_add_sub_cancel] at htri
    linarith [abs_gridPoint_sub_le s e M hse i,
      show (Cstar + 1) * rBar n = Cstar * rBar n + rBar n by ring]
  have hleft : ∀ i : Fin M, rescaledGridPoint α β M i = 0 → gridPoint s e M i = 0 := by
    intro i hi; rw [rescaledGridPoint_def] at hi
    have hterm_nn : 0 ≤ (i.1 : ℝ) * (β - α) / ((M - 1 : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hαβ).le) hM1_pos.le
    have hi0 : i.1 = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp
      ((div_eq_zero_iff.mp (by linarith)).resolve_right hM1_pos.ne')).resolve_right
        (sub_pos.mpr hαβ).ne')
    rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, gridPoint_zero s e M (by omega)]
    exact htr_u.2.2.1 (by linarith)
  have hright : ∀ i : Fin M, rescaledGridPoint α β M i = 1 → gridPoint s e M i = n := by
    intro i hi; rw [rescaledGridPoint_def] at hi; have hi_lt : i.1 < M := i.2
    have hrew : α + (i.1 : ℝ) * (β - α) / ((M - 1 : ℕ) : ℝ) =
        β - ((M - 1 - i.1 : ℕ) : ℝ) * (β - α) / ((M - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : i.1 ≤ M - 1)]; field_simp [hM1_pos.ne']; ring
    rw [hrew] at hi
    have hterm_nn : 0 ≤ ((M - 1 - i.1 : ℕ) : ℝ) * (β - α) / ((M - 1 : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hαβ).le) hM1_pos.le
    have hm1 : M - 1 - i.1 = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp
      (by linarith)).resolve_right hM1_pos.ne')).resolve_right (sub_pos.mpr hαβ).ne')
    have hi_eq : i.1 = M - 1 := by omega
    rw [show i = ⟨M - 1, by omega⟩ from Fin.ext hi_eq, gridPoint_last s e M hM]
    exact htr_u.2.2.2 (by linarith)
  refine ⟨hpoint, fun p _ ↦ ?_⟩
  rw [TracksWindow_def]; exact ⟨hpoint p.1, hpoint p.2, hleft p.1, hright p.2⟩

/-- Whenever every ordered grid pair has continuum width at least $\kappa$ and
$2(C_\star + 1)\bar r_n + 3 \le \kappa n$, every ordered pair in `gridIndexPairs M` is
admissible on the tracking window $(s, e]$. -/
theorem admissibleGridPairs_eq_gridIndexPairs_of_tracks {n M s e : ℕ} {Cstar α β κ : ℝ}
    (hM : 2 ≤ M) (hn : 3 ≤ n) (hse : s ≤ e) (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (htr : TracksWindow n Cstar α β s e)
    (hκ_len : ∀ p ∈ gridIndexPairs M,
      κ ≤ rescaledGridPoint α β M p.2 - rescaledGridPoint α β M p.1)
    (hsep : 2 * ((Cstar + 1) * rBar n) + 3 ≤ κ * (n : ℝ)) :
    admissibleGridPairs plCandidateSet s e M = gridIndexPairs M := by
  have htr_all := (gridTrack_rescaled hM hn hse hα0 hαβ hβ1 htr).2; ext p
  rw [mem_admissibleGridPairs_of_gap_three plCandidateSet plCandidateSet_nonempty_iff,
    mem_gridIndexPairs]
  refine ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, ?_⟩⟩
  have hgp_le := gridPoint_mono s e M hse hp.le
  have htr_p := (TracksWindow_def n (Cstar + 1) _ _ _ _).mp (htr_all p (mem_gridIndexPairs.mpr hp))
  have hlen := mul_le_mul_of_nonneg_right (hκ_len p (mem_gridIndexPairs.mpr hp))
    (Nat.cast_nonneg n)
  have hdiff_real : (3 : ℝ) ≤ (gridPoint s e M p.2 : ℝ) - (gridPoint s e M p.1 : ℝ) := by
    linarith [(abs_le.mp htr_p.1).2, (abs_le.mp htr_p.2.1).1,
      show (n : ℝ) * (rescaledGridPoint α β M p.2 - rescaledGridPoint α β M p.1) =
        (n : ℝ) * rescaledGridPoint α β M p.2 - (n : ℝ) * rescaledGridPoint α β M p.1 by ring]
  rw [← Nat.cast_sub hgp_le] at hdiff_real; exact_mod_cast hdiff_real

end GridTrackingAndAdmissibility

section GridNoDetection

private lemma le_of_mem_gridCandidateSet {M s e b : ℕ}
    (hb : b ∈ gridCandidateSet plCandidateSet M s e) : s ≤ e := by
  obtain ⟨p, hp, hbp⟩ := Finset.mem_biUnion.mp hb; rw [mem_admissibleGridPairs] at hp
  have hgp := Finset.mem_Ioo.mp (plCandidateSet_subset_Ioo _ _ hbp)
  by_contra hlt_se; push Not at hlt_se; have hM2 : 2 ≤ M := by omega
  have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hes : (e : ℝ) - (s : ℝ) ≤ 0 := (sub_neg.mpr (Nat.cast_lt.mpr hlt_se)).le
  have hmul := mul_le_mul_of_nonpos_right (Nat.cast_lt.mpr hp.1).le hes
  have hcoord : (s : ℝ) + (p.2.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) ≤
      (s : ℝ) + (p.1.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) := by
    linarith [div_le_div_of_nonneg_right hmul hM1pos.le]
  have hround : round ((s : ℝ) + (p.2.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ)) ≤
      round ((s : ℝ) + (p.1.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ)) := by
    rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)
  have hgp_le : gridPoint s e M p.2 ≤ gridPoint s e M p.1 := by
    change (round _).toNat ≤ (round _).toNat; omega
  omega

private lemma edgeDist_mono_sub {s g₁ g₂ e τ : ℕ} (h1 : s ≤ g₁) (h2 : g₂ ≤ e) :
    edgeDist g₁ g₂ τ ≤ edgeDist s e τ := by
  by_cases hτ : τ ∈ plCandidateSet g₁ g₂
  · have hτ' := mem_plCandidateSet.mp hτ
    rw [edgeDist_of_mem hτ, edgeDist_of_mem (mem_plCandidateSet.mpr ⟨by omega, by omega⟩)]
    exact min_le_min (by omega) (by omega)
  · rw [edgeDist_eq_zero_of_notMem hτ]; exact Nat.zero_le _

/-- Lemma S4.1 (`lem:gnodet`): On $E_n$, if every kink lies within edge distance
$C_\star \bar r_n + 2$ of the boundary of $(s, e]$ and $\lambda \ge (1 + \eta)\sigma\sqrt{8\log n}$,
then the pooled grid contrast on $(s, e]$ is strictly below $\lambda$ and `labsGrid` returns
$\emptyset$. -/
theorem grid_no_detection {N : ℕ} (d : Fin N → ℝ)
    {dBar Cstar η : ℝ} {σ : NNReal}
    (hdB : ∀ j, |d j| ≤ dBar) (hC : 0 ≤ Cstar) (hη : 0 < η) (hσ : 0 < (σ : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {τ : Fin N → ℕ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
      ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N τ θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ M R s e : ℕ, e ≤ n →
      (∀ j, (edgeDist s e (τ j) : ℝ) ≤ Cstar * rBar n + 2) →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      (∀ b ∈ gridCandidateSet plCandidateSet M s e,
        gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) M s e b < lam) ∧
        labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e lam M R = ∅ := by
  obtain ⟨n₀, hn₀⟩ := no_detection_of_small_edgeDist d hdB hC hη hσ
  refine ⟨n₀, fun n hn Ω ε ω f τ θ₁ θ₂ hω hf hd M R s e he hEdge lam hlam ↦ ?_⟩
  set C_obs := linContrast (fun t ↦ f t + ε t ω)
  have hlt_all : ∀ b ∈ gridCandidateSet plCandidateSet M s e,
      gridContrast plCandidateSet C_obs M s e b < lam := fun b hb ↦ by
    have hse := le_of_mem_gridCandidateSet hb
    obtain ⟨p, _, hbp, hceq⟩ := exists_eq_gridContrast plCandidateSet C_obs M s e b hb; rw [hceq]
    exact (hn₀ n hn hω hf hd (gridPoint s e M p.1) (gridPoint s e M p.2)
      ((gridPoint_le_e s e M hse p.2).trans he) (fun j ↦ (Nat.cast_le.mpr
        (edgeDist_mono_sub (s_le_gridPoint s e M hse p.1)
          (gridPoint_le_e s e M hse p.2))).trans (hEdge j)) lam hlam).1 b hbp
  refine ⟨hlt_all, ?_⟩
  rw [labsGrid_eq plCandidateSet C_obs
    (fun u v b hb ↦ Finset.mem_Ioo.mp (plCandidateSet_subset_Ioo u v hb))]
  cases hgs : gridSearch plCandidateSet C_obs M s e with
  | none => rfl
  | some p =>
      rcases p with ⟨bHat, W⟩
      obtain ⟨hbHat, hW⟩ := gridSearch_some_mem plCandidateSet C_obs M s e bHat W hgs
      dsimp only; exact ite_eq_right (not_lt.mpr (hW ▸ (hlt_all bHat hbHat).le))

/-- Affine ($N = 0$) specialization of Lemma S4.1 (`lem:gnodet`). -/
theorem grid_no_detection_of_affine {η : ℝ} {σ : NNReal} (hη : 0 < η) (hσ : 0 < (σ : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {θ₁ θ₂ : Fin 1 → ℝ},
      ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n 0 Fin.elim0 θ₁ θ₂ →
      ∀ M R s e : ℕ, e ≤ n →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      (∀ b ∈ gridCandidateSet plCandidateSet M s e,
        gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) M s e b < lam) ∧
        labsGrid plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e lam M R = ∅ := by
  obtain ⟨n₀, hn₀⟩ := grid_no_detection (N := 0) Fin.elim0
    (dBar := 0) (Cstar := 0) (σ := σ) (fun j ↦ Fin.elim0 j) le_rfl hη hσ
  exact ⟨n₀, fun n hn Ω ε ω f θ₁ θ₂ hω hf M R s e he lam hlam ↦
    hn₀ n hn hω hf (fun j ↦ Fin.elim0 j) M R s e he (fun j ↦ Fin.elim0 j) lam hlam⟩

end GridNoDetection

section SubwindowAmplitudeAndReduction

private lemma exists_nat_rBar_le_mul_gt (A B c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ A * rBar n + B ≤ c * (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 * max A 0 + max B 0) / c + 1)
  refine ⟨max 4 (M ^ 4), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hrBar : rBar n ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [rBar_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hlog hn_pos.le
    have h2 : (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
      rw [show (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hn_pos]; norm_num
    have hle := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2)
    linarith [show (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) =
      4 * ((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) by ring]
  have hq : (M : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]; norm_num
    exact_mod_cast (le_max_right 4 (M ^ 4)).trans hn
  have hc_bound : 2 * max A 0 + max B 0 ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    linarith [(div_le_iff₀ hc).mp
      (show (2 * max A 0 + max B 0) / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) by linarith)]
  have hA := (mul_le_mul_of_nonneg_right (le_max_left A 0) (rBar_nonneg n)).trans
    (mul_le_mul_of_nonneg_left hrBar (le_max_right A 0))
  have hB : B ≤ max B 0 * (n : ℝ) ^ (3 / 4 : ℝ) :=
    (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right B 0)
      (Real.one_le_rpow hn1 (by norm_num)))
  have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc A * rBar n + B ≤ (2 * max A 0 + max B 0) * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith
    _ ≤ (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hc_bound (by positivity)
    _ = c * (n : ℝ) := by rw [mul_assoc, hmul]

private lemma exists_nat_sqrt_ge_gt (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ B ≤ Real.sqrt (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max B 0)
  refine ⟨max 4 (M ^ 2), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  exact (le_max_left B 0).trans (hM.trans ((Real.le_sqrt (Nat.cast_nonneg M)
    (Nat.cast_nonneg n)).mpr (by exact_mod_cast (le_max_right 4 (M ^ 2)).trans hn)))

private lemma exists_nat_sqrt_log_lt_sqrt_gt (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * Real.sqrt (Real.log (n : ℝ)) < ε * Real.sqrt (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_rBar_le_mul_gt (max C 0) 0 (ε / 2) (by positivity)
  refine ⟨max n₀ 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbound := (hn₀ n ((le_max_left _ _).trans hn)).2
  rw [add_zero, rBar_def, Real.sqrt_mul hn_pos.le] at hbound
  have hC := mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg (Real.log (n : ℝ)))
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul : max C 0 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (n : ℝ) ≤
      (ε / 2) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.mul_self_sqrt hn_pos.le]; linarith
  nlinarith [mul_pos (half_pos hε) hsn]

private lemma exists_nat_small_regime_lt_gt (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      C * (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) < ε := by
  have hconst : signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    rw [Real.one_rpow, mul_one, mul_one]; exact signalStrengthUpperConst_pos.ne'
  have hscaled := (tendsto_signalStrength_small_regime_bound 1 1).const_mul
    (C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ)))
  rw [mul_zero] at hscaled
  exact Filter.eventually_atTop.mp ((hscaled.congr fun n ↦ by
    rw [show (C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
        (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ) *
          (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) =
        ((C / (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
          (signalStrengthUpperConst * 1 * (1 : ℝ) ^ (3 / 2 : ℝ))) *
          (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) by ring,
      div_mul_cancel₀ _ hconst]).eventually (gt_mem_nhds hε))

private lemma unitRatio_small_left {p w : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hw0 : 0 < w) (hw_half : w ≤ 1 / 2) (hwp : w ≤ p) :
    |unitGram p w / Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3)| ≤ 5 * Real.sqrt w := by
  rw [unitGram_def, max_eq_right (sub_nonpos.mpr hwp),
    show (0 : ℝ) ^ 3 / 6 = 0 by norm_num, add_zero]
  have h1p : (1 - p) ^ 2 ≤ 1 := by nlinarith
  have hlin : |2 * w * p + w - 3 * p| ≤ 6 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hnum : |-w ^ 2 * (1 - p) ^ 2 * (2 * w * p + w - 3 * p) / 6| ≤ w ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg w),
      abs_of_nonneg (sq_nonneg (1 - p)), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc w ^ 2 * (1 - p) ^ 2 * |2 * w * p + w - 3 * p| / 6
        ≤ w ^ 2 * 1 * 6 / 6 := by gcongr
      _ = w ^ 2 := by ring
  have hden_sq : w ^ 3 / 25 ≤ w ^ 3 * (1 - w) ^ 3 / 3 := by
    have hc : (1 / 8 : ℝ) ≤ (1 - w) ^ 3 := by nlinarith
    have h1 : w ^ 3 / 24 ≤ w ^ 3 * (1 - w) ^ 3 / 3 := by nlinarith [pow_nonneg hw0.le 3]
    linarith [pow_nonneg hw0.le 3]
  have hden_lo : w * Real.sqrt w / 5 ≤ Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3) := by
    rw [show w * Real.sqrt w / 5 = Real.sqrt (w ^ 3 / 25) by
      rw [Real.sqrt_div (by positivity), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), show w ^ 3 = w ^ 2 * w by ring, Real.sqrt_mul (sq_nonneg w),
        Real.sqrt_sq hw0.le]]
    exact Real.sqrt_le_sqrt hden_sq
  have hden_pos : 0 < w * Real.sqrt w / 5 :=
    div_pos (mul_pos hw0 (Real.sqrt_pos.mpr hw0)) (by norm_num)
  rw [abs_div, abs_of_pos (hden_pos.trans_le hden_lo)]
  have hsw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw0).ne'
  refine (div_le_div₀ (by positivity) hnum hden_pos hden_lo).trans_eq ?_
  calc w ^ 2 / (w * Real.sqrt w / 5) = 5 * (Real.sqrt w * Real.sqrt w) / Real.sqrt w := by
        rw [Real.mul_self_sqrt hw0.le]; field_simp [hw0.ne']
    _ = 5 * Real.sqrt w := by field_simp [hsw]

private lemma popProfileSubset_unif_le_popAmplitude_add {N : ℕ} (q d : Fin N → ℝ)
    {γ₁ γ₂ κ ε : ℝ} (hγ0 : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hγ1 : γ₂ ≤ 1) (hκ : 0 < κ) (hε : 0 < ε)
    (hInt : ∀ j ∈ popLiveKinks q γ₁ γ₂, γ₁ + κ ≤ q j ∧ q j ≤ γ₂ - κ) :
    ∃ δ > 0, ∀ α' β' : ℝ, |α' - γ₁| < δ → |β' - γ₂| < δ →
      α' < β' ∧ ∀ v ∈ Set.Ioo α' β',
        |popProfileSubset q d (popLiveKinks q γ₁ γ₂) α' β' v| ≤
          popAmplitude q d γ₁ γ₂ + ε := by
  set V := popLiveKinks q γ₁ γ₂
  set S_d : ℝ := max (∑ j ∈ V, |d j|) 1
  have hSd_pos : 0 < S_d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set η₀ : ℝ := min (κ / 4) (min (1 / 4) ((ε / (20 * S_d)) ^ 2))
  have hη₀_pos : 0 < η₀ :=
    lt_min (by positivity) (lt_min (by norm_num) (sq_pos_of_pos (by positivity)))
  have hη₀_quarter : η₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀_eps : 20 * S_d * Real.sqrt η₀ ≤ ε := by
    have hsq : Real.sqrt η₀ ≤ ε / (20 * S_d) := by
      have h1 : Real.sqrt η₀ ≤ Real.sqrt ((ε / (20 * S_d)) ^ 2) :=
        Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))
      rwa [Real.sqrt_sq (by positivity)] at h1
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hSd_pos.ne'])
  set δ₁ : ℝ := min (κ / 4) ((γ₂ - γ₁) / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by linarith)
  let Kset : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Icc (γ₁ - δ₁) (γ₁ + δ₁) ×ˢ Set.Icc (γ₂ - δ₁) (γ₂ + δ₁)) ×ˢ Set.Icc η₀ (1 - η₀)
  let F : (ℝ × ℝ) × ℝ → ℝ := fun z ↦
    |popProfileSubset q d V z.1.1 z.1.2 (z.1.1 + z.2 * (z.1.2 - z.1.1))|
  have hF_cont : ContinuousOn F Kset := fun z hz ↦ by
    have hx12 : z.1.1 < z.1.2 := by
      linarith [hz.1.1.2, hz.1.2.1, min_le_right (κ / 4) ((γ₂ - γ₁) / 4)]
    have hVz : ∀ j ∈ V, z.1.1 < q j ∧ q j < z.1.2 := fun j hj ↦ by
      have h1 := min_le_left (κ / 4) ((γ₂ - γ₁) / 4)
      exact ⟨by linarith [(hInt j hj).1, hz.1.1.2], by linarith [(hInt j hj).2, hz.1.2.1]⟩
    have hvz : z.1.1 + z.2 * (z.1.2 - z.1.1) ∈ Set.Ioo z.1.1 z.1.2 :=
      ⟨by nlinarith [hη₀_pos.trans_le hz.2.1], by nlinarith [hz.2.2]⟩
    have hcomp : ContinuousAt (fun u : (ℝ × ℝ) × ℝ ↦
        popProfileSubset q d V u.1.1 u.1.2 (u.1.1 + u.2 * (u.1.2 - u.1.1))) z :=
      ContinuousAt.comp (f := fun u : (ℝ × ℝ) × ℝ ↦
          ((u.1.1, u.1.2), u.1.1 + u.2 * (u.1.2 - u.1.1)))
        (popProfileSubset_continuousAt_triple q d V hx12 hVz hvz) (by fun_prop)
    exact hcomp.abs.continuousWithinAt
  obtain ⟨δ₂, hδ₂_pos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hF_cont) ε hε
  refine ⟨min δ₁ (min δ₂ (1 / 4)), lt_min hδ₁_pos (lt_min hδ₂_pos (by norm_num)),
    fun α' β' hα' hβ' ↦ ?_⟩
  have hδ_le1 : min δ₁ (min δ₂ (1 / 4)) ≤ δ₁ := min_le_left _ _
  have hδ_le2 : min δ₁ (min δ₂ (1 / 4)) ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le14 : min δ₁ (min δ₂ (1 / 4)) ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hα'1 := hα'.le.trans hδ_le1; have hβ'1 := hβ'.le.trans hδ_le1
  have hlt' : α' < β' := by
    linarith [(abs_le.mp hα'1).2, (abs_le.mp hβ'1).1, min_le_right (κ / 4) ((γ₂ - γ₁) / 4)]
  refine ⟨hlt', fun v hv ↦ ?_⟩
  have hden' : 0 < β' - α' := sub_pos.mpr hlt'
  set w : ℝ := (v - α') / (β' - α')
  have hw0 : 0 < w := div_pos (sub_pos.mpr hv.1) hden'
  have hw1 : w < 1 := (div_lt_one hden').mpr (sub_lt_sub_right hv.2 α')
  by_cases hmid : w ∈ Set.Icc η₀ (1 - η₀)
  · have hγ_box : (γ₁, γ₂) ∈ Set.Icc (γ₁ - δ₁) (γ₁ + δ₁) ×ˢ Set.Icc (γ₂ - δ₁) (γ₂ + δ₁) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hu := hunif ((α', β'), w)
      ⟨⟨⟨by linarith [(abs_le.mp hα'1).1], by linarith [(abs_le.mp hα'1).2]⟩,
        ⟨by linarith [(abs_le.mp hβ'1).1], by linarith [(abs_le.mp hβ'1).2]⟩⟩, hmid⟩
      ((γ₁, γ₂), w) ⟨hγ_box, hmid⟩
      (by rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
          exact max_lt (max_lt (hα'.trans_le hδ_le2) (hβ'.trans_le hδ_le2)) hδ₂_pos)
    rw [Real.dist_eq] at hu
    have hF1 : F ((α', β'), w) = |popProfileSubset q d V α' β' v| := by
      dsimp [F, w]; rw [show α' + (v - α') / (β' - α') * (β' - α') = v by
        field_simp [hden'.ne']; ring]
    have hF2 : F ((γ₁, γ₂), w) ≤ popAmplitude q d γ₁ γ₂ := by
      dsimp [F]; rw [← popProfile_def]; exact le_csSup (popProfile_bddAbove q d hγ)
        (Set.mem_image_of_mem _ ⟨lt_add_of_pos_right _ (mul_pos hw0 (sub_pos.mpr hγ)),
          by linarith [mul_lt_of_lt_one_left (sub_pos.mpr hγ) hw1]⟩)
    linarith [(abs_lt.mp hu).2]
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmid
    have hside : w ≤ η₀ ∨ 1 - η₀ ≤ w := hmid.imp le_of_lt le_of_lt
    have hlen2 : β' - α' ≤ 2 := by
      linarith [(abs_le.mp (hα'.le.trans hδ_le14)).1, (abs_le.mp (hβ'.le.trans hδ_le14)).2]
    have hscale_le : (β' - α') ^ (3 / 2 : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow hden'.le hlen2 (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3 / 2 : ℝ) ≤ (2 : ℝ))).trans (by norm_num))
    have hVp : ∀ j ∈ V, η₀ ≤ (q j - α') / (β' - α') ∧ (q j - α') / (β' - α') ≤ 1 - η₀ :=
      fun j hj ↦ by
        have hκ4 := min_le_left (κ / 4) ((γ₂ - γ₁) / 4)
        have hL : κ / 2 ≤ q j - α' := by linarith [(hInt j hj).1, (abs_le.mp hα'1).2]
        have hR : κ / 2 ≤ β' - q j := by linarith [(hInt j hj).2, (abs_le.mp hβ'1).1]
        have hlo : η₀ ≤ (q j - α') / (β' - α') :=
          (min_le_left _ _).trans ((le_div_iff₀ hden').mpr (by nlinarith))
        have hhi : η₀ ≤ 1 - (q j - α') / (β' - α') := by
          rw [show 1 - (q j - α') / (β' - α') = (β' - q j) / (β' - α') by
            field_simp [hden'.ne']; ring]
          exact (min_le_left _ _).trans ((le_div_iff₀ hden').mpr (by nlinarith))
        exact ⟨hlo, by linarith⟩
    rw [popProfileSubset_eq_sum_unit q d V hlt' hv, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hden' _)]
    have hsum_le : |∑ j ∈ V, d j * (unitGram (max 0 (min ((q j - α') / (β' - α')) 1)) w /
          Real.sqrt (w ^ 3 * (1 - w) ^ 3 / 3))| ≤ S_d * (5 * Real.sqrt η₀) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun j ↦ |d j| * (5 * Real.sqrt η₀)) fun j hj ↦ ?_).trans ?_)
      · rw [abs_mul]; have hp_mem := hVp j hj
        have hp0 : 0 ≤ (q j - α') / (β' - α') := hη₀_pos.le.trans hp_mem.1
        have hp1 : (q j - α') / (β' - α') ≤ 1 := hp_mem.2.trans (by linarith)
        rw [min_eq_left hp1, max_eq_right hp0]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases hside with hw_le | hw_ge
        · exact (unitRatio_small_left hp0 hp1 hw0 (hw_le.trans (by linarith))
            (hw_le.trans hp_mem.1)).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_le) (by norm_num))
        · have h1w_le : 1 - w ≤ η₀ := by linarith
          have hflip : unitGram (1 - (q j - α') / (β' - α')) (1 - w) =
              unitGram ((q j - α') / (β' - α')) w := by
            rw [unitGram_symm]
            rcases le_total w ((q j - α') / (β' - α')) with h | h
            · rw [unitGram_def, unitGram_def, max_eq_right (by linarith),
                max_eq_right (by linarith)]
              ring
            · rw [unitGram_def, unitGram_def, max_eq_left (by linarith),
                max_eq_left (by linarith)]
              ring
          rw [← hflip, show w ^ 3 * (1 - w) ^ 3 / 3 = (1 - w) ^ 3 * (1 - (1 - w)) ^ 3 / 3 by ring]
          exact (unitRatio_small_left (by linarith) (by linarith) (sub_pos.mpr hw1)
            (h1w_le.trans (by linarith)) (by linarith)).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1w_le) (by norm_num))
      · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hamp_nn : 0 ≤ popAmplitude q d γ₁ γ₂ := by
      rw [popAmplitude_def]
      exact le_csSup_of_le (popProfile_bddAbove q d hγ)
        (Set.mem_image_of_mem _ (⟨by linarith, by linarith⟩ : (γ₁ + γ₂) / 2 ∈ Set.Ioo γ₁ γ₂))
        (abs_nonneg _)
    exact ((mul_le_mul hscale_le hsum_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)).trans
      (hη₀_eps.trans (by linarith))

private lemma linContrast_abs_sub_subsetDiscreteProfile_le {N : ℕ} (d : Fin N → ℝ)
    {n : ℕ} {σ : NNReal} {z : ℕ → ℝ} {f : ℕ → ℝ}
    {τ : Fin N → ℕ} {θ₁ θ₂ : Fin (N + 1) → ℝ}
    (hz : () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t))
    (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ))
    {s e b : ℕ} (he : e ≤ n) (hb : b ∈ plCandidateSet s e) (U : Finset (Fin N)) :
    |linContrast (fun t ↦ f t + z t) s e b -
        (|subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e b|)| ≤
      exteriorSignalStrength d U n s e τ + (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) := by
  have hb' := mem_plCandidateSet.mp hb
  have hnotMem_zero : ∀ τ₀ ∉ plCandidateSet s e,
      ∑ t ∈ windowSet s e, hinge τ₀ t * contrastVec s e b t = 0 := fun τ₀ hτ₀ ↦ by
    rw [mem_plCandidateSet] at hτ₀
    rcases le_or_gt τ₀ (s + 1) with hle | hgt
    · have hterm : ∀ t ∈ windowSet s e,
          hinge τ₀ t * contrastVec s e b t =
            (t : ℝ) * contrastVec s e b t - (τ₀ : ℝ) * contrastVec s e b t := fun t ht ↦ by
        rw [mem_windowSet] at ht; rw [hinge_of_le (by omega)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_mul_contrastVec_eq_zero, sum_contrastVec_eq_zero, mul_zero, sub_zero]
    · exact Finset.sum_eq_zero fun t ht ↦ by
        rw [mem_windowSet] at ht; rw [hinge_eq_zero_of_le (by omega), zero_mul]
  have hnoise : |∑ t ∈ windowSet s e, z t * contrastVec s e b t| ≤
      (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) := by
    rw [noiseGoodEvent_def] at hz; have h1 := hz.1
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1
    rw [Finset.sum_congr rfl fun t _ ↦ mul_comm (z t) (contrastVec s e b t)]
    exact h1 s (Finset.mem_range.mpr (by omega)) e (Finset.mem_Icc.mpr ⟨by omega, he⟩) b hb
  have hf_all : ∑ t ∈ windowSet s e, f t * contrastVec s e b t =
      ∑ j : Fin N, (d j / (n : ℝ)) * ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t := by
    rw [inner_signal_contrastVec hf he b, ← Finset.sum_sdiff (Finset.subset_univ (liveKinks τ s e))]
    have hzero : ∑ j ∈ Finset.univ \ liveKinks τ s e,
        (d j / (n : ℝ)) * ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot := (Finset.mem_sdiff.mp hj).2; rw [mem_liveKinks] at hnot
        rw [hnotMem_zero _ hnot, mul_zero]
    rw [hzero, zero_add]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hd j]
  set D_val := subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e b
  set E_val := ∑ j ∈ Finset.univ \ U,
    (d j / (n : ℝ)) * ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t
  set N_val := ∑ t ∈ windowSet s e, z t * contrastVec s e b t
  have hf_split : ∑ t ∈ windowSet s e, f t * contrastVec s e b t = -D_val + E_val := by
    rw [hf_all, ← Finset.sum_sdiff (Finset.subset_univ U), add_comm,
      show D_val = subsetDiscreteProfile τ (fun j ↦ d j / (n : ℝ)) U s e b from rfl,
      subsetDiscreteProfile_def, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∑ t ∈ windowSet s e, hinge (τ j) t * (-contrastVec s e b t)) =
      -(∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring]
    ring
  have hext_le : |E_val| ≤ exteriorSignalStrength d U n s e τ := by
    rw [exteriorSignalStrength_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    by_cases hτ : τ j ∈ plCandidateSet s e
    · have hτ' := mem_plCandidateSet.mp hτ
      rw [signalStrength_of_mem (d j) n hτ, sum_hinge_mul_contrastVec_eq hb (by omega)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_div, abs_neg, abs_norm]
      exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm _ _)
    · rw [signalStrength_eq_zero_of_notMem (d j) n hτ, hnotMem_zero _ hτ, abs_zero, mul_zero]
  rw [linContrast_def, Finset.sum_congr rfl fun t _ ↦ add_mul (f t) (z t) (contrastVec s e b t),
    Finset.sum_add_distrib, hf_split]
  have hrev := abs_abs_sub_abs_le_abs_sub (-D_val + E_val + N_val) (-D_val)
  rw [abs_neg D_val, show -D_val + E_val + N_val - -D_val = E_val + N_val by ring] at hrev
  exact hrev.trans ((abs_add_le E_val N_val).trans (add_le_add hext_le hnoise))

private lemma subwindow_approx_continuum_of_tracks {N : ℕ} (q d : Fin N → ℝ)
    {γ₁ γ₂ κ : ℝ} (K_g ε_amp : ℝ) {σ : NNReal}
    (hγ0 : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hγ1 : γ₂ ≤ 1) (hκ : 0 < κ) (hKg : 0 ≤ K_g)
    (hσ : 0 < (σ : ℝ)) (hε : 0 < ε_amp)
    (hInt : ∀ j ∈ popLiveKinks q γ₁ γ₂, γ₁ + κ ≤ q j ∧ q j ≤ γ₂ - κ)
    (hExt : ∀ j ∉ popLiveKinks q γ₁ γ₂,
      q j = γ₁ ∨ q j = γ₂ ∨ q j + κ ≤ γ₁ ∨ γ₂ + κ ≤ q j) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g₁ g₂ : ℕ, TracksWindow n K_g γ₁ γ₂ g₁ g₂ →
      g₁ < g₂ ∧ g₂ ≤ n ∧
      ∀ {z f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t) →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ b ∈ plCandidateSet g₁ g₂,
          |linContrast (fun t ↦ f t + z t) g₁ g₂ b -
            Real.sqrt (n : ℝ) * (|popProfileSubset q d (popLiveKinks q γ₁ γ₂)
              ((g₁ : ℝ) / (n : ℝ)) ((g₂ : ℝ) / (n : ℝ)) ((b : ℝ) / (n : ℝ))|)| ≤
            ε_amp * Real.sqrt (n : ℝ) := by
  set V := popLiveKinks q γ₁ γ₂
  obtain ⟨n_trk, hn_trk⟩ := tracking_separates_kinks q d hγ hκ (dMin_le_abs d) (abs_le_dMax d)
    hKg hγ0 hγ1 hInt hExt
  obtain ⟨n_rt, hn_rt⟩ := tracksWindow_right_le (Cstar := K_g) (α := γ₁) hγ1
  have hK_ext : 0 ≤ (N : ℝ) * signalStrengthUpperConst * dMax d * (K_g + 1) ^ (3 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) signalStrengthUpperConst_pos.le)
      (dMax_nonneg d)) (by positivity)
  obtain ⟨n_ext, hn_ext⟩ := exists_nat_small_regime_lt_gt
    ((N : ℝ) * signalStrengthUpperConst * dMax d * (K_g + 1) ^ (3 / 2 : ℝ)) (σ : ℝ) hσ
  obtain ⟨n_noise, hn_noise⟩ := exists_nat_sqrt_log_lt_sqrt_gt (4 * (σ : ℝ)) (ε_amp / 2)
    (half_pos hε)
  have hlen_pos : 0 < γ₂ - γ₁ := sub_pos.mpr hγ
  set γ_r : ℝ := min (κ / (γ₂ - γ₁)) (1 / 2)
  have hγr0 : 0 < γ_r := lt_min (div_pos hκ hlen_pos) (by norm_num)
  have hV_margin : ∀ j ∈ V, γ₁ + γ_r * (γ₂ - γ₁) ≤ q j ∧ q j ≤ γ₂ - γ_r * (γ₂ - γ₁) :=
    fun j hj ↦ by
      have hgm : γ_r * (γ₂ - γ₁) ≤ κ :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hlen_pos.le).trans_eq
          (div_mul_cancel₀ κ hlen_pos.ne')
      exact ⟨by linarith [(hInt j hj).1], by linarith [(hInt j hj).2]⟩
  obtain ⟨C_disc, hCdisc_pos, hdisc_all⟩ :=
    discreteProfile_sub_continuum_bound q d hγ hγr0 (min_le_right _ _) V hV_margin
  obtain ⟨n_disc, hn_disc⟩ := hdisc_all K_g
  obtain ⟨n_sq, hn_sq⟩ := exists_nat_sqrt_ge_gt (2 * C_disc / ε_amp)
  refine ⟨max (max (max n_trk n_rt) (max n_ext n_noise)) (max n_disc n_sq),
    fun n hn g₁ g₂ htr ↦ ?_⟩
  have hml := (le_max_left _ _).trans hn; have hmr := (le_max_right _ _).trans hn
  obtain ⟨hg12, hm4, _, _, hext_trk⟩ :=
    hn_trk n (((le_max_left _ _).trans (le_max_left _ _)).trans hml) g₁ g₂ htr
  have hg2_le : g₂ ≤ n := hn_rt n (((le_max_right _ _).trans (le_max_left _ _)).trans hml)
    g₁ g₂ htr
  have hn4 : 4 ≤ n := (hn_sq n ((le_max_right _ _).trans hmr)).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  refine ⟨hg12, hg2_le, fun {z f θ₁ θ₂} hz hf hd b hb ↦ ?_⟩
  have hnoise_app := linContrast_abs_sub_subsetDiscreteProfile_le d hz hf hd hg2_le hb V
  have hlog1 : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    exact Real.one_le_sqrt.mpr ((Real.le_log_iff_exp_le (by linarith)).mpr
      (by linarith [Real.exp_one_lt_d9]))
  have h8 : Real.sqrt (8 * Real.log (n : ℝ)) ≤ 3 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg _)
  have hext_bd : exteriorSignalStrength d V n g₁ g₂ (triangularKink q n) ≤ (σ : ℝ) :=
    hext_trk.trans (hn_ext n (((le_max_left _ _).trans (le_max_right _ _)).trans hml)).le
  have hbd1 : exteriorSignalStrength d V n g₁ g₂ (triangularKink q n) +
      (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ (ε_amp / 2) * Real.sqrt (n : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left h8 hσ.le, le_mul_of_one_le_right hσ.le hlog1,
      hn_noise n (((le_max_right _ _).trans (le_max_right _ _)).trans hml)]
  have htr_u := (TracksWindow_def n K_g γ₁ γ₂ g₁ g₂).mp htr
  have hs_r := htr_u.1; have he_r := htr_u.2.1; rw [rBar_def] at hs_r he_r
  have hdisc_at := hn_disc n ((le_max_left _ _).trans hmr) g₁ g₂ b hm4 hs_r he_r hb
  have hlen_le1 : ((g₂ - g₁ : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : g₂ - g₁ ≤ n))
  have hpow_le1 : (edgeDist g₁ g₂ b : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (by have := two_le_edgeDist_of_mem hb; omega : 1 ≤ edgeDist g₁ g₂ b))
      (by norm_num)
  have hdisc_c : |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) V g₁ g₂ b -
      Real.sqrt (n : ℝ) * popProfileSubset q d V ((g₁ : ℝ) / n) ((g₂ : ℝ) / n) ((b : ℝ) / n)| ≤
      C_disc := by
    calc _ ≤ C_disc * (((g₂ - g₁ : ℕ) : ℝ) / n) * (edgeDist g₁ g₂ b : ℝ) ^ (-1 / 2 : ℝ) :=
          by rw [subsetDiscreteProfile_def]; simpa only [triangularKink_def] using hdisc_at
      _ ≤ C_disc * 1 * 1 := by gcongr
      _ = C_disc := by ring
  have htri := abs_abs_sub_abs_le_abs_sub
    (subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) V g₁ g₂ b)
    (Real.sqrt (n : ℝ) * popProfileSubset q d V ((g₁ : ℝ) / n) ((g₂ : ℝ) / n) ((b : ℝ) / n))
  rw [abs_mul, abs_of_pos hsn_pos] at htri
  have hCd_le : C_disc ≤ (ε_amp / 2) * Real.sqrt (n : ℝ) := by
    have h1 := (div_le_iff₀ hε).mp (hn_sq n ((le_max_right _ _).trans hmr)).2; linarith
  have hdiff := abs_add_le
    (linContrast (fun t ↦ f t + z t) g₁ g₂ b -
      |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) V g₁ g₂ b|)
    (|subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ)) V g₁ g₂ b| -
      Real.sqrt (n : ℝ) * |popProfileSubset q d V ((g₁ : ℝ) / n) ((g₂ : ℝ) / n) ((b : ℝ) / n)|)
  rw [sub_add_sub_cancel] at hdiff
  exact hdiff.trans (by linarith [hnoise_app.trans hbd1, htri.trans (hdisc_c.trans hCd_le)])

private lemma subwindow_linContrast_upper_of_tracks {N : ℕ} (q d : Fin N → ℝ)
    {γ₁ γ₂ κ : ℝ} (K_g ε_amp : ℝ) {σ : NNReal}
    (hγ0 : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hγ1 : γ₂ ≤ 1) (hκ : 0 < κ) (hKg : 0 ≤ K_g)
    (hσ : 0 < (σ : ℝ)) (hε : 0 < ε_amp)
    (hInt : ∀ j ∈ popLiveKinks q γ₁ γ₂, γ₁ + κ ≤ q j ∧ q j ≤ γ₂ - κ)
    (hExt : ∀ j ∉ popLiveKinks q γ₁ γ₂,
      q j = γ₁ ∨ q j = γ₂ ∨ q j + κ ≤ γ₁ ∨ γ₂ + κ ≤ q j) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g₁ g₂ : ℕ, TracksWindow n K_g γ₁ γ₂ g₁ g₂ →
      ∀ {z f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t) →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ b ∈ plCandidateSet g₁ g₂,
          linContrast (fun t ↦ f t + z t) g₁ g₂ b ≤
            Real.sqrt (n : ℝ) * (popAmplitude q d γ₁ γ₂ + ε_amp) := by
  obtain ⟨n_app, hn_app⟩ := subwindow_approx_continuum_of_tracks q d K_g (ε_amp / 2) hγ0 hγ hγ1 hκ
    hKg hσ (half_pos hε) hInt hExt
  obtain ⟨δ, hδ, hunif⟩ :=
    popProfileSubset_unif_le_popAmplitude_add q d hγ0 hγ hγ1 hκ (half_pos hε) hInt
  obtain ⟨n_end, hn_end⟩ := exists_nat_rBar_le_mul_gt K_g 0 (δ / 2) (half_pos hδ)
  refine ⟨max n_app n_end, fun n hn g₁ g₂ htr {z f θ₁ θ₂} hz hf hd b hb ↦ ?_⟩
  obtain ⟨_, _, hcont_app⟩ := hn_app n ((le_max_left _ _).trans hn) g₁ g₂ htr
  have hn4 : 4 ≤ n := (hn_end n ((le_max_right _ _).trans hn)).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have htr_u := (TracksWindow_def n K_g γ₁ γ₂ g₁ g₂).mp htr
  have hend := (hn_end n ((le_max_right _ _).trans hn)).2
  have hα_near : |(g₁ : ℝ) / n - γ₁| < δ := by
    rw [show (g₁ : ℝ) / n - γ₁ = ((g₁ : ℝ) - n * γ₁) / n by field_simp, abs_div, abs_of_pos hn_pos]
    exact ((div_le_iff₀ hn_pos).mpr (htr_u.1.trans (by linarith))).trans_lt (half_lt_self hδ)
  have hβ_near : |(g₂ : ℝ) / n - γ₂| < δ := by
    rw [show (g₂ : ℝ) / n - γ₂ = ((g₂ : ℝ) - n * γ₂) / n by field_simp, abs_div, abs_of_pos hn_pos]
    exact ((div_le_iff₀ hn_pos).mpr (htr_u.2.1.trans (by linarith))).trans_lt (half_lt_self hδ)
  have hb_ioo := Finset.mem_Ioo.mp (plCandidateSet_subset_Ioo g₁ g₂ hb)
  have hcont_ub := (hunif _ _ hα_near hβ_near).2 ((b : ℝ) / n)
    ⟨div_lt_div_of_pos_right (by exact_mod_cast hb_ioo.1) hn_pos,
     div_lt_div_of_pos_right (by exact_mod_cast hb_ioo.2) hn_pos⟩
  have h1 := (abs_le.mp (hcont_app hz hf hd b hb)).2
  have h2 := mul_le_mul_of_nonneg_left hcont_ub hsn_pos.le
  linarith [show Real.sqrt (n : ℝ) * (popAmplitude q d γ₁ γ₂ + ε_amp / 2) +
    (ε_amp / 2) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * (popAmplitude q d γ₁ γ₂ + ε_amp) by
      ring]

private lemma grid_window_max_reduction {N G : ℕ} (q d : Fin N → ℝ)
    {α₀ β₀ κ K Λ₀ ι₀ : ℝ} {σ : NNReal} {A_set : Finset (Fin G × Fin G)}
    (hG : 2 ≤ G) (hα0 : 0 ≤ α₀) (hαβ : α₀ < β₀) (hβ1 : β₀ ≤ 1)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hσ : 0 < (σ : ℝ)) (hΛ₀ : 0 < Λ₀) (hι₀ : 0 < ι₀)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (hsep : ∀ p ∈ gridIndexPairs G,
      let γ₁ := rescaledGridPoint α₀ β₀ G p.1
      let γ₂ := rescaledGridPoint α₀ β₀ G p.2
      (∀ j ∈ popLiveKinks q γ₁ γ₂, γ₁ + κ ≤ q j ∧ q j ≤ γ₂ - κ) ∧
      (∀ j ∉ popLiveKinks q γ₁ γ₂, q j = γ₁ ∨ q j = γ₂ ∨ q j + κ ≤ γ₁ ∨ γ₂ + κ ≤ q j))
    (hA_sub : A_set ⊆ gridIndexPairs G) (hA_ne : A_set.Nonempty)
    (hA_eq : ∀ p ∈ A_set,
      popAmplitude q d (rescaledGridPoint α₀ β₀ G p.1) (rescaledGridPoint α₀ β₀ G p.2) = Λ₀)
    (hA_gap : ∀ p ∈ gridIndexPairs G, p ∉ A_set →
      popAmplitude q d (rescaledGridPoint α₀ β₀ G p.1) (rescaledGridPoint α₀ β₀ G p.2) ≤ Λ₀ - ι₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n K α₀ β₀ s e →
      s < e ∧ e ≤ n ∧ (gridCandidateSet plCandidateSet G s e).Nonempty ∧
      ∀ {z f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t) →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ bHat ∈ gridCandidateSet plCandidateSet G s e,
          (∀ b ∈ gridCandidateSet plCandidateSet G s e,
            gridContrast plCandidateSet (linContrast (fun t ↦ f t + z t)) G s e b ≤
              gridContrast plCandidateSet (linContrast (fun t ↦ f t + z t)) G s e bHat) →
          (3 / 4) * Λ₀ * Real.sqrt (n : ℝ) ≤
              gridContrast plCandidateSet (linContrast (fun t ↦ f t + z t)) G s e bHat ∧
            ∃ pHat ∈ A_set,
              bHat ∈ plCandidateSet (gridPoint s e G pHat.1) (gridPoint s e G pHat.2) ∧
              (∀ b ∈ plCandidateSet (gridPoint s e G pHat.1) (gridPoint s e G pHat.2),
                linContrast (fun t ↦ f t + z t) (gridPoint s e G pHat.1)
                    (gridPoint s e G pHat.2) b ≤
                  linContrast (fun t ↦ f t + z t) (gridPoint s e G pHat.1)
                    (gridPoint s e G pHat.2) bHat) := by
  classical
  set ε_g : ℝ := min (ι₀ / 4) (Λ₀ / 8)
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (by positivity)
  have hpair_up : ∀ p : {p // p ∈ gridIndexPairs G}, ∃ n_p : ℕ, ∀ n ≥ n_p, ∀ g₁ g₂ : ℕ,
      TracksWindow n (K + 1) (rescaledGridPoint α₀ β₀ G p.1.1)
        (rescaledGridPoint α₀ β₀ G p.1.2) g₁ g₂ →
      ∀ {z f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t) →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ b ∈ plCandidateSet g₁ g₂,
          linContrast (fun t ↦ f t + z t) g₁ g₂ b ≤
            Real.sqrt (n : ℝ) * (popAmplitude q d (rescaledGridPoint α₀ β₀ G p.1.1)
              (rescaledGridPoint α₀ β₀ G p.1.2) + ι₀ / 4) := by
    rintro ⟨p, hp⟩
    have hlt := rescaledGridPoint_strictMono hαβ hG (mem_gridIndexPairs.mp hp)
    have h1 := rescaledGridPoint_mem_Icc hαβ.le hG p.1
    have h2 := rescaledGridPoint_mem_Icc hαβ.le hG p.2
    exact subwindow_linContrast_upper_of_tracks q d (K + 1) (ι₀ / 4) (hα0.trans h1.1) hlt
      (h2.2.trans hβ1) hκ (by linarith) hσ (by positivity) (hsep p hp).1 (hsep p hp).2
  choose f_up hf_up using hpair_up
  let n_up : ℕ := (gridIndexPairs G).attach.sup f_up
  obtain ⟨p₀, hp₀⟩ := hA_ne; have hp₀_grid : p₀ ∈ gridIndexPairs G := hA_sub hp₀
  set γ₁₀ := rescaledGridPoint α₀ β₀ G p₀.1; set γ₂₀ := rescaledGridPoint α₀ β₀ G p₀.2
  have hlt₀ := rescaledGridPoint_strictMono hαβ hG (mem_gridIndexPairs.mp hp₀_grid)
  have h1₀ := rescaledGridPoint_mem_Icc hαβ.le hG p₀.1
  have h2₀ := rescaledGridPoint_mem_Icc hαβ.le hG p₀.2
  have hV₀ : (popLiveKinks q γ₁₀ γ₂₀).Nonempty := by
    by_contra hempty
    linarith [hA_eq p₀ hp₀,
      popAmplitude_eq_zero_of_empty q d hlt₀ (Finset.not_nonempty_iff_eq_empty.mp hempty)]
  set V₀ := popLiveKinks q γ₁₀ γ₂₀; set c₀ := popArgmax q d γ₁₀ γ₂₀
  obtain ⟨hc₀_mem, hc₀_eq⟩ := popArgmax_mem hlt₀ hq hd hV₀
  set m₀ : ℝ := min (c₀ - γ₁₀) (γ₂₀ - c₀)
  have hm₀_pos : 0 < m₀ := lt_min (sub_pos.mpr hc₀_mem.1) (sub_pos.mpr hc₀_mem.2)
  obtain ⟨n_app, hn_app⟩ := subwindow_approx_continuum_of_tracks q d (K + 1) (ε_g / 2)
    (hα0.trans h1₀.1) hlt₀ (h2₀.2.trans hβ1) hκ (by linarith) hσ (half_pos hεg_pos)
    (hsep p₀ hp₀_grid).1 (hsep p₀ hp₀_grid).2
  obtain ⟨δ_c, hδ_c, hcont_c⟩ := Metric.continuousAt_iff.mp
    ((popProfileSubset_continuousAt_triple q d V₀ hlt₀ (fun j hj ↦ mem_popLiveKinks.mp hj)
      hc₀_mem).abs) (ε_g / 2) (half_pos hεg_pos)
  have hwidth : 0 < (β₀ - α₀) / ((G - 1 : ℕ) : ℝ) :=
    div_pos (sub_pos.mpr hαβ) (by exact_mod_cast (by omega : 0 < G - 1))
  have hκ_grid : ∀ p ∈ gridIndexPairs G,
      (β₀ - α₀) / ((G - 1 : ℕ) : ℝ) ≤
        rescaledGridPoint α₀ β₀ G p.2 - rescaledGridPoint α₀ β₀ G p.1 := fun p hp ↦ by
    rw [mem_gridIndexPairs] at hp; rw [rescaledGridPoint_def, rescaledGridPoint_def,
      show α₀ + (p.2.1 : ℝ) * (β₀ - α₀) / ((G - 1 : ℕ) : ℝ) -
        (α₀ + (p.1.1 : ℝ) * (β₀ - α₀) / ((G - 1 : ℕ) : ℝ)) =
        ((p.2.1 - p.1.1 : ℕ) : ℝ) * ((β₀ - α₀) / ((G - 1 : ℕ) : ℝ)) by
          rw [Nat.cast_sub hp.le]; ring]
    exact le_mul_of_one_le_left hwidth.le (by exact_mod_cast (by omega : 1 ≤ p.2.1 - p.1.1))
  set c_r : ℝ := min (min (δ_c / 2) (m₀ / 4)) (min ((β₀ - α₀) / ((G - 1 : ℕ) : ℝ)) (β₀ - α₀))
  have hcr_pos : 0 < c_r :=
    lt_min (lt_min (half_pos hδ_c) (by positivity)) (lt_min hwidth (sub_pos.mpr hαβ))
  obtain ⟨n_r, hn_r⟩ := exists_nat_rBar_le_mul_gt (2 * (K + 1)) 3 c_r hcr_pos
  obtain ⟨n_rt, hn_rt⟩ := tracksWindow_right_le (Cstar := K) (α := α₀) hβ1
  refine ⟨max (max n_up n_app) (max n_r n_rt), fun n hn s e htr ↦ ?_⟩
  have hml := (le_max_left _ _).trans hn; have hmr := (le_max_right _ _).trans hn
  have htr_u := (TracksWindow_def n K α₀ β₀ s e).mp htr
  obtain ⟨hn4, hr_bd⟩ := hn_r n ((le_max_left _ _).trans hmr)
  have hK_nn : 0 ≤ (K + 1) * rBar n := mul_nonneg (by linarith) (rBar_nonneg n)
  have hwin_bd : 2 * K * rBar n + 3 ≤ (β₀ - α₀) * (n : ℝ) := by
    have h1 := hr_bd.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (Nat.cast_nonneg n))
    linarith [mul_nonneg hK (rBar_nonneg n), rBar_nonneg n]
  have hse_lt : s < e := by
    have h1 := (abs_le.mp htr_u.1).2; have h2 := (abs_le.mp htr_u.2.1).1
    exact_mod_cast (by linarith : (s : ℝ) < (e : ℝ))
  have he_le : e ≤ n := hn_rt n ((le_max_right _ _).trans hmr) s e htr
  have hadm_eq : admissibleGridPairs plCandidateSet s e G = gridIndexPairs G := by
    have hadm_bd :
        2 * ((K + 1) * rBar n) + 3 ≤ ((β₀ - α₀) / ((G - 1 : ℕ) : ℝ)) * (n : ℝ) := by
      have h1 := hr_bd.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg n))
      linarith
    exact admissibleGridPairs_eq_gridIndexPairs_of_tracks hG (by omega) hse_lt.le hα0 hαβ hβ1 htr
      hκ_grid hadm_bd
  have htr_all := (gridTrack_rescaled hG (by omega) hse_lt.le hα0 hαβ hβ1 htr).2
  have htr_p0 := htr_all p₀ hp₀_grid
  obtain ⟨_, _, hcont_p0⟩ := hn_app n ((le_max_right _ _).trans hml) _ _ htr_p0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set b₀ : ℕ := Nat.floor (c₀ * (n : ℝ))
  have hb0_le : (b₀ : ℝ) ≤ c₀ * (n : ℝ) :=
    Nat.floor_le (mul_nonneg ((hα0.trans h1₀.1).trans hc₀_mem.1.le) hn_pos.le)
  have hb0_gt : c₀ * (n : ℝ) - 1 < (b₀ : ℝ) := Nat.sub_one_lt_floor (c₀ * (n : ℝ))
  have hδc_step : (K + 1) * rBar n + 3 ≤ (δ_c / 2) * (n : ℝ) := by
    have h1 := hr_bd.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      hn_pos.le)
    linarith
  have hm₀_step : (K + 1) * rBar n + 3 ≤ (m₀ / 4) * (n : ℝ) := by
    have h1 := hr_bd.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      hn_pos.le)
    linarith
  have htr_p0_u := (TracksWindow_def n (K + 1) γ₁₀ γ₂₀ _ _).mp htr_p0
  have hb0_cand : b₀ ∈ plCandidateSet (gridPoint s e G p₀.1) (gridPoint s e G p₀.2) := by
    have hL : (m₀ / 2) * (n : ℝ) ≤ (b₀ : ℝ) - (gridPoint s e G p₀.1 : ℝ) := by
      have h1 := (abs_le.mp htr_p0_u.1).2; have h2 := min_le_left (c₀ - γ₁₀) (γ₂₀ - c₀); nlinarith
    have hR : (m₀ / 2) * (n : ℝ) ≤ (gridPoint s e G p₀.2 : ℝ) + 1 - (b₀ : ℝ) := by
      have h1 := (abs_le.mp htr_p0_u.2.1).1
      have h2 := min_le_right (c₀ - γ₁₀) (γ₂₀ - c₀); nlinarith
    have h3 : (3 : ℝ) ≤ (m₀ / 2) * (n : ℝ) := by nlinarith
    rw [mem_plCandidateSet]
    exact ⟨by exact_mod_cast (by push_cast; linarith : ((gridPoint s e G p₀.1 + 2 : ℕ) : ℝ) ≤ b₀),
      by exact_mod_cast (by push_cast; linarith : ((b₀ + 1 : ℕ) : ℝ) ≤ gridPoint s e G p₀.2)⟩
  have hb₀_grid : b₀ ∈ gridCandidateSet plCandidateSet G s e :=
    Finset.mem_biUnion.mpr ⟨p₀, hadm_eq ▸ hp₀_grid, hb0_cand⟩
  refine ⟨hse_lt, he_le, ⟨b₀, hb₀_grid⟩, fun {z f θ₁ θ₂} hz hf hd bHat hbHat hbHat_max ↦ ?_⟩
  set C_obs := linContrast (fun t ↦ f t + z t)
  have hnear : |popProfileSubset q d V₀ ((gridPoint s e G p₀.1 : ℝ) / n)
      ((gridPoint s e G p₀.2 : ℝ) / n) ((b₀ : ℝ) / n)| > Λ₀ - ε_g / 2 := by
    have hα_n : |(gridPoint s e G p₀.1 : ℝ) / n - γ₁₀| < δ_c := by
      rw [show (gridPoint s e G p₀.1 : ℝ) / n - γ₁₀ = ((gridPoint s e G p₀.1 : ℝ) - n * γ₁₀) / n by
        field_simp, abs_div, abs_of_pos hn_pos]
      exact ((div_le_iff₀ hn_pos).mpr (by linarith [htr_p0_u.1])).trans_lt (half_lt_self hδ_c)
    have hβ_n : |(gridPoint s e G p₀.2 : ℝ) / n - γ₂₀| < δ_c := by
      rw [show (gridPoint s e G p₀.2 : ℝ) / n - γ₂₀ = ((gridPoint s e G p₀.2 : ℝ) - n * γ₂₀) / n by
        field_simp, abs_div, abs_of_pos hn_pos]
      exact ((div_le_iff₀ hn_pos).mpr (by linarith [htr_p0_u.2.1])).trans_lt (half_lt_self hδ_c)
    have hb_n : |(b₀ : ℝ) / n - c₀| < δ_c := by
      rw [show (b₀ : ℝ) / n - c₀ = ((b₀ : ℝ) - c₀ * n) / n by field_simp,
        abs_div, abs_of_pos hn_pos]
      have h1 : |(b₀ : ℝ) - c₀ * n| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ((div_le_iff₀ hn_pos).mpr (by linarith)).trans_lt (half_lt_self hδ_c)
    have hdist : dist (((gridPoint s e G p₀.1 : ℝ) / n, (gridPoint s e G p₀.2 : ℝ) / n),
        (b₀ : ℝ) / n) ((γ₁₀, γ₂₀), c₀) < δ_c := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (max_lt hα_n hβ_n) hb_n
    have hc := hcont_c hdist
    rw [Real.dist_eq, show popProfileSubset q d V₀ γ₁₀ γ₂₀ c₀ = popProfile q d γ₁₀ γ₂₀ c₀ from
      (popProfile_def q d γ₁₀ γ₂₀ c₀).symm, hc₀_eq, hA_eq p₀ hp₀] at hc
    linarith [(abs_lt.mp hc).1]
  have hlow_at_b0 : Real.sqrt (n : ℝ) * (Λ₀ - ε_g) ≤
      gridContrast plCandidateSet C_obs G s e bHat := by
    have hn1 := (abs_le.mp (hcont_p0 hz hf hd b₀ hb0_cand)).1
    have hn2 := mul_le_mul_of_nonneg_left hnear.le hsn_pos.le
    have hle_b0 := (le_gridContrast plCandidateSet C_obs G s e b₀ (hadm_eq ▸ hp₀_grid)
      hb0_cand).trans (hbHat_max b₀ hb₀_grid)
    linarith [show Real.sqrt (n : ℝ) * (Λ₀ - ε_g / 2) - (ε_g / 2) * Real.sqrt (n : ℝ) =
      Real.sqrt (n : ℝ) * (Λ₀ - ε_g) by ring]
  have h34_bd : (3 / 4) * Λ₀ * Real.sqrt (n : ℝ) ≤
      gridContrast plCandidateSet C_obs G s e bHat :=
    ((mul_le_mul_of_nonneg_right (by linarith [min_le_right (ι₀ / 4) (Λ₀ / 8)] :
      (3 / 4) * Λ₀ ≤ Λ₀ - ε_g) hsn_pos.le).trans_eq (mul_comm _ _)).trans hlow_at_b0
  obtain ⟨pHat, hpHat_adm, hbHat_sub, hceq⟩ :=
    exists_eq_gridContrast plCandidateSet C_obs G s e bHat hbHat
  have hpHat_grid : pHat ∈ gridIndexPairs G := hadm_eq ▸ hpHat_adm
  have hpHat_att : pHat ∈ A_set := by
    by_contra hnot
    have hnp := (Finset.le_sup (f := f_up) (Finset.mem_attach _ ⟨pHat, hpHat_grid⟩)).trans
      ((le_max_left _ _).trans hml)
    have hup_p := hf_up ⟨pHat, hpHat_grid⟩ n hnp _ _ (htr_all pHat hpHat_grid) hz hf hd
      bHat hbHat_sub
    have hlt_eps : Real.sqrt (n : ℝ) *
        (popAmplitude q d (rescaledGridPoint α₀ β₀ G pHat.1) (rescaledGridPoint α₀ β₀ G pHat.2) +
          ι₀ / 4) < Real.sqrt (n : ℝ) * (Λ₀ - ε_g) := by
      refine mul_lt_mul_of_pos_left ?_ hsn_pos
      linarith [hA_gap pHat hpHat_grid hnot, min_le_left (ι₀ / 4) (Λ₀ / 8)]
    linarith [hceq ▸ hlow_at_b0]
  refine ⟨h34_bd, pHat, hpHat_att, hbHat_sub, fun b hb ↦ ?_⟩
  exact (le_gridContrast plCandidateSet C_obs G s e b hpHat_adm hb).trans
    ((hbHat_max b (Finset.mem_biUnion.mpr ⟨pHat, hpHat_adm, hb⟩)).trans_eq hceq)

end SubwindowAmplitudeAndReduction

section GridTransferConstantsAndLocalization

/-- Tracking-independent single-kink localization constant $C^{M,R}_{\mathrm{rt}}$ for
LABS-Grid re-tests and single-kink windows. -/
def gridRetestLocConst {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) : ℝ :=
  locConst 0 (σ : ℝ) (gridKappa q d M R / 3) sepLowerConst
    (signalStrengthLowerConst * dMin d * (gridKappa q d M R / 2) ^ (3 / 2 : ℝ))

/-- Definitional unfolding lemma for `gridRetestLocConst`. -/
theorem gridRetestLocConst_def {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) :
    gridRetestLocConst q d M R σ =
      locConst 0 (σ : ℝ) (gridKappa q d M R / 3) sepLowerConst
        (signalStrengthLowerConst * dMin d * (gridKappa q d M R / 2) ^ (3 / 2 : ℝ)) := by rfl

/-- Non-negativity of `gridRetestLocConst`. -/
theorem gridRetestLocConst_nonneg {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) :
    0 ≤ gridRetestLocConst q d M R σ :=
  le_locConst_left 0 _ _ _ _

private def ValidGridPopSignal {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : Prop :=
  0 < N ∧ 2 ≤ M ∧ GridPopTerminates q d M R ∧ GridPopNonDegenerate q d M R ∧ StrictMono q ∧
    (∀ j, q j ∈ Set.Ioo 0 1) ∧ (∀ j, d j ≠ 0)

private def GridSubwindowTransferAt {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ)
    (ϰ ϱ₀ C₀ CL Cr α β Cstar : ℝ) (σ : NNReal) (n : ℕ) (p : Fin M × Fin M) : Prop :=
  let γ₁ := rescaledGridPoint α β M p.1; let γ₂ := rescaledGridPoint α β M p.2
  ∀ g₁ g₂ : ℕ, TracksWindow n (Cstar + 1) γ₁ γ₂ g₁ g₂ →
    g₁ < g₂ ∧ (plCandidateSet g₁ g₂).Nonempty ∧
    ∃ bStar ∈ plCandidateSet g₁ g₂,
      |(bStar : ℝ) - (n : ℝ) * pooledArgmax q d M α β| ≤ (C₀ + CL * Cstar) * rBar n ∧
      (ϱ₀ * gridKappa q d M R / 4) * (n : ℝ) ≤ ((min (bStar - g₁) (g₂ - bStar) : ℕ) : ℝ) ∧
      (gridLambdaMin q d M R / 4) * Real.sqrt (n : ℝ) ≤
        |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
          (popLiveKinks q γ₁ γ₂) g₁ g₂ bStar| ∧
      (∀ b ∈ plCandidateSet g₁ g₂, Cr * Real.sqrt (n : ℝ) ≤ |(b : ℝ) - (bStar : ℝ)| →
        (ϰ / (32 * gridLambdaMax q d M R)) *
            |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
              (popLiveKinks q γ₁ γ₂) g₁ g₂ bStar| *
            (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
          |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
              (popLiveKinks q γ₁ γ₂) g₁ g₂ bStar| -
            |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
              (popLiveKinks q γ₁ γ₂) g₁ g₂ b|) ∧
      exteriorSignalStrength d (popLiveKinks q γ₁ γ₂) n g₁ g₂ (triangularKink q n) ≤
        (σ : ℝ) * Real.sqrt (Real.log (n : ℝ))

private lemma exists_gridTransferParams {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ}
    (h : ValidGridPopSignal q d M R) :
    ∃ P : ℝ × ℝ × ℝ × ℝ × (ℝ → ℝ → ℝ),
      0 < P.1 ∧ 0 < P.2.1 ∧ 0 ≤ P.2.2.1 ∧ 0 ≤ P.2.2.2.1 ∧ (∀ α β, 0 ≤ P.2.2.2.2 α β) ∧
      ∀ α β, (α, β) ∈ gridPopNonemptyNodes q d M R →
        ∀ (Cstar : ℝ), 0 ≤ Cstar → ∀ (σ : NNReal), 0 < (σ : ℝ) →
          ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p ∈ attainingGridPairs q d M α β,
            GridSubwindowTransferAt q d M R P.1 P.2.1 P.2.2.1 P.2.2.2.1 (P.2.2.2.2 α β)
              α β Cstar σ n p := by
  classical
  rcases h with ⟨hN, hM, hterm, hnondeg, hq, hq01, hd⟩
  obtain ⟨ϰ, hϰ, ϱ₀, hϱ₀, hϱ₀_half, ς₀, hς₀, C_L, hCL, hconseq⟩ :=
    gridAttainingPair_conseq hN hM hterm hnondeg hq hq01 hd
  set T_att : Finset ((ℝ × ℝ) × (Fin M × Fin M)) :=
    ((gridPopNonemptyNodes q d M R) ×ˢ (gridIndexPairs M)).filter fun t ↦
      t.2 ∈ attainingGridPairs q d M t.1.1 t.1.2
  have hroot : (0, 1) ∈ gridPopNonemptyNodes q d M R := mem_gridPopNonemptyNodes.mpr
    ⟨gridPopTree_mem_root hterm, ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩⟩
  obtain ⟨p_root, hp_root⟩ := attainingGridPairs_nonempty hM (by norm_num : (0 : ℝ) < 1) hq hd
    ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩
  have hT_ne : T_att.Nonempty := ⟨((0, 1), p_root), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hroot, (mem_attainingGridPairs.mp hp_root).1⟩, hp_root⟩⟩
  have hnode : ∀ t : {t // t ∈ T_att},
      ∃ Cr ≥ 0, ∃ C0t ≥ 0, ∃ CLt ≥ 0,
        ∀ (Cstar : ℝ), 0 ≤ Cstar → ∀ (σ : NNReal), 0 < (σ : ℝ) →
          ∃ n₀ : ℕ, ∀ n ≥ n₀,
            GridSubwindowTransferAt q d M R ϰ ϱ₀ C0t CLt Cr t.1.1.1 t.1.1.2 Cstar σ n t.1.2 := by
    rintro ⟨⟨⟨α, β⟩, p⟩, ht⟩
    obtain ⟨hp_prod, hp_att⟩ := Finset.mem_filter.mp ht
    obtain ⟨hp_node, _⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨hp_tree, hp_V⟩ := mem_gridPopNonemptyNodes.mp hp_node
    obtain ⟨hα0, hαβ, hβ1⟩ := gridPopTree_bounds hM hterm hq hd (α, β) hp_tree
    have hγ1_mem := rescaledGridPoint_mem_gridPopPoints_of_node (R := R) hp_tree p.1
    have hγ2_mem := rescaledGridPoint_mem_gridPopPoints_of_node (R := R) hp_tree p.2
    obtain ⟨hInt, hExt⟩ := gridKappa_sep_of_mem_gridPopPoints hγ1_mem hγ2_mem
    obtain ⟨hγ_lt, hVsub, hc_mem, hmarg, hamp_lo, hamp_hi, hpert⟩ :=
      hconseq α β hp_tree hp_V p hp_att
    obtain ⟨Cr, hCr, C0p, hC0p, CLp, hCLp, htr_win⟩ := transfer_to_sample_window q d
      (hα0.trans (rescaledGridPoint_mem_Icc hαβ.le hM p.1).1) hγ_lt
      ((rescaledGridPoint_mem_Icc hαβ.le hM p.2).2.trans hβ1)
      (gridKappa_pos (q := q) (d := d) (M := M) (R := R) hq hq01)
      (gridKappa_le_subwindow_len hq hq01 hγ1_mem hγ2_mem hVsub)
      (dMin_pos hN hd) (dMin_le_abs d) (abs_le_dMax d) hVsub hInt hExt
      (gridLambdaMin_pos hN hM hterm hq hq01 hd) (gridLambdaMin_le_gridLambdaMax hN hterm hq01)
      hϱ₀ hϱ₀_half hϰ hς₀ hCL hc_mem hamp_lo hamp_hi hmarg hpert
    refine ⟨Cr, hCr, C0p + CLp, by positivity, CLp, hCLp, fun Cstar hC σ hσ ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := htr_win (Cstar + 1) (by linarith) σ hσ
    refine ⟨n₁, fun n hn g₁ g₂ htr ↦ ?_⟩
    obtain ⟨hse, hcand, bStar, hbStar, h1, h2, h3, _, h5, h6⟩ := hn₁ n hn g₁ g₂ htr
    exact ⟨hse, hcand, bStar, hbStar, h1.trans_eq (by ring), h2, h3, h5, h6⟩
  choose fCr hfCr fC0 hfC0 fCL hfCL hspec using hnode
  have hT_att : T_att.attach.Nonempty := Finset.attach_nonempty_iff.mpr hT_ne
  obtain ⟨t₀, _⟩ := id hT_att
  let C₀ := T_att.attach.sup' hT_att fC0; let CL := T_att.attach.sup' hT_att fCL
  let C_r : ℝ → ℝ → ℝ := fun α β ↦
    T_att.attach.sup' hT_att fun t ↦ if t.1.1 = (α, β) then fCr t else 0
  refine ⟨(ϰ, ϱ₀, C₀, CL, C_r), hϰ, hϱ₀,
    (hfC0 t₀).trans (Finset.le_sup' fC0 (Finset.mem_attach _ t₀)),
    (hfCL t₀).trans (Finset.le_sup' fCL (Finset.mem_attach _ t₀)), fun α β ↦ ?_,
    fun α β hp Cstar hC σ hσ ↦ ?_⟩
  · have h0 : 0 ≤ (if t₀.1.1 = (α, β) then fCr t₀ else 0) := by
      split_ifs
      · exact hfCr t₀
      · exact le_rfl
    exact h0.trans (Finset.le_sup'
      (fun t : {t // t ∈ T_att} ↦ if t.1.1 = (α, β) then fCr t else 0)
      (Finset.mem_attach _ t₀))
  · have hpair : ∀ p : {p // p ∈ attainingGridPairs q d M α β},
        ∃ n_p : ℕ, ∀ n ≥ n_p,
          GridSubwindowTransferAt q d M R ϰ ϱ₀ C₀ CL (C_r α β) α β Cstar σ n p.1 := by
      rintro ⟨p, hp_att⟩
      let ts : {t // t ∈ T_att} := ⟨((α, β), p), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, (mem_attainingGridPairs.mp hp_att).1⟩, hp_att⟩⟩
      have hCr_le : fCr ts ≤ C_r α β :=
        (by rw [ite_eq_left rfl] : fCr ts ≤ if ts.1.1 = (α, β) then fCr ts else 0).trans
          (Finset.le_sup' (fun t : {t // t ∈ T_att} ↦ if t.1.1 = (α, β) then fCr t else 0)
            (Finset.mem_attach _ ts))
      obtain ⟨n₁, hn₁⟩ := hspec ts Cstar hC σ hσ
      refine ⟨n₁, fun n hn g₁ g₂ htr ↦ ?_⟩
      obtain ⟨hse, hcand, bStar, hbStar, h1, h2, h3, h5, h6⟩ := hn₁ n hn g₁ g₂ htr
      have hlin_le : (fC0 ts + fCL ts * Cstar) * rBar n ≤ (C₀ + CL * Cstar) * rBar n :=
        mul_le_mul_of_nonneg_right (add_le_add
          (Finset.le_sup' fC0 (Finset.mem_attach _ ts))
          (mul_le_mul_of_nonneg_right (Finset.le_sup' fCL (Finset.mem_attach _ ts)) hC))
          (rBar_nonneg n)
      exact ⟨hse, hcand, bStar, hbStar, h1.trans hlin_le, h2, h3,
        fun b hb hdist ↦ h5 b hb ((mul_le_mul_of_nonneg_right hCr_le (Real.sqrt_nonneg _)).trans
          hdist), h6⟩
    choose fn hfn using hpair
    refine ⟨(attainingGridPairs q d M α β).attach.sup fn, fun n hn p hp_att ↦
      hfn ⟨p, hp_att⟩ n ((Finset.le_sup (f := fn) (Finset.mem_attach _ ⟨p, hp_att⟩)).trans hn)⟩

private def chosenGridTransferParams {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    ℝ × ℝ × ℝ × ℝ × (ℝ → ℝ → ℝ) :=
  have := Classical.propDecidable
  if h : ValidGridPopSignal q d M R then Classical.choose (exists_gridTransferParams h)
  else (1, 1 / 2, 0, 0, fun _ _ ↦ 0)

/-- Dimensionless baseline continuum-to-sample transfer constant $C'_{0,\mathrm{g}}$ for
LABS-Grid across attaining node--pair sub-windows. -/
def gridTreeTransferZero {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : ℝ :=
  (chosenGridTransferParams q d M R).2.2.1

/-- Non-negativity of `gridTreeTransferZero`. -/
theorem gridTreeTransferZero_nonneg {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    0 ≤ gridTreeTransferZero q d M R := by
  classical
  unfold gridTreeTransferZero chosenGridTransferParams
  by_cases h : ValidGridPopSignal q d M R
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_gridTransferParams h)).2.2.1
  · rw [dite_eq_right h]

/-- Dimensionless Lipschitz tracking amplification constant $C'_{L,\mathrm{g}}$ for LABS-Grid
across attaining node--pair sub-windows. -/
def gridTreeTransferLip {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) : ℝ :=
  (chosenGridTransferParams q d M R).2.2.2.1

/-- Non-negativity of `gridTreeTransferLip`. -/
theorem gridTreeTransferLip_nonneg {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) :
    0 ≤ gridTreeTransferLip q d M R := by
  classical
  unfold gridTreeTransferLip chosenGridTransferParams
  by_cases h : ValidGridPopSignal q d M R
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_gridTransferParams h)).2.2.2.1
  · rw [dite_eq_right h]

/-- Node-level localization constant $C_{1,v}$ for LABS-Grid at population window
$(\alpha, \beta)$. -/
def gridNodeLocConst {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) (α β : ℝ) : ℝ :=
  let P := chosenGridTransferParams q d M R
  max (gridRetestLocConst q d M R σ)
    (locConst (P.2.2.2.2 α β) (σ : ℝ) (P.2.1 * gridKappa q d M R / 4)
      (P.1 / (32 * gridLambdaMax q d M R)) (gridLambdaMin q d M R / 4))

/-- Non-negativity of `gridNodeLocConst`. -/
theorem gridNodeLocConst_nonneg {N : ℕ} (q d : Fin N → ℝ) (M R : ℕ) (σ : NNReal) (α β : ℝ) :
    0 ≤ gridNodeLocConst q d M R σ α β :=
  (gridRetestLocConst_nonneg q d M R σ).trans (le_max_left _ _)

private lemma unit_mem_noiseGoodEvent_gt {Ω : Type*} {n : ℕ} {σ : NNReal} {ε : ℕ → Ω → ℝ}
    {ω : Ω} (hω : ω ∈ noiseGoodEvent n σ ε) :
    () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ ε t ω) := by
  rw [noiseGoodEvent_def, Set.mem_inter_iff] at hω ⊢
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
  exact hω

/-- Lemma S4.2 (`lem:gloc`): At any non-empty node $(\alpha, \beta) \in \mathcal{T}_{M,R}(g)$
tracked by $(s, e]$ at scale $C_\star \ge 0$, on $E_n$ for all sufficiently large $n$, the
pooled $M$-grid contrast exceeds $\frac{3}{4} \Lambda^{M,R}_{\mathrm{det}} n^{1/2}$ and any
empirical maximizer $\hat b$ satisfies $|\hat b - n c_M(\alpha, \beta)| \le
(C_{1,v} + C'_{0,\mathrm{g}} + C'_{L,\mathrm{g}} C_\star) \bar r_n$ (and $|\hat b -
\tau_{j^*}| \le C^{M,R}_{\mathrm{rt}} \bar r_n$ when $V(\alpha, \beta) = \{j^*\}$). -/
theorem grid_detection_and_localization {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} {σ : NNReal}
    (hN : 0 < N) (hM : 2 ≤ M) (hterm : GridPopTerminates q d M R)
    (hnondeg : GridPopNonDegenerate q d M R) (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) {α β : ℝ}
    (hnode : (α, β) ∈ gridPopTree q d M R) (hV : (popLiveKinks q α β).Nonempty)
    {Cstar : ℝ} (hC : 0 ≤ Cstar) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n Cstar α β s e →
      s < e ∧ e ≤ n ∧ (gridCandidateSet plCandidateSet M s e).Nonempty ∧
      ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        ω ∈ noiseGoodEvent n σ ε →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ bHat ∈ gridCandidateSet plCandidateSet M s e,
          (∀ b ∈ gridCandidateSet plCandidateSet M s e,
            gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) M s e b ≤
              gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) M s e bHat) →
          (3 / 4) * gridLambdaDet q d M R * Real.sqrt (n : ℝ) ≤
              gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) M s e bHat ∧
            |(bHat : ℝ) - (n : ℝ) * pooledArgmax q d M α β| ≤
              (gridNodeLocConst q d M R σ α β + gridTreeTransferZero q d M R +
                gridTreeTransferLip q d M R * Cstar) * rBar n ∧
            (∀ jstar : Fin N, popLiveKinks q α β = {jstar} →
              |(bHat : ℝ) - (triangularKink q n jstar : ℝ)| ≤
                gridRetestLocConst q d M R σ * rBar n) := by
  classical
  have hvalid : ValidGridPopSignal q d M R := ⟨hN, hM, hterm, hnondeg, hq, hq01, hd⟩
  have hP_eq : chosenGridTransferParams q d M R =
      Classical.choose (exists_gridTransferParams hvalid) := by
    unfold chosenGridTransferParams; exact dite_eq_left hvalid
  have hspec := Classical.choose_spec (exists_gridTransferParams hvalid)
  rw [← hP_eq] at hspec
  obtain ⟨hϰ, hϱ₀, _, _, hCr_all, htr_all⟩ := hspec
  have hp_ne : (α, β) ∈ gridPopNonemptyNodes q d M R := mem_gridPopNonemptyNodes.mpr ⟨hnode, hV⟩
  obtain ⟨hα0, hαβ, hβ1⟩ := gridPopTree_bounds hM hterm hq hd (α, β) hnode
  have hκ := gridKappa_pos (q := q) (d := d) (M := M) (R := R) hq hq01
  have hsep_grid : ∀ p ∈ gridIndexPairs M,
      let γ₁ := rescaledGridPoint α β M p.1; let γ₂ := rescaledGridPoint α β M p.2
      (∀ j ∈ popLiveKinks q γ₁ γ₂, γ₁ + gridKappa q d M R ≤ q j ∧ q j ≤ γ₂ - gridKappa q d M R) ∧
      (∀ j ∉ popLiveKinks q γ₁ γ₂, q j = γ₁ ∨ q j = γ₂ ∨
        q j + gridKappa q d M R ≤ γ₁ ∨ γ₂ + gridKappa q d M R ≤ q j) := fun p _ ↦
    gridKappa_sep_of_mem_gridPopPoints
      (rescaledGridPoint_mem_gridPopPoints_of_node (R := R) hnode p.1)
      (rescaledGridPoint_mem_gridPopPoints_of_node (R := R) hnode p.2)
  obtain ⟨n_red, hn_red⟩ := grid_window_max_reduction q d hM hα0 hαβ hβ1 hκ hC hσ
    (pooledAmplitude_pos_of_nonempty hM hαβ hq hd hV) (gridGapIota_pos hM hterm hq hd) hq hd
    hsep_grid (fun _ hp ↦ (mem_attainingGridPairs.mp hp).1)
    (attainingGridPairs_nonempty hM hαβ hq hd hV) (fun _ hp ↦ (mem_attainingGridPairs.mp hp).2)
    (fun _ hp hnot ↦ popAmplitude_le_pooledAmplitude_sub_gridGapIota hnode hV hp hnot)
  obtain ⟨n_tr, hn_tr⟩ := htr_all α β hp_ne Cstar hC σ hσ
  have hΛmin := gridLambdaMin_pos hN hM hterm hq hq01 hd
  have hΛmax_pos : 0 < gridLambdaMax q d M R :=
    hΛmin.trans_le (gridLambdaMin_le_gridLambdaMax hN hterm hq01)
  obtain ⟨n_dl, hn_dl⟩ := detection_and_localization d
    (a₀ := gridLambdaMin q d M R / 4)
    (ϰ' := (chosenGridTransferParams q d M R).1 / (32 * gridLambdaMax q d M R))
    (ϱ₁ := (chosenGridTransferParams q d M R).2.1 * gridKappa q d M R / 4)
    (C_r := (chosenGridTransferParams q d M R).2.2.2.2 α β)
    (abs_le_dMax d) (by positivity) (by positivity) (by positivity) (hCr_all α β) hσ
  have hsing_ex : ∃ n_s : ℕ, ∀ n ≥ n_s, ∀ jstar : Fin N, popLiveKinks q α β = {jstar} →
      ∀ s e : ℕ, TracksWindow n Cstar α β s e →
      ∀ {z f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t) →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ bHat ∈ plCandidateSet s e,
          (∀ b ∈ plCandidateSet s e,
            linContrast (fun t ↦ f t + z t) s e b ≤ linContrast (fun t ↦ f t + z t) s e bHat) →
          |(bHat : ℝ) - (triangularKink q n jstar : ℝ)| ≤
            gridRetestLocConst q d M R σ * rBar n := by
    by_cases hsing : ∃ jstar : Fin N, popLiveKinks q α β = {jstar}
    · obtain ⟨j₀, hj₀⟩ := hsing
      have hsep_full := hsep_grid (⟨0, by omega⟩, ⟨M - 1, by omega⟩)
        (fullPair_mem_gridIndexPairs hM)
      dsimp only at hsep_full
      rw [rescaledGridPoint_zero _ _ (by omega), rescaledGridPoint_last _ _ hM] at hsep_full
      obtain ⟨n_s, hn_s⟩ := single_kink_detection_and_localization q d hα0 hαβ hβ1 hκ
        (dMin_pos hN hd) (dMin_le_abs d) (abs_le_dMax d) hj₀
        (hsep_full.1 j₀ (hj₀ ▸ Finset.mem_singleton_self j₀)) hsep_full.2 hC hσ
      refine ⟨n_s, fun n hn jstar hjstar s e htr {z f θ₁ θ₂} hz hf hd_eq bHat hbHat hmax ↦ ?_⟩
      cases Finset.singleton_injective (hjstar.symm.trans hj₀)
      exact ((hn_s n hn s e htr).2.2.2.2 hz hf hd_eq bHat hbHat hmax).2
    · exact ⟨0, fun _ _ jstar hjstar ↦ absurd ⟨jstar, hjstar⟩ hsing⟩
  obtain ⟨n_s, hn_s⟩ := hsing_ex
  refine ⟨max (max (max n_red n_tr) (max n_dl n_s)) 3, fun n hn s e htr ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn; have hml := (le_max_left _ _).trans hn
  obtain ⟨hse, he_le, hcand, hred_max⟩ :=
    hn_red n (((le_max_left _ _).trans (le_max_left _ _)).trans hml) s e htr
  refine ⟨hse, he_le, hcand, fun {Ω ε ω f θ₁ θ₂} hω hf hd_eq bHat hbHat hbHat_max ↦ ?_⟩
  obtain ⟨h34_M, pHat, hpHat, hbHat_sub, hmax_sub⟩ :=
    hred_max (unit_mem_noiseGoodEvent_gt hω) hf hd_eq bHat hbHat hbHat_max
  have h34_det : (3 / 4) * gridLambdaDet q d M R * Real.sqrt (n : ℝ) ≤
      gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) M s e bHat :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (gridLambdaDet_le_node hnode hV) (by norm_num))
      (Real.sqrt_nonneg _)).trans h34_M
  have htr_sub := (gridTrack_rescaled hM hn3 hse.le hα0 hαβ hβ1 htr).2 pHat
    (mem_attainingGridPairs.mp hpHat).1
  obtain ⟨_, _, bStar, hbStar, hbStar_dist, hmarg, hamp_q, hquad, hext⟩ :=
    hn_tr n (((le_max_right _ _).trans (le_max_left _ _)).trans hml) pHat hpHat _ _ htr_sub
  have hg2_le : gridPoint s e M pHat.2 ≤ n := (gridPoint_le_e s e M hse.le pHat.2).trans he_le
  have hloc := hn_dl n (((le_max_left _ _).trans (le_max_right _ _)).trans hml)
    hω hf hd_eq _ _ hg2_le _ bStar hbStar hmarg hamp_q hquad hext bHat hbHat_sub hmax_sub
  have hhat_star : |(bHat : ℝ) - (bStar : ℝ)| ≤ gridNodeLocConst q d M R σ α β * rBar n :=
    hloc.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rBar_nonneg n))
  have htri := abs_add_le ((bHat : ℝ) - (bStar : ℝ))
    ((bStar : ℝ) - (n : ℝ) * pooledArgmax q d M α β)
  rw [sub_add_sub_cancel] at htri
  have hdist_c : |(bHat : ℝ) - (n : ℝ) * pooledArgmax q d M α β| ≤
      (gridNodeLocConst q d M R σ α β + gridTreeTransferZero q d M R +
        gridTreeTransferLip q d M R * Cstar) * rBar n := by
    have hbStar' : |(bStar : ℝ) - (n : ℝ) * pooledArgmax q d M α β| ≤
        (gridTreeTransferZero q d M R + gridTreeTransferLip q d M R * Cstar) * rBar n :=
      hbStar_dist
    linarith [htri, hhat_star, hbStar',
      show gridNodeLocConst q d M R σ α β * rBar n +
        (gridTreeTransferZero q d M R + gridTreeTransferLip q d M R * Cstar) * rBar n =
        (gridNodeLocConst q d M R σ α β + gridTreeTransferZero q d M R +
          gridTreeTransferLip q d M R * Cstar) * rBar n by ring]
  refine ⟨h34_det, hdist_c, fun jstar hjstar ↦ ?_⟩
  have hp_full : pHat = (⟨0, by omega⟩, ⟨M - 1, by omega⟩) := by
    have hatt_eq := (pooledArgmax_singleton hM hαβ hq hd hjstar).2.2.2.2
    rw [hatt_eq, Finset.mem_singleton] at hpHat; exact hpHat
  rw [hp_full, gridPoint_zero s e M (by omega), gridPoint_last s e M hM] at hbHat_sub hmax_sub
  exact hn_s n (((le_max_right _ _).trans (le_max_right _ _)).trans hml) jstar hjstar s e htr
    (unit_mem_noiseGoodEvent_gt hω) hf hd_eq bHat hbHat_sub hmax_sub

/-- Lemma S4.3 (`lem:grt`): On any Case B look-ahead re-test window $w \in \mathcal{R}_{M,R}(g)$
tracked by $(s', e']$ at fixed scale $K \ge 0$, for $n \ge n_0(K)$ on $E_n$, the pooled $R$-grid
contrast exceeds $\frac{3}{4} \Lambda^{M,R}_{\mathrm{det}} n^{1/2}$ and any maximizer $\hat b'$
satisfies $|\hat b' - \tau_{j^*}| \le C^{M,R}_{\mathrm{rt}} \bar r_n$ with a $K$-independent
constant $C^{M,R}_{\mathrm{rt}}$. -/
theorem grid_retest_localization {N : ℕ} {q d : Fin N → ℝ} {M R : ℕ} {σ : NNReal}
    (hN : 0 < N) (hM : 2 ≤ M) (hR : 2 ≤ R) (hterm : GridPopTerminates q d M R)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    (hσ : 0 < (σ : ℝ)) {w : ℝ × ℝ} (hw : w ∈ gridPopRetestWindows q d M R)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s' e' : ℕ, TracksWindow n K w.1 w.2 s' e' →
      s' < e' ∧ e' ≤ n ∧ (gridCandidateSet plCandidateSet R s' e').Nonempty ∧
      ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        ω ∈ noiseGoodEvent n σ ε →
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        ∀ bHat' ∈ gridCandidateSet plCandidateSet R s' e',
          (∀ b ∈ gridCandidateSet plCandidateSet R s' e',
            gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) R s' e' b ≤
              gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) R s' e' bHat') →
          (3 / 4) * gridLambdaDet q d M R * Real.sqrt (n : ℝ) ≤
              gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) R s' e' bHat' ∧
            ∀ jstar : Fin N, popLiveKinks q w.1 w.2 = {jstar} →
              |(bHat' : ℝ) - (triangularKink q n jstar : ℝ)| ≤
                gridRetestLocConst q d M R σ * rBar n := by
  obtain ⟨hw0, hw_lt, hw1, jstar, hsing⟩ := gridPopRetestWindows_singleton hM hterm hq hd hw
  have hwA := (mem_gridPopRetestWindows.mp hw).1
  obtain ⟨p, hp_tree, hp_V, _, hp_eq⟩ := mem_gridPopAllRetestWindows.mp hwA
  have hsep_w := gridKappa_sep_retest hM hR hterm hq hd hp_tree hp_V
  rcases Prod.ext_iff.mp hp_eq with ⟨hp1, hp2⟩
  dsimp only at hsep_w hp1 hp2
  rw [hp1, hp2] at hsep_w
  have hκ := gridKappa_pos (q := q) (d := d) (M := M) (R := R) hq hq01
  have hamp_pos := popAmplitude_pos_of_nonempty hw_lt hq hd
    ⟨jstar, hsing ▸ Finset.mem_singleton_self jstar⟩
  have hsep_sub : ∀ r ∈ gridIndexPairs R,
      let γ₁ := rescaledGridPoint w.1 w.2 R r.1; let γ₂ := rescaledGridPoint w.1 w.2 R r.2
      (∀ j ∈ popLiveKinks q γ₁ γ₂, γ₁ + gridKappa q d M R ≤ q j ∧ q j ≤ γ₂ - gridKappa q d M R) ∧
      (∀ j ∉ popLiveKinks q γ₁ γ₂, q j = γ₁ ∨ q j = γ₂ ∨
        q j + gridKappa q d M R ≤ γ₁ ∨ γ₂ + gridKappa q d M R ≤ q j) := fun r _ ↦
    gridKappa_sep_of_mem_gridPopPoints
      (rescaledGridPoint_mem_gridPopPoints_of_retest hwA r.1)
      (rescaledGridPoint_mem_gridPopPoints_of_retest hwA r.2)
  let fullP : Fin R × Fin R := (⟨0, by omega⟩, ⟨R - 1, by omega⟩)
  obtain ⟨n_red, hn_red⟩ := grid_window_max_reduction q d hR hw0 hw_lt hw1 hκ hK hσ hamp_pos
    (gridRetestGapIota_pos hM hR hterm hq hd) hq hd hsep_sub
    (Finset.singleton_subset_iff.mpr (fullPair_mem_gridIndexPairs hR))
    ⟨fullP, Finset.mem_singleton_self _⟩
    (fun r hr ↦ by rw [Finset.mem_singleton.mp hr, rescaledGridPoint_zero _ _ (by omega),
      rescaledGridPoint_last _ _ hR])
    (fun r hr hnot ↦
      popAmplitude_retest_subwindow_le_sub_gridRetestGapIota hR hw hr
        (Finset.mem_singleton.not.mp hnot))
  obtain ⟨n_sk, hn_sk⟩ := single_kink_detection_and_localization q d hw0 hw_lt hw1 hκ
    (dMin_pos hN hd) (dMin_le_abs d) (abs_le_dMax d) hsing
    (hsep_w.2.1 jstar (hsing ▸ Finset.mem_singleton_self jstar)) hsep_w.2.2 hK hσ
  refine ⟨max n_red n_sk, fun n hn s' e' htr ↦ ?_⟩
  obtain ⟨hse, he_le, hcand, hred_max⟩ := hn_red n ((le_max_left _ _).trans hn) s' e' htr
  obtain ⟨_, _, _, _, hsk_max⟩ := hn_sk n ((le_max_right _ _).trans hn) s' e' htr
  refine ⟨hse, he_le, hcand, fun {Ω ε ω f θ₁ θ₂} hω hf hd_eq bHat' hbHat' hbHat'_max ↦ ?_⟩
  obtain ⟨h34_w, pHat, hpHat, hbHat'_sub, hmax_sub⟩ :=
    hred_max (unit_mem_noiseGoodEvent_gt hω) hf hd_eq bHat' hbHat' hbHat'_max
  have h34_det : (3 / 4) * gridLambdaDet q d M R * Real.sqrt (n : ℝ) ≤
      gridContrast plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) R s' e' bHat' :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (gridLambdaDet_le_retest hw) (by norm_num))
      (Real.sqrt_nonneg _)).trans h34_w
  rw [Finset.mem_singleton] at hpHat
  rw [hpHat, gridPoint_zero s' e' R (by omega), gridPoint_last s' e' R hR] at hbHat'_sub hmax_sub
  refine ⟨h34_det, fun j' hj' ↦ ?_⟩
  cases Finset.singleton_injective (hj'.symm.trans hsing)
  exact (hsk_max hω hf hd_eq bHat' hbHat'_sub hmax_sub).2

end GridTransferConstantsAndLocalization

end Papers.arxiv_2608_21122

end

end
