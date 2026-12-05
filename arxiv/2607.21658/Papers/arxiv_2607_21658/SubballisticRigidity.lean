module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.Spectrum
public import Papers.arxiv_2607_21658.ExactCount
public import Papers.arxiv_2607_21658.Variational
public import Papers.arxiv_2607_21658.PhaseTransition

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Subballistic Rigidity and Fiber Localization

Defines the fiber-conditioned empirical probability `fiberProb F j n P` on the directional fiber
`{x ∈ B(n) : cursor x = j}` in `L_F = F ≀ ℤ`, establishes exponential localization around the
variational maximizer `optPoint r |β|` with rate at least `δ_ε(|β|) / 2` for `|β| < 1`
(`fiberProb_dist_optPoint_le`) and across `|β| ≤ 1` (`fiberProb_dist_optPoint_exp_le`,
`tendsto_fiberProb_dist_optPoint`), and derives subballistic rigidity for
`|β| < β*` together with its ballistic fiber counterpart for `β* < |β| ≤ 1`.

## Main declarations

* `Papers.arxiv_2607_21658.fiberProb`, `Papers.arxiv_2607_21658.fiberProb_def`,
  `Papers.arxiv_2607_21658.fiberProb_nonneg`, `Papers.arxiv_2607_21658.fiberProb_le_one`,
  `Papers.arxiv_2607_21658.fiberProb_neg`.
* `Papers.arxiv_2607_21658.deltaEps_pos_of_mem_Ico`,
  `Papers.arxiv_2607_21658.fiberProb_dist_optPoint_le`,
  `Papers.arxiv_2607_21658.fiberProb_metricDist_optPoint_le`,
  `Papers.arxiv_2607_21658.fiberProb_dist_optPoint_exp_le`,
  `Papers.arxiv_2607_21658.fiberProb_metricDist_optPoint_exp_le`,
  `Papers.arxiv_2607_21658.tendsto_fiberProb_dist_optPoint`.
* `Papers.arxiv_2607_21658.subballistic_backtracking_pos`,
  `Papers.arxiv_2607_21658.tendsto_fiberProb_hullLength_subballistic`,
  `Papers.arxiv_2607_21658.tendsto_fiberProb_lampDensity_subballistic`,
  `Papers.arxiv_2607_21658.tendsto_fiberProb_backtracking_subballistic`,
  `Papers.arxiv_2607_21658.subballisticRigidity_exp_bound`.
* `Papers.arxiv_2607_21658.fiberProb_hullLength_ballistic_le`,
  `Papers.arxiv_2607_21658.tendsto_fiberProb_hullLength_ballistic`,
  `Papers.arxiv_2607_21658.fiberProb_lampDensity_ballistic_le`,
  `Papers.arxiv_2607_21658.tendsto_fiberProb_lampDensity_ballistic`,
  `Papers.arxiv_2607_21658.fiberProb_backtracking_ballistic_le`,
  `Papers.arxiv_2607_21658.tendsto_fiberProb_backtracking_ballistic`.

## Source correspondence

Corresponds to Section 1 (line 92) and Section 5 (`\label{thm:rigidity}`, lines 397–411) of
`arXiv:2607.21658v1`.

## Formalization Notes

None for the subballistic rigidity and ballistic fiber localization results in this module; all
statements hold under standard Lean axioms.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2607_21658

/-! ### 1. Fiber-Conditioned Probability -/

section FiberProbability

/-- The empirical probability of `P` conditioned on the directional ball fiber
`{x ∈ B(n) : cursor x = j}` in `L_F = F ≀ ℤ`, defined without `[DecidableEq]` or
`[DecidablePred]`. -/
noncomputable def fiberProb (F : Type*) [Group F] [Fintype F] (j : ℤ) (n : ℕ)
    (P : Lamplighter F → Prop) : ℝ := by
  classical
  exact (((fiberFinset (stdGenFinset F) cursorHom j n).filter P).card : ℝ) /
    (fiberCount (stdGenFinset F) cursorHom j n : ℝ)

/-- Definitional characterization of `fiberProb` for arbitrary decidability instances. -/
theorem fiberProb_def (F : Type*) [Group F] [Fintype F] [DecidableEq (Lamplighter F)]
    (j : ℤ) (n : ℕ) (P : Lamplighter F → Prop) [DecidablePred P] :
    fiberProb F j n P =
      (((fiberFinset (stdGenFinset F) cursorHom j n).filter P).card : ℝ) /
        (fiberCount (stdGenFinset F) cursorHom j n : ℝ) := by
  classical
  unfold fiberProb
  congr 3
  ext x
  simp [mem_fiberFinset_iff]

/-- `fiberProb F j n P` is always nonnegative. -/
theorem fiberProb_nonneg (F : Type*) [Group F] [Fintype F] (j : ℤ) (n : ℕ)
    (P : Lamplighter F → Prop) :
    0 ≤ fiberProb F j n P := by
  classical
  rw [fiberProb_def]
  positivity

/-- `fiberProb F j n P` is at most `1`. -/
theorem fiberProb_le_one (F : Type*) [Group F] [Fintype F] (j : ℤ) (n : ℕ)
    (P : Lamplighter F → Prop) :
    fiberProb F j n P ≤ 1 := by
  classical
  rw [fiberProb_def]
  have hcard : ((fiberFinset (stdGenFinset F) cursorHom j n).filter P).card ≤
      fiberCount (stdGenFinset F) cursorHom j n := by
    rw [← card_fiberFinset]
    exact Finset.card_filter_le _ _
  exact div_le_one_of_le₀ (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- Monotonicity of `fiberProb` with respect to predicate implication on the fiber. -/
theorem fiberProb_mono {F : Type*} [Group F] [Fintype F] {j : ℤ} {n : ℕ}
    {P Q : Lamplighter F → Prop}
    (hPQ : ∀ x : Lamplighter F,
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x ≤ n →
      cursor x = j → P x → Q x) :
    fiberProb F j n P ≤ fiberProb F j n Q := by
  classical
  rw [fiberProb_def, fiberProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [Finset.mem_filter, mem_fiberFinset_iff] at hx ⊢
  refine ⟨hx.1, hPQ x hx.1.2.1 ?_ hx.2⟩
  rw [← toAdd_cursorHom]
  exact hx.1.2.2

/-- If no element of the fiber satisfies `P`, then `fiberProb F j n P = 0`. -/
theorem fiberProb_eq_zero_of_forall_not {F : Type*} [Group F] [Fintype F] {j : ℤ} {n : ℕ}
    {P : Lamplighter F → Prop}
    (hP : ∀ x : Lamplighter F,
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x ≤ n →
      cursor x = j → ¬ P x) :
    fiberProb F j n P = 0 := by
  classical
  rw [fiberProb_def]
  have hempty : (fiberFinset (stdGenFinset F) cursorHom j n).filter P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_filter, mem_fiberFinset_iff] at hx
    exact hP x hx.1.2.1 (by rw [← toAdd_cursorHom]; exact hx.1.2.2) hx.2
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Symmetry of `fiberProb` under cursor reversal `flipAut F`. -/
theorem fiberProb_neg (F : Type*) [Group F] [Fintype F] (j : ℤ) (n : ℕ)
    (P : Lamplighter F → Prop) :
    fiberProb F (-j) n (fun x ↦ P (flipAut F x)) = fiberProb F j n P := by
  classical
  rw [fiberProb_def, fiberProb_def, fiberCount_neg_lamplighter]
  congr 2
  refine Finset.card_bij (fun x _ ↦ flipAut F x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, mem_fiberFinset_iff] at hx ⊢
    refine ⟨⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top _, ?_, ?_⟩, hx.2⟩
    · rw [wordLength_flipAut]; exact hx.1.2.1
    · rw [toAdd_cursorHom, cursor_flipAut]
      have hcur : cursor x = -j := by rw [← toAdd_cursorHom]; exact hx.1.2.2
      rw [hcur, neg_neg]
  · intro _ _ _ _ hxy
    exact (flipAut F).injective hxy
  · intro y hy
    refine ⟨flipAut F y, ?_, flipAut_flipAut y⟩
    rw [Finset.mem_filter, mem_fiberFinset_iff] at hy ⊢
    refine ⟨⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top _, ?_, ?_⟩, ?_⟩
    · rw [wordLength_flipAut]; exact hy.1.2.1
    · rw [toAdd_cursorHom, cursor_flipAut]
      have hcur : cursor y = j := by rw [← toAdd_cursorHom]; exact hy.1.2.2
      rw [hcur]
    · simpa [flipAut_flipAut] using hy.2

/-- Symmetry of `fiberProb` in `j ↦ -j` for any `flipAut`-invariant predicate. -/
theorem fiberProb_neg_of_invariant {F : Type*} [Group F] [Fintype F] {j : ℤ} {n : ℕ}
    {P : Lamplighter F → Prop} (hinv : ∀ x : Lamplighter F, P (flipAut F x) ↔ P x) :
    fiberProb F (-j) n P = fiberProb F j n P := by
  have h1 : fiberProb F (-j) n P = fiberProb F (-j) n (fun x ↦ P (flipAut F x)) := by
    refine le_antisymm ?_ ?_ <;> refine fiberProb_mono fun x _ _ hx ↦ ?_
    · exact (hinv x).mpr hx
    · exact (hinv x).mp hx
  rw [h1, fiberProb_neg]

/-- Upper bound for `fiberProb` of a `(hullLength, lampCount)`-predicate at nonnegative cursor `j`
when the variational functional is bounded above by `B` on every feasible filtered triple. -/
theorem fiberProb_hull_lamp_le_of_forall {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    (j n : ℕ) (P : ℕ × ℕ → Prop) {B : ℝ}
    (hB : ∀ eMinus ePlus k : ℕ,
      2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus + k ≤ n + j →
      k ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus →
      P (j + eMinus + ePlus, k + forcedEndCount eMinus ePlus) →
      variationalFunctional ((Fintype.card F - 1 : ℕ) : ℝ)
          (((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ) : ℝ) / (n + 2 : ℝ),
            (k : ℝ) / (n + 2 : ℝ)) ≤ B) :
    fiberProb F (j : ℤ) n (fun x ↦ P (hullLength x, lampCount x)) ≤
      (n + 1 : ℝ) ^ 3 * ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2 *
        Real.exp ((n + 2 : ℝ) * B) /
        (fiberCount (stdGenFinset F) cursorHom (j : ℤ) n : ℝ) := by
  classical
  rw [fiberProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [card_fiberFinset_filter_lamplighter (F := F) j n P]
  exact fiberTermFilterCount_cast_le_of_forall (one_le_card_sub_one (F := F)) P hB

end FiberProbability

/-! ### 2. Variational Gap Persistence and Exponential Fiber Localization -/

section FiberLocalization

/-- For every `r > 0`, `β ∈ [0, 1)`, and `ε > 0`, the variational gap `deltaEps r β ε` is
strictly positive (even when `Δ_β \ B(optPoint r β, ε)` is empty). -/
theorem deltaEps_pos_of_mem_Ico {r β ε : ℝ} (hr : 0 < r) (hβ : β ∈ Ico (0 : ℝ) 1) (hε : 0 < ε) :
    0 < deltaEps r β ε := by
  by_cases hne : (variationalPolytope β \ Metric.ball (optPoint r β) ε).Nonempty
  · exact deltaEps_pos hr ⟨hβ.1, hβ.2.le⟩ hε hne
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [deltaEps_def, hne, Set.image_empty, Real.sSup_empty, sub_zero]
    exact spectrum_pos_of_mem_Ico hr hβ

private lemma exists_mem_variationalPolytope_dist_le {α β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ variationalPolytope α) :
    ∃ q ∈ variationalPolytope β, dist p q ≤ |α - β| := by
  rcases p with ⟨ℓ, μ⟩
  rw [mem_variationalPolytope_iff] at hp
  rcases hp with ⟨hαℓ, h0μ, hμℓ, hbud⟩
  rcases le_total α β with hαβ | hβα
  · rw [abs_of_nonpos (sub_nonpos.mpr hαβ), neg_sub]
    by_cases hβℓ : β ≤ ℓ
    · refine ⟨(ℓ, μ), mem_variationalPolytope_iff.mpr ⟨hβℓ, h0μ, hμℓ, by linarith⟩, ?_⟩
      simp [dist_self]
      linarith
    · have hℓβ : ℓ < β := not_le.mp hβℓ
      refine ⟨(β, max 0 (μ - (β - α))), mem_variationalPolytope_iff.mpr ⟨le_rfl, le_max_left _ _,
        max_le hβ.1 (by linarith), ?_⟩, ?_⟩
      · dsimp only
        cases max_cases 0 (μ - (β - α)) with
        | inl h => rw [h.1]; linarith [hβ.2]
        | inr h => rw [h.1]; linarith
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
        refine ⟨by rw [abs_of_nonpos (by linarith)]; linarith, ?_⟩
        cases max_cases 0 (μ - (β - α)) with
        | inl h => rw [h.1, sub_zero, abs_of_nonneg h0μ]; linarith [h.2]
        | inr h => rw [h.1, sub_sub_cancel, abs_of_nonneg (by linarith)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hβα)]
    by_cases hbudβ : μ + 2 * ℓ - β ≤ 1
    · refine ⟨(ℓ, μ), mem_variationalPolytope_iff.mpr ⟨hβα.trans hαℓ, h0μ, hμℓ, hbudβ⟩, ?_⟩
      simp [dist_self]
      linarith
    · by_cases hμ_ge : α - β ≤ μ
      · refine ⟨(ℓ, μ - (α - β)), mem_variationalPolytope_iff.mpr
          ⟨hβα.trans hαℓ, sub_nonneg.mpr hμ_ge, by linarith, by dsimp only; linarith⟩, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_right (abs_nonneg _), sub_sub_cancel, abs_of_nonneg (by linarith)]
      · have hμ_lt : μ < α - β := not_le.mp hμ_ge
        by_cases h2ℓ : 2 * ℓ - β ≤ 1
        · refine ⟨(ℓ, 0), mem_variationalPolytope_iff.mpr
            ⟨hβα.trans hαℓ, le_rfl, hβ.1.trans (hβα.trans hαℓ), by dsimp only; linarith⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
            max_eq_right (abs_nonneg _), abs_of_nonneg h0μ]
          exact hμ_lt.le
        · have h2ℓ_gt : 1 < 2 * ℓ - β := not_le.mp h2ℓ
          refine ⟨((1 + β) / 2, 0), mem_variationalPolytope_iff.mpr
            ⟨by linarith [hβ.2], le_rfl, by linarith [hβ.1], by dsimp only; linarith⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
          exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith,
            by rw [abs_of_nonneg h0μ]; exact hμ_lt.le⟩

private lemma exists_gap_margin {r β ε : ℝ} (hr : 0 < r) (hβ : β ∈ Ico (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ θ > 0, ∀ q ∈ variationalPolytope β, ε - θ ≤ dist q (optPoint r β) →
      variationalFunctional r q ≤ spectrum r β - (7 / 8 : ℝ) * deltaEps r β ε := by
  let δ : ℝ := deltaEps r β ε
  have hδ : 0 < δ := deltaEps_pos_of_mem_Ico hr hβ hε
  let Fset : Set (ℝ × ℝ) :=
    variationalPolytope β ∩ (variationalFunctional r) ⁻¹' Ici (spectrum r β - (7 / 8 : ℝ) * δ)
  have hF_closed : IsClosed Fset :=
    (continuousOn_variationalFunctional r |>.mono fun q hq ↦ by
      rw [mem_variationalPolytope_iff] at hq
      exact ⟨hq.2.1, hq.2.2.1⟩).preimage_isClosed_of_isClosed
      (isClosed_variationalPolytope β) isClosed_Ici
  have hF_cpt : IsCompact Fset :=
    (isCompact_variationalPolytope β).of_isClosed_subset hF_closed Set.inter_subset_left
  have hopt_mem : optPoint r β ∈ Fset := by
    refine ⟨optPoint_mem_variationalPolytope hr ⟨hβ.1, hβ.2.le⟩, ?_⟩
    rw [Set.mem_preimage, Set.mem_Ici, variationalFunctional_optPoint hr ⟨hβ.1, hβ.2.le⟩]
    linarith
  have hF_lt : ∀ q ∈ Fset, dist q (optPoint r β) < ε := by
    intro q hq
    by_contra! hge
    have hbdd : BddAbove (variationalFunctional r ''
        (variationalPolytope β \ Metric.ball (optPoint r β) ε)) :=
      ⟨spectrum r β, by
        rintro _ ⟨p, hp, rfl⟩
        exact variationalFunctional_le_spectrum hr ⟨hβ.1, hβ.2.le⟩ hp.1⟩
    have hle : variationalFunctional r q ≤
        sSup (variationalFunctional r ''
          (variationalPolytope β \ Metric.ball (optPoint r β) ε)) :=
      le_csSup hbdd ⟨q, ⟨hq.1, by simpa [Metric.mem_ball] using hge⟩, rfl⟩
    have hsup : sSup (variationalFunctional r ''
        (variationalPolytope β \ Metric.ball (optPoint r β) ε)) = spectrum r β - δ := by
      dsimp only [δ]; rw [deltaEps_def]; ring
    have hqF := hq.2
    rw [Set.mem_preimage, Set.mem_Ici] at hqF
    linarith
  have hcont_dist : ContinuousOn (fun q : ℝ × ℝ ↦ dist q (optPoint r β)) Fset :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := hF_cpt.exists_isMaxOn ⟨optPoint r β, hopt_mem⟩ hcont_dist
  have hd_lt : dist q₀ (optPoint r β) < ε := hF_lt q₀ hq₀_mem
  refine ⟨(ε - dist q₀ (optPoint r β)) / 2, by linarith, fun q hq_poly hq_dist ↦ ?_⟩
  by_contra! hgt
  have hle_max : dist q (optPoint r β) ≤ dist q₀ (optPoint r β) :=
    hq₀_max ⟨hq_poly, by rw [Set.mem_preimage, Set.mem_Ici]; exact hgt.le⟩
  linarith

private lemma abs_natAbs_floor_mul_sub_le (β : ℝ) (n : ℕ) :
    |((⌊β * (n : ℝ)⌋.natAbs : ℕ) : ℝ) - (|β|) * (n : ℝ)| ≤ 1 := by
  rw [Nat.cast_natAbs, Int.cast_abs, show (|β|) * (n : ℝ) = |β * (n : ℝ)| by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have h1 := Int.sub_one_lt_floor (β * (n : ℝ))
  have h2 := Int.floor_le (β * (n : ℝ))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_const_div_add_two {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_nhds_zero_nat)
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hc (by exact_mod_cast hn1) (by linarith)

private lemma tendsto_poly_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
      hc)
  have h2 := (tendsto_const_nhds (x := c⁻¹ ^ 3 * Real.exp c)).mul h1
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply]
  calc (c⁻¹ ^ 3 * Real.exp c) * ((c * ((n : ℝ) + 1)) ^ 3 * Real.exp (-(c * ((n : ℝ) + 1))))
      = (c⁻¹ * c) ^ 3 * ((n : ℝ) + 1) ^ 3 *
          (Real.exp c * Real.exp (-(c * ((n : ℝ) + 1)))) := by
        rw [mul_pow, ← mul_pow]; ring
    _ = ((n : ℝ) + 1) ^ 3 * Real.exp (-c * (n : ℝ)) := by
        rw [inv_mul_cancel₀ hc.ne', one_pow, one_mul, ← Real.exp_add]
        congr 2
        ring

private lemma abs_div_add_two_sub_div_le {a b n : ℕ} {c : ℝ} (hn_pos : 0 < (n : ℝ))
    (ha : |(a : ℝ) - (b : ℝ)| ≤ c) (hb : (b : ℝ) / (n : ℝ) ≤ 1) :
    |(a : ℝ) / ((n : ℝ) + 2) - (b : ℝ) / (n : ℝ)| ≤ (c + 2) / ((n : ℝ) + 2) := by
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdiff : (a : ℝ) / ((n : ℝ) + 2) - (b : ℝ) / (n : ℝ) =
      (((a : ℝ) - (b : ℝ)) - 2 * ((b : ℝ) / (n : ℝ))) / ((n : ℝ) + 2) := by
    field_simp [hn_pos.ne', hn2_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos hn2_pos]
  refine div_le_div_of_nonneg_right ?_ hn2_pos.le
  calc |((a : ℝ) - (b : ℝ)) - 2 * ((b : ℝ) / (n : ℝ))|
      ≤ |(a : ℝ) - (b : ℝ)| + |2 * ((b : ℝ) / (n : ℝ))| := abs_sub _ _
    _ ≤ c + 2 * 1 := by
      gcongr
      rw [abs_of_nonneg (by positivity)]
      linarith
    _ = c + 2 := by ring

private lemma dist_fiberTerm_rescaled_le {j eMinus ePlus k n : ℕ} (hn : 1 ≤ n) (hj : j ≤ n)
    (hbud : 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus + k ≤ n + j)
    (hkM : k ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus) :
    let L := j + eMinus + ePlus
    let f := forcedEndCount eMinus ePlus
    let M := L + 1 - f
    let m := k + f
    (((M : ℝ) / ((n : ℝ) + 2), (k : ℝ) / ((n : ℝ) + 2)) ∈
        {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}) ∧
      dist (((M : ℝ) / ((n : ℝ) + 2), (k : ℝ) / ((n : ℝ) + 2)))
          (((L : ℝ) / (n : ℝ), (m : ℝ) / (n : ℝ))) ≤ 4 / ((n : ℝ) + 2) := by
  intro L f M m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hL_le : L ≤ n := by omega
  have hf_le_L1 : f ≤ L + 1 := by
    dsimp only [L, f]
    have := forcedEndCount_le_add eMinus ePlus
    omega
  have hf_le_two : f ≤ 2 := forcedEndCount_le_two eMinus ePlus
  have hjL : j ≤ L := by omega
  have hm_le : m ≤ n := by omega
  have hM_le : M ≤ n + 2 := by omega
  refine ⟨⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hkM) hn2_pos.le,
    (div_le_one hn2_pos).mpr (by exact_mod_cast hM_le)⟩, ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  have hML_abs : |(M : ℝ) - (L : ℝ)| ≤ 1 := by
    have hM_cast : (M : ℝ) = (L : ℝ) + 1 - (f : ℝ) := by
      dsimp only [M]; rw [Nat.cast_sub hf_le_L1, Nat.cast_add, Nat.cast_one]
    rw [hM_cast]
    have hf_real : (0 : ℝ) ≤ (f : ℝ) ∧ (f : ℝ) ≤ 2 :=
      ⟨Nat.cast_nonneg f, by exact_mod_cast hf_le_two⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hkm_abs : |(k : ℝ) - (m : ℝ)| ≤ 2 := by
    have hm_cast : (m : ℝ) = (k : ℝ) + (f : ℝ) := by dsimp only [m]; push_cast; rfl
    rw [hm_cast]
    have hf_real : (0 : ℝ) ≤ (f : ℝ) ∧ (f : ℝ) ≤ 2 :=
      ⟨Nat.cast_nonneg f, by exact_mod_cast hf_le_two⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨(abs_div_add_two_sub_div_le hn_pos hML_abs
      ((div_le_one hn_pos).mpr (by exact_mod_cast hL_le))).trans
      (div_le_div_of_nonneg_right (by norm_num) hn2_pos.le),
    (abs_div_add_two_sub_div_le hn_pos hkm_abs
      ((div_le_one hn_pos).mpr (by exact_mod_cast hm_le))).trans
      (div_le_div_of_nonneg_right (by norm_num) hn2_pos.le)⟩

private lemma fiberCount_eq_natAbs_local {F : Type*} [Group F] [Fintype F] (j : ℤ) (n : ℕ) :
    fiberCount (stdGenFinset F) cursorHom (j.natAbs : ℤ) n =
      fiberCount (stdGenFinset F) cursorHom j n := by
  rcases le_total 0 j with hj | hj
  · rw [Int.natAbs_of_nonneg hj]
  · have heq : -(j.natAbs : ℤ) = j := by have := Int.ofNat_natAbs_of_nonpos hj; omega
    conv_rhs => rw [← heq]
    rw [fiberCount_neg_lamplighter]

private lemma fiberProb_eq_natAbs_hull_lamp {F : Type*} [Group F] [Fintype F] (j : ℤ) (n : ℕ)
    (P : ℕ × ℕ → Prop) :
    fiberProb F j n (fun x ↦ P (hullLength x, lampCount x)) =
      fiberProb F (j.natAbs : ℤ) n (fun x ↦ P (hullLength x, lampCount x)) := by
  rcases le_total 0 j with hj | hj
  · rw [Int.natAbs_of_nonneg hj]
  · have heq : -(j.natAbs : ℤ) = j := by have := Int.ofNat_natAbs_of_nonpos hj; omega
    conv_lhs => rw [← heq]
    exact fiberProb_neg_of_invariant fun x ↦ by rw [hullLength_flipAut, lampCount_flipAut]

private lemma exp_bound_of_eventually_le {f : ℕ → ℝ} {δ : ℝ} (hf_le_one : ∀ n : ℕ, f n ≤ 1)
    (hδ : 0 < δ)
    (h_ev : ∃ C₀ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, f n ≤ C₀ * Real.exp (-δ * (n : ℝ))) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → f n ≤ C * Real.exp (-δ * (n : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, N₀, hN₀⟩ := h_ev
  refine ⟨max C₀ (Real.exp (δ * (N₀ : ℝ))), lt_of_lt_of_le hC₀_pos (le_max_left _ _),
    fun n _ ↦ ?_⟩
  by_cases hn_big : N₀ ≤ n
  · exact (hN₀ n hn_big).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le)
  · have hn_lt : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (not_le.mp hn_big).le
    have h1 : (1 : ℝ) ≤ Real.exp (δ * (N₀ : ℝ)) * Real.exp (-δ * (n : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    exact (hf_le_one n).trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))

private lemma tendsto_zero_of_exp_bound {f : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf0 : ∀ n : ℕ, 0 ≤ f n)
    (hf_exp : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → f n ≤ C * Real.exp (-δ * (n : ℝ))) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hf_exp
  have hupp : Tendsto (fun n : ℕ ↦ C * Real.exp (-δ * (n : ℝ))) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
    simpa [Function.comp_def] using (tendsto_const_nhds (x := C)).mul h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Filter.Eventually.of_forall hf0) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  exact hC n hn1

/-- Exponential localization within any fiber `⌊β n⌋` for `β ∈ (-1, 1)`: the probability that
`(hullLength x / n, lampCount x / n)` lies at `ℓ^∞`-distance at least `ε` from `optPoint r |β|`
decays at least at rate `deltaEps r |β| ε / 2`. -/
theorem fiberProb_dist_optPoint_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ max
          |(hullLength x : ℝ) / (n : ℝ) -
            (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|).1|
          |(lampCount x : ℝ) / (n : ℝ) -
            (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|).2|) ≤
        C * Real.exp (-(deltaEps ((Fintype.card F - 1 : ℕ) : ℝ) |β| ε / 2) * (n : ℝ)) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  have hβ_abs_lt : |β| < 1 := abs_lt.mpr hβ
  have hβa_ico : |β| ∈ Ico (0 : ℝ) 1 := ⟨abs_nonneg β, hβ_abs_lt⟩
  have hβa_icc : |β| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg β, hβ_abs_lt.le⟩
  let δ : ℝ := deltaEps (r : ℝ) |β| ε
  have hδ : 0 < δ := deltaEps_pos_of_mem_Ico hr hβa_ico hε
  obtain ⟨θ, hθ_pos, hθ_gap⟩ := exists_gap_margin (r := (r : ℝ)) hr hβa_ico hε
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
  have hW_cpt : IsCompact W := by
    have hsub : W ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p hp ↦
      ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
    have hclosed : IsClosed W := by
      have heq : W = {p : ℝ × ℝ | 0 ≤ p.2} ∩ ({p | p.2 ≤ p.1} ∩ {p | p.1 ≤ 1}) := by
        ext p; simp [W]
      rw [heq]
      exact (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_fst).inter
          (isClosed_le continuous_fst continuous_const))
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hW_uc : UniformContinuousOn (variationalFunctional (r : ℝ)) W :=
    hW_cpt.uniformContinuousOn_of_continuous
      ((continuousOn_variationalFunctional (r : ℝ)).mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hW_uc (δ / 8) (by positivity)
  have hlog_tend :
      Tendsto (fun n : ℕ ↦
          Real.log (fiberCount (stdGenFinset F) cursorHom ⌊β * (n : ℝ)⌋ n : ℝ) / (n : ℝ))
        atTop (𝓝 (spectrum (r : ℝ) |β|)) := by
    have hspec_eq : spectrum (r : ℝ) |β| = spectrum (r : ℝ) β := by
      rw [spectrum_def, spectrum_def, abs_abs]
    rw [hspec_eq]
    exact tendsto_log_fiberCount_floor_div (F := F) ⟨hβ.1.le, hβ.2.le⟩
  let Kconst : ℝ := (r : ℝ) ^ 2 * Real.exp (2 * (spectrum (r : ℝ) |β| - (3 / 4 : ℝ) * δ))
  have hKconst_pos : 0 < Kconst := by positivity
  have hpref_tend :
      Tendsto (fun n : ℕ ↦
          Kconst * (((n : ℝ) + 1) ^ 3 * Real.exp (-(δ / 8 : ℝ) * (n : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Kconst)).mul (tendsto_poly_mul_exp_neg (by positivity))
  have hev : ∀ᶠ n : ℕ in atTop,
      (7 : ℝ) / ((n : ℝ) + 2) ≤ θ ∧ (3 : ℝ) / ((n : ℝ) + 2) < η ∧
        spectrum (r : ℝ) |β| - δ / 8 ≤
          Real.log (fiberCount (stdGenFinset F) cursorHom ⌊β * (n : ℝ)⌋ n : ℝ) / (n : ℝ) ∧
        Kconst * (((n : ℝ) + 1) ^ 3 * Real.exp (-(δ / 8 : ℝ) * (n : ℝ))) ≤ 1 ∧ 1 ≤ n := by
    refine ((tendsto_const_div_add_two (by norm_num)).eventually (Iic_mem_nhds hθ_pos)).and ?_
    refine ((tendsto_const_div_add_two (by norm_num)).eventually (Iio_mem_nhds hη_pos)).and ?_
    refine (hlog_tend.eventually (Ici_mem_nhds (by linarith))).and ?_
    exact (hpref_tend.eventually (Iic_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine exp_bound_of_eventually_le (fun n ↦ fiberProb_le_one F _ n _) (half_pos hδ) ?_
  refine ⟨1, zero_lt_one, max N₀ 1, fun n hn_big ↦ ?_⟩
  obtain ⟨h7, h3, hlog_lb, hpref_le, _⟩ := hN₀ n ((le_max_left N₀ 1).trans hn_big)
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn_big
  let jn : ℤ := ⌊β * (n : ℝ)⌋
  let jAbs : ℕ := jn.natAbs
  let P_nat : ℕ × ℕ → Prop := fun p ↦
    ε ≤ max |(p.1 : ℝ) / (n : ℝ) - (optPoint (r : ℝ) |β|).1|
      |(p.2 : ℝ) / (n : ℝ) - (optPoint (r : ℝ) |β|).2|
  have hj_abs_le : |jn| ≤ (n : ℤ) := abs_floor_mul_le ⟨hβ.1.le, hβ.2.le⟩ n
  have hjAbs_le : jAbs ≤ n := by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact hj_abs_le
  have hjAbs_diff : |(jAbs : ℝ) / ((n : ℝ) + 2) - (|β|)| ≤ 3 / ((n : ℝ) + 2) := by
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiff : (jAbs : ℝ) / ((n : ℝ) + 2) - |β| =
        (((jAbs : ℝ) - |β| * (n : ℝ)) - 2 * |β|) / ((n : ℝ) + 2) := by
      field_simp [hn2_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hn2_pos]
    refine div_le_div_of_nonneg_right ?_ hn2_pos.le
    calc |((jAbs : ℝ) - (|β|) * (n : ℝ)) - 2 * (|β|)|
        ≤ |(jAbs : ℝ) - (|β|) * (n : ℝ)| + |2 * (|β|)| := abs_sub _ _
      _ ≤ 1 + 2 * 1 := by
        gcongr
        · exact abs_natAbs_floor_mul_sub_le β n
        · rw [abs_of_nonneg (by positivity)]; linarith [hβ_abs_lt]
      _ = 3 := by norm_num
  have hB_bound :
      ∀ eMinus ePlus k : ℕ,
        2 * (jAbs + eMinus + ePlus) + forcedEndCount eMinus ePlus + k ≤ n + jAbs →
        k ≤ jAbs + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus →
        P_nat (jAbs + eMinus + ePlus, k + forcedEndCount eMinus ePlus) →
        variationalFunctional (r : ℝ)
            (((jAbs + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ) : ℝ) /
                (n + 2 : ℝ),
              (k : ℝ) / (n + 2 : ℝ)) ≤
          spectrum (r : ℝ) |β| - (3 / 4 : ℝ) * δ := by
    intro eMinus ePlus k hbud hkM hbad
    set L := jAbs + eMinus + ePlus
    set f := forcedEndCount eMinus ePlus
    set M := L + 1 - f
    set m := k + f
    have hres := dist_fiberTerm_rescaled_le hn1 hjAbs_le hbud hkM
    set p_n : ℝ × ℝ := ((M : ℝ) / ((n : ℝ) + 2), (k : ℝ) / ((n : ℝ) + 2))
    have hp_poly : p_n ∈ variationalPolytope ((jAbs : ℝ) / ((n : ℝ) + 2)) :=
      mem_variationalPolytope_of_fiberTerm hkM hbud
    obtain ⟨q_n, hq_poly, hdist_pq⟩ :=
      exists_mem_variationalPolytope_dist_le hβa_icc hp_poly
    have hq_W : q_n ∈ W := by
      rw [mem_variationalPolytope_iff] at hq_poly
      exact ⟨hq_poly.2.1, hq_poly.2.2.1, by linarith [hq_poly.2.1, hq_poly.2.2.2]⟩
    have hvf_diff :
        |variationalFunctional (r : ℝ) p_n - variationalFunctional (r : ℝ) q_n| < δ / 8 := by
      simpa [Real.dist_eq] using
        hη_uc p_n hres.1 q_n hq_W (hdist_pq.trans_lt (hjAbs_diff.trans_lt h3))
    have hdist_Lmp : dist ((L : ℝ) / (n : ℝ), (m : ℝ) / (n : ℝ)) p_n ≤ 4 / ((n : ℝ) + 2) := by
      rw [dist_comm]; exact hres.2
    have hdist_Lmq : dist ((L : ℝ) / (n : ℝ), (m : ℝ) / (n : ℝ)) q_n ≤ 7 / ((n : ℝ) + 2) := by
      calc dist ((L : ℝ) / (n : ℝ), (m : ℝ) / (n : ℝ)) q_n
          ≤ dist ((L : ℝ) / (n : ℝ), (m : ℝ) / (n : ℝ)) p_n + dist p_n q_n := dist_triangle _ _ _
        _ ≤ 4 / ((n : ℝ) + 2) + 3 / ((n : ℝ) + 2) :=
          add_le_add hdist_Lmp (hdist_pq.trans hjAbs_diff)
        _ = 7 / ((n : ℝ) + 2) := by ring
    have hbad_dist :
        ε ≤ dist ((L : ℝ) / (n : ℝ), (m : ℝ) / (n : ℝ)) (optPoint (r : ℝ) |β|) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact hbad
    have htri : dist ((L : ℝ) / (n : ℝ), (m : ℝ) / (n : ℝ)) (optPoint (r : ℝ) |β|) ≤
        dist ((L : ℝ) / (n : ℝ), (m : ℝ) / (n : ℝ)) q_n + dist q_n (optPoint (r : ℝ) |β|) :=
      dist_triangle _ q_n _
    have hq_gap := hθ_gap q_n hq_poly (by linarith)
    have hdiff_le :
        variationalFunctional (r : ℝ) p_n - variationalFunctional (r : ℝ) q_n ≤ δ / 8 :=
      (le_abs_self _).trans hvf_diff.le
    linarith
  have hprob_le := fiberProb_hull_lamp_le_of_forall (F := F) jAbs n P_nat hB_bound
  rw [← fiberProb_eq_natAbs_hull_lamp jn n P_nat, fiberCount_eq_natAbs_local jn n] at hprob_le
  have hfc_pos : (0 : ℝ) < (fiberCount (stdGenFinset F) cursorHom jn n : ℝ) := by
    exact_mod_cast one_le_fiberCount_lamplighter (F := F) hj_abs_le
  have hfc_exp : Real.exp ((n : ℝ) * (spectrum (r : ℝ) |β| - δ / 8)) ≤
      (fiberCount (stdGenFinset F) cursorHom jn n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hmul := (le_div_iff₀ hn_pos).mp hlog_lb
    rw [mul_comm] at hmul
    calc Real.exp ((n : ℝ) * (spectrum (r : ℝ) |β| - δ / 8))
        ≤ Real.exp (Real.log (fiberCount (stdGenFinset F) cursorHom jn n : ℝ)) :=
          Real.exp_le_exp.mpr hmul
      _ = (fiberCount (stdGenFinset F) cursorHom jn n : ℝ) := Real.exp_log hfc_pos
  have hdiv_le :
      ((n : ℝ) + 1) ^ 3 * (r : ℝ) ^ 2 *
          Real.exp ((n + 2 : ℝ) * (spectrum (r : ℝ) |β| - (3 / 4 : ℝ) * δ)) /
          (fiberCount (stdGenFinset F) cursorHom jn n : ℝ) ≤
        (Kconst * (((n : ℝ) + 1) ^ 3 * Real.exp (-(δ / 8 : ℝ) * (n : ℝ)))) *
          Real.exp (-(δ / 2 : ℝ) * (n : ℝ)) := by
    refine (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hfc_exp).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.exp_neg]
    have hexp_combine :
        Real.exp ((n + 2 : ℝ) * (spectrum (r : ℝ) |β| - (3 / 4 : ℝ) * δ)) *
            Real.exp (-((n : ℝ) * (spectrum (r : ℝ) |β| - δ / 8))) =
          Real.exp (2 * (spectrum (r : ℝ) |β| - (3 / 4 : ℝ) * δ)) *
            Real.exp (-(δ / 8 : ℝ) * (n : ℝ)) * Real.exp (-(δ / 2 : ℝ) * (n : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc ((n : ℝ) + 1) ^ 3 * (r : ℝ) ^ 2 *
            Real.exp ((n + 2 : ℝ) * (spectrum (r : ℝ) |β| - (3 / 4 : ℝ) * δ)) *
            Real.exp (-((n : ℝ) * (spectrum (r : ℝ) |β| - δ / 8)))
        = ((n : ℝ) + 1) ^ 3 * (r : ℝ) ^ 2 *
            (Real.exp ((n + 2 : ℝ) * (spectrum (r : ℝ) |β| - (3 / 4 : ℝ) * δ)) *
              Real.exp (-((n : ℝ) * (spectrum (r : ℝ) |β| - δ / 8)))) := by ring
      _ = ((n : ℝ) + 1) ^ 3 * (r : ℝ) ^ 2 *
            (Real.exp (2 * (spectrum (r : ℝ) |β| - (3 / 4 : ℝ) * δ)) *
              Real.exp (-(δ / 8 : ℝ) * (n : ℝ)) * Real.exp (-(δ / 2 : ℝ) * (n : ℝ))) := by
          rw [hexp_combine]
      _ = Kconst * (((n : ℝ) + 1) ^ 3 * Real.exp (-(δ / 8 : ℝ) * (n : ℝ))) *
            Real.exp (-(δ / 2 : ℝ) * (n : ℝ)) := by dsimp only [Kconst]; ring
  exact hprob_le.trans (hdiv_le.trans (mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le))

/-- Metric-ball localization variant of `fiberProb_dist_optPoint_le` on `ℝ × ℝ`. -/
theorem fiberProb_metricDist_optPoint_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ dist ((hullLength x : ℝ) / (n : ℝ), (lampCount x : ℝ) / (n : ℝ))
          (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|)) ≤
        C * Real.exp (-(deltaEps ((Fintype.card F - 1 : ℕ) : ℝ) |β| ε / 2) * (n : ℝ)) := by
  simpa [Prod.dist_eq, Real.dist_eq] using fiberProb_dist_optPoint_le (F := F) hβ hε

private lemma abs_eq_one_fiber_props {F : Type*} [Group F] [Fintype F]
    {β : ℝ} (hβ : |β| = 1) {n : ℕ} {x : Lamplighter F}
    (hx : Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x ≤ n)
    (hcur : cursor x = ⌊β * (n : ℝ)⌋) :
    hullLength x = n ∧ lampCount x = 0 ∧ (cursor x).natAbs = n := by
  have hcur_abs : (cursor x).natAbs = n := by
    rw [hcur]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hβ with rfl | rfl
    · have : ⌊(1 : ℝ) * (n : ℝ)⌋ = (n : ℤ) := by
        rw [one_mul]
        exact Int.floor_natCast n
      rw [this, Int.natAbs_natCast]
    · have : ⌊(-1 : ℝ) * (n : ℝ)⌋ = -(n : ℤ) := by
        rw [show (-1 : ℝ) * (n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring]
        exact Int.floor_intCast (-(n : ℤ))
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  have hwl := wordLength_lamplighter_eq_add_ext x
  have hhl := hullLength_eq_abs_add_ext x
  omega

/-- At the boundary directions `|β| = 1`, every element of the fiber `⌊β n⌋` in `B(n)` (`n ≥ 1`)
is geodesic with zero lamps and no backtracking, so any `ε > 0` deviation from `optPoint r |β| =
(1, 0)` has probability `0`. -/
theorem fiberProb_dist_optPoint_eq_zero_of_abs_eq_one {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {β ε : ℝ} (hβ : |β| = 1) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    fiberProb F ⌊β * (n : ℝ)⌋ n
      (fun x ↦ ε ≤ max
        |(hullLength x : ℝ) / (n : ℝ) -
          (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|).1|
        |(lampCount x : ℝ) / (n : ℝ) -
          (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|).2|) = 0 := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  have hopt : optPoint (r : ℝ) |β| = (1, 0) := by
    rw [optPoint_of_betaStar_le hr (hβ.symm ▸ (betaStar_lt_one hr).le), hβ, sub_self]
  refine fiberProb_eq_zero_of_forall_not fun x hx hcur hbad ↦ ?_
  obtain ⟨hL, hm, _⟩ := abs_eq_one_fiber_props hβ hx hcur
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hopt, hL, hm, div_self hn_pos, Nat.cast_zero, zero_div] at hbad
  simp only [sub_self, abs_zero, max_self] at hbad
  linarith

/-- Exponential localization within any fiber `⌊β n⌋` across the full closed interval
`β ∈ [-1, 1]`. -/
theorem fiberProb_dist_optPoint_exp_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ max
          |(hullLength x : ℝ) / (n : ℝ) -
            (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|).1|
          |(lampCount x : ℝ) / (n : ℝ) -
            (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|).2|) ≤
        C * Real.exp (-δ * (n : ℝ)) := by
  rcases lt_or_eq_of_le (abs_le.mpr hβ) with hlt | heq
  · have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
      exact_mod_cast one_le_card_sub_one (F := F)
    have hδ : 0 < deltaEps ((Fintype.card F - 1 : ℕ) : ℝ) |β| ε / 2 :=
      half_pos (deltaEps_pos_of_mem_Ico hr ⟨abs_nonneg β, hlt⟩ hε)
    obtain ⟨C, hC_pos, hC⟩ := fiberProb_dist_optPoint_le (F := F) (abs_lt.mp hlt) hε
    exact ⟨_, hδ, C, hC_pos, hC⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn ↦ ?_⟩
    rw [fiberProb_dist_optPoint_eq_zero_of_abs_eq_one heq hε hn]
    positivity

/-- Metric-ball exponential localization within any fiber `⌊β n⌋` across `β ∈ [-1, 1]`. -/
theorem fiberProb_metricDist_optPoint_exp_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ dist ((hullLength x : ℝ) / (n : ℝ), (lampCount x : ℝ) / (n : ℝ))
          (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|)) ≤
        C * Real.exp (-δ * (n : ℝ)) := by
  simpa [Prod.dist_eq, Real.dist_eq] using fiberProb_dist_optPoint_exp_le (F := F) hβ hε

private lemma tendsto_zero_of_deltaEps {F : Type*} [Fintype F] [Nontrivial F]
    {β ε' : ℝ} (hβ : |β| < 1) (hε' : 0 < ε') {f : ℕ → ℝ} (hf0 : ∀ n : ℕ, 0 ≤ f n)
    (h_exp : ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      f n ≤ C * Real.exp (-(deltaEps ((Fintype.card F - 1 : ℕ) : ℝ) |β| ε' / 2) * (n : ℝ))) :
    Tendsto f atTop (𝓝 0) := by
  have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast one_le_card_sub_one (F := F)
  exact tendsto_zero_of_exp_bound
    (half_pos (deltaEps_pos_of_mem_Ico hr ⟨abs_nonneg β, hβ⟩ hε')) hf0 h_exp

/-- Convergence in probability of `((hullLength x : ℝ) / n, (lampCount x : ℝ) / n)` to
`optPoint r |β|` within the fiber `⌊β n⌋` for all `β ∈ [-1, 1]`. -/
theorem tendsto_fiberProb_dist_optPoint {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        fiberProb F ⌊β * (n : ℝ)⌋ n
          (fun x ↦ ε ≤ max
            |(hullLength x : ℝ) / (n : ℝ) -
              (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|).1|
            |(lampCount x : ℝ) / (n : ℝ) -
              (optPoint ((Fintype.card F - 1 : ℕ) : ℝ) |β|).2|))
      atTop (𝓝 0) :=
  let ⟨_, hδ, h_exp⟩ := fiberProb_dist_optPoint_exp_le (F := F) hβ hε
  tendsto_zero_of_exp_bound hδ (fun n ↦ fiberProb_nonneg F _ n _) h_exp

end FiberLocalization

/-! ### 3. Subballistic Rigidity (`\label{thm:rigidity}`, `|β| < β*`) -/

section SubballisticRigidity

private lemma lampDensity_dev_lt_of_hull_lamp {ℓ₀ μ₀ ε : ℝ} {L m n : ℕ}
    (hℓ₀ : 0 < ℓ₀) (hμ₀ : 0 ≤ μ₀) (hε : 0 < ε) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hL_dev : |(L : ℝ) / (n : ℝ) - ℓ₀| < min (ℓ₀ / 2) (ε * ℓ₀ / (2 * (1 + μ₀ / ℓ₀))))
    (hm_dev : |(m : ℝ) / (n : ℝ) - μ₀| < min (ℓ₀ / 2) (ε * ℓ₀ / (2 * (1 + μ₀ / ℓ₀)))) :
    |(m : ℝ) / (L : ℝ) - μ₀ / ℓ₀| < ε := by
  set ℓ := (L : ℝ) / (n : ℝ)
  set μ := (m : ℝ) / (n : ℝ)
  set u₀ := μ₀ / ℓ₀
  have hu₀ : 0 ≤ u₀ := div_nonneg hμ₀ hℓ₀.le
  have hL_half : ℓ₀ / 2 < ℓ := by linarith [(abs_lt.mp (hL_dev.trans_le (min_le_left _ _))).1]
  have hℓ_pos : 0 < ℓ := lt_trans (half_pos hℓ₀) hL_half
  have h1 : |μ - μ₀| < ε * ℓ₀ / (2 * (1 + u₀)) := hm_dev.trans_le (min_le_right _ _)
  have h2 : |ℓ - ℓ₀| < ε * ℓ₀ / (2 * (1 + u₀)) := hL_dev.trans_le (min_le_right _ _)
  have hnum : |μ - u₀ * ℓ| < (1 + u₀) * (ε * ℓ₀ / (2 * (1 + u₀))) := by
    have hμ₀_eq : μ₀ = u₀ * ℓ₀ := (div_mul_cancel₀ μ₀ hℓ₀.ne').symm
    have heq : μ - u₀ * ℓ = (μ - μ₀) - u₀ * (ℓ - ℓ₀) := by rw [hμ₀_eq]; ring
    calc |μ - u₀ * ℓ|
        = |(μ - μ₀) - u₀ * (ℓ - ℓ₀)| := by rw [heq]
      _ ≤ |μ - μ₀| + |u₀ * (ℓ - ℓ₀)| := abs_sub _ _
      _ = |μ - μ₀| + u₀ * |ℓ - ℓ₀| := by rw [abs_mul, abs_of_nonneg hu₀]
      _ < ε * ℓ₀ / (2 * (1 + u₀)) + u₀ * (ε * ℓ₀ / (2 * (1 + u₀))) :=
        add_lt_add_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2.le hu₀)
      _ = (1 + u₀) * (ε * ℓ₀ / (2 * (1 + u₀))) := by ring
  have hnum_simp : (1 + u₀) * (ε * ℓ₀ / (2 * (1 + u₀))) = ε * (ℓ₀ / 2) := by
    have h1u : 1 + u₀ ≠ 0 := by linarith
    field_simp [h1u]
  have hfrac : μ / ℓ = (m : ℝ) / (L : ℝ) := by
    dsimp only [μ, ℓ]; exact div_div_div_cancel_right₀ hn_pos.ne' (m : ℝ) (L : ℝ)
  rw [← hfrac, show μ / ℓ - u₀ = (μ - u₀ * ℓ) / ℓ by field_simp [hℓ_pos.ne'], abs_div,
    abs_of_pos hℓ_pos, div_lt_iff₀ hℓ_pos]
  calc |μ - u₀ * ℓ| < ε * (ℓ₀ / 2) := by linarith
    _ < ε * ℓ := mul_lt_mul_of_pos_left hL_half hε

private lemma cursor_natAbs_div_sub_abs_le {F : Type*} [Group F]
    {β ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : Nat.ceil (2 / ε) + 1 ≤ n)
    {x : Lamplighter F} (hcur : cursor x = ⌊β * (n : ℝ)⌋) :
    |((cursor x).natAbs : ℝ) / (n : ℝ) - (|β|)| ≤ ε / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hceil : 2 / ε ≤ (n : ℝ) :=
    (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast (by omega : Nat.ceil (2 / ε) ≤ n))
  have h1n_le : 1 / (n : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hn_pos]
    have hmul := (div_le_iff₀ hε).mp hceil
    linarith
  rw [hcur]
  have hdiff : ((⌊β * (n : ℝ)⌋.natAbs : ℕ) : ℝ) / (n : ℝ) - |β| =
      (((⌊β * (n : ℝ)⌋.natAbs : ℕ) : ℝ) - |β| * (n : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hn_pos]
  exact (div_le_div_of_nonneg_right (abs_natAbs_floor_mul_sub_le β n) hn_pos.le).trans
    (by simpa [one_div] using h1n_le)

/-- In the subballistic regime `|β| < betaStar r`, the asymptotic backtracking fraction
`(1 + |β|) / (2 + uCrit r) - |β|` is strictly positive. -/
theorem subballistic_backtracking_pos {r β : ℝ} (hr : 0 < r) (hβ : |β| < betaStar r) :
    0 < (1 + |β|) / (2 + uCrit r) - |β| := by
  have h1u : 0 < 1 + uCrit r := by linarith [uCrit_pos hr]
  have h2u : 0 < 2 + uCrit r := by linarith [uCrit_pos hr]
  have hmul : |β| * (1 + uCrit r) < 1 := by
    rw [betaStar_def] at hβ
    exact (lt_div_iff₀ h1u).mp hβ
  rw [sub_pos, lt_div_iff₀ h2u]
  linarith

/-- Exponentially decaying tail bound for hull length in the subballistic regime
`|β| < betaStar r`, with explicit rate `deltaEps r |β| ε / 2`. -/
theorem fiberProb_hullLength_subballistic_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : |β| < betaStar ((Fintype.card F - 1 : ℕ) : ℝ)) (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ |(hullLength x : ℝ) / (n : ℝ) -
          (1 + |β|) / (2 + uCrit ((Fintype.card F - 1 : ℕ) : ℝ))|) ≤
        C * Real.exp (-(deltaEps ((Fintype.card F - 1 : ℕ) : ℝ) |β| ε / 2) * (n : ℝ)) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  obtain ⟨C, hC_pos, hC⟩ :=
    fiberProb_dist_optPoint_le (F := F) (abs_lt.mp (hβ.trans (betaStar_lt_one hr))) hε
  refine ⟨C, hC_pos, fun n hn1 ↦ ?_⟩
  have hopt : (optPoint (r : ℝ) |β|).1 = (1 + |β|) / (2 + uCrit (r : ℝ)) := by
    rw [optPoint_of_le_betaStar hβ.le]
  refine (fiberProb_mono fun x _ _ hx ↦ ?_).trans (hC n hn1)
  rw [hopt]
  exact hx.trans (le_max_left _ _)

/-- Convergence in probability of `hullLength x / n` to `(1 + |β|) / (2 + uCrit r)` in any
subballistic fiber `⌊β n⌋` with `|β| < betaStar r`. -/
theorem tendsto_fiberProb_hullLength_subballistic {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : |β| < betaStar ((Fintype.card F - 1 : ℕ) : ℝ)) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        fiberProb F ⌊β * (n : ℝ)⌋ n
          (fun x ↦ ε ≤ |(hullLength x : ℝ) / (n : ℝ) -
            (1 + |β|) / (2 + uCrit ((Fintype.card F - 1 : ℕ) : ℝ))|))
      atTop (𝓝 0) := by
  have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast one_le_card_sub_one (F := F)
  exact tendsto_zero_of_deltaEps (hβ.trans (betaStar_lt_one hr)) hε
    (fun n ↦ fiberProb_nonneg F _ n _)
    (fiberProb_hullLength_subballistic_le (F := F) hβ hε)

/-- Exponentially decaying tail bound for lamp density `lampCount x / hullLength x` around
`uCrit r` in any subballistic fiber `|β| < betaStar r`. -/
theorem fiberProb_lampDensity_subballistic_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : |β| < betaStar ((Fintype.card F - 1 : ℕ) : ℝ)) (hε : 0 < ε) :
    let r : ℝ := ((Fintype.card F - 1 : ℕ) : ℝ)
    let ℓ₀ : ℝ := (1 + |β|) / (2 + uCrit r)
    let ε' : ℝ := min (ℓ₀ / 2) (ε * ℓ₀ / (2 * (1 + uCrit r)))
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ |(lampCount x : ℝ) / (hullLength x : ℝ) - uCrit r|) ≤
        C * Real.exp (-(deltaEps r |β| ε' / 2) * (n : ℝ)) := by
  intro r ℓ₀ ε'
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast one_le_card_sub_one (F := F)
  have hu : 0 < uCrit r := uCrit_pos hr
  have hℓ₀_pos : 0 < ℓ₀ := div_pos (by linarith [abs_nonneg β]) (by linarith)
  have hε'_pos : 0 < ε' := lt_min (half_pos hℓ₀_pos) (by positivity)
  obtain ⟨C, hC_pos, hC⟩ :=
    fiberProb_dist_optPoint_le (F := F) (abs_lt.mp (hβ.trans (betaStar_lt_one hr))) hε'_pos
  refine ⟨C, hC_pos, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let μ₀ : ℝ := (1 + |β|) * uCrit r / (2 + uCrit r)
  have hμ₀_nonneg : 0 ≤ μ₀ := by
    dsimp only [μ₀]
    exact div_nonneg (mul_nonneg (by linarith [abs_nonneg β]) hu.le) (by linarith)
  have hdiv_eq : μ₀ / ℓ₀ = uCrit r := by
    have h2u : 2 + uCrit r ≠ 0 := by linarith
    have hb1 : 1 + |β| ≠ 0 := by linarith [abs_nonneg β]
    dsimp only [μ₀, ℓ₀]
    field_simp [h2u, hb1]
  have hopt : optPoint r |β| = (ℓ₀, μ₀) := optPoint_of_le_betaStar hβ.le
  refine (fiberProb_mono fun x _ _ hx ↦ ?_).trans (hC n hn1)
  rw [hopt]
  by_contra! hlt
  have hdens := lampDensity_dev_lt_of_hull_lamp hℓ₀_pos hμ₀_nonneg hε hn_pos
    (by rw [hdiv_eq]; exact (max_lt_iff.mp hlt).1)
    (by rw [hdiv_eq]; exact (max_lt_iff.mp hlt).2)
  rw [hdiv_eq] at hdens
  linarith

/-- Convergence in probability of the lamp density `lampCount x / hullLength x` to `uCrit r`
within any subballistic fiber `|β| < betaStar r`. -/
theorem tendsto_fiberProb_lampDensity_subballistic {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {β ε : ℝ} (hβ : |β| < betaStar ((Fintype.card F - 1 : ℕ) : ℝ)) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        fiberProb F ⌊β * (n : ℝ)⌋ n
          (fun x ↦ ε ≤ |(lampCount x : ℝ) / (hullLength x : ℝ) -
            uCrit ((Fintype.card F - 1 : ℕ) : ℝ)|))
      atTop (𝓝 0) := by
  let r : ℝ := ((Fintype.card F - 1 : ℕ) : ℝ)
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast one_le_card_sub_one (F := F)
  have hu : 0 < uCrit r := uCrit_pos hr
  have hℓ₀_pos : 0 < (1 + |β|) / (2 + uCrit r) :=
    div_pos (by linarith [abs_nonneg β]) (by linarith)
  exact tendsto_zero_of_deltaEps (hβ.trans (betaStar_lt_one hr))
    (lt_min (half_pos hℓ₀_pos) (by positivity)) (fun n ↦ fiberProb_nonneg F _ n _)
    (fiberProb_lampDensity_subballistic_le (F := F) hβ hε)

/-- Exponentially decaying tail bound for the macroscopic backtracking
`(hullLength x - |cursor x|) / n` around `(1 + |β|) / (2 + uCrit r) - |β|` in any subballistic
fiber `|β| < betaStar r`. -/
theorem fiberProb_backtracking_subballistic_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : |β| < betaStar ((Fintype.card F - 1 : ℕ) : ℝ)) (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ |((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ) -
          ((1 + |β|) / (2 + uCrit ((Fintype.card F - 1 : ℕ) : ℝ)) - (|β|))|) ≤
        C * Real.exp (-(deltaEps ((Fintype.card F - 1 : ℕ) : ℝ) |β| (ε / 2) / 2) * (n : ℝ)) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  have hδ : 0 < deltaEps (r : ℝ) |β| (ε / 2) / 2 := half_pos
    (deltaEps_pos_of_mem_Ico hr ⟨abs_nonneg β, hβ.trans (betaStar_lt_one hr)⟩ (half_pos hε))
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := fiberProb_hullLength_subballistic_le (F := F) hβ (half_pos hε)
  refine exp_bound_of_eventually_le (fun n ↦ fiberProb_le_one F _ n _) hδ
    ⟨C₀, hC₀_pos, Nat.ceil (2 / ε) + 1, fun n hn ↦ ?_⟩
  refine (fiberProb_mono fun x _ hcur hx ↦ ?_).trans (hC₀ n (by omega))
  have hcur_diff := cursor_natAbs_div_sub_abs_le (F := F) hε hn hcur
  have hsplit : ((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ) -
      ((1 + |β|) / (2 + uCrit (r : ℝ)) - |β|) =
      ((hullLength x : ℝ) / (n : ℝ) - (1 + |β|) / (2 + uCrit (r : ℝ))) -
        (((cursor x).natAbs : ℝ) / (n : ℝ) - |β|) := by ring
  rw [hsplit] at hx
  have htri := abs_sub ((hullLength x : ℝ) / (n : ℝ) - (1 + |β|) / (2 + uCrit (r : ℝ)))
    (((cursor x).natAbs : ℝ) / (n : ℝ) - |β|)
  linarith

/-- Convergence in probability of macroscopic backtracking `(hullLength x - |cursor x|) / n` to
`(1 + |β|) / (2 + uCrit r) - |β|` in any subballistic fiber `|β| < betaStar r`. -/
theorem tendsto_fiberProb_backtracking_subballistic {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {β ε : ℝ} (hβ : |β| < betaStar ((Fintype.card F - 1 : ℕ) : ℝ)) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        fiberProb F ⌊β * (n : ℝ)⌋ n
          (fun x ↦ ε ≤ |((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ) -
            ((1 + |β|) / (2 + uCrit ((Fintype.card F - 1 : ℕ) : ℝ)) - (|β|))|))
      atTop (𝓝 0) := by
  have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast one_le_card_sub_one (F := F)
  exact tendsto_zero_of_deltaEps (hβ.trans (betaStar_lt_one hr)) (half_pos hε)
    (fun n ↦ fiberProb_nonneg F _ n _)
    (fiberProb_backtracking_subballistic_le (F := F) hβ hε)

/-- Joint exponential subballistic rigidity bound: for `|β| < betaStar r`
and `ε > 0`, the probability on the fiber `⌊β n⌋` that any of `hullLength x / n`,
`lampCount x / hullLength x`, or `(hullLength x - |cursor x|) / n` deviates by at least `ε` from
its rigid subballistic limit decays exponentially fast. -/
theorem subballisticRigidity_exp_bound {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : |β| < betaStar ((Fintype.card F - 1 : ℕ) : ℝ)) (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ max
          |(hullLength x : ℝ) / (n : ℝ) -
            (1 + |β|) / (2 + uCrit ((Fintype.card F - 1 : ℕ) : ℝ))|
          (max |(lampCount x : ℝ) / (hullLength x : ℝ) -
              uCrit ((Fintype.card F - 1 : ℕ) : ℝ)|
            |((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ) -
              ((1 + |β|) / (2 + uCrit ((Fintype.card F - 1 : ℕ) : ℝ)) - (|β|))|)) ≤
        C * Real.exp (-δ * (n : ℝ)) := by
  let r : ℝ := ((Fintype.card F - 1 : ℕ) : ℝ)
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast one_le_card_sub_one (F := F)
  have hu : 0 < uCrit r := uCrit_pos hr
  let ℓ₀ : ℝ := (1 + |β|) / (2 + uCrit r)
  let ε₁ : ℝ := min (ε / 2) (min (ℓ₀ / 2) (ε * ℓ₀ / (2 * (1 + uCrit r))))
  have hℓ₀_pos : 0 < ℓ₀ := div_pos (by linarith [abs_nonneg β]) (by linarith)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (lt_min (half_pos hℓ₀_pos) (by positivity))
  have hδ : 0 < deltaEps r |β| ε₁ / 2 :=
    half_pos (deltaEps_pos_of_mem_Ico hr ⟨abs_nonneg β, hβ.trans (betaStar_lt_one hr)⟩ hε₁_pos)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    fiberProb_dist_optPoint_le (F := F) (abs_lt.mp (hβ.trans (betaStar_lt_one hr))) hε₁_pos
  refine ⟨deltaEps r |β| ε₁ / 2, hδ, exp_bound_of_eventually_le (fun n ↦ fiberProb_le_one F _ n _)
    hδ ⟨C₀, hC₀_pos, Nat.ceil (2 / ε) + 1, fun n hn ↦ ?_⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let μ₀ : ℝ := (1 + |β|) * uCrit r / (2 + uCrit r)
  have hμ₀_nonneg : 0 ≤ μ₀ := by
    dsimp only [μ₀]
    exact div_nonneg (mul_nonneg (by linarith [abs_nonneg β]) hu.le) (by linarith)
  have hdiv_eq : μ₀ / ℓ₀ = uCrit r := by
    have h2u : 2 + uCrit r ≠ 0 := by linarith
    have hb1 : 1 + |β| ≠ 0 := by linarith [abs_nonneg β]
    dsimp only [μ₀, ℓ₀]
    field_simp [h2u, hb1]
  have hopt : optPoint r |β| = (ℓ₀, μ₀) := optPoint_of_le_betaStar hβ.le
  refine (fiberProb_mono fun x _ hcur hx ↦ ?_).trans (hC₀ n hn1)
  rw [hopt]
  by_contra! hlt
  have hL_lt : |(hullLength x : ℝ) / (n : ℝ) - ℓ₀| < ε₁ := (max_lt_iff.mp hlt).1
  have hm_lt : |(lampCount x : ℝ) / (n : ℝ) - μ₀| < ε₁ := (max_lt_iff.mp hlt).2
  have h1 : |(hullLength x : ℝ) / (n : ℝ) - ℓ₀| < ε :=
    hL_lt.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
  have h2 : |(lampCount x : ℝ) / (hullLength x : ℝ) - uCrit r| < ε := by
    have hdens := lampDensity_dev_lt_of_hull_lamp hℓ₀_pos hμ₀_nonneg hε hn_pos
      (by rw [hdiv_eq]; exact hL_lt.trans_le (min_le_right _ _))
      (by rw [hdiv_eq]; exact hm_lt.trans_le (min_le_right _ _))
    rwa [hdiv_eq] at hdens
  have h3 : |((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ) - (ℓ₀ - |β|)| < ε := by
    have hcur_diff := cursor_natAbs_div_sub_abs_le (F := F) hε hn hcur
    have hsplit : ((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ) - (ℓ₀ - |β|) =
        ((hullLength x : ℝ) / (n : ℝ) - ℓ₀) - (((cursor x).natAbs : ℝ) / (n : ℝ) - |β|) := by
      ring
    rw [hsplit]
    have hL_half : |(hullLength x : ℝ) / (n : ℝ) - ℓ₀| < ε / 2 :=
      hL_lt.trans_le (min_le_left _ _)
    calc |((hullLength x : ℝ) / (n : ℝ) - ℓ₀) - (((cursor x).natAbs : ℝ) / (n : ℝ) - |β|)|
        ≤ |(hullLength x : ℝ) / (n : ℝ) - ℓ₀| + |((cursor x).natAbs : ℝ) / (n : ℝ) - (|β|)| :=
          abs_sub _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  linarith [max_lt h1 (max_lt h2 h3)]

end SubballisticRigidity

/-! ### 4. Ballistic Fiber Regime (`\label{thm:rigidity}`, `β* < |β| ≤ 1`) -/

section BallisticFibers

private lemma fiberProb_hullLength_ballistic_deltaEps_le {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {β ε : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1)
    (hβ_gt : betaStar ((Fintype.card F - 1 : ℕ) : ℝ) < |β|) (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n (fun x ↦ ε ≤ |(hullLength x : ℝ) / (n : ℝ) - (|β|)|) ≤
        C * Real.exp (-(deltaEps ((Fintype.card F - 1 : ℕ) : ℝ) |β| ε / 2) * (n : ℝ)) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  obtain ⟨C, hC_pos, hC⟩ := fiberProb_dist_optPoint_le (F := F) hβ hε
  refine ⟨C, hC_pos, fun n hn1 ↦ ?_⟩
  have hopt : (optPoint (r : ℝ) |β|).1 = |β| := by rw [optPoint_of_betaStar_le hr hβ_gt.le]
  refine (fiberProb_mono fun x _ _ hx ↦ ?_).trans (hC n hn1)
  rw [hopt]
  exact hx.trans (le_max_left _ _)

/-- Exponentially decaying tail bound for hull length in the ballistic regime `betaStar r < |β|`
across `β ∈ [-1, 1]`. -/
theorem fiberProb_hullLength_ballistic_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hβ_gt : betaStar ((Fintype.card F - 1 : ℕ) : ℝ) < |β|)
    (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n (fun x ↦ ε ≤ |(hullLength x : ℝ) / (n : ℝ) - (|β|)|) ≤
        C * Real.exp (-δ * (n : ℝ)) := by
  rcases lt_or_eq_of_le (abs_le.mpr hβ) with hlt | heq
  · have hr : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
      exact_mod_cast one_le_card_sub_one (F := F)
    have hδ : 0 < deltaEps ((Fintype.card F - 1 : ℕ) : ℝ) |β| ε / 2 :=
      half_pos (deltaEps_pos_of_mem_Ico hr ⟨abs_nonneg β, hlt⟩ hε)
    obtain ⟨C, hC_pos, hC⟩ :=
      fiberProb_hullLength_ballistic_deltaEps_le (F := F) (abs_lt.mp hlt) hβ_gt hε
    exact ⟨_, hδ, C, hC_pos, hC⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn1 ↦ ?_⟩
    have hzero :
        fiberProb F ⌊β * (n : ℝ)⌋ n (fun x ↦ ε ≤ |(hullLength x : ℝ) / (n : ℝ) - (|β|)|) =
          0 := by
      refine fiberProb_eq_zero_of_forall_not fun x hx hcur hbad ↦ ?_
      obtain ⟨hL, _, _⟩ := abs_eq_one_fiber_props heq hx hcur
      have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hL, heq, div_self hn_pos, sub_self, abs_zero] at hbad
      linarith
    rw [hzero]
    positivity

/-- Convergence in probability of `hullLength x / n` to `|β|` in any ballistic fiber
`betaStar r < |β| ≤ 1`. -/
theorem tendsto_fiberProb_hullLength_ballistic {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hβ_gt : betaStar ((Fintype.card F - 1 : ℕ) : ℝ) < |β|)
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        fiberProb F ⌊β * (n : ℝ)⌋ n (fun x ↦ ε ≤ |(hullLength x : ℝ) / (n : ℝ) - (|β|)|))
      atTop (𝓝 0) :=
  let ⟨_, hδ, h_exp⟩ := fiberProb_hullLength_ballistic_le (F := F) hβ hβ_gt hε
  tendsto_zero_of_exp_bound hδ (fun n ↦ fiberProb_nonneg F _ n _) h_exp

/-- Exponentially decaying tail bound for lamp density `lampCount x / hullLength x` around
`(1 - |β|) / |β|` in any ballistic fiber `betaStar r < |β| ≤ 1`. -/
theorem fiberProb_lampDensity_ballistic_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hβ_gt : betaStar ((Fintype.card F - 1 : ℕ) : ℝ) < |β|)
    (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ |(lampCount x : ℝ) / (hullLength x : ℝ) - (1 - |β|) / (|β|)|) ≤
        C * Real.exp (-δ * (n : ℝ)) := by
  let r : ℝ := ((Fintype.card F - 1 : ℕ) : ℝ)
  let u₀ : ℝ := (1 - |β|) / |β|
  let ε' : ℝ := min (|β| / 2) (ε * |β| / (2 * (1 + u₀)))
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast one_le_card_sub_one (F := F)
  rcases lt_or_eq_of_le (abs_le.mpr hβ) with hlt | heq
  · have hβ_abs_pos : 0 < |β| := (betaStar_pos hr).trans hβ_gt
    have hu₀_nonneg : 0 ≤ u₀ := div_nonneg (sub_nonneg.mpr hlt.le) hβ_abs_pos.le
    have hε'_pos : 0 < ε' := lt_min (half_pos hβ_abs_pos) (by positivity)
    have hδ : 0 < deltaEps r |β| ε' / 2 :=
      half_pos (deltaEps_pos_of_mem_Ico hr ⟨abs_nonneg β, hlt⟩ hε'_pos)
    obtain ⟨C, hC_pos, hC⟩ := fiberProb_dist_optPoint_le (F := F) (abs_lt.mp hlt) hε'_pos
    refine ⟨_, hδ, C, hC_pos, fun n hn1 ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hopt : optPoint r |β| = (|β|, 1 - |β|) := optPoint_of_betaStar_le hr hβ_gt.le
    refine (fiberProb_mono fun x _ _ hx ↦ ?_).trans (hC n hn1)
    rw [hopt]
    by_contra! hlt_dev
    have hdens := lampDensity_dev_lt_of_hull_lamp hβ_abs_pos (sub_nonneg.mpr hlt.le) hε
      hn_pos (max_lt_iff.mp hlt_dev).1 (max_lt_iff.mp hlt_dev).2
    change |(lampCount x : ℝ) / (hullLength x : ℝ) - u₀| < ε at hdens
    linarith
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn1 ↦ ?_⟩
    have hzero :
        fiberProb F ⌊β * (n : ℝ)⌋ n
          (fun x ↦ ε ≤ |(lampCount x : ℝ) / (hullLength x : ℝ) - (1 - |β|) / (|β|)|) = 0 := by
      refine fiberProb_eq_zero_of_forall_not fun x hx hcur hbad ↦ ?_
      obtain ⟨_, hm, _⟩ := abs_eq_one_fiber_props heq hx hcur
      rw [hm, heq, Nat.cast_zero, zero_div, sub_self, zero_div, sub_zero, abs_zero] at hbad
      linarith
    rw [hzero]
    positivity

/-- Convergence in probability of the lamp density `lampCount x / hullLength x` to
`(1 - |β|) / |β|` within any ballistic fiber `betaStar r < |β| ≤ 1`. -/
theorem tendsto_fiberProb_lampDensity_ballistic {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hβ_gt : betaStar ((Fintype.card F - 1 : ℕ) : ℝ) < |β|)
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        fiberProb F ⌊β * (n : ℝ)⌋ n
          (fun x ↦ ε ≤ |(lampCount x : ℝ) / (hullLength x : ℝ) - (1 - |β|) / (|β|)|))
      atTop (𝓝 0) :=
  let ⟨_, hδ, h_exp⟩ := fiberProb_lampDensity_ballistic_le (F := F) hβ hβ_gt hε
  tendsto_zero_of_exp_bound hδ (fun n ↦ fiberProb_nonneg F _ n _) h_exp

/-- Exponentially decaying tail bound showing vanishing normalized backtracking
`(hullLength x - |cursor x|) / n` in any ballistic fiber `betaStar r < |β| ≤ 1`. -/
theorem fiberProb_backtracking_ballistic_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hβ_gt : betaStar ((Fintype.card F - 1 : ℕ) : ℝ) < |β|)
    (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      fiberProb F ⌊β * (n : ℝ)⌋ n
        (fun x ↦ ε ≤ ((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ)) ≤
        C * Real.exp (-δ * (n : ℝ)) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast one_le_card_sub_one (F := F)
  rcases lt_or_eq_of_le (abs_le.mpr hβ) with hlt | heq
  · have hδ : 0 < deltaEps (r : ℝ) |β| (ε / 2) / 2 :=
      half_pos (deltaEps_pos_of_mem_Ico hr ⟨abs_nonneg β, hlt⟩ (half_pos hε))
    obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
      fiberProb_hullLength_ballistic_deltaEps_le (F := F) (abs_lt.mp hlt) hβ_gt (half_pos hε)
    refine ⟨_, hδ, exp_bound_of_eventually_le (fun n ↦ fiberProb_le_one F _ n _) hδ
      ⟨C₀, hC₀_pos, Nat.ceil (2 / ε) + 1, fun n hn ↦ ?_⟩⟩
    refine (fiberProb_mono fun x _ hcur hx ↦ ?_).trans (hC₀ n (by omega))
    have hcur_diff := cursor_natAbs_div_sub_abs_le (F := F) hε hn hcur
    have hsplit : ((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ) =
        ((hullLength x : ℝ) / (n : ℝ) - |β|) - (((cursor x).natAbs : ℝ) / (n : ℝ) - |β|) := by
      ring
    rw [hsplit] at hx
    have h1 := le_abs_self ((hullLength x : ℝ) / (n : ℝ) - |β|)
    have h2 := neg_le_abs (((cursor x).natAbs : ℝ) / (n : ℝ) - |β|)
    linarith
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n _ ↦ ?_⟩
    have hzero :
        fiberProb F ⌊β * (n : ℝ)⌋ n
          (fun x ↦ ε ≤ ((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ)) = 0 := by
      refine fiberProb_eq_zero_of_forall_not fun x hx hcur hbad ↦ ?_
      obtain ⟨hL, _, hcur_abs⟩ := abs_eq_one_fiber_props heq hx hcur
      rw [hL, hcur_abs, sub_self, zero_div] at hbad
      linarith
    rw [hzero]
    positivity

/-- Convergence in probability of normalized backtracking `(hullLength x - |cursor x|) / n` to `0`
within any ballistic fiber `betaStar r < |β| ≤ 1`. -/
theorem tendsto_fiberProb_backtracking_ballistic {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {β ε : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) (hβ_gt : betaStar ((Fintype.card F - 1 : ℕ) : ℝ) < |β|)
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        fiberProb F ⌊β * (n : ℝ)⌋ n
          (fun x ↦ ε ≤ ((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ)))
      atTop (𝓝 0) :=
  let ⟨_, hδ, h_exp⟩ := fiberProb_backtracking_ballistic_le (F := F) hβ hβ_gt hε
  tendsto_zero_of_exp_bound hδ (fun n ↦ fiberProb_nonneg F _ n _) h_exp

end BallisticFibers

end Papers.arxiv_2607_21658
