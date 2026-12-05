module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Cristina Stamate,
   "Dually cone-boundedness of a set and applications", arXiv:2601.07517,
   https://arxiv.org/abs/2601.07517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2601_07517.ConeBoundedness

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Hyperbolicity, Pseudo-Hyperbolicity, and Support Continuity (Section 2)

This module formalizes the second half of Section 2 (`Durea_Stamate_db_arxiv.tex:542-729`) of
Marius Durea and Elena-Cristina Stamate, *"Dually cone-boundedness of a set and applications"*
(`arXiv:2601.07517v1`). It links (dually) cone-boundedness of `A` to recession cones, barrier
cones, hyperbolicity, and pseudo-hyperbolicity of `\tilde{A}`, and establishes the finite- and
infinite-dimensional chains of regularity implications for the support-infimum functional `mFun A`.

## Main declarations

- `isConeBounded_tilde_iff`, `isDuallyConeBounded_tilde_iff`,
  `cone_subset_recessionCone_tilde`, `recessionCone_tilde_eq_of_isDuallyConeBounded`:
  invariance of (dually) cone-boundedness under `tilde` and recession cone identification.
- `isConeBounded_iff_isHyperbolic_of_isDuallyConeBounded`: equivalence of `K`-boundedness and
  hyperbolicity of `tilde K A` for dually `K`-bounded sets.
- `recProperCone`, `isHyperbolic_iff_bddBelow_on_bounded_strongDual`,
  `isHyperbolic_iff_continuousWithinAt_strongDual_zero`,
  `rmk3_repaired`: Goossens' characterization of hyperbolicity via boundedness below and strong
  continuity at `0` on the positive dual `(rec \tilde{A})⁺` (repaired sign).
- `prop_b_h`: `IsConeBounded K A ↔ rec \tilde{A} = K ∧ IsHyperbolic \tilde{A}`.
- `bar_tilde_eq_negDualCone`: `IsDuallyConeBounded K A ↔ bar \tilde{A} = K⁻`.
- `cor_db_ph`: `IsDuallyConeBounded K A ↔ rec \tilde{A} = K ∧ IsPseudoHyperbolic \tilde{A}`.
- `prop_fg_four_equiv`: four-way equivalence for finitely generated cones in finite dimensions.
- `cor_fin`: finite-dimensional chain `(i) → (ii) → (iii) → (iv) ↔ (v) → (vi)`.
- `cor_inf` (repaired `ρ : ℝ`): Banach-space implications `(i) → (iii)` and
  `(ii) → (iv) ↔ (v) → (vi)`.

## Source correspondence

- `Durea_Stamate_db_arxiv.tex:542-557` (, Remark 2.12):
  `isConeBounded_tilde_iff`, `isDuallyConeBounded_tilde_iff`, `cone_subset_recessionCone_tilde`,
  `recessionCone_tilde_eq_of_isDuallyConeBounded`.
- `Durea_Stamate_db_arxiv.tex:559-565` (, Remark 2.13):
  `isConeBounded_iff_isHyperbolic_of_isDuallyConeBounded`.
- `Durea_Stamate_db_arxiv.tex:567-576` (, Remark 2.14, repaired):
  `isHyperbolic_iff_bddBelow_on_bounded_strongDual`,
  `isHyperbolic_iff_continuousWithinAt_strongDual_zero`, `rmk3_repaired`.
- `Durea_Stamate_db_arxiv.tex:588-591` (, Proposition 2.16): `prop_b_h`.
- `Durea_Stamate_db_arxiv.tex:604-607` (Proposition 2.17): `bar_tilde_eq_negDualCone`.
- `Durea_Stamate_db_arxiv.tex:625-628` (, Corollary 2.18): `cor_db_ph`.
- `Durea_Stamate_db_arxiv.tex:648-659` (Proposition 2.20): `prop_fg_four_equiv`.
- `Durea_Stamate_db_arxiv.tex:669-688` (, Corollary 2.21): `cor_fin`.
- `Durea_Stamate_db_arxiv.tex:697-716` (, Corollary 2.22, repaired): `cor_inf`.

## Formalization Notes

- **Erratum 1 (`cor_inf` (iv), Corollary 2.22, `Durea_Stamate_db_arxiv.tex:707`)**: the paper
  writes `∃ ρ > 0`, which fails for `A = [0, ∞)` in `ℝ` with `K = [0, ∞)`; repaired here to
  `∃ ρ : ℝ`.
- **Erratum 3 (`rmk3`, Remark 2.14, `Durea_Stamate_db_arxiv.tex:567-573`)**: the paper writes
  `(rec \tilde{A})⁻`, whereas `m_{\tilde{A}}` equals `-∞` on nonzero elements of
  `-(rec \tilde{A})⁺` for `A = K = [0, ∞)` in `ℝ`; repaired here to `(rec \tilde{A})⁺`.
-/

@[expose] public section

namespace Papers.arxiv_2601_07517

open Filter Set Topology
open scoped Pointwise NNReal

section TildeRecessionHyperbolic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `tilde K A` is `K`-bounded iff `A` is `K`-bounded. -/
theorem isConeBounded_tilde_iff (K : ProperCone ℝ X) (A : Set X) :
    IsConeBounded K (tilde K A) ↔ IsConeBounded K A := by
  rw [prop1_i_iff_ii K (tilde K A), prop1_i_iff_ii K A]
  refine exists_congr fun ρ ↦ ?_
  exact forall₂_congr fun xStar hxStar ↦ by rw [mFun_tilde K A hxStar]

/-- `tilde K A` is dually `K`-bounded iff `A` is dually `K`-bounded. -/
theorem isDuallyConeBounded_tilde_iff (K : ProperCone ℝ X) (A : Set X) :
    IsDuallyConeBounded K (tilde K A) ↔ IsDuallyConeBounded K A := by
  rw [isDuallyConeBounded_iff_forall_mFun_ne_bot, isDuallyConeBounded_iff_forall_mFun_ne_bot]
  exact forall₂_congr fun xStar hxStar ↦ by rw [mFun_tilde K A hxStar]

/-- `K ⊆ rec (tilde K A)` for every set `A`. -/
theorem cone_subset_recessionCone_tilde (K : ProperCone ℝ X) (A : Set X) :
    (K : Set X) ⊆ (Set.recessionCone ℝ (tilde K A) : Set X) := by
  intro k hk
  rw [SetLike.mem_coe, Set.mem_recessionCone]
  intro x hx t ht
  rw [← tilde_add_cone K A]
  exact ⟨x, hx, t • k, K.smul_mem hk ht, rfl⟩

/-- If `A` is nonempty and dually `K`-bounded, then `rec (tilde K A) = K`. -/
theorem recessionCone_tilde_eq_of_isDuallyConeBounded (K : ProperCone ℝ X) {A : Set X}
    (hA : A.Nonempty) (hdu : IsDuallyConeBounded K A) :
    (Set.recessionCone ℝ (tilde K A) : Set X) = (K : Set X) := by
  refine Subset.antisymm (fun u hu ↦ ?_) (cone_subset_recessionCone_tilde K A)
  rw [SetLike.mem_coe, ← ProperCone.predual_strongDual_eq K, ProperCone.mem_predual]
  intro f hf
  obtain ⟨a, ha⟩ := hA
  obtain ⟨m, hm⟩ := hdu f hf
  have htilde_bdd : ∀ y ∈ tilde K A, m ≤ f y := fun y hy ↦ by
    have hle : (m : EReal) ≤ mFun (tilde K A) f := by
      rw [mFun_tilde K A hf]
      exact coe_le_mFun_iff.mpr fun a' ha' ↦ hm ⟨a', ha', rfl⟩
    exact coe_le_mFun_iff.mp hle y hy
  by_contra! hneg
  obtain ⟨n, hn⟩ := exists_nat_gt ((f a - m) / (-f u))
  have hmem : a + (n : ℝ) • u ∈ tilde K A :=
    Set.mem_recessionCone.mp hu a (subset_tilde K A ha) n (Nat.cast_nonneg n)
  have hle := htilde_bdd _ hmem
  rw [map_add, map_smul, smul_eq_mul] at hle
  have hgt : f a - m < (n : ℝ) * (-f u) := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
  linarith

/-- If `A` is nonempty and dually `K`-bounded, then `A` is `K`-bounded iff `tilde K A` is
hyperbolic. -/
theorem isConeBounded_iff_isHyperbolic_of_isDuallyConeBounded (K : ProperCone ℝ X) {A : Set X}
    (hA : A.Nonempty) (hdu : IsDuallyConeBounded K A) :
    IsConeBounded K A ↔ IsHyperbolic (tilde K A) := by
  rw [← isConeBounded_tilde_iff K A, isConeBounded_iff, isHyperbolic_iff,
    recessionCone_tilde_eq_of_isDuallyConeBounded K hA hdu]

/-- The recession cone of a closed set `C ⊆ X` bundled as a `ProperCone ℝ X`. -/
def recProperCone {C : Set X} (hCcl : IsClosed C) : ProperCone ℝ X where
  toSubmodule := Set.recessionCone ℝ C
  isClosed' := Set.isClosed_recessionCone hCcl

/-- Definitional carrier equality for `recProperCone`. -/
lemma recProperCone_def {C : Set X} (hCcl : IsClosed C) :
    (recProperCone hCcl : Set X) = (Set.recessionCone ℝ C : Set X) := rfl

/-- Membership characterization for `recProperCone`. -/
@[simp, grind =] lemma mem_recProperCone {C : Set X} {hCcl : IsClosed C} {x : X} :
    x ∈ recProperCone hCcl ↔ x ∈ Set.recessionCone ℝ C := .rfl

private lemma mFun_zero_eq_zero {C : Set X} (hCne : C.Nonempty) :
    mFun C (0 : StrongDual ℝ X) = (0 : EReal) := by
  obtain ⟨c₀, hc₀⟩ := hCne
  refine le_antisymm ?_ ?_
  · simpa using mFun_le_apply (xStar := (0 : StrongDual ℝ X)) hc₀
  · exact coe_le_mFun_iff.mpr fun _ _ ↦ by simp

private lemma scale_mFun_ge_of_unitBall {R : ProperCone ℝ X} {C : Set X} (hCne : C.Nonempty)
    {ρ : ℝ} (hρ : ∀ g ∈ R.strongDual, ‖g‖ ≤ 1 → (ρ : EReal) ≤ mFun C g)
    {f : StrongDual ℝ X} (hf : f ∈ R.strongDual) :
    ((ρ * ‖f‖ : ℝ) : EReal) ≤ mFun C f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [mFun_zero_eq_zero hCne]
  · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let g : StrongDual ℝ X := ‖f‖⁻¹ • f
    have hgR : g ∈ R.strongDual := R.strongDual.smul_mem hf (inv_nonneg.mpr hpos.le)
    have hg_norm : ‖g‖ ≤ 1 := by
      change ‖‖f‖⁻¹ • f‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hfg : f = ‖f‖ • g := by
      change f = ‖f‖ • (‖f‖⁻¹ • f)
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hmul := mul_le_mul_of_nonneg_left (hρ g hgR hg_norm)
      (by exact_mod_cast hpos.le : (0 : EReal) ≤ ‖f‖)
    calc
      ((ρ * ‖f‖ : ℝ) : EReal) = ((‖f‖ * ρ : ℝ) : EReal) := by ring_nf
      _ = (‖f‖ : EReal) * (ρ : EReal) := EReal.coe_mul _ _
      _ ≤ (‖f‖ : EReal) * mFun C g := hmul
      _ = mFun C (‖f‖ • g) := (mFun_smul_dual_nonneg hCne hpos.le g).symm
      _ = mFun C f := by rw [← hfg]

private lemma exists_real_closed_interval_in_nhds_zero {U : Set EReal}
    (hU : U ∈ 𝓝 (0 : EReal)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EReal, ((-δ : ℝ) : EReal) ≤ x → x ≤ (δ : EReal) → x ∈ U := by
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨⊥, EReal.bot_lt_coe 0⟩ ⟨⊤, EReal.coe_lt_top 0⟩).mp hU
  have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Ioo l u ∈ 𝓝 (0 : ℝ) :=
    continuous_coe_real_ereal.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds ⟨hl, hu⟩)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r / 2, half_pos hr_pos, fun x hx_lo hx_hi ↦ hlu ⟨?_, ?_⟩⟩
  · have hmem : -(r / 2) ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Ioo l u :=
      hr_sub (by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hr_pos)]; linarith)
    exact lt_of_lt_of_le hmem.1 hx_lo
  · have hmem : r / 2 ∈ ((↑) : ℝ → EReal) ⁻¹' Set.Ioo l u :=
      hr_sub (by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos)]; linarith)
    exact lt_of_le_of_lt hx_hi hmem.2

/-- Goossens' characterization (part 1): a closed set `C` is hyperbolic iff `mFun C` is bounded
below on every norm-bounded subset of `(rec C)⁺` (repaired from `(rec C)⁻`). -/
theorem isHyperbolic_iff_bddBelow_on_bounded_strongDual {C : Set X} (hCcl : IsClosed C) :
    IsHyperbolic C ↔
      ∀ S ⊆ ((recProperCone hCcl).strongDual : Set (StrongDual ℝ X)),
        Bornology.IsBounded S → ∃ ρ : ℝ, ∀ f ∈ S, (ρ : EReal) ≤ mFun C f := by
  let R : ProperCone ℝ X := recProperCone hCcl
  rw [isHyperbolic_iff, ← recProperCone_def hCcl, ← isConeBounded_iff, prop1_i_iff_ii R C]
  constructor
  · rintro ⟨ρ, hρ⟩ S hSR hSbdd
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ X)).mp hSbdd
    let M₀ : ℝ := max M 0
    let ρ₀ : ℝ := min ρ 0
    have hM₀ : 0 ≤ M₀ := le_max_right M 0
    have hρ₀ : ρ₀ ≤ 0 := min_le_right ρ 0
    refine ⟨ρ₀ * M₀, fun f hfS ↦ ?_⟩
    have hf_norm : ‖f‖ ≤ M₀ :=
      (mem_closedBall_zero_iff.mp (hM hfS)).trans (le_max_left M 0)
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · simp [mFun_def]
    · have hsc := scale_mFun_ge_of_unitBall hCne
        (fun g hg hgnorm ↦ (EReal.coe_le_coe_iff.mpr (min_le_left ρ 0)).trans (hρ g hg hgnorm))
        (hSR hfS)
      exact le_trans
        (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonpos_left hf_norm hρ₀)) hsc
  · intro hS
    obtain ⟨ρ, hρ⟩ := hS ((R.strongDual : Set (StrongDual ℝ X)) ∩ Metric.closedBall 0 1)
      Set.inter_subset_left (Metric.isBounded_closedBall.subset Set.inter_subset_right)
    exact ⟨ρ, fun f hf hfnorm ↦
      hρ f ⟨hf, by simpa [Metric.mem_closedBall, dist_zero_right] using hfnorm⟩⟩

/-- Goossens' characterization (part 2): a nonempty closed set `C` is hyperbolic iff `mFun C`
restricted to `(rec C)⁺` is strongly continuous at `0` (repaired from `(rec C)⁻`). -/
theorem isHyperbolic_iff_continuousWithinAt_strongDual_zero {C : Set X} (hCne : C.Nonempty)
    (hCcl : IsClosed C) :
    IsHyperbolic C ↔
      ContinuousWithinAt (mFun C) ((recProperCone hCcl).strongDual : Set (StrongDual ℝ X)) 0 := by
  let R : ProperCone ℝ X := recProperCone hCcl
  rw [isHyperbolic_iff, ← recProperCone_def hCcl, ← isConeBounded_iff, prop1_i_iff_ii R C]
  constructor
  · rintro ⟨ρ, hρ⟩
    have ⟨c₀, hc₀⟩ := hCne
    let M : ℝ := max (-ρ) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hlo_all : ∀ f ∈ R.strongDual, ((-M * ‖f‖ : ℝ) : EReal) ≤ mFun C f := fun f hf ↦
      scale_mFun_ge_of_unitBall hCne
        (fun g hg hgnorm ↦
          (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left (-ρ) 1])).trans (hρ g hg hgnorm)) hf
    rw [ContinuousWithinAt, mFun_zero_eq_zero hCne]
    refine tendsto_nhds.mpr fun U hU_open h0U ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_real_closed_interval_in_nhds_zero (hU_open.mem_nhds h0U)
    let K_lip : ℝ := max M ‖c₀‖ + 1
    have hK_pos : 0 < K_lip := by positivity
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : StrongDual ℝ X) (div_pos hδ_pos hK_pos)] with
      f hf_ball hfR
    rw [Metric.mem_ball, dist_zero_right] at hf_ball
    have hlo : ((-δ : ℝ) : EReal) ≤ mFun C f := by
      have h1 : -δ ≤ -M * ‖f‖ := by
        have hmul : M * ‖f‖ ≤ K_lip * (δ / K_lip) := by
          refine mul_le_mul (by linarith [le_max_left M ‖c₀‖]) hf_ball.le (norm_nonneg f) hK_pos.le
        rw [mul_div_cancel₀ _ hK_pos.ne'] at hmul
        linarith
      exact (EReal.coe_le_coe_iff.mpr h1).trans (hlo_all f hfR)
    have hhi : mFun C f ≤ (δ : EReal) := by
      have h1 : f c₀ ≤ δ := by
        have hfc : f c₀ ≤ ‖f c₀‖ := Real.le_norm_self _
        have hle : ‖f c₀‖ ≤ ‖f‖ * ‖c₀‖ := f.le_opNorm c₀
        have hmul : ‖f‖ * ‖c₀‖ ≤ (δ / K_lip) * K_lip := by
          refine mul_le_mul hf_ball.le (by linarith [le_max_right M ‖c₀‖]) (norm_nonneg c₀)
            (div_nonneg hδ_pos.le hK_pos.le)
        rw [div_mul_cancel₀ _ hK_pos.ne'] at hmul
        linarith
      exact (mFun_le_apply hc₀).trans (EReal.coe_le_coe_iff.mpr h1)
    exact hδ_sub (mFun C f) hlo hhi
  · intro hcont
    rw [ContinuousWithinAt, mFun_zero_eq_zero hCne] at hcont
    have hmem : Set.Ioi (-1 : EReal) ∈ 𝓝 (0 : EReal) :=
      isOpen_Ioi.mem_nhds (show ((-1 : ℝ) : EReal) < (0 : EReal) from
        EReal.coe_lt_coe_iff.mpr (by norm_num))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_inf_principal.mp (hcont hmem))
    refine ⟨-(2 / δ), fun f hfR hf_norm ↦ ?_⟩
    have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
    let g : StrongDual ℝ X := (δ / 2) • f
    have hgR : g ∈ R.strongDual := R.strongDual.smul_mem hfR hhalf_pos.le
    have hg_ball : g ∈ Metric.ball (0 : StrongDual ℝ X) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖(δ / 2) • f‖ < δ
      rw [norm_smul, Real.norm_of_nonneg hhalf_pos.le]
      calc
        (δ / 2) * ‖f‖ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left hf_norm hhalf_pos.le
        _ = δ / 2 := mul_one _
        _ < δ := half_lt_self hδ_pos
    have hgt : (-1 : EReal) < mFun C g := hδ_ball hg_ball hgR
    rw [mFun_smul_dual_nonneg hCne hhalf_pos.le f] at hgt
    have hle : ((-1 : ℝ) : EReal) ≤ ((δ / 2 : ℝ) : EReal) * mFun C f := hgt.le
    rcases eq_or_ne (mFun C f) ⊥ with hbot | hnbot
    · rw [hbot, EReal.mul_bot_of_pos (by exact_mod_cast hhalf_pos)] at hle
      exact False.elim (EReal.coe_ne_bot (-1) (le_bot_iff.mp hle))
    · have hntop : mFun C f ≠ ⊤ := mFun_ne_top hCne f
      have hcoe : ((mFun C f).toReal : EReal) = mFun C f := EReal.coe_toReal hntop hnbot
      rw [← hcoe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
      rw [← hcoe, EReal.coe_le_coe_iff]
      calc
        -(2 / δ) = (-1 : ℝ) / (δ / 2) := by ring
        _ ≤ (mFun C f).toReal := (div_le_iff₀' hhalf_pos).mpr hle

/-- For nonempty `A`, `tilde K A` is hyperbolic iff `mFun (tilde K A)` is bounded below on every
bounded subset of `(rec (tilde K A))⁺`, and iff its restriction to `(rec (tilde K A))⁺` is
strongly continuous at `0`. -/
theorem rmk3_repaired (K : ProperCone ℝ X) {A : Set X} (hA : A.Nonempty) :
    (IsHyperbolic (tilde K A) ↔
        ∀ S ⊆ ((recProperCone (isClosed_tilde K A)).strongDual : Set (StrongDual ℝ X)),
          Bornology.IsBounded S → ∃ ρ : ℝ, ∀ f ∈ S, (ρ : EReal) ≤ mFun (tilde K A) f) ∧
      (IsHyperbolic (tilde K A) ↔
        ContinuousWithinAt (mFun (tilde K A))
          ((recProperCone (isClosed_tilde K A)).strongDual : Set (StrongDual ℝ X)) 0) :=
  ⟨isHyperbolic_iff_bddBelow_on_bounded_strongDual (isClosed_tilde K A),
    isHyperbolic_iff_continuousWithinAt_strongDual_zero ((tilde_nonempty_iff K A).mpr hA)
      (isClosed_tilde K A)⟩

/-- A nonempty set `A` is `K`-bounded iff `rec (tilde K A) = K` and `tilde K A` is hyperbolic. -/
theorem prop_b_h (K : ProperCone ℝ X) {A : Set X} (hA : A.Nonempty) :
    IsConeBounded K A ↔
      (Set.recessionCone ℝ (tilde K A) : Set X) = (K : Set X) ∧ IsHyperbolic (tilde K A) := by
  constructor
  · intro hcb
    have hdu := hcb.isDuallyConeBounded
    exact ⟨recessionCone_tilde_eq_of_isDuallyConeBounded K hA hdu,
      (isConeBounded_iff_isHyperbolic_of_isDuallyConeBounded K hA hdu).mp hcb⟩
  · rintro ⟨hrec, ℓ, hℓ, hsub⟩
    rw [hrec] at hsub
    exact (isConeBounded_tilde_iff K A).mp ⟨ℓ, hℓ, hsub⟩

/-- A nonempty set `A` is dually `K`-bounded iff `bar (tilde K A) = K⁻`. -/
theorem bar_tilde_eq_negDualCone (K : ProperCone ℝ X) {A : Set X} (hA : A.Nonempty) :
    IsDuallyConeBounded K A ↔
      (barrierCone (tilde K A) : Set (StrongDual ℝ X)) =
        (negDualCone K : Set (StrongDual ℝ X)) := by
  constructor
  · intro hdu
    ext f
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_barrierCone, mem_negDualCone]
    constructor
    · intro hbdd
      by_contra! hnot
      obtain ⟨k, hk, hfk⟩ := hnot
      obtain ⟨a, ha⟩ := hA
      obtain ⟨M, hM⟩ := hbdd
      obtain ⟨n, hn⟩ := exists_nat_gt ((M - f a) / f k)
      have hmem : a + (n : ℝ) • k ∈ tilde K A := by
        rw [← tilde_add_cone K A]
        exact ⟨a, subset_tilde K A ha, (n : ℝ) • k, K.smul_mem hk (Nat.cast_nonneg n), rfl⟩
      have hle := hM ⟨_, hmem, rfl⟩
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hgt : M - f a < (n : ℝ) * f k := (div_lt_iff₀ hfk).mp hn
      linarith
    · intro hf
      have hneg : -f ∈ K.strongDual := mem_negDualCone_iff_neg_mem_strongDual.mp hf
      have hdu_tilde : IsDuallyConeBounded K (tilde K A) :=
        (isDuallyConeBounded_tilde_iff K A).mpr hdu
      obtain ⟨m, hm⟩ := hdu_tilde (-f) hneg
      refine ⟨-m, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hle := hm ⟨x, hx, rfl⟩
      change m ≤ -(f x) at hle
      linarith
  · intro heq xStar hxStar
    have hneg : -xStar ∈ (barrierCone (tilde K A) : Set (StrongDual ℝ X)) := by
      rw [heq]
      exact mem_negDualCone_iff_neg_mem_strongDual.mpr (by simpa using hxStar)
    obtain ⟨M, hM⟩ := hneg
    refine ⟨-M, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hle := hM ⟨a, subset_tilde K A ha, rfl⟩
    change -(xStar a) ≤ M at hle
    linarith

/-- A nonempty set `A` is dually `K`-bounded iff `rec (tilde K A) = K` and `tilde K A` is
pseudo-hyperbolic. -/
theorem cor_db_ph (K : ProperCone ℝ X) {A : Set X} (hA : A.Nonempty) :
    IsDuallyConeBounded K A ↔
      (Set.recessionCone ℝ (tilde K A) : Set X) = (K : Set X) ∧ IsPseudoHyperbolic (tilde K A) := by
  constructor
  · intro hdu
    have hrec := recessionCone_tilde_eq_of_isDuallyConeBounded K hA hdu
    have hbar := (bar_tilde_eq_negDualCone K hA).mp hdu
    have hv_iff : ∀ v : X, v ∈ Set.recessionCone ℝ (tilde K A) ↔ v ∈ K := fun v ↦ by
      rw [← SetLike.mem_coe, hrec, SetLike.mem_coe]
    refine ⟨hrec, ?_⟩
    rw [isPseudoHyperbolic_iff, hbar]
    ext f
    simp [hv_iff]
  · rintro ⟨hrec, hph⟩
    have hv_iff : ∀ v : X, v ∈ Set.recessionCone ℝ (tilde K A) ↔ v ∈ K := fun v ↦ by
      rw [← SetLike.mem_coe, hrec, SetLike.mem_coe]
    rw [isPseudoHyperbolic_iff] at hph
    have hbar : (barrierCone (tilde K A) : Set (StrongDual ℝ X)) =
        (negDualCone K : Set (StrongDual ℝ X)) := by
      rw [hph]
      ext f
      simp [hv_iff]
    exact (bar_tilde_eq_negDualCone K hA).mpr hbar

/-- If `X` is finite-dimensional, `K` is finitely generated, and `A` is nonempty, then
`K`-boundedness, dually `K`-boundedness, `rec (tilde K A) = K ∧ IsHyperbolic (tilde K A)`, and
`rec (tilde K A) = K ∧ IsPseudoHyperbolic (tilde K A)` are all equivalent. -/
theorem prop_fg_four_equiv [FiniteDimensional ℝ X] (K : ProperCone ℝ X)
    (hK : (K : PointedCone ℝ X).FG) {A : Set X} (hA : A.Nonempty) :
    (IsConeBounded K A ↔ IsDuallyConeBounded K A) ∧
      (IsDuallyConeBounded K A ↔
        (Set.recessionCone ℝ (tilde K A) : Set X) = (K : Set X) ∧ IsHyperbolic (tilde K A)) ∧
      ((Set.recessionCone ℝ (tilde K A) : Set X) = (K : Set X) ∧ IsHyperbolic (tilde K A) ↔
        (Set.recessionCone ℝ (tilde K A) : Set X) = (K : Set X) ∧
          IsPseudoHyperbolic (tilde K A)) := by
  have h12 : IsConeBounded K A ↔ IsDuallyConeBounded K A :=
    ⟨fun h ↦ h.isDuallyConeBounded, prop2 K hK A⟩
  have h13 := prop_b_h K hA
  have h24 := cor_db_ph K hA
  refine ⟨h12, ?_, ?_⟩
  · exact h12.symm.trans h13
  · exact h13.symm.trans (h12.trans h24)

end TildeRecessionHyperbolic

section ContinuityCorollaries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma mFun_cone_eq_zero (K : ProperCone ℝ X) {f : StrongDual ℝ X}
    (hf : f ∈ K.strongDual) : mFun (K : Set X) f = (0 : EReal) :=
  le_antisymm (by simpa using mFun_le_apply (xStar := f) K.zero_mem)
    (coe_le_mFun_iff.mpr fun k hk ↦ hf hk)

private lemma mFun_finite_of_continuousOn {K : ProperCone ℝ X} {A : Set X} (hA : A.Nonempty)
    (hcont : ContinuousOn (mFun A) (K.strongDual : Set (StrongDual ℝ X)))
    {f : StrongDual ℝ X} (hf : f ∈ K.strongDual) :
    mFun A f ≠ ⊥ ∧ mFun A f ≠ ⊤ := by
  refine ⟨?_, mFun_ne_top hA f⟩
  intro hbot
  have hwithin : ContinuousWithinAt (mFun A) (K.strongDual : Set (StrongDual ℝ X)) 0 :=
    hcont 0 K.strongDual.zero_mem
  have hwithin_tend :
      Tendsto (mFun A) (𝓝[(K.strongDual : Set (StrongDual ℝ X))] 0) (𝓝 (0 : EReal)) := by
    simpa [mFun_zero_eq_zero hA] using hwithin.tendsto
  have hmem : Set.Ioi (-1 : EReal) ∈ 𝓝 (0 : EReal) :=
    isOpen_Ioi.mem_nhds (show ((-1 : ℝ) : EReal) < (0 : EReal) from
      EReal.coe_lt_coe_iff.mpr (by norm_num))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp (mem_inf_principal.mp (hwithin_tend hmem))
  let t : ℝ := δ / (2 * (‖f‖ + 1))
  have ht_pos : 0 < t := by positivity
  have htf_mem : t • f ∈ K.strongDual := K.strongDual.smul_mem hf ht_pos.le
  have htf_ball : t • f ∈ Metric.ball (0 : StrongDual ℝ X) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hnorm_lt : ‖f‖ < ‖f‖ + 1 := lt_add_one ‖f‖
    have h1 : t * ‖f‖ ≤ t * (‖f‖ + 1) := mul_le_mul_of_nonneg_left hnorm_lt.le ht_pos.le
    have h2 : t * (‖f‖ + 1) = δ / 2 := by dsimp [t]; field_simp
    linarith
  have hgt : (-1 : EReal) < mFun A (t • f) := hδ_ball htf_ball htf_mem
  rw [mFun_smul_dual_nonneg hA ht_pos.le f, hbot,
    EReal.mul_bot_of_pos (by exact_mod_cast ht_pos)] at hgt
  exact not_lt_of_ge bot_le hgt

private lemma cor_fin_iv_iff_v (K : ProperCone ℝ X) (A : Set X) :
    (∃ ρ : ℝ, ∀ f ∈ K.strongDual, ((ρ * ‖f‖ : ℝ) : EReal) ≤ mFun A f) ↔ IsConeBounded K A := by
  rw [prop1_i_iff_ii K A]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨min ρ 0, fun f hf hfnorm ↦ ?_⟩
    have hle : min ρ 0 ≤ ρ * ‖f‖ := calc
      min ρ 0 = min ρ 0 * 1 := (mul_one _).symm
      _ ≤ min ρ 0 * ‖f‖ := mul_le_mul_of_nonpos_left hfnorm (min_le_right ρ 0)
      _ ≤ ρ * ‖f‖ := mul_le_mul_of_nonneg_right (min_le_left ρ 0) (norm_nonneg f)
    exact (EReal.coe_le_coe_iff.mpr hle).trans (hρ f hf)
  · rintro ⟨ρ₀, hρ₀⟩
    refine ⟨min ρ₀ 0, fun f hf ↦ ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp [mFun_def]
    · exact scale_mFun_ge_of_unitBall hAne
        (fun g hg hgnorm ↦ (EReal.coe_le_coe_iff.mpr (min_le_left ρ₀ 0)).trans (hρ₀ g hg hgnorm)) hf

private lemma cor_i_imp_lipschitz {K : ProperCone ℝ X} {A : Set X} (hA : A.Nonempty)
    {B : Set X} (hBbdd : Bornology.IsBounded B) (hAB : A = B + (K : Set X)) :
    (∀ f ∈ K.strongDual, mFun A f ≠ ⊥ ∧ mFun A f ≠ ⊤) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun f : StrongDual ℝ X ↦ (mFun A f).toReal)
        (K.strongDual : Set (StrongDual ℝ X)) := by
  have hBne : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    rw [hAB] at ha
    obtain ⟨b, hb, _, _, _⟩ := ha
    exact ⟨b, hb⟩
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hBbdd
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hBnorm : ∀ b ∈ B, ‖b‖ ≤ M₀ := fun b hb ↦
    (mem_closedBall_zero_iff.mp (hM hb)).trans (le_max_left M 0)
  have hm_eq : ∀ f ∈ K.strongDual, mFun A f = ((sInf (f '' B) : ℝ) : EReal) := fun f hf ↦ by
    have hbdd : BddBelow (f '' B) := ⟨-(‖f‖ * M₀), by
      rintro _ ⟨b, hb, rfl⟩
      have h1 : -(f b) ≤ ‖f b‖ := neg_le_abs (f b)
      have h2 : ‖f b‖ ≤ ‖f‖ * ‖b‖ := f.le_opNorm b
      have h3 : ‖f‖ * ‖b‖ ≤ ‖f‖ * M₀ := mul_le_mul_of_nonneg_left (hBnorm b hb) (norm_nonneg f)
      linarith⟩
    rw [hAB, mFun_add hBne K.nonempty f, mFun_cone_eq_zero K hf, add_zero,
      mFun_eq_coe_sInf hBne hbdd]
  let L₀ : ℝ≥0 := ⟨M₀, hM₀_nonneg⟩
  refine ⟨fun f hf ↦ ?_, L₀, ?_⟩
  · rw [hm_eq f hf]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro f hf g hg
    have hfeq : (mFun A f).toReal = sInf (f '' B) := by rw [hm_eq f hf, EReal.toReal_coe]
    have hgeq : (mFun A g).toReal = sInf (g '' B) := by rw [hm_eq g hg, EReal.toReal_coe]
    rw [hfeq, hgeq]
    have hdiff_le : ∀ u v : StrongDual ℝ X,
        sInf (u '' B) - sInf (v '' B) ≤ M₀ * dist u v := fun u v ↦ by
      have hubdd : BddBelow (u '' B) := ⟨-(‖u‖ * M₀), by
        rintro _ ⟨b, hb, rfl⟩
        have h1 : -(u b) ≤ ‖u b‖ := neg_le_abs (u b)
        have h2 : ‖u b‖ ≤ ‖u‖ * M₀ :=
          (u.le_opNorm b).trans (mul_le_mul_of_nonneg_left (hBnorm b hb) (norm_nonneg u))
        linarith⟩
      have hstep : ∀ b ∈ B, sInf (u '' B) - M₀ * dist u v ≤ v b := fun b hb ↦ by
        have hcs : sInf (u '' B) ≤ u b := csInf_le hubdd ⟨b, hb, rfl⟩
        have hbd : u b - v b ≤ M₀ * dist u v := by
          have h1 : u b - v b = (u - v) b := rfl
          have h2 : (u - v) b ≤ ‖(u - v) b‖ := Real.le_norm_self _
          have h3 : ‖(u - v) b‖ ≤ ‖u - v‖ * ‖b‖ := (u - v).le_opNorm b
          have h4 : ‖u - v‖ * ‖b‖ ≤ ‖u - v‖ * M₀ :=
            mul_le_mul_of_nonneg_left (hBnorm b hb) (norm_nonneg _)
          rw [dist_eq_norm]
          linarith
        linarith
      have hcs2 : sInf (u '' B) - M₀ * dist u v ≤ sInf (v '' B) :=
        le_csInf (hBne.image (⇑v)) (by rintro _ ⟨b, hb, rfl⟩; exact hstep b hb)
      linarith
    rw [Real.dist_eq, abs_le]
    have hL₀ : (L₀ : ℝ) = M₀ := rfl
    rw [hL₀]
    refine ⟨?_, ?_⟩
    · have := hdiff_le g f
      rw [dist_comm] at this
      linarith
    · exact hdiff_le f g

/-- In a finite-dimensional normed space, for nonempty `A`, each of (i) bounded Motzkin
decomposition, (ii) Lipschitz `mFun A` on `K⁺`, (iii) continuous `mFun A` on `K⁺`, (iv) uniform
linear lower bound `ρ * ‖x*‖ ≤ mFun A x*`, (v) `K`-boundedness, and (vi) finiteness of `mFun A`
on `K⁺` implies the next, and `(iv) ↔ (v)`. -/
theorem cor_fin [FiniteDimensional ℝ X] (K : ProperCone ℝ X) {A : Set X} (hA : A.Nonempty) :
    ((∃ B : Set X, Bornology.IsBounded B ∧ A = B + (K : Set X)) →
      (∀ f ∈ K.strongDual, mFun A f ≠ ⊥ ∧ mFun A f ≠ ⊤) ∧
        ∃ L : ℝ≥0, LipschitzOnWith L (fun f : StrongDual ℝ X ↦ (mFun A f).toReal)
          (K.strongDual : Set (StrongDual ℝ X))) ∧
    (((∀ f ∈ K.strongDual, mFun A f ≠ ⊥ ∧ mFun A f ≠ ⊤) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun f : StrongDual ℝ X ↦ (mFun A f).toReal)
        (K.strongDual : Set (StrongDual ℝ X))) →
      ContinuousOn (mFun A) (K.strongDual : Set (StrongDual ℝ X))) ∧
    (ContinuousOn (mFun A) (K.strongDual : Set (StrongDual ℝ X)) →
      ∃ ρ : ℝ, ∀ f ∈ K.strongDual, ((ρ * ‖f‖ : ℝ) : EReal) ≤ mFun A f) ∧
    ((∃ ρ : ℝ, ∀ f ∈ K.strongDual, ((ρ * ‖f‖ : ℝ) : EReal) ≤ mFun A f) ↔ IsConeBounded K A) ∧
    (IsConeBounded K A → ∀ f ∈ K.strongDual, mFun A f ≠ ⊥ ∧ mFun A f ≠ ⊤) := by
  refine ⟨?_, ?_, ?_, cor_fin_iv_iff_v K A, ?_⟩
  · rintro ⟨B, hBbdd, hAB⟩
    exact cor_i_imp_lipschitz hA hBbdd hAB
  · rintro ⟨hfin, L, hlips⟩
    have hcont_coe : ContinuousOn (fun f : StrongDual ℝ X ↦ ((mFun A f).toReal : EReal))
        (K.strongDual : Set (StrongDual ℝ X)) :=
      continuous_coe_real_ereal.comp_continuousOn hlips.continuousOn
    refine hcont_coe.congr fun f hf ↦ ?_
    exact (EReal.coe_toReal (hfin f hf).2 (hfin f hf).1).symm
  · intro hcont
    have hfin : ∀ f ∈ K.strongDual, mFun A f ≠ ⊥ ∧ mFun A f ≠ ⊤ :=
      fun f hf ↦ mFun_finite_of_continuousOn hA hcont hf
    let S : Set (StrongDual ℝ X) :=
      (K.strongDual : Set (StrongDual ℝ X)) ∩ Metric.closedBall 0 1
    have hSne : S.Nonempty := ⟨0, K.strongDual.zero_mem, by simp⟩
    have hScomp : IsCompact S :=
      (isCompact_closedBall (0 : StrongDual ℝ X) 1).inter_left K.strongDual.isClosed
    obtain ⟨f₀, hf₀S, hf₀_min⟩ := hScomp.exists_isMinOn hSne (hcont.mono Set.inter_subset_left)
    let ρ : ℝ := (mFun A f₀).toReal
    have hρ_eq : (ρ : EReal) = mFun A f₀ :=
      EReal.coe_toReal (hfin f₀ hf₀S.1).2 (hfin f₀ hf₀S.1).1
    refine ⟨ρ, fun f hf ↦ scale_mFun_ge_of_unitBall hA (fun g hg hgnorm ↦ ?_) hf⟩
    exact hρ_eq ▸ hf₀_min ⟨hg, by simpa [Metric.mem_closedBall, dist_zero_right] using hgnorm⟩
  · intro hcb f hf
    exact ⟨(isDuallyConeBounded_iff_forall_mFun_ne_bot K A).mp hcb.isDuallyConeBounded f hf,
      mFun_ne_top hA f⟩

/-- In a Banach space, for nonempty `A`, `(i)` compact Motzkin decomposition `A = B + K` implies
`(iii)` `w*`-sequential continuity of `mFun A` on `K⁺`; and `(ii)` `w*`-continuity on `K⁺` implies
`(iv)` uniform linear lower bound `∃ ρ : ℝ, ... ↔ (v) IsConeBounded K A → (vi)` finiteness on
`K⁺` (repaired `(iv)` with `ρ : ℝ`). -/
theorem cor_inf [CompleteSpace X] (K : ProperCone ℝ X) {A : Set X} (hA : A.Nonempty) :
    ((∃ B : Set X, IsCompact B ∧ A = B + (K : Set X)) →
      ∀ (u : ℕ → StrongDual ℝ X) (x : StrongDual ℝ X),
        (∀ n, u n ∈ K.strongDual) → x ∈ K.strongDual →
        Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual x)) →
        Tendsto (fun n ↦ mFun A (u n)) atTop (𝓝 (mFun A x))) ∧
    (ContinuousOn (fun w : WeakDual ℝ X ↦ mFun A w.toStrongDual)
        (StrongDual.toWeakDual '' (K.strongDual : Set (StrongDual ℝ X))) →
      ∃ ρ : ℝ, ∀ f ∈ K.strongDual, ((ρ * ‖f‖ : ℝ) : EReal) ≤ mFun A f) ∧
    ((∃ ρ : ℝ, ∀ f ∈ K.strongDual, ((ρ * ‖f‖ : ℝ) : EReal) ≤ mFun A f) ↔ IsConeBounded K A) ∧
    (IsConeBounded K A → ∀ f ∈ K.strongDual, mFun A f ≠ ⊥ ∧ mFun A f ≠ ⊤) := by
  refine ⟨?_, ?_, cor_fin_iv_iff_v K A, ?_⟩
  · rintro ⟨B, hBcomp, hAB⟩ u x hu hx htend
    have hBne : B.Nonempty := by
      obtain ⟨a, ha⟩ := hA
      rw [hAB] at ha
      obtain ⟨b, hb, _, _, _⟩ := ha
      exact ⟨b, hb⟩
    have hpt : ∀ y : X, ∃ C : ℝ, ∀ n : ℕ, ‖u n y‖ ≤ C := fun y ↦ by
      have heval : Tendsto (fun n : ℕ ↦ u n y) atTop (𝓝 (x y)) :=
        (WeakDual.eval_continuous y).continuousAt.tendsto.comp htend
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp heval 1 zero_lt_one
      let Sfin : Finset ℝ := (Finset.range N).image (fun n ↦ ‖u n y‖) ∪ {‖x y‖ + 1}
      have hSfin : Sfin.Nonempty :=
        Finset.union_nonempty.mpr (Or.inr (Finset.singleton_nonempty _))
      refine ⟨Sfin.max' hSfin, fun n ↦ ?_⟩
      rcases lt_or_ge n N with hlt | hge
      · exact Finset.le_max' Sfin _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)))
      · have hdist : |u n y - x y| < 1 := by simpa [Real.dist_eq] using hN n hge
        have hnorm : ‖u n y‖ ≤ ‖x y‖ + 1 := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          have htri := abs_sub_abs_le_abs_sub (u n y) (x y)
          linarith
        exact hnorm.trans (Finset.le_max' Sfin _
          (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n : ℕ ↦ (u n : X →L[ℝ] ℝ)) hpt
    let M : ℝ := max C ‖x‖ + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ‖x‖ := norm_nonneg x
      have : 0 ≤ max C ‖x‖ := le_trans this (le_max_right C ‖x‖)
      linarith
    have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ M := fun n ↦ by
      linarith [hC n, le_max_left C ‖x‖]
    have hm_eq : ∀ f ∈ K.strongDual, mFun A f = ((sInf (f '' B) : ℝ) : EReal) := fun f hf ↦ by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hBcomp.isBounded
      have hbdd : BddBelow (f '' B) := ⟨-(‖f‖ * max R 0), by
        rintro _ ⟨b, hb, rfl⟩
        have h1 : -(f b) ≤ ‖f b‖ := neg_le_abs (f b)
        have h2 : ‖f b‖ ≤ ‖f‖ * max R 0 := (f.le_opNorm b).trans (mul_le_mul_of_nonneg_left
          ((mem_closedBall_zero_iff.mp (hR hb)).trans (le_max_left R 0)) (norm_nonneg f))
        linarith⟩
      rw [hAB, mFun_add hBne K.nonempty f, mFun_cone_eq_zero K hf, add_zero,
        mFun_eq_coe_sInf hBne hbdd]
    have hbdd_set : ∀ f : StrongDual ℝ X, BddBelow (f '' B) := fun f ↦
      (hBcomp.image f.continuous).bddBelow
    have htend_real : Tendsto (fun n ↦ sInf (u n '' B)) atTop (𝓝 (sInf (x '' B))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let r : ℝ := ε / (3 * M)
      have hr : 0 < r := by positivity
      have hcover : B ⊆ ⋃ c ∈ B, Metric.ball c r := fun b hb ↦
        Set.mem_biUnion hb (Metric.mem_ball_self hr)
      obtain ⟨s, hsB, hsfin, hscover⟩ := hBcomp.elim_finite_subcover_image
        (fun c _ ↦ Metric.isOpen_ball) hcover
      have hev_fin : ∃ N : ℕ, ∀ n ≥ N, ∀ c ∈ s, |u n c - x c| < ε / 3 := by
        classical
        have hN : ∀ c ∈ s, ∃ N_c : ℕ, ∀ n ≥ N_c, |u n c - x c| < ε / 3 := fun c _ ↦ by
          have heval : Tendsto (fun n ↦ u n c) atTop (𝓝 (x c)) :=
            (WeakDual.eval_continuous c).continuousAt.tendsto.comp htend
          simpa [Real.dist_eq] using Metric.tendsto_atTop.mp heval (ε / 3) (by linarith)
        choose N_fn hN_fn using hN
        let s' : Finset X := hsfin.toFinset
        refine ⟨s'.sup (fun c ↦ if hc : c ∈ s then N_fn c hc else 0), fun n hn c hc ↦ ?_⟩
        refine hN_fn c hc n (le_trans ?_ hn)
        have hle := Finset.le_sup (f := fun c ↦ if hc : c ∈ s then N_fn c hc else 0)
          (hsfin.mem_toFinset.mpr hc)
        simpa [hc] using hle
      have hinf_lt : ∃ b₀ ∈ B, x b₀ < sInf (x '' B) + ε / 2 := by
        have := (csInf_lt_iff (hbdd_set x) (hBne.image (⇑x))).mp
          (lt_add_of_pos_right _ (half_pos hε))
        rcases this with ⟨_, ⟨b₀, hb₀, rfl⟩, hlt⟩
        exact ⟨b₀, hb₀, hlt⟩
      obtain ⟨b₀, hb₀, hb₀_lt⟩ := hinf_lt
      have hev_b₀ : ∃ N₀ : ℕ, ∀ n ≥ N₀, |u n b₀ - x b₀| < ε / 2 := by
        have heval : Tendsto (fun n ↦ u n b₀) atTop (𝓝 (x b₀)) :=
          (WeakDual.eval_continuous b₀).continuousAt.tendsto.comp htend
        simpa [Real.dist_eq] using Metric.tendsto_atTop.mp heval (ε / 2) (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := hev_fin
      obtain ⟨N₀, hN₀⟩ := hev_b₀
      refine ⟨max N₁ N₀, fun n hn ↦ ?_⟩
      have hupper : sInf (u n '' B) < sInf (x '' B) + ε := by
        have h1 : sInf (u n '' B) ≤ u n b₀ := csInf_le (hbdd_set (u n)) ⟨b₀, hb₀, rfl⟩
        have h2 := (abs_lt.mp (hN₀ n (le_trans (le_max_right N₁ N₀) hn))).2
        linarith
      have hlower : sInf (x '' B) - ε < sInf (u n '' B) := by
        have hpt_ge : ∀ b ∈ B, sInf (x '' B) - (2 * ε / 3) ≤ u n b := fun b hb ↦ by
          obtain ⟨c, hcs, hbc⟩ := Set.mem_iUnion₂.mp (hscover hb)
          rw [Metric.mem_ball, dist_eq_norm] at hbc
          have hxc : sInf (x '' B) ≤ x c := csInf_le (hbdd_set x) ⟨c, hsB hcs, rfl⟩
          have huc_diff : |u n c - x c| < ε / 3 := hN₁ n (le_trans (le_max_left N₁ N₀) hn) c hcs
          have hubc : |u n (b - c)| ≤ ε / 3 := by
            rw [← Real.norm_eq_abs]
            calc
              ‖u n (b - c)‖ ≤ ‖u n‖ * ‖b - c‖ := (u n).le_opNorm (b - c)
              _ ≤ M * r := mul_le_mul (hu_norm n) hbc.le (norm_nonneg _) hM_pos.le
              _ = ε / 3 := by dsimp [r]; field_simp [hM_pos.ne']
          have hmap : u n b = u n c + u n (b - c) := by rw [← map_add, add_sub_cancel]
          linarith [(abs_lt.mp huc_diff).1, (abs_le.mp hubc).1]
        have hcs_ge : sInf (x '' B) - 2 * ε / 3 ≤ sInf (u n '' B) :=
          le_csInf (hBne.image (⇑(u n))) (by rintro _ ⟨b, hb, rfl⟩; exact hpt_ge b hb)
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hm_tend : Tendsto (fun n ↦ mFun A (u n)) atTop (𝓝 (mFun A x)) := by
      rw [hm_eq x hx]
      have hcoe_tend := (continuous_coe_real_ereal.tendsto (sInf (x '' B))).comp htend_real
      exact hcoe_tend.congr fun n ↦ (hm_eq (u n) (hu n)).symm
    exact hm_tend
  · intro hcont
    have hK_closed : IsClosed (StrongDual.toWeakDual '' (K.strongDual : Set (StrongDual ℝ X))) := by
      have himg : StrongDual.toWeakDual '' (K.strongDual : Set (StrongDual ℝ X)) =
          ⋂ k : ↥(K : Set X), {w : WeakDual ℝ X | 0 ≤ w k.1} := by
        ext w
        simp only [Set.mem_image, SetLike.mem_coe, ProperCone.mem_strongDual, Set.mem_iInter,
          Set.mem_ofPred_eq, Subtype.forall]
        constructor
        · rintro ⟨f, hf, rfl⟩ k hk
          exact hf hk
        · intro hw
          exact ⟨w.toStrongDual, fun k hk ↦ hw k hk, rfl⟩
      rw [himg]
      exact isClosed_iInter fun k ↦ isClosed_Ici.preimage (WeakDual.eval_continuous k.1)
    let W₀ : Set (WeakDual ℝ X) :=
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1) ∩
        (StrongDual.toWeakDual '' (K.strongDual : Set (StrongDual ℝ X)))
    have hW₀_comp : IsCompact W₀ :=
      (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1).inter_right hK_closed
    have hW₀_ne : W₀.Nonempty :=
      ⟨0, ⟨by simp, ⟨0, K.strongDual.zero_mem, map_zero StrongDual.toWeakDual⟩⟩⟩
    obtain ⟨w₀, hw₀, hw₀_min⟩ :=
      hW₀_comp.exists_isMinOn hW₀_ne (hcont.mono Set.inter_subset_right)
    have hfin : ∀ f ∈ K.strongDual, mFun A f ≠ ⊥ ∧ mFun A f ≠ ⊤ := fun f hf ↦ by
      refine ⟨?_, mFun_ne_top hA f⟩
      intro hbot
      have hw_within : ContinuousWithinAt (fun w : WeakDual ℝ X ↦ mFun A w.toStrongDual)
          (StrongDual.toWeakDual '' (K.strongDual : Set (StrongDual ℝ X))) 0 :=
        hcont 0 ⟨0, K.strongDual.zero_mem, map_zero _⟩
      have hw_tend : Tendsto (fun w : WeakDual ℝ X ↦ mFun A w.toStrongDual)
          (𝓝[StrongDual.toWeakDual '' (K.strongDual : Set (StrongDual ℝ X))] 0)
          (𝓝 (0 : EReal)) := by
        simpa [mFun_zero_eq_zero hA] using hw_within.tendsto
      have hmem : Set.Ioi (-1 : EReal) ∈ 𝓝 (0 : EReal) :=
        isOpen_Ioi.mem_nhds (show ((-1 : ℝ) : EReal) < (0 : EReal) from
          EReal.coe_lt_coe_iff.mpr (by norm_num))
      have hsmul : Tendsto (fun t : ℝ ↦ t • StrongDual.toWeakDual f) (𝓝 (0 : ℝ))
          (𝓝 (0 : WeakDual ℝ X)) := by
        simpa [zero_smul] using
          (Continuous.tendsto (f := fun t : ℝ ↦ t • StrongDual.toWeakDual f)
            (continuous_id.smul continuous_const) 0)
      have hw_nhds := hw_tend hmem
      rw [nhdsWithin] at hw_nhds
      have hmem_nhds := mem_inf_principal.mp hw_nhds
      have hpre_t := hsmul hmem_nhds
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hpre_t
      have ht_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
        linarith
      have hK_pt : (δ / 2) • StrongDual.toWeakDual f ∈
          StrongDual.toWeakDual '' (K.strongDual : Set (StrongDual ℝ X)) := by
        refine ⟨(δ / 2) • f, K.strongDual.smul_mem hf (half_pos hδ_pos).le, ?_⟩
        exact map_smul StrongDual.toWeakDual (δ / 2) f
      have hgt : (-1 : EReal) < mFun A ((δ / 2) • StrongDual.toWeakDual f).toStrongDual :=
        hδ_ball ht_mem hK_pt
      have heq_s : ((δ / 2) • StrongDual.toWeakDual f).toStrongDual = (δ / 2) • f := by
        ext y; rfl
      rw [heq_s, mFun_smul_dual_nonneg hA (half_pos hδ_pos).le f, hbot,
        EReal.mul_bot_of_pos (by exact_mod_cast half_pos hδ_pos)] at hgt
      exact not_lt_of_ge bot_le hgt
    have hw₀_K : w₀.toStrongDual ∈ K.strongDual := by
      rcases hw₀.2 with ⟨g, hg, hgw⟩
      have heq : w₀.toStrongDual = g := by rw [← hgw]; rfl
      rwa [heq]
    let ρ : ℝ := (mFun A w₀.toStrongDual).toReal
    have hρ_eq : (ρ : EReal) = mFun A w₀.toStrongDual :=
      EReal.coe_toReal (hfin _ hw₀_K).2 (hfin _ hw₀_K).1
    refine ⟨ρ, fun f hf ↦ scale_mFun_ge_of_unitBall hA (fun g hg hgnorm ↦ ?_) hf⟩
    exact hρ_eq ▸ hw₀_min
      ⟨show StrongDual.toWeakDual g ∈
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1 by
        simpa [Metric.mem_closedBall, dist_zero_right] using hgnorm, ⟨g, hg, rfl⟩⟩
  · intro hcb f hf
    exact ⟨(isDuallyConeBounded_iff_forall_mFun_ne_bot K A).mp hcb.isDuallyConeBounded f hf,
      mFun_ne_top hA f⟩

end ContinuityCorollaries

end Papers.arxiv_2601_07517
