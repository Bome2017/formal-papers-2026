module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Dixit, Pankaj Gautam, Sorin-Mihai
   Grad, "Inertial parameterized Douglas-Rachford for generalized DC programming problems",
   arXiv:2610.11440, https://arxiv.org/abs/2610.11440. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries for Inertial Parameterized Douglas–Rachford DC Splitting

Foundational convergence lemmas, weak-strong closedness of convex subdifferentials, Hilbert-space
norm identities, and inertial descent summability estimates for generalized difference-of-convex
(GDCP) splitting on a real Hilbert space $H$.

## Main declarations

- Alvarez's inertial scalar recurrence:
  `Papers.arxiv_2610_11440.summable_max_sub_zero_of_inertial_rec`,
  `Papers.arxiv_2610_11440.exists_tendsto_of_inertial_rec`.
- Opial's weak convergence principle:
  `Papers.arxiv_2610_11440.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm`,
  `Papers.arxiv_2610_11440.exists_mem_and_tendsto_toWeakSpace_of_tendsto_norm`.
- Weak-strong closedness of convex subdifferentials:
  `Papers.arxiv_2610_11440.mem_subdifferential_of_tendsto_of_tendsto_toWeakSpace`.
- Inner-product and inertial norm identities:
  `Papers.arxiv_2610_11440.inner_sub_sub_eq_half_norm_sq`,
  `Papers.arxiv_2610_11440.norm_smul_add_one_sub_smul_sq`,
  `Papers.arxiv_2610_11440.norm_inertial_sub_sq_eq`.
- Shared inertial descent and difference estimates:
  `Papers.arxiv_2610_11440.summable_norm_sub_sq_of_inertial_descent`,
  `Papers.arxiv_2610_11440.tendsto_sub_zero_of_inertial`.

## Source correspondence

Read against `sn-article.tex` (`arXiv:2610.11440`),
Section `\label{section2}` and cited background from Bauschke–Combettes (2017):
- `\label{lem2.1}`: `summable_max_sub_zero_of_inertial_rec`, `exists_tendsto_of_inertial_rec`.
- `\label{lem2.2}`: `existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm`,
  `exists_mem_and_tendsto_toWeakSpace_of_tendsto_norm`.
- Bauschke–Combettes Proposition 16.36 (cited in `\label{section3}` and `\label{section4}`):
  `mem_subdifferential_of_tendsto_of_tendsto_toWeakSpace`.
- `\label{id1}`, `\label{id2}`: `inner_sub_sub_eq_half_norm_sq`,
  `norm_smul_add_one_sub_smul_sq`, `norm_inertial_sub_sq_eq`.
- Shared inertial step-difference estimates supporting Proposition 2 (`\label{pr1}`) and
  Proposition 4 (`\label{pr2}`): `summable_norm_sub_sq_of_inertial_descent`,
  `tendsto_sub_zero_of_inertial`.
-/

public section

namespace Papers.arxiv_2610_11440

open Bornology Filter Finset Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Alvarez's inertial convergence lemma -/

section AlvarezInertial

/-- Summability of the positive-part increments `max (a (n + 1) - a n) 0` for a real sequence
`a : ℕ → ℝ` satisfying `a (n + 2) ≤ a (n + 1) + θ n * (a (n + 1) - a n) + b n` with nonnegative
summable perturbations `b` and inertial weights `0 ≤ θ n ≤ θ_bar < 1`. -/
theorem summable_max_sub_zero_of_inertial_rec {a b θ : ℕ → ℝ} {θ_bar : ℝ}
    (hb : ∀ n, 0 ≤ b n) (hθ : ∀ n, 0 ≤ θ n) (hθ_le : ∀ n, θ n ≤ θ_bar) (hθ_lt : θ_bar < 1)
    (hrec : ∀ n, a (n + 2) ≤ a (n + 1) + θ n * (a (n + 1) - a n) + b n)
    (hb_sum : Summable b) :
    Summable (fun n ↦ max (a (n + 1) - a n) 0) := by
  let p : ℕ → ℝ := fun n ↦ max (a (n + 1) - a n) 0
  have hp_nonneg : ∀ n, 0 ≤ p n := fun _ ↦ le_max_right _ _
  have hθ_bar_nonneg : 0 ≤ θ_bar := (hθ 0).trans (hθ_le 0)
  have hp_rec : ∀ n, p (n + 1) ≤ θ_bar * p n + b n := fun n ↦ by
    refine max_le ?_ (add_nonneg (mul_nonneg hθ_bar_nonneg (hp_nonneg n)) (hb n))
    have h1 : θ n * (a (n + 1) - a n) ≤ θ n * p n :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hθ n)
    have h2 : θ n * p n ≤ θ_bar * p n :=
      mul_le_mul_of_nonneg_right (hθ_le n) (hp_nonneg n)
    linarith [hrec n]
  have hone_sub_pos : 0 < 1 - θ_bar := sub_pos.mpr hθ_lt
  have hsucc_sum : Summable (fun n ↦ p (n + 1)) := by
    refine summable_of_sum_range_le (fun n ↦ hp_nonneg (n + 1))
      (c := (θ_bar * p 0 + ∑' n, b n) / (1 - θ_bar)) fun N ↦ ?_
    have hsum_step : ∑ n ∈ range N, p (n + 1) ≤
        θ_bar * (∑ n ∈ range N, p n) + ∑ n ∈ range N, b n := by
      calc ∑ n ∈ range N, p (n + 1)
          ≤ ∑ n ∈ range N, (θ_bar * p n + b n) := sum_le_sum fun n _ ↦ hp_rec n
        _ = θ_bar * (∑ n ∈ range N, p n) + ∑ n ∈ range N, b n := by
          rw [sum_add_distrib, ← mul_sum]
    have hshift : ∑ n ∈ range N, p n ≤ p 0 + ∑ n ∈ range N, p (n + 1) := by
      have h1 := sum_range_succ p N
      have h2 := sum_range_succ' p N
      linarith [hp_nonneg N]
    have hmul_shift : θ_bar * (∑ n ∈ range N, p n) ≤
        θ_bar * p 0 + θ_bar * ∑ n ∈ range N, p (n + 1) := by
      linarith [mul_le_mul_of_nonneg_left hshift hθ_bar_nonneg]
    have hb_le : ∑ n ∈ range N, b n ≤ ∑' n, b n :=
      hb_sum.sum_le_tsum (range N) fun n _ ↦ hb n
    exact (le_div_iff₀ hone_sub_pos).mpr (by linarith)
  exact (summable_nat_add_iff 1).mp hsucc_sum

/-- **Alvarez's inertial convergence lemma**: if nonnegative sequences `a, b, θ : ℕ → ℝ` satisfy
`a (n + 2) ≤ a (n + 1) + θ n * (a (n + 1) - a n) + b n` with `Summable b` and
`∃ θ_bar < 1, ∀ n, θ n ≤ θ_bar`, then `a` converges to a finite nonnegative limit. -/
theorem exists_tendsto_of_inertial_rec {a b θ : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hθ : ∀ n, 0 ≤ θ n)
    (hθ_sup : ∃ θ_bar < 1, ∀ n, θ n ≤ θ_bar)
    (hrec : ∀ n, a (n + 2) ≤ a (n + 1) + θ n * (a (n + 1) - a n) + b n)
    (hb_sum : Summable b) :
    ∃ a_bar ≥ 0, Tendsto a atTop (𝓝 a_bar) := by
  obtain ⟨θ_bar, hθ_lt, hθ_le⟩ := hθ_sup
  let p : ℕ → ℝ := fun n ↦ max (a (n + 1) - a n) 0
  have hp_nonneg : ∀ n, 0 ≤ p n := fun _ ↦ le_max_right _ _
  have hp_sum : Summable p :=
    summable_max_sub_zero_of_inertial_rec hb hθ hθ_le hθ_lt hrec hb_sum
  let w : ℕ → ℝ := fun n ↦ a n - ∑ k ∈ range n, p k
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [w]
    rw [sum_range_succ]
    linarith [le_max_left (a (n + 1) - a n) 0]
  have hw_bdd : BddBelow (range w) := by
    refine ⟨-(∑' k, p k), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [w]
    linarith [ha n, hp_sum.sum_le_tsum (range n) fun k _ ↦ hp_nonneg k]
  have hw_lim : Tendsto w atTop (𝓝 (⨅ n, w n)) := tendsto_atTop_ciInf hw_anti hw_bdd
  have hp_lim : Tendsto (fun n ↦ ∑ k ∈ range n, p k) atTop (𝓝 (∑' k, p k)) :=
    hp_sum.hasSum.tendsto_sum_nat
  have ha_lim : Tendsto a atTop (𝓝 ((⨅ n, w n) + ∑' k, p k)) :=
    (hw_lim.add hp_lim).congr fun n ↦ by simp [w]
  exact ⟨(⨅ n, w n) + ∑' k, p k, ge_of_tendsto' ha_lim ha, ha_lim⟩

end AlvarezInertial

/-! ### Opial's weak convergence lemma -/

section OpialWeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Opial's weak convergence lemma (unique-limit form)**: on a real Hilbert space `H`, if
`C : Set H` is nonempty, `lim_{n → ∞} ‖τ n - ζ‖` exists for every `ζ ∈ C`, and every sequential
weak cluster point of `τ : ℕ → H` belongs to `C`, then `τ` converges weakly to a unique element of
`C`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm {C : Set H} {τ : ℕ → H}
    (hC : C.Nonempty)
    (hlim : ∀ ζ ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖τ n - ζ‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (τ (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃! x_bar : H, x_bar ∈ C ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (τ n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
  obtain ⟨ζ₀, hζ₀⟩ := hC
  obtain ⟨l₀, hl₀⟩ := hlim ζ₀ hζ₀
  have hbdd_norm : IsBounded (range fun n ↦ ‖τ n - ζ₀‖) := isBounded_range_of_tendsto _ hl₀
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd_norm
  have hbdd : IsBounded (range τ) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M + ‖ζ₀‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : ‖τ n - ζ₀‖ ≤ M := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM _ (mem_range_self n)
    linarith [norm_sub_rev (τ n) ζ₀, norm_le_insert (ζ₀) (τ n)]
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range τ)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨x_bar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hx_bar_mem : x_bar ∈ C := hcluster φ₀ hφ₀ x_bar hlim₀
  have hunique_cluster : ∀ {φ ψ : ℕ → ℕ}, StrictMono φ → StrictMono ψ →
      ∀ {z₁ z₂ : H}, z₁ ∈ C → z₂ ∈ C →
      Tendsto (fun k ↦ toWeakSpace ℝ H (τ (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (τ (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂)) →
      z₁ = z₂ := by
    intro φ ψ hφ hψ z₁ z₂ hz₁ hz₂ hlim₁ hlim₂
    obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
    obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
    have hdiff : Tendsto (fun n ↦ ‖τ n - z₁‖ ^ 2 - ‖τ n - z₂‖ ^ 2)
        atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
      (hl₁.pow 2).sub (hl₂.pow 2)
    have hid (w : H) :
        ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
      rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
      have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith
    have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, τ (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
    have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, τ (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
    have hφ_rhs : Tendsto (fun k ↦ ‖τ (φ k) - z₁‖ ^ 2 - ‖τ (φ k) - z₂‖ ^ 2)
        atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
      (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (τ (φ k))).symm
    have hψ_rhs : Tendsto (fun k ↦ ‖τ (ψ k) - z₁‖ ^ 2 - ‖τ (ψ k) - z₂‖ ^ 2)
        atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
      (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (τ (ψ k))).symm
    have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop) hφ_rhs
    have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop) hψ_rhs
    have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ H (τ n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, η, hη, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ τ (ν (σ k))) fun _ ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (η k))) := hνσ.comp hη
    have hz_mem : z ∈ C := hcluster (fun k ↦ ν (σ (η k))) hψ z hlim_z
    have hz_eq : z = x_bar := hunique_cluster hψ hφ₀ hz_mem hx_bar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (η k), hz_eq ▸ hlim_z⟩
  refine ⟨x_bar, ⟨hx_bar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- **Opial's weak convergence lemma**: on a real Hilbert space `H`, if `C : Set H` is nonempty,
`lim_{n → ∞} ‖τ n - ζ‖` exists for every `ζ ∈ C`, and every sequential weak cluster point of `τ`
belongs to `C`, then `τ` converges weakly to an element of `C`. -/
theorem exists_mem_and_tendsto_toWeakSpace_of_tendsto_norm {C : Set H} {τ : ℕ → H}
    (hC : C.Nonempty)
    (hlim : ∀ ζ ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖τ n - ζ‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (τ (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ x_bar ∈ C,
      Tendsto (fun n ↦ toWeakSpace ℝ H (τ n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
  obtain ⟨x_bar, ⟨hx_mem, hx_lim⟩, -⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm hC hlim hcluster
  exact ⟨x_bar, hx_mem, hx_lim⟩

end OpialWeakConvergence

/-! ### Weak-strong closedness of convex subdifferentials -/

section SubdifferentialClosedness

/-- **Weak-strong closedness of the convex subdifferential** (Bauschke–Combettes, Proposition
16.36): for a proper, lower-semicontinuous function `φ : H → EReal` on a real Hilbert space `H`,
if `u n ∈ ∂φ(y n)` for all `n`, `y n → w` strongly, and `u n ⇀ u_lim` weakly, then
`u_lim ∈ ∂φ(w)`. -/
theorem mem_subdifferential_of_tendsto_of_tendsto_toWeakSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_lsc : LowerSemicontinuous φ)
    {y u : ℕ → H} {w u_lim : H}
    (hsub : ∀ n, u n ∈ TauCeti.subdifferential (innerₗ H) φ (y n))
    (hy : Tendsto y atTop (𝓝 w))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u_lim))) :
    u_lim ∈ TauCeti.subdifferential (innerₗ H) φ w := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  have hu_norm : ∀ n, ‖u n‖ ≤ M := fun n ↦ hM _ (mem_range_self n)
  have hM_nonneg : 0 ≤ M := (norm_nonneg (u 0)).trans (hu_norm 0)
  have hinner_lim : ∀ z : H, Tendsto (fun n ↦ ⟪z - y n, u n⟫_ℝ) atTop (𝓝 ⟪z - w, u_lim⟫_ℝ) := by
    intro z
    have hsplit : ∀ n, ⟪z - y n, u n⟫_ℝ = ⟪w - y n, u n⟫_ℝ + ⟪z - w, u n⟫_ℝ := fun n ↦ by
      rw [← inner_add_left, add_comm (w - y n), sub_add_sub_cancel]
    have hterm1 : Tendsto (fun n ↦ ⟪w - y n, u n⟫_ℝ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hwy : Tendsto (fun n ↦ ‖w - y n‖ * M) atTop (𝓝 (‖w - w‖ * M)) :=
        (((tendsto_const_nhds (x := w)).sub hy).norm).mul_const M
      rw [sub_self, norm_zero, zero_mul] at hwy
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hwy
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hu_norm n) (norm_nonneg _))
    have hterm2 : Tendsto (fun n ↦ ⟪z - w, u n⟫_ℝ) atTop (𝓝 ⟪z - w, u_lim⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (innerSL ℝ (z - w))
    simpa [hsplit] using hterm1.add hterm2
  have hw_top : φ w ≠ ⊤ := by
    intro htop
    obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
    set R : ℝ := (φ z₀).toReal + |⟪z₀ - w, u_lim⟫_ℝ| + 2
    have hopen : IsOpen {x : H | (R : EReal) < φ x} := hφ_lsc.isOpen_preimage R
    have hnhds : {x : H | (R : EReal) < φ x} ∈ 𝓝 w :=
      hopen.mem_nhds (by simp [htop, EReal.coe_lt_top])
    have hev₁ : ∀ᶠ n in atTop, (R : EReal) < φ (y n) := hy.eventually hnhds
    have hev₂ : ∀ᶠ n in atTop, ⟪z₀ - w, u_lim⟫_ℝ - 1 < ⟪z₀ - y n, u n⟫_ℝ :=
      (hinner_lim z₀).eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
    have hyn_top : φ (y n) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hsub n)
    have hyn_gt : R < (φ (y n)).toReal := by
      rw [← EReal.coe_toReal hyn_top (hφ.ne_bot (y n)), EReal.coe_lt_coe_iff] at hn₁
      exact hn₁
    have hsub_n := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hsub n) hz₀
    rw [innerₗ_apply_apply] at hsub_n
    have habs : -|⟪z₀ - w, u_lim⟫_ℝ| ≤ ⟪z₀ - w, u_lim⟫_ℝ := neg_abs_le _
    dsimp only [R] at hyn_gt
    linarith
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ.ne_bot hw_top).mpr
    fun z hz ↦ ?_
  rw [innerₗ_apply_apply]
  by_contra! hgt
  set ε : ℝ := ((φ w).toReal + ⟪z - w, u_lim⟫_ℝ - (φ z).toReal) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hlt_w : (((φ w).toReal - ε : ℝ) : EReal) < φ w := by
    rw [← EReal.coe_toReal hw_top (hφ.ne_bot w), EReal.coe_lt_coe_iff]
    rw [EReal.toReal_coe]
    linarith
  have hopen : IsOpen {x : H | (((φ w).toReal - ε : ℝ) : EReal) < φ x} :=
    hφ_lsc.isOpen_preimage ((φ w).toReal - ε)
  have hev₁ : ∀ᶠ n in atTop, (((φ w).toReal - ε : ℝ) : EReal) < φ (y n) :=
    hy.eventually (hopen.mem_nhds hlt_w)
  have hev₂ : ∀ᶠ n in atTop, ⟪z - w, u_lim⟫_ℝ - ε < ⟪z - y n, u n⟫_ℝ :=
    (hinner_lim z).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
  have hyn_top : φ (y n) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hsub n)
  have hyn_gt : (φ w).toReal - ε < (φ (y n)).toReal := by
    rw [← EReal.coe_toReal hyn_top (hφ.ne_bot (y n)), EReal.coe_lt_coe_iff] at hn₁
    exact hn₁
  have hsub_n := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hsub n) hz
  rw [innerₗ_apply_apply] at hsub_n
  dsimp only [ε] at hyn_gt hn₂
  linarith

end SubdifferentialClosedness

/-! ### Inner-product and inertial squared-norm identities -/

section HilbertIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-point inner-product polarization identity on a real inner product space:
`⟪x - z, y - x⟫_ℝ = (1 / 2) * ‖z - y‖ ^ 2 - (1 / 2) * ‖x - z‖ ^ 2 - (1 / 2) * ‖y - x‖ ^ 2`. -/
theorem inner_sub_sub_eq_half_norm_sq (x y z : H) :
    ⟪x - z, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ‖z - y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - z‖ ^ 2 - (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  have hsum : ‖z - y‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [show z - y = -((x - z) + (y - x)) by abel, norm_neg, norm_add_sq_real]
  linarith

/-- Affine combination squared-norm identity on a real inner product space: for every `β : ℝ` and
`x, y : H`,
`‖β • x + (1 - β) • y‖ ^ 2 = β * ‖x‖ ^ 2 + (1 - β) * ‖y‖ ^ 2 - β * (1 - β) * ‖x - y‖ ^ 2`. -/
theorem norm_smul_add_one_sub_smul_sq (β : ℝ) (x y : H) :
    ‖β • x + (1 - β) • y‖ ^ 2 =
      β * ‖x‖ ^ 2 + (1 - β) * ‖y‖ ^ 2 - β * (1 - β) * ‖x - y‖ ^ 2 := by
  have hrew : β • x + (1 - β) • y = y + β • (x - y) := by module
  have hx : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real y (x - y)
  rw [hrew, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination β * hx.symm

/-- Inertial extrapolation squared-norm identity around an anchor `y : H`:
`‖(x₁ + θ • (x₁ - x₀)) - y‖ ^ 2 =`
`(1 + θ) * ‖x₁ - y‖ ^ 2 - θ * ‖x₀ - y‖ ^ 2 + θ * (1 + θ) * ‖x₁ - x₀‖ ^ 2`. -/
theorem norm_inertial_sub_sq_eq (θ : ℝ) (x₀ x₁ y : H) :
    ‖(x₁ + θ • (x₁ - x₀)) - y‖ ^ 2 =
      (1 + θ) * ‖x₁ - y‖ ^ 2 - θ * ‖x₀ - y‖ ^ 2 + θ * (1 + θ) * ‖x₁ - x₀‖ ^ 2 := by
  have hrew : (x₁ + θ • (x₁ - x₀)) - y = (1 + θ) • (x₁ - y) + (1 - (1 + θ)) • (x₀ - y) := by
    module
  rw [hrew, norm_smul_add_one_sub_smul_sq, show (x₁ - y) - (x₀ - y) = x₁ - x₀ by abel]
  ring

end HilbertIdentities

/-! ### Shared inertial descent summability and vanishing extrapolation differences -/

section InertialDescentHelpers

/-- Square-summability `∑' n, ‖x (n + 1) - x n‖ ^ 2 < ∞` for an inertial splitting sequence
`u n = x (n + 1) + θ n • (x (n + 1) - x n)` satisfying a per-step descent inequality
`‖x (n + 2) - y_anchor‖ ^ 2 ≤ ‖u n - y_anchor‖ ^ 2 - a_coeff * ‖z n - y n‖ ^ 2` (`0 < a_coeff`) and
a step bound `‖x (n + 2) - u n‖ ≤ K * ‖z n - y n‖` (`0 ≤ K`) under `0 ≤ θ n ≤ θ_bar < 1` and
`Summable θ`. -/
theorem summable_norm_sub_sq_of_inertial_descent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x u y z : ℕ → H} {θ : ℕ → ℝ} {y_anchor : H} {a_coeff K : ℝ}
    (hu : ∀ n, u n = x (n + 1) + θ n • (x (n + 1) - x n))
    (hθ_nonneg : ∀ n, 0 ≤ θ n)
    (hθ_sup : ∃ θ_bar < 1, ∀ n, θ n ≤ θ_bar)
    (hθ_sum : Summable θ)
    (ha_pos : 0 < a_coeff)
    (hdesc : ∀ n, ‖x (n + 2) - y_anchor‖ ^ 2 ≤ ‖u n - y_anchor‖ ^ 2 - a_coeff * ‖z n - y n‖ ^ 2)
    (hK_nonneg : 0 ≤ K)
    (hstep : ∀ n, ‖x (n + 2) - u n‖ ≤ K * ‖z n - y n‖) :
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) := by
  obtain ⟨θ_bar, hθ_lt, hθ_le⟩ := hθ_sup
  let e : ℕ → ℝ := fun n ↦ ‖x n - y_anchor‖ ^ 2
  let d : ℕ → H := fun n ↦ x (n + 1) - x n
  have he_nonneg : ∀ n, 0 ≤ e n := fun _ ↦ sq_nonneg _
  have hθ_le_one : ∀ n, θ n ≤ 1 := fun n ↦ (hθ_le n).trans hθ_lt.le
  have hu_le : ∀ n, ‖u n - y_anchor‖ ^ 2 ≤ (1 + θ n) * e (n + 1) + 2 * θ n * ‖d n‖ ^ 2 := fun n ↦ by
    have hid := norm_inertial_sub_sq_eq (θ n) (x n) (x (n + 1)) y_anchor
    rw [← hu n] at hid
    have hθ_mul : θ n * (1 + θ n) * ‖d n‖ ^ 2 ≤ 2 * θ n * ‖d n‖ ^ 2 := by
      have h1 : θ n * (1 + θ n) ≤ 2 * θ n := by nlinarith [hθ_nonneg n, hθ_le_one n]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hθe : 0 ≤ θ n * e n := mul_nonneg (hθ_nonneg n) (he_nonneg n)
    dsimp only [e, d] at *
    linarith
  have hd_le_two : ∀ n, ‖d n‖ ^ 2 ≤ 2 * e (n + 1) + 2 * e n := fun n ↦ by
    have hpar : ‖(x (n + 1) - y_anchor) - (x n - y_anchor)‖ ^ 2 +
        ‖(x (n + 1) - y_anchor) + (x n - y_anchor)‖ ^ 2 =
        2 * ‖x (n + 1) - y_anchor‖ ^ 2 + 2 * ‖x n - y_anchor‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real]
      ring
    rw [show (x (n + 1) - y_anchor) - (x n - y_anchor) = d n by dsimp only [d]; abel] at hpar
    dsimp only [e]
    linarith [sq_nonneg ‖(x (n + 1) - y_anchor) + (x n - y_anchor)‖]
  let M : ℕ → ℝ := fun n ↦ max (e (n + 1)) (e n)
  have hM_nonneg : ∀ n, 0 ≤ M n := fun n ↦ (he_nonneg n).trans (le_max_right _ _)
  have hM_rec : ∀ n, M (n + 1) ≤ (1 + 9 * θ n) * M n - 0 + 0 := fun n ↦ by
    rw [sub_zero, add_zero]
    refine max_le ?_ ?_
    · have h1 : e (n + 2) ≤ ‖u n - y_anchor‖ ^ 2 := by
        linarith [hdesc n, mul_nonneg ha_pos.le (sq_nonneg ‖z n - y n‖)]
      have h2 := hu_le n
      have h3 := hd_le_two n
      have he1 : e (n + 1) ≤ M n := le_max_left _ _
      have he0 : e n ≤ M n := le_max_right _ _
      nlinarith [hθ_nonneg n]
    · have he1 : e (n + 1) ≤ M n := le_max_left _ _
      nlinarith [hθ_nonneg n, hM_nonneg n]
  obtain ⟨B, hB⟩ := robbins_siegmund_bddAbove (hM_nonneg 0)
    (fun n ↦ mul_nonneg (by norm_num) (hθ_nonneg n)) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    hM_rec (hθ_sum.mul_left 9) summable_zero
  set C_bound : ℝ := max B 0
  have hC_nonneg : 0 ≤ C_bound := le_max_right _ _
  have hd_bdd : ∀ n, ‖d n‖ ^ 2 ≤ 4 * C_bound := fun n ↦ by
    have hMn : M n ≤ C_bound := (hB (mem_range_self n)).trans (le_max_left _ _)
    linarith [hd_le_two n, (le_max_left (e (n + 1)) (e n)).trans hMn,
      (le_max_right (e (n + 1)) (e n)).trans hMn]
  have hsum_azy : Summable (fun n ↦ a_coeff * ‖z n - y n‖ ^ 2) := by
    refine robbins_siegmund_summable (u := fun n ↦ e (n + 1)) (α := θ)
      (b := fun n ↦ a_coeff * ‖z n - y n‖ ^ 2) (ε := fun n ↦ 8 * C_bound * θ n)
      (fun n ↦ he_nonneg (n + 1)) hθ_nonneg
      (fun n ↦ mul_nonneg ha_pos.le (sq_nonneg _))
      (fun n ↦ mul_nonneg (by positivity) (hθ_nonneg n))
      (fun n ↦ ?_) hθ_sum (hθ_sum.mul_left (8 * C_bound))
    have h1 := hdesc n
    have h2 := hu_le n
    have h3 : 2 * θ n * ‖d n‖ ^ 2 ≤ 8 * C_bound * θ n := by nlinarith [hθ_nonneg n, hd_bdd n]
    dsimp only [e] at *
    linarith
  have hsum_zy : Summable (fun n ↦ ‖z n - y n‖ ^ 2) :=
    (hsum_azy.mul_left a_coeff⁻¹).congr fun n ↦ inv_mul_cancel_left₀ ha_pos.ne' _
  let r : ℕ → H := fun n ↦ d (n + 1) - θ n • d n
  have hr_sum : Summable (fun n ↦ ‖r n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hsum_zy.mul_left (K ^ 2))
    have hr_eq : r n = x (n + 2) - u n := by
      dsimp only [r, d]
      rw [hu n]
      abel
    have hmul := mul_le_mul (hstep n) (hstep n) (norm_nonneg _)
      (mul_nonneg hK_nonneg (norm_nonneg _))
    rw [hr_eq]
    linarith
  set β₀ : ℝ := max θ_bar 0
  have hβ₀_nonneg : 0 ≤ β₀ := le_max_right _ _
  have hβ₀_lt : β₀ < 1 := max_lt hθ_lt zero_lt_one
  set p : ℝ := (1 + β₀) / 2
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have h1p_pos : 0 < 1 - p := by dsimp only [p]; linarith
  set q : ℝ := p⁻¹ * β₀ ^ 2
  have hq_nonneg : 0 ≤ q := mul_nonneg (inv_nonneg.mpr hp_pos.le) (sq_nonneg _)
  have hq_lt : q < 1 := by
    rw [show q = β₀ ^ 2 / p from inv_mul_eq_div p (β₀ ^ 2), div_lt_one hp_pos]
    dsimp only [p]
    nlinarith [mul_pos (sub_pos.mpr hβ₀_lt) (by linarith : 0 < 1 + 2 * β₀)]
  have hd_rec : ∀ n, ‖d (n + 1)‖ ^ 2 ≤ q * ‖d n‖ ^ 2 + (1 - p)⁻¹ * ‖r n‖ ^ 2 := fun n ↦ by
    have hcomb : d (n + 1) = p • (p⁻¹ • (θ n • d n)) + (1 - p) • ((1 - p)⁻¹ • r n) := by
      rw [smul_inv_smul₀ hp_pos.ne', smul_inv_smul₀ h1p_pos.ne']
      dsimp only [r]
      abel
    have hid := norm_smul_add_one_sub_smul_sq p (p⁻¹ • (θ n • d n)) ((1 - p)⁻¹ • r n)
    rw [← hcomb] at hid
    have hterm1 : p * ‖p⁻¹ • (θ n • d n)‖ ^ 2 = p⁻¹ * (θ n) ^ 2 * ‖d n‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
        Real.norm_of_nonneg (hθ_nonneg n), mul_pow, mul_pow]
      field_simp [hp_pos.ne']
    have hterm2 : (1 - p) * ‖(1 - p)⁻¹ • r n‖ ^ 2 = (1 - p)⁻¹ * ‖r n‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1p_pos.le), mul_pow]
      field_simp [h1p_pos.ne']
    have hθ_sq : (θ n) ^ 2 ≤ β₀ ^ 2 :=
      pow_le_pow_left₀ (hθ_nonneg n) ((hθ_le n).trans (le_max_left _ _)) 2
    have hq_step : p⁻¹ * (θ n) ^ 2 * ‖d n‖ ^ 2 ≤ q * ‖d n‖ ^ 2 := by
      dsimp only [q]
      gcongr
    have hdrop : 0 ≤ p * (1 - p) * ‖p⁻¹ • (θ n • d n) - (1 - p)⁻¹ • r n‖ ^ 2 :=
      mul_nonneg (mul_nonneg hp_pos.le h1p_pos.le) (sq_nonneg _)
    linarith
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hd_succ_sum : Summable (fun n ↦ ‖d (n + 1)‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := (q * ‖d 0‖ ^ 2 + (1 - p)⁻¹ * ∑' n, ‖r n‖ ^ 2) / (1 - q)) fun N ↦ ?_
    have hsum_step : ∑ n ∈ range N, ‖d (n + 1)‖ ^ 2 ≤
        q * (∑ n ∈ range N, ‖d n‖ ^ 2) + (1 - p)⁻¹ * ∑ n ∈ range N, ‖r n‖ ^ 2 := by
      calc ∑ n ∈ range N, ‖d (n + 1)‖ ^ 2
          ≤ ∑ n ∈ range N, (q * ‖d n‖ ^ 2 + (1 - p)⁻¹ * ‖r n‖ ^ 2) :=
            sum_le_sum fun n _ ↦ hd_rec n
        _ = q * (∑ n ∈ range N, ‖d n‖ ^ 2) + (1 - p)⁻¹ * ∑ n ∈ range N, ‖r n‖ ^ 2 := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hshift : ∑ n ∈ range N, ‖d n‖ ^ 2 ≤ ‖d 0‖ ^ 2 + ∑ n ∈ range N, ‖d (n + 1)‖ ^ 2 := by
      have h1 := sum_range_succ (fun k ↦ ‖d k‖ ^ 2) N
      have h2 := sum_range_succ' (fun k ↦ ‖d k‖ ^ 2) N
      linarith [sq_nonneg ‖d N‖]
    have hmul_shift : q * (∑ n ∈ range N, ‖d n‖ ^ 2) ≤
        q * ‖d 0‖ ^ 2 + q * ∑ n ∈ range N, ‖d (n + 1)‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hshift hq_nonneg]
    have hr_le : (1 - p)⁻¹ * ∑ n ∈ range N, ‖r n‖ ^ 2 ≤ (1 - p)⁻¹ * ∑' n, ‖r n‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hr_sum.sum_le_tsum (range N) fun _ _ ↦ sq_nonneg _)
        (inv_nonneg.mpr h1p_pos.le)
    exact (le_div_iff₀ h1q_pos).mpr (by linarith)
  exact (summable_nat_add_iff 1).mp hd_succ_sum

/-- For an inertial sequence `u n = x (n + 1) + θ n • (x (n + 1) - x n)` in a real normed space with
`0 ≤ θ n ≤ 1`, vanishing step norms `‖x (n + 1) - x n‖ → 0` imply `u n - x n → 0`. -/
theorem tendsto_sub_zero_of_inertial {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x u : ℕ → H} {θ : ℕ → ℝ}
    (hu : ∀ n, u n = x (n + 1) + θ n • (x (n + 1) - x n))
    (hθ : ∀ n, 0 ≤ θ n ∧ θ n ≤ 1)
    (hd : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ u n - x n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2d : Tendsto (fun n ↦ 2 * ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    simpa using hd.const_mul 2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h2d
  have hsub : u n - x n = (1 + θ n) • (x (n + 1) - x n) := by
    rw [hu n]
    module
  have h1θ_nonneg : 0 ≤ 1 + θ n := by linarith [(hθ n).1]
  have h1θ_le : 1 + θ n ≤ 2 := by linarith [(hθ n).2]
  rw [hsub, norm_smul, Real.norm_of_nonneg h1θ_nonneg]
  exact mul_le_mul_of_nonneg_right h1θ_le (norm_nonneg _)

end InertialDescentHelpers

end Papers.arxiv_2610_11440
