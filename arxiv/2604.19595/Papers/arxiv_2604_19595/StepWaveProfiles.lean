module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19595.Generalities

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Order.Bounds.Image
import TauCeti.Analysis.Calculus.Deriv.CountableLevels

/-!
# Piecewise-Constant Shock Traveling Waves ($\varphi' = 0$ Almost Everywhere)

Characterization of shock traveling-wave solutions with $\varphi' = 0$ almost everywhere on an open
interval $I$ as stationary ($c = 0$) finite-step profiles whose jump values share a common value of
$P$ and are zeros of $g$, in Lean with standard axioms.

## Main declarations

- `stepWaveProfile`: left-continuous piecewise-constant step profile on a finite partition
  $a_0 < a_1 < \dots < a_m$ with $a_0, a_m \in [-\infty, +\infty]$.
- `isShockTravelingWave_and_ae_deriv_eq_zero_iff`: full iff characterization of shock
  traveling-wave solutions on $I$ with $\varphi'(\xi) = 0$ a.e. under `(R)`.
- `isShockWavefront10_and_ae_deriv_eq_zero_iff`: specialization to global shock wavefronts
  connecting $1$ at $-\infty$ to $0$ at $+\infty$.

## Source correspondence

- `\label{p:tratti}`, `\label{e:step}`: `stepWaveProfile`,
  `isShockTravelingWave_and_ae_deriv_eq_zero_iff`,
  `isShockWavefront10_and_ae_deriv_eq_zero_iff`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

/-- Step profile on $(a_0, a_m)$ with jump nodes $a_1 < \dots < a_{m-1}$ (represented by a
sequence `a : Fin (m + 1) → EReal` with `a 0 < ... < a m`) and plateau values `γ : Fin m → ℝ`:
on each left-open right-closed cell $(a_{k-1}, a_k] \cap I$, `stepWaveProfile` equals `γ k`. -/
noncomputable def stepWaveProfile {m : ℕ} (a : Fin (m + 1) → EReal) (γ : Fin m → ℝ) (ξ : ℝ) :
    ℝ :=
  if h : ∃ k : Fin m, a k.castSucc < (ξ : EReal) ∧ (ξ : EReal) ≤ a k.succ then
    γ h.choose
  else
    0

theorem stepWaveProfile_def {m : ℕ} (a : Fin (m + 1) → EReal) (γ : Fin m → ℝ) :
    stepWaveProfile a γ = fun ξ : ℝ ↦
      if h : ∃ k : Fin m, a k.castSucc < (ξ : EReal) ∧ (ξ : EReal) ≤ a k.succ then
        γ h.choose
      else 0 := rfl

lemma stepWaveProfile_eq_of_mem_Ioc {m : ℕ} {a : Fin (m + 1) → EReal}
    (ha : StrictMono a) (γ : Fin m → ℝ) {k : Fin m} {ξ : ℝ}
    (hlo : a k.castSucc < (ξ : EReal)) (hhi : (ξ : EReal) ≤ a k.succ) :
    stepWaveProfile a γ ξ = γ k := by
  classical
  have hex : ∃ j : Fin m, a j.castSucc < (ξ : EReal) ∧ (ξ : EReal) ≤ a j.succ :=
    ⟨k, hlo, hhi⟩
  change (if h : ∃ k : Fin m, a k.castSucc < (ξ : EReal) ∧ (ξ : EReal) ≤ a k.succ then
    γ h.choose else 0) = γ k
  rw [dite_eq_iff]
  refine Or.inl ⟨hex, ?_⟩
  congr 1
  obtain ⟨h1, h2⟩ := hex.choose_spec
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : hex.choose.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact (lt_of_le_of_lt (h2.trans (ha.monotone hle)) hlo).false
  · have hle : k.succ ≤ hex.choose.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    exact (lt_of_le_of_lt (hhi.trans (ha.monotone hle)) h1).false

lemma stepWaveProfile_eq_of_mem_Ioo {m : ℕ} {a : Fin (m + 1) → EReal}
    (ha : StrictMono a) (γ : Fin m → ℝ) {k : Fin m} {ξ : ℝ}
    (hlo : a k.castSucc < (ξ : EReal)) (hhi : (ξ : EReal) < a k.succ) :
    stepWaveProfile a γ ξ = γ k :=
  stepWaveProfile_eq_of_mem_Ioc ha γ hlo hhi.le

/-- An open interval in $\mathbb{R}$ coincides with $\{x \in \mathbb{R} : a_0 < x < a_m\}$ for
endpoints $a_0 < a_m$ in $\overline{\mathbb{R}}$. -/
private lemma exists_endpoints_eq_Ioo_ereal {I : Set ℝ} (hI : IsOpenInterval I) :
    ∃ a₀ aₘ : EReal, a₀ < aₘ ∧ I = {x : ℝ | a₀ < (x : EReal) ∧ (x : EReal) < aₘ} := by
  by_cases hbelow : BddBelow I <;> by_cases habove : BddAbove I
  · obtain ⟨ξ₀, hξ₀⟩ := hI.nonempty
    set α := sInf I
    set β := sSup I
    have hα_lt : α < ξ₀ := by
      obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ₀
      exact (csInf_le hbelow (hsub ⟨le_rfl, by linarith⟩)).trans_lt (by linarith)
    have hlt_β : ξ₀ < β := by
      obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ₀
      exact lt_of_lt_of_le (by linarith) (le_csSup habove (hsub ⟨by linarith, le_rfl⟩))
    refine ⟨(α : EReal), (β : EReal), EReal.coe_lt_coe_iff.mpr (hα_lt.trans hlt_β), ?_⟩
    ext ξ; simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff]
    refine ⟨fun hξ ↦ ?_, fun hξ ↦ ?_⟩
    · obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ
      exact ⟨(csInf_le hbelow (hsub ⟨le_rfl, by linarith⟩)).trans_lt (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup habove (hsub ⟨by linarith, le_rfl⟩))⟩
    · obtain ⟨x, hxI, hx_lt⟩ := exists_lt_of_csInf_lt hI.nonempty hξ.1
      obtain ⟨y, hyI, hy_gt⟩ := exists_lt_of_lt_csSup hI.nonempty hξ.2
      exact hI.ordConnected.out hxI hyI ⟨hx_lt.le, hy_gt.le⟩
  · obtain ⟨ξ₀, hξ₀⟩ := hI.nonempty
    set α := sInf I
    have hα_lt : α < ξ₀ := by
      obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ₀
      exact (csInf_le hbelow (hsub ⟨le_rfl, by linarith⟩)).trans_lt (by linarith)
    refine ⟨(α : EReal), ⊤, EReal.coe_lt_top α, ?_⟩
    ext ξ; simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true]
    refine ⟨fun hξ ↦ ?_, fun hξ ↦ ?_⟩
    · obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ
      exact (csInf_le hbelow (hsub ⟨le_rfl, by linarith⟩)).trans_lt (by linarith)
    · obtain ⟨x, hxI, hx_lt⟩ := exists_lt_of_csInf_lt hI.nonempty hξ
      have hnot : ¬ (∀ y ∈ I, y ≤ ξ) := fun h ↦ habove ⟨ξ, h⟩
      push Not at hnot
      obtain ⟨y, hyI, hy_gt⟩ := hnot
      exact hI.ordConnected.out hxI hyI ⟨hx_lt.le, hy_gt.le⟩
  · obtain ⟨ξ₀, hξ₀⟩ := hI.nonempty
    set β := sSup I
    have hlt_β : ξ₀ < β := by
      obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ₀
      exact lt_of_lt_of_le (by linarith) (le_csSup habove (hsub ⟨by linarith, le_rfl⟩))
    refine ⟨⊥, (β : EReal), EReal.bot_lt_coe β, ?_⟩
    ext ξ; simp only [mem_ofPred_eq, EReal.bot_lt_coe, true_and, EReal.coe_lt_coe_iff]
    refine ⟨fun hξ ↦ ?_, fun hξ ↦ ?_⟩
    · obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen hI.isOpen hξ
      exact lt_of_lt_of_le (by linarith) (le_csSup habove (hsub ⟨by linarith, le_rfl⟩))
    · obtain ⟨y, hyI, hy_gt⟩ := exists_lt_of_lt_csSup hI.nonempty hξ
      have hnot : ¬ (∀ x ∈ I, ξ ≤ x) := fun h ↦ hbelow ⟨ξ, h⟩
      push Not at hnot
      obtain ⟨x, hxI, hx_lt⟩ := hnot
      exact hI.ordConnected.out hxI hyI ⟨hx_lt.le, hy_gt.le⟩
  · refine ⟨⊥, ⊤, bot_lt_top, ?_⟩
    ext ξ; simp only [mem_ofPred_eq, EReal.bot_lt_coe, EReal.coe_lt_top, and_self, iff_true]
    have h1 : ¬ (∀ x ∈ I, ξ ≤ x) := fun h ↦ hbelow ⟨ξ, h⟩
    have h2 : ¬ (∀ y ∈ I, y ≤ ξ) := fun h ↦ habove ⟨ξ, h⟩
    push Not at h1 h2
    obtain ⟨x, hxI, hx_lt⟩ := h1
    obtain ⟨y, hyI, hy_gt⟩ := h2
    exact hI.ordConnected.out hxI hyI ⟨hx_lt.le, hy_gt.le⟩

/-- Every $x \in (a_0, a_m)$ belongs to a unique cell $(a_k, a_{k+1}]$. -/
private lemma exists_unique_cell_of_mem_Ioo_ereal {m : ℕ} {a : Fin (m + 1) → EReal}
    (ha : StrictMono a) {ξ : ℝ} (hlo : a 0 < (ξ : EReal)) (hhi : (ξ : EReal) < a (Fin.last m)) :
    ∃ k : Fin m, a k.castSucc < (ξ : EReal) ∧ (ξ : EReal) ≤ a k.succ := by
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    subst hm_eq; exact (hlo.trans hhi).false
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ a k.castSucc < (ξ : EReal)
  have h0S : (⟨0, hm_pos⟩ : Fin m) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
  obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image id ⟨⟨0, hm_pos⟩, h0S⟩
  have hk_lt := (Finset.mem_filter.mp hkS).2
  refine ⟨k, hk_lt, ?_⟩
  by_cases hlast : k.1 + 1 = m
  · have hsucc : k.succ = Fin.last m := Fin.ext hlast
    exact (hsucc ▸ hhi.le)
  · have hk1_lt : k.1 + 1 < m := by omega
    let k' : Fin m := ⟨k.1 + 1, hk1_lt⟩
    by_contra hnot
    have hk'S : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hnot⟩
    have hle := hkmax k' hk'S
    change (k.1 + 1 : ℕ) ≤ k.1 at hle
    omega

/-- Interior points $a_1, \dots, a_{m-1}$ of a strictly increasing partition in `EReal` are
finite real numbers. -/
private lemma real_of_strictMono_interior {m : ℕ} {a : Fin (m + 1) → EReal} (ha : StrictMono a)
    {j : Fin (m + 1)} (hj0 : j ≠ 0) (hjm : j ≠ Fin.last m) :
    ∃ r : ℝ, a j = (r : EReal) := by
  have hbot : ⊥ < a j := (bot_le : ⊥ ≤ a 0).trans_lt (ha (Fin.pos_iff_ne_zero.mpr hj0))
  have htop : a j < ⊤ := (ha (Fin.lt_last_iff_ne_last.mpr hjm)).trans_le le_top
  exact ⟨(a j).toReal, (EReal.coe_toReal htop.ne hbot.ne').symm⟩

/-- On each open cell $(a_k, a_{k+1})$, `stepWaveProfile a γ` is constant `γ k`. -/
private lemma stepWaveProfile_eventuallyEq_const {m : ℕ} {a : Fin (m + 1) → EReal}
    (ha : StrictMono a) (γ : Fin m → ℝ) (k : Fin m) {ξ : ℝ}
    (hlo : a k.castSucc < (ξ : EReal)) (hhi : (ξ : EReal) < a k.succ) :
    stepWaveProfile a γ =ᶠ[𝓝 ξ] fun _ ↦ γ k := by
  have hopen : IsOpen {x : ℝ | a k.castSucc < (x : EReal) ∧ (x : EReal) < a k.succ} :=
    (isOpen_Ioi.preimage continuous_coe_real_ereal).inter
      (isOpen_Iio.preimage continuous_coe_real_ereal)
  filter_upwards [hopen.mem_nhds ⟨hlo, hhi⟩] with x hx
  exact stepWaveProfile_eq_of_mem_Ioo ha γ hx.1 hx.2

/-- Left continuity of `stepWaveProfile a γ` at every point of $(a_0, a_m)$. -/
private lemma stepWaveProfile_tendsto_nhdsLT {m : ℕ} {a : Fin (m + 1) → EReal}
    (ha : StrictMono a) (γ : Fin m → ℝ) {ξ : ℝ}
    (hlo : a 0 < (ξ : EReal)) (hhi : (ξ : EReal) < a (Fin.last m)) :
    Tendsto (stepWaveProfile a γ) (𝓝[<] ξ) (𝓝 (stepWaveProfile a γ ξ)) := by
  obtain ⟨k, hklo, hkhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha hlo hhi
  rw [stepWaveProfile_eq_of_mem_Ioc ha γ hklo hkhi]
  have hopen_lt : IsOpen {x : ℝ | a k.castSucc < (x : EReal)} :=
    isOpen_Ioi.preimage continuous_coe_real_ereal
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hopen_lt.mem_nhds hklo), self_mem_nhdsWithin] with x hx hlt
  have hxhi : (x : EReal) ≤ a k.succ := (EReal.coe_lt_coe_iff.mpr hlt).le.trans hkhi
  exact (stepWaveProfile_eq_of_mem_Ioc ha γ hx hxhi).symm

/-- Right limit of `stepWaveProfile a γ` at interior node $a_k$ ($1 \le k \le m - 1$) equals
`γ k`. -/
private lemma stepWaveProfile_tendsto_nhdsGT_node {m : ℕ} {a : Fin (m + 1) → EReal}
    (ha : StrictMono a) (γ : Fin m → ℝ) {k : Fin m} {r : ℝ} (hr : a k.castSucc = (r : EReal)) :
    Tendsto (stepWaveProfile a γ) (𝓝[>] r) (𝓝 (γ k)) := by
  have hopen_hi : IsOpen {x : ℝ | (x : EReal) < a k.succ} :=
    isOpen_Iio.preimage continuous_coe_real_ereal
  have hr_lt : (r : EReal) < a k.succ := hr ▸ ha (Fin.castSucc_lt_succ (i := k))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hopen_hi.mem_nhds hr_lt), self_mem_nhdsWithin] with x hx hgt
  have hxlo : a k.castSucc < (x : EReal) := hr ▸ EReal.coe_lt_coe_iff.mpr hgt
  exact (stepWaveProfile_eq_of_mem_Ioo ha γ hxlo hx).symm

/-- Jump points of `stepWaveProfile a γ` on $(a_0, a_m)$ when adjacent plateau values differ. -/
private lemma jumpPoints_stepWaveProfile {m : ℕ} {a : Fin (m + 1) → EReal}
    (ha : StrictMono a) (γ : Fin m → ℝ) (hdiff : ∀ k : ℕ, (hk : k + 1 < m) →
      γ ⟨k, by omega⟩ ≠ γ ⟨k + 1, hk⟩) :
    jumpPoints {x : ℝ | a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last m)}
      (stepWaveProfile a γ) =
      {x : ℝ | ∃ k : ℕ, ∃ hk : k + 1 < m, (x : EReal) = a ⟨k + 1, by omega⟩} := by
  ext ξ; simp only [mem_jumpPoints_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hj⟩
    obtain ⟨k, hklo, hkhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha hlo hhi
    by_cases heq : (ξ : EReal) = a k.succ
    · have hk1 : k.1 + 1 < m := by
        by_contra hge
        have hlast : k.succ = Fin.last m := Fin.ext (by
          have hklt := k.isLt
          change k.1 + 1 = m; omega)
        exact hhi.ne (heq.trans (congrArg a hlast))
      refine ⟨k.1, hk1, heq⟩
    · exfalso
      have hkhi' : (ξ : EReal) < a k.succ := lt_of_le_of_ne hkhi heq
      have hconst := stepWaveProfile_eventuallyEq_const ha γ k hklo hkhi'
      have hc : ContinuousAt (stepWaveProfile a γ) ξ :=
        continuousAt_const.congr (hconst.mono fun _ h ↦ h.symm)
      obtain ⟨l, r, hne, hl, hr⟩ := hj
      exact hne ((tendsto_nhds_unique hl (hc.tendsto.mono_left nhdsWithin_le_nhds)).trans
        (tendsto_nhds_unique hr (hc.tendsto.mono_left nhdsWithin_le_nhds)).symm)
  · rintro ⟨k, hk, hξ_eq⟩
    have hξ_I : a 0 < (ξ : EReal) ∧ (ξ : EReal) < a (Fin.last m) :=
      ⟨(ha (Fin.mk_lt_mk.mpr (Nat.succ_pos k) : (0 : Fin (m + 1)) < ⟨k + 1, by omega⟩)).trans_eq
        hξ_eq.symm, hξ_eq.symm ▸ ha (Fin.mk_lt_mk.mpr (by omega) :
          (⟨k + 1, by omega⟩ : Fin (m + 1)) < Fin.last m)⟩
    refine ⟨hξ_I, γ ⟨k, by omega⟩, γ ⟨k + 1, hk⟩, hdiff k hk, ?_, ?_⟩
    · have hklo : a (⟨k, by omega⟩ : Fin m).castSucc < (ξ : EReal) :=
        hξ_eq ▸ ha (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hkhi : (ξ : EReal) ≤ a (⟨k, by omega⟩ : Fin m).succ := hξ_eq.le
      have ht := stepWaveProfile_tendsto_nhdsLT ha γ hξ_I.1 hξ_I.2
      rwa [stepWaveProfile_eq_of_mem_Ioc ha γ hklo hkhi] at ht
    · exact stepWaveProfile_tendsto_nhdsGT_node ha γ (k := ⟨k + 1, hk⟩) hξ_eq.symm

/-- Backward direction of Proposition 3.2: a step profile satisfying the common-value and
reaction-zero conditions with $c = 0$ is a shock traveling wave with $\varphi' = 0$ a.e. -/
private theorem isShockTravelingWave_and_ae_deriv_eq_zero_of_step {P g : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} {φ : ℝ → ℝ} {m : ℕ} (hI : IsOpenInterval I) (hm : 1 < m)
    {a : Fin (m + 1) → EReal} (ha : StrictMono a)
    (hI_eq : I = {x : ℝ | a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last m)})
    {γ : Fin m → ℝ} (hγ_rng : ∀ k : Fin m, γ k ∈ Icc (0 : ℝ) 1)
    (hγ_ne : ∀ k : ℕ, (hk : k + 1 < m) → γ ⟨k, by omega⟩ ≠ γ ⟨k + 1, hk⟩)
    (hγ_g : ∀ k : Fin m, g (γ k) = 0)
    (hγ_P : ∀ k : Fin m, P (γ k) = P (γ ⟨0, Nat.zero_lt_of_lt hm⟩))
    (hc : c = 0) (hφ_eq : ∀ ξ ∈ I, φ ξ = stepWaveProfile a γ ξ) :
    IsShockTravelingWave P g I c φ ∧ ∀ᵐ ξ ∂volume.restrict I, deriv φ ξ = 0 := by
  set φ₀ := stepWaveProfile a γ
  have hev_I : ∀ x ∈ I, φ =ᶠ[𝓝 x] φ₀ := fun x hx ↦ by
    filter_upwards [hI.isOpen.mem_nhds hx] with y hy using hφ_eq y hy
  have hjp_eq : jumpPoints I φ = jumpPoints I φ₀ := by
    ext x; simp only [mem_jumpPoints_iff]
    refine ⟨fun ⟨hx, hj⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hj⟩ ↦ ⟨hx, ?_⟩⟩
    · rcases hj with ⟨l, r, hne, hl, hr⟩
      exact ⟨l, r, hne, hl.congr' ((hev_I x hx).filter_mono nhdsWithin_le_nhds),
        hr.congr' ((hev_I x hx).filter_mono nhdsWithin_le_nhds)⟩
    · rcases hj with ⟨l, r, hne, hl, hr⟩
      exact ⟨l, r, hne, hl.congr' ((hev_I x hx).symm.filter_mono nhdsWithin_le_nhds),
        hr.congr' ((hev_I x hx).symm.filter_mono nhdsWithin_le_nhds)⟩
  have hjumps₀ : jumpPoints I φ₀ =
      {x : ℝ | ∃ k : ℕ, ∃ hk : k + 1 < m, (x : EReal) = a ⟨k + 1, by omega⟩} := by
    rw [hI_eq]; exact jumpPoints_stepWaveProfile ha γ hγ_ne
  have hjumps : jumpPoints I φ =
      {x : ℝ | ∃ k : ℕ, ∃ hk : k + 1 < m, (x : EReal) = a ⟨k + 1, by omega⟩} :=
    hjp_eq.trans hjumps₀
  have hfin : (jumpPoints I φ).Finite := by
    rw [hjumps]
    have hsub : {x : ℝ | ∃ k : ℕ, ∃ hk : k + 1 < m, (x : EReal) = a ⟨k + 1, by omega⟩} ⊆
        (fun j : Fin (m + 1) ↦ (a j).toReal) '' univ := by
      rintro x ⟨k, hk, hx⟩
      refine ⟨⟨k + 1, by omega⟩, mem_univ _, ?_⟩
      change (a ⟨k + 1, by omega⟩).toReal = x
      rw [← hx, EReal.toReal_coe]
    exact (Set.finite_univ.image _).subset hsub
  have hrng : ∀ ξ ∈ I, φ ξ ∈ Icc (0 : ℝ) 1 := fun ξ hξ ↦ by
    rw [hφ_eq ξ hξ]; rw [hI_eq] at hξ
    obtain ⟨k, hlo, hhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha hξ.1 hξ.2
    dsimp only [φ₀]
    rw [stepWaveProfile_eq_of_mem_Ioc ha γ hlo hhi]; exact hγ_rng k
  have hcont : ∀ ξ ∈ contLocus I φ, ContinuousAt φ ξ := by
    intro ξ hξ
    have hξ' := mem_contLocus_iff.mp hξ
    have hξ_I : ξ ∈ {x : ℝ | a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last m)} := hI_eq ▸ hξ'.1
    obtain ⟨k, hlo, hhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha hξ_I.1 hξ_I.2
    have hlt : (ξ : EReal) < a k.succ := by
      by_contra hge
      have heq : (ξ : EReal) = a k.succ := le_antisymm hhi (not_lt.mp hge)
      have hk1 : k.1 + 1 < m := by
        by_contra hnot
        have hlast : k.succ = Fin.last m := Fin.ext (by
          have hklt := k.isLt
          change k.1 + 1 = m; omega)
        exact hξ_I.2.ne (heq.trans (congrArg a hlast))
      have hξ_jp : ξ ∈ jumpPoints I φ := by
        rw [hjumps]
        exact ⟨k.1, hk1, heq⟩
      exact hξ'.2 (mem_jumpPoints_iff.mp hξ_jp).2
    have hev_c : φ =ᶠ[𝓝 ξ] fun _ ↦ γ k :=
      (hev_I ξ hξ'.1).trans (stepWaveProfile_eventuallyEq_const ha γ k hlo hlt)
    exact continuousAt_const.congr (hev_c.mono fun _ h ↦ h.symm)
  have hleft : ∀ ξ ∈ I, Tendsto φ (𝓝[<] ξ) (𝓝 (φ ξ)) := fun ξ hξ ↦ by
    rw [hφ_eq ξ hξ]
    have ht := stepWaveProfile_tendsto_nhdsLT ha γ (hI_eq ▸ hξ).1 (hI_eq ▸ hξ).2
    exact ht.congr' ((hev_I ξ hξ).symm.filter_mono nhdsWithin_le_nhds)
  have hprof : IsWaveProfile I φ := ⟨hrng, hfin, hcont, hleft⟩
  have hPφ_const : ∀ ξ ∈ I, P (φ ξ) = P (γ ⟨0, Nat.zero_lt_of_lt hm⟩) := fun ξ hξ ↦ by
    rw [hφ_eq ξ hξ]; rw [hI_eq] at hξ
    obtain ⟨k, hlo, hhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha hξ.1 hξ.2
    dsimp only [φ₀]
    rw [stepWaveProfile_eq_of_mem_Ioc ha γ hlo hhi]; exact hγ_P k
  have hgφ_zero : ∀ ξ ∈ I, g (φ ξ) = 0 := fun ξ hξ ↦ by
    rw [hφ_eq ξ hξ]; rw [hI_eq] at hξ
    obtain ⟨k, hlo, hhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha hξ.1 hξ.2
    dsimp only [φ₀]
    rw [stepWaveProfile_eq_of_mem_Ioc ha γ hlo hhi]; exact hγ_g k
  have htw : IsTravelingWave P g I c φ := by
    refine ⟨hI, hprof, fun ψ hψd hψc hψI ↦ ?_⟩
    rw [hc, zero_mul]
    have hL : ∫ ξ, P (φ ξ) * iteratedDeriv 2 ψ ξ =
        P (γ ⟨0, Nat.zero_lt_of_lt hm⟩) * ∫ ξ, iteratedDeriv 2 ψ ξ := by
      have heq : (fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ) =
          fun ξ ↦ P (γ ⟨0, Nat.zero_lt_of_lt hm⟩) * iteratedDeriv 2 ψ ξ := by
        ext ξ
        by_cases hξ : ξ ∈ tsupport ψ
        · rw [hPφ_const ξ (hψI hξ)]
        · rw [iteratedDeriv_succ, iteratedDeriv_one,
            deriv_of_notMem_tsupport (fun hm' ↦ hξ (tsupport_deriv_subset hm')), mul_zero, mul_zero]
      rw [heq, integral_const_mul]
    have hint_d2 : ∫ ξ : ℝ, iteratedDeriv 2 ψ ξ = 0 := by
      have heq : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
        ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]
      obtain ⟨R, hR⟩ := hψc.isBounded.subset_ball (0 : ℝ)
      set M := max R 0 + 1
      have hM_out : ∀ x, x ∉ Ioo (-M) M → x ∉ tsupport (deriv ψ) := fun x hx hmem ↦ by
        have hx' := abs_lt.mp (mem_ball_zero_iff.mp (hR (tsupport_deriv_subset hmem)))
        have hRM : R < M := (le_max_left R 0).trans_lt (lt_add_one (max R 0))
        exact hx ⟨by linarith, by linarith⟩
      have heq_int : ∫ x : ℝ, deriv (deriv ψ) x = ∫ x in Ioc (-M) M, deriv (deriv ψ) x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-M) M) fun x hx ↦
          deriv_of_notMem_tsupport (hM_out x fun hIoo ↦ hx ⟨hIoo.1, hIoo.2.le⟩)).symm
      have hdψ_cd : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψd).2
      rw [heq_int, ← intervalIntegral.integral_of_le (by linarith [le_max_right R 0]),
        intervalIntegral.integral_deriv_eq_sub
          (fun x _ ↦ hdψ_cd.differentiable (by simp) x)
          ((hdψ_cd.continuous_deriv (by simp)).intervalIntegrable (-M) M),
        image_eq_zero_of_notMem_tsupport (hM_out M (by simp)),
        image_eq_zero_of_notMem_tsupport (hM_out (-M) (by simp)), sub_self]
    have hR_int : ∫ ξ, g (φ ξ) * ψ ξ = 0 := by
      have heq : (fun ξ ↦ g (φ ξ) * ψ ξ) = fun _ ↦ 0 := by
        ext ξ
        by_cases hξ : ξ ∈ tsupport ψ
        · rw [hgφ_zero ξ (hψI hξ), zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport hξ, mul_zero]
      rw [heq, integral_zero]
    rw [hL, hint_d2, mul_zero, hR_int, sub_self]
  have hjne : (jumpPoints I φ).Nonempty := by
    obtain ⟨r, hr⟩ := real_of_strictMono_interior ha (j := ⟨1, by omega⟩)
      (by intro h; have := congrArg Fin.val h; simp at this)
      (by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)
    refine ⟨r, ?_⟩
    rw [hjumps]
    exact ⟨0, hm, hr.symm⟩
  have hshock : IsShockTravelingWave P g I c φ :=
    isShockTravelingWave_iff_nonempty_jumpPoints.mpr ⟨htw, hjne⟩
  have hae_deriv : ∀ᵐ ξ ∂volume.restrict I, deriv φ ξ = 0 := by
    rw [ae_restrict_iff' hI.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (hfin.countable.measure_zero volume)] with ξ hnot hξI
    have hξ_I : ξ ∈ {x : ℝ | a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last m)} := hI_eq ▸ hξI
    obtain ⟨k, hlo, hhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha hξ_I.1 hξ_I.2
    have hlt : (ξ : EReal) < a k.succ := by
      by_contra hge
      have heq : (ξ : EReal) = a k.succ := le_antisymm hhi (not_lt.mp hge)
      have hk1 : k.1 + 1 < m := by
        by_contra hnot'
        have hlast : k.succ = Fin.last m := Fin.ext (by
          have hklt := k.isLt
          change k.1 + 1 = m; omega)
        exact hξ_I.2.ne (heq.trans (congrArg a hlast))
      exact hnot (hjumps ▸ ⟨k.1, hk1, heq⟩)
    have hev_c : φ =ᶠ[𝓝 ξ] fun _ ↦ γ k :=
      (hev_I ξ hξI).trans (stepWaveProfile_eventuallyEq_const ha γ k hlo hlt)
    exact ((hasDerivAt_const ξ (γ k)).congr_of_eventuallyEq hev_c).deriv
  exact ⟨hshock, hae_deriv⟩

/-- Under `(R)`, if `P ∘ φ` is constant on `(u, v) ⊆ contLocus I φ` and `φ` is continuous on
`(u, v)`, then `φ` is constant on `(u, v)`. -/
private lemma eqOn_const_of_potential_eq_const {P g : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hR : IsConditionR P g) (hprof : IsWaveProfile I φ) {u v : ℝ} (huv : u < v)
    (hsub : Ioo u v ⊆ contLocus I φ) (hP_const : ∀ ξ ∈ Ioo u v, P (φ ξ) = P (φ ((u + v) / 2))) :
    ∃ γ₀ ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Ioo u v, φ ξ = γ₀ := by
  have hφ_cont : ContinuousOn φ (Ioo u v) := hprof.continuousOn_contLocus.mono hsub
  have hm_mem : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  refine ⟨φ ((u + v) / 2), hprof.1 _ (mem_contLocus_iff.mp (hsub hm_mem)).1, fun ξ hξ ↦ ?_⟩
  by_contra hne
  have him_pre : IsPreconnected (φ '' Ioo u v) := isPreconnected_Ioo.image φ hφ_cont
  set σ₁ := min (φ ξ) (φ ((u + v) / 2))
  set σ₂ := max (φ ξ) (φ ((u + v) / 2))
  have hσ₁₂ : σ₁ < σ₂ := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [σ₁, σ₂, min_eq_left h.le, max_eq_right h.le, h]
    · simp [σ₁, σ₂, min_eq_right h.le, max_eq_left h.le, h]
  have hσ₁ : σ₁ ∈ φ '' Ioo u v := by
    rcases min_choice (φ ξ) (φ ((u + v) / 2)) with h | h
    · exact ⟨ξ, hξ, h.symm⟩
    · exact ⟨(u + v) / 2, hm_mem, h.symm⟩
  have hσ₂ : σ₂ ∈ φ '' Ioo u v := by
    rcases max_choice (φ ξ) (φ ((u + v) / 2)) with h | h
    · exact ⟨ξ, hξ, h.symm⟩
    · exact ⟨(u + v) / 2, hm_mem, h.symm⟩
  have hIoo_sub_im : Ioo σ₁ σ₂ ⊆ φ '' Ioo u v :=
    Ioo_subset_Icc_self.trans (him_pre.ordConnected.out hσ₁ hσ₂)
  have hσ₁_mem : 0 ≤ σ₁ := by
    obtain ⟨x, hx, hxeq⟩ := hσ₁
    exact hxeq ▸ (hprof.1 x (mem_contLocus_iff.mp (hsub hx)).1).1
  have hσ₂_mem : σ₂ ≤ 1 := by
    obtain ⟨x, hx, hxeq⟩ := hσ₂
    exact hxeq ▸ (hprof.1 x (mem_contLocus_iff.mp (hsub hx)).1).2
  have hIoo_01 : Ioo σ₁ σ₂ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hσ₁_mem hσ₂_mem
  have hD_zero_on : Ioo σ₁ σ₂ ⊆ {s ∈ Icc (0 : ℝ) 1 | diffusivity P s = 0} := by
    intro s hs
    have hs01 := Ioo_subset_Icc_self (hIoo_01 hs)
    refine ⟨hs01, ?_⟩
    by_contra hD_ne
    have hcontD : ContinuousAt (diffusivity P) s :=
      (continuousOn_diffusivity hR.1).continuousAt (Icc_mem_nhds (hIoo_01 hs).1 (hIoo_01 hs).2)
    have hex_int : ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ Icc s₁ s₂ ⊆ Ioo σ₁ σ₂ ∧
        ∀ y ∈ Icc s₁ s₂, diffusivity P y ≠ 0 := by
      have hev : ∀ᶠ y in 𝓝 s, y ∈ Ioo σ₁ σ₂ ∧ diffusivity P y ≠ 0 :=
        Filter.inter_mem (isOpen_Ioo.mem_nhds hs) (hcontD.eventually_ne hD_ne)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨s - δ / 2, s + δ / 2, by linarith, fun y hy ↦ (hball (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1,
        fun y hy ↦ (hball (by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2⟩
    obtain ⟨s₁, s₂, hs₁₂, hIcc_Ioo, hD_nz⟩ := hex_int
    obtain ⟨x₁, hx₁, hfx₁⟩ := hIoo_sub_im (hIcc_Ioo ⟨le_rfl, hs₁₂.le⟩)
    obtain ⟨x₂, hx₂, hfx₂⟩ := hIoo_sub_im (hIcc_Ioo ⟨hs₁₂.le, le_rfl⟩)
    have hP_eq : P s₂ = P s₁ := by rw [← hfx₁, ← hfx₂, hP_const x₁ hx₁, hP_const x₂ hx₂]
    have hsub01 : Icc s₁ s₂ ⊆ Icc (0 : ℝ) 1 := hIcc_Ioo.trans (hIoo_01.trans Ioo_subset_Icc_self)
    have hmvt : ∃ z ∈ Ioo s₁ s₂, deriv P z = 0 :=
      exists_deriv_eq_zero hs₁₂ (hR.1.continuousOn.mono hsub01) hP_eq.symm
    obtain ⟨z, hz, hz_deriv⟩ := hmvt
    have hz_Ioo := hIoo_01 (hIcc_Ioo (Ioo_subset_Icc_self hz))
    rw [← diffusivity_eq_deriv_of_mem_Ioo hz_Ioo] at hz_deriv
    exact hD_nz z (Ioo_subset_Icc_self hz) hz_deriv
  exact Set.Ioo_infinite hσ₁₂ (hR.2.2.1.subset hD_zero_on)

/-- On an open interval `(u, v) ⊆ contLocus I φ`, if `deriv φ = 0` a.e. on `I`, then `φ` is
constant on `(u, v)` under `(R)`. -/
private lemma eqOn_const_of_subset_contLocus_of_ae_deriv_eq_zero {P g : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ)
    (hae_deriv : ∀ᵐ ξ ∂volume.restrict I, deriv φ ξ = 0) {u v : ℝ} (huv : u < v)
    (hsub : Ioo u v ⊆ contLocus I φ) :
    ∃ γ₀ ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Ioo u v, φ ξ = γ₀ := by
  have hI := htw.1
  have hprof := htw.2.1
  obtain ⟨Q, hQ_c2, hQ_eq, _⟩ := exists_contDiff_two_eqOn_Icc hR.1
  have hPφ_c1 : ContDiffOn ℝ 1 (P ∘ φ) (contLocus I φ) :=
    htw.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
  have hopen_c := hprof.isOpen_contLocus hI.isOpen
  have hd_Pφ_ae : ∀ᵐ ξ ∂volume.restrict (Ioo u v), deriv (P ∘ φ) ξ = 0 := by
    let F_zeros : Set ℝ := P '' {s ∈ Icc (0 : ℝ) 1 | diffusivity P s = 0}
    have hFz_fin : F_zeros.Finite := hR.2.2.1.image P
    have hae_F :=
      hFz_fin.countable.ae_deriv_eq_zero_on_preimage (P ∘ φ) (volume.restrict (Ioo u v))
    have hae_dφ := ae_restrict_of_ae_restrict_of_subset
      (hsub.trans fun _ h ↦ (mem_contLocus_iff.mp h).1) hae_deriv
    have hIoo_ae : ∀ᵐ ξ ∂volume.restrict (Ioo u v), ξ ∈ Ioo u v :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_F, hae_dφ, hIoo_ae] with ξ hξ_F hξ_dφ hξ_Ioo
    by_cases hD0 : diffusivity P (φ ξ) = 0
    · apply hξ_F
      exact ⟨φ ξ, ⟨hprof.1 ξ (mem_contLocus_iff.mp (hsub hξ_Ioo)).1, hD0⟩, rfl⟩
    · have hξ_U : ξ ∈ posDiffLocus P I φ ∪ negDiffLocus P I φ := by
        rcases lt_or_gt_of_ne hD0 with hlt | hgt
        · exact Or.inr ⟨hsub hξ_Ioo, hlt⟩
        · exact Or.inl ⟨hsub hξ_Ioo, hgt⟩
      have hU_open : IsOpen (posDiffLocus P I φ ∪ negDiffLocus P I φ) :=
        (isOpen_posDiffLocus hI.isOpen hprof hR.1).union
          (isOpen_negDiffLocus hI.isOpen hprof hR.1)
      have hφ_c2 : ContDiffOn ℝ 2 φ (posDiffLocus P I φ ∪ negDiffLocus P I φ) := by
        intro x hx
        exact (htw.contDiffOn_regLocus hR x (by
          rcases hx with hp | hn
          · exact mem_regLocus_iff.mpr (Or.inl (Or.inr hp))
          · exact mem_regLocus_iff.mpr (Or.inr hn))).mono fun y hy ↦ by
          rcases hy with hp | hn
          · exact mem_regLocus_iff.mpr (Or.inl (Or.inr hp))
          · exact mem_regLocus_iff.mpr (Or.inr hn)
      have hφ_at : HasDerivAt φ (deriv φ ξ) ξ :=
        ((hφ_c2.differentiableOn (by simp) ξ hξ_U).differentiableAt
          (hU_open.mem_nhds hξ_U)).hasDerivAt
      have hQ_at : HasDerivAt Q (deriv Q (φ ξ)) (φ ξ) :=
        ((hQ_c2.differentiable (by simp)) (φ ξ)).hasDerivAt
      have hcomp : P ∘ φ =ᶠ[𝓝 ξ] Q ∘ φ := by
        filter_upwards [hI.isOpen.mem_nhds (mem_contLocus_iff.mp (hsub hξ_Ioo)).1] with y hy
        exact (hQ_eq (hprof.1 y hy)).symm
      have hPφ_at : HasDerivAt (P ∘ φ) (deriv Q (φ ξ) * deriv φ ξ) ξ :=
        (hQ_at.comp ξ hφ_at).congr_of_eventuallyEq hcomp
      rw [hPφ_at.deriv, hξ_dφ, mul_zero]
  have hd_Pφ_zero : ∀ ξ ∈ Ioo u v, deriv (P ∘ φ) ξ = 0 := by
    have hd_cont : ContinuousOn (deriv (P ∘ φ)) (Ioo u v) :=
      (hPφ_c1.continuousOn_deriv_of_isOpen hopen_c (by simp)).mono hsub
    intro ξ hξ
    by_contra hne
    have hopen_nz : IsOpen (Ioo u v ∩ {x | deriv (P ∘ φ) x ≠ 0}) := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hmem_nhds : ∀ᶠ y in 𝓝 x, deriv (P ∘ φ) y ≠ 0 :=
        ((hd_cont x hx.1).continuousAt (isOpen_Ioo.mem_nhds hx.1)).eventually_ne hx.2
      exact Filter.inter_mem (isOpen_Ioo.mem_nhds hx.1) hmem_nhds
    have hpos_vol : (0 : ENNReal) < volume (Ioo u v ∩ {x | deriv (P ∘ φ) x ≠ 0}) :=
      hopen_nz.measure_pos volume ⟨ξ, hξ, hne⟩
    have hnull : volume (Ioo u v ∩ {x | deriv (P ∘ φ) x ≠ 0}) = 0 := by
      have hm := (ae_restrict_iff' measurableSet_Ioo).mp hd_Pφ_ae
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hm)
      intro hmem
      exact hx.2 (hmem hx.1)
    exact hpos_vol.ne' hnull
  have hPφ_const : ∀ ξ ∈ Ioo u v, P (φ ξ) = P (φ ((u + v) / 2)) := by
    intro ξ hξ
    have hm_mem : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
    have hdiff : DifferentiableOn ℝ (P ∘ φ) (Ioo u v) :=
      (hPφ_c1.differentiableOn one_ne_zero).mono hsub
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (isConnected_Ioo huv).isPreconnected
      hdiff hd_Pφ_zero hξ hm_mem
  exact eqOn_const_of_potential_eq_const hR hprof huv hsub hPφ_const

/-- Constancy on an arbitrary open cell `{x : ℝ | α < x ∧ x < β}` contained in `contLocus I φ`
(where `α, β ∈ EReal`). -/
private lemma eqOn_const_of_ereal_Ioo_subset_contLocus {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ)
    (hae_deriv : ∀ᵐ ξ ∂volume.restrict I, deriv φ ξ = 0) {α β : EReal} (hαβ : α < β)
    (hsub : {x : ℝ | α < (x : EReal) ∧ (x : EReal) < β} ⊆ contLocus I φ) :
    ∃ γ₀ ∈ Icc (0 : ℝ) 1, ∀ ξ : ℝ, α < (ξ : EReal) → (ξ : EReal) < β → φ ξ = γ₀ := by
  obtain ⟨ξ₀, hlo₀, hhi₀⟩ := EReal.exists_between_coe_real hαβ
  refine ⟨φ ξ₀, htw.2.1.1 ξ₀ (mem_contLocus_iff.mp (hsub ⟨hlo₀, hhi₀⟩)).1, fun ξ hlo hhi ↦ ?_⟩
  obtain ⟨u, hu_lo, hu_hi⟩ := EReal.exists_between_coe_real (lt_min hlo hlo₀)
  obtain ⟨v, hv_lo, hv_hi⟩ := EReal.exists_between_coe_real (max_lt hhi hhi₀)
  have hξ_lt : (u : EReal) < (ξ : EReal) := hu_hi.trans_le (min_le_left _ _)
  have hξ₀_lt : (u : EReal) < (ξ₀ : EReal) := hu_hi.trans_le (min_le_right _ _)
  have hlt_ξ : (ξ : EReal) < (v : EReal) := (le_max_left _ _).trans_lt hv_lo
  have hlt_ξ₀ : (ξ₀ : EReal) < (v : EReal) := (le_max_right _ _).trans_lt hv_lo
  have huv' : u < v := (EReal.coe_lt_coe_iff.mp hξ₀_lt).trans (EReal.coe_lt_coe_iff.mp hlt_ξ₀)
  have hIoo_sub : Ioo u v ⊆ contLocus I φ := fun x hx ↦
    hsub ⟨hu_lo.trans (EReal.coe_lt_coe_iff.mpr hx.1),
      (EReal.coe_lt_coe_iff.mpr hx.2).trans hv_hi⟩
  obtain ⟨γ₀, _, hconst⟩ :=
    eqOn_const_of_subset_contLocus_of_ae_deriv_eq_zero hR htw hae_deriv huv' hIoo_sub
  rw [hconst ξ ⟨EReal.coe_lt_coe_iff.mp hξ_lt, EReal.coe_lt_coe_iff.mp hlt_ξ⟩,
    hconst ξ₀ ⟨EReal.coe_lt_coe_iff.mp hξ₀_lt, EReal.coe_lt_coe_iff.mp hlt_ξ₀⟩]

/-- Forward direction of Proposition 3.2: under `(R)`, any shock traveling wave on $I$ with
$\varphi' = 0$ a.e. has $c = 0$ and is represented as a step profile satisfying `(e:ggPP)` and
`(e:step)`. -/
private theorem step_of_isShockTravelingWave_and_ae_deriv_eq_zero {P g : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g) (hshock : IsShockTravelingWave P g I c φ)
    (hae_deriv : ∀ᵐ ξ ∂volume.restrict I, deriv φ ξ = 0) :
    c = 0 ∧ ∃ m : ℕ, ∃ hm : 1 < m, ∃ (a : Fin (m + 1) → EReal) (γ : Fin m → ℝ),
      StrictMono a ∧ I = {x : ℝ | a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last m)} ∧
      (∀ k : Fin m, γ k ∈ Icc (0 : ℝ) 1) ∧
      (∀ k : ℕ, (hk : k + 1 < m) → γ ⟨k, by omega⟩ ≠ γ ⟨k + 1, hk⟩) ∧
      (∀ k : Fin m, g (γ k) = 0) ∧
      (∀ k : Fin m, P (γ k) = P (γ ⟨0, Nat.zero_lt_of_lt hm⟩)) ∧
      (∀ ξ ∈ I, φ ξ = stepWaveProfile a γ ξ) := by
  classical
  have htw := hshock.1
  have hI := htw.1
  have hprof := htw.2.1
  obtain ⟨a₀, aₘ, ha₀ₘ, hI_eq⟩ := exists_endpoints_eq_Ioo_ereal hI
  have hfin := hprof.2.1
  have hjne : (jumpPoints I φ).Nonempty :=
    (isShockTravelingWave_iff_nonempty_jumpPoints.mp hshock).2
  let J := hfin.toFinset
  have hJ_ne : J.Nonempty := by
    obtain ⟨ξ, hξ⟩ := hjne; exact ⟨ξ, hfin.mem_toFinset.mpr hξ⟩
  set n : ℕ := J.card
  have hn_pos : 0 < n := hJ_ne.card_pos
  let emb : Fin n ↪o ℝ := J.orderEmbOfFin rfl
  let a : Fin ((n + 1) + 1) → EReal := fun j ↦
    if hj0 : j.1 = 0 then a₀
    else if hjm : j.1 = n + 1 then aₘ
    else (emb ⟨j.1 - 1, by omega⟩ : EReal)
  have ha0_eq : a 0 = a₀ := by
    dsimp only [a]; exact dite_eq_left rfl
  have ham_eq : a (Fin.last (n + 1)) = aₘ := by
    have h1 : (Fin.last (n + 1) : Fin ((n + 1) + 1)).1 ≠ 0 := by simp [Fin.last]
    have h2 : (Fin.last (n + 1) : Fin ((n + 1) + 1)).1 = n + 1 := by simp [Fin.last]
    dsimp only [a]; rw [dite_eq_right h1, dite_eq_left h2]
  have ha_interior_eq : ∀ {j : ℕ} (hj0 : 0 < j) (hjm : j < n + 1) (hjm' : j < (n + 1) + 1),
      a ⟨j, hjm'⟩ = (emb ⟨j - 1, by omega⟩ : EReal) := fun hj0 hjm hjm' ↦ by
    dsimp only [a]
    rw [dite_eq_right hj0.ne', dite_eq_right hjm.ne]
  have ha_strict : StrictMono a := by
    intro i j hij
    have hi_lt : i.1 < j.1 := hij
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, ha0_eq]
      by_cases hjm : j.1 = n + 1
      · have hj_eq : j = Fin.last (n + 1) := Fin.ext (by simp [Fin.last, hjm])
        rw [hj_eq, ham_eq]; exact ha₀ₘ
      · have hj_eq : j = ⟨j.1, j.isLt⟩ := rfl
        rw [hj_eq, ha_interior_eq (by omega) (by omega) j.isLt]
        have hm1 : emb ⟨j.1 - 1, by omega⟩ ∈ I :=
          (hfin.mem_toFinset.mp (J.orderEmbOfFin_mem rfl _)).1
        have hmem' :
            (emb ⟨j.1 - 1, by omega⟩) ∈ {x : ℝ | a₀ < (x : EReal) ∧ (x : EReal) < aₘ} :=
          hI_eq ▸ hm1
        exact hmem'.1
    · by_cases hjm : j.1 = n + 1
      · have hj_eq : j = Fin.last (n + 1) := Fin.ext (by simp [Fin.last, hjm])
        rw [hj_eq, ham_eq, show i = ⟨i.1, i.isLt⟩ from rfl,
          ha_interior_eq (Nat.pos_of_ne_zero hi0) (by omega) i.isLt]
        have hm1 : emb ⟨i.1 - 1, by omega⟩ ∈ I :=
          (hfin.mem_toFinset.mp (J.orderEmbOfFin_mem rfl _)).1
        have hmem' :
            (emb ⟨i.1 - 1, by omega⟩) ∈ {x : ℝ | a₀ < (x : EReal) ∧ (x : EReal) < aₘ} :=
          hI_eq ▸ hm1
        exact hmem'.2
      · rw [show i = ⟨i.1, i.isLt⟩ from rfl, show j = ⟨j.1, j.isLt⟩ from rfl,
          ha_interior_eq (Nat.pos_of_ne_zero hi0) (by omega) i.isLt,
          ha_interior_eq (by omega) (by omega) j.isLt, EReal.coe_lt_coe_iff]
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hI_eq' : I = {x : ℝ | a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last (n + 1))} := by
    rw [ha0_eq, ham_eq, hI_eq]
  have hcell_sub : ∀ k : Fin (n + 1),
      {x : ℝ | a k.castSucc < (x : EReal) ∧ (x : EReal) < a k.succ} ⊆ contLocus I φ := by
    intro k x hx
    have hxI : x ∈ I := by
      rw [hI_eq']
      have hk0 : a 0 ≤ a k.castSucc := ha_strict.monotone (Fin.zero_le k.castSucc)
      have hkm : a k.succ ≤ a (Fin.last (n + 1)) :=
        ha_strict.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt k.isLt))
      exact ⟨hk0.trans_lt hx.1, hx.2.trans_le hkm⟩
    refine mem_contLocus_iff.mpr ⟨hxI, fun hj ↦ ?_⟩
    have hxJ : x ∈ J := hfin.mem_toFinset.mpr ⟨hxI, hj⟩
    have hrange : x ∈ Set.range emb := (J.range_orderEmbOfFin rfl).symm ▸ (hxJ : x ∈ (J : Set ℝ))
    obtain ⟨idx, rfl⟩ := hrange
    have hlo : a k.castSucc < (emb idx : EReal) := hx.1
    have hhi : (emb idx : EReal) < a k.succ := hx.2
    have h1 : k.1 ≤ idx.1 := by
      by_cases hk0 : k.1 = 0
      · omega
      · rw [show k.castSucc = ⟨k.1, by omega⟩ from rfl,
          ha_interior_eq (Nat.pos_of_ne_zero hk0) (by omega) (by omega),
          EReal.coe_lt_coe_iff] at hlo
        have hlt := emb.strictMono.lt_iff_lt.mp hlo
        have hval : k.1 - 1 < idx.1 := hlt
        omega
    have h2 : idx.1 + 1 ≤ k.1 := by
      by_cases hkm : k.1 + 1 = n + 1
      · have hidx := idx.isLt
        omega
      · rw [show k.succ = ⟨k.1 + 1, by omega⟩ from rfl,
          ha_interior_eq (Nat.succ_pos k.1) (by omega) (by omega), EReal.coe_lt_coe_iff] at hhi
        have hlt := emb.strictMono.lt_iff_lt.mp hhi
        have hval : idx.1 < k.1 + 1 - 1 := hlt
        omega
    omega
  have hex_cell_const : ∀ k : Fin (n + 1), ∃ γ₀ ∈ Icc (0 : ℝ) 1,
      ∀ ξ : ℝ, a k.castSucc < (ξ : EReal) → (ξ : EReal) < a k.succ → φ ξ = γ₀ := fun k ↦
    eqOn_const_of_ereal_Ioo_subset_contLocus hR htw hae_deriv
      (ha_strict (Fin.castSucc_lt_succ (i := k))) (hcell_sub k)
  let γ : Fin (n + 1) → ℝ := fun k ↦ (hex_cell_const k).choose
  have hγ_rng : ∀ k : Fin (n + 1), γ k ∈ Icc (0 : ℝ) 1 :=
    fun k ↦ (hex_cell_const k).choose_spec.1
  have hγ_eq : ∀ k : Fin (n + 1), ∀ ξ : ℝ,
      a k.castSucc < (ξ : EReal) → (ξ : EReal) < a k.succ → φ ξ = γ k :=
    fun k ↦ (hex_cell_const k).choose_spec.2
  have hφ_cell_Ioc : ∀ k : Fin (n + 1), ∀ ξ : ℝ,
      a k.castSucc < (ξ : EReal) → (ξ : EReal) ≤ a k.succ →
      (ξ : EReal) < a (Fin.last (n + 1)) → φ ξ = γ k := by
    intro k ξ hlo hhi hltm
    rcases lt_or_eq_of_le hhi with hlt | heq
    · exact hγ_eq k ξ hlo hlt
    · have hξI : ξ ∈ I := by
        rw [hI_eq']
        exact ⟨(ha_strict.monotone (Fin.zero_le k.castSucc)).trans_lt hlo, hltm⟩
      have hleft_φ := hprof.2.2.2 ξ hξI
      have hopen_lt : IsOpen {x : ℝ | a k.castSucc < (x : EReal)} :=
        isOpen_Ioi.preimage continuous_coe_real_ereal
      have hleft_c : Tendsto φ (𝓝[<] ξ) (𝓝 (γ k)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hopen_lt.mem_nhds hlo), self_mem_nhdsWithin] with
          x hx hlt
        exact (hγ_eq k x hx (heq ▸ EReal.coe_lt_coe_iff.mpr hlt)).symm
      exact tendsto_nhds_unique hleft_φ hleft_c
  have hφ_eq_step : ∀ ξ ∈ I, φ ξ = stepWaveProfile a γ ξ := by
    intro ξ hξ
    rw [hI_eq'] at hξ
    obtain ⟨k, hlo, hhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha_strict hξ.1 hξ.2
    rw [stepWaveProfile_eq_of_mem_Ioc ha_strict γ hlo hhi]
    exact hφ_cell_Ioc k ξ hlo hhi hξ.2
  have hγ_ne : ∀ k : ℕ, (hk : k + 1 < n + 1) → γ ⟨k, by omega⟩ ≠ γ ⟨k + 1, hk⟩ := by
    intro k hk heq
    have hk_n : k < n := by omega
    set x := emb ⟨k, hk_n⟩
    have hx_jump : x ∈ jumpPoints I φ := hfin.mem_toFinset.mp (J.orderEmbOfFin_mem rfl ⟨k, hk_n⟩)
    have hx_eq : (x : EReal) = a ⟨k + 1, by omega⟩ :=
      (ha_interior_eq (Nat.succ_pos k) hk (by omega)).symm
    have hleft_c : Tendsto φ (𝓝[<] x) (𝓝 (γ ⟨k, by omega⟩)) := by
      have hopen_lt : IsOpen {y : ℝ | a (⟨k, by omega⟩ : Fin (n + 1)).castSucc < (y : EReal)} :=
        isOpen_Ioi.preimage continuous_coe_real_ereal
      have hxlo : a (⟨k, by omega⟩ : Fin (n + 1)).castSucc < (x : EReal) :=
        hx_eq ▸ ha_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen_lt.mem_nhds hxlo), self_mem_nhdsWithin] with
        y hy hlt
      exact (hγ_eq ⟨k, by omega⟩ y hy (hx_eq ▸ EReal.coe_lt_coe_iff.mpr hlt)).symm
    have hright_c : Tendsto φ (𝓝[>] x) (𝓝 (γ ⟨k + 1, hk⟩)) := by
      have hopen_hi : IsOpen {y : ℝ | (y : EReal) < a (⟨k + 1, hk⟩ : Fin (n + 1)).succ} :=
        isOpen_Iio.preimage continuous_coe_real_ereal
      have hxhi : (x : EReal) < a (⟨k + 1, hk⟩ : Fin (n + 1)).succ :=
        hx_eq ▸ ha_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen_hi.mem_nhds hxhi), self_mem_nhdsWithin] with
        y hy hgt
      exact (hγ_eq ⟨k + 1, hk⟩ y (hx_eq ▸ EReal.coe_lt_coe_iff.mpr hgt) hy).symm
    obtain ⟨l, r, hne, hl, hr⟩ := hx_jump.2
    exact hne ((tendsto_nhds_unique hl hleft_c).trans
      (heq.trans (tendsto_nhds_unique hr hright_c).symm))
  have hγ_g : ∀ k : Fin (n + 1), g (γ k) = 0 := by
    intro k
    obtain ⟨ξ₁, hlo₁, hhi₁⟩ := EReal.exists_between_coe_real
      (ha_strict (Fin.castSucc_lt_succ (i := k)))
    obtain ⟨ξ₂, hlo₂, hhi₂⟩ := EReal.exists_between_coe_real hhi₁
    have h12 : ξ₁ < ξ₂ := EReal.coe_lt_coe_iff.mp hlo₂
    have hsub : Ioo ξ₁ ξ₂ ⊆ I := fun ξ hξ ↦ by
      rw [hI_eq']
      have hk0 : a 0 ≤ a k.castSucc := ha_strict.monotone (Fin.zero_le k.castSucc)
      have hkm : a k.succ ≤ a (Fin.last (n + 1)) :=
        ha_strict.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt k.isLt))
      exact ⟨hk0.trans_lt (hlo₁.trans (EReal.coe_lt_coe_iff.mpr hξ.1)),
        ((EReal.coe_lt_coe_iff.mpr hξ.2).trans hhi₂).trans_le hkm⟩
    have hconst : ∀ ξ ∈ Ioo ξ₁ ξ₂, φ ξ = γ k := fun ξ hξ ↦
      hγ_eq k ξ (hlo₁.trans (EReal.coe_lt_coe_iff.mpr hξ.1))
        ((EReal.coe_lt_coe_iff.mpr hξ.2).trans hhi₂)
    exact htw.reaction_eq_zero_of_eqOn_const h12 hsub hconst
  have hP_adj : ∀ k : ℕ, (hk : k + 1 < n + 1) → P (γ ⟨k, by omega⟩) = P (γ ⟨k + 1, hk⟩) := by
    intro k hk
    have hk_n : k < n := by omega
    set x := emb ⟨k, hk_n⟩
    have hx_I : x ∈ I := (hfin.mem_toFinset.mp (J.orderEmbOfFin_mem rfl ⟨k, hk_n⟩)).1
    have hx_eq : (x : EReal) = a ⟨k + 1, by omega⟩ :=
      (ha_interior_eq (Nat.succ_pos k) hk (by omega)).symm
    have hPφ_cont := htw.continuousOn_potential_comp hR.1 hR.2.1
    have hc_at : ContinuousAt (P ∘ φ) x := hPφ_cont.continuousAt (hI.isOpen.mem_nhds hx_I)
    have hleft_P : Tendsto (P ∘ φ) (𝓝[<] x) (𝓝 (P (γ ⟨k, by omega⟩))) := by
      have hopen_lt : IsOpen {y : ℝ | a (⟨k, by omega⟩ : Fin (n + 1)).castSucc < (y : EReal)} :=
        isOpen_Ioi.preimage continuous_coe_real_ereal
      have hxlo : a (⟨k, by omega⟩ : Fin (n + 1)).castSucc < (x : EReal) :=
        hx_eq ▸ ha_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen_lt.mem_nhds hxlo), self_mem_nhdsWithin] with
        y hy hlt
      change P (γ ⟨k, by omega⟩) = P (φ y)
      rw [hγ_eq ⟨k, by omega⟩ y hy (hx_eq ▸ EReal.coe_lt_coe_iff.mpr hlt)]
    have hright_P : Tendsto (P ∘ φ) (𝓝[>] x) (𝓝 (P (γ ⟨k + 1, hk⟩))) := by
      have hopen_hi : IsOpen {y : ℝ | (y : EReal) < a (⟨k + 1, hk⟩ : Fin (n + 1)).succ} :=
        isOpen_Iio.preimage continuous_coe_real_ereal
      have hxhi : (x : EReal) < a (⟨k + 1, hk⟩ : Fin (n + 1)).succ :=
        hx_eq ▸ ha_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen_hi.mem_nhds hxhi), self_mem_nhdsWithin] with
        y hy hgt
      change P (γ ⟨k + 1, hk⟩) = P (φ y)
      rw [hγ_eq ⟨k + 1, hk⟩ y (hx_eq ▸ EReal.coe_lt_coe_iff.mpr hgt) hy]
    exact (tendsto_nhds_unique (hc_at.tendsto.mono_left nhdsWithin_le_nhds) hleft_P).symm.trans
      (tendsto_nhds_unique (hc_at.tendsto.mono_left nhdsWithin_le_nhds) hright_P)
  have hγ_P : ∀ k : Fin (n + 1), P (γ k) = P (γ ⟨0, Nat.zero_lt_succ n⟩) := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hj_lt : j.1 + 1 < n + 1 := Nat.succ_lt_of_lt_pred (Fin.isLt j)
      exact (hP_adj j.1 hj_lt).symm.trans ih
  have hc0 : c = 0 := by
    set x := emb ⟨0, hn_pos⟩
    have hx_jump : x ∈ jumpPoints I φ := hfin.mem_toFinset.mp (J.orderEmbOfFin_mem rfl ⟨0, hn_pos⟩)
    have hspeed := htw.speed_eq_neg_sub_div_leftLim_sub_rightLim hR.1 hR.2.1 hx_jump
    have hx_eq : (x : EReal) = a ⟨1, by omega⟩ :=
      (ha_interior_eq Nat.one_pos (by omega) (by omega)).symm
    have hleft_d : Tendsto (deriv (P ∘ φ)) (𝓝[<] x) (𝓝 0) := by
      have hopen_lt : IsOpen {y : ℝ | a 0 < (y : EReal) ∧ (y : EReal) < a ⟨1, by omega⟩} :=
        (isOpen_Ioi.preimage continuous_coe_real_ereal).inter
          (isOpen_Iio.preimage continuous_coe_real_ereal)
      have hlo : a 0 < (x : EReal) := hx_eq ▸ ha_strict (Fin.mk_lt_mk.mpr Nat.one_pos)
      obtain ⟨y₀, hy₀_lo, hy₀_hi⟩ := EReal.exists_between_coe_real hlo
      have hy₀_lt : y₀ < x := EReal.coe_lt_coe_iff.mp hy₀_hi
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hy₀_lt), self_mem_nhdsWithin] with
        y hy hlt
      have hev_const : (P ∘ φ) =ᶠ[𝓝 y] fun _ ↦ P (γ ⟨0, Nat.zero_lt_succ n⟩) := by
        filter_upwards [hopen_lt.mem_nhds ⟨hy₀_lo.trans (EReal.coe_lt_coe_iff.mpr hy),
          hx_eq ▸ EReal.coe_lt_coe_iff.mpr hlt⟩] with z hz
        change P (φ z) = P (γ ⟨0, Nat.zero_lt_succ n⟩)
        rw [hγ_eq ⟨0, Nat.zero_lt_succ n⟩ z hz.1 hz.2]
      exact ((hasDerivAt_const y (P (γ ⟨0, Nat.zero_lt_succ n⟩))).congr_of_eventuallyEq
        hev_const).deriv.symm
    have hright_d : Tendsto (deriv (P ∘ φ)) (𝓝[>] x) (𝓝 0) := by
      have hopen_rt :
          IsOpen {y : ℝ | a ⟨1, by omega⟩ < (y : EReal) ∧ (y : EReal) < a ⟨2, by omega⟩} :=
        (isOpen_Ioi.preimage continuous_coe_real_ereal).inter
          (isOpen_Iio.preimage continuous_coe_real_ereal)
      have hhi : (x : EReal) < a ⟨2, by omega⟩ := hx_eq ▸ ha_strict (Fin.mk_lt_mk.mpr (by omega))
      obtain ⟨y₁, hy₁_lo, hy₁_hi⟩ := EReal.exists_between_coe_real hhi
      have hy₁_gt : x < y₁ := EReal.coe_lt_coe_iff.mp hy₁_lo
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hy₁_gt), self_mem_nhdsWithin] with
        y hy hgt
      have hev_const : (P ∘ φ) =ᶠ[𝓝 y] fun _ ↦ P (γ ⟨1, by omega⟩) := by
        filter_upwards [hopen_rt.mem_nhds ⟨hx_eq ▸ EReal.coe_lt_coe_iff.mpr hgt,
          (EReal.coe_lt_coe_iff.mpr hy).trans hy₁_hi⟩] with z hz
        change P (φ z) = P (γ ⟨1, by omega⟩)
        rw [hγ_eq ⟨1, by omega⟩ z hz.1 hz.2]
      exact ((hasDerivAt_const y (P (γ ⟨1, by omega⟩))).congr_of_eventuallyEq hev_const).deriv.symm
    rw [leftLim_eq_of_tendsto hleft_d, rightLim_eq_of_tendsto hright_d] at hspeed
    simpa using hspeed
  exact ⟨hc0, n + 1, Nat.succ_lt_succ hn_pos, a, γ, ha_strict, hI_eq', hγ_rng, hγ_ne, hγ_g,
    hγ_P, hφ_eq_step⟩

/-- Characterization of shock traveling-wave solutions with $\varphi' = 0$ a.e. under condition
`(R)`: they are precisely the stationary ($c = 0$) left-continuous finite-step
profiles with $m > 1$ distinct adjacent plateau values in $[0, 1]$, all satisfying $g(\gamma_k) = 0$
and sharing a common value $P(\gamma_1) = \dots = P(\gamma_m)$. -/
theorem isShockTravelingWave_and_ae_deriv_eq_zero_iff {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hR : IsConditionR P g) (hI : IsOpenInterval I) :
    (IsShockTravelingWave P g I c φ ∧ ∀ᵐ ξ ∂volume.restrict I, deriv φ ξ = 0) ↔
      c = 0 ∧ ∃ m : ℕ, ∃ hm : 1 < m, ∃ (a : Fin (m + 1) → EReal) (γ : Fin m → ℝ),
        StrictMono a ∧ I = {x : ℝ | a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last m)} ∧
        (∀ k : Fin m, γ k ∈ Icc (0 : ℝ) 1) ∧
        (∀ k : ℕ, (hk : k + 1 < m) → γ ⟨k, by omega⟩ ≠ γ ⟨k + 1, hk⟩) ∧
        (∀ k : Fin m, g (γ k) = 0) ∧
        (∀ k : Fin m, P (γ k) = P (γ ⟨0, Nat.zero_lt_of_lt hm⟩)) ∧
        (∀ ξ ∈ I, φ ξ = stepWaveProfile a γ ξ) := by
  refine ⟨fun ⟨hs, hae⟩ ↦ step_of_isShockTravelingWave_and_ae_deriv_eq_zero hR hs hae, ?_⟩
  rintro ⟨hc, m, hm, a, γ, ha, hI_eq, hγ_rng, hγ_ne, hγ_g, hγ_P, hφ_eq⟩
  exact isShockTravelingWave_and_ae_deriv_eq_zero_of_step hI hm ha hI_eq hγ_rng hγ_ne hγ_g hγ_P
    hc hφ_eq

/-- Specialization of Proposition 3.2 to global shock wavefronts connecting $1$ to $0$: under
`(R)`, a shock wavefront with $\varphi' = 0$ a.e. on $\mathbb{R}$ exists if and only if $c = 0$
and $\varphi$ is a nonincreasing step profile from $\gamma_0 = 1$ to $\gamma_{m-1} = 0$ whose
intermediate plateaus satisfy `(e:ggPP)`, in particular forcing $P(1) = P(0)$. -/
theorem isShockWavefront10_and_ae_deriv_eq_zero_iff {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hR : IsConditionR P g) :
    (IsShockWavefront10 P g c φ ∧ ∀ᵐ ξ : ℝ, deriv φ ξ = 0) ↔
      c = 0 ∧ ∃ m : ℕ, ∃ hm : 1 < m, ∃ (a : Fin (m + 1) → EReal) (γ : Fin m → ℝ),
        StrictMono a ∧ a 0 = ⊥ ∧ a (Fin.last m) = ⊤ ∧
        γ ⟨0, Nat.zero_lt_of_lt hm⟩ = 1 ∧
        γ ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt hm) Nat.one_pos⟩ = 0 ∧
        (∀ k : ℕ, (hk : k + 1 < m) → γ ⟨k + 1, hk⟩ < γ ⟨k, by omega⟩) ∧
        (∀ k : Fin m, g (γ k) = 0) ∧
        (∀ k : Fin m, P (γ k) = P (γ ⟨0, Nat.zero_lt_of_lt hm⟩)) ∧
        (∀ ξ : ℝ, φ ξ = stepWaveProfile a γ ξ) := by
  constructor
  · rintro ⟨hwf, hae⟩
    have hae_univ : ∀ᵐ ξ ∂volume.restrict univ, deriv φ ξ = 0 := by simpa using hae
    obtain ⟨hc, m, hm, a, γ, ha_strict, hI_eq, hγ_rng, hγ_ne, hγ_g, hγ_P, hφ_eq⟩ :=
      (isShockTravelingWave_and_ae_deriv_eq_zero_iff hR isOpenInterval_univ).mp
        ⟨hwf.isShockTravelingWave, hae_univ⟩
    have hm0 : 0 < m := Nat.zero_lt_of_lt hm
    have hm1_lt : m - 1 < m := Nat.sub_lt hm0 Nat.one_pos
    have hm1_pos : 0 < m - 1 := Nat.sub_pos_of_lt hm
    have ha0 : a 0 = ⊥ := by
      by_contra hne
      have hbot : ⊥ < a 0 := bot_lt_iff_ne_bot.mpr hne
      have h0last : (0 : Fin (m + 1)) < Fin.last m := Fin.mk_lt_mk.mpr hm0
      have htop : a 0 < ⊤ := (ha_strict h0last).trans_le le_top
      set r := (a 0).toReal
      have hr : a 0 = (r : EReal) := (EReal.coe_toReal htop.ne hbot.ne').symm
      have hr_mem : r ∈ (univ : Set ℝ) := mem_univ r
      rw [hI_eq] at hr_mem
      exact hr_mem.1.ne hr
    have ham : a (Fin.last m) = ⊤ := by
      by_contra hne
      have htop : a (Fin.last m) < ⊤ := lt_top_iff_ne_top.mpr hne
      have h0last : (0 : Fin (m + 1)) < Fin.last m := Fin.mk_lt_mk.mpr hm0
      have hbot : ⊥ < a (Fin.last m) := (bot_le : ⊥ ≤ a 0).trans_lt (ha_strict h0last)
      set r := (a (Fin.last m)).toReal
      have hr : a (Fin.last m) = (r : EReal) := (EReal.coe_toReal htop.ne hbot.ne').symm
      have hr_mem : r ∈ (univ : Set ℝ) := mem_univ r
      rw [hI_eq] at hr_mem
      exact hr_mem.2.ne hr.symm
    have hanti : Antitone φ := hwf.1.antitone
    have hcell_pt : ∀ k : Fin m, ∃ ξ : ℝ, a k.castSucc < (ξ : EReal) ∧ (ξ : EReal) < a k.succ :=
      fun k ↦ EReal.exists_between_coe_real (ha_strict (Fin.castSucc_lt_succ (i := k)))
    have hγ_strict : ∀ k : ℕ, (hk : k + 1 < m) → γ ⟨k + 1, hk⟩ < γ ⟨k, by omega⟩ := by
      intro k hk
      obtain ⟨ξ₁, h1_lo, h1_hi⟩ := hcell_pt ⟨k, by omega⟩
      obtain ⟨ξ₂, h2_lo, h2_hi⟩ := hcell_pt ⟨k + 1, hk⟩
      have h12 : ξ₁ < ξ₂ := by
        rw [← EReal.coe_lt_coe_iff]
        exact h1_hi.trans_le
          ((ha_strict.monotone (Fin.mk_le_mk.mpr (Nat.le_refl (k + 1)))).trans h2_lo.le)
      have hle : γ ⟨k + 1, hk⟩ ≤ γ ⟨k, by omega⟩ := by
        have h1 : φ ξ₁ = γ ⟨k, by omega⟩ := by
          rw [hφ_eq ξ₁ (mem_univ _), stepWaveProfile_eq_of_mem_Ioo ha_strict γ h1_lo h1_hi]
        have h2 : φ ξ₂ = γ ⟨k + 1, hk⟩ := by
          rw [hφ_eq ξ₂ (mem_univ _), stepWaveProfile_eq_of_mem_Ioo ha_strict γ h2_lo h2_hi]
        rw [← h1, ← h2]
        exact hanti h12.le
      exact lt_of_le_of_ne hle (hγ_ne k hk).symm
    have hγ0 : γ ⟨0, hm0⟩ = 1 := by
      have ha1_top : a ⟨1, Nat.lt_succ_of_lt hm⟩ < ⊤ :=
        (ha_strict (Fin.mk_lt_mk.mpr hm :
          (⟨1, Nat.lt_succ_of_lt hm⟩ : Fin (m + 1)) < Fin.last m)).trans_le le_top
      have ha1_bot : ⊥ < a ⟨1, Nat.lt_succ_of_lt hm⟩ :=
        (bot_le : ⊥ ≤ a 0).trans_lt (ha_strict (Fin.mk_lt_mk.mpr Nat.one_pos :
          (0 : Fin (m + 1)) < ⟨1, Nat.lt_succ_of_lt hm⟩))
      set r₁ := (a ⟨1, Nat.lt_succ_of_lt hm⟩).toReal
      have hev_eq : ∀ᶠ ξ in atBot, φ ξ = γ ⟨0, hm0⟩ := by
        refine eventually_atBot.mpr ⟨r₁ - 1, fun ξ hξ ↦ ?_⟩
        rw [hφ_eq ξ (mem_univ _)]
        have hlo : a 0 < (ξ : EReal) := ha0 ▸ EReal.bot_lt_coe ξ
        have hhi : (ξ : EReal) < a ⟨1, Nat.lt_succ_of_lt hm⟩ := by
          rw [← EReal.coe_toReal ha1_top.ne ha1_bot.ne', EReal.coe_lt_coe_iff]
          linarith
        exact stepWaveProfile_eq_of_mem_Ioo (k := ⟨0, hm0⟩) ha_strict γ hlo hhi
      exact (tendsto_nhds_unique (hwf.1.2.2.1.congr' hev_eq) tendsto_const_nhds).symm
    have hγlast : γ ⟨m - 1, hm1_lt⟩ = 0 := by
      have hm1_top : a ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩ < ⊤ :=
        (ha_strict (Fin.mk_lt_mk.mpr hm1_lt :
          (⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩ : Fin (m + 1)) < Fin.last m)).trans_le le_top
      have hm1_bot : ⊥ < a ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩ :=
        (bot_le : ⊥ ≤ a 0).trans_lt (ha_strict (Fin.mk_lt_mk.mpr hm1_pos :
          (0 : Fin (m + 1)) < ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩))
      set r_last := (a ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩).toReal
      have hev_eq : ∀ᶠ ξ in atTop, φ ξ = γ ⟨m - 1, hm1_lt⟩ := by
        refine eventually_atTop.mpr ⟨r_last + 1, fun ξ hξ ↦ ?_⟩
        rw [hφ_eq ξ (mem_univ _)]
        have hlo : a (⟨m - 1, hm1_lt⟩ : Fin m).castSucc < (ξ : EReal) := by
          change a ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩ < (ξ : EReal)
          rw [← EReal.coe_toReal hm1_top.ne hm1_bot.ne', EReal.coe_lt_coe_iff]
          linarith
        have hhi : (ξ : EReal) < a (⟨m - 1, hm1_lt⟩ : Fin m).succ := by
          have hsucc : (⟨m - 1, hm1_lt⟩ : Fin m).succ = Fin.last m :=
            Fin.ext (by simp; omega)
          rw [hsucc, ham]; exact EReal.coe_lt_top ξ
        exact stepWaveProfile_eq_of_mem_Ioo ha_strict γ hlo hhi
      exact (tendsto_nhds_unique (hwf.1.2.2.2.congr' hev_eq) tendsto_const_nhds).symm
    refine ⟨hc, m, hm, a, γ, ha_strict, ha0, ham, hγ0, hγlast, hγ_strict, hγ_g, hγ_P,
      fun ξ ↦ hφ_eq ξ (mem_univ _)⟩
  · rintro ⟨hc, m, hm, a, γ, ha_strict, ha0, ham, hγ0, hγlast, hγ_strict, hγ_g, hγ_P, hφ_eq⟩
    have hm0 : 0 < m := Nat.zero_lt_of_lt hm
    have hm1_lt : m - 1 < m := Nat.sub_lt hm0 Nat.one_pos
    have hm1_pos : 0 < m - 1 := Nat.sub_pos_of_lt hm
    have hI_eq : (univ : Set ℝ) = {x : ℝ | a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last m)} := by
      ext x; simp [ha0, ham, EReal.bot_lt_coe, EReal.coe_lt_top]
    have hγ_anti : ∀ ⦃i j : Fin m⦄, i ≤ j → γ j ≤ γ i := by
      have hstep : ∀ k : ℕ, (hk : k + 1 < m) → γ ⟨k + 1, hk⟩ ≤ γ ⟨k, by omega⟩ := fun k hk ↦
        (hγ_strict k hk).le
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hij : i.1 ≤ j.1)
      have hj_eq : j = ⟨i.1 + d, by omega⟩ := Fin.ext hd
      rw [hj_eq]
      have hsub : ∀ k : ℕ, (hk : i.1 + k < m) → γ ⟨i.1 + k, hk⟩ ≤ γ i := by
        intro k
        induction k with
        | zero => intro hk; simp [Fin.eta]
        | succ k ih =>
          intro hk
          exact (hstep (i.1 + k) hk).trans (ih (by omega))
      exact hsub d (by omega)
    have hγ_rng : ∀ k : Fin m, γ k ∈ Icc (0 : ℝ) 1 := fun k ↦
      ⟨hγlast ▸ hγ_anti (Fin.mk_le_mk.mpr (by omega)),
        hγ0 ▸ hγ_anti (Fin.mk_le_mk.mpr (Nat.zero_le k.1))⟩
    have hγ_ne : ∀ k : ℕ, (hk : k + 1 < m) → γ ⟨k, by omega⟩ ≠ γ ⟨k + 1, hk⟩ := fun k hk ↦
      (hγ_strict k hk).ne'
    obtain ⟨hshock, hae⟩ :=
      (isShockTravelingWave_and_ae_deriv_eq_zero_iff hR isOpenInterval_univ).mpr
        ⟨hc, m, hm, a, γ, ha_strict, hI_eq, hγ_rng, hγ_ne, hγ_g, hγ_P, fun ξ _ ↦ hφ_eq ξ⟩
    have hanti : Antitone φ := by
      intro x y hxy
      rw [hφ_eq x, hφ_eq y]
      have hx_I : a 0 < (x : EReal) ∧ (x : EReal) < a (Fin.last m) := by
        rw [ha0, ham]; exact ⟨EReal.bot_lt_coe x, EReal.coe_lt_top x⟩
      have hy_I : a 0 < (y : EReal) ∧ (y : EReal) < a (Fin.last m) := by
        rw [ha0, ham]; exact ⟨EReal.bot_lt_coe y, EReal.coe_lt_top y⟩
      obtain ⟨kx, hxlo, hxhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha_strict hx_I.1 hx_I.2
      obtain ⟨ky, hylo, hyhi⟩ := exists_unique_cell_of_mem_Ioo_ereal ha_strict hy_I.1 hy_I.2
      rw [stepWaveProfile_eq_of_mem_Ioc ha_strict γ hxlo hxhi,
        stepWaveProfile_eq_of_mem_Ioc ha_strict γ hylo hyhi]
      have hkx_ky : kx ≤ ky := by
        by_contra! hlt
        have hle : ky.succ ≤ kx.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        have hlt_xy : (y : EReal) < (x : EReal) :=
          hyhi.trans_lt ((ha_strict.monotone hle).trans_lt hxlo)
        exact (EReal.coe_lt_coe_iff.mp hlt_xy).not_ge hxy
      exact hγ_anti hkx_ky
    have hlim_bot : Tendsto φ atBot (𝓝 1) := by
      have ha1_top : a ⟨1, Nat.lt_succ_of_lt hm⟩ < ⊤ :=
        (ha_strict (Fin.mk_lt_mk.mpr hm :
          (⟨1, Nat.lt_succ_of_lt hm⟩ : Fin (m + 1)) < Fin.last m)).trans_le le_top
      have ha1_bot : ⊥ < a ⟨1, Nat.lt_succ_of_lt hm⟩ :=
        (bot_le : ⊥ ≤ a 0).trans_lt (ha_strict (Fin.mk_lt_mk.mpr Nat.one_pos :
          (0 : Fin (m + 1)) < ⟨1, Nat.lt_succ_of_lt hm⟩))
      set r₁ := (a ⟨1, Nat.lt_succ_of_lt hm⟩).toReal
      refine tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨r₁ - 1, fun ξ hξ ↦ ?_⟩)
      rw [hφ_eq ξ, ← hγ0]
      have hlo : a (⟨0, hm0⟩ : Fin m).castSucc < (ξ : EReal) := by
        change a 0 < (ξ : EReal); exact ha0 ▸ EReal.bot_lt_coe ξ
      have hhi : (ξ : EReal) < a (⟨0, hm0⟩ : Fin m).succ := by
        change (ξ : EReal) < a ⟨1, Nat.lt_succ_of_lt hm⟩
        rw [← EReal.coe_toReal ha1_top.ne ha1_bot.ne', EReal.coe_lt_coe_iff]
        linarith
      exact (stepWaveProfile_eq_of_mem_Ioo ha_strict γ hlo hhi).symm
    have hlim_top : Tendsto φ atTop (𝓝 0) := by
      have hm1_top : a ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩ < ⊤ :=
        (ha_strict (Fin.mk_lt_mk.mpr hm1_lt :
          (⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩ : Fin (m + 1)) < Fin.last m)).trans_le le_top
      have hm1_bot : ⊥ < a ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩ :=
        (bot_le : ⊥ ≤ a 0).trans_lt (ha_strict (Fin.mk_lt_mk.mpr hm1_pos :
          (0 : Fin (m + 1)) < ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩))
      set r_last := (a ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩).toReal
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨r_last + 1, fun ξ hξ ↦ ?_⟩)
      rw [hφ_eq ξ, ← hγlast]
      have hlo : a (⟨m - 1, hm1_lt⟩ : Fin m).castSucc < (ξ : EReal) := by
        change a ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩ < (ξ : EReal)
        rw [← EReal.coe_toReal hm1_top.ne hm1_bot.ne', EReal.coe_lt_coe_iff]
        linarith
      have hhi : (ξ : EReal) < a (⟨m - 1, hm1_lt⟩ : Fin m).succ := by
        have hsucc : (⟨m - 1, hm1_lt⟩ : Fin m).succ = Fin.last m :=
          Fin.ext (by simp; omega)
        rw [hsucc, ham]; exact EReal.coe_lt_top ξ
      exact (stepWaveProfile_eq_of_mem_Ioo ha_strict γ hlo hhi).symm
    refine ⟨⟨⟨hshock.1, Or.inr hanti, hlim_bot, hlim_top⟩, ?_⟩, ?_⟩
    · intro hc_univ; exact hshock.2 hc_univ.continuousOn
    · simpa using hae

end

end Papers.arxiv_2604_19595
