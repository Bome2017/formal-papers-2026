module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import PaperLib.NumberTheory.Equidistribution.Discrepancy

/-!
# Definitions and Core APIs for Weak Inhomogeneous Pair Correlation

This module formalizes the foundational definitions, symmetry properties, circle-to-real bridges,
and distribution-function APIs for homogeneous, inhomogeneous, and weak inhomogeneous Poissonian
pair correlation (PPC) and equidistribution modulo one:

- **Equidistribution modulo one**: bridges `Real.IsEquidistributedModOne` to closed subintervals
  $[a, b] \subseteq [0, 1)$ and to asymptotic distribution functions on $[0, 1]$.
- **Pair correlation functions and properties**: defines `weakPairCorrFn`
  ($R_N(\gamma, s, \delta)$), `HasInhomPPC` ($\gamma$-PPC), `HasWeakInhomPPC` (weak $\gamma$-PPC),
  homogeneous `HasHomPPC` and `HasWeakHomPPC`, and their counterparts on `UnitAddCircle`
  (`circleWeakPairCorrFn`, `CircleHasInhomPPC`, `CircleHasWeakInhomPPC`), together with
  $\gamma \leftrightarrow 1 - \gamma$ symmetry and canonical unit-interval lifts via
  `AddCircle.equivIco 1 0`.
- **Local counting function and autocorrelation integral**: defines `localCountFn`
  ($F_N(t, s, \delta)$) and `localCountIntegral` ($I_N(\gamma, s, \delta)$) on `UnitAddCircle`,
  establishing measurability, integrability, and nonnegativity.
- **Distribution functions and densities**: defines `HasDistFunOnUnit`, `HasAsymptoticDistFun`,
  `IsAbsContDistFunWithDensity`, and periodic unit-interval extensions `periodicUnitExt`.

## Main declarations

- `Papers.«arxiv-2607.10773».weakPairCorrFn`, `Papers.«arxiv-2607.10773».circleWeakPairCorrFn`
- `Papers.«arxiv-2607.10773».HasInhomPPC`, `Papers.«arxiv-2607.10773».CircleHasInhomPPC`
- `Papers.«arxiv-2607.10773».HasWeakInhomPPC`, `Papers.«arxiv-2607.10773».CircleHasWeakInhomPPC`
- `Papers.«arxiv-2607.10773».HasHomPPC`, `Papers.«arxiv-2607.10773».HasWeakHomPPC`
- `Papers.«arxiv-2607.10773».localCountFn`, `Papers.«arxiv-2607.10773».localCountIntegral`
- `Papers.«arxiv-2607.10773».HasDistFunOnUnit`, `Papers.«arxiv-2607.10773».HasAsymptoticDistFun`,
  `Papers.«arxiv-2607.10773».IsAbsContDistFunWithDensity`,
  `Papers.«arxiv-2607.10773».periodicUnitExt`

## Source correspondence

- Section 1.1: `isEquidistributedModOne_iff_closed_subinterval_unit`, `HasHomPPC`,
  `HasWeakHomPPC`.
- Section 1.2 (`\eqref{IPPC}`, `\eqref{weak}`): `HasInhomPPC`, `HasWeakInhomPPC`,
  `hasWeakInhomPPC_one_sub_iff`.
- Section 2 (`\eqref{pair}`, $F_N$, $I_N$): `weakPairCorrFn`, `circleWeakPairCorrFn`,
  `localCountFn`, `localCountIntegral`.
- Section 3 (Footnote 1): `HasDistFunOnUnit`, `HasAsymptoticDistFun`,
  `IsAbsContDistFunWithDensity`, `periodicUnitExt`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2607_10773

/-! ### Equidistribution Modulo One -/

private lemma card_fract_eq_zero_of_closed_subinterval (x : ℕ → ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 →
      Tendsto
        (fun N : ℕ ↦
          (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ))
        atTop (nhds (b - a))) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = c).card : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  have heq : (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter fun n ↦ c ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ c).card : ℝ) /
        (N : ℝ)) =
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = c).card : ℝ) / (N : ℝ)) := by
    funext N; congr 2; congr 1; refine Finset.ext fun n ↦ ?_
    simp only [mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  simpa [heq] using h c c hc0 le_rfl hc1

/-- Equidistribution modulo one (`Real.IsEquidistributedModOne`) is equivalent to convergence of
empirical proportions on all closed subintervals $[a, b] \subseteq [0, 1)$, including degenerate
intervals $a = b$. -/
theorem isEquidistributedModOne_iff_closed_subinterval_unit (x : ℕ → ℝ) :
    Real.IsEquidistributedModOne x ↔
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter fun n ↦
              a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ))
          atTop (nhds (b - a)) := by
  constructor
  · intro hx a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simpa only [le_antisymm_iff, and_comm, sub_self] using
        hx.tendsto_card_fract_eq_zero a
    · exact (Real.isEquidistributedModOne_iff x).mp hx a b ha hlt hb.le
  · intro h
    rw [Real.isEquidistributedModOne_iff_Ioo]
    intro a b ha hlt hb
    rcases lt_or_eq_of_le hb with hb_lt | rfl
    · have hab := h a b ha hlt.le hb_lt
      have ha0 := card_fract_eq_zero_of_closed_subinterval x h ha (hlt.trans hb_lt)
      have hb0 := card_fract_eq_zero_of_closed_subinterval x h (ha.trans hlt.le) hb_lt
      have heq : ∀ N : ℕ,
          (((Finset.Icc 1 N).filter fun n ↦
            a < Int.fract (x n) ∧ Int.fract (x n) < b).card : ℝ) / (N : ℝ) =
          (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ) -
          (((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = a).card : ℝ) / (N : ℝ) -
          (((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = b).card : ℝ) / (N : ℝ) := by
        intro N
        rw [← sub_div, ← sub_div]
        congr 1
        have hpart :
            ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card =
            ((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (x n) ∧ Int.fract (x n) < b).card +
            ((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = a).card +
            ((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = b).card := by
          have h1 :
              ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b) =
              ((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (x n) ∧ Int.fract (x n) < b) ∪
              ((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = a) ∪
              ((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = b) := by
            refine Finset.ext fun n ↦ ?_; simp only [mem_filter, mem_union]
            constructor
            · rintro ⟨hn, hle1, hle2⟩
              rcases lt_or_eq_of_le hle1 with hgt | heq1
              · rcases lt_or_eq_of_le hle2 with hlt2 | heq2
                · exact Or.inl (Or.inl ⟨hn, hgt, hlt2⟩)
                · exact Or.inr ⟨hn, heq2⟩
              · exact Or.inl (Or.inr ⟨hn, heq1.symm⟩)
            · rintro ((⟨hn, h1, h2⟩ | ⟨hn, rfl⟩) | ⟨hn, rfl⟩)
              · exact ⟨hn, h1.le, h2.le⟩
              · exact ⟨hn, le_rfl, hlt.le⟩
              · exact ⟨hn, hlt.le, le_rfl⟩
          have hd1 : Disjoint
              ((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (x n) ∧ Int.fract (x n) < b)
              ((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = a) := by
            rw [disjoint_left]; intro n hn1 hn2
            simp only [mem_filter] at hn1 hn2; linarith
          have hd2 : Disjoint
              (((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (x n) ∧ Int.fract (x n) < b) ∪
               ((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = a))
              ((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = b) := by
            rw [disjoint_left]; intro n hn1 hn2
            simp only [mem_union, mem_filter] at hn1 hn2
            rcases hn1 with ⟨_, h1, h2⟩ | ⟨_, h1⟩ <;> linarith
          rw [h1, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
        have hpartR :
            (((Finset.Icc 1 N).filter fun n ↦
              a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) =
            (((Finset.Icc 1 N).filter fun n ↦
              a < Int.fract (x n) ∧ Int.fract (x n) < b).card : ℝ) +
            (((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = a).card : ℝ) +
            (((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = b).card : ℝ) := by
          exact_mod_cast hpart
        linarith
      simpa [heq] using (hab.sub ha0).sub hb0
    · have h0a := h 0 a le_rfl ha hlt
      have hev : ∀ᶠ N : ℕ in atTop,
          (((Finset.Icc 1 N).filter fun n ↦
            a < Int.fract (x n) ∧ Int.fract (x n) < 1).card : ℝ) / (N : ℝ) =
          1 - (((Finset.Icc 1 N).filter fun n ↦
            0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ a).card : ℝ) / (N : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hpart :
            ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ a).card +
            ((Finset.Icc 1 N).filter fun n ↦
              a < Int.fract (x n) ∧ Int.fract (x n) < 1).card = N := by
          have hc1 :
              ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ a) =
              ((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) ≤ a) := by
            refine Finset.ext fun n ↦ ?_; simp only [mem_filter]
            exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, Int.fract_nonneg _, h.2⟩⟩
          have hc2 :
              ((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (x n) ∧ Int.fract (x n) < 1) =
              ((Finset.Icc 1 N).filter fun n ↦ ¬ Int.fract (x n) ≤ a) := by
            refine Finset.ext fun n ↦ ?_; simp only [mem_filter, not_le]
            exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, Int.fract_lt_one _⟩⟩
          have hcard : (Finset.Icc 1 N).card = N := by simp
          rw [hc1, hc2, card_filter_add_card_filter_not, hcard]
        have hpartR :
            (((Finset.Icc 1 N).filter fun n ↦
              0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ a).card : ℝ) +
            (((Finset.Icc 1 N).filter fun n ↦
              a < Int.fract (x n) ∧ Int.fract (x n) < 1).card : ℝ) = (N : ℝ) := by
          exact_mod_cast hpart
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        rw [eq_sub_iff_add_eq', ← add_div, div_eq_one_iff_eq hNpos.ne', hpartR]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0a).congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Pair Correlation Functions and Properties -/

/-- The weak inhomogeneous $\gamma$-pair correlation function
$R_N(\gamma, s, \delta) =
  N^{-(2 - \delta)} \#\{1 \le m \neq n \le N : \|x_m - x_n - \gamma\| \le s / N^\delta\}$
for a real sequence $x : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def weakPairCorrFn (x : ℕ → ℝ) (γ s δ : ℝ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).offDiag.filter fun p ↦
    Real.distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ) ^ δ).card : ℝ) /
    (N : ℝ) ^ ((2 : ℝ) - δ)

/-- Definitional unfolding of `weakPairCorrFn`. -/
theorem weakPairCorrFn_def (x : ℕ → ℝ) (γ s δ : ℝ) (N : ℕ) :
    weakPairCorrFn x γ s δ N =
      (((Finset.Icc 1 N).offDiag.filter fun p ↦
        Real.distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ) ^ δ).card : ℝ) /
        (N : ℝ) ^ ((2 : ℝ) - δ) :=
  rfl

/-- `weakPairCorrFn` is always nonnegative. -/
theorem weakPairCorrFn_nonneg (x : ℕ → ℝ) (γ s δ : ℝ) (N : ℕ) :
    0 ≤ weakPairCorrFn x γ s δ N := by
  rw [weakPairCorrFn_def]
  exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `weakPairCorrFn` vanishes at $N = 0$. -/
@[simp, grind =]
theorem weakPairCorrFn_zero (x : ℕ → ℝ) (γ s δ : ℝ) :
    weakPairCorrFn x γ s δ 0 = 0 := by
  rw [weakPairCorrFn_def]
  simp

/-- Symmetry $R_N(1 - \gamma, s, \delta) = R_N(\gamma, s, \delta)$ under
$\gamma \mapsto 1 - \gamma$. -/
theorem weakPairCorrFn_one_sub (x : ℕ → ℝ) (γ s δ : ℝ) (N : ℕ) :
    weakPairCorrFn x (1 - γ) s δ N = weakPairCorrFn x γ s δ N := by
  simp only [weakPairCorrFn_def]
  congr 2
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
  · intro ⟨m, n⟩ hp
    simp only [mem_filter, mem_offDiag, Prod.swap_prod_mk] at hp ⊢
    refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, ?_⟩
    have heq : x n - x m - γ = -(x m - x n - (1 - γ)) - 1 := by ring
    rw [heq, Real.distInt_sub_one, Real.distInt_neg]
    exact hp.2
  · intro _ _ _ _ h
    exact Prod.swap_injective h
  · intro ⟨m, n⟩ hp
    refine ⟨(n, m), ?_, rfl⟩
    simp only [mem_filter, mem_offDiag] at hp ⊢
    refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, ?_⟩
    have heq : x n - x m - (1 - γ) = -(x m - x n - γ) - 1 := by ring
    rw [heq, Real.distInt_sub_one, Real.distInt_neg]
    exact hp.2

/-- The weak inhomogeneous $\gamma$-pair correlation function on the torus
$\mathbb{T} = \mathrm{UnitAddCircle}$. -/
noncomputable def circleWeakPairCorrFn (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).offDiag.filter fun p ↦
    ‖x p.1 - x p.2 - γ‖ ≤ s / (N : ℝ) ^ δ).card : ℝ) /
    (N : ℝ) ^ ((2 : ℝ) - δ)

/-- Definitional unfolding of `circleWeakPairCorrFn`. -/
theorem circleWeakPairCorrFn_def (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    circleWeakPairCorrFn x γ s δ N =
      (((Finset.Icc 1 N).offDiag.filter fun p ↦
        ‖x p.1 - x p.2 - γ‖ ≤ s / (N : ℝ) ^ δ).card : ℝ) /
        (N : ℝ) ^ ((2 : ℝ) - δ) :=
  rfl

/-- `circleWeakPairCorrFn` is always nonnegative. -/
theorem circleWeakPairCorrFn_nonneg (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    0 ≤ circleWeakPairCorrFn x γ s δ N := by
  rw [circleWeakPairCorrFn_def]
  exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `circleWeakPairCorrFn` vanishes at $N = 0$. -/
@[simp, grind =]
theorem circleWeakPairCorrFn_zero (x : ℕ → UnitAddCircle) (γ : UnitAddCircle) (s δ : ℝ) :
    circleWeakPairCorrFn x γ s δ 0 = 0 := by
  rw [circleWeakPairCorrFn_def]
  simp

/-- Symmetry $R_N(-\gamma, s, \delta) = R_N(\gamma, s, \delta)$ on `UnitAddCircle`. -/
theorem circleWeakPairCorrFn_neg_shift (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    circleWeakPairCorrFn x (-γ) s δ N = circleWeakPairCorrFn x γ s δ N := by
  simp only [circleWeakPairCorrFn_def]
  congr 2
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
  · intro ⟨m, n⟩ hp
    simp only [mem_filter, mem_offDiag, Prod.swap_prod_mk] at hp ⊢
    refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, ?_⟩
    have hn : ‖x n - x m - γ‖ = ‖x m - x n - -γ‖ := by
      rw [← norm_neg]; congr 1; abel
    rw [hn]
    exact hp.2
  · intro _ _ _ _ h
    exact Prod.swap_injective h
  · intro ⟨m, n⟩ hp
    refine ⟨(n, m), ?_, rfl⟩
    simp only [mem_filter, mem_offDiag] at hp ⊢
    refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, ?_⟩
    have hn : ‖x n - x m - -γ‖ = ‖x m - x n - γ‖ := by
      rw [← norm_neg]; congr 1; abel
    rw [hn]
    exact hp.2

/-- Bridge between `circleWeakPairCorrFn` on `UnitAddCircle` and `weakPairCorrFn` on `ℝ` via the
canonical quotient map `ℝ → UnitAddCircle`. -/
theorem circleWeakPairCorrFn_coe_real (x : ℕ → ℝ) (γ s δ : ℝ) (N : ℕ) :
    circleWeakPairCorrFn (fun n ↦ (x n : UnitAddCircle)) (γ : UnitAddCircle) s δ N =
      weakPairCorrFn x γ s δ N := by
  simp only [circleWeakPairCorrFn_def, weakPairCorrFn_def]
  congr 2; congr 1
  refine Finset.ext fun p ↦ ?_
  simp only [mem_filter, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, Real.distInt_def]

/-- Canonical lift of a sequence in `UnitAddCircle` to $[0, 1) \subseteq \mathbb{R}$. -/
noncomputable def circleLiftSeq (x : ℕ → UnitAddCircle) (n : ℕ) : ℝ :=
  (AddCircle.equivIco 1 0 (x n) : ℝ)

/-- Every term of `circleLiftSeq x` lies in $[0, 1)$. -/
theorem circleLiftSeq_mem_Ico (x : ℕ → UnitAddCircle) (n : ℕ) :
    circleLiftSeq x n ∈ Set.Ico (0 : ℝ) 1 := by
  simpa only [circleLiftSeq, zero_add] using (AddCircle.equivIco 1 0 (x n)).2

/-- Projecting `circleLiftSeq x` back to `UnitAddCircle` recovers `x`. -/
@[simp, grind =]
theorem coe_circleLiftSeq (x : ℕ → UnitAddCircle) (n : ℕ) :
    ((circleLiftSeq x n : ℝ) : UnitAddCircle) = x n :=
  AddCircle.coe_equivIco

/-- `weakPairCorrFn` of the lifted sequence `circleLiftSeq x` agrees identically with
`circleWeakPairCorrFn x`. -/
theorem weakPairCorrFn_circleLiftSeq (x : ℕ → UnitAddCircle) (γ s δ : ℝ) (N : ℕ) :
    weakPairCorrFn (circleLiftSeq x) γ s δ N =
      circleWeakPairCorrFn x (γ : UnitAddCircle) s δ N := by
  rw [← circleWeakPairCorrFn_coe_real]
  simp only [coe_circleLiftSeq]

/-- Inhomogeneous $\gamma$-Poissonian pair correlation ($\gamma$-PPC) for a real sequence
$x : \mathbb{N} \to \mathbb{R}$. -/
def HasInhomPPC (x : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).offDiag.filter fun p ↦
          Real.distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ))
      atTop (nhds (2 * s))

/-- Definitional unfolding of `HasInhomPPC`. -/
theorem hasInhomPPC_def (x : ℕ → ℝ) (γ : ℝ) :
    HasInhomPPC x γ =
      (∀ s : ℝ, 0 < s →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).offDiag.filter fun p ↦
              Real.distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ))
          atTop (nhds (2 * s))) :=
  rfl

/-- Characterization of `HasInhomPPC` in terms of `weakPairCorrFn` at $\delta = 1$. -/
theorem hasInhomPPC_iff_weakPairCorrFn_one (x : ℕ → ℝ) (γ : ℝ) :
    HasInhomPPC x γ ↔ ∀ s : ℝ, 0 < s → Tendsto (weakPairCorrFn x γ s 1) atTop (nhds (2 * s)) := by
  refine forall₂_congr fun s _ ↦ tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  simp only [weakPairCorrFn_def, Real.rpow_one, show (2 : ℝ) - 1 = 1 by norm_num]

/-- Homogeneous Poissonian pair correlation (PPC) for a real sequence
$x : \mathbb{N} \to \mathbb{R}$. -/
def HasHomPPC (x : ℕ → ℝ) : Prop :=
  HasInhomPPC x 0

/-- Definitional unfolding of `HasHomPPC`. -/
theorem hasHomPPC_def (x : ℕ → ℝ) :
    HasHomPPC x = HasInhomPPC x 0 :=
  rfl

/-- Characterization of `HasHomPPC` without shift parameter. -/
theorem hasHomPPC_iff (x : ℕ → ℝ) :
    HasHomPPC x ↔
      ∀ s : ℝ, 0 < s →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).offDiag.filter fun p ↦
              Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ))
          atTop (nhds (2 * s)) := by
  simp only [hasHomPPC_def, hasInhomPPC_def, sub_zero]

/-- Inhomogeneous $\gamma$-Poissonian pair correlation ($\gamma$-PPC) on `UnitAddCircle`. -/
def CircleHasInhomPPC (x : ℕ → UnitAddCircle) (γ : UnitAddCircle) : Prop :=
  ∀ s : ℝ, 0 < s →
    Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).offDiag.filter fun p ↦
          ‖x p.1 - x p.2 - γ‖ ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ))
      atTop (nhds (2 * s))

/-- Definitional unfolding of `CircleHasInhomPPC`. -/
theorem circleHasInhomPPC_def (x : ℕ → UnitAddCircle) (γ : UnitAddCircle) :
    CircleHasInhomPPC x γ =
      (∀ s : ℝ, 0 < s →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).offDiag.filter fun p ↦
              ‖x p.1 - x p.2 - γ‖ ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ))
          atTop (nhds (2 * s))) :=
  rfl

/-- Bridge between `CircleHasInhomPPC` and `HasInhomPPC` for real sequences. -/
theorem circleHasInhomPPC_coe_iff (x : ℕ → ℝ) (γ : ℝ) :
    CircleHasInhomPPC (fun n ↦ (x n : UnitAddCircle)) (γ : UnitAddCircle) ↔ HasInhomPPC x γ := by
  refine forall₂_congr fun s _ ↦ tendsto_congr fun N ↦ ?_
  congr 2; congr 1
  refine Finset.ext fun p ↦ ?_
  simp only [mem_filter, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, Real.distInt_def]

/-- `HasInhomPPC` of the lifted sequence `circleLiftSeq x` is equivalent to
`CircleHasInhomPPC x`. -/
theorem hasInhomPPC_circleLiftSeq_iff (x : ℕ → UnitAddCircle) (γ : ℝ) :
    HasInhomPPC (circleLiftSeq x) γ ↔ CircleHasInhomPPC x (γ : UnitAddCircle) := by
  rw [← circleHasInhomPPC_coe_iff]
  simp only [coe_circleLiftSeq]

/-- Weak inhomogeneous $\gamma$-Poissonian pair correlation (weak $\gamma$-PPC) with parameter
$\delta$ for a real sequence $x : \mathbb{N} \to \mathbb{R}$. -/
def HasWeakInhomPPC (x : ℕ → ℝ) (γ δ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → Tendsto (weakPairCorrFn x γ s δ) atTop (nhds (2 * s))

/-- Definitional unfolding of `HasWeakInhomPPC`. -/
theorem hasWeakInhomPPC_def (x : ℕ → ℝ) (γ δ : ℝ) :
    HasWeakInhomPPC x γ δ =
      (∀ s : ℝ, 0 < s → Tendsto (weakPairCorrFn x γ s δ) atTop (nhds (2 * s))) :=
  rfl

/-- Symmetry of weak inhomogeneous PPC under $\gamma \mapsto 1 - \gamma$. -/
theorem hasWeakInhomPPC_one_sub_iff (x : ℕ → ℝ) (γ δ : ℝ) :
    HasWeakInhomPPC x (1 - γ) δ ↔ HasWeakInhomPPC x γ δ := by
  refine forall₂_congr fun s _ ↦ tendsto_congr fun N ↦ ?_
  exact weakPairCorrFn_one_sub x γ s δ N

/-- Weak homogeneous Poissonian pair correlation (weak PPC) with parameter $\delta$ for a real
sequence $x : \mathbb{N} \to \mathbb{R}$. -/
def HasWeakHomPPC (x : ℕ → ℝ) (δ : ℝ) : Prop :=
  HasWeakInhomPPC x 0 δ

/-- Definitional unfolding of `HasWeakHomPPC`. -/
theorem hasWeakHomPPC_def (x : ℕ → ℝ) (δ : ℝ) :
    HasWeakHomPPC x δ = HasWeakInhomPPC x 0 δ :=
  rfl

/-- Characterization of `HasWeakHomPPC` without shift parameter. -/
theorem hasWeakHomPPC_iff (x : ℕ → ℝ) (δ : ℝ) :
    HasWeakHomPPC x δ ↔
      ∀ s : ℝ, 0 < s →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).offDiag.filter fun p ↦
              Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ δ).card : ℝ) /
              (N : ℝ) ^ ((2 : ℝ) - δ))
          atTop (nhds (2 * s)) := by
  refine forall₂_congr fun s _ ↦ tendsto_congr fun N ↦ ?_
  simp only [weakPairCorrFn_def, sub_zero]

/-- Weak inhomogeneous $\gamma$-Poissonian pair correlation (weak $\gamma$-PPC) on
`UnitAddCircle`. -/
def CircleHasWeakInhomPPC (x : ℕ → UnitAddCircle) (γ : UnitAddCircle) (δ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → Tendsto (circleWeakPairCorrFn x γ s δ) atTop (nhds (2 * s))

/-- Definitional unfolding of `CircleHasWeakInhomPPC`. -/
theorem circleHasWeakInhomPPC_def (x : ℕ → UnitAddCircle) (γ : UnitAddCircle) (δ : ℝ) :
    CircleHasWeakInhomPPC x γ δ =
      (∀ s : ℝ, 0 < s → Tendsto (circleWeakPairCorrFn x γ s δ) atTop (nhds (2 * s))) :=
  rfl

/-- Bridge between `CircleHasWeakInhomPPC` and `HasWeakInhomPPC` for real sequences. -/
theorem circleHasWeakInhomPPC_coe_iff (x : ℕ → ℝ) (γ δ : ℝ) :
    CircleHasWeakInhomPPC (fun n ↦ (x n : UnitAddCircle)) (γ : UnitAddCircle) δ ↔
      HasWeakInhomPPC x γ δ := by
  refine forall₂_congr fun s _ ↦ tendsto_congr fun N ↦ ?_
  exact circleWeakPairCorrFn_coe_real x γ s δ N

/-- `HasWeakInhomPPC` of the lifted sequence `circleLiftSeq x` is equivalent to
`CircleHasWeakInhomPPC x`. -/
theorem hasWeakInhomPPC_circleLiftSeq_iff (x : ℕ → UnitAddCircle) (γ δ : ℝ) :
    HasWeakInhomPPC (circleLiftSeq x) γ δ ↔ CircleHasWeakInhomPPC x (γ : UnitAddCircle) δ := by
  refine forall₂_congr fun s _ ↦ tendsto_congr fun N ↦ ?_
  exact weakPairCorrFn_circleLiftSeq x γ s δ N

/-! ### Local Counting Function and Autocorrelation Integral on `UnitAddCircle` -/

/-- The local counting function
$F_N(t, s, \delta) = N^{-(1 - \delta)} \#\{1 \le n \le N : \|x_n - t\| \le s / (2 N^\delta)\}$
on $\mathbb{T} = \mathrm{UnitAddCircle}$. -/
noncomputable def localCountFn (x : ℕ → UnitAddCircle) (t : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter fun n ↦
    ‖x n - t‖ ≤ s / (2 * (N : ℝ) ^ δ)).card : ℝ) /
    (N : ℝ) ^ ((1 : ℝ) - δ)

/-- Definitional unfolding of `localCountFn`. -/
theorem localCountFn_def (x : ℕ → UnitAddCircle) (t : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    localCountFn x t s δ N =
      (((Finset.Icc 1 N).filter fun n ↦
        ‖x n - t‖ ≤ s / (2 * (N : ℝ) ^ δ)).card : ℝ) /
        (N : ℝ) ^ ((1 : ℝ) - δ) :=
  rfl

/-- `localCountFn` is nonnegative. -/
theorem localCountFn_nonneg (x : ℕ → UnitAddCircle) (t : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    0 ≤ localCountFn x t s δ N := by
  rw [localCountFn_def]
  exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Representation of `localCountFn` as a sum of closed-ball indicators. -/
theorem localCountFn_eq_sum_indicator (x : ℕ → UnitAddCircle) (t : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    localCountFn x t s δ N =
      ((N : ℝ) ^ ((1 : ℝ) - δ))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N,
          (Metric.closedBall (x n) (s / (2 * (N : ℝ) ^ δ))).indicator (fun _ ↦ (1 : ℝ)) t := by
  classical
  rw [localCountFn_def, div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Set.indicator_apply, Metric.mem_closedBall, dist_comm t (x n), dist_eq_norm]

/-- `t ↦ localCountFn x t s δ N` is Borel measurable on `UnitAddCircle`. -/
theorem measurable_localCountFn (x : ℕ → UnitAddCircle) (s δ : ℝ) (N : ℕ) :
    Measurable fun t : UnitAddCircle ↦ localCountFn x t s δ N := by
  have heq : (fun t : UnitAddCircle ↦ localCountFn x t s δ N) =
      fun t ↦ ((N : ℝ) ^ ((1 : ℝ) - δ))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N,
          (Metric.closedBall (x n) (s / (2 * (N : ℝ) ^ δ))).indicator (fun _ ↦ (1 : ℝ)) t :=
    funext fun t ↦ localCountFn_eq_sum_indicator x t s δ N
  rw [heq]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun n _ ↦ ?_
  exact measurable_const.indicator measurableSet_closedBall

/-- `t ↦ localCountFn x t s δ N` is integrable on `UnitAddCircle`. -/
theorem integrable_localCountFn (x : ℕ → UnitAddCircle) (s δ : ℝ) (N : ℕ) :
    Integrable (fun t : UnitAddCircle ↦ localCountFn x t s δ N) volume := by
  refine Integrable.of_bound (measurable_localCountFn x s δ N).aestronglyMeasurable
    ((N : ℝ) / (N : ℝ) ^ ((1 : ℝ) - δ)) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (localCountFn_nonneg x t s δ N), localCountFn_def]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hle : ((Finset.Icc 1 N).filter fun n ↦ ‖x n - t‖ ≤ s / (2 * (N : ℝ) ^ δ)).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := card_filter_le _ _
      _ = N := by simp
  exact_mod_cast hle

/-- The autocorrelation integral
$I_N(\gamma, s, \delta) = \int_{\mathbb{T}} F_N(t, s, \delta) F_N(t - \gamma, s, \delta) \, dt$
on $\mathbb{T} = \mathrm{UnitAddCircle}$. -/
noncomputable def localCountIntegral (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) : ℝ :=
  ∫ t : UnitAddCircle, localCountFn x t s δ N * localCountFn x (t - γ) s δ N

/-- Definitional unfolding of `localCountIntegral`. -/
theorem localCountIntegral_def (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    localCountIntegral x γ s δ N =
      ∫ t : UnitAddCircle, localCountFn x t s δ N * localCountFn x (t - γ) s δ N :=
  rfl

/-- `localCountIntegral` is nonnegative. -/
theorem localCountIntegral_nonneg (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (s δ : ℝ) (N : ℕ) :
    0 ≤ localCountIntegral x γ s δ N := by
  rw [localCountIntegral_def]
  exact integral_nonneg fun t ↦ mul_nonneg (localCountFn_nonneg x t s δ N)
    (localCountFn_nonneg x (t - γ) s δ N)

/-! ### Distribution Functions and Densities on `[0, 1]` -/

/-- A random variable $X : \Omega \to \mathbb{R}$ has distribution function $G$ on $[0, 1]$
with respect to $\mathbb{P}$ if $\mathbb{P}(\{\omega : X(\omega) < u\}) = G(u)$ for all
$u \in [0, 1]$. -/
def HasDistFunOnUnit {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (G : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 → P.real {ω | X ω < u} = G u

/-- Definitional unfolding of `HasDistFunOnUnit`. -/
theorem hasDistFunOnUnit_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (G : ℝ → ℝ) :
    HasDistFunOnUnit X P G = (∀ u : ℝ, 0 ≤ u → u ≤ 1 → P.real {ω | X ω < u} = G u) :=
  rfl

/-- A function $G : \mathbb{R} \to \mathbb{R}$ is an asymptotic distribution function of a real
sequence $x : \mathbb{N} \to \mathbb{R}$ on $[0, 1]$ if for every $u \in [0, 1]$,
$N^{-1} \#\{1 \le n \le N : 0 \le x_n \le u\} \to G(u)$ as $N \to \infty$. -/
def HasAsymptoticDistFun (x : ℕ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ u).card : ℝ) / (N : ℝ))
      atTop (nhds (G u))

/-- Definitional unfolding of `HasAsymptoticDistFun`. -/
theorem hasAsymptoticDistFun_def (x : ℕ → ℝ) (G : ℝ → ℝ) :
    HasAsymptoticDistFun x G =
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ u).card : ℝ) / (N : ℝ))
          atTop (nhds (G u))) :=
  rfl

/-- For a sequence $x : \mathbb{N} \to \mathbb{R}$ taking values in $[0, 1)$, equidistribution
modulo one is equivalent to having the identity function $G(u) = u$ as its asymptotic distribution
function on $[0, 1]$. -/
theorem hasAsymptoticDistFun_id_iff_isEquidistributedModOne {x : ℕ → ℝ}
    (hx : ∀ n : ℕ, x n ∈ Set.Ico (0 : ℝ) 1) :
    HasAsymptoticDistFun x id ↔ Real.IsEquidistributedModOne x := by
  have hfract : ∀ n : ℕ, Int.fract (x n) = x n := fun n ↦ Int.fract_eq_self.mpr (hx n)
  constructor
  · intro hG
    rw [Real.isEquidistributedModOne_iff]
    intro a b ha hlt hb
    have hGb := hG b (ha.trans hlt.le) hb
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [hfract] using hGb
    · have hGa := hG a ha (hlt.le.trans hb)
      have ha0 : Tendsto (fun N : ℕ ↦
          (((Finset.Icc 1 N).filter fun n ↦ x n = a).card : ℝ) / (N : ℝ))
          atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let δ : ℝ := min (a / 2) (ε / 4)
        have hδ : 0 < δ := lt_min (by linarith) (by linarith)
        have haδ0 : 0 ≤ a - δ := by
          have : δ ≤ a / 2 := min_le_left _ _
          linarith
        have haδ1 : a - δ ≤ 1 := by linarith
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hGa (ε / 4) (by positivity)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hG (a - δ) haδ0 haδ1) (ε / 4) (by positivity)
        refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
        have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hN₁ N ((le_max_left _ _).trans hN))
        have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hN₂ N ((le_max_right _ _).trans hN))
        have hsub :
            ((Finset.Icc 1 N).filter fun n ↦ x n = a).card +
            ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a - δ).card ≤
            ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a).card := by
          rw [← card_union_of_disjoint]
          · refine card_le_card fun n hn ↦ ?_
            simp only [mem_union, mem_filter] at hn ⊢
            rcases hn with ⟨hn, rfl⟩ | ⟨hn, h0, hle⟩
            · exact ⟨hn, ha_pos.le, le_rfl⟩
            · exact ⟨hn, h0, by linarith⟩
          · rw [disjoint_left]; intro n hn1 hn2
            simp only [mem_filter] at hn1 hn2; linarith
        have hsubR :
            (((Finset.Icc 1 N).filter fun n ↦ x n = a).card : ℝ) +
            (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a - δ).card : ℝ) ≤
            (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a).card : ℝ) := by
          exact_mod_cast hsub
        have hnn : 0 ≤ (((Finset.Icc 1 N).filter fun n ↦ x n = a).card : ℝ) / (N : ℝ) := by
          positivity
        rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hNpos
        · simp [hε]
        · have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
          have hdiv :
              (((Finset.Icc 1 N).filter fun n ↦ x n = a).card : ℝ) / (N : ℝ) ≤
              (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a).card : ℝ) / (N : ℝ) -
              (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a - δ).card : ℝ) / (N : ℝ) := by
            rw [← sub_div]
            exact div_le_div_of_nonneg_right (by linarith) hNposR.le
          have hδ_le : δ ≤ ε / 4 := min_le_right _ _
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
          linarith
      have hdecomp : ∀ N : ℕ,
          (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ) =
          (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ b).card : ℝ) / (N : ℝ) -
          (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a).card : ℝ) / (N : ℝ) +
          (((Finset.Icc 1 N).filter fun n ↦ x n = a).card : ℝ) / (N : ℝ) := by
        intro N
        rw [← sub_div, ← add_div]
        congr 1
        have hpart :
            ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ b).card +
            ((Finset.Icc 1 N).filter fun n ↦ x n = a).card =
            ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a).card +
            ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card := by
          have hb_split :
              ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ b) =
              ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a) ∪
              ((Finset.Icc 1 N).filter fun n ↦ a < x n ∧ x n ≤ b) := by
            refine Finset.ext fun n ↦ ?_; simp only [mem_filter, mem_union]
            constructor
            · rintro ⟨hn, h0, hleb⟩
              rcases le_or_gt (x n) a with hlea | hgta
              · exact Or.inl ⟨hn, h0, hlea⟩
              · exact Or.inr ⟨hn, hgta, hleb⟩
            · rintro (⟨hn, h0, hlea⟩ | ⟨hn, hgta, hleb⟩)
              · exact ⟨hn, h0, hlea.trans hlt.le⟩
              · exact ⟨hn, ha_pos.le.trans hgta.le, hleb⟩
          have hd_b : Disjoint
              ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a)
              ((Finset.Icc 1 N).filter fun n ↦ a < x n ∧ x n ≤ b) := by
            rw [disjoint_left]; intro n hn1 hn2
            simp only [mem_filter] at hn1 hn2; linarith
          have ha_split :
              ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b) =
              ((Finset.Icc 1 N).filter fun n ↦ x n = a) ∪
              ((Finset.Icc 1 N).filter fun n ↦ a < x n ∧ x n ≤ b) := by
            refine Finset.ext fun n ↦ ?_; simp only [mem_filter, mem_union, hfract]
            constructor
            · rintro ⟨hn, hlea, hleb⟩
              rcases eq_or_lt_of_le hlea with heq | hgta
              · exact Or.inl ⟨hn, heq.symm⟩
              · exact Or.inr ⟨hn, hgta, hleb⟩
            · rintro (⟨hn, rfl⟩ | ⟨hn, hgta, hleb⟩)
              · exact ⟨hn, le_rfl, hlt.le⟩
              · exact ⟨hn, hgta.le, hleb⟩
          have hd_a : Disjoint
              ((Finset.Icc 1 N).filter fun n ↦ x n = a)
              ((Finset.Icc 1 N).filter fun n ↦ a < x n ∧ x n ≤ b) := by
            rw [disjoint_left]; intro n hn1 hn2
            simp only [mem_filter] at hn1 hn2; linarith
          rw [hb_split, card_union_of_disjoint hd_b, ha_split, card_union_of_disjoint hd_a]
          omega
        have hpartR :
            (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ b).card : ℝ) +
            (((Finset.Icc 1 N).filter fun n ↦ x n = a).card : ℝ) =
            (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a).card : ℝ) +
            (((Finset.Icc 1 N).filter fun n ↦
              a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) := by
          exact_mod_cast hpart
        linarith
      simpa [hdecomp, id_eq] using (hGb.sub hGa).add ha0
  · intro hx u hu0 hu1
    have h0 := (Real.isEquidistributedModOne_iff x).mp hx 0 u le_rfl
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · have hemp : ∀ N : ℕ,
          (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ 0).card : ℝ) / (N : ℝ) =
          (((Finset.Icc 1 N).filter fun n ↦ Int.fract (x n) = 0).card : ℝ) / (N : ℝ) := by
        intro N; congr 2; congr 1; refine Finset.ext fun n ↦ ?_
        simp only [mem_filter, hfract]
        exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
      simpa [hemp] using hx.tendsto_card_fract_eq_zero 0
    · simpa [hfract] using h0 hu_pos hu1

/-- A function $G : \mathbb{R} \to \mathbb{R}$ is an absolutely continuous distribution function
on $[0, 1]$ with density $g : \mathbb{R} \to \mathbb{R}$ if $g$ is nonnegative on $[0, 1]$,
integrable on $[0, 1]$, has total integral $1$ over $[0, 1]$, and satisfies
$G(u) = \int_0^u g(t)\,dt$ for all $u \in [0, 1]$. -/
def IsAbsContDistFunWithDensity (G g : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧
  IntegrableOn g (Set.Icc (0 : ℝ) 1) ∧
  (∫ t in (0 : ℝ)..1, g t) = 1 ∧
  ∀ u ∈ Set.Icc (0 : ℝ) 1, G u = ∫ t in (0 : ℝ)..u, g t

/-- Definitional unfolding of `IsAbsContDistFunWithDensity`. -/
theorem isAbsContDistFunWithDensity_def (G g : ℝ → ℝ) :
    IsAbsContDistFunWithDensity G g =
      ((∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧
       IntegrableOn g (Set.Icc (0 : ℝ) 1) ∧
       (∫ t in (0 : ℝ)..1, g t) = 1 ∧
       ∀ u ∈ Set.Icc (0 : ℝ) 1, G u = ∫ t in (0 : ℝ)..u, g t) :=
  rfl

/-- The $1$-periodic extension $x \mapsto g(\{x\})$ of a function $g : \mathbb{R} \to \mathbb{R}$
from $[0, 1)$ to $\mathbb{R}$. -/
noncomputable def periodicUnitExt (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (Int.fract x)

/-- Definitional unfolding of `periodicUnitExt`. -/
theorem periodicUnitExt_def (g : ℝ → ℝ) (x : ℝ) :
    periodicUnitExt g x = g (Int.fract x) :=
  rfl

/-- On $[0, 1)$, `periodicUnitExt g` coincides with `g`. -/
theorem periodicUnitExt_eq_of_mem_Ico (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    periodicUnitExt g x = g x := by
  rw [periodicUnitExt_def, Int.fract_eq_self.mpr hx]

/-- `periodicUnitExt g` is periodic with period $1$. -/
theorem periodicUnitExt_periodic (g : ℝ → ℝ) :
    Function.Periodic (periodicUnitExt g) 1 := by
  intro x
  simp only [periodicUnitExt_def]
  have h1 : Int.fract (x + 1) = Int.fract x := by
    simpa only [Int.cast_one] using Int.fract_add_intCast x 1
  rw [h1]

/-- Over $[0, 1]$, the autocorrelation integral of `periodicUnitExt g` equals
$\int_0^1 g(x) g(\{x + \gamma\})\,dx$. -/
theorem integral_periodicUnitExt_mul (g : ℝ → ℝ) (γ : ℝ) :
    (∫ x in (0 : ℝ)..1, periodicUnitExt g x * periodicUnitExt g (x + γ)) =
      ∫ x in (0 : ℝ)..1, g x * g (Int.fract (x + γ)) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hne1 hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, lt_of_le_of_ne hx.2 hne1⟩
  rw [periodicUnitExt_eq_of_mem_Ico g hx', periodicUnitExt_def]

end Papers.arxiv_2607_10773
