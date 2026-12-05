module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.Model

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Full-Support Interaction Functions and Memory Weight Dynamics

Formalizes Section 3.1 (`Interaction functions with full support` / `Memory weight dynamics`) of
Nugent, Calatayud Fernández, and Gomes (`arXiv:2602.03738v1`), covering the boundary case
$\phi(2) = 0$, strict positivity persistence into $(-1, 1)$ under strong connectivity,
Assumption 3.1 (`FullSupportInteraction`), consensus under edge-creating weight dynamics
(Proposition 3.1), consensus and convergence to a complete graph with weight $\phi(0)$ under
memory weight dynamics (Corollary 3.1 and Remark 3.1), and the explicit Motsch–Tadmor exponential
diameter decay bound under memory weight dynamics (Proposition 3.2).

## Main declarations

- `boundary_opinions_stationary`: stationarity of extreme opinions in $\{-1, 1\}$ and two-branch
  weight ODEs when $\phi(2) = 0$ (`main.tex:134-141`).
- `interior_entry_of_stronglyConnected`: immediate entry of all opinions into $(-1, 1)$ when at
  least one initial opinion lies in $(-1, 1)$ and $w(0)$ is strongly connected (`main.tex:143`).
- `fullSupportInteraction_after_time_of_interior`: positive uniform lower bound on
  $\phi(x_j(t) - x_i(t))$ for all $t \ge t_1 > 0$ when $\phi > 0$ on $(-2, 2)$ and some
  $x_i(0) \in (-1, 1)$ (`main.tex:143-145`).
- `FullSupportInteraction`: uniform positive lower bound $\phi(r) > c_\phi > 0$ on $[-2, 2]$
  (`Assumption: phi > c`, `main.tex:147-149`).
- `weight_eventually_pos_of_edgeCreating`: eventual uniform positivity $w_{ij}(t) \ge w^* > 0$
  ($i \ne j$) under the hypotheses of Proposition 3.1 (`main.tex:177, 210-212`).
- `consensus_of_edgeCreatingDynamics`: consensus when $f^+(w)_{ij} > c_f > 0$ on
  $\mathcal{W}_{ij}^0$ (Proposition 3.1, `main.tex:157-196`).
- `consensus_and_full_network_of_memory`: consensus and $w_{ij}(t) \to \phi(0)$ ($i \ne j$) under
  memory weight dynamics (Corollary 3.1, `main.tex:200-208`).
- `interaction_tendsto_phi_zero_of_edgeCreating`: $\phi(x_j(t) - x_i(t)) \to \phi(0)$ under
  Proposition 3.1 (Remark 3.1, `main.tex:210-212`).
- `exists_edgeCreating_weight_not_tendsto_phi_zero`: explicit $N = 2$ edge-creating witness with
  $x_i(t) \to 0$ and $\phi(0) = 1/2$ while $w_{01}(t) \equiv 3/4 \not\to \phi(0)$
  (Remark 3.1, `main.tex:210-212`).
- `diameter_bound_of_memory`: $D(t) \le \exp(-c^2(t + e^{-t} - 1)) D(0)$ under memory weight
  dynamics (Proposition 3.2, `main.tex:214-226`).

## Source correspondence

- `main.tex`: Section 3 (`Section: Full support`, lines 130–151)
  and Subsection 3.1 (`Memory weight dynamics`, lines 153–229), including boundary and interior
  analysis (lines 134–145), `Assumption: phi > c` (lines 147–149), Proposition 3.1
  (`Prop: edge creating dynamics`, lines 157–196), Corollary 3.1
  (`Cor: Exp, memory weight dynamics`, lines 200–208), Remark 3.1 (lines 210–212), and
  Proposition 3.2 (lines 214–226).

## Formalization Notes

- None in Section 3.1; see `Papers/arxiv_2602_03738/ErrataCounterexamples.lean` for counterexamples
  to statements in Sections 3.2 and 4.1.
-/

open Filter MeasureTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2602_03738

public section

/-- Uniform strict positivity $\phi(r) > c_\phi > 0$ for all $r \in [-2, 2]$
(`Assumption: phi > c`, `main.tex:147-149`). -/
def FullSupportInteraction (φ : ℝ → ℝ) (c_φ : ℝ) : Prop :=
  0 < c_φ ∧ ∀ r ∈ Set.Icc (-2 : ℝ) 2, c_φ < φ r

theorem fullSupportInteraction_def (φ : ℝ → ℝ) (c_φ : ℝ) :
    FullSupportInteraction φ c_φ ↔ 0 < c_φ ∧ ∀ r ∈ Set.Icc (-2 : ℝ) 2, c_φ < φ r :=
  Iff.rfl

@[simp]
theorem fullSupportInteraction_iff {φ : ℝ → ℝ} {c_φ : ℝ} :
    FullSupportInteraction φ c_φ ↔ 0 < c_φ ∧ ∀ r ∈ Set.Icc (-2 : ℝ) 2, c_φ < φ r :=
  Iff.rfl

private lemma antitoneOn_of_liminf_subseq {a : ℝ} {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Ici a))
    (hsub : ∀ s ≥ a, ∃ (u : ℕ → ℝ) (g : ℝ → ℝ) (d : ℝ),
      (∀ k, s < u k) ∧ Tendsto u atTop (𝓝 s) ∧ g s = F s ∧
      (∃ᶠ k in atTop, F (u k) = g (u k)) ∧ HasDerivAt g d s ∧ d ≤ 0) :
    AntitoneOn F (Set.Ici a) := by
  intro x hx y hy hxy
  have hcont_xy : ContinuousOn F (Set.Icc x y) :=
    hcont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hx))
  have hlim : ∀ s ∈ Set.Ico x y, ∀ r : ℝ, (0 : ℝ) < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (F z - F s) < r := by
    intro s hs r hr
    obtain ⟨u, g, d, hu_gt, hu_tendsto, hgs, hfreq_eq, hg_deriv, hd_np⟩ :=
      hsub s (le_trans hx hs.1)
    have hu_nhds : Tendsto u atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall hu_gt)
    have hslopes : Tendsto (fun k => (u k - s)⁻¹ * (g (u k) - g s)) atTop (𝓝 d) := by
      have hcomp := hg_deriv.tendsto_slope_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k => u k - s)
          (by simpa using hu_tendsto.sub_const s)
          (Eventually.of_forall fun k => ne_of_gt (sub_pos.mpr (hu_gt k))))
      convert hcomp using 1
      ext k; simp [smul_eq_mul, add_sub_cancel]
    have hev_lt : ∀ᶠ k in atTop, (u k - s)⁻¹ * (g (u k) - g s) < r :=
      hslopes.eventually (Iio_mem_nhds (lt_of_le_of_lt hd_np hr))
    refine hu_nhds.frequently ((hfreq_eq.and_eventually hev_lt).mono fun k ⟨hk, hlt⟩ => ?_)
    rwa [hk, ← hgs]
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (K := 0) (ε := 0) hcont_xy hlim le_rfl
    (fun s _ => by simp) y ⟨hxy, le_rfl⟩
  have hzero : gronwallBound (F x) 0 0 (y - x) = F x := by rw [gronwallBound_K0]; dsimp only; ring
  rwa [hzero] at hgron

private lemma antitoneOn_of_hasDerivAt_nonpos {a : ℝ} {F : ℝ → ℝ}
    (hderiv : ∀ s ≥ a, ∃ d ≤ (0 : ℝ), HasDerivAt F d s) :
    AntitoneOn F (Set.Ici a) := by
  refine antitoneOn_of_liminf_subseq
    (fun s hs => let ⟨_, _, hd⟩ := hderiv s hs; hd.continuousAt.continuousWithinAt)
    (fun s hs => ?_)
  obtain ⟨u, _, hu_gt, hu_tendsto⟩ := exists_seq_strictAnti_tendsto s
  obtain ⟨d, hd_np, hd⟩ := hderiv s hs
  exact ⟨u, F, d, hu_gt, hu_tendsto, rfl, (Eventually.of_forall fun _ => rfl).frequently, hd, hd_np⟩

private lemma tendsto_slope_right_of_hasDerivAt {g : ℝ → ℝ} {d s₀ : ℝ}
    (hd : HasDerivAt g d s₀) :
    Tendsto (fun s => (s - s₀)⁻¹ * (g s - g s₀)) (𝓝[>] s₀) (𝓝 d) := by
  have hsub : Tendsto (fun s : ℝ => s - s₀) (𝓝[>] s₀) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 s₀) (𝓝 s₀)).sub_const s₀).mono_left
      nhdsWithin_le_nhds
  have hcomp := hd.tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ => s - s₀) hsub
      (eventually_nhdsWithin_of_forall fun s (hs : s₀ < s) => sub_pos.mpr hs))
  convert hcomp using 1
  ext s; simp [smul_eq_mul, add_sub_cancel]

private lemma tendsto_slope_left_of_hasDerivAt {g : ℝ → ℝ} {d s₀ : ℝ}
    (hd : HasDerivAt g d s₀) :
    Tendsto (fun s => (s - s₀)⁻¹ * (g s - g s₀)) (𝓝[<] s₀) (𝓝 d) := by
  have hsub : Tendsto (fun s : ℝ => s - s₀) (𝓝[<] s₀) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 s₀) (𝓝 s₀)).sub_const s₀).mono_left
      nhdsWithin_le_nhds
  have hcomp := hd.tendsto_slope_zero_left.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ => s - s₀) hsub
      (eventually_nhdsWithin_of_forall fun s (hs : s < s₀) => sub_lt_zero.mpr hs))
  convert hcomp using 1
  ext s; simp [smul_eq_mul, add_sub_cancel]

/-- Boundary case $\phi(2) = 0$ with all initial opinions in $\{-1, 1\}$: all opinions remain
stationary at $x_i(0)$ and edge weights satisfy the two-branch ODEs (`main.tex:134-141`). -/
theorem boundary_opinions_stationary {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hx0 : ∀ i : Fin N, x 0 i ∈ ({-1, 1} : Set ℝ))
    (hφ2 : φ 2 = 0) :
    (∀ t ≥ (0 : ℝ), ∀ i : Fin N, x t i = x 0 i) ∧
    (∀ t ≥ (0 : ℝ), ∀ i j : Fin N, i ≠ j → x 0 i = x 0 j →
      HasDerivAt (fun s => w s i j) (φ 0 * fPlus (w t) i j - (1 - φ 0) * fMinus (w t) i j) t) ∧
    (∀ t ≥ (0 : ℝ), ∀ i j : Fin N, i ≠ j → x 0 i ≠ x 0 j →
      HasDerivAt (fun s => w s i j) (- fMinus (w t) i j) t) := by
  have hφm2 : φ (-2) = 0 := by rw [hstd.phi_symm 2 (by norm_num), hφ2]
  have hzero_rhs : ∀ i j : Fin N, φ (x 0 j - x 0 i) * (x 0 j - x 0 i) = 0 := by
    intro i j
    rcases hx0 i with hi | hi <;> rcases hx0 j with hj | hj
    · rw [hi, hj]; norm_num
    · rw [hi, hj]; norm_num [hφ2]
    · rw [hi, hj]; norm_num [hφm2]
    · rw [hi, hj]; norm_num
  have hstat : ∀ t ≥ (0 : ℝ), ∀ i : Fin N, x t i = x 0 i := by
    obtain ⟨Lφ, hlip⟩ := hstd.phi_lipschitz
    set C : ℝ := 6 * (2 * (Lφ : ℝ) + 1) * (N : ℝ)
    set V : ℝ → ℝ := fun s => ∑ i : Fin N, (x s i - x 0 i) ^ 2
    have hanti : AntitoneOn (fun s => V s * Real.exp (-C * s)) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivAt_nonpos fun s hs => ?_
      have hV_d : HasDerivAt V
          (∑ i : Fin N, 2 * (x s i - x 0 i) * ((1 / degree (w s) i) *
            ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i))) s :=
        HasDerivAt.fun_sum fun i _ => by
          have hi := (htraj.hasDerivAt_opinion_sum_univ hs i).sub_const (x 0 i)
          convert hi.fun_mul hi using 1
          · ext u; ring
          · ring
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (-C * u)) (-C * Real.exp (-C * s)) s := by
        convert (hasDerivAt_const_mul (-C)).exp using 1
        ring
      set dV := ∑ i : Fin N, 2 * (x s i - x 0 i) * ((1 / degree (w s) i) *
        ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i))
      refine ⟨dV * Real.exp (-C * s) + V s * (-C * Real.exp (-C * s)), ?_, hV_d.mul hexp⟩
      have hdV_le : dV ≤ C * V s := by
        have hterm : ∀ i : Fin N, 2 * (x s i - x 0 i) * ((1 / degree (w s) i) *
            ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i)) ≤
            3 * (2 * (Lφ : ℝ) + 1) *
              ∑ j : Fin N, ((x s i - x 0 i) ^ 2 + (x s j - x 0 j) ^ 2) := by
          intro i
          have hdeg := degree_ge_one (htraj.weight_mem_box s hs) (htraj.diag_eq_one s hs) i
          have hinv : 1 / degree (w s) i ≤ 1 := by rw [div_le_one (by linarith)]; exact hdeg
          have hsum_bnd : |∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i)| ≤
              (2 * (Lφ : ℝ) + 1) * ∑ j : Fin N, (|x s i - x 0 i| + |x s j - x 0 j|) := by
            have hrew : ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i) =
                ∑ j : Fin N, w s i j * (φ (x s j - x s i) * (x s j - x s i) -
                  φ (x 0 j - x 0 i) * (x 0 j - x 0 i)) :=
              Finset.sum_congr rfl fun j _ => by rw [hzero_rhs i j, sub_zero, mul_assoc]
            rw [hrew, Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (htraj.weight_mem_box s hs i j).1]
            have ha := htraj.opinion_diff_mem_Icc hs i j
            have hb := htraj.opinion_diff_mem_Icc le_rfl i j
            have h1 : |φ (x s j - x s i) - φ (x 0 j - x 0 i)| ≤
                (Lφ : ℝ) * |(x s j - x s i) - (x 0 j - x 0 i)| := by
              have hd := hlip.dist_le_mul _ ha _ hb
              rwa [Real.dist_eq, Real.dist_eq] at hd
            have h2 : |φ (x 0 j - x 0 i)| ≤ 1 := by
              rw [abs_of_nonneg (hstd.phi_range _ hb).1]; exact (hstd.phi_range _ hb).2
            have hdiff : |(x s j - x s i) - (x 0 j - x 0 i)| ≤
                |x s i - x 0 i| + |x s j - x 0 j| := by
              have : (x s j - x s i) - (x 0 j - x 0 i) =
                  (x s j - x 0 j) - (x s i - x 0 i) := by ring
              rw [this, add_comm]; exact abs_sub _ _
            have hsplit : φ (x s j - x s i) * (x s j - x s i) -
                φ (x 0 j - x 0 i) * (x 0 j - x 0 i) =
                (φ (x s j - x s i) - φ (x 0 j - x 0 i)) * (x s j - x s i) +
                  φ (x 0 j - x 0 i) * ((x s j - x s i) - (x 0 j - x 0 i)) := by ring
            have hphi_mul : |φ (x s j - x s i) * (x s j - x s i) -
                φ (x 0 j - x 0 i) * (x 0 j - x 0 i)| ≤
                (2 * (Lφ : ℝ) + 1) * (|x s i - x 0 i| + |x s j - x 0 j|) := by
              rw [hsplit]
              calc |(φ (x s j - x s i) - φ (x 0 j - x 0 i)) * (x s j - x s i) +
                      φ (x 0 j - x 0 i) * ((x s j - x s i) - (x 0 j - x 0 i))|
                  ≤ |(φ (x s j - x s i) - φ (x 0 j - x 0 i)) * (x s j - x s i)| +
                      |φ (x 0 j - x 0 i) * ((x s j - x s i) - (x 0 j - x 0 i))| := abs_add_le _ _
                _ = |φ (x s j - x s i) - φ (x 0 j - x 0 i)| * |x s j - x s i| +
                      |φ (x 0 j - x 0 i)| * |(x s j - x s i) - (x 0 j - x 0 i)| := by
                    rw [abs_mul, abs_mul]
                _ ≤ ((Lφ : ℝ) * (|x s i - x 0 i| + |x s j - x 0 j|)) * 2 +
                      1 * (|x s i - x 0 i| + |x s j - x 0 j|) := by
                    have h1' : |φ (x s j - x s i) - φ (x 0 j - x 0 i)| ≤
                        (Lφ : ℝ) * (|x s i - x 0 i| + |x s j - x 0 j|) :=
                      h1.trans (mul_le_mul_of_nonneg_left hdiff (NNReal.coe_nonneg Lφ))
                    have ha_abs : |x s j - x s i| ≤ 2 := abs_le.mpr ha
                    gcongr
                _ = (2 * (Lφ : ℝ) + 1) * (|x s i - x 0 i| + |x s j - x 0 j|) := by ring
            calc w s i j * |φ (x s j - x s i) * (x s j - x s i) -
                    φ (x 0 j - x 0 i) * (x 0 j - x 0 i)|
                ≤ 1 * ((2 * (Lφ : ℝ) + 1) * (|x s i - x 0 i| + |x s j - x 0 j|)) := by
                  gcongr; exact (htraj.weight_mem_box s hs i j).2
              _ = (2 * (Lφ : ℝ) + 1) * (|x s i - x 0 i| + |x s j - x 0 j|) := one_mul _
          have hquad : 2 * |x s i - x 0 i| *
              ∑ j : Fin N, (|x s i - x 0 i| + |x s j - x 0 j|) ≤
              3 * ∑ j : Fin N, ((x s i - x 0 i) ^ 2 + (x s j - x 0 j) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : |x s i - x 0 i| ^ 2 = (x s i - x 0 i) ^ 2 := sq_abs _
            have h2 : |x s j - x 0 j| ^ 2 = (x s j - x 0 j) ^ 2 := sq_abs _
            nlinarith [sq_nonneg (|x s i - x 0 i| - |x s j - x 0 j|), sq_nonneg (x s j - x 0 j)]
          have hdeg_nn : 0 ≤ 1 / degree (w s) i := div_nonneg zero_le_one (by linarith)
          calc 2 * (x s i - x 0 i) * ((1 / degree (w s) i) *
                  ∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i))
              ≤ 2 * |x s i - x 0 i| * ((1 / degree (w s) i) *
                  |∑ j : Fin N, w s i j * φ (x s j - x s i) * (x s j - x s i)|) := by
                refine (le_abs_self _).trans ?_
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hdeg_nn]
            _ ≤ 2 * |x s i - x 0 i| * (1 * ((2 * (Lφ : ℝ) + 1) *
                  ∑ j : Fin N, (|x s i - x 0 i| + |x s j - x 0 j|))) := by gcongr
            _ ≤ (2 * (Lφ : ℝ) + 1) *
                  (3 * ∑ j : Fin N, ((x s i - x 0 i) ^ 2 + (x s j - x 0 j) ^ 2)) := by
                have hL_nn : (0 : ℝ) ≤ 2 * (Lφ : ℝ) + 1 := by positivity
                nlinarith [mul_le_mul_of_nonneg_left hquad hL_nn]
            _ = 3 * (2 * (Lφ : ℝ) + 1) *
                  ∑ j : Fin N, ((x s i - x 0 i) ^ 2 + (x s j - x 0 j) ^ 2) := by ring
        calc dV ≤ ∑ i : Fin N, 3 * (2 * (Lφ : ℝ) + 1) *
                ∑ j : Fin N, ((x s i - x 0 i) ^ 2 + (x s j - x 0 j) ^ 2) :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = C * V s := by
              simp only [← Finset.mul_sum, V, C]
              have hdbl : ∑ i : Fin N, ∑ j : Fin N, ((x s i - x 0 i) ^ 2 + (x s j - x 0 j) ^ 2) =
                  2 * (N : ℝ) * ∑ i : Fin N, (x s i - x 0 i) ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
                ring
              rw [hdbl]; ring
      have hexp_pos : 0 < Real.exp (-C * s) := Real.exp_pos _
      nlinarith
    intro t ht i
    have hV0 : V 0 = 0 := by simp [V]
    have hle := hanti le_rfl ht ht
    simp only [mul_zero, Real.exp_zero, mul_one, hV0] at hle
    have hV_np : V t ≤ 0 := nonpos_of_mul_nonpos_left hle (Real.exp_pos _)
    have hterm_np : (x t i - x 0 i) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (x t j - x 0 j)) (Finset.mem_univ i)).trans hV_np
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hterm_np (sq_nonneg _)))
  refine ⟨hstat, ?_, ?_⟩
  · intro t ht i j hij heq
    have hd := htraj.hasDerivAt_weight t ht i j hij
    rwa [hstat t ht j, hstat t ht i, heq, sub_self] at hd
  · intro t ht i j hij hne
    have hd := htraj.hasDerivAt_weight t ht i j hij
    rw [hstat t ht j, hstat t ht i] at hd
    have hφ0 : φ (x 0 j - x 0 i) = 0 := by
      rcases hx0 i with hi | hi <;> rcases hx0 j with hj | hj
      · exact absurd (hi.trans hj.symm) hne
      · rw [hi, hj]; norm_num [hφ2]
      · rw [hi, hj]; norm_num [hφm2]
      · exact absurd (hi.trans hj.symm) hne
    rw [hφ0] at hd; simpa using hd

private lemma opinion_add_one_lower_bound {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_range : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (k : Fin N) :
    Real.exp (-(N : ℝ) * (t - t₀)) * (x t₀ k + 1) ≤ x t k + 1 := by
  have hanti : AntitoneOn (fun s => -(x s k + 1) * Real.exp ((N : ℝ) * s)) (Set.Ici t₀) := by
    refine antitoneOn_of_hasDerivAt_nonpos fun s hs => ?_
    have hs0 : 0 ≤ s := le_trans ht₀ hs
    set d := (1 / degree (w s) k) *
      ∑ j : Fin N, w s k j * φ (x s j - x s k) * (x s j - x s k)
    have hexp : HasDerivAt (fun u : ℝ => Real.exp ((N : ℝ) * u))
        ((N : ℝ) * Real.exp ((N : ℝ) * s)) s := by
      convert (hasDerivAt_const_mul (N : ℝ)).exp using 1
      ring
    refine ⟨(-d) * Real.exp ((N : ℝ) * s) + (-(x s k + 1)) * ((N : ℝ) * Real.exp ((N : ℝ) * s)), ?_,
      ((htraj.hasDerivAt_opinion_sum_univ hs0 k).add_const 1).neg.mul hexp⟩
    have hdeg := degree_ge_one (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) k
    have hinv_le : 1 / degree (w s) k ≤ 1 := by rw [div_le_one (by linarith)]; exact hdeg
    have hsum : ∑ j : Fin N, w s k j * φ (x s j - x s k) * (x s j - x s k) ≥
        (N : ℝ) * (-(x s k + 1)) := by
      have h1 : ∑ j : Fin N, w s k j * φ (x s j - x s k) * (x s j - x s k) ≥
          ∑ _j : Fin N, (-(x s k + 1)) := Finset.sum_le_sum fun j _ => by
        have hcn : 0 ≤ w s k j * φ (x s j - x s k) :=
          mul_nonneg (htraj.weight_mem_box s hs0 k j).1
            (hφ_range _ (htraj.opinion_diff_mem_Icc hs0 k j)).1
        have hcl : w s k j * φ (x s j - x s k) ≤ 1 :=
          (mul_le_mul (htraj.weight_mem_box s hs0 k j).2
            (hφ_range _ (htraj.opinion_diff_mem_Icc hs0 k j)).2
            (hφ_range _ (htraj.opinion_diff_mem_Icc hs0 k j)).1 zero_le_one).trans_eq
            (one_mul 1)
        have hnp : -(x s k + 1) ≤ 0 := by linarith [(htraj.opinion_mem_Icc s hs0 k).1]
        calc -(x s k + 1) = 1 * (-(x s k + 1)) := (one_mul _).symm
          _ ≤ (w s k j * φ (x s j - x s k)) * (-(x s k + 1)) := mul_le_mul_of_nonpos_right hcl hnp
          _ ≤ (w s k j * φ (x s j - x s k)) * (x s j - x s k) :=
              mul_le_mul_of_nonneg_left (by linarith [(htraj.opinion_mem_Icc s hs0 j).1]) hcn
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hnp : (N : ℝ) * (-(x s k + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N)
        (by linarith [(htraj.opinion_mem_Icc s hs0 k).1])
    have hd_ge : (N : ℝ) * (-(x s k + 1)) ≤ d := by
      calc (N : ℝ) * (-(x s k + 1)) = 1 * ((N : ℝ) * (-(x s k + 1))) := (one_mul _).symm
        _ ≤ (1 / degree (w s) k) * ((N : ℝ) * (-(x s k + 1))) :=
            mul_le_mul_of_nonpos_right hinv_le hnp
        _ ≤ d := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hexp_pos : 0 < Real.exp ((N : ℝ) * s) := Real.exp_pos _
    nlinarith
  have hle := hanti le_rfl ht ht
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(N : ℝ) * t)))
  have h1 : Real.exp (-(N : ℝ) * t) * (-(x t k + 1) * Real.exp ((N : ℝ) * t)) = -(x t k + 1) := by
    rw [mul_comm (-(x t k + 1)), ← mul_assoc, ← Real.exp_add]
    have : -(N : ℝ) * t + (N : ℝ) * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have h2 : Real.exp (-(N : ℝ) * t) * (-(x t₀ k + 1) * Real.exp ((N : ℝ) * t₀)) =
      -(Real.exp (-(N : ℝ) * (t - t₀)) * (x t₀ k + 1)) := by
    rw [mul_comm (-(x t₀ k + 1)), ← mul_assoc, ← Real.exp_add]
    have : -(N : ℝ) * t + (N : ℝ) * t₀ = -(N : ℝ) * (t - t₀) := by ring
    rw [this]; ring
  linarith

private lemma one_sub_opinion_lower_bound {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_range : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (k : Fin N) :
    Real.exp (-(N : ℝ) * (t - t₀)) * (1 - x t₀ k) ≤ 1 - x t k := by
  have hanti : AntitoneOn (fun s => -(1 - x s k) * Real.exp ((N : ℝ) * s)) (Set.Ici t₀) := by
    refine antitoneOn_of_hasDerivAt_nonpos fun s hs => ?_
    have hs0 : 0 ≤ s := le_trans ht₀ hs
    set d := (1 / degree (w s) k) *
      ∑ j : Fin N, w s k j * φ (x s j - x s k) * (x s j - x s k)
    have hexp : HasDerivAt (fun u : ℝ => Real.exp ((N : ℝ) * u))
        ((N : ℝ) * Real.exp ((N : ℝ) * s)) s := by
      convert (hasDerivAt_const_mul (N : ℝ)).exp using 1
      ring
    have hd_sub : HasDerivAt (fun u => -(1 - x u k)) d s := by
      convert ((htraj.hasDerivAt_opinion_sum_univ hs0 k).const_sub 1).neg using 1
      exact (neg_neg d).symm
    refine ⟨d * Real.exp ((N : ℝ) * s) + (-(1 - x s k)) * ((N : ℝ) * Real.exp ((N : ℝ) * s)), ?_,
      hd_sub.mul hexp⟩
    have hdeg := degree_ge_one (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) k
    have hinv_le : 1 / degree (w s) k ≤ 1 := by rw [div_le_one (by linarith)]; exact hdeg
    have hsum : ∑ j : Fin N, w s k j * φ (x s j - x s k) * (x s j - x s k) ≤
        (N : ℝ) * (1 - x s k) := by
      have h1 : ∑ j : Fin N, w s k j * φ (x s j - x s k) * (x s j - x s k) ≤
          ∑ _j : Fin N, (1 - x s k) := Finset.sum_le_sum fun j _ => by
        have hcn : 0 ≤ w s k j * φ (x s j - x s k) :=
          mul_nonneg (htraj.weight_mem_box s hs0 k j).1
            (hφ_range _ (htraj.opinion_diff_mem_Icc hs0 k j)).1
        have hcl : w s k j * φ (x s j - x s k) ≤ 1 :=
          (mul_le_mul (htraj.weight_mem_box s hs0 k j).2
            (hφ_range _ (htraj.opinion_diff_mem_Icc hs0 k j)).2
            (hφ_range _ (htraj.opinion_diff_mem_Icc hs0 k j)).1 zero_le_one).trans_eq
            (one_mul 1)
        have hnn : 0 ≤ 1 - x s k := by linarith [(htraj.opinion_mem_Icc s hs0 k).2]
        calc (w s k j * φ (x s j - x s k)) * (x s j - x s k)
            ≤ (w s k j * φ (x s j - x s k)) * (1 - x s k) :=
              mul_le_mul_of_nonneg_left (by linarith [(htraj.opinion_mem_Icc s hs0 j).2]) hcn
          _ ≤ 1 * (1 - x s k) := mul_le_mul_of_nonneg_right hcl hnn
          _ = 1 - x s k := one_mul _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hnn : 0 ≤ (N : ℝ) * (1 - x s k) :=
      mul_nonneg (Nat.cast_nonneg N) (by linarith [(htraj.opinion_mem_Icc s hs0 k).2])
    have hd_le : d ≤ (N : ℝ) * (1 - x s k) := by
      calc d ≤ (1 / degree (w s) k) * ((N : ℝ) * (1 - x s k)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 * ((N : ℝ) * (1 - x s k)) := mul_le_mul_of_nonneg_right hinv_le hnn
        _ = (N : ℝ) * (1 - x s k) := one_mul _
    have hexp_pos : 0 < Real.exp ((N : ℝ) * s) := Real.exp_pos _
    nlinarith
  have hle := hanti le_rfl ht ht
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(N : ℝ) * t)))
  have h1 : Real.exp (-(N : ℝ) * t) * (-(1 - x t k) * Real.exp ((N : ℝ) * t)) = -(1 - x t k) := by
    rw [mul_comm (-(1 - x t k)), ← mul_assoc, ← Real.exp_add]
    have : -(N : ℝ) * t + (N : ℝ) * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have h2 : Real.exp (-(N : ℝ) * t) * (-(1 - x t₀ k) * Real.exp ((N : ℝ) * t₀)) =
      -(Real.exp (-(N : ℝ) * (t - t₀)) * (1 - x t₀ k)) := by
    rw [mul_comm (-(1 - x t₀ k)), ← mul_assoc, ← Real.exp_add]
    have : -(N : ℝ) * t + (N : ℝ) * t₀ = -(N : ℝ) * (t - t₀) := by ring
    rw [this]; ring
  linarith

private lemma interior_step_of_pos_weight {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_range : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1)
    (hφ_pos : ∀ r ∈ Set.Ioo (-2 : ℝ) 2, 0 < φ r)
    {j i : Fin N} (hw0 : 0 < w 0 j i)
    (hi : ∀ t > (0 : ℝ), x t i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ t > (0 : ℝ), x t j ∈ Set.Ioo (-1 : ℝ) 1 := by
  intro τ hτ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (htraj.continuousOn_weight j i 0 le_rfl) (w 0 j i / 2) (half_pos hw0)
  set s₀ : ℝ := min τ δ / 2
  have hs₀_pos : 0 < s₀ := half_pos (lt_min hτ hδ_pos)
  have hs₀_lt_τ : s₀ < τ := lt_of_lt_of_le (half_lt_self (lt_min hτ hδ_pos)) (min_le_left _ _)
  have hs₀_lt_δ : s₀ < δ := lt_of_lt_of_le (half_lt_self (lt_min hτ hδ_pos)) (min_le_right _ _)
  have hw_s₀ : 0 < w s₀ j i := by
    have hwd := hδ (le_of_lt hs₀_pos) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]; exact hs₀_lt_δ)
    rw [Real.dist_eq, abs_lt] at hwd; linarith [hwd.1]
  have hi_s₀ := hi s₀ hs₀_pos
  have hj_mem := htraj.opinion_mem_Icc s₀ (le_of_lt hs₀_pos) j
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hx_s₀_j : x s₀ j = -1 := by
      refine le_antisymm ?_ hj_mem.1
      by_contra hgt_s₀
      have hpers := opinion_add_one_lower_bound htraj hφ_range (le_of_lt hs₀_pos)
        (le_of_lt hs₀_lt_τ) j
      have hp : 0 < Real.exp (-(N : ℝ) * (τ - s₀)) * (x s₀ j + 1) :=
        mul_pos (Real.exp_pos _) (by linarith [not_le.mp hgt_s₀])
      linarith [not_lt.mp hle]
    have hx_all_j : ∀ s ∈ Set.Icc (0 : ℝ) s₀, x s j = -1 := by
      intro s hs
      refine le_antisymm ?_ (htraj.opinion_mem_Icc s hs.1 j).1
      by_contra hgt
      have hpers := opinion_add_one_lower_bound htraj hφ_range hs.1 hs.2 j
      have hp : 0 < Real.exp (-(N : ℝ) * (s₀ - s)) * (x s j + 1) :=
        mul_pos (Real.exp_pos _) (by linarith [not_le.mp hgt])
      linarith
    have hderiv_pos : 0 < (1 / degree (w s₀) j) *
        ∑ m : Fin N, w s₀ j m * φ (x s₀ m - x s₀ j) * (x s₀ m - x s₀ j) := by
      have hdeg := degree_pos (htraj.weight_mem_box s₀ (le_of_lt hs₀_pos))
        (htraj.diag_eq_one s₀ (le_of_lt hs₀_pos)) j
      refine mul_pos (by positivity) (Finset.sum_pos' (fun m _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩)
      · exact mul_nonneg (mul_nonneg (htraj.weight_mem_box s₀ (le_of_lt hs₀_pos) j m).1
          (hφ_range _ (htraj.opinion_diff_mem_Icc (le_of_lt hs₀_pos) j m)).1)
          (by linarith [(htraj.opinion_mem_Icc s₀ (le_of_lt hs₀_pos) m).1])
      · have hdiff_ioo : x s₀ i - x s₀ j ∈ Set.Ioo (-2 : ℝ) 2 :=
          ⟨by linarith [hi_s₀.1], by linarith [hi_s₀.2]⟩
        exact mul_pos (mul_pos hw_s₀ (hφ_pos _ hdiff_ioo)) (by linarith [hi_s₀.1])
    have hev := (tendsto_slope_left_of_hasDerivAt
      (htraj.hasDerivAt_opinion_sum_univ (le_of_lt hs₀_pos) j)).eventually
        (Ioi_mem_nhds hderiv_pos)
    obtain ⟨s₁, hs₁_slope, hs₁_ioo⟩ := (hev.and (Ioo_mem_nhdsLT hs₀_pos)).exists
    rw [hx_all_j s₁ ⟨le_of_lt hs₁_ioo.1, le_of_lt hs₁_ioo.2⟩,
      hx_s₀_j, sub_self, mul_zero] at hs₁_slope
    exact lt_irrefl 0 hs₁_slope
  · by_contra hge
    have hx_s₀_j : x s₀ j = 1 := by
      refine le_antisymm hj_mem.2 ?_
      by_contra hlt_s₀
      have hpers := one_sub_opinion_lower_bound htraj hφ_range (le_of_lt hs₀_pos)
        (le_of_lt hs₀_lt_τ) j
      have hp : 0 < Real.exp (-(N : ℝ) * (τ - s₀)) * (1 - x s₀ j) :=
        mul_pos (Real.exp_pos _) (by linarith [not_le.mp hlt_s₀])
      linarith [not_lt.mp hge]
    have hx_all_j : ∀ s ∈ Set.Icc (0 : ℝ) s₀, x s j = 1 := by
      intro s hs
      refine le_antisymm (htraj.opinion_mem_Icc s hs.1 j).2 ?_
      by_contra hlt
      have hpers := one_sub_opinion_lower_bound htraj hφ_range hs.1 hs.2 j
      have hp : 0 < Real.exp (-(N : ℝ) * (s₀ - s)) * (1 - x s j) :=
        mul_pos (Real.exp_pos _) (by linarith [not_le.mp hlt])
      linarith
    have hderiv_neg : (1 / degree (w s₀) j) *
        ∑ m : Fin N, w s₀ j m * φ (x s₀ m - x s₀ j) * (x s₀ m - x s₀ j) < 0 := by
      have hdeg := degree_pos (htraj.weight_mem_box s₀ (le_of_lt hs₀_pos))
        (htraj.diag_eq_one s₀ (le_of_lt hs₀_pos)) j
      refine mul_neg_of_pos_of_neg (by positivity)
        (Finset.sum_neg' (fun m _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩)
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (htraj.weight_mem_box s₀ (le_of_lt hs₀_pos) j m).1
            (hφ_range _ (htraj.opinion_diff_mem_Icc (le_of_lt hs₀_pos) j m)).1)
          (by linarith [(htraj.opinion_mem_Icc s₀ (le_of_lt hs₀_pos) m).2])
      · have hdiff_ioo : x s₀ i - x s₀ j ∈ Set.Ioo (-2 : ℝ) 2 :=
          ⟨by linarith [hi_s₀.1], by linarith [hi_s₀.2]⟩
        exact mul_neg_of_pos_of_neg (mul_pos hw_s₀ (hφ_pos _ hdiff_ioo)) (by linarith [hi_s₀.2])
    have hev := (tendsto_slope_left_of_hasDerivAt
      (htraj.hasDerivAt_opinion_sum_univ (le_of_lt hs₀_pos) j)).eventually
        (Iio_mem_nhds hderiv_neg)
    obtain ⟨s₁, hs₁_slope, hs₁_ioo⟩ := (hev.and (Ioo_mem_nhdsLT hs₀_pos)).exists
    rw [hx_all_j s₁ ⟨le_of_lt hs₁_ioo.1, le_of_lt hs₁_ioo.2⟩,
      hx_s₀_j, sub_self, mul_zero] at hs₁_slope
    exact lt_irrefl 0 hs₁_slope

/-- If at least one individual starts with an opinion in $(-1, 1)$, $\phi(r) > 0$ on $(-2, 2)$,
and $w(0)$ is strongly connected, then every individual enters $(-1, 1)$ for all $t > 0$
(`main.tex:143`). -/
theorem interior_entry_of_stronglyConnected {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hφ_pos : ∀ r ∈ Set.Ioo (-2 : ℝ) 2, 0 < φ r)
    (hex : ∃ i : Fin N, x 0 i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ t > (0 : ℝ), ∀ j : Fin N, x t j ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hall : ∀ j : Fin N, ∀ t > (0 : ℝ), x t j ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro j
    have hpath := hstd.w₀_stronglyConnected j i₀
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro t ht
      have h1 := opinion_add_one_lower_bound htraj hstd.phi_range le_rfl (le_of_lt ht) i₀
      have h2 := one_sub_opinion_lower_bound htraj hstd.phi_range le_rfl (le_of_lt ht) i₀
      have hp1 : 0 < Real.exp (-(N : ℝ) * (t - 0)) * (x 0 i₀ + 1) :=
        mul_pos (Real.exp_pos _) (by linarith [hi₀.1])
      have hp2 : 0 < Real.exp (-(N : ℝ) * (t - 0)) * (1 - x 0 i₀) :=
        mul_pos (Real.exp_pos _) (by linarith [hi₀.2])
      exact ⟨by linarith, by linarith⟩
    | @head a b hab _ ih =>
      exact interior_step_of_pos_weight htraj hstd.phi_range hφ_pos hab ih
  exact fun t ht j => hall j t ht

/-- If $\phi(r) > 0$ on $(-2, 2)$ and at least one initial opinion lies in $(-1, 1)$, then for
any $t_1 > 0$ there exists $c_1 > 0$ such that $\phi(x_j(t) - x_i(t)) > c_1$ for all $t \ge t_1$
and all $i, j$ (`main.tex:143-145`). -/
theorem fullSupportInteraction_after_time_of_interior {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hφ_pos : ∀ r ∈ Set.Ioo (-2 : ℝ) 2, 0 < φ r)
    (hex : ∃ i : Fin N, x 0 i ∈ Set.Ioo (-1 : ℝ) 1)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ c₁ > (0 : ℝ), ∀ t ≥ t₁, ∀ i j : Fin N, c₁ < φ (x t j - x t i) := by
  have hx_int : ∀ j : Fin N, x t₁ j ∈ Set.Ioo (-1 : ℝ) 1 :=
    interior_entry_of_stronglyConnected htraj hstd hφ_pos hex t₁ ht₁
  obtain ⟨iMax, hiMax⟩ := exists_maxOpinion (x t₁)
  obtain ⟨iMin, hiMin⟩ := exists_minOpinion (x t₁)
  set D₁ : ℝ := opinionDiameter (x t₁)
  have hD₁_nn : 0 ≤ D₁ := opinionDiameter_nonneg (x t₁)
  have hD₁_lt : D₁ < 2 := by
    dsimp only [D₁]
    rw [opinionDiameter_def, ← hiMax, ← hiMin]
    linarith [(hx_int iMax).2, (hx_int iMin).1]
  set K : Set ℝ := Set.Icc (-D₁) D₁
  have hK_ne : K.Nonempty := ⟨0, by linarith, hD₁_nn⟩
  have hK_sub_Ioo : K ⊆ Set.Ioo (-2 : ℝ) 2 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hK_sub_Icc : K ⊆ Set.Icc (-2 : ℝ) 2 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) :=
    let ⟨_, hlip⟩ := hstd.phi_lipschitz
    hlip.continuousOn
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    (isCompact_Icc : IsCompact K).exists_isMinOn hK_ne (hφ_cont.mono hK_sub_Icc)
  have hφ_r₀_pos : 0 < φ r₀ := hφ_pos r₀ (hK_sub_Ioo hr₀_mem)
  refine ⟨φ r₀ / 2, half_pos hφ_r₀_pos, fun t ht i j => ?_⟩
  have hφ_nonneg : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r := fun r hr => (hstd.phi_range r hr).1
  have hmin_mono :=
    minOpinion_monotoneOn htraj hφ_nonneg (le_of_lt ht₁) (le_trans (le_of_lt ht₁) ht) ht
  have hmax_anti :=
    maxOpinion_antitoneOn htraj hφ_nonneg (le_of_lt ht₁) (le_trans (le_of_lt ht₁) ht) ht
  have hdiff_mem : x t j - x t i ∈ K := by
    refine ⟨?_, ?_⟩
    · have h1 := minOpinion_le (x t) j
      have h2 := le_maxOpinion (x t) i
      dsimp only [D₁]
      rw [opinionDiameter_def]
      linarith
    · have h1 := le_maxOpinion (x t) j
      have h2 := minOpinion_le (x t) i
      dsimp only [D₁]
      rw [opinionDiameter_def]
      linarith
  have hmin : φ r₀ ≤ φ (x t j - x t i) := hr₀_min hdiff_mem
  linarith

private lemma two_point_diameter_deriv_bound {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    {c α : ℝ} (hc : 0 ≤ c) (hα0 : 0 ≤ α)
    (hφ_ge : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c ≤ φ r)
    {t : ℝ} (ht : 0 ≤ t)
    (hw_ge : ∀ i j : Fin N, i ≠ j → α ≤ w t i j)
    {iMax iMin : Fin N}
    (hiMax : x t iMax = maxOpinion (x t))
    (hiMin : x t iMin = minOpinion (x t)) :
    ((1 / degree (w t) iMax) *
        ∑ j : Fin N, w t iMax j * φ (x t j - x t iMax) * (x t j - x t iMax)) -
      ((1 / degree (w t) iMin) *
        ∑ j : Fin N, w t iMin j * φ (x t j - x t iMin) * (x t j - x t iMin)) ≤
      -(c * α) * opinionDiameter (x t) := by
  by_cases heq : iMax = iMin
  · subst heq
    have hD0 : opinionDiameter (x t) = 0 := by rw [opinionDiameter_def, ← hiMax, ← hiMin, sub_self]
    rw [sub_self, hD0, mul_zero]
  · set D : ℝ := opinionDiameter (x t)
    have hD_eq : x t iMax - x t iMin = D := by
      dsimp only [D]; rw [opinionDiameter_def, hiMax, hiMin]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hmem_er : iMax ∈ Finset.univ.erase iMin :=
      Finset.mem_erase.mpr ⟨heq, Finset.mem_univ iMax⟩
    have h2leN : 2 ≤ N := by
      have : 1 < (Finset.univ : Finset (Fin N)).card :=
        Finset.one_lt_card.mpr ⟨iMax, Finset.mem_univ _, iMin, Finset.mem_univ _, heq⟩
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    set S : Finset (Fin N) := (Finset.univ.erase iMin).erase iMax
    have hcard_S : S.card = N - 2 := by
      rw [Finset.card_erase_of_mem hmem_er, Finset.card_erase_of_mem (Finset.mem_univ iMin)]
      simp; omega
    have hdMin : c * (α / (N : ℝ)) * (D + ∑ j ∈ S, (x t j - x t iMin)) ≤
        (1 / degree (w t) iMin) *
          ∑ j : Fin N, w t iMin j * φ (x t j - x t iMin) * (x t j - x t iMin) := by
      have hdeg_le := degree_le_card (htraj.weight_mem_box t ht) iMin
      have hdeg_pos := degree_pos (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) iMin
      have hsum_er : ∑ j : Fin N, w t iMin j * φ (x t j - x t iMin) * (x t j - x t iMin) =
          w t iMin iMax * φ (x t iMax - x t iMin) * (x t iMax - x t iMin) +
            ∑ j ∈ S, w t iMin j * φ (x t j - x t iMin) * (x t j - x t iMin) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMin)]
        simp only [sub_self, mul_zero, zero_add]
        rw [← Finset.add_sum_erase _ _ hmem_er]
      have hterm_max : c * α * D ≤
          w t iMin iMax * φ (x t iMax - x t iMin) * (x t iMax - x t iMin) := by
        rw [← hD_eq]
        have h1 : c * α ≤ w t iMin iMax * φ (x t iMax - x t iMin) := by
          rw [mul_comm c α]
          exact mul_le_mul (hw_ge iMin iMax (Ne.symm heq))
            (hφ_ge _ (htraj.opinion_diff_mem_Icc ht iMin iMax)) hc
            (htraj.weight_mem_box t ht iMin iMax).1
        exact mul_le_mul_of_nonneg_right h1 (by linarith [opinionDiameter_nonneg (x t)])
      have hsum_S : c * α * ∑ j ∈ S, (x t j - x t iMin) ≤
          ∑ j ∈ S, w t iMin j * φ (x t j - x t iMin) * (x t j - x t iMin) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_ne : iMin ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm
        have h1 : c * α ≤ w t iMin j * φ (x t j - x t iMin) := by
          rw [mul_comm c α]
          exact mul_le_mul (hw_ge iMin j hj_ne)
            (hφ_ge _ (htraj.opinion_diff_mem_Icc ht iMin j)) hc
            (htraj.weight_mem_box t ht iMin j).1
        exact mul_le_mul_of_nonneg_right h1 (by linarith [minOpinion_le (x t) j, hiMin])
      have htot : c * α * (D + ∑ j ∈ S, (x t j - x t iMin)) ≤
          ∑ j : Fin N, w t iMin j * φ (x t j - x t iMin) * (x t j - x t iMin) := by
        rw [hsum_er]; linarith
      have hinv : 1 / (N : ℝ) ≤ 1 / degree (w t) iMin := one_div_le_one_div_of_le hdeg_pos hdeg_le
      have hrhs_nn : 0 ≤ c * α * (D + ∑ j ∈ S, (x t j - x t iMin)) :=
        mul_nonneg (mul_nonneg hc hα0) (add_nonneg (opinionDiameter_nonneg (x t))
          (Finset.sum_nonneg fun j _ => by linarith [minOpinion_le (x t) j, hiMin]))
      calc c * (α / (N : ℝ)) * (D + ∑ j ∈ S, (x t j - x t iMin))
          = (1 / (N : ℝ)) * (c * α * (D + ∑ j ∈ S, (x t j - x t iMin))) := by ring
        _ ≤ (1 / degree (w t) iMin) * (c * α * (D + ∑ j ∈ S, (x t j - x t iMin))) :=
            mul_le_mul_of_nonneg_right hinv hrhs_nn
        _ ≤ (1 / degree (w t) iMin) *
              ∑ j : Fin N, w t iMin j * φ (x t j - x t iMin) * (x t j - x t iMin) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
    have hdMax : (1 / degree (w t) iMax) *
          ∑ j : Fin N, w t iMax j * φ (x t j - x t iMax) * (x t j - x t iMax) ≤
        -(c * (α / (N : ℝ)) * (D + ∑ j ∈ S, (x t iMax - x t j))) := by
      have hdeg_le := degree_le_card (htraj.weight_mem_box t ht) iMax
      have hdeg_pos := degree_pos (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) iMax
      have hmem_er' : iMin ∈ Finset.univ.erase iMax :=
        Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ iMin⟩
      have hsum_er : ∑ j : Fin N, w t iMax j * φ (x t j - x t iMax) * (x t j - x t iMax) =
          w t iMax iMin * φ (x t iMin - x t iMax) * (x t iMin - x t iMax) +
            ∑ j ∈ S, w t iMax j * φ (x t j - x t iMax) * (x t j - x t iMax) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMax)]
        simp only [sub_self, mul_zero, zero_add]
        rw [← Finset.add_sum_erase _ _ hmem_er', Finset.erase_right_comm]
      have hterm_min : w t iMax iMin * φ (x t iMin - x t iMax) * (x t iMin - x t iMax) ≤
          -(c * α * D) := by
        have hdiff : x t iMin - x t iMax = -D := by linarith
        have h1 : c * α ≤ w t iMax iMin * φ (x t iMin - x t iMax) := by
          rw [mul_comm c α]
          exact mul_le_mul (hw_ge iMax iMin heq)
            (hφ_ge _ (htraj.opinion_diff_mem_Icc ht iMax iMin)) hc
            (htraj.weight_mem_box t ht iMax iMin).1
        rw [hdiff, mul_neg]
        refine neg_le_neg ?_
        rw [← hdiff]
        exact mul_le_mul_of_nonneg_right h1 (opinionDiameter_nonneg (x t))
      have hsum_S : ∑ j ∈ S, w t iMax j * φ (x t j - x t iMax) * (x t j - x t iMax) ≤
          -(c * α * ∑ j ∈ S, (x t iMax - x t j)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_ne : iMax ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hdiff : x t j - x t iMax = -(x t iMax - x t j) := by ring
        have h1 : c * α ≤ w t iMax j * φ (x t j - x t iMax) := by
          rw [mul_comm c α]
          exact mul_le_mul (hw_ge iMax j hj_ne)
            (hφ_ge _ (htraj.opinion_diff_mem_Icc ht iMax j)) hc
            (htraj.weight_mem_box t ht iMax j).1
        rw [hdiff, mul_neg]
        refine neg_le_neg ?_
        rw [← hdiff]
        exact mul_le_mul_of_nonneg_right h1 (by linarith [le_maxOpinion (x t) j, hiMax])
      have htot : ∑ j : Fin N, w t iMax j * φ (x t j - x t iMax) * (x t j - x t iMax) ≤
          -(c * α * (D + ∑ j ∈ S, (x t iMax - x t j))) := by
        rw [hsum_er]; linarith
      have hinv : 1 / (N : ℝ) ≤ 1 / degree (w t) iMax := one_div_le_one_div_of_le hdeg_pos hdeg_le
      have hrhs_nn : 0 ≤ c * α * (D + ∑ j ∈ S, (x t iMax - x t j)) :=
        mul_nonneg (mul_nonneg hc hα0) (add_nonneg (opinionDiameter_nonneg (x t))
          (Finset.sum_nonneg fun j _ => by linarith [le_maxOpinion (x t) j, hiMax]))
      calc (1 / degree (w t) iMax) *
              ∑ j : Fin N, w t iMax j * φ (x t j - x t iMax) * (x t j - x t iMax)
          ≤ (1 / degree (w t) iMax) * (-(c * α * (D + ∑ j ∈ S, (x t iMax - x t j)))) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
        _ = -((1 / degree (w t) iMax) * (c * α * (D + ∑ j ∈ S, (x t iMax - x t j)))) := by ring
        _ ≤ -((1 / (N : ℝ)) * (c * α * (D + ∑ j ∈ S, (x t iMax - x t j)))) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hinv hrhs_nn)
        _ = -(c * (α / (N : ℝ)) * (D + ∑ j ∈ S, (x t iMax - x t j))) := by ring
    have hsum_combine : (D + ∑ j ∈ S, (x t j - x t iMin)) + (D + ∑ j ∈ S, (x t iMax - x t j)) =
        (N : ℝ) * D := by
      have hpair : ∑ j ∈ S, ((x t j - x t iMin) + (x t iMax - x t j)) = ∑ _j ∈ S, D :=
        Finset.sum_congr rfl fun j _ => by linarith [hD_eq]
      have hN_split : (2 : ℝ) + ((N - 2 : ℕ) : ℝ) = (N : ℝ) := by
        rw [Nat.cast_sub h2leN]; push_cast; ring
      calc (D + ∑ j ∈ S, (x t j - x t iMin)) + (D + ∑ j ∈ S, (x t iMax - x t j))
          = 2 * D + ∑ j ∈ S, ((x t j - x t iMin) + (x t iMax - x t j)) := by
            rw [Finset.sum_add_distrib]; ring
        _ = ((2 : ℝ) + ((N - 2 : ℕ) : ℝ)) * D := by
            rw [hpair, Finset.sum_const, hcard_S, nsmul_eq_mul]; ring
        _ = (N : ℝ) * D := by rw [hN_split]
    calc ((1 / degree (w t) iMax) *
            ∑ j : Fin N, w t iMax j * φ (x t j - x t iMax) * (x t j - x t iMax)) -
          ((1 / degree (w t) iMin) *
            ∑ j : Fin N, w t iMin j * φ (x t j - x t iMin) * (x t j - x t iMin))
        ≤ -(c * (α / (N : ℝ)) *
            ((D + ∑ j ∈ S, (x t j - x t iMin)) + (D + ∑ j ∈ S, (x t iMax - x t j)))) := by linarith
      _ = -(c * (α / (N : ℝ)) * ((N : ℝ) * D)) := by rw [hsum_combine]
      _ = -(c * α) * D := by field_simp [ne_of_gt hN_pos]

private lemma diameter_weighted_decay {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    {c : ℝ} (hc : 0 ≤ c) (hφ_ge : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c ≤ φ r)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {α η : ℝ → ℝ} (hα_nn : ∀ s ≥ t₀, 0 ≤ α s)
    (hw_ge : ∀ s ≥ t₀, ∀ i j : Fin N, i ≠ j → α s ≤ w s i j)
    (hη_deriv : ∀ s ≥ t₀, HasDerivAt η (c * α s) s) :
    AntitoneOn (fun s => opinionDiameter (x s) * Real.exp (η s)) (Set.Ici t₀) := by
  have hcont_max : ContinuousOn (fun s => maxOpinion (x s)) (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Ici (0 : ℝ)).domRestrict (fun s => maxOpinion (x s)) =
        fun s : Set.Ici (0 : ℝ) => Finset.univ.sup' Finset.univ_nonempty (fun i => x s.1 i) := by
      ext s; rfl
    rw [heq]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
      continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion i)
  have hcont_min : ContinuousOn (fun s => minOpinion (x s)) (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Ici (0 : ℝ)).domRestrict (fun s => minOpinion (x s)) =
        fun s : Set.Ici (0 : ℝ) => Finset.univ.inf' Finset.univ_nonempty (fun i => x s.1 i) := by
      ext s; rfl
    rw [heq]
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
      continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion i)
  refine antitoneOn_of_liminf_subseq
    (((hcont_max.sub hcont_min).mono (Set.Ici_subset_Ici.mpr ht₀)).mul
      fun s hs => (hη_deriv s hs).exp.continuousAt.continuousWithinAt)
    fun s hs => ?_
  have hs0 : 0 ≤ s := le_trans ht₀ hs
  obtain ⟨u, _, hu_gt, hu_tendsto⟩ := exists_seq_strictAnti_tendsto s
  have h_all : ∀ k : ℕ, ∃ p : Fin N × Fin N,
      maxOpinion (x (u k)) = x (u k) p.1 ∧ minOpinion (x (u k)) = x (u k) p.2 := fun k => by
    obtain ⟨i1, hi1⟩ := exists_maxOpinion (x (u k))
    obtain ⟨i2, hi2⟩ := exists_minOpinion (x (u k))
    exact ⟨(i1, i2), hi1.symm, hi2.symm⟩
  choose idx hidx_max hidx_min using h_all
  obtain ⟨p₀, hp₀⟩ := Finite.exists_infinite_fiber idx
  have hfreq_idx : ∃ᶠ k in atTop, idx k = p₀ :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hp₀)
  have hu_ge0 : ∀ k : ℕ, 0 ≤ u k := fun k => le_trans hs0 (le_of_lt (hu_gt k))
  have hp1_max : x s p₀.1 = maxOpinion (x s) := by
    refine tendsto_nhds_unique_of_frequently_eq
      ((htraj.hasDerivAt_opinion s hs0 p₀.1).continuousAt.tendsto.comp hu_tendsto)
      ((hcont_max.continuousWithinAt hs0).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall hu_ge0))) ?_
    exact hfreq_idx.mono fun k hk => by dsimp only [Function.comp_apply]; rw [hidx_max k, hk]
  have hp2_min : x s p₀.2 = minOpinion (x s) := by
    refine tendsto_nhds_unique_of_frequently_eq
      ((htraj.hasDerivAt_opinion s hs0 p₀.2).continuousAt.tendsto.comp hu_tendsto)
      ((hcont_min.continuousWithinAt hs0).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall hu_ge0))) ?_
    exact hfreq_idx.mono fun k hk => by dsimp only [Function.comp_apply]; rw [hidx_min k, hk]
  set E : ℝ → ℝ := fun z => Real.exp (η z)
  have hE_deriv : HasDerivAt E (c * α s * E s) s := by
    convert (hη_deriv s hs).exp using 1
    dsimp only [E]; ring
  set dMax := (1 / degree (w s) p₀.1) *
    ∑ j : Fin N, w s p₀.1 j * φ (x s j - x s p₀.1) * (x s j - x s p₀.1)
  set dMin := (1 / degree (w s) p₀.2) *
    ∑ j : Fin N, w s p₀.2 j * φ (x s j - x s p₀.2) * (x s j - x s p₀.2)
  have hd_bnd := two_point_diameter_deriv_bound htraj hc (hα_nn s hs) hφ_ge hs0 (hw_ge s hs)
    hp1_max hp2_min
  set g : ℝ → ℝ := fun z => (x z p₀.1 - x z p₀.2) * E z
  refine ⟨u, g, (dMax - dMin) * E s + (x s p₀.1 - x s p₀.2) * (c * α s * E s),
    hu_gt, hu_tendsto, ?_, ?_,
    ((htraj.hasDerivAt_opinion_sum_univ hs0 p₀.1).sub
      (htraj.hasDerivAt_opinion_sum_univ hs0 p₀.2)).mul hE_deriv, ?_⟩
  · dsimp only [g, E]; rw [opinionDiameter_def, hp1_max, hp2_min]
  · refine hfreq_idx.mono fun k hk => ?_
    dsimp only [g, E]; rw [opinionDiameter_def, hidx_max k, hidx_min k, hk]
  · have hD_eq : x s p₀.1 - x s p₀.2 = opinionDiameter (x s) := by
      rw [opinionDiameter_def, hp1_max, hp2_min]
    rw [hD_eq]
    have hmul := mul_le_mul_of_nonneg_right hd_bnd (le_of_lt (Real.exp_pos (η s)))
    dsimp only [E]; linarith

/-- **Proposition 3.1 (weight persistence)** / **Remark 3.1** (`main.tex:177, 210-212`): under
full-support interactions $\phi(r) > c_\phi > 0$ and uniformly positive edge creation
$f^+(w)_{ij} > c_f > 0$ on $\mathcal{W}_{ij}^0$ ($i \ne j$), there exist $w^* > 0$ and
$t^* \ge 0$ such that $w_{ij}(t) \ge w^*$ for all $t \ge t^*$ and all $i \ne j$. -/
theorem weight_eventually_pos_of_edgeCreating {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hwda : WeightDynamicsAssumptions N fPlus fMinus)
    {c_φ : ℝ} (hφ : FullSupportInteraction φ c_φ)
    (hcreate : ∃ c_f > (0 : ℝ), ∀ i j : Fin N, i ≠ j →
      ∀ wm ∈ weightBox N, wm i j = 0 → c_f < fPlus wm i j) :
    ∃ wStar > (0 : ℝ), ∃ tStar ≥ (0 : ℝ),
      ∀ t ≥ tStar, ∀ i j : Fin N, i ≠ j → wStar ≤ w t i j := by
  by_cases hN : N = 0
  · refine ⟨1, zero_lt_one, 0, le_rfl, fun _ _ i => ?_⟩
    exact absurd i.isLt (by omega)
  · have : NeZero N := ⟨hN⟩
    obtain ⟨hc_φ, hφ_gt⟩ := hφ
    obtain ⟨c_f, hc_f, hf_gt⟩ := hcreate
    obtain ⟨LPlus, LMinus, hLPlus, hLMinus, hlipPlus, hlipMinus⟩ := hwda.lipschitz
    have hc_φ_lt_one : c_φ < 1 :=
      lt_of_lt_of_le (hφ_gt 0 (by norm_num)) (hstd.phi_range 0 (by norm_num)).2
    have h1c_pos : 0 < 1 - c_φ := sub_pos.mpr hc_φ_lt_one
    set wPlus : ℝ := c_f / (2 * (LPlus + 1))
    set wMinus : ℝ := (c_φ * c_f) / (2 * (1 - c_φ) * (LMinus + 1))
    set wStar : ℝ := min (min wPlus wMinus) 1
    have hwStar_pos : 0 < wStar := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
    have hderiv_lower : ∀ (t : ℝ), 0 ≤ t → ∀ i j : Fin N, i ≠ j → w t i j < wStar →
        c_φ * c_f / 2 - (1 - c_φ) * LMinus * w t i j <
          φ (x t j - x t i) * fPlus (w t) i j - (1 - φ (x t j - x t i)) * fMinus (w t) i j := by
      intro t ht i j hij hw_lt
      set w0_ij : Matrix (Fin N) (Fin N) ℝ :=
        Matrix.of fun a b => if a = i ∧ b = j then 0 else w t a b
      have hw0_box : w0_ij ∈ weightBox N := fun a b => by
        simp only [w0_ij, Matrix.of_apply]; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact htraj.weight_mem_box t ht a b
      have hw0_eq : w0_ij i j = 0 := by simp [w0_ij]
      have hdist : matrixDist (w t) w0_ij = w t i j := by
        rw [matrixDist_def]
        simp only [w0_ij, Matrix.of_apply]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hr1 : ∑ a ∈ Finset.univ.erase i, ∑ b : Fin N,
            |w t a b - if a = i ∧ b = j then 0 else w t a b| = 0 :=
          Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
            simp [(Finset.mem_erase.mp ha).1]
        rw [hr1, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hr2 : ∑ b ∈ Finset.univ.erase j,
            |w t i b - if i = i ∧ b = j then 0 else w t i b| = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [hr2, add_zero]
        simp [abs_of_nonneg (htraj.weight_mem_box t ht i j).1]
      have hfPlus_gt : c_f / 2 < fPlus (w t) i j := by
        have hlip := hlipPlus (w t) (htraj.weight_mem_box t ht) w0_ij hw0_box i j
        rw [hdist, abs_sub_le_iff] at hlip
        have hw_lt_p : w t i j < wPlus :=
          lt_of_lt_of_le hw_lt ((min_le_left _ _).trans (min_le_left _ _))
        have hLp : LPlus * w t i j < c_f / 2 := by
          calc LPlus * w t i j ≤ (LPlus + 1) * w t i j :=
                mul_le_mul_of_nonneg_right (by linarith) (htraj.weight_mem_box t ht i j).1
            _ < (LPlus + 1) * wPlus := mul_lt_mul_of_pos_left hw_lt_p (by positivity)
            _ = c_f / 2 := by dsimp only [wPlus]; field_simp
        linarith [hf_gt i j hij w0_ij hw0_box hw0_eq, hlip.2]
      have hfMinus_le : fMinus (w t) i j ≤ LMinus * w t i j := by
        have hlip := hlipMinus (w t) (htraj.weight_mem_box t ht) w0_ij hw0_box i j
        rw [hdist, hwda.vanish_zero w0_ij hw0_box i j hw0_eq, sub_zero,
          abs_of_nonneg (hwda.nonneg (w t) (htraj.weight_mem_box t ht) i j).2] at hlip
        exact hlip
      have h1 : c_φ * (c_f / 2) < φ (x t j - x t i) * fPlus (w t) i j :=
        mul_lt_mul'' (hφ_gt _ (htraj.opinion_diff_mem_Icc ht i j)) hfPlus_gt
          (le_of_lt hc_φ) (by positivity)
      have h2 : (1 - φ (x t j - x t i)) * fMinus (w t) i j ≤ (1 - c_φ) * (LMinus * w t i j) :=
        mul_le_mul (by linarith [hφ_gt _ (htraj.opinion_diff_mem_Icc ht i j)]) hfMinus_le
          (hwda.nonneg (w t) (htraj.weight_mem_box t ht) i j).2 (le_of_lt h1c_pos)
      linarith
    have hderiv_pos : ∀ (t : ℝ), 0 ≤ t → ∀ i j : Fin N, i ≠ j → w t i j < wStar →
        0 < φ (x t j - x t i) * fPlus (w t) i j - (1 - φ (x t j - x t i)) * fMinus (w t) i j := by
      intro t ht i j hij hw_lt
      have hw_lt_m : w t i j < wMinus :=
        lt_of_lt_of_le hw_lt ((min_le_left _ _).trans (min_le_right _ _))
      have hLm : (1 - c_φ) * LMinus * w t i j < c_φ * c_f / 2 := by
        have := (htraj.weight_mem_box t ht i j).1
        calc (1 - c_φ) * LMinus * w t i j ≤ (1 - c_φ) * (LMinus + 1) * w t i j := by nlinarith
          _ < (1 - c_φ) * (LMinus + 1) * wMinus := mul_lt_mul_of_pos_left hw_lt_m (by positivity)
          _ = c_φ * c_f / 2 := by dsimp only [wMinus]; field_simp
      linarith [hderiv_lower t ht i j hij hw_lt]
    set α : ℝ := wStar / 2
    have hα_pos : 0 < α := half_pos hwStar_pos
    have hpersist : ∀ i j : Fin N, i ≠ j → ∀ t₀ ≥ (0 : ℝ), α ≤ w t₀ i j →
        ∀ t ≥ t₀, α ≤ w t i j := by
      intro i j hij t₀ ht₀ hw_t₀ t ht
      by_contra hlt; push Not at hlt
      set S : Set ℝ := {s ∈ Set.Icc t₀ t | α ≤ w s i j}
      have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, hw_t₀⟩
      have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
      set s₀ : ℝ := sSup S
      have hs₀_mem : s₀ ∈ Set.Icc t₀ t :=
        ⟨le_csSup hS_bdd ⟨⟨le_rfl, ht⟩, hw_t₀⟩, csSup_le hS_ne fun s hs => hs.1.2⟩
      have hcont_w : ContinuousOn (fun s => w s i j) (Set.Icc t₀ t) :=
        (htraj.continuousOn_weight i j).mono
          (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₀))
      have hs₀_ge : α ≤ w s₀ i j := by
        by_contra hlt0; push Not at hlt0
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
          (hcont_w s₀ hs₀_mem) ((α - w s₀ i j) / 2) (half_pos (sub_pos.mpr hlt0))
        obtain ⟨s₁, hs₁_S, hs₁_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self s₀ hδ_pos)
        have hwd := hδ hs₁_S.1 (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hs₁_S))]; linarith)
        rw [Real.dist_eq, abs_lt] at hwd; linarith [hwd.2, hs₁_S.2]
      have hs₀_lt_t : s₀ < t :=
        lt_of_le_of_ne hs₀_mem.2 fun heq => by rw [heq] at hs₀_ge; linarith
      have hs₀_eq : w s₀ i j = α := by
        refine le_antisymm ?_ hs₀_ge
        by_contra hgt0; push Not at hgt0
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
          (hcont_w s₀ hs₀_mem) ((w s₀ i j - α) / 2) (half_pos (sub_pos.mpr hgt0))
        set s₂ := min ((s₀ + t) / 2) (s₀ + δ / 2)
        have hs₂_gt : s₀ < s₂ := lt_min (by linarith) (by linarith)
        have hs₂_lt_t : s₂ < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hs₂_lt_α : w s₂ i j < α := by
          by_contra hge2
          exact not_le.mpr hs₂_gt (le_csSup hS_bdd ⟨⟨by linarith [hs₀_mem.1], le_of_lt hs₂_lt_t⟩,
            not_lt.mp hge2⟩)
        have hwd := hδ ⟨by linarith [hs₀_mem.1], le_of_lt hs₂_lt_t⟩ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₂_gt)]
          have : s₂ ≤ s₀ + δ / 2 := min_le_right _ _; linarith)
        rw [Real.dist_eq, abs_lt] at hwd; linarith [hwd.1]
      have hw_s₀_lt : w s₀ i j < wStar := by dsimp only [α] at hs₀_eq; linarith
      have hd_pos := hderiv_pos s₀ (le_trans ht₀ hs₀_mem.1) i j hij hw_s₀_lt
      have hev := (tendsto_slope_right_of_hasDerivAt
        (htraj.hasDerivAt_weight s₀ (le_trans ht₀ hs₀_mem.1) i j hij)).eventually
          (Ioi_mem_nhds hd_pos)
      obtain ⟨s₃, hs₃_slope, hs₃_ioo⟩ := (hev.and (Ioo_mem_nhdsGT hs₀_lt_t)).exists
      have hs₃_lt_α : w s₃ i j < α := by
        by_contra hge3
        exact not_le.mpr hs₃_ioo.1 (le_csSup hS_bdd ⟨⟨by linarith [hs₀_mem.1], le_of_lt hs₃_ioo.2⟩,
          not_lt.mp hge3⟩)
      have hden_pos : 0 < (s₃ - s₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hs₃_ioo.1)
      linarith [mul_neg_of_pos_of_neg hden_pos (show w s₃ i j - w s₀ i j < 0 by linarith)]
    have heventual_pair : ∀ i j : Fin N, i ≠ j → ∃ t₀ ≥ (0 : ℝ), α ≤ w t₀ i j := by
      intro i j hij
      by_contra hnever; push Not at hnever
      set η : ℝ := c_φ * c_f / 4
      have hη_pos : 0 < η := by positivity
      have hanti_w : AntitoneOn (fun s => η * s - w s i j) (Set.Ici 0) := by
        refine antitoneOn_of_hasDerivAt_nonpos fun s hs => ?_
        have hw_lt : w s i j < α := hnever s hs
        have hw_lt_m : w s i j < wMinus / 2 := by
          have h1 : α ≤ wMinus / 2 :=
            div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
          linarith
        have hLm : (1 - c_φ) * LMinus * w s i j ≤ c_φ * c_f / 4 := by
          have := (htraj.weight_mem_box s hs i j).1
          calc (1 - c_φ) * LMinus * w s i j ≤ (1 - c_φ) * (LMinus + 1) * w s i j := by nlinarith
            _ ≤ (1 - c_φ) * (LMinus + 1) * (wMinus / 2) :=
                mul_le_mul_of_nonneg_left (le_of_lt hw_lt_m) (by positivity)
            _ = c_φ * c_f / 4 := by dsimp only [wMinus]; field_simp; ring
        have hw_lt_star : w s i j < wStar := by dsimp only [α] at hw_lt; linarith
        have hlin : HasDerivAt (fun u => η * u) η s := by
          simpa using (hasDerivAt_id s).const_mul η
        have hd_sub : HasDerivAt (fun u => η * u - w u i j)
            (η - (φ (x s j - x s i) * fPlus (w s) i j -
              (1 - φ (x s j - x s i)) * fMinus (w s) i j)) s :=
          hlin.sub (htraj.hasDerivAt_weight s hs i j hij)
        refine ⟨η - (φ (x s j - x s i) * fPlus (w s) i j -
          (1 - φ (x s j - x s i)) * fMinus (w s) i j), ?_, hd_sub⟩
        dsimp only [η]
        linarith [hderiv_lower s hs i j hij hw_lt_star]
      set T : ℝ := (α + 1) / η
      have hT_pos : 0 < T := by positivity
      have hle := hanti_w le_rfl (le_of_lt hT_pos) (le_of_lt hT_pos)
      dsimp only at hle
      have hηT : η * T = α + 1 := by dsimp only [T]; field_simp
      have hwT := hnever T (le_of_lt hT_pos)
      linarith [(htraj.weight_mem_box 0 le_rfl i j).1]
    have hex_tStar : ∃ tStar ≥ (0 : ℝ), ∀ t ≥ tStar, ∀ i j : Fin N, i ≠ j → α ≤ w t i j := by
      have hpair : ∀ p : Fin N × Fin N, ∃ t₀ ≥ (0 : ℝ), p.1 ≠ p.2 → α ≤ w t₀ p.1 p.2 := fun p => by
        by_cases hp : p.1 = p.2
        · exact ⟨0, le_rfl, fun h => absurd hp h⟩
        · obtain ⟨t₀, ht₀, hw⟩ := heventual_pair p.1 p.2 hp
          exact ⟨t₀, ht₀, fun _ => hw⟩
      choose t₀ ht₀_nn ht₀_ge using hpair
      set tStar := Finset.univ.sup' Finset.univ_nonempty t₀
      refine ⟨tStar, (ht₀_nn (0, 0)).trans (Finset.le_sup' t₀ (Finset.mem_univ (0, 0))), ?_⟩
      intro t ht i j hij
      exact hpersist i j hij (t₀ (i, j)) (ht₀_nn (i, j)) (ht₀_ge (i, j) hij) t
        ((Finset.le_sup' t₀ (Finset.mem_univ (i, j))).trans ht)
    exact ⟨α, hα_pos, hex_tStar⟩

/-- **Proposition 3.1** (`Prop: edge creating dynamics`, `main.tex:157-196`): under full-support
interactions $\phi(r) > c_\phi > 0$ and uniformly positive edge creation $f^+(w)_{ij} > c_f > 0$
on $\mathcal{W}_{ij}^0$ ($i \ne j$), the population converges to consensus. -/
theorem consensus_of_edgeCreatingDynamics {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hwda : WeightDynamicsAssumptions N fPlus fMinus)
    {c_φ : ℝ} (hφ : FullSupportInteraction φ c_φ)
    (hcreate : ∃ c_f > (0 : ℝ), ∀ i j : Fin N, i ≠ j →
      ∀ wm ∈ weightBox N, wm i j = 0 → c_f < fPlus wm i j) :
    ReachesConsensus x := by
  obtain ⟨hc_φ, hφ_gt⟩ := hφ
  obtain ⟨α, hα_pos, tStar, htStar_nn, hw_after⟩ :=
    weight_eventually_pos_of_edgeCreating htraj hstd hwda ⟨hc_φ, hφ_gt⟩ hcreate
  set κ : ℝ := c_φ * α
  have hκ_pos : 0 < κ := mul_pos hc_φ hα_pos
  have hanti_D := diameter_weighted_decay htraj (le_of_lt hc_φ)
    (fun r hr => le_of_lt (hφ_gt r hr)) htStar_nn (fun _ _ => le_of_lt hα_pos) hw_after
    (fun s _ => by simpa using (hasDerivAt_id s).const_mul κ)
  refine (reachesConsensus_iff_diameter_tendsto_zero htraj
    (fun r hr => (hstd.phi_range r hr).1)).mpr ?_
  have hlim_rhs : Tendsto (fun t => (opinionDiameter (x tStar) * Real.exp (κ * tStar)) *
      Real.exp (-κ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => -κ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ_pos) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun t => opinionDiameter_nonneg (x t)) ?_
  filter_upwards [eventually_ge_atTop tStar] with t ht
  have hle := hanti_D le_rfl ht ht
  dsimp only at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-κ * t)))
  have hcancel : Real.exp (-κ * t) * (opinionDiameter (x t) * Real.exp (κ * t)) =
      opinionDiameter (x t) := by
    rw [mul_comm (opinionDiameter (x t)), ← mul_assoc, ← Real.exp_add]
    have : -κ * t + κ * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  linarith

private lemma tendsto_memory_weight_of_tendsto_phi {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (htraj : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    {i j : Fin N} (hij : i ≠ j)
    (hφ_lim : Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 (φ 0))) :
    Tendsto (fun t => w t i j) atTop (𝓝 (φ 0)) := by
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) :=
    let ⟨_, hlip⟩ := hstd.phi_lipschitz
    hlip.continuousOn
  rw [Metric.tendsto_atTop] at hφ_lim ⊢
  intro ε hε
  obtain ⟨T0, hT0⟩ := hφ_lim (ε / 3) (by positivity)
  set T : ℝ := max T0 0
  have hT_nn : 0 ≤ T := le_max_right T0 0
  set B : ℝ := |w 0 i j - φ 0| + 2 * (Real.exp T - 1)
  have hB_nn : 0 ≤ B := by have := Real.one_le_exp hT_nn; positivity
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.mp
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul B)
    (ε / 3) (by positivity)
  refine ⟨max T T1, fun t ht => ?_⟩
  have ht_T : T ≤ t := (le_max_left T T1).trans ht
  have ht_nn : 0 ≤ t := hT_nn.trans ht_T
  have hduh := memory_weight_duhamel hmem hφ_cont hij ht_nn
  have hexp_int : ∀ a b : ℝ, a ≤ b →
      ∫ s in a..b, Real.exp (s - t) = Real.exp (b - t) - Real.exp (a - t) := by
    intro a b hab
    have hftc : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun u => Real.exp (u - t)) (Real.exp (s - t)) s := fun s _ => by
      convert ((hasDerivAt_id s).sub_const t).exp using 1
      · ext u; simp [sub_eq_add_neg]
      · simp
    have hint : IntervalIntegrable (fun s => Real.exp (s - t)) volume a b :=
      ((Real.continuous_exp.comp
        (continuous_id.sub continuous_const)).continuousOn).intervalIntegrable_of_Icc hab
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint
  have hint_phi : IntervalIntegrable (fun s => Real.exp (s - t) * φ (x s j - x s i)) volume 0 t :=
    (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn).mul
      ((hφ_cont.comp (((htraj.continuousOn_opinion j).sub (htraj.continuousOn_opinion i)).mono
        Set.Icc_subset_Ici_self)
        (fun s hs => htraj.opinion_diff_mem_Icc hs.1 i j)))).intervalIntegrable_of_Icc ht_nn
  have hint_c : IntervalIntegrable (fun s => Real.exp (s - t) * φ 0) volume 0 t :=
    (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      continuous_const).continuousOn).intervalIntegrable_of_Icc ht_nn
  have hint_g : IntervalIntegrable (fun s => Real.exp (s - t) * (φ (x s j - x s i) - φ 0))
      volume 0 t := by
    simpa [mul_sub] using hint_phi.sub hint_c
  have hdiff_eq : w t i j - φ 0 = Real.exp (-t) * (w 0 i j - φ 0) +
      ∫ s in (0 : ℝ)..t, Real.exp (s - t) * (φ (x s j - x s i) - φ 0) := by
    have hsplit : (∫ s in (0 : ℝ)..t, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)) =
        (∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i)) -
          ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ 0 := by
      simp_rw [mul_sub]; exact intervalIntegral.integral_sub hint_phi hint_c
    have hc_val : ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ 0 = φ 0 * (1 - Real.exp (-t)) := by
      have hswap : (fun s => Real.exp (s - t) * φ 0) = fun s => φ 0 * Real.exp (s - t) := by
        ext s; ring
      rw [hswap, intervalIntegral.integral_const_mul, hexp_int 0 t ht_nn]
      simp
    rw [hduh, hsplit, hc_val]; ring
  have hT_uIcc : T ∈ Set.uIcc (0 : ℝ) t := by rw [Set.uIcc_of_le ht_nn]; exact ⟨hT_nn, ht_T⟩
  have hsplit_T : (∫ s in (0 : ℝ)..t, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)) =
      (∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)) +
      (∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (Set.uIcc_subset_uIcc_left hT_uIcc))
      (hint_g.mono_set (Set.uIcc_subset_uIcc_right hT_uIcc))).symm
  have hbnd1 : |∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)| ≤
      2 * (Real.exp T - 1) * Real.exp (-t) := by
    have hint_g1 : IntervalIntegrable (fun s => (2 * Real.exp (-t)) * Real.exp s) volume 0 T :=
      ((Real.continuous_exp.const_mul (2 * Real.exp (-t))).continuousOn).intervalIntegrable_of_Icc
        hT_nn
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s => Real.exp (s - t) * (φ (x s j - x s i) - φ 0))
      (g := fun s => (2 * Real.exp (-t)) * Real.exp s) hT_nn
      (Eventually.of_forall fun s hs => ?_) hint_g1
    · have hv : ∫ s in (0 : ℝ)..T, (2 * Real.exp (-t)) * Real.exp s =
          2 * (Real.exp T - 1) * Real.exp (-t) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => Real.hasDerivAt_exp s)
          (Real.continuous_exp.continuousOn.intervalIntegrable_of_Icc hT_nn)]
        simp; ring
      simpa only [Real.norm_eq_abs, hv] using hnorm
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := hstd.phi_range _ (htraj.opinion_diff_mem_Icc (le_of_lt hs.1) i j)
      have h2 := hstd.phi_range 0 (by norm_num)
      have hφ_diff : |φ (x s j - x s i) - φ 0| ≤ 2 :=
        abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hexp_eq : Real.exp (s - t) = Real.exp (-t) * Real.exp s := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_eq]
      calc Real.exp (-t) * Real.exp s * |φ (x s j - x s i) - φ 0|
          ≤ Real.exp (-t) * Real.exp s * 2 := mul_le_mul_of_nonneg_left hφ_diff (by positivity)
        _ = 2 * Real.exp (-t) * Real.exp s := by ring
  have hbnd2 : |∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)| ≤ ε / 3 := by
    have hint_g2 : IntervalIntegrable (fun s => (ε / 3) * Real.exp (s - t)) volume T t :=
      (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).const_mul
        (ε / 3)).continuousOn).intervalIntegrable_of_Icc ht_T
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s => Real.exp (s - t) * (φ (x s j - x s i) - φ 0))
      (g := fun s => (ε / 3) * Real.exp (s - t)) ht_T
      (Eventually.of_forall fun s hs => ?_) hint_g2
    · have hv : ∫ s in T..t, (ε / 3) * Real.exp (s - t) = (ε / 3) * (1 - Real.exp (T - t)) := by
        rw [intervalIntegral.integral_const_mul, hexp_int T t ht_T]; simp
      have hle : (ε / 3) * (1 - Real.exp (T - t)) ≤ ε / 3 := by
        have := Real.exp_pos (T - t); nlinarith
      rw [hv] at hnorm
      simpa only [Real.norm_eq_abs] using hnorm.trans hle
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hφ_close : |φ (x s j - x s i) - φ 0| ≤ ε / 3 :=
        le_of_lt (by
          simpa [Real.dist_eq] using hT0 s ((le_max_left T0 0).trans (le_of_lt hs.1)))
      calc Real.exp (s - t) * |φ (x s j - x s i) - φ 0|
          ≤ Real.exp (s - t) * (ε / 3) :=
            mul_le_mul_of_nonneg_left hφ_close (le_of_lt (Real.exp_pos _))
        _ = (ε / 3) * Real.exp (s - t) := by ring
  have hB_t : B * Real.exp (-t) < ε / 3 := by
    have h := hT1 t ((le_max_right T T1).trans ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB_nn (le_of_lt (Real.exp_pos _)))] at h
  rw [Real.dist_eq, hdiff_eq, hsplit_T]
  have habs0 : |Real.exp (-t) * (w 0 i j - φ 0)| = |w 0 i j - φ 0| * Real.exp (-t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  calc |Real.exp (-t) * (w 0 i j - φ 0) +
          ((∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)) +
          ∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - φ 0))|
      ≤ |Real.exp (-t) * (w 0 i j - φ 0)| +
          (|∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)| +
          |∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - φ 0)|) :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ |w 0 i j - φ 0| * Real.exp (-t) + (2 * (Real.exp T - 1) * Real.exp (-t) + ε / 3) := by
        rw [habs0]; gcongr
    _ = B * Real.exp (-t) + ε / 3 := by dsimp only [B]; ring
    _ < ε / 3 + ε / 3 := add_lt_add_left hB_t (ε / 3)
    _ < ε := by linarith

/-- **Corollary 3.1** (`Cor: Exp, memory weight dynamics`, `main.tex:200-208`): under memory weight
dynamics and $\phi(r) > c_\phi > 0$ on $[-2, 2]$, the population reaches consensus and every
off-diagonal edge weight $w_{ij}(t)$ ($i \ne j$) converges to $\phi(0)$. -/
theorem consensus_and_full_network_of_memory {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    {c_φ : ℝ} (hφ : FullSupportInteraction φ c_φ) :
    ReachesConsensus x ∧ ∀ i j : Fin N, i ≠ j → Tendsto (fun t => w t i j) atTop (𝓝 (φ 0)) := by
  have htraj : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp hmem
  have hcons : ReachesConsensus x := by
    refine consensus_of_edgeCreatingDynamics htraj hstd (weightDynamicsAssumptions_memory N) hφ ?_
    refine ⟨1 / 2, by norm_num, fun i j _ wm _ hwm => ?_⟩
    simp [memoryFPlus_apply, hwm]
    norm_num
  refine ⟨hcons, fun i j hij => ?_⟩
  obtain ⟨xStar, _, hlim⟩ := reachesConsensus_iff.mp hcons
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) :=
    let ⟨_, hlip⟩ := hstd.phi_lipschitz
    hlip.continuousOn
  have hdiff_lim : Tendsto (fun t => x t j - x t i) atTop (𝓝 0) := by
    simpa using (hlim j).sub (hlim i)
  have hφ_lim : Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 (φ 0)) := by
    refine (hφ_cont.continuousWithinAt (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)).tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiff_lim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact htraj.opinion_diff_mem_Icc ht i j
  exact tendsto_memory_weight_of_tendsto_phi hmem htraj hstd hij hφ_lim

/-- **Remark 3.1** (`main.tex:210-212`): under the hypotheses of Proposition 3.1, all pairwise
interaction strengths $\phi(x_j(t) - x_i(t))$ converge to $\phi(0)$ as $t \to \infty$. -/
theorem interaction_tendsto_phi_zero_of_edgeCreating {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hwda : WeightDynamicsAssumptions N fPlus fMinus)
    {c_φ : ℝ} (hφ : FullSupportInteraction φ c_φ)
    (hcreate : ∃ c_f > (0 : ℝ), ∀ i j : Fin N, i ≠ j →
      ∀ wm ∈ weightBox N, wm i j = 0 → c_f < fPlus wm i j)
    (i j : Fin N) :
    Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 (φ 0)) := by
  obtain ⟨xStar, _, hlim⟩ :=
    reachesConsensus_iff.mp (consensus_of_edgeCreatingDynamics htraj hstd hwda hφ hcreate)
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) :=
    let ⟨_, hlip⟩ := hstd.phi_lipschitz
    hlip.continuousOn
  have hdiff_lim : Tendsto (fun t => x t j - x t i) atTop (𝓝 0) := by
    simpa using (hlim j).sub (hlim i)
  refine (hφ_cont.continuousWithinAt (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)).tendsto.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiff_lim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact htraj.opinion_diff_mem_Icc ht i j

/-- **Remark 3.1 (non-convergence of weights in general)** (`main.tex:210-212`): under the
assumptions of Proposition 3.1 (`consensus_of_edgeCreatingDynamics`), edge weights need not
converge to $\phi(0)$; an admissible edge-creating system on $N = 2$ agents with
$x_i(t) \equiv 0$ and $\phi(0) = 1/2$ can maintain $w_{01}(t) \equiv 3/4 \ne \phi(0)$ for all
$t \ge 0$. -/
theorem exists_edgeCreating_weight_not_tendsto_phi_zero :
    ∃ (φ : ℝ → ℝ) (fPlus fMinus : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℝ → Fin 2 → ℝ) (w : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c_φ : ℝ),
      IsCoupledTrajectory 2 φ fPlus fMinus x w ∧
      StandardAssumptions 2 φ (x 0) (w 0) ∧
      WeightDynamicsAssumptions 2 fPlus fMinus ∧
      FullSupportInteraction φ c_φ ∧
      (∃ c_f > (0 : ℝ), ∀ i j : Fin 2, i ≠ j →
        ∀ wm ∈ weightBox 2, wm i j = 0 → c_f < fPlus wm i j) ∧
      (∀ i : Fin 2, Tendsto (fun t => x t i) atTop (𝓝 0)) ∧
      φ 0 = 1 / 2 ∧
      (∀ t ≥ (0 : ℝ), w t 0 1 = 3 / 4) ∧
      ¬ Tendsto (fun t => w t 0 1) atTop (𝓝 (φ 0)) := by
  set fPlus : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun wm => Matrix.of fun i j => 3 * (1 - wm i j)
  set fMinus : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun wm => wm
  set wConst : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 1 else 3 / 4
  refine ⟨fun _ => (1 / 2 : ℝ), fPlus, fMinus, fun _ _ => 0, fun _ => wConst, (1 / 4 : ℝ),
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · refine ⟨fun _ _ _ => ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ i j
      simp only [wConst, Matrix.of_apply]
      split_ifs <;> constructor <;> norm_num
    · intro _ _ i
      simp [wConst]
    · intro t _ i
      convert hasDerivAt_const t (0 : ℝ) using 1
      simp
    · intro t _ i j hij
      convert hasDerivAt_const t (wConst i j) using 1
      simp [fPlus, fMinus, wConst, hij]
      norm_num
    · intro t _ i
      exact hasDerivAt_const t (wConst i i)
  · refine ⟨⟨0, fun _ _ _ _ => by simp⟩, fun _ _ => ⟨by norm_num, by norm_num⟩, fun _ _ => rfl,
      by norm_num, fun _ => ⟨by norm_num, by norm_num⟩, fun _ _ _ => le_rfl, ?_,
      fun _ => by simp [wConst], ?_⟩
    · intro i j
      simp only [wConst, Matrix.of_apply]
      split_ifs <;> constructor <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp only
      exacts [.refl, .single (by simp [wConst]), .single (by simp [wConst]), .refl]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro wm hwm i j
      refine ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr (hwm i j).2), (hwm i j).1⟩
    · refine ⟨3, 1, by norm_num, zero_le_one, ?_, ?_⟩
      · intro w₁ _ w₂ _ i j
        simp only [fPlus, Matrix.of_apply]
        have hrew : 3 * (1 - w₁ i j) - 3 * (1 - w₂ i j) = 3 * (w₂ i j - w₁ i j) := by ring
        rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (abs_entry_sub_le_matrixDist w₁ w₂ i j) (by norm_num)
      · intro w₁ _ w₂ _ i j
        simp only [fMinus, one_mul]
        exact abs_entry_sub_le_matrixDist w₁ w₂ i j
    · intro _ _ i j h
      simp [fPlus, h]
    · intro _ _ i j h
      exact h
  · exact ⟨by norm_num, fun _ _ => by norm_num⟩
  · refine ⟨1, by norm_num, fun i j _ wm _ hwm => ?_⟩
    simp [fPlus, hwm]
  · intro _
    exact tendsto_const_nhds
  · intro _ _
    simp [wConst]
  · have heq : (fun _ : ℝ => wConst 0 1) = fun _ => (3 / 4 : ℝ) := by ext; simp [wConst]
    rw [heq]
    intro hlim
    have h := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at h

/-- **Proposition 3.2** (`main.tex:214-226`): under memory weight dynamics and
$\phi(r) > c > 0$ on $[-2, 2]$, the opinion diameter satisfies
$D(t) \le \exp(-c^2(t + e^{-t} - 1)) D(0)$ for all $t \ge 0$. -/
theorem diameter_bound_of_memory {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    {c : ℝ} (hφ : FullSupportInteraction φ c)
    {t : ℝ} (ht : 0 ≤ t) :
    opinionDiameter (x t) ≤
      Real.exp (-c ^ 2 * (t + Real.exp (-t) - 1)) * opinionDiameter (x 0) := by
  have htraj : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp hmem
  obtain ⟨hc_pos, hφ_gt⟩ := hφ
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) :=
    let ⟨_, hlip⟩ := hstd.phi_lipschitz
    hlip.continuousOn
  have hw_lower : ∀ s ≥ (0 : ℝ), ∀ i j : Fin N, i ≠ j → c * (1 - Real.exp (-s)) ≤ w s i j := by
    intro s hs i j hij
    have hduh := memory_weight_duhamel hmem hφ_cont hij hs
    have hconst_int : ∫ u in (0 : ℝ)..s, Real.exp (u - s) * c = c * (1 - Real.exp (-s)) := by
      have hftc : ∀ u ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun z => Real.exp (z - s) * c) (Real.exp (u - s) * c) u := fun u _ => by
        simpa using ((Real.hasDerivAt_exp (u - s)).scomp u
          ((hasDerivAt_id u).sub_const s)).mul_const c
      have hint : IntervalIntegrable (fun u => Real.exp (u - s) * c) volume 0 s :=
        (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
          continuous_const).continuousOn).intervalIntegrable_of_Icc hs
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
      simp only [sub_self, Real.exp_zero, zero_sub]; ring
    have hint_le : ∫ u in (0 : ℝ)..s, Real.exp (u - s) * c ≤
        ∫ u in (0 : ℝ)..s, Real.exp (u - s) * φ (x u j - x u i) := by
      have hint_l : IntervalIntegrable (fun u => Real.exp (u - s) * c) volume 0 s :=
        (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
          continuous_const).continuousOn).intervalIntegrable_of_Icc hs
      have hint_r : IntervalIntegrable (fun u => Real.exp (u - s) * φ (x u j - x u i)) volume 0 s :=
        (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn).mul
          (hφ_cont.comp (((htraj.continuousOn_opinion j).sub (htraj.continuousOn_opinion i)).mono
            Set.Icc_subset_Ici_self)
            (fun u hu => htraj.opinion_diff_mem_Icc hu.1 i j))).intervalIntegrable_of_Icc hs
      exact intervalIntegral.integral_mono_on hs hint_l hint_r
        (fun u hu => mul_le_mul_of_nonneg_left
          (le_of_lt (hφ_gt _ (htraj.opinion_diff_mem_Icc hu.1 i j)))
          (le_of_lt (Real.exp_pos _)))
    have hw0_nn : 0 ≤ Real.exp (-s) * w 0 i j :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (htraj.weight_mem_box 0 le_rfl i j).1
    linarith [hduh, hconst_int]
  have hanti_D := diameter_weighted_decay htraj (le_of_lt hc_pos)
    (fun r hr => le_of_lt (hφ_gt r hr)) le_rfl
    (fun s hs => mul_nonneg (le_of_lt hc_pos)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))))
    hw_lower
    (fun s _ => by
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
        convert (hasDerivAt_neg s).exp using 1
        ring
      have h1 : HasDerivAt (fun u : ℝ => u + Real.exp (-u) - 1) (1 - Real.exp (-s)) s :=
        (((hasDerivAt_id s).add hexp).sub_const 1).congr_deriv (by ring)
      convert h1.const_mul (c ^ 2) using 1
      ring)
  have hle := hanti_D le_rfl ht ht
  dsimp only at hle
  simp only [zero_add, neg_zero, Real.exp_zero, sub_self, mul_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle
    (le_of_lt (Real.exp_pos (-c ^ 2 * (t + Real.exp (-t) - 1))))
  have hcancel : Real.exp (-c ^ 2 * (t + Real.exp (-t) - 1)) *
      (opinionDiameter (x t) * Real.exp (c ^ 2 * (t + Real.exp (-t) - 1))) =
      opinionDiameter (x t) := by
    rw [mul_comm (opinionDiameter (x t)), ← mul_assoc, ← Real.exp_add]
    have : -c ^ 2 * (t + Real.exp (-t) - 1) + c ^ 2 * (t + Real.exp (-t) - 1) = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  linarith

end

end Papers.arxiv_2602_03738
