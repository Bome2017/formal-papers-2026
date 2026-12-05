module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22643.WidthDimension
public import Papers.arxiv_2602_22643.FlowPartitionEntropy
public import PaperLib.Dynamics.Amenable.GromovMeanDimension

import Mathlib.Analysis.Subadditive

/-!
# Homeomorphism and Flow Mean Dimension

This module formalizes the homeomorphism and continuous-time flow mean dimension constructions of
Section 3.5 of Lei Jin and Yixiao Qiao, *Topological entropy, mean dimension, and weakly
equivalent flows* (`arXiv:2602.22643v1`), under standard Lean axioms: subadditivity and
Fekete convergence for non-strict width dimension `widimEps` along both discrete orbits and
continuous flows, metric independence, small-scale convergence, equivalence with
`Dynamics.meanDim`, the time-$1$ bridge between flow mean dimension and homeomorphism mean
dimension, and the sharp $|N|$-scaling law for rescaled flows $\phi_{N \cdot t}$.

## Main declarations

- `Papers.«arxiv-2602.22643».widimEps_dynDist_add_le`, `Papers.«arxiv-2602.22643».meanWidimEps`,
  `Papers.«arxiv-2602.22643».meanWidimEps_def`, `Papers.«arxiv-2602.22643».meanWidimEps_le_div`,
  `Papers.«arxiv-2602.22643».tendsto_widimEps_dynDist_div_atTop`,
  `Papers.«arxiv-2602.22643».meanDimHomeo`, `Papers.«arxiv-2602.22643».meanDimHomeo_def`,
  `Papers.«arxiv-2602.22643».meanDimHomeo_eq_dynamics_meanDim`: discrete-time subadditivity,
  Fekete convergence, non-strict homeomorphism mean dimension, and equivalence with
  `Dynamics.meanDim`.
- `Papers.«arxiv-2602.22643».widimEps_flowBowenDistIcc_add_le`,
  `Papers.«arxiv-2602.22643».widimEps_flowBowenDistIcc_mono`,
  `Papers.«arxiv-2602.22643».flowWidimScale`, `Papers.«arxiv-2602.22643».flowWidimScale_def`,
  `Papers.«arxiv-2602.22643».flowWidimScale_le_div`,
  `Papers.«arxiv-2602.22643».flowWidimScale_lt_top`,
  `Papers.«arxiv-2602.22643».flowWidimScale_anti`,
  `Papers.«arxiv-2602.22643».tendsto_widimEps_flowBowenDistIcc_div_atTop`: continuous-time
  subadditivity, horizon monotonicity, scale-$\varepsilon$ flow width dimension, and Fekete
  convergence.
- `Papers.«arxiv-2602.22643».flowMeanDim`, `Papers.«arxiv-2602.22643».flowMeanDim_def`,
  `Papers.«arxiv-2602.22643».flowWidimScale_le_of_forall_le`,
  `Papers.«arxiv-2602.22643».flowMeanDim_eq_sSup_flowWidimScale`,
  `Papers.«arxiv-2602.22643».tendsto_flowWidimScale_nhdsGT_zero`,
  `Papers.«arxiv-2602.22643».flowMeanDim_eq_meanDimHomeo_one`,
  `Papers.«arxiv-2602.22643».flowMeanDim_eq_dynamics_meanDim_one`,
  `Papers.«arxiv-2602.22643».flowWidimScale_rescaled_eq`,
  `Papers.«arxiv-2602.22643».flowMeanDim_rescaled_eq`,
  `Papers.«arxiv-2602.22643».flowMeanDim_le_of_semiconj_injective`: flow mean dimension, metric
  independence, small-scale convergence, time-$1$ bridges, $|N|$-scaling, and embedding
  monotonicity.

## Source correspondence

Corresponds to Section 3.5 ("Review of mean dimension") of Lei Jin and Yixiao Qiao, *Topological
entropy, mean dimension, and weakly equivalent flows*, `arXiv:2602.22643v1`.

-/

public section

open Filter Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2602_22643

universe u v

/-! ### Homeomorphism and flow mean dimension -/

section WidthAndMeanDimension

/-- Discrete-time subadditivity of `widimEps (Dynamics.dynDist T d ·) ε` for $0 < m, n$. -/
theorem widimEps_dynDist_add_le {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    widimEps (Dynamics.dynDist T d (m + n)) ε ≤
      widimEps (Dynamics.dynDist T d m) ε + widimEps (Dynamics.dynDist T d n) ε := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · calc widimEps (Dynamics.dynDist T d (m + n)) ε
        ≤ widimEps (fun p q : X × X ↦
            max (Dynamics.dynDist T d m p.1 q.1) (Dynamics.dynDist T d n p.2 q.2)) ε :=
          widimEps_le_of_imp_le (g := fun x ↦ (x, T^[m] x))
            (continuous_id.prodMk (hT.iterate m)) fun x x' h ↦ by
              rwa [Dynamics.dynDist_add_eq_max T d hm hn]
      _ ≤ widimEps (Dynamics.dynDist T d m) ε + widimEps (Dynamics.dynDist T d n) ε :=
          widimEps_prod_le (hd.dynDist hT hm) (hd.dynDist hT hn) hε

/-- Scale-$\varepsilon$ mean width dimension $\inf_{n \ge 1} \frac{1}{n}
\mathrm{Widim}_\varepsilon(X, d^T_n) \in \mathbb{R}_{\ge 0}^\infty$ using non-strict
`widimEps`. -/
noncomputable def meanWidimEps {X : Type u} [TopologicalSpace X] (T : X → X) (d : X → X → ℝ)
    (ε : ℝ) : ℝ≥0∞ :=
  sInf ((fun n : ℕ ↦ (widimEps (Dynamics.dynDist T d n) ε).toENNReal / (n : ℝ≥0∞)) '' Ici 1)

/-- Definitional formula for `meanWidimEps`. -/
theorem meanWidimEps_def {X : Type u} [TopologicalSpace X] (T : X → X) (d : X → X → ℝ)
    (ε : ℝ) : meanWidimEps T d ε = sInf ((fun n : ℕ ↦
      (widimEps (Dynamics.dynDist T d n) ε).toENNReal / (n : ℝ≥0∞)) '' Ici 1) := by rfl

/-- Upper bound `meanWidimEps T d ε ≤ widimEps (dynDist T d n) ε / n` for $0 < n$. -/
theorem meanWidimEps_le_div {X : Type u} [TopologicalSpace X] (T : X → X) (d : X → X → ℝ)
    (ε : ℝ) {n : ℕ} (hn : 0 < n) :
    meanWidimEps T d ε ≤ (widimEps (Dynamics.dynDist T d n) ε).toENNReal / (n : ℝ≥0∞) :=
  sInf_le ⟨n, hn, rfl⟩

/-- Fekete convergence of `widimEps (dynDist T d n) ε / n` to `meanWidimEps T d ε`. -/
theorem tendsto_widimEps_dynDist_div_atTop {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (hT : Continuous T) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (widimEps (Dynamics.dynDist T d n) ε).toENNReal / (n : ℝ≥0∞)) atTop
      (𝓝 (meanWidimEps T d ε)) := by
  let u : ℕ → ℕ := fun n ↦ if 0 < n then (widimEps (Dynamics.dynDist T d n) ε).toNat else 0
  have hu_coe : ∀ {n : ℕ}, 0 < n → ((u n : ℕ) : ℕ∞) = widimEps (Dynamics.dynDist T d n) ε :=
    fun {n} hn ↦ by
      simp only [u, hn, ↓reduceIte]
      exact ENat.natCast_toNat (widimEps_lt_top (hd.dynDist hT hn) hε).ne
  have hu_sub : Subadditive (fun n : ℕ ↦ (u n : ℝ)) := fun m n ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [u]
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [u]
    have hle_nat : u (m + n) ≤ u m + u n := Nat.cast_le (α := ℕ∞).mp <| by
      rw [Nat.cast_add, hu_coe (Nat.add_pos_left hm n), hu_coe hm, hu_coe hn]
      exact widimEps_dynDist_add_le hT hd hε hm hn
    dsimp only; exact_mod_cast hle_nat
  have hbdd : BddBelow (range fun n : ℕ ↦ (u n : ℝ) / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hcast : ∀ {n : ℕ}, 0 < n → ENNReal.ofReal ((u n : ℝ) / (n : ℝ)) =
      (widimEps (Dynamics.dynDist T d n) ε).toENNReal / (n : ℝ≥0∞) := fun {n} hn ↦ by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, hu_coe hn]
  have htend : Tendsto (fun n : ℕ ↦ (widimEps (Dynamics.dynDist T d n) ε).toENNReal / (n : ℝ≥0∞))
      atTop (𝓝 (ENNReal.ofReal hu_sub.lim)) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu_sub.tendsto_lim hbdd)).congr'
      ((eventually_gt_atTop 0).mono fun _ hn ↦ hcast hn)
  have hlim_eq : ENNReal.ofReal hu_sub.lim = meanWidimEps T d ε := le_antisymm
    (le_sInf <| by
      rintro _ ⟨n, hn, rfl⟩
      exact (ENNReal.ofReal_le_ofReal (hu_sub.lim_le_div hbdd
        (Nat.ne_of_gt (Set.mem_Ici.mp hn)))).trans_eq (hcast hn))
    (ge_of_tendsto htend ((eventually_gt_atTop 0).mono fun _ hn ↦ meanWidimEps_le_div T d ε hn))
  rwa [← hlim_eq]

/-- **Mean dimension of a homeomorphism** via non-strict `widimEps`. -/
noncomputable def meanDimHomeo {X : Type u} [TopologicalSpace X] (T : X ≃ₜ X) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ d : X → X → ℝ, TopologicalSpace.IsCompatibleMetric d ∧
    ∃ ε : ℝ, 0 < ε ∧ v = meanWidimEps (⇑T) d ε}

/-- Definitional formula for `meanDimHomeo`. -/
theorem meanDimHomeo_def {X : Type u} [TopologicalSpace X] (T : X ≃ₜ X) :
    meanDimHomeo T = sSup {v : ℝ≥0∞ | ∃ d : X → X → ℝ, TopologicalSpace.IsCompatibleMetric d ∧
      ∃ ε : ℝ, 0 < ε ∧ v = meanWidimEps (⇑T) d ε} := by rfl

/-- **Exact bridge `meanDimHomeo T = Dynamics.meanDim T`** on topological spaces. -/
theorem meanDimHomeo_eq_dynamics_meanDim {X : Type u} [TopologicalSpace X] (T : X ≃ₜ X) :
    meanDimHomeo T = Dynamics.meanDim (⇑T) := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨d, hd, ε, hε, rfl⟩
    have hle : meanWidimEps (⇑T) d ε ≤ Dynamics.meanWidimWith (⇑T) d ε := le_sInf <| by
      rintro _ ⟨n, hn, rfl⟩
      exact (meanWidimEps_le_div (⇑T) d ε hn).trans
        (ENNReal.div_le_div_right (ENat.toENNReal_mono (widimEps_le_widimWith _ ε)) _)
    exact hle.trans (Dynamics.le_meanDim_of_isCompatibleMetric hd hε)
  · rintro _ ⟨d, hd, ε, hε, rfl⟩
    have hle : Dynamics.meanWidimWith (⇑T) d ε ≤ meanWidimEps (⇑T) d (ε / 2) := le_sInf <| by
      rintro _ ⟨n, hn, rfl⟩
      exact (Dynamics.meanWidimWith_le_div (⇑T) d ε hn).trans (ENNReal.div_le_div_right
        (ENat.toENNReal_mono (widimWith_le_widimEps_of_lt _ (half_lt_self hε))) _)
    exact hle.trans (le_sSup ⟨d, hd, ε / 2, half_pos hε, rfl⟩)

/-- Continuous-time subadditivity of `widimEps (flowBowenDistIcc ϕ d ·) ε` for
$T_1, T_2 \ge 0$. -/
theorem widimEps_flowBowenDistIcc_add_le {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    widimEps (flowBowenDistIcc ϕ d (T₁ + T₂)) ε ≤
      widimEps (flowBowenDistIcc ϕ d T₁) ε + widimEps (flowBowenDistIcc ϕ d T₂) ε := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · calc widimEps (flowBowenDistIcc ϕ d (T₁ + T₂)) ε
        ≤ widimEps (fun p q : X × X ↦
            max (flowBowenDistIcc ϕ d T₁ p.1 q.1) (flowBowenDistIcc ϕ d T₂ p.2 q.2)) ε :=
          widimEps_le_of_imp_le (g := fun x ↦ (x, ϕ T₁ x))
            (continuous_id.prodMk (ϕ.continuous_toFun T₁)) fun x x' h ↦ by
              rwa [flowBowenDistIcc_add_eq_max ϕ hd hT₁ hT₂]
      _ ≤ widimEps (flowBowenDistIcc ϕ d T₁) ε + widimEps (flowBowenDistIcc ϕ d T₂) ε :=
          widimEps_prod_le (isCompatibleMetric_flowBowenDistIcc ϕ hd T₁)
            (isCompatibleMetric_flowBowenDistIcc ϕ hd T₂) hε

/-- Horizon monotonicity of `widimEps (flowBowenDistIcc ϕ d ·) ε` for $0 \le T_1 \le T_2$. -/
theorem widimEps_flowBowenDistIcc_mono {X : Type u} [TopologicalSpace X]
    (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hle : T₁ ≤ T₂) :
    widimEps (flowBowenDistIcc ϕ d T₁) ε ≤ widimEps (flowBowenDistIcc ϕ d T₂) ε :=
  widimEps_le_of_imp_le continuous_id fun _ _ h ↦ (flowBowenDistIcc_le_iff ϕ hd).mpr fun t ht ↦ by
    rw [max_eq_left hT₁] at ht
    exact (flowBowenDistIcc_le_iff ϕ hd).mp h t ⟨ht.1, ht.2.trans (hle.trans (le_max_left T₂ 0))⟩

/-- Continuous-time scale-$\varepsilon$ mean width dimension
$\inf_{T > 0} \frac{1}{T} \mathrm{Widim}_\varepsilon(X, d^\phi_{[0, T]}) \in
\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def flowWidimScale {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sInf ((fun T : ℝ ↦ (widimEps (flowBowenDistIcc ϕ d T) ε).toENNReal / ENNReal.ofReal T) '' Ioi 0)

/-- Definitional formula for `flowWidimScale`. -/
theorem flowWidimScale_def {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (ε : ℝ) : flowWidimScale ϕ d ε = sInf ((fun T : ℝ ↦
      (widimEps (flowBowenDistIcc ϕ d T) ε).toENNReal / ENNReal.ofReal T) '' Ioi 0) := by rfl

/-- Upper bound `flowWidimScale ϕ d ε ≤ widimEps (flowBowenDistIcc ϕ d T) ε / T` for $T > 0$. -/
theorem flowWidimScale_le_div {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (d : X → X → ℝ) (ε : ℝ) {T : ℝ} (hT : 0 < T) :
    flowWidimScale ϕ d ε ≤ (widimEps (flowBowenDistIcc ϕ d T) ε).toENNReal / ENNReal.ofReal T :=
  sInf_le ⟨T, hT, rfl⟩

/-- Finiteness of `flowWidimScale ϕ d ε` on compact spaces for $\varepsilon > 0$. -/
theorem flowWidimScale_lt_top {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) : flowWidimScale ϕ d ε < ⊤ := by
  refine (flowWidimScale_le_div ϕ d ε zero_lt_one).trans_lt ?_
  rw [ENNReal.ofReal_one, div_one]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (widimEps_lt_top (isCompatibleMetric_flowBowenDistIcc ϕ hd 1) hε).ne
  rw [← hk, ENat.toENNReal_coe]; exact ENNReal.natCast_lt_top k

/-- Scale antitonicity of `flowWidimScale ϕ d` in $\varepsilon$. -/
theorem flowWidimScale_anti {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) (d : X → X → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) : flowWidimScale ϕ d ε₂ ≤ flowWidimScale ϕ d ε₁ := le_sInf <| by
  rintro _ ⟨T, hT, rfl⟩
  exact (flowWidimScale_le_div ϕ d ε₂ hT).trans
    (ENNReal.div_le_div_right (ENat.toENNReal_mono (widimEps_anti hε)) _)

/-- **Continuous-time Fekete convergence of flow width dimension** as $T \to +\infty$. -/
theorem tendsto_widimEps_flowBowenDistIcc_div_atTop {X : Type u} [TopologicalSpace X]
    [CompactSpace X] (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ ↦ (widimEps (flowBowenDistIcc ϕ d T) ε).toENNReal / ENNReal.ofReal T) atTop
      (𝓝 (flowWidimScale ϕ d ε)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ (eventually_gt_atTop 0).mono
    fun _ hT ↦ ha.trans_le (flowWidimScale_le_div ϕ d ε hT), fun b hb ↦ ?_⟩
  rw [flowWidimScale_def] at hb
  obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt ((nonempty_Ioi (a := (0 : ℝ))).image _) hb
  have hT₀_pos : 0 < T₀ := hT₀
  obtain ⟨k₀, hk₀⟩ := ENat.ne_top_iff_exists.mp
    (widimEps_lt_top (isCompatibleMetric_flowBowenDistIcc ϕ hd T₀) hε).ne
  have hpow_le : ∀ m : ℕ, widimEps (flowBowenDistIcc ϕ d ((m + 1 : ℕ) * T₀)) ε ≤
      (((m + 1) * k₀ : ℕ) : ℕ∞) := fun m ↦ by
    induction m with
    | zero => simpa using hk₀.symm.le
    | succ j ih =>
      rw [show ((j + 1 + 1 : ℕ) : ℝ) * T₀ = ((j + 1 : ℕ) : ℝ) * T₀ + T₀ by push_cast; ring,
        show (((j + 1 + 1) * k₀ : ℕ) : ℕ∞) = (((j + 1) * k₀ : ℕ) : ℕ∞) + (k₀ : ℕ∞) by
          push_cast; ring]
      exact (widimEps_flowBowenDistIcc_add_le ϕ hd hε
        (mul_nonneg (Nat.cast_nonneg _) hT₀_pos.le) hT₀_pos.le).trans
        (add_le_add ih hk₀.symm.le)
  have hval₀ : (widimEps (flowBowenDistIcc ϕ d T₀) ε).toENNReal / ENNReal.ofReal T₀ =
      ENNReal.ofReal ((k₀ : ℝ) / T₀) := by
    rw [← hk₀, ENat.toENNReal_coe, ENNReal.ofReal_div_of_pos hT₀_pos, ENNReal.ofReal_natCast]
  have hlim_aux : Tendsto (fun T : ℝ ↦ ENNReal.ofReal ((k₀ : ℝ) / T₀ + (k₀ : ℝ) / T)) atTop
      (𝓝 (ENNReal.ofReal ((k₀ : ℝ) / T₀ + 0))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
  rw [add_zero, ← hval₀] at hlim_aux
  refine (hlim_aux.eventually (gt_mem_nhds hlt)).mp ?_
  filter_upwards [eventually_gt_atTop 0] with T hT hT_lt
  let m : ℕ := ⌊T / T₀⌋₊
  have hm_le : (m : ℝ) * T₀ ≤ T :=
    (le_div_iff₀ hT₀_pos).mp (Nat.floor_le (div_nonneg hT.le hT₀_pos.le))
  have hT_lt_succ : T ≤ ((m + 1 : ℕ) : ℝ) * T₀ := by
    have hlt1 := (div_lt_iff₀ hT₀_pos).mp (Nat.lt_floor_add_one (T / T₀))
    push_cast; exact hlt1.le
  have hw_le : widimEps (flowBowenDistIcc ϕ d T) ε ≤ (((m + 1) * k₀ : ℕ) : ℕ∞) :=
    (widimEps_flowBowenDistIcc_mono ϕ hd hT.le hT_lt_succ).trans (hpow_le m)
  have hm_div : (m : ℝ) / T ≤ 1 / T₀ := by rw [div_le_div_iff₀ hT hT₀_pos]; linarith
  have heq : (((m + 1) * k₀ : ℕ) : ℕ∞).toENNReal / ENNReal.ofReal T =
      ENNReal.ofReal ((((m : ℝ) + 1) * (k₀ : ℝ)) / T) := by
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast ((m + 1) * k₀),
      ← ENNReal.ofReal_div_of_pos hT, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  refine ((ENNReal.div_le_div_right (ENat.toENNReal_mono hw_le) _).trans_eq heq).trans_lt ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hT_lt
  calc (((m : ℝ) + 1) * (k₀ : ℝ)) / T = ((m : ℝ) / T) * (k₀ : ℝ) + (k₀ : ℝ) / T := by ring
    _ ≤ (1 / T₀) * (k₀ : ℝ) + (k₀ : ℝ) / T :=
        add_le_add (mul_le_mul_of_nonneg_right hm_div (Nat.cast_nonneg k₀)) le_rfl
    _ = (k₀ : ℝ) / T₀ + (k₀ : ℝ) / T := by ring

/-- **Mean topological dimension of a continuous flow** $\phi$ on $X$. -/
noncomputable def flowMeanDim {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ d : X → X → ℝ, TopologicalSpace.IsCompatibleMetric d ∧
    ∃ ε : ℝ, 0 < ε ∧ v = flowWidimScale ϕ d ε}

/-- Definitional formula for `flowMeanDim`. -/
theorem flowMeanDim_def {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) :
    flowMeanDim ϕ = sSup {v : ℝ≥0∞ | ∃ d : X → X → ℝ, TopologicalSpace.IsCompatibleMetric d ∧
      ∃ ε : ℝ, 0 < ε ∧ v = flowWidimScale ϕ d ε} := by rfl

/-- Metric comparison bound for `flowWidimScale` under $d_2(x, x') \le \delta \implies
d_1(x, x') \le \varepsilon$. -/
theorem flowWidimScale_le_of_forall_le {X : Type u} [TopologicalSpace X]
    (ϕ : Flow ℝ X) {d₁ d₂ : X → X → ℝ}
    (hd₁ : TopologicalSpace.IsCompatibleMetric d₁) (hd₂ : TopologicalSpace.IsCompatibleMetric d₂)
    {ε δ : ℝ} (himp : ∀ x x' : X, d₂ x x' ≤ δ → d₁ x x' ≤ ε) :
    flowWidimScale ϕ d₁ ε ≤ flowWidimScale ϕ d₂ δ := le_sInf <| by
  rintro _ ⟨T, hT, rfl⟩
  exact (flowWidimScale_le_div ϕ d₁ ε hT).trans <|
    ENNReal.div_le_div_right (ENat.toENNReal_mono <| widimEps_le_of_imp_le continuous_id
      fun _ _ hle ↦ (flowBowenDistIcc_le_iff ϕ hd₁).mpr fun t ht ↦
        himp _ _ ((flowBowenDistIcc_le_iff ϕ hd₂).mp hle t ht)) _

/-- **Metric independence of flow mean dimension** on compact spaces. -/
theorem flowMeanDim_eq_sSup_flowWidimScale {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    flowMeanDim ϕ = sSup (flowWidimScale ϕ d '' Ioi 0) := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨d', hd', ε, hε, rfl⟩
    obtain ⟨δ, hδ, himp⟩ := hd'.exists_pos_forall_lt_of_compact hd hε
    exact (flowWidimScale_le_of_forall_le ϕ hd' hd
      fun x x' h ↦ (himp x x' (h.trans_lt (half_lt_self hδ))).le).trans
      (le_sSup ⟨δ / 2, half_pos hδ, rfl⟩)
  · rintro _ ⟨ε, hε, rfl⟩
    exact le_sSup ⟨d, hd, ε, hε, rfl⟩

/-- **Small-scale convergence of `flowWidimScale ϕ d ε` to `flowMeanDim ϕ`** as $\varepsilon \to
0^+$. -/
theorem tendsto_flowWidimScale_nhdsGT_zero {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) :
    Tendsto (flowWidimScale ϕ d) (𝓝[>] 0) (𝓝 (flowMeanDim ϕ)) := by
  rw [flowMeanDim_eq_sSup_flowWidimScale ϕ hd]
  exact AntitoneOn.tendsto_nhdsGT (fun _ _ _ _ hab ↦ flowWidimScale_anti ϕ d hab)
    (OrderTop.bddAbove _)

/-- **Time-$1$ identity for flow mean dimension**:
`flowMeanDim ϕ = meanDimHomeo (ϕ.toHomeomorph 1)`. -/
theorem flowMeanDim_eq_meanDimHomeo_one {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (ϕ : Flow ℝ X) :
    flowMeanDim ϕ = meanDimHomeo (ϕ.toHomeomorph 1) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  let d₁ := flowBowenDistIcc ϕ d 1
  have hd₁ : TopologicalSpace.IsCompatibleMetric d₁ := isCompatibleMetric_flowBowenDistIcc ϕ hd 1
  rw [flowMeanDim_eq_sSup_flowWidimScale ϕ hd, meanDimHomeo_eq_dynamics_meanDim,
    Dynamics.meanDim_eq_sSup_meanWidimWith (⇑(ϕ.toHomeomorph 1)) hd₁]
  have hmean_eq : ∀ {ε : ℝ}, 0 < ε →
      flowWidimScale ϕ d ε = meanWidimEps (⇑(ϕ.toHomeomorph 1)) d₁ ε := fun {ε} hε ↦
    tendsto_nhds_unique
      ((tendsto_widimEps_flowBowenDistIcc_div_atTop ϕ hd hε).comp tendsto_natCast_atTop_atTop)
      ((tendsto_widimEps_dynDist_div_atTop (ϕ.toHomeomorph 1).continuous hd₁ hε).congr'
        ((eventually_gt_atTop 0).mono fun n hn ↦ by
          dsimp only [Function.comp_apply]
          rw [dynDist_one_flowBowenDistIcc_eq ϕ hd hn, ENNReal.ofReal_natCast]))
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨ε, hε, rfl⟩
    rw [hmean_eq hε]
    have hle : meanWidimEps (⇑(ϕ.toHomeomorph 1)) d₁ ε ≤
        Dynamics.meanWidimWith (⇑(ϕ.toHomeomorph 1)) d₁ ε := le_sInf <| by
      rintro _ ⟨n, hn, rfl⟩
      exact (meanWidimEps_le_div _ d₁ ε hn).trans
        (ENNReal.div_le_div_right (ENat.toENNReal_mono (widimEps_le_widimWith _ ε)) _)
    exact hle.trans (le_sSup ⟨ε, hε, rfl⟩)
  · rintro _ ⟨ε, hε, rfl⟩
    have hle : Dynamics.meanWidimWith (⇑(ϕ.toHomeomorph 1)) d₁ ε ≤
        meanWidimEps (⇑(ϕ.toHomeomorph 1)) d₁ (ε / 2) := le_sInf <| by
      rintro _ ⟨n, hn, rfl⟩
      exact (Dynamics.meanWidimWith_le_div _ d₁ ε hn).trans (ENNReal.div_le_div_right
        (ENat.toENNReal_mono (widimWith_le_widimEps_of_lt _ (half_lt_self hε))) _)
    exact (hle.trans_eq (hmean_eq (half_pos hε)).symm).trans (le_sSup ⟨ε / 2, half_pos hε, rfl⟩)

/-- **Exact bridge `flowMeanDim ϕ = Dynamics.meanDim (ϕ.toHomeomorph 1)`** on compact metrizable
spaces. -/
theorem flowMeanDim_eq_dynamics_meanDim_one {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (ϕ : Flow ℝ X) :
    flowMeanDim ϕ = Dynamics.meanDim (⇑(ϕ.toHomeomorph 1)) :=
  (flowMeanDim_eq_meanDimHomeo_one ϕ).trans (meanDimHomeo_eq_dynamics_meanDim (ϕ.toHomeomorph 1))

/-- **Sharp scale-mean-dimension law for rescaled flows**:
`flowWidimScale ϕ_N d ε = ENNReal.ofReal |N| * flowWidimScale ϕ d ε`. -/
theorem flowWidimScale_rescaled_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ ϕ_N : Flow ℝ X) {N : ℝ} (hϕ_N : ∀ t x, ϕ_N t x = ϕ (N * t) x)
    {d : X → X → ℝ} (hd : TopologicalSpace.IsCompatibleMetric d) {ε : ℝ} (hε : 0 < ε) :
    flowWidimScale ϕ_N d ε = ENNReal.ofReal |N| * flowWidimScale ϕ d ε := by
  rcases lt_trichotomy N 0 with hN_neg | rfl | hN_pos
  · have hpos : 0 < -N := neg_pos.mpr hN_neg
    rw [abs_of_neg hN_neg]
    have hbowen : ∀ {T : ℝ}, 0 < T →
        widimEps (flowBowenDistIcc ϕ_N d T) ε = widimEps (flowBowenDistIcc ϕ d ((-N) * T)) ε :=
      fun {T} hT ↦ by
        let e : X ≃ₜ X := ϕ.toHomeomorph (N * T)
        have hdist := flowBowenDistIcc_rescaled_neg ϕ ϕ_N hN_neg hT hϕ_N hd
        exact le_antisymm
          (widimEps_le_of_imp_le e.continuous fun x x' h ↦ (hdist x x').trans_le h)
          (widimEps_le_of_imp_le e.symm.continuous fun y y' h ↦ by
            have hd_eq := hdist (e.symm y) (e.symm y')
            change _ = flowBowenDistIcc ϕ d ((-N) * T) (e (e.symm y)) (e (e.symm y')) at hd_eq
            rw [e.apply_symm_apply, e.apply_symm_apply] at hd_eq
            exact hd_eq.symm.trans_le h)
    refine tendsto_nhds_unique (tendsto_widimEps_flowBowenDistIcc_div_atTop ϕ_N hd hε)
      ((ENNReal.Tendsto.const_mul ((tendsto_widimEps_flowBowenDistIcc_div_atTop ϕ hd hε).comp
        (Tendsto.const_mul_atTop hpos tendsto_id)) (Or.inr ENNReal.ofReal_ne_top)).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with T hT
    dsimp only [Function.comp_apply, id_eq]
    rw [hbowen hT, ENNReal.ofReal_mul hpos.le, ← mul_div_assoc,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  · rw [abs_zero, ENNReal.ofReal_zero, zero_mul]
    have hconst : ∀ {T : ℝ}, 0 < T → flowBowenDistIcc ϕ_N d T = d := fun {T} _ ↦
      funext₂ fun x x' ↦ le_antisymm ((flowBowenDistIcc_le_iff ϕ_N hd).mpr fun t _ ↦ by
          simp_rw [hϕ_N, zero_mul, ϕ.map_zero_apply]; exact le_rfl)
        (by
          have hle : d (ϕ_N 0 x) (ϕ_N 0 x') ≤ flowBowenDistIcc ϕ_N d T x x' := by
            rw [flowBowenDistIcc_def, flowBowenDist_def]
            exact le_csSup (bddAbove_image_flow ϕ_N hd isCompact_Icc x x')
              (mem_image_of_mem _ ⟨le_rfl, le_max_right T 0⟩)
          simpa [hϕ_N, zero_mul, ϕ.map_zero_apply] using hle)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (widimEps_lt_top hd hε).ne
    have hlim0 : Tendsto (fun T : ℝ ↦ ENNReal.ofReal ((k : ℝ) / T)) atTop
        (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_id)
    rw [ENNReal.ofReal_zero] at hlim0
    refine tendsto_nhds_unique (tendsto_widimEps_flowBowenDistIcc_div_atTop ϕ_N hd hε)
      (hlim0.congr' ((eventually_gt_atTop 0).mono fun T hT ↦ ?_))
    dsimp only
    rw [hconst hT, ← hk, ENat.toENNReal_coe, ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_natCast]
  · rw [abs_of_pos hN_pos]
    refine tendsto_nhds_unique (tendsto_widimEps_flowBowenDistIcc_div_atTop ϕ_N hd hε)
      ((ENNReal.Tendsto.const_mul ((tendsto_widimEps_flowBowenDistIcc_div_atTop ϕ hd hε).comp
        (Tendsto.const_mul_atTop hN_pos tendsto_id)) (Or.inr ENNReal.ofReal_ne_top)).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with T hT
    dsimp only [Function.comp_apply, id_eq]
    rw [flowBowenDistIcc_rescaled_pos ϕ ϕ_N hN_pos hT hϕ_N hd, ENNReal.ofReal_mul hN_pos.le,
      ← mul_div_assoc,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hN_pos).ne' ENNReal.ofReal_ne_top]

/-- **Sharp $|N|$-scaling law for flow mean dimension**:
`flowMeanDim ϕ_N = ENNReal.ofReal |N| * flowMeanDim ϕ` for all $N \in \mathbb{R}$. -/
theorem flowMeanDim_rescaled_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (ϕ ϕ_N : Flow ℝ X) {N : ℝ}
    (hϕ_N : ∀ t x, ϕ_N t x = ϕ (N * t) x) :
    flowMeanDim ϕ_N = ENNReal.ofReal |N| * flowMeanDim ϕ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_isCompatibleMetric X
  rw [flowMeanDim_eq_sSup_flowWidimScale ϕ_N hd, flowMeanDim_eq_sSup_flowWidimScale ϕ hd]
  by_cases hN0 : N = 0
  · subst hN0; simp only [abs_zero, ENNReal.ofReal_zero, zero_mul]
    refine nonpos_iff_eq_zero.mp <| sSup_le ?_
    rintro _ ⟨ε, hε, rfl⟩
    rw [flowWidimScale_rescaled_eq ϕ ϕ_N hϕ_N hd hε, abs_zero, ENNReal.ofReal_zero, zero_mul]
  · rw [ENNReal.mul_sSup]
    refine le_antisymm (sSup_le ?_) (iSup₂_le ?_)
    · rintro _ ⟨ε, hε, rfl⟩
      rw [flowWidimScale_rescaled_eq ϕ ϕ_N hϕ_N hd hε]
      exact le_iSup₂ (f := fun y (_ : y ∈ flowWidimScale ϕ d '' Ioi 0) ↦ ENNReal.ofReal |N| * y)
        (flowWidimScale ϕ d ε) ⟨ε, hε, rfl⟩
    · rintro _ ⟨ε, hε, rfl⟩
      rw [← flowWidimScale_rescaled_eq ϕ ϕ_N hϕ_N hd hε]
      exact le_sSup ⟨ε, hε, rfl⟩

/-- Monotonicity of `flowMeanDim` under continuous injective flow-equivariant maps between
compact metrizable spaces. -/
theorem flowMeanDim_le_of_semiconj_injective {X : Type u} {Y : Type v} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] {ϕ : Flow ℝ X} {ψ : Flow ℝ Y} {f : X → Y}
    (hf : Continuous f) (hinj : Injective f) (hconj : ∀ t : ℝ, Semiconj f (ϕ t) (ψ t)) :
    flowMeanDim ϕ ≤ flowMeanDim ψ := by
  rw [flowMeanDim_eq_dynamics_meanDim_one ϕ, flowMeanDim_eq_dynamics_meanDim_one ψ]
  exact Dynamics.meanDim_le_of_semiconj_injective hf hinj (hconj 1)

end WidthAndMeanDimension

end Papers.arxiv_2602_22643
