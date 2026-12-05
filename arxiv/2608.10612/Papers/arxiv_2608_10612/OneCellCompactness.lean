module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.OneCellDerivativeBounds

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Diagonal Subsequence Extraction, `C`-Consistency, and Arzelà–Ascoli for `g_{Nkl}`

Compactness and diagonal subsequence infrastructure for Section 6.2 of *Morrey's Derivation of
Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612v1`, lines
2350–2525) under standard Lean axioms:

1. **Cantor diagonalization and `l`-consistency of `C(ρ₀, b)`**:
   * `cantor_diagonal_subseq`, `exists_subseq_forall_l_C_Nkl_rho_tendstoUniformlyOn`: diagonal
     subsequence along which `C_{N, 0, l}(ρ, b)` converges uniformly on compact subsets of
     `(0, ∞) × [0, ∞)` for every `l : ℕ`.
   * `C_limit_antitone_l`, `C_limit_eq_C0_on_Icc`: consistency `C_l(ρ₀, b) = C_0(ρ₀, b)` near `B₀`
     under `(6.3)`, propagating `C_0(ρ₀, B₀) > 0`, `HasDerivAt (C_l ρ₀) C_b B₀`, and the common
     dressed inverse temperature `A₀ = dressedTempInv B₀ (C_0 ρ₀ B₀) C_b` `(6.5)` to all `l ≥ 1`.
2. **Spatial shift identity, smoothness, and Arzelà–Ascoli extraction for `g_{Nkl}`**:
   * `g_Nkl_shift_x_eq`, `differentiableAt_g_Nkl_x`, `continuous_g_Nkl_joint`: spatial shift
     identity reducing `x`-regularity of `g_{Nkl}` to relative-coordinate differentiability.
   * `exists_subseq_g_Nkl_at_x`, `exists_subseq_g_Nkl_joint`: Arzelà–Ascoli compactness of
     `g_{N, k₁, l}` at fixed `x ∈ interior R` (unconditionally from `(6.3)`) and jointly on
     `interior R × (Fin l → Space3)` (under `DiffXBoundedConjecture`, `\label{conj:deri}`).

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 6.2, lines 2350–2525):
  - Diagonal `C_{Nkl}` extraction and `l`-consistency: `cantor_diagonal_subseq`,
    `exists_subseq_forall_l_C_Nkl_rho_tendstoUniformlyOn`, `C_limit_eq_C0_on_Icc`.
  - Arzelà–Ascoli subsequence extraction for `g_{N, k₁, l}`: `exists_subseq_g_Nkl_at_x`,
    `exists_subseq_g_Nkl_joint`.
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Cantor Diagonalization and `l`-Consistency of `C(ρ₀, b)` -/

/-- General Cantor diagonal subsequence extraction for any countable family of sequence properties
`P : ℕ → (ℕ → ℕ) → Prop` hereditary under subsequences and invariant under finite index shifts. -/
theorem cantor_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hhered : ∀ l (f χ : ℕ → ℕ), StrictMono χ → P l f → P l (f ∘ χ))
    (hshift : ∀ l (f : ℕ → ℕ), P l (fun m ↦ f (m + l)) → P l f)
    (hext : ∀ l (ψ : ℕ → ℕ), StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ P l (ψ ∘ φ))
    {ψ₀ : ℕ → ℕ} (hψ₀ : StrictMono ψ₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l : ℕ, P l (ψ₀ ∘ φ) := by
  let chain : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec
      (let hex := hext 0 ψ₀ hψ₀
       ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩)
      (fun l prev ↦
        let hex := hext (l + 1) (ψ₀ ∘ prev.1) (hψ₀.comp prev.2)
        ⟨prev.1 ∘ Classical.choose hex, prev.2.comp (Classical.choose_spec hex).1⟩)
  have hP_chain : ∀ l : ℕ, P l (ψ₀ ∘ (chain l).1) := fun l ↦ by
    cases l with
    | zero => exact (Classical.choose_spec (hext 0 ψ₀ hψ₀)).2
    | succ k =>
      exact (Classical.choose_spec (hext (k + 1) (ψ₀ ∘ (chain k).1) (hψ₀.comp (chain k).2))).2
  have hstep_ex : ∀ k : ℕ, ∃ χ : ℕ → ℕ, StrictMono χ ∧ (chain (k + 1)).1 = (chain k).1 ∘ χ :=
    fun k ↦
      let hex := hext (k + 1) (ψ₀ ∘ (chain k).1) (hψ₀.comp (chain k).2)
      ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩
  choose χ hχ_mono hχ_eq using hstep_ex
  let φ : ℕ → ℕ := fun m ↦ (chain m).1 m
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp only [φ]
    rw [hχ_eq m]
    exact (chain m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) ((hχ_mono m).id_le (m + 1)))
  let rel : ℕ → ℕ → (ℕ → ℕ) := fun l ↦ Nat.rec id (fun d prev ↦ prev ∘ χ (l + d))
  have hrel_mono : ∀ l d : ℕ, StrictMono (rel l d) := fun l d ↦ by
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hχ_mono (l + d))
  have hrel_eq : ∀ l d : ℕ, (chain (l + d)).1 = (chain l).1 ∘ rel l d := fun l d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      change (chain ((l + d) + 1)).1 = (chain l).1 ∘ (rel l d ∘ χ (l + d))
      rw [hχ_eq (l + d), ih]; rfl
  refine ⟨φ, hφ_mono, fun l ↦ hshift l (ψ₀ ∘ φ) ?_⟩
  let τ : ℕ → ℕ := fun m ↦ rel l m (m + l)
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp only [τ, rel]
    exact (hrel_mono l m)
      (lt_of_lt_of_le (by omega : m + l < m + 1 + l) ((hχ_mono (l + m)).id_le (m + 1 + l)))
  have hcomp_eq : (fun m ↦ (ψ₀ ∘ φ) (m + l)) = (ψ₀ ∘ (chain l).1) ∘ τ := by
    ext m
    dsimp only [Function.comp_apply, φ, τ]
    rw [Nat.add_comm m l, hrel_eq l m]; rfl
  rw [hcomp_eq]
  exact hhered l (ψ₀ ∘ (chain l).1) τ hτ_mono (hP_chain l)

/-- Shifting the index of a uniformly convergent sequence on `Kset` preserves uniform
convergence. -/
theorem tendstoUniformlyOn_of_shift_nat {α β : Type*} [PseudoMetricSpace β]
    {F : ℕ → α → β} {G : α → β} {Kset : Set α} {k : ℕ}
    (h : TendstoUniformlyOn (fun m ↦ F (m + k)) G atTop Kset) :
    TendstoUniformlyOn F G atTop Kset := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h ε hε)
  exact eventually_atTop.mpr ⟨M + k, fun m hm x hx ↦ by
    simpa only [Nat.sub_add_cancel (by omega : k ≤ m)] using hM (m - k) (by omega) x hx⟩

/-- Restricting a uniformly convergent sequence on `Kset` to a diverging index map preserves
uniform convergence. -/
theorem tendstoUniformlyOn_comp_subseq {α β : Type*} [PseudoMetricSpace β]
    {F : ℕ → α → β} {G : α → β} {Kset : Set α} {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) (h : TendstoUniformlyOn F G atTop Kset) :
    TendstoUniformlyOn (fun m ↦ F (χ m)) G atTop Kset := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact hχ.eventually (h ε hε)

private lemma tendsto_of_tendstoUniformlyOn_comp {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {F : ℕ → α → β} {f : α → β} {s : Set α} {g : ℕ → α} {x : α}
    (hunif : TendstoUniformlyOn F f atTop s) (hcont : ContinuousWithinAt f s x)
    (hg : Tendsto g atTop (𝓝 x)) (hmem : ∀ᶠ m in atTop, g m ∈ s) :
    Tendsto (fun m ↦ F m (g m)) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hg δ hδ, hmem] with m hu hgm hgs
  calc dist (F m (g m)) (f x)
      ≤ dist (F m (g m)) (f (g m)) + dist (f (g m)) (f x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hu (g m) hgs) (hδ_bd hgs hgm)
    _ = ε := add_halves ε

/-- Diagonal extraction across all `l : ℕ`: from any subsequence `ψ`, extract a further subsequence
`φ` along which `C_{ψ (φ m), 0, l}(ρ, b)` converges uniformly on compact subsets of
`(0, ∞) × [0, ∞)` for every `l : ℕ`. -/
theorem exists_subseq_forall_l_C_Nkl_rho_tendstoUniformlyOn {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {K D : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (C_fam : ℕ → ℝ → ℝ → ℝ),
      ∀ (l : ℕ) (Kset : Set (ℝ × ℝ)), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
        TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ (φ m)) 0 l K D Φ R p.1 p.2)
          (fun p ↦ C_fam l p.1 p.2) atTop Kset := by
  let P (l : ℕ) (f : ℕ → ℕ) : Prop :=
    ∃ C : ℝ → ℝ → ℝ, ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (f m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset
  obtain ⟨φ, hφ_mono, hP⟩ := cantor_diagonal_subseq (P := P)
    (fun l f χ hχ ⟨C, hC⟩ ↦ ⟨C, fun Kset hsub hcomp ↦
      tendstoUniformlyOn_comp_subseq hχ.tendsto_atTop (hC Kset hsub hcomp)⟩)
    (fun l f ⟨C, hC⟩ ↦ ⟨C, fun Kset hsub hcomp ↦
      tendstoUniformlyOn_of_shift_nat (hC Kset hsub hcomp)⟩)
    (fun l ψ' hψ' ↦ by
      obtain ⟨φ', hφ', C, hC⟩ :=
        exists_subseq_C_Nkl_rho_tendstoUniformlyOn hΦ 0 l hK hD hR_pos hψ'
      exact ⟨φ', hφ', C, hC⟩)
    hψ
  choose C_fam hC_fam using hP
  exact ⟨φ, hφ_mono, C_fam, hC_fam⟩

/-- Unconditional monotonicity `C_{l+1}(ρ, b) ≤ C_l(ρ, b)` and `C_l(ρ, b) ≤ C_0(ρ, b)` across all
`l : ℕ`, `ρ > 0`, and `b ≥ 0`. -/
theorem C_limit_antitone_l {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {K D : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C_fam : ℕ → ℝ → ℝ → ℝ}
    (hlim : ∀ (l : ℕ) (Kset : Set (ℝ × ℝ)), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C_fam l p.1 p.2) atTop Kset) :
    (∀ l : ℕ, ∀ ρ > 0, ∀ b ≥ 0, C_fam (l + 1) ρ b ≤ C_fam l ρ b) ∧
    (∀ l : ℕ, ∀ ρ > 0, ∀ b ≥ 0, C_fam l ρ b ≤ C_fam 0 ρ b) := by
  have hstep : ∀ l : ℕ, ∀ ρ > 0, ∀ b ≥ 0, C_fam (l + 1) ρ b ≤ C_fam l ρ b := by
    intro l ρ hρ b hb
    obtain ⟨C_mk, hC_mk_nn, hC_succ⟩ := C_Nkl_pow_succ_le_mul_shifted hΦ hK hD hρ
    let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
    have hn_lim : Tendsto n atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
        (by norm_num)
    let s_m : ℕ → ℝ := fun m ↦ 1 + (b / n m) * C_mk
    let b_m : ℕ → ℝ := fun m ↦ b / s_m m
    have hs_lim : Tendsto s_m atTop (𝓝 1) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop hn_lim).mul_const C_mk)
    have hb_lim : Tendsto b_m atTop (𝓝 b) := by
      simpa only [Pi.div_def, div_one] using tendsto_const_nhds.div hs_lim one_ne_zero
    have h2_lim : Tendsto (fun m ↦ (2 : ℝ) ^ ((n m)⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        tendsto_const_nhds.rpow (tendsto_inv_atTop_zero.comp hn_lim) (Or.inl two_ne_zero)
    let Kset : Set (ℝ × ℝ) := {ρ} ×ˢ Icc 0 (b + 1)
    have hKsub : Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦
      ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ, hp.2.1⟩
    have hKcomp : IsCompact Kset := isCompact_singleton.prod isCompact_Icc
    have hCl_cont := C_limit_continuousOn hΦ hK hD hR_pos hφ (hlim l)
    have hseq_K : ∀ᶠ m in atTop, (ρ, b_m m) ∈ Kset := by
      filter_upwards [hn_lim.eventually_gt_atTop 0] with m hn_pos
      have hs_ge1 : 1 ≤ s_m m :=
        le_add_of_nonneg_right (mul_nonneg (div_nonneg hb hn_pos.le) hC_mk_nn)
      exact ⟨mem_singleton ρ, ⟨div_nonneg hb (zero_lt_one.trans_le hs_ge1).le,
        (div_le_self hb hs_ge1).trans (by linarith)⟩⟩
    have hCl_bm : Tendsto (fun m ↦ C_Nkl_rho (φ m) 0 l K D Φ R ρ (b_m m)) atTop
        (𝓝 (C_fam l ρ b)) :=
      tendsto_of_tendstoUniformlyOn_comp (g := fun m ↦ (ρ, b_m m))
        (hlim l Kset hKsub hKcomp) ((hCl_cont (ρ, b) ⟨hρ, hb⟩).mono hKsub)
        (tendsto_const_nhds.prodMk_nhds hb_lim) hseq_K
    have hlhs_lim : Tendsto (fun m ↦ C_Nkl_rho (φ m) 0 (l + 1) K D Φ R ρ b) atTop
        (𝓝 (C_fam (l + 1) ρ b)) :=
      (hlim (l + 1) Kset hKsub hKcomp).tendsto_at (x := (ρ, b))
        ⟨mem_singleton ρ, ⟨hb, by linarith⟩⟩
    have hrhs_lim : Tendsto
        (fun m ↦ (2 : ℝ) ^ ((n m)⁻¹) * s_m m * C_Nkl_rho (φ m) 0 l K D Φ R ρ (b_m m))
        atTop (𝓝 (C_fam l ρ b)) := by
      simpa only [one_mul] using (h2_lim.mul hs_lim).mul hCl_bm
    refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
    filter_upwards [hφ.eventually_ge_atTop (l + 1), hn_lim.eventually_gt_atTop 0]
      with m hm_l hn_pos
    have h1 := hC_succ (l := l) (k := 0) (b := b) (R := R) hm_l hn_pos hb hR_pos
    dsimp only at h1
    have hs_pos : 0 < s_m m :=
      lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg hb hn_pos.le) hC_mk_nn))
    have hrpow := Real.rpow_le_rpow (C_Nkl_pow_nonneg ..) h1 (inv_nonneg.mpr hn_pos.le)
    rw [sub_zero] at hrpow
    have hrhs_eq : (2 * (s_m m) ^ (n m) *
        C_Nkl_pow (φ m) 0 l K ((ρ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R (b_m m)) ^
        (n m)⁻¹ =
        (2 : ℝ) ^ (n m)⁻¹ * s_m m * C_Nkl_rho (φ m) 0 l K D Φ R ρ (b_m m) := by
      rw [Real.mul_rpow (by positivity) (C_Nkl_pow_nonneg ..),
        Real.mul_rpow zero_le_two (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hs_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one,
        C_Nkl_rho_def, C_Nkl_def, sub_zero]
    rw [show 3 * (φ m : ℝ) / 2 = n m from rfl,
      show 1 + b / n m * C_mk = s_m m from rfl,
      show b / s_m m = b_m m from rfl, hrhs_eq] at hrpow
    rw [C_Nkl_rho_def, C_Nkl_def, sub_zero, show 3 * (φ m : ℝ) / 2 = n m from rfl]
    exact hrpow
  refine ⟨hstep, fun l ρ hρ b hb ↦ ?_⟩
  induction l with
  | zero => exact le_rfl
  | succ k ih => exact (hstep k ρ hρ b hb).trans ih

private lemma norm_integral_le_of_ae_bound_oc {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {g : α → ℝ}
    (hg : Integrable g μ) (hg_nn : ∀ x, 0 ≤ g x) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact (norm_integral_le_integral_norm f).trans (integral_mono_ae hf.norm hg h)
  · rw [integral_undef hf, norm_zero]; exact integral_nonneg hg_nn

private lemma D_Nkl_pow_zero_step_ub {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {m_bd : ℝ} (hm_bd_nn : 0 ≤ m_bd)
    (hm_bd : ∀ r > 0, -m_bd ≤ Φ r) {N j : ℕ} (hN : 1 ≤ N) (hj1 : j + 1 ≤ N)
    {K ε b' : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hb' : 0 ≤ b')
    {R : Set Space3} (hR_meas : MeasurableSet R) (hR_pos : 0 < volume.real R)
    {x_j : Config3 j} (hx_j : ∀ i : Fin j, x_j i ∈ R) {U : ℝ} (hU_nn : 0 ≤ U)
    (hU : ∀ x_next : Config3 (j + 1), (∀ i : Fin (j + 1), x_next i ∈ R) →
      D_Nkl_pow N 0 (j + 1) K ε Φ R x_next
        (b' / (1 + (b' / (3 * (N : ℝ) / 2)) * (2 * K * (j : ℝ) * m_bd))) ≤ U) :
    D_Nkl_pow N 0 j K ε Φ R x_j b' ≤
      (1 + (b' / (3 * (N : ℝ) / 2)) * (2 * K * (j : ℝ) * m_bd)) ^ (3 * (N : ℝ) / 2) * U := by
  let n : ℝ := 3 * (N : ℝ) / 2
  have hn_pos : 0 < n := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp only [n]; linarith
  let s_j : ℝ := 1 + (b' / n) * (2 * K * (j : ℝ) * m_bd)
  have hs_pos : 0 < s_j :=
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hb' hn_pos.le)
          (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg j)) hm_bd_nn)))
  let b_next : ℝ := b' / s_j
  let m_free : ℕ := N - j
  let m' : ℕ := N - (j + 1)
  let S_j : Set (Config3 m_free) := Set.pi Set.univ (fun _ : Fin m_free ↦ R)
  let S_j1 : Set (Config3 m') := Set.pi Set.univ (fun _ : Fin m' ↦ R)
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  obtain ⟨M_lb, hM_lb_nn, hW_lb⟩ :=
    free_plus_cross_bddBelow_ae hΦ hK hε x_j R (m := m_free)
  have hint_j : IntegrableOn (fun y : Config3 m_free ↦
      posPart (1 - (b' / n) * W_Nl_free K ε Φ y - (b' / n) * W_Nl_cross K ε Φ x_j y) ^ n) S_j :=
    (integrableOn_posPart_energy
      ((aestronglyMeasurable_wFree K ε hΦ_cont hε S_j).add
        (aestronglyMeasurable_wCross K ε hΦ_cont hε x_j S_j))
      hW_lb hM_lb_nn (div_nonneg hb' hn_pos.le) (p := n) hn_pos.le hR_pos).congr
      (Eventually.of_forall fun y ↦ congrArg (fun t ↦ posPart t ^ n)
        (by dsimp only [Pi.add_apply]; ring))
  let c0 : Fin m_free := ⟨0, by omega⟩
  obtain ⟨_, hFub⟩ := setIntegral_split_coord hj1 c0 hint_j
    (G := fun z y' ↦ posPart (1 - (b' / n) * omegaNl K ε Φ x_j z -
      (b' / n) * W_Nl_free K ε Φ y' -
      (b' / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') ^ n)
    fun y ↦ by
      let e_fin : Fin (m' + 1) ≃ Fin m_free := finCongr (by omega)
      let c' : Fin (m' + 1) := e_fin.symm c0
      have hsp := wFree_add_wCross_split_coord c' K ε Φ x_j (fun a ↦ y (e_fin a))
      have hfree_eq : W_Nl_free K ε Φ (fun a ↦ y (e_fin a)) = W_Nl_free K ε Φ y := by
        rw [W_Nl_free_def, W_Nl_free_def]; congr 1; simp_rw [sum_univ_erase_ite_db]
        rw [← e_fin.sum_comp (fun a ↦ ∑ b, if b = a then 0 else Φ (‖y a - y b‖ / ε))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← e_fin.sum_comp (fun b ↦ if b = e_fin a then 0 else Φ (‖y (e_fin a) - y b‖ / ε))]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [e_fin.injective.eq_iff]
      have hcr_eq : W_Nl_cross K ε Φ x_j (fun a ↦ y (e_fin a)) = W_Nl_cross K ε Φ x_j y := by
        rw [W_Nl_cross_def, W_Nl_cross_def]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦
          e_fin.sum_comp (fun a ↦ Φ (‖x_j i - y a‖ / ε))
      rw [hfree_eq, hcr_eq, show e_fin c' = c0 from e_fin.apply_symm_apply c0] at hsp
      dsimp only
      exact congrArg (fun t ↦ posPart t ^ n) (by linear_combination -(b' / n) * hsp)
  have hnull_pts : ∀ᵐ z ∂(volume.restrict R), ∀ i : Fin j, z ≠ x_j i := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff, show {z : Space3 | ¬ ∀ i : Fin j, z ≠ x_j i} =
      ⋃ i : Fin j, ({x_j i} : Set Space3) by ext z; simp [eq_comm]]
    exact measure_iUnion_null_iff.mpr fun i ↦ measure_singleton (x_j i)
  let I_z (z : Space3) : ℝ :=
    ∫ y' in S_j1, posPart (1 - (b' / n) * omegaNl K ε Φ x_j z -
      (b' / n) * W_Nl_free K ε Φ y' -
      (b' / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') ^ n
  have hIz_nn : ∀ z : Space3, 0 ≤ I_z z := fun z ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _
  let B_const : ℝ := s_j ^ n * volume.real R ^ ((m' : ℕ) : ℝ) * U
  have hB_nn : 0 ≤ B_const :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg hR_pos.le _)) hU_nn
  have hae_z : ∀ᵐ z ∂(volume.restrict R), ‖I_z z‖ ≤ B_const := by
    filter_upwards [ae_restrict_mem hR_meas, hnull_pts] with z hz hdisj
    rw [Real.norm_of_nonneg (hIz_nn z)]
    have hω_lb : -(2 * K * (j : ℝ) * m_bd) ≤ omegaNl K ε Φ x_j z := by
      rw [omegaNl_def]
      have hsum_lb : -((j : ℝ) * m_bd) ≤ ∑ i : Fin j, Φ (‖x_j i - z‖ / ε) := by
        calc -((j : ℝ) * m_bd) = ∑ _i : Fin j, (-m_bd) := by simp [mul_comm]
          _ ≤ ∑ i : Fin j, Φ (‖x_j i - z‖ / ε) :=
              Finset.sum_le_sum fun i _ ↦ hm_bd _
                (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj i).symm)) hε)
      have hmul := mul_le_mul_of_nonneg_left hsum_lb (by positivity : 0 ≤ 2 * K)
      linarith only [hmul]
    obtain ⟨M_lb1, hM_lb1_nn, hW_lb1⟩ :=
      free_plus_cross_bddBelow_ae hΦ hK hε (Fin.snoc x_j z) R (m := m')
    have hint_j1 : IntegrableOn (fun y' : Config3 m' ↦
        posPart (1 - (b_next / n) * W_Nl_free K ε Φ y' -
          (b_next / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') ^ n) S_j1 :=
      (integrableOn_posPart_energy
        ((aestronglyMeasurable_wFree K ε hΦ_cont hε S_j1).add
          (aestronglyMeasurable_wCross K ε hΦ_cont hε (Fin.snoc x_j z) S_j1))
        hW_lb1 hM_lb1_nn (div_nonneg (div_nonneg hb' hs_pos.le) hn_pos.le) (p := n) hn_pos.le
        hR_pos).congr (Eventually.of_forall fun y' ↦ congrArg (fun t ↦ posPart t ^ n)
          (by dsimp only [Pi.add_apply]; ring))
    have hpt_y' : ∀ y' : Config3 m',
        ‖posPart (1 - (b' / n) * omegaNl K ε Φ x_j z -
          (b' / n) * W_Nl_free K ε Φ y' -
          (b' / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') ^ n‖ ≤
        s_j ^ n * posPart (1 - (b_next / n) * W_Nl_free K ε Φ y' -
          (b_next / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') ^ n := fun y' ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)]
      have hb_eq : s_j * b_next = b' := mul_div_cancel₀ b' hs_pos.ne'
      have harg_le : 1 - (b' / n) * omegaNl K ε Φ x_j z -
          (b' / n) * W_Nl_free K ε Φ y' -
          (b' / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y' ≤
          s_j * (1 - (b_next / n) * W_Nl_free K ε Φ y' -
            (b_next / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') := by
        have h1 := mul_le_mul_of_nonneg_left hω_lb (div_nonneg hb' hn_pos.le)
        have h2 : s_j * (1 - (b_next / n) * W_Nl_free K ε Φ y' -
            (b_next / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') =
            s_j - ((s_j * b_next) / n) * W_Nl_free K ε Φ y' -
              ((s_j * b_next) / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y' := by ring
        rw [h2, hb_eq]; dsimp only [s_j]; linarith only [h1]
      have hp_le : posPart (1 - (b' / n) * omegaNl K ε Φ x_j z -
          (b' / n) * W_Nl_free K ε Φ y' -
          (b' / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') ≤
          s_j * posPart (1 - (b_next / n) * W_Nl_free K ε Φ y' -
            (b_next / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') := by
        rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ hs_pos.le, mul_zero]
        exact max_le_max_right 0 harg_le
      exact (Real.rpow_le_rpow (posPart_nonneg _) hp_le hn_pos.le).trans_eq
        (Real.mul_rpow hs_pos.le (posPart_nonneg _))
    have hIz_le1 := norm_integral_le_of_ae_bound_oc (hint_j1.const_mul (s_j ^ n))
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg hs_pos.le _)
        (Real.rpow_nonneg (posPart_nonneg _) _))
      (Eventually.of_forall hpt_y')
    rw [Real.norm_of_nonneg (hIz_nn z), integral_const_mul] at hIz_le1
    let x_snoc : Config3 (j + 1) := Fin.snoc x_j z
    have hx_next : ∀ i : Fin (j + 1), x_snoc i ∈ R := fun i ↦
      Fin.lastCases (by simpa only [x_snoc, Fin.snoc_last] using hz)
        (fun i₀ ↦ by simpa only [x_snoc, Fin.snoc_castSucc] using hx_j i₀) i
    have hD_next := hU x_snoc hx_next
    have hint_le_U : ∫ y' in S_j1, posPart (1 - (b_next / n) * W_Nl_free K ε Φ y' -
        (b_next / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') ^ n ≤
        volume.real R ^ ((m' : ℕ) : ℝ) * U := by
      have hmul := mul_le_mul_of_nonneg_left hD_next
        (Real.rpow_nonneg hR_pos.le ((m' : ℕ) : ℝ))
      rw [D_Nkl_pow_def] at hmul
      dsimp only [x_snoc] at hmul
      rw [sub_zero, ← mul_assoc, ← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero,
        one_mul] at hmul
      exact hmul
    calc I_z z
        ≤ s_j ^ n * ∫ y' in S_j1, posPart (1 - (b_next / n) * W_Nl_free K ε Φ y' -
            (b_next / n) * W_Nl_cross K ε Φ (Fin.snoc x_j z) y') ^ n := hIz_le1
      _ ≤ s_j ^ n * (volume.real R ^ ((m' : ℕ) : ℝ) * U) :=
          mul_le_mul_of_nonneg_left hint_le_U (Real.rpow_nonneg hs_pos.le _)
      _ = B_const := by dsimp only [B_const]; ring
  have h_fin_R : Fact (volume R < ⊤) := ⟨volume_lt_top_of_real_pos hR_pos⟩
  have : IsFiniteMeasure (volume.restrict R) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h_fin_R.out⟩
  have htot_le := norm_integral_le_of_ae_bound_oc (integrable_const B_const)
    (fun _ ↦ hB_nn) hae_z
  have htot_nn : 0 ≤ ∫ z in R, I_z z := integral_nonneg hIz_nn
  rw [Real.norm_of_nonneg htot_nn, setIntegral_const, smul_eq_mul] at htot_le
  rw [D_Nkl_pow_def]; dsimp only
  rw [sub_zero, show (3 * (N : ℝ) / 2) = n from rfl, hFub]
  have hvol_eq : volume.real R ^ (-((m_free : ℕ) : ℝ)) *
      (volume.real R * (s_j ^ n * volume.real R ^ ((m' : ℕ) : ℝ) * U)) = s_j ^ n * U := by
    have h1 : volume.real R ^ (-((m_free : ℕ) : ℝ)) *
        (volume.real R * volume.real R ^ ((m' : ℕ) : ℝ)) = 1 := by
      conv_lhs => rw [show volume.real R * volume.real R ^ ((m' : ℕ) : ℝ) =
        volume.real R ^ (1 : ℝ) * volume.real R ^ ((m' : ℕ) : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
      have hm_eq : -((m_free : ℕ) : ℝ) + (1 + ((m' : ℕ) : ℝ)) = 0 := by
        have : m_free = m' + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]; ring
      rw [hm_eq, Real.rpow_zero]
    calc volume.real R ^ (-((m_free : ℕ) : ℝ)) *
          (volume.real R * (s_j ^ n * volume.real R ^ ((m' : ℕ) : ℝ) * U))
        = (volume.real R ^ (-((m_free : ℕ) : ℝ)) *
            (volume.real R * volume.real R ^ ((m' : ℕ) : ℝ))) * (s_j ^ n * U) := by ring
      _ = s_j ^ n * U := by rw [h1, one_mul]
  exact (mul_le_mul_of_nonneg_left htot_le (Real.rpow_nonneg hR_pos.le _)).trans_eq hvol_eq

/-- Under `(6.3)` at level `l` around `B₀` (`|b - B₀| ≤ δ_b`), `C_fam l ρ₀ b = C_fam 0 ρ₀ b` on
`Icc (max (B₀ - δ_b / 2) (B₀ / 2)) (B₀ + δ_b / 2)`, hence `C_fam l ρ₀ B₀ = C_fam 0 ρ₀ B₀ > 0`
and `HasDerivAt (C_fam l ρ₀) C_b B₀`. -/
theorem C_limit_eq_C0_on_Icc {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ)
    {K D ρ₀ B₀ C_b δ_b m_corr M_corr : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (hB₀ : 0 < B₀) (hδ_b : 0 < δ_b) (_hm_pos : 0 < m_corr)
    {R : Set Space3} (hR_meas : MeasurableSet R) (hR_pos : 0 < volume.real R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C_fam : ℕ → ℝ → ℝ → ℝ}
    (hlim : ∀ (l' : ℕ) (Kset : Set (ℝ × ℝ)), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l' K D Φ R p.1 p.2)
        (fun p ↦ C_fam l' p.1 p.2) atTop Kset)
    (hC0_pos : 0 < C_fam 0 ρ₀ B₀) (hC0_b : HasDerivAt (C_fam 0 ρ₀) C_b B₀)
    (hg_bd : ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      ∀ (x : Space3) (ξ : Fin l → Space3),
        (∀ j : Fin l, x + εm • ξ j ∈ R) →
        ∀ b : ℝ, |b - B₀| ≤ δ_b →
          m_corr ≤ g_Nkl (φ m) k₁ l K εm Φ R x ξ b ∧
            g_Nkl (φ m) k₁ l K εm Φ R x ξ b ≤ M_corr) :
    let a₀ := max (B₀ - δ_b / 2) (B₀ / 2)
    let d₀ := B₀ + δ_b / 2
    (∀ b ∈ Icc a₀ d₀, C_fam l ρ₀ b = C_fam 0 ρ₀ b) ∧
    0 < C_fam l ρ₀ B₀ ∧
    HasDerivAt (C_fam l ρ₀) C_b B₀ ∧
    dressedTempInv B₀ (C_fam l ρ₀ B₀) C_b = dressedTempInv B₀ (C_fam 0 ρ₀ B₀) C_b := by
  intro a₀ d₀
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le (half_pos hB₀) (le_max_right _ _)
  have hB₀_in : B₀ ∈ Ioo a₀ d₀ :=
    ⟨max_lt (by linarith) (half_lt_self hB₀), by dsimp only [d₀]; linarith⟩
  have hanti := (C_limit_antitone_l hΦ hK hD hR_pos hφ hlim).2
  have heq_on : ∀ b ∈ Icc a₀ d₀, C_fam l ρ₀ b = C_fam 0 ρ₀ b := by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · intro _ _; rfl
    intro b hb
    have hb_pos : 0 < b := ha₀_pos.trans_le hb.1
    have hle_0 : C_fam l ρ₀ b ≤ C_fam 0 ρ₀ b := hanti l ρ₀ hρ₀ b hb_pos.le
    refine le_antisymm hle_0 ?_
    obtain ⟨m_bd, hm_bd_nn, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
    obtain ⟨L_D, hLD_nn, _, hsq_D⟩ := D_Nkl_pow_squeeze_db hΦ l
    let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
    let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    have hn_lim : Tendsto n atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
        (by norm_num)
    let b_seq (m : ℕ) : ℕ → ℝ :=
      Nat.rec b (fun j prev ↦ prev / (1 + (prev / n m) * (2 * K * (j : ℝ) * m_bd)))
    let s_step (m j : ℕ) : ℝ := 1 + (b_seq m j / n m) * (2 * K * (j : ℝ) * m_bd)
    have hb_seq_props : ∀ {m : ℕ}, 0 < n m → ∀ j : ℕ,
        0 ≤ b_seq m j ∧ b_seq m j ≤ b ∧
        b - b_seq m j ≤ b ^ 2 * (2 * K * ((j * j : ℕ) : ℝ) * m_bd) / n m := by
      intro m hn_pos j
      induction j with
      | zero => simp [b_seq, hb_pos.le]
      | succ j ih =>
        obtain ⟨h_nn, h_le, h_diff⟩ := ih
        have hs_ge1 : 1 ≤ s_step m j :=
          le_add_of_nonneg_right
            (mul_nonneg (div_nonneg h_nn hn_pos.le)
              (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg j)) hm_bd_nn))
        have hs_pos : 0 < s_step m j := zero_lt_one.trans_le hs_ge1
        have hnext_nn : 0 ≤ b_seq m (j + 1) := div_nonneg h_nn hs_pos.le
        have hnext_le : b_seq m (j + 1) ≤ b_seq m j := div_le_self h_nn hs_ge1
        have hstep_diff : b_seq m j - b_seq m (j + 1) ≤
            b ^ 2 * (2 * K * (j : ℝ) * m_bd) / n m := by
          have h1 : b_seq m j - b_seq m (j + 1) = b_seq m j * (s_step m j - 1) / s_step m j := by
            change b_seq m j - b_seq m j / s_step m j = _
            field_simp [hs_pos.ne']
          rw [h1]
          calc b_seq m j * (s_step m j - 1) / s_step m j
              ≤ b_seq m j * (s_step m j - 1) :=
                div_le_self (mul_nonneg h_nn (sub_nonneg.mpr hs_ge1)) hs_ge1
            _ = (b_seq m j * b_seq m j) * (2 * K * (j : ℝ) * m_bd / n m) := by
                dsimp only [s_step]; ring
            _ ≤ (b * b) * (2 * K * (j : ℝ) * m_bd / n m) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul h_le h_le h_nn (ha₀_pos.le.trans hb.1))
                  (div_nonneg
                    (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg j)) hm_bd_nn)
                    hn_pos.le)
            _ = b ^ 2 * (2 * K * (j : ℝ) * m_bd) / n m := by ring
        refine ⟨hnext_nn, hnext_le.trans h_le, ?_⟩
        have hj_sq : ((j * j : ℕ) : ℝ) + (j : ℝ) ≤ (((j + 1) * (j + 1) : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        have hsum_le : b ^ 2 * (2 * K * ((j * j : ℕ) : ℝ) * m_bd) / n m +
            b ^ 2 * (2 * K * (j : ℝ) * m_bd) / n m ≤
            b ^ 2 * (2 * K * (((j + 1) * (j + 1) : ℕ) : ℝ) * m_bd) / n m := by
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have hfac : b ^ 2 * (2 * K * ((j * j : ℕ) : ℝ) * m_bd) +
              b ^ 2 * (2 * K * (j : ℝ) * m_bd) =
              (b ^ 2 * 2 * K * m_bd) * (((j * j : ℕ) : ℝ) + (j : ℝ)) := by ring
          rw [hfac, show b ^ 2 * (2 * K * (((j + 1) * (j + 1) : ℕ) : ℝ) * m_bd) =
            (b ^ 2 * 2 * K * m_bd) * (((j + 1) * (j + 1) : ℕ) : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left hj_sq (by positivity)
        linarith only [h_diff, hstep_diff, hsum_le]
    let M_sh : ℝ := b ^ 2 * (2 * K * ((l * l : ℕ) : ℝ) * m_bd)
    let M_top : ℝ := (1 + (2 / 3) * b * K * L_D) ^ k₁ * max M_corr 1
    have hM_top_pos : 0 < M_top := by dsimp only [M_top]; positivity
    have hb_l_lim : Tendsto (fun m ↦ b_seq m l) atTop (𝓝 b) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hn_lim.eventually_gt_atTop (max 1 ((M_sh + 1) / ε))] with m hm
      have hn_pos : 0 < n m := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hm.le)
      obtain ⟨_, h_le, h_diff⟩ := hb_seq_props hn_pos l
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_le)]
      have hgt : (M_sh + 1) / ε < n m := lt_of_le_of_lt (le_max_right _ _) hm
      calc b - b_seq m l ≤ M_sh / n m := h_diff
        _ < (M_sh + 1) / n m := div_lt_div_of_pos_right (lt_add_one M_sh) hn_pos
        _ < (M_sh + 1) / ((M_sh + 1) / ε) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hgt
        _ = ε := by field_simp [(by positivity : M_sh + 1 ≠ 0)]
    have hC0_lim : Tendsto (fun m ↦ C_Nkl_rho (φ m) 0 0 K D Φ R ρ₀ b) atTop
        (𝓝 (C_fam 0 ρ₀ b)) := by
      let K0 : Set (ℝ × ℝ) := {ρ₀} ×ˢ Icc 0 (b + 1)
      exact (hlim 0 K0
        (fun p hp ↦ ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀, hp.2.1⟩)
        (isCompact_singleton.prod isCompact_Icc)).tendsto_at (x := (ρ₀, b))
        ⟨mem_singleton ρ₀, ⟨hb_pos.le, by linarith⟩⟩
    have hCk_unif := tendstoUniformlyOn_C_Nkl_rho_of_zero hΦ (5 / 2) l hK hD hR_pos hφ (hlim l)
      ({ρ₀} ×ˢ Icc 0 (b + 1))
      (fun p hp ↦ ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀, hp.2.1⟩)
      (isCompact_singleton.prod isCompact_Icc)
    have hCl_cont := C_limit_continuousOn hΦ hK hD hR_pos hφ (hlim l)
    have hCk_bl_lim : Tendsto
        (fun m ↦ C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) atTop (𝓝 (C_fam l ρ₀ b)) := by
      have hseq_in : ∀ᶠ m in atTop, (ρ₀, b_seq m l) ∈ ({ρ₀} : Set ℝ) ×ˢ Icc 0 (b + 1) := by
        filter_upwards [hn_lim.eventually_gt_atTop 0] with m hn_pos
        obtain ⟨h_nn, h_le, _⟩ := hb_seq_props hn_pos l
        exact ⟨mem_singleton ρ₀, ⟨h_nn, h_le.trans (by linarith)⟩⟩
      exact (tendsto_of_tendstoUniformlyOn_comp (g := fun m ↦ (ρ₀, b_seq m l)) hCk_unif
        ((hCl_cont (ρ₀, b) ⟨hρ₀, hb_pos.le⟩).mono
          (fun p hp ↦ ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀, hp.2.1⟩))
        (tendsto_const_nhds.prodMk_nhds hb_l_lim) hseq_in).congr
        fun m ↦ by rw [C_Nkl_rho_def]
    have hM_rpow_lim : Tendsto (fun m ↦ M_top ^ ((n m)⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        tendsto_const_nhds.rpow (tendsto_inv_atTop_zero.comp hn_lim) (Or.inl hM_top_pos.ne')
    have hexp_lim : Tendsto (fun m ↦ (n m - k₁) / n m) atTop (𝓝 1) := by
      have hev : (fun m ↦ (n m - k₁) / n m) =ᶠ[atTop] fun m ↦ 1 - k₁ / n m := by
        filter_upwards [hn_lim.eventually_gt_atTop 0] with m hn_pos
        rw [sub_div, div_self hn_pos.ne']
      refine Tendsto.congr' hev.symm ?_
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_lim)
    have hCk_pow_lim : Tendsto
        (fun m ↦ (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ ((n m - k₁) / n m))
        atTop (𝓝 (C_fam l ρ₀ b)) := by
      simpa only [Function.comp_def, Real.rpow_one] using
        (Real.continuousAt_rpow_of_pos (C_fam l ρ₀ b, 1) zero_lt_one).tendsto.comp
          (hCk_bl_lim.prodMk_nhds hexp_lim)
    have hprod_s_lim : Tendsto (fun m ↦ ∏ r ∈ Finset.range l, s_step m r) atTop (𝓝 1) := by
      have hterm : ∀ r : ℕ, Tendsto (fun m ↦ s_step m r) atTop (𝓝 1) := fun r ↦ by
        rw [Metric.tendsto_nhds]; intro ε hε
        let C_r : ℝ := b * (2 * K * (r : ℝ) * m_bd) + 1
        have hCr_pos : 0 < C_r := by dsimp only [C_r]; positivity
        filter_upwards [hn_lim.eventually_gt_atTop (max 1 (C_r / ε))] with m hm
        have hn_pos : 0 < n m := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hm.le)
        obtain ⟨h_nn, h_le, _⟩ := hb_seq_props hn_pos r
        dsimp only [s_step]
        rw [Real.dist_eq, add_sub_cancel_left,
          abs_of_nonneg (mul_nonneg (div_nonneg h_nn hn_pos.le)
            (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg r)) hm_bd_nn))]
        have hnum : b_seq m r * (2 * K * (r : ℝ) * m_bd) < C_r := by
          dsimp only [C_r]
          have h1 := mul_le_mul_of_nonneg_right h_le
            (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * K) (Nat.cast_nonneg r)) hm_bd_nn)
          linarith only [h1]
        have hgt : C_r / ε < n m := lt_of_le_of_lt (le_max_right _ _) hm
        calc (b_seq m r / n m) * (2 * K * (r : ℝ) * m_bd)
            = (b_seq m r * (2 * K * (r : ℝ) * m_bd)) / n m := div_mul_eq_mul_div _ _ _
          _ < C_r / n m := div_lt_div_of_pos_right hnum hn_pos
          _ < C_r / (C_r / ε) := div_lt_div_of_pos_left hCr_pos (div_pos hCr_pos hε) hgt
          _ = ε := div_div_cancel₀ hCr_pos.ne'
      have hind_p : ∀ d : ℕ, Tendsto (fun m ↦ ∏ r ∈ Finset.range d, s_step m r) atTop (𝓝 1) := by
        intro d; induction d with
        | zero => simpa only [Finset.prod_range_zero] using tendsto_const_nhds
        | succ d ih =>
          simpa only [Finset.prod_range_succ, one_mul] using ih.mul (hterm d)
      exact hind_p l
    have hrhs_lim : Tendsto
        (fun m ↦ (∏ r ∈ Finset.range l, s_step m r) * M_top ^ ((n m)⁻¹) *
          (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ ((n m - k₁) / n m))
        atTop (𝓝 (C_fam l ρ₀ b)) := by
      simpa only [one_mul] using (hprod_s_lim.mul hM_rpow_lim).mul hCk_pow_lim
    refine le_of_tendsto_of_tendsto hC0_lim hrhs_lim ?_
    filter_upwards [hφ.eventually_ge_atTop (l + 1),
      hn_lim.eventually_gt_atTop (max (k₁ + 1) (2 * M_sh / δ_b + 1)), hg_bd]
      with m hm_l hnk hgb
    have hN1 : 1 ≤ φ m := by omega
    have hl_le : l ≤ φ m := by omega
    have hnk1 : k₁ + 1 < n m := (le_max_left _ _).trans_lt hnk
    have hnk_sh : 2 * M_sh / δ_b + 1 < n m := (le_max_right _ _).trans_lt hnk
    have hk₁_pos : 0 < k₁ := by dsimp only [k₁]; positivity
    have hn_pos : 0 < n m := by linarith
    have hε_pos : 0 < εm m :=
      Real.rpow_pos_of_pos (div_pos (mul_pos hρ₀ hR_pos)
        (mul_pos (Nat.cast_pos.mpr (by omega)) hD)) _
    obtain ⟨hbl_nn, hbl_le, hbl_diff⟩ := hb_seq_props hn_pos l
    have hbl_dist : |b_seq m l - B₀| ≤ δ_b := by
      have hsh_lt : M_sh / n m < δ_b / 2 := (div_lt_iff₀ hn_pos).mpr (by
        have h1 := mul_lt_mul_of_pos_right hnk_sh hδ_b
        rw [add_mul, div_mul_cancel₀ _ hδ_b.ne', one_mul] at h1
        linarith only [h1, hδ_b])
      have hb_hi : b ≤ B₀ + δ_b / 2 := hb.2
      have hb_lo : B₀ - δ_b / 2 ≤ b := (le_max_left _ _).trans hb.1
      exact abs_sub_le_iff.mpr ⟨by linarith only [hbl_le, hb_hi, hδ_b],
        by linarith only [hbl_diff, hsh_lt, hb_lo]⟩
    let U_l : ℝ :=
      M_top * (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ (n m - k₁)
    have hUl_nn : 0 ≤ U_l :=
      mul_nonneg hM_top_pos.le (Real.rpow_nonneg (C_Nkl_nonneg ..) _)
    have hbase_l : ∀ x_l : Config3 l, (∀ i : Fin l, x_l i ∈ R) →
        D_Nkl_pow (φ m) 0 l K (εm m) Φ R x_l (b_seq m l) ≤ U_l := by
      intro x_l hx_l
      let i0 : Fin l := ⟨0, hl_pos⟩
      let x_pt : Space3 := x_l i0
      let ξ_pt : Fin l → Space3 := fun i ↦ (εm m)⁻¹ • (x_l i - x_pt)
      have hx_eq : (fun i : Fin l ↦ x_pt + εm m • ξ_pt i) = x_l := by
        ext1 i; dsimp only [ξ_pt]; rw [smul_inv_smul₀ hε_pos.ne', add_sub_cancel]
      have hx_in : ∀ i : Fin l, x_pt + εm m • ξ_pt i ∈ R := fun i ↦ by
        rw [congrFun hx_eq i]; exact hx_l i
      have hgb_pt := hgb x_pt ξ_pt hx_in (b_seq m l) hbl_dist
      have hCk_ne : (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ (n m - k₁) ≠ 0 := by
        intro h0
        have hg0 : g_Nkl (φ m) k₁ l K (εm m) Φ R x_pt ξ_pt (b_seq m l) = 0 := by
          rw [g_Nkl_def, gamma_Nkl_def]
          change D_Nkl_pow (φ m) k₁ l K (εm m) Φ R _ (b_seq m l) /
            (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ (n m - k₁) = 0
          rw [h0, div_zero]
        linarith only [_hm_pos, hg0, hgb_pt.1]
      have hDk1 : D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x_l (b_seq m l) ≤
          max M_corr 1 * (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ (n m - k₁) := by
        have h1 : D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x_l (b_seq m l) =
            g_Nkl (φ m) k₁ l K (εm m) Φ R x_pt ξ_pt (b_seq m l) *
              (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ (n m - k₁) := by
          rw [← hx_eq, g_Nkl_def, gamma_Nkl_def]
          exact (div_mul_cancel₀ _ hCk_ne).symm
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hgb_pt.2.trans (le_max_left _ _))
          (Real.rpow_nonneg (C_Nkl_nonneg ..) _)
      have hsq0 := hsq_D x_l hN1 hl_le hk₁_pos.le ((lt_add_one k₁).trans hnk1) hK hε_pos
        hbl_nn hR_pos
      rw [sub_zero] at hsq0
      have hA_le : 1 + (2 / 3) * b_seq m l * K * L_D ≤ 1 + (2 / 3) * b * K * L_D := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbl_le (by norm_num : (0 : ℝ) ≤ 2 / 3))
          (mul_nonneg hK hLD_nn)
        linarith only [h1]
      calc D_Nkl_pow (φ m) 0 l K (εm m) Φ R x_l (b_seq m l)
          ≤ (1 + (2 / 3) * b_seq m l * K * L_D) ^ k₁ *
              D_Nkl_pow (φ m) k₁ l K (εm m) Φ R x_l (b_seq m l) := hsq0
        _ ≤ (1 + (2 / 3) * b * K * L_D) ^ k₁ *
              (max M_corr 1 *
                (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ (n m - k₁)) :=
            mul_le_mul (Real.rpow_le_rpow (by positivity) hA_le hk₁_pos.le) hDk1
              (D_Nkl_pow_nonneg ..) (by positivity)
        _ = U_l := by dsimp only [U_l, M_top]; ring
    have hs_pos_r : ∀ r : ℕ, 0 < s_step m r := fun r ↦
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg (hb_seq_props hn_pos r).1 hn_pos.le)
          (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg r)) hm_bd_nn)))
    have hind : ∀ d : ℕ, d ≤ l →
        ∀ x_j : Config3 (l - d), (∀ i : Fin (l - d), x_j i ∈ R) →
        D_Nkl_pow (φ m) 0 (l - d) K (εm m) Φ R x_j (b_seq m (l - d)) ≤
          (∏ r ∈ Finset.Ico (l - d) l, (s_step m r) ^ (n m)) * U_l := by
      intro d hd
      induction d with
      | zero =>
        intro x_j hx_j
        simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul]
        exact hbase_l x_j hx_j
      | succ d ih =>
        intro x_j hx_j
        let j : ℕ := l - (d + 1)
        have hj_succ : l - d = j + 1 := by omega
        have hj1_le : j + 1 ≤ φ m := by omega
        have hstep_ih : ∀ x_next : Config3 (j + 1), (∀ i : Fin (j + 1), x_next i ∈ R) →
            D_Nkl_pow (φ m) 0 (j + 1) K (εm m) Φ R x_next (b_seq m (j + 1)) ≤
              (∏ r ∈ Finset.Ico (j + 1) l, (s_step m r) ^ (n m)) * U_l := by
          rw [← hj_succ]; exact ih (by omega)
        have hprod_nn : 0 ≤ (∏ r ∈ Finset.Ico (j + 1) l, (s_step m r) ^ (n m)) * U_l :=
          mul_nonneg (Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (hs_pos_r r).le _) hUl_nn
        have hd_step := D_Nkl_pow_zero_step_ub hΦ hm_bd_nn hm_bd hN1 hj1_le hK hε_pos
          (hb_seq_props hn_pos j).1 hR_meas hR_pos hx_j hprod_nn hstep_ih
        have hIco : Finset.Ico j l = insert j (Finset.Ico (j + 1) l) :=
          (Finset.insert_Ico_succ_left_eq_Ico (by omega : j < l)).symm
        change D_Nkl_pow (φ m) 0 j K (εm m) Φ R x_j (b_seq m j) ≤
          (∏ r ∈ Finset.Ico j l, (s_step m r) ^ (n m)) * U_l
        rw [hIco, Finset.prod_insert (by simp), mul_assoc]
        exact hd_step
    have h0_fn : ∀ x0 : Config3 0,
        D_Nkl_pow (φ m) 0 0 K (εm m) Φ R x0 (b_seq m 0) ≤
          (∏ r ∈ Finset.Ico 0 l, (s_step m r) ^ (n m)) * U_l := by
      have hh := hind l le_rfl
      rw [Nat.sub_self] at hh
      exact fun x0 ↦ hh x0 (fun i ↦ Fin.elim0 i)
    have h0_pow := h0_fn Fin.elim0
    rw [Nat.Ico_zero_eq_range] at h0_pow
    have hD0_eq_C0 : D_Nkl_pow (φ m) 0 0 K (εm m) Φ R Fin.elim0 b =
        C_Nkl_pow (φ m) 0 0 K (εm m) Φ R b := by
      rw [D_Nkl_pow_def, C_Nkl_pow_def]; dsimp only
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [W_Nl_cross_def]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero]
    rw [show b_seq m 0 = b from rfl, hD0_eq_C0] at h0_pow
    have hrpow := Real.rpow_le_rpow (C_Nkl_pow_nonneg ..) h0_pow (inv_nonneg.mpr hn_pos.le)
    have hprod_rpow : ∀ d : ℕ, (∏ r ∈ Finset.range d, (s_step m r) ^ (n m)) ^ (n m)⁻¹ =
        ∏ r ∈ Finset.range d, s_step m r := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ,
          Real.mul_rpow (Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (hs_pos_r r).le _)
            (Real.rpow_nonneg (hs_pos_r d).le _),
          ih, ← Real.rpow_mul (hs_pos_r d).le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    have hUl_rpow : U_l ^ (n m)⁻¹ =
        M_top ^ (n m)⁻¹ *
          (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (b_seq m l)) ^ ((n m - k₁) / n m) := by
      dsimp only [U_l]
      rw [Real.mul_rpow hM_top_pos.le (Real.rpow_nonneg (C_Nkl_nonneg ..) _),
        ← Real.rpow_mul (C_Nkl_nonneg ..), ← div_eq_mul_inv]
    rw [Real.mul_rpow
        (Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (hs_pos_r r).le _) hUl_nn,
      hprod_rpow l, hUl_rpow, ← mul_assoc] at hrpow
    rw [C_Nkl_rho_def, C_Nkl_def, sub_zero, show 3 * (φ m : ℝ) / 2 = n m from rfl]
    exact hrpow
  have hB0_eq : C_fam l ρ₀ B₀ = C_fam 0 ρ₀ B₀ := heq_on B₀ (Ioo_subset_Icc_self hB₀_in)
  have hCl_pos : 0 < C_fam l ρ₀ B₀ := hB0_eq.symm ▸ hC0_pos
  have hCl_deriv : HasDerivAt (C_fam l ρ₀) C_b B₀ := by
    refine hC0_b.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hB₀_in] with b hb
    exact heq_on b (Ioo_subset_Icc_self hb)
  exact ⟨heq_on, hCl_pos, hCl_deriv, by rw [hB0_eq]⟩

/-! ### 2. Spatial Shift Identity, Joint Continuity, and Arzelà–Ascoli for `g_{Nkl}` -/

/-- Exact spatial shift identity reducing `x'`-dependence of `g_{Nkl}(x', ξ; b)` to relative
coordinates `(ξ_j + ε⁻¹ • x')` around `0`. -/
theorem g_Nkl_shift_x_eq {N l : ℕ} {k K ε b : ℝ} (hε : 0 < ε) (Φ : ℝ → ℝ) (R : Set Space3)
    (x' : Space3) (ξ : Fin l → Space3) :
    g_Nkl N k l K ε Φ R x' ξ b = g_Nkl N k l K ε Φ R 0 (fun j ↦ ξ j + ε⁻¹ • x') b := by
  rw [g_Nkl_def, g_Nkl_def]
  have hcfg : (fun j : Fin l ↦ x' + ε • ξ j) =
      fun j : Fin l ↦ (0 : Space3) + ε • (ξ j + ε⁻¹ • x') := by
    ext1 j
    rw [zero_add, smul_add, smul_inv_smul₀ hε.ne', add_comm]
  rw [hcfg]

/-- Everywhere differentiability of `x' ↦ g_{Nkl}(x', ξ; b)` on `Space3` whenever
`1 < 3 N / 2 - k` and `0 < ε`. -/
theorem differentiableAt_g_Nkl_x {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} {k K ε b : ℝ} {R : Set Space3}
    (hN : 1 ≤ N) (hl : l ≤ N) (hnk : 1 < 3 * (N : ℝ) / 2 - k) (hK : 0 ≤ K) (hε : 0 < ε)
    (hb : 0 ≤ b) (hR_pos : 0 < volume.real R) (ξ : Fin l → Space3) (x : Space3) :
    DifferentiableAt ℝ (fun x' : Space3 ↦ g_Nkl N k l K ε Φ R x' ξ b) x := by
  let S : Space3 → (Fin l → Space3) := fun x' j ↦ ξ j + ε⁻¹ • x'
  have hS_diff : DifferentiableAt ℝ S x :=
    differentiableAt_pi.mpr fun j ↦
      (differentiableAt_id.const_smul ε⁻¹).const_add (ξ j)
  have hg_diff : DifferentiableAt ℝ (fun ξ' : Fin l → Space3 ↦ g_Nkl N k l K ε Φ R 0 ξ' b)
      (S x) :=
    (hasFDerivAt_g_Nkl_xi hΦ hN hl hnk hK hε hb hR_pos 0 (S x)).differentiableAt
  exact (hg_diff.comp x hS_diff).congr_of_eventuallyEq
    (Eventually.of_forall fun x' ↦ g_Nkl_shift_x_eq hε Φ R x' ξ)

/-- Joint continuity of `(x, ξ) ↦ g_{Nkl}(x, ξ; b)` on `Space3 × (Fin l → Space3)` whenever
`1 < 3 N / 2 - k` and `0 < ε`. -/
theorem continuous_g_Nkl_joint {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} {k K ε b : ℝ} {R : Set Space3}
    (hN : 1 ≤ N) (hl : l ≤ N) (hnk : 1 < 3 * (N : ℝ) / 2 - k) (hK : 0 ≤ K) (hε : 0 < ε)
    (hb : 0 ≤ b) (hR_pos : 0 < volume.real R) :
    Continuous (fun p : Space3 × (Fin l → Space3) ↦ g_Nkl N k l K ε Φ R p.1 p.2 b) := by
  have hg0_diff : Differentiable ℝ (fun ξ' : Fin l → Space3 ↦ g_Nkl N k l K ε Φ R 0 ξ' b) :=
    fun ξ' ↦ (hasFDerivAt_g_Nkl_xi hΦ hN hl hnk hK hε hb hR_pos 0 ξ').differentiableAt
  let S : Space3 × (Fin l → Space3) → (Fin l → Space3) := fun p j ↦ p.2 j + ε⁻¹ • p.1
  have hS_cont : Continuous S :=
    continuous_pi fun j ↦ ((continuous_apply j).comp continuous_snd).add
      (continuous_fst.const_smul ε⁻¹)
  exact (hg0_diff.continuous.comp hS_cont).congr fun p ↦ (g_Nkl_shift_x_eq hε Φ R p.1 p.2).symm

/-- Continuity of `ξ ↦ g_{Nkl}(x, ξ; b)` on `Fin l → Space3` whenever `1 < 3 N / 2 - k` and
`0 < ε`. -/
theorem continuous_g_Nkl_xi {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} {k K ε b : ℝ} {R : Set Space3}
    (hN : 1 ≤ N) (hl : l ≤ N) (hnk : 1 < 3 * (N : ℝ) / 2 - k) (hK : 0 ≤ K) (hε : 0 < ε)
    (hb : 0 ≤ b) (hR_pos : 0 < volume.real R) (x : Space3) :
    Continuous (fun ξ : Fin l → Space3 ↦ g_Nkl N k l K ε Φ R x ξ b) :=
  Differentiable.continuous fun ξ ↦
    (hasFDerivAt_g_Nkl_xi hΦ hN hl hnk hK hε hb hR_pos x ξ).differentiableAt

private def clampIcc (M u : ℝ) : ℝ := max 0 (min M u)

private lemma clampIcc_mem_Icc {M : ℝ} (hM : 0 ≤ M) (u : ℝ) : clampIcc M u ∈ Icc 0 M :=
  ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

private lemma clampIcc_eq_of_mem {M u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) : clampIcc M u = u := by
  dsimp only [clampIcc]; rw [min_eq_right huM, max_eq_right hu0]

private lemma abs_clampIcc_sub_le (M u v : ℝ) : |clampIcc M u - clampIcc M v| ≤ |u - v| := by
  dsimp only [clampIcc]
  have hmin_step : ∀ x y : ℝ, min M x - min M y ≤ |x - y| := fun x y ↦ by
    rcases le_total M y with hy | hy
    · rw [min_eq_left hy]; linarith [min_le_left M x, abs_nonneg (x - y)]
    · rw [min_eq_right hy]; linarith [min_le_right M x, le_abs_self (x - y)]
  have hmin : |min M u - min M v| ≤ |u - v| :=
    abs_sub_le_iff.mpr ⟨hmin_step u v, (hmin_step v u).trans_eq (abs_sub_comm v u)⟩
  have hmax_step : ∀ x y : ℝ, max 0 x - max 0 y ≤ |x - y| := fun x y ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]; linarith [le_max_right 0 y, le_abs_self (x - y)]
    · rw [max_eq_left hx]; linarith [le_max_left 0 y, abs_nonneg (x - y)]
  exact (abs_sub_le_iff.mpr
    ⟨hmax_step _ _, (hmax_step _ _).trans_eq (abs_sub_comm _ _)⟩).trans hmin

private lemma continuous_clampIcc (M : ℝ) : Continuous (clampIcc M) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma continuous_clampIcc_comp {X : Type*} [TopologicalSpace X] (M : ℝ) {f : X → ℝ}
    (hf : Continuous f) : Continuous (fun x ↦ clampIcc M (f x)) :=
  (continuous_clampIcc M).comp hf

private lemma continuous_comp_open_prod {U : Set Space3} {E β : Type*} [TopologicalSpace E]
    [TopologicalSpace β] {f : Space3 → E → β}
    (hf : Continuous (fun q : Space3 × E ↦ f q.1 q.2)) :
    Continuous (fun p : ↑U × E ↦ f p.1.1 p.2) :=
  hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

private lemma exists_subseq_compactOpen_of_equicontinuous {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] (F : ℕ → X → ℝ)
    (hcont : ∀ j, Continuous (F j)) (hequi : Equicontinuous F) {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ j x, 0 ≤ F j x ∧ F j x ≤ M) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (g : C(X, ℝ)),
      (∀ x, 0 ≤ g x ∧ g x ≤ M) ∧
      (∀ Kset : Set X, IsCompact Kset →
        TendstoUniformlyOn (fun m x ↦ F (φ m) x) g atTop Kset) := by
  let G : ℕ → C(X, ℝ) := fun j ↦ ⟨F j, hcont j⟩
  have hG_pt : ∀ x : X, ∃ Q, IsCompact Q ∧ ∀ j : ℕ, G j x ∈ Q :=
    fun x ↦ ⟨Icc 0 M, isCompact_Icc, fun j ↦ hbd j x⟩
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hG_pt).tendsto_subseq
      (fun j ↦ subset_closure (Set.mem_range_self j))
  have hg_bd : ∀ x : X, 0 ≤ g x ∧ g x ≤ M := fun x ↦ by
    have hpt : Tendsto (fun m ↦ F (φ m) x) atTop (𝓝 (g x)) :=
      ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hφ_lim)
        {x} isCompact_singleton).tendsto_at (mem_singleton x)
    exact ⟨ge_of_tendsto hpt (Eventually.of_forall fun m ↦ (hbd (φ m) x).1),
      le_of_tendsto hpt (Eventually.of_forall fun m ↦ (hbd (φ m) x).2)⟩
  exact ⟨φ, hφ_mono, g, hg_bd, fun Kset hKset ↦
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hφ_lim) Kset hKset⟩

private lemma equicontinuous_clampIcc_of_eventually_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (M_cap : ℝ) (G : ℕ → E → ℝ)
    (hG_cont : ∀ j, Continuous (G j))
    (hgrad : ∀ ξ₀ : E, ∃ M_grad ≥ 0, ∀ᶠ j in atTop,
      (∀ ξ : E, DifferentiableAt ℝ (G j) ξ) ∧
      (∀ ξ ∈ Metric.closedBall ξ₀ 1, ‖fderiv ℝ (G j) ξ‖ ≤ M_grad)) :
    Equicontinuous (fun j (ξ : E) ↦ clampIcc M_cap (G j ξ)) := by
  have hF_cont : ∀ j : ℕ, Continuous (fun ξ : E ↦ clampIcc M_cap (G j ξ)) :=
    fun j ↦ (continuous_clampIcc M_cap).comp (hG_cont j)
  intro ξ₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
  obtain ⟨M_grad, hM_grad_nn, hgrad_ev⟩ := hgrad ξ₀
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp hgrad_ev
  choose δ_j hδ_j_pos hδ_j_bd using
    fun j : ℕ ↦ Metric.continuousAt_iff.mp ((hF_cont j).continuousAt (x := ξ₀)) ε hε
  have hr_ne : (Finset.range (J₁ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ J₁)⟩
  let δ_min : ℝ := (Finset.range (J₁ + 1)).inf' hr_ne δ_j
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_j_pos j
  let δ_lip : ℝ := min 1 (ε / (M_grad + 1))
  have hδ_lip_pos : 0 < δ_lip := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨min δ_lip δ_min, lt_min hδ_lip_pos hδ_min_pos, fun ξ hξ j ↦ ?_⟩
  by_cases hj : j < J₁ + 1
  · rw [dist_comm]
    exact hδ_j_bd j ((hξ.trans_le (min_le_right _ _)).trans_le
      (Finset.inf'_le _ (Finset.mem_range.mpr hj)))
  · obtain ⟨hdiff_j, hbd_j⟩ := hJ₁ j (by omega)
    have hξ_in : ξ ∈ Metric.closedBall ξ₀ 1 := Metric.mem_closedBall.mpr
      ((hξ.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)).le
    have hξ₀_in : ξ₀ ∈ Metric.closedBall ξ₀ 1 := Metric.mem_closedBall_self zero_le_one
    have hmvt := (convex_closedBall ξ₀ 1).norm_image_sub_le_of_norm_fderiv_le
      (fun ξ' _ ↦ hdiff_j ξ') (fun ξ' hξ' ↦ hbd_j ξ' hξ') hξ₀_in hξ_in
    rw [Real.norm_eq_abs] at hmvt
    rw [dist_comm, Real.dist_eq]
    have hclamp := (abs_clampIcc_sub_le M_cap _ _).trans hmvt
    have hdist_lt : ‖ξ - ξ₀‖ < ε / (M_grad + 1) := by
      simpa only [dist_eq_norm] using
        (hξ.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    calc |clampIcc M_cap (G j ξ) - clampIcc M_cap (G j ξ₀)|
        ≤ M_grad * ‖ξ - ξ₀‖ := hclamp
      _ ≤ M_grad * (ε / (M_grad + 1)) := mul_le_mul_of_nonneg_left hdist_lt.le hM_grad_nn
      _ < (M_grad + 1) * (ε / (M_grad + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one M_grad) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity : M_grad + 1 ≠ 0)

private lemma equicontinuous_clampIcc_joint_of_eventually_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set Space3} (hU : IsOpen U) (M_cap : ℝ)
    (G : ℕ → Space3 → E → ℝ)
    (hG_cont : ∀ j, Continuous (fun p : Space3 × E ↦ G j p.1 p.2))
    (hG_diff_x : ∀ j (ξ : E) (x : Space3), DifferentiableAt ℝ (fun x' ↦ G j x' ξ) x)
    (hgrad : ∀ x₀ ∈ U, ∀ (ξ₀ : E) (r_x : ℝ), 0 < r_x → Metric.closedBall x₀ r_x ⊆ U →
      ∃ M_ξ ≥ 0, ∃ M_x ≥ 0, ∀ᶠ j in atTop,
        (∀ (x : Space3) (ξ : E), DifferentiableAt ℝ (fun ξ' ↦ G j x ξ') ξ) ∧
        (∀ x ∈ Metric.closedBall x₀ r_x, ∀ ξ ∈ Metric.closedBall ξ₀ 1,
          ‖fderiv ℝ (fun ξ' ↦ G j x ξ') ξ‖ ≤ M_ξ) ∧
        (∀ x ∈ Metric.closedBall x₀ r_x, ‖fderiv ℝ (fun x' ↦ G j x' ξ₀) x‖ ≤ M_x)) :
    Equicontinuous (fun (j : ℕ) (p : ↑U × E) ↦ clampIcc M_cap (G j p.1.1 p.2)) := by
  have hproj_c : Continuous (fun p : ↑U × E ↦ (p.1.1, p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hF_cont : ∀ j : ℕ, Continuous (fun p : ↑U × E ↦ clampIcc M_cap (G j p.1.1 p.2)) :=
    fun j ↦ (continuous_clampIcc M_cap).comp ((hG_cont j).comp hproj_c)
  intro p₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
  let x₀ : Space3 := p₀.1.1
  let ξ₀ : E := p₀.2
  obtain ⟨r₀, hr₀, hball_U⟩ := Metric.isOpen_iff.mp hU x₀ p₀.1.2
  let r_x : ℝ := r₀ / 2
  have hr_x : 0 < r_x := half_pos hr₀
  have hGx_sub : Metric.closedBall x₀ r_x ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball_U
  obtain ⟨M_ξ, hM_ξ_nn, M_x, hM_x_nn, hgrad_ev⟩ := hgrad x₀ p₀.1.2 ξ₀ r_x hr_x hGx_sub
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp hgrad_ev
  choose δ_j hδ_j_pos hδ_j_bd using
    fun j : ℕ ↦ Metric.continuousAt_iff.mp ((hF_cont j).continuousAt (x := p₀)) ε hε
  have hr_ne : (Finset.range (J₁ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ J₁)⟩
  let δ_min : ℝ := (Finset.range (J₁ + 1)).inf' hr_ne δ_j
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_j_pos j
  let M_tot : ℝ := M_ξ + M_x + 1
  have hM_tot_pos : 0 < M_tot := by dsimp only [M_tot]; positivity
  let δ_lip : ℝ := min (min r_x 1) (ε / M_tot)
  have hδ_lip_pos : 0 < δ_lip := lt_min (lt_min hr_x zero_lt_one) (div_pos hε hM_tot_pos)
  refine ⟨min δ_lip δ_min, lt_min hδ_lip_pos hδ_min_pos, fun p hp j ↦ ?_⟩
  by_cases hj : j < J₁ + 1
  · rw [dist_comm]
    exact hδ_j_bd j ((hp.trans_le (min_le_right _ _)).trans_le
      (Finset.inf'_le _ (Finset.mem_range.mpr hj)))
  · obtain ⟨hdiff_ξ, hbd_ξ, hbd_x⟩ := hJ₁ j (by omega)
    have hp_lip : dist p p₀ < δ_lip := hp.trans_le (min_le_left _ _)
    have hp_max : max (dist p.1 p₀.1) (dist p.2 p₀.2) < δ_lip := by rwa [Prod.dist_eq] at hp_lip
    have hdx_lt : dist p.1.1 x₀ < δ_lip := by
      rw [← Subtype.dist_eq]; exact (le_max_left _ _).trans_lt hp_max
    have hdξ_lt : dist p.2 ξ₀ < δ_lip := (le_max_right _ _).trans_lt hp_max
    have hx_in : p.1.1 ∈ Metric.closedBall x₀ r_x := Metric.mem_closedBall.mpr
      (hdx_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hx₀_in : x₀ ∈ Metric.closedBall x₀ r_x := Metric.mem_closedBall_self hr_x.le
    have hξ_in : p.2 ∈ Metric.closedBall ξ₀ 1 := Metric.mem_closedBall.mpr
      (hdξ_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hξ₀_in : ξ₀ ∈ Metric.closedBall ξ₀ 1 := Metric.mem_closedBall_self zero_le_one
    have hmvt_ξ := (convex_closedBall ξ₀ 1).norm_image_sub_le_of_norm_fderiv_le
      (f := fun ξ' ↦ G j p.1.1 ξ')
      (fun ξ' _ ↦ hdiff_ξ p.1.1 ξ') (fun ξ' hξ' ↦ hbd_ξ p.1.1 hx_in ξ' hξ') hξ₀_in hξ_in
    have hmvt_x := (convex_closedBall x₀ r_x).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x' ↦ G j x' ξ₀)
      (fun x' _ ↦ hG_diff_x j ξ₀ x') (fun x' hx' ↦ hbd_x x' hx') hx₀_in hx_in
    rw [Real.norm_eq_abs] at hmvt_ξ hmvt_x
    rw [dist_comm, Real.dist_eq]
    have htri := abs_sub_le (G j p.1.1 p.2) (G j p.1.1 ξ₀) (G j x₀ ξ₀)
    have hclamp := (abs_clampIcc_sub_le M_cap _ _).trans (htri.trans (add_le_add hmvt_ξ hmvt_x))
    have hdξ_eps : ‖p.2 - ξ₀‖ < ε / M_tot := by
      simpa only [dist_eq_norm] using hdξ_lt.trans_le (min_le_right _ _)
    have hdx_eps : ‖p.1.1 - x₀‖ < ε / M_tot := by
      simpa only [dist_eq_norm] using hdx_lt.trans_le (min_le_right _ _)
    calc |clampIcc M_cap (G j p.1.1 p.2) - clampIcc M_cap (G j p₀.1.1 p₀.2)|
        ≤ M_ξ * ‖p.2 - ξ₀‖ + M_x * ‖p.1.1 - x₀‖ := hclamp
      _ ≤ M_ξ * (ε / M_tot) + M_x * (ε / M_tot) :=
          add_le_add (mul_le_mul_of_nonneg_left hdξ_eps.le hM_ξ_nn)
            (mul_le_mul_of_nonneg_left hdx_eps.le hM_x_nn)
      _ = (M_ξ + M_x) * (ε / M_tot) := by ring
      _ < M_tot * (ε / M_tot) :=
          mul_lt_mul_of_pos_right (by dsimp only [M_tot]; linarith) (div_pos hε hM_tot_pos)
      _ = ε := mul_div_cancel₀ ε hM_tot_pos.ne'

/-- Eventual containment `x + ε_m • ξ_j ∈ R` uniformly across `x ∈ R'` (compact `⊆ interior R`)
and `ξ ∈ Gξ` (bounded) along any diverging `φ`. -/
theorem compact_eventually_add_eps_in_R {R R' : Set Space3} {l : ℕ}
    {Gξ : Set (Fin l → Space3)} (hR'_comp : IsCompact R') (hR'_sub : R' ⊆ interior R)
    (hGξ_bdd : IsBounded Gξ) {ρ₀ D : ℝ} (hρ₀ : 0 < ρ₀) (hD : 0 < D)
    (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      ∀ x ∈ R', ∀ ξ ∈ Gξ, ∀ j : Fin l, x + εm • ξ j ∈ R := by
  rcases R'.eq_empty_or_nonempty with rfl | hR'_ne
  · simp
  have hex_rad : ∀ x : Space3, x ∈ R' → ∃ r > 0, Metric.ball x (2 * r) ⊆ R := fun x hx ↦ by
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x (hR'_sub hx)
    exact ⟨r₀ / 2, half_pos hr₀,
      (by rw [mul_div_cancel₀ _ two_ne_zero] : Metric.ball x (2 * (r₀ / 2)) = Metric.ball x r₀) ▸
        hsub.trans interior_subset⟩
  choose rad hrad_pos hrad_sub using fun q : ↑R' ↦ hex_rad q.1 q.2
  have hcover : R' ⊆ ⋃ q : ↑R', Metric.ball q.1 (rad q) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos ⟨x, hx⟩)⟩
  obtain ⟨t_fin, ht_sub⟩ := hR'_comp.elim_finite_subcover (fun q : ↑R' ↦ Metric.ball q.1 (rad q))
    (fun _ ↦ Metric.isOpen_ball) hcover
  have ht_ne : t_fin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hR'_ne
    obtain ⟨q, hq_mem, _⟩ := Set.mem_iUnion₂.mp (ht_sub hx₀)
    exact ⟨q, hq_mem⟩
  let r_min : ℝ := t_fin.inf' ht_ne rad
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hrad_pos q
  obtain ⟨R_ξ, hR_ξ⟩ := hGξ_bdd.subset_closedBall (0 : Fin l → Space3)
  let M_ξ : ℝ := max R_ξ 0 + 1
  have hM_ξ_pos : 0 < M_ξ := by dsimp only [M_ξ]; positivity
  have hε_lim : Tendsto (fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m ↦ ρ₀ * volume.real R / ((φ m : ℝ) * D)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ).atTop_mul_const hD)
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0 |>.comp hdiv
  filter_upwards [hφ.eventually_ge_atTop 1,
    Metric.tendsto_nhds.mp hε_lim (r_min / M_ξ) (div_pos hr_min_pos hM_ξ_pos)]
    with m hm1 hε_lt
  intro εm x hx ξ hξ j
  have hε_pos : 0 < εm :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hρ₀ hR_pos)
      (mul_pos (Nat.cast_pos.mpr (by omega)) hD)) _
  have hε_bd : εm < r_min / M_ξ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
    exact hε_lt
  obtain ⟨q, hq_t, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_sub hx)
  have hr_q : r_min ≤ rad q := Finset.inf'_le rad hq_t
  have hξ_norm : ‖ξ j‖ < M_ξ := by
    have h1 : ‖ξ‖ ≤ max R_ξ 0 :=
      (mem_closedBall_zero_iff.mp (hR_ξ hξ)).trans (le_max_left _ _)
    exact ((norm_le_pi_norm ξ j).trans h1).trans_lt (lt_add_one _)
  have hdist : dist (x + εm • ξ j) q.1 < 2 * rad q := by
    rw [dist_eq_norm, show x + εm • ξ j - q.1 = (x - q.1) + εm • ξ j by abel]
    have h1 : ‖x - q.1‖ < rad q := by simpa only [Metric.mem_ball, dist_eq_norm] using hx_ball
    have h2 : ‖εm • ξ j‖ < r_min := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      calc εm * ‖ξ j‖ ≤ εm * M_ξ := mul_le_mul_of_nonneg_left hξ_norm.le hε_pos.le
        _ < (r_min / M_ξ) * M_ξ := mul_lt_mul_of_pos_right hε_bd hM_ξ_pos
        _ = r_min := div_mul_cancel₀ r_min hM_ξ_pos.ne'
    exact (norm_add_le _ _).trans_lt (by linarith only [h1, h2, hr_q])
  exact hrad_sub q hdist

/-- Single-`l` Arzelà–Ascoli subsequence extraction for `ξ ↦ g_{N, k₁, l}(x, ξ; B₀)` at a fixed
interior point `x ∈ interior R`, assuming `(6.3)` at `l` and `l + 1`. -/
theorem exists_subseq_g_Nkl_at_x {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ)
    {K D ρ₀ B₀ C_b δ_b1 m_corr1 M_corr1 δ_b2 m_corr2 M_corr2 : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    (hδ_b1 : 0 < δ_b1) (hm1 : 0 < m_corr1) (hδ_b2 : 0 < δ_b2) (hm2 : 0 < m_corr2)
    {R : Set Space3} (hR_meas : MeasurableSet R) (hR_pos : 0 < volume.real R)
    {x : Space3} (hx : x ∈ interior R)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀)
    (hg_bd_l : ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((ψ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      ∀ (x' : Space3) (ξ : Fin l → Space3),
        (∀ j : Fin l, x' + εm • ξ j ∈ R) →
        ∀ b : ℝ, |b - B₀| ≤ δ_b1 →
          m_corr1 ≤ g_Nkl (ψ m) k₁ l K εm Φ R x' ξ b ∧
            g_Nkl (ψ m) k₁ l K εm Φ R x' ξ b ≤ M_corr1)
    (hg_bd_succ : ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((ψ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁_succ := (3 * ((l + 1 : ℕ) : ℝ) + 5) / 2
      ∀ (x' : Space3) (ξ₁ : Fin (l + 1) → Space3),
        (∀ j : Fin (l + 1), x' + εm • ξ₁ j ∈ R) →
        ∀ b : ℝ, |b - B₀| ≤ δ_b2 →
          m_corr2 ≤ g_Nkl (ψ m) k₁_succ (l + 1) K εm Φ R x' ξ₁ b ∧
            g_Nkl (ψ m) k₁_succ (l + 1) K εm Φ R x' ξ₁ b ≤ M_corr2) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (g_raw : (Fin l → Space3) → ℝ),
      Continuous g_raw ∧
      (∀ ξ, 0 ≤ g_raw ξ ∧ g_raw ξ ≤ max M_corr1 1) ∧
      (∀ Gξ : Set (Fin l → Space3), IsBounded Gξ →
        let εm := fun m ↦ (ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)
        let k₁ := (3 * (l : ℝ) + 5) / 2
        TendstoUniformlyOn (fun m ξ ↦ g_Nkl (ψ (φ m)) k₁ l K (εm m) Φ R x ξ B₀)
          g_raw atTop Gξ) := by
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  obtain ⟨N₀_raw, hN₀_raw⟩ := exists_nat_gt ((2 / 3 : ℝ) * (k₁ + 2))
  let J₀ : ℕ := max (l + 1) N₀_raw
  let ψ_s : ℕ → ℕ := fun j ↦ ψ (j + J₀)
  have hψ_s_mono : StrictMono ψ_s := hψ.comp (fun a b hab ↦ Nat.add_lt_add_right hab J₀)
  have hN_ge : ∀ j : ℕ, 1 ≤ ψ_s j ∧ l ≤ ψ_s j ∧ 1 < 3 * (ψ_s j : ℝ) / 2 - k₁ := fun j ↦ by
    have h_le : J₀ ≤ ψ_s j := (Nat.le_add_left J₀ j).trans (hψ.id_le (j + J₀))
    have h1 : l + 1 ≤ ψ_s j := (le_max_left _ _).trans h_le
    have h2 : (2 / 3 : ℝ) * (k₁ + 2) < ψ_s j :=
      hN₀_raw.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans h_le))
    exact ⟨by omega, by omega, by linarith⟩
  let εs : ℕ → ℝ := fun j ↦ (ρ₀ * volume.real R / ((ψ_s j : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hεs_pos : ∀ j : ℕ, 0 < εs j := fun j ↦
    Real.rpow_pos_of_pos (div_pos (mul_pos hρ₀ hR_pos)
      (mul_pos (Nat.cast_pos.mpr (by have := (hN_ge j).1; omega)) hD)) _
  let M_cap : ℝ := max M_corr1 1
  have hM_cap_nn : 0 ≤ M_cap := zero_le_one.trans (le_max_right _ _)
  have hG_cont : ∀ j : ℕ,
      Continuous (fun ξ : Fin l → Space3 ↦ g_Nkl (ψ_s j) k₁ l K (εs j) Φ R x ξ B₀) :=
    fun j ↦ continuous_g_Nkl_xi hΦ (hN_ge j).1 (hN_ge j).2.1 (hN_ge j).2.2 hK (hεs_pos j)
      hB₀.le hR_pos x
  have hF_cont : ∀ j : ℕ,
      Continuous (fun ξ : Fin l → Space3 ↦
        clampIcc M_cap (g_Nkl (ψ_s j) k₁ l K (εs j) Φ R x ξ B₀)) :=
    fun j ↦ continuous_clampIcc_comp M_cap (hG_cont j)
  have hlim_s : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun j (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ_s j) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset := fun Kset hsub hcomp ↦
    tendstoUniformlyOn_comp_subseq (tendsto_add_atTop_nat J₀) (hlim Kset hsub hcomp)
  have hg_succ_s := (tendsto_add_atTop_nat J₀).eventually hg_bd_succ
  have hF_equi : Equicontinuous
      (fun j (ξ : Fin l → Space3) ↦ clampIcc M_cap (g_Nkl (ψ_s j) k₁ l K (εs j) Φ R x ξ B₀)) := by
    refine equicontinuous_clampIcc_of_eventually_fderiv_le M_cap
      (fun j ξ ↦ g_Nkl (ψ_s j) k₁ l K (εs j) Φ R x ξ B₀) hG_cont (fun ξ₀ ↦ ?_)
    have hGx_in := compact_eventually_add_eps_in_R (R' := {x}) isCompact_singleton
      (Set.singleton_subset_iff.mpr hx) (Gξ := Metric.closedBall ξ₀ 1) Metric.isBounded_closedBall
      hρ₀ hD hR_pos hψ_s_mono.tendsto_atTop
    obtain ⟨M_grad, hM_grad_nn, hgrad_ev⟩ := fderiv_g_Nkl_xi_uniform_bound hΦ l hK hD hρ₀ hB₀
      hδ_b2 hm2 hR_meas hR_pos hψ_s_mono.tendsto_atTop hlim_s hC_pos hCb hGx_in hg_succ_s
    refine ⟨M_grad, hM_grad_nn, ?_⟩
    filter_upwards [hgrad_ev] with j hj
    exact ⟨fun ξ ↦ hj.1 x ξ, fun ξ hξ ↦ hj.2 x (mem_singleton x) ξ hξ⟩
  obtain ⟨φ₀, hφ₀_mono, g_lim, hg_lim_bd, hφ₀_unif⟩ :=
    exists_subseq_compactOpen_of_equicontinuous
      (fun j (ξ : Fin l → Space3) ↦ clampIcc M_cap (g_Nkl (ψ_s j) k₁ l K (εs j) Φ R x ξ B₀))
      hF_cont hF_equi hM_cap_nn (fun _ _ ↦ clampIcc_mem_Icc hM_cap_nn _)
  let φ : ℕ → ℕ := fun m ↦ φ₀ m + J₀
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hφ₀_mono hab) J₀
  refine ⟨φ, hφ_mono, ⇑g_lim, g_lim.continuous, hg_lim_bd, fun Gξ hGξ_bdd ↦ ?_⟩
  have hunif := hφ₀_unif (closure Gξ) hGξ_bdd.isCompact_closure
  have hin_R := compact_eventually_add_eps_in_R (R' := {x}) isCompact_singleton
    (Set.singleton_subset_iff.mpr hx) hGξ_bdd.closure hρ₀ hD hR_pos
    (hψ.comp hφ_mono).tendsto_atTop
  have hg_l_sub := hφ_mono.tendsto_atTop.eventually hg_bd_l
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε, hin_R, hg_l_sub] with m hm_u hm_in hm_bd ξ hξ
  have hξ_cl : ξ ∈ closure Gξ := subset_closure hξ
  have hbd := hm_bd x ξ (hm_in x (mem_singleton x) ξ hξ_cl) B₀ (by simp [hδ_b1.le])
  have hcl_eq : clampIcc M_cap
      (g_Nkl (ψ (φ m)) k₁ l K
        ((ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R x ξ B₀) =
      g_Nkl (ψ (φ m)) k₁ l K
        ((ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R x ξ B₀ :=
    clampIcc_eq_of_mem (hm1.le.trans hbd.1) (hbd.2.trans (le_max_left _ _))
  rw [← hcl_eq]
  exact hm_u ξ hξ_cl

/-- Single-`l` joint `(x, ξ)` Arzelà–Ascoli subsequence extraction for `g_{N, k₁, l}(x, ξ; B₀)` on
`interior R × (Fin l → Space3)` under `(6.3)` at `l, l + 1` and Conjecture 4
(`DiffXBoundedConjecture`). -/
theorem exists_subseq_g_Nkl_joint {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ)
    {K D ρ₀ B₀ C_b δ_b1 m_corr1 M_corr1 δ_b2 m_corr2 M_corr2 δ_x : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    (hδ_b1 : 0 < δ_b1) (hm1 : 0 < m_corr1) (hδ_b2 : 0 < δ_b2) (hm2 : 0 < m_corr2)
    (hδ_x : 0 < δ_x)
    {R : Set Space3} (hR_meas : MeasurableSet R) (hR_pos : 0 < volume.real R)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀)
    (hg_bd_l : ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((ψ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      ∀ (x' : Space3) (ξ : Fin l → Space3),
        (∀ j : Fin l, x' + εm • ξ j ∈ R) →
        ∀ b : ℝ, |b - B₀| ≤ δ_b1 →
          m_corr1 ≤ g_Nkl (ψ m) k₁ l K εm Φ R x' ξ b ∧
            g_Nkl (ψ m) k₁ l K εm Φ R x' ξ b ≤ M_corr1)
    (hg_bd_succ : ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((ψ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁_succ := (3 * ((l + 1 : ℕ) : ℝ) + 5) / 2
      ∀ (x' : Space3) (ξ₁ : Fin (l + 1) → Space3),
        (∀ j : Fin (l + 1), x' + εm • ξ₁ j ∈ R) →
        ∀ b : ℝ, |b - B₀| ≤ δ_b2 →
          m_corr2 ≤ g_Nkl (ψ m) k₁_succ (l + 1) K εm Φ R x' ξ₁ b ∧
            g_Nkl (ψ m) k₁_succ (l + 1) K εm Φ R x' ξ₁ b ≤ M_corr2)
    (hconj_x : DiffXBoundedConjecture ψ ((3 * (l : ℝ) + 5) / 2) l K D Φ R ρ₀ B₀ δ_x) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (g_raw : Space3 → (Fin l → Space3) → ℝ),
      ContinuousOn (fun p : Space3 × (Fin l → Space3) ↦ g_raw p.1 p.2)
        (interior R ×ˢ Set.univ) ∧
      (∀ x ∈ interior R, ∀ ξ, 0 ≤ g_raw x ξ ∧ g_raw x ξ ≤ max M_corr1 1) ∧
      (∀ (R' : Set Space3) (Gξ : Set (Fin l → Space3)),
        IsCompact R' → R' ⊆ interior R → IsBounded Gξ →
        let εm := fun m ↦ (ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)
        let k₁ := (3 * (l : ℝ) + 5) / 2
        TendstoUniformlyOn
          (fun m (p : Space3 × (Fin l → Space3)) ↦ g_Nkl (ψ (φ m)) k₁ l K (εm m) Φ R p.1 p.2 B₀)
          (fun p ↦ g_raw p.1 p.2) atTop (R' ×ˢ Gξ)) := by
  have _ : LocallyCompactSpace ↑(interior R) := isOpen_interior.locallyCompactSpace
  let X := ↑(interior R) × (Fin l → Space3)
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  obtain ⟨N₀_raw, hN₀_raw⟩ := exists_nat_gt ((2 / 3 : ℝ) * (k₁ + 2))
  let J₀ : ℕ := max (l + 1) N₀_raw
  let ψ_s : ℕ → ℕ := fun j ↦ ψ (j + J₀)
  have hψ_s_mono : StrictMono ψ_s := hψ.comp (fun a b hab ↦ Nat.add_lt_add_right hab J₀)
  have hN_ge : ∀ j : ℕ, 1 ≤ ψ_s j ∧ l ≤ ψ_s j ∧ 1 < 3 * (ψ_s j : ℝ) / 2 - k₁ := fun j ↦ by
    have h_le : J₀ ≤ ψ_s j := (Nat.le_add_left J₀ j).trans (hψ.id_le (j + J₀))
    have h1 : l + 1 ≤ ψ_s j := (le_max_left _ _).trans h_le
    have h2 : (2 / 3 : ℝ) * (k₁ + 2) < ψ_s j :=
      hN₀_raw.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans h_le))
    exact ⟨by omega, by omega, by linarith⟩
  let εs : ℕ → ℝ := fun j ↦ (ρ₀ * volume.real R / ((ψ_s j : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hεs_pos : ∀ j : ℕ, 0 < εs j := fun j ↦
    Real.rpow_pos_of_pos (div_pos (mul_pos hρ₀ hR_pos)
      (mul_pos (Nat.cast_pos.mpr (by have := (hN_ge j).1; omega)) hD)) _
  let M_cap : ℝ := max M_corr1 1
  have hM_cap_nn : 0 ≤ M_cap := zero_le_one.trans (le_max_right _ _)
  have hG_cont : ∀ j : ℕ,
      Continuous (fun p : Space3 × (Fin l → Space3) ↦
        g_Nkl (ψ_s j) k₁ l K (εs j) Φ R p.1 p.2 B₀) :=
    fun j ↦ continuous_g_Nkl_joint hΦ (hN_ge j).1 (hN_ge j).2.1 (hN_ge j).2.2 hK (hεs_pos j)
      hB₀.le hR_pos
  have hF_cont : ∀ j : ℕ,
      Continuous (fun p : X ↦ clampIcc M_cap (g_Nkl (ψ_s j) k₁ l K (εs j) Φ R p.1.1 p.2 B₀)) :=
    fun j ↦ continuous_clampIcc_comp M_cap
      (continuous_comp_open_prod (f := fun x' ξ' ↦ g_Nkl (ψ_s j) k₁ l K (εs j) Φ R x' ξ' B₀)
        (hG_cont j))
  have hlim_s : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun j (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ_s j) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset := fun Kset hsub hcomp ↦
    tendstoUniformlyOn_comp_subseq (tendsto_add_atTop_nat J₀) (hlim Kset hsub hcomp)
  have hg_succ_s := (tendsto_add_atTop_nat J₀).eventually hg_bd_succ
  have hF_equi : Equicontinuous
      (fun (j : ℕ) (p : X) ↦ clampIcc M_cap (g_Nkl (ψ_s j) k₁ l K (εs j) Φ R p.1.1 p.2 B₀)) := by
    refine equicontinuous_clampIcc_joint_of_eventually_fderiv_le isOpen_interior M_cap
      (fun j x' ξ' ↦ g_Nkl (ψ_s j) k₁ l K (εs j) Φ R x' ξ' B₀) hG_cont
      (fun j ξ x' ↦ differentiableAt_g_Nkl_x hΦ (hN_ge j).1 (hN_ge j).2.1 (hN_ge j).2.2 hK
        (hεs_pos j) hB₀.le hR_pos ξ x')
      (fun x₀ _ ξ₀ r_x _ hGx_sub ↦ ?_)
    have hGx_in := compact_eventually_add_eps_in_R (isCompact_closedBall x₀ r_x) hGx_sub
      (Gξ := Metric.closedBall ξ₀ 1) Metric.isBounded_closedBall hρ₀ hD hR_pos
      hψ_s_mono.tendsto_atTop
    obtain ⟨M_ξ, hM_ξ_nn, hgrad_ξ_ev⟩ := fderiv_g_Nkl_xi_uniform_bound hΦ l hK hD hρ₀ hB₀
      hδ_b2 hm2 hR_meas hR_pos hψ_s_mono.tendsto_atTop hlim_s hC_pos hCb hGx_in hg_succ_s
    obtain ⟨M_x, hM_x_nn, hgrad_x_raw⟩ :=
      (diffXBoundedConjecture_iff ..).mp hconj_x
        (Metric.closedBall x₀ r_x) (Metric.closedBall ξ₀ 1)
        (isCompact_closedBall x₀ r_x) hGx_sub Metric.isBounded_closedBall
    have hgrad_x_ev := (tendsto_add_atTop_nat J₀).eventually hgrad_x_raw
    refine ⟨M_ξ, hM_ξ_nn, M_x, hM_x_nn, ?_⟩
    filter_upwards [hgrad_ξ_ev, hgrad_x_ev] with j hj_ξ hj_x
    exact ⟨hj_ξ.1, hj_ξ.2, fun x' hx' ↦
      (hj_x x' hx' ξ₀ (Metric.mem_closedBall_self zero_le_one) ρ₀ B₀ hρ₀ hB₀.le
        (by simp [hδ_x.le]) (by simp [hδ_x.le])).2⟩
  obtain ⟨φ₀, hφ₀_mono, g_lim, hg_lim_bd, hφ₀_unif⟩ :=
    exists_subseq_compactOpen_of_equicontinuous
      (fun (j : ℕ) (p : X) ↦ clampIcc M_cap (g_Nkl (ψ_s j) k₁ l K (εs j) Φ R p.1.1 p.2 B₀))
      hF_cont hF_equi hM_cap_nn (fun _ _ ↦ clampIcc_mem_Icc hM_cap_nn _)
  let φ : ℕ → ℕ := fun m ↦ φ₀ m + J₀
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hφ₀_mono hab) J₀
  classical
  let g_raw : Space3 → (Fin l → Space3) → ℝ :=
    fun x ξ ↦ if hx : x ∈ interior R then g_lim (⟨x, hx⟩, ξ) else 0
  have hg_cont_on : ContinuousOn (fun p : Space3 × (Fin l → Space3) ↦ g_raw p.1 p.2)
      (interior R ×ˢ Set.univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let lift_open : ↑(interior R ×ˢ (Set.univ : Set (Fin l → Space3))) → X :=
      fun q ↦ (⟨q.1.1, q.2.1⟩, q.1.2)
    have hlift_c : Continuous lift_open :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    refine (g_lim.continuous.comp hlift_c).congr fun q ↦ ?_
    dsimp only [Set.domRestrict_apply, g_raw, lift_open]
    simp only [q.2.1, ↓reduceDIte]
    rfl
  have hg_bd_out : ∀ x ∈ interior R, ∀ ξ, 0 ≤ g_raw x ξ ∧ g_raw x ξ ≤ M_cap := by
    intro x hx ξ; dsimp only [g_raw]
    simp only [hx, ↓reduceDIte]
    exact hg_lim_bd (⟨x, hx⟩, ξ)
  refine ⟨φ, hφ_mono, g_raw, hg_cont_on, hg_bd_out, fun R' Gξ hR'_comp hR'_sub hGξ_bdd ↦ ?_⟩
  have _ : CompactSpace ↑R' := isCompact_iff_compactSpace.mp hR'_comp
  let inc : ↑R' → ↑(interior R) := fun q ↦ ⟨q.1, hR'_sub q.2⟩
  have hKR' : IsCompact (Set.range inc) :=
    isCompact_range (continuous_subtype_val.subtype_mk _)
  have hunif_X := hφ₀_unif (Set.range inc ×ˢ closure Gξ) (hKR'.prod hGξ_bdd.isCompact_closure)
  have hin_R := compact_eventually_add_eps_in_R hR'_comp hR'_sub hGξ_bdd.closure
    hρ₀ hD hR_pos (hψ.comp hφ_mono).tendsto_atTop
  have hg_l_sub := hφ_mono.tendsto_atTop.eventually hg_bd_l
  rw [Metric.tendstoUniformlyOn_iff] at hunif_X ⊢
  intro ε hε
  filter_upwards [hunif_X ε hε, hin_R, hg_l_sub] with m hm_u hm_in hm_bd p hp
  have hx_int : p.1 ∈ interior R := hR'_sub hp.1
  let p_X : X := (⟨p.1, hx_int⟩, p.2)
  have hp_X_mem : p_X ∈ Set.range inc ×ˢ closure Gξ :=
    ⟨⟨⟨p.1, hp.1⟩, rfl⟩, subset_closure hp.2⟩
  have hbd := hm_bd p.1 p.2 (hm_in p.1 hp.1 p.2 (subset_closure hp.2)) B₀ (by simp [hδ_b1.le])
  have hcl_eq : clampIcc M_cap
      (g_Nkl (ψ (φ m)) k₁ l K
        ((ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R p.1 p.2 B₀) =
      g_Nkl (ψ (φ m)) k₁ l K
        ((ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R p.1 p.2 B₀ :=
    clampIcc_eq_of_mem (hm1.le.trans hbd.1) (hbd.2.trans (le_max_left _ _))
  have hg_eq : g_raw p.1 p.2 = g_lim p_X := by
    dsimp only [g_raw, p_X]; simp only [hx_int, ↓reduceDIte]
  rw [← hcl_eq, hg_eq]
  exact hm_u p_X hp_X_mem

end Papers.arxiv_2608_10612
