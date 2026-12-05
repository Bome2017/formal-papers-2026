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

public import Papers.arxiv_2608_10612.OneCellCompactness

import Mathlib.Topology.Algebra.Monoid

/-!
# Collision-Cutoff Upgrade via `(6.4)` and Theorem 6.1 (One-Cell Gibbs Limit)

Completion of Section 6 of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A
Modern Exposition* (`arXiv:2608.10612v1`, Theorem 6.1 `\label{Thm:limit}`, lines 1703–1755 and
2350–2525) under standard Lean axioms:

1. **Hypotheses `(6.3)` and Coordinate Embedding `(ξ_0, v_0) = (0, 0)`**:
   * `OneCellCorrelationBound`, `oneCellCorrelationBound_comp`, `diffXBoundedConjecture_comp`:
     correlation bound hypothesis `(6.3)` across all `l ≥ 1` and subsequence pullback lemmas.
   * `prependZeroVec`: embedding `(l - 1)` relative vectors into `Fin l → Space3` with `0` at
     particle `0`, matching `(6.1)` and `(6.4)`.
2. **Collision-Cutoff Upgrade via `(6.4)`**:
   * `upgrade_gibbs_convergence_via_exp_bound`: combines `(6.31)` on low-energy regions
     `{W_l ≤ M_W}` with the global exponential decay bound `(6.4)` to establish uniform convergence
     of `phiNl_oneCell_repaired` on `R' ×ˢ (Γ ×ˢ G)` for *any* bounded collision-free `G` (even when
     `W_l → +∞` near collisions), and of printed `phiNl_oneCell` whenever `G` is compact or `Φ ≥ 0`.
3. **Theorem 6.1 (`\label{Thm:limit}`)**:
   * `theorem_6_1_oneCell_gibbs_limit_at_x`: unconditional fixed-`x ∈ interior R` form of
     Theorem 6.1 (`(6.1)`, `(6.4)`, `(6.5)`), matching Remark line 1686 without Conjecture 4.
   * `theorem_6_1_oneCell_gibbs_limit_joint`: joint `(x, u, ξ, v)` form of Theorem 6.1 on any
     compact `R' ⊆ interior R`, bounded collision-free `G`, and bounded `Γ`, under Conjecture 4
     (`DiffXBoundedConjecture`, lines 2519–2525).

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 6, lines 1703–1755 and
  2350–2525):
  - `(6.3)` (`\label{6.3}`): `OneCellCorrelationBound`.
  - `\label{Thm:limit}` (Theorem 6.1): `theorem_6_1_oneCell_gibbs_limit_at_x`,
    `theorem_6_1_oneCell_gibbs_limit_joint`.

## Formalization notes

* Between `(5.17)` and `(5.20)`/`(5.22)`, the factor `(C_{N,k₀,l}(B'))^{k₀ - k₁}` (`k₀ - k₁ =
  -3l/2`) is omitted; `phiNl_oneCell_repaired` satisfies `(6.4)` and converges to `(6.1)` on any
  bounded collision-free `G` for all Morrey pair potentials, while printed `phiNl_oneCell` converges
  to `(C(ρ₀, B₀))^{3l/2}` times `(6.1)` on compact collision-free `G` (and on any bounded
  collision-free `G` when `Φ ≥ 0`).
* Joint `(x, u, ξ, v)` equicontinuity requires Conjecture 4 (`DiffXBoundedConjecture`,
  `\label{conj:deri}`, lines 2519–2525), whereas the fixed-`x ∈ interior R` form holds
  unconditionally from `(6.3)` (Remark line 1686).
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Correlation Hypothesis `(6.3)` and Coordinate Embedding `prependZeroVec` -/

/-- Correlation bound hypothesis `(6.3)` (`\label{6.3}`, lines 1705–1723) along a subsequence `φ`
at `(ρ₀, B₀)` for all `l ≥ 1`. -/
def OneCellCorrelationBound (φ : ℕ → ℕ) (K D : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (ρ₀ B₀ : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ (δ_b m_corr M_corr : ℝ), 0 < δ_b ∧ 0 < m_corr ∧
    ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      ∀ (x : Space3) (ξ : Fin l → Space3),
        (∀ j : Fin l, x + εm • ξ j ∈ R) →
        ∀ b : ℝ, |b - B₀| ≤ δ_b →
          m_corr ≤ g_Nkl (φ m) k₁ l K εm Φ R x ξ b ∧
            g_Nkl (φ m) k₁ l K εm Φ R x ξ b ≤ M_corr

@[simp, grind =]
theorem oneCellCorrelationBound_iff (φ : ℕ → ℕ) (K D : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (ρ₀ B₀ : ℝ) :
    OneCellCorrelationBound φ K D Φ R ρ₀ B₀ ↔
      ∀ l : ℕ, 1 ≤ l → ∃ (δ_b m_corr M_corr : ℝ), 0 < δ_b ∧ 0 < m_corr ∧
        ∀ᶠ m in atTop,
          let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
          let k₁ := (3 * (l : ℝ) + 5) / 2
          ∀ (x : Space3) (ξ : Fin l → Space3),
            (∀ j : Fin l, x + εm • ξ j ∈ R) →
            ∀ b : ℝ, |b - B₀| ≤ δ_b →
              m_corr ≤ g_Nkl (φ m) k₁ l K εm Φ R x ξ b ∧
                g_Nkl (φ m) k₁ l K εm Φ R x ξ b ≤ M_corr := Iff.rfl

/-- Pullback of `OneCellCorrelationBound` along a diverging index map `τ`. -/
theorem oneCellCorrelationBound_comp {ψ τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    {K D : ℝ} {Φ : ℝ → ℝ} {R : Set Space3} {ρ₀ B₀ : ℝ}
    (h : OneCellCorrelationBound ψ K D Φ R ρ₀ B₀) :
    OneCellCorrelationBound (ψ ∘ τ) K D Φ R ρ₀ B₀ := fun l hl ↦ by
  obtain ⟨δ_b, m_corr, M_corr, hδ_b, hm_corr, hev⟩ := h l hl
  exact ⟨δ_b, m_corr, M_corr, hδ_b, hm_corr, hτ.eventually hev⟩

/-- Pullback of `DiffXBoundedConjecture` along a diverging index map `τ`. -/
theorem diffXBoundedConjecture_comp {ψ τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    {k K D : ℝ} {l : ℕ} {Φ : ℝ → ℝ} {R : Set Space3} {ρ₀ B₀ δ : ℝ}
    (h : DiffXBoundedConjecture ψ k l K D Φ R ρ₀ B₀ δ) :
    DiffXBoundedConjecture (ψ ∘ τ) k l K D Φ R ρ₀ B₀ δ := by
  rw [diffXBoundedConjecture_iff] at h ⊢
  intro Gx Gξ hGx_comp hGx_sub hGξ
  obtain ⟨M, hM, hev⟩ := h Gx Gξ hGx_comp hGx_sub hGξ
  exact ⟨M, hM, hτ.eventually hev⟩

/-- Prepend `0` at particle `0` (`ξ_0 = 0`, `v_0 = 0` in `(6.1)` and `(6.4)`) to map `(l - 1)`
relative vectors into `Fin l → Space3`. -/
def prependZeroVec (l : ℕ) (w : Fin (l - 1) → Space3) : Fin l → Space3 :=
  fun j ↦ if hj : j.1 = 0 then 0 else w ⟨j.1 - 1, by omega⟩

theorem prependZeroVec_def (l : ℕ) (w : Fin (l - 1) → Space3) :
    prependZeroVec l w = fun j ↦ if hj : j.1 = 0 then 0 else w ⟨j.1 - 1, by omega⟩ := by
  unfold prependZeroVec; rfl

theorem prependZeroVec_zero {l : ℕ} (hl : 1 ≤ l) (w : Fin (l - 1) → Space3) :
    prependZeroVec l w ⟨0, hl⟩ = 0 := by
  rw [prependZeroVec_def]; simp

theorem prependZeroVec_succ {l : ℕ} (hl : 1 ≤ l) (w : Fin (l - 1) → Space3) (i : Fin (l - 1)) :
    prependZeroVec l w ⟨i.1 + 1, by omega⟩ = w i := by
  rw [prependZeroVec_def]; simp

theorem continuous_prependZeroVec (l : ℕ) :
    Continuous (prependZeroVec l : (Fin (l - 1) → Space3) → (Fin l → Space3)) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j.1 = 0
  · have heq : (fun w : Fin (l - 1) → Space3 ↦ prependZeroVec l w j) = fun _ ↦ 0 := by
      ext1 w; rw [prependZeroVec_def]; simp [hj]
    rw [heq]; exact continuous_const
  · have heq : (fun w : Fin (l - 1) → Space3 ↦ prependZeroVec l w j) =
        fun w ↦ w ⟨j.1 - 1, by omega⟩ := by
      ext1 w; rw [prependZeroVec_def]; simp [hj]
    rw [heq]; exact continuous_apply _

theorem injective_prependZeroVec_iff {l : ℕ} (hl : 1 ≤ l) (ξ' : Fin (l - 1) → Space3) :
    Function.Injective (prependZeroVec l ξ') ↔ Function.Injective (extXi ξ') := by
  let e : Fin ((l - 1) + 1) ≃ Fin l := finCongr (Nat.sub_add_cancel hl)
  have hcomp : ∀ j : Fin ((l - 1) + 1), prependZeroVec l ξ' (e j) = extXi ξ' j := fun j ↦
    Fin.cases (by dsimp only [e]; rw [extXi_zero]; exact prependZeroVec_zero hl ξ')
      (fun i ↦ by dsimp only [e]; rw [extXi_succ]; exact prependZeroVec_succ hl ξ' i) j
  refine ⟨fun hinj a b hab ↦ ?_, fun hinj a b hab ↦ ?_⟩
  · rw [← hcomp a, ← hcomp b] at hab
    exact e.injective (hinj hab)
  · have h1 : extXi ξ' (e.symm a) = extXi ξ' (e.symm b) := by
      rw [← hcomp (e.symm a), ← hcomp (e.symm b), e.apply_symm_apply, e.apply_symm_apply]
      exact hab
    exact e.symm.injective (hinj h1)

theorem isBounded_prependZeroVec_image {l : ℕ} {S : Set (Fin (l - 1) → Space3)}
    (hS : IsBounded S) : IsBounded (prependZeroVec l '' S) := by
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall (0 : Fin (l - 1) → Space3)
  refine isBounded_iff_forall_norm_le.mpr ⟨max R₀ 0, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [pi_norm_le_iff_of_nonneg (le_max_right R₀ 0)]
  intro j
  rw [prependZeroVec_def]
  by_cases hj : j.1 = 0
  · simp [hj, le_max_right R₀ 0]
  · simp only [hj, ↓reduceDIte]
    exact (norm_le_pi_norm w _).trans
      ((mem_closedBall_zero_iff.mp (hR₀ hw)).trans (le_max_left R₀ 0))

/-! ### 2. Collision-Cutoff Upgrade via `(6.4)` -/

private lemma le_mul_exp_neg_of_mul_exp_le {f β V W M : ℝ} (hf : 0 ≤ f) (hβ : 0 < β)
    (hV : 0 ≤ V) (hbd : f * Real.exp (β * (V + W)) ≤ M) :
    f ≤ M * Real.exp (-β * W) := by
  have h1 : f ≤ M * Real.exp (-β * (V + W)) := by
    have hm := mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-β * (V + W))).le
    rwa [mul_assoc, ← Real.exp_add,
      show β * (V + W) + -β * (V + W) = 0 by ring, Real.exp_zero, mul_one] at hm
  have h2 : Real.exp (-β * (V + W)) ≤ Real.exp (-β * W) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hβ.le hV])
  exact h1.trans (mul_le_mul_of_nonneg_left h2
    ((mul_nonneg hf (Real.exp_pos _).le).trans hbd))

private lemma tendstoUniformlyOn_of_low_energy_and_exp_tail {Q : Type*} {Ω : Set Q}
    {W_fn : Q → ℝ} {F_seq : ℕ → Q → ℝ} {F_lim : Q → ℝ}
    {C_lb β₁ β₂ M₁ M₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hlow : ∀ M_W : ℝ, C_lb ≤ M_W →
      TendstoUniformlyOn F_seq F_lim atTop {q ∈ Ω | W_fn q ≤ M_W})
    (hseq_tail : ∀ᶠ m in atTop, ∀ q ∈ Ω, 0 ≤ W_fn q →
      0 ≤ F_seq m q ∧ F_seq m q ≤ M₁ * Real.exp (-β₁ * W_fn q))
    (hlim_tail : ∀ q ∈ Ω, 0 ≤ W_fn q →
      0 ≤ F_lim q ∧ F_lim q ≤ M₂ * Real.exp (-β₂ * W_fn q)) :
    TendstoUniformlyOn F_seq F_lim atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let β_min : ℝ := min β₁ β₂
  have hβ_min : 0 < β_min := lt_min hβ₁ hβ₂
  let M_pre : ℝ := max M₁ M₂ + 1
  have hM_pre : 0 < M_pre := by dsimp only [M_pre]; positivity
  let M_W : ℝ := max C_lb (max 0 (Real.log (2 * M_pre / ε) / β_min + 1))
  have hMW_lb : C_lb ≤ M_W := le_max_left _ _
  have hMW_nn : 0 ≤ M_W := (le_max_left 0 _).trans (le_max_right _ _)
  have hMW_gt : Real.log (2 * M_pre / ε) / β_min < M_W :=
    (lt_add_one _).trans_le ((le_max_right 0 _).trans (le_max_right _ _))
  have hexp_lt : M_pre * Real.exp (-β_min * M_W) < ε / 2 := by
    have h1 : Real.log (2 * M_pre / ε) < β_min * M_W := by
      have hm := mul_lt_mul_of_pos_left hMW_gt hβ_min
      rwa [mul_div_cancel₀ _ hβ_min.ne'] at hm
    have h2 : 2 * M_pre / ε < Real.exp (β_min * M_W) := by
      rw [← Real.exp_log (div_pos (mul_pos zero_lt_two hM_pre) hε)]
      exact Real.exp_lt_exp.mpr h1
    have h3 : M_pre * Real.exp (-β_min * M_W) = M_pre / Real.exp (β_min * M_W) := by
      rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
    rw [h3, div_lt_iff₀ (Real.exp_pos _)]
    linarith [(div_lt_iff₀ hε).mp h2]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlow M_W hMW_lb) ε hε, hseq_tail]
    with m hm_low hm_tail q hq
  by_cases hW : W_fn q ≤ M_W
  · exact hm_low q ⟨hq, hW⟩
  · push Not at hW
    have hW_nn : 0 ≤ W_fn q := hMW_nn.trans hW.le
    obtain ⟨hs_nn, hs_ub⟩ := hm_tail q hq hW_nn
    obtain ⟨hl_nn, hl_ub⟩ := hlim_tail q hq hW_nn
    have hs_lt : F_seq m q < ε / 2 := by
      have he1 : Real.exp (-β₁ * W_fn q) ≤ Real.exp (-β_min * M_W) := Real.exp_le_exp.mpr (by
        have hp1 := mul_le_mul_of_nonneg_right (min_le_left β₁ β₂) hMW_nn
        have hp2 := mul_le_mul_of_nonneg_left hW.le hβ₁.le
        linarith only [hp1, hp2])
      calc F_seq m q ≤ M₁ * Real.exp (-β_min * M_W) :=
            hs_ub.trans (mul_le_mul_of_nonneg_left he1 hM₁)
        _ ≤ M_pre * Real.exp (-β_min * M_W) :=
            mul_le_mul_of_nonneg_right ((le_max_left M₁ M₂).trans (lt_add_one _).le)
              (Real.exp_pos _).le
        _ < ε / 2 := hexp_lt
    have hl_lt : F_lim q < ε / 2 := by
      have he2 : Real.exp (-β₂ * W_fn q) ≤ Real.exp (-β_min * M_W) := Real.exp_le_exp.mpr (by
        have hp1 := mul_le_mul_of_nonneg_right (min_le_right β₁ β₂) hMW_nn
        have hp2 := mul_le_mul_of_nonneg_left hW.le hβ₂.le
        linarith only [hp1, hp2])
      calc F_lim q ≤ M₂ * Real.exp (-β_min * M_W) :=
            hl_ub.trans (mul_le_mul_of_nonneg_left he2 hM₂)
        _ ≤ M_pre * Real.exp (-β_min * M_W) :=
            mul_le_mul_of_nonneg_right ((le_max_right M₁ M₂).trans (lt_add_one _).le)
              (Real.exp_pos _).le
        _ < ε / 2 := hexp_lt
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hl_nn, hs_lt, hε], by linarith only [hs_nn, hl_lt, hε]⟩

private lemma continuousOn_configEnergyW_prependZeroVec {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {l : ℕ} (hl : 1 ≤ l) (K : ℝ)
    {G : Set (Fin (l - 1) → Space3)} (hG_inj : ∀ ξ' ∈ G, Function.Injective (extXi ξ')) :
    ContinuousOn (fun ξ' : Fin (l - 1) → Space3 ↦
      configEnergyW l K Φ (prependZeroVec l ξ')) G := by
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  have heq : (fun ξ' : Fin (l - 1) → Space3 ↦ configEnergyW l K Φ (prependZeroVec l ξ')) =
      fun ξ' ↦ K * ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j,
        Φ ‖prependZeroVec l ξ' j - prependZeroVec l ξ' k‖ :=
    funext fun ξ' ↦ configEnergyW_def l K Φ (prependZeroVec l ξ')
  rw [heq]
  refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
    continuousOn_finsetSum (Finset.univ.erase j) fun k hk ↦ ?_)
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hnorm_c : Continuous (fun ξ' : Fin (l - 1) → Space3 ↦
      ‖prependZeroVec l ξ' j - prependZeroVec l ξ' k‖) :=
    (((continuous_apply j).comp (continuous_prependZeroVec l)).sub
      ((continuous_apply k).comp (continuous_prependZeroVec l))).norm
  exact hΦ_cont.comp hnorm_c.continuousOn fun ξ' hξ' ↦ norm_pos_iff.mpr (sub_ne_zero.mpr
    fun heq_jk ↦ hkj (((injective_prependZeroVec_iff hl ξ').mpr (hG_inj ξ' hξ')) heq_jk).symm)

/-- Collision-cutoff upgrade combining `(6.31)` (`tendstoUniformlyOn_phiNl_repaired_of_g_Nkl`) with
the global exponential decay bound `(6.4)`: uniform convergence of `g_{N, k₁, l}(x, ξ; B₀)` on
`R' ×ˢ prependZeroVec l '' G` upgrades to uniform convergence of `phiNl_oneCell_repaired` on
`R' ×ˢ (Γ ×ˢ G)` for *any* bounded collision-free `G`, and of printed `phiNl_oneCell` whenever `G`
is compact or `Φ ≥ 0`. -/
theorem upgrade_gibbs_convergence_via_exp_bound {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {l : ℕ} (hl : 1 ≤ l)
    {K D ρ₀ B₀ C_b δ_b m_corr M_corr B_g : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (hB₀ : 0 < B₀) (hδ_b : 0 < δ_b) (hm_pos : 0 < m_corr) (hBg_nn : 0 ≤ B_g)
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C_l : ℝ → ℝ → ℝ}
    (hlim_l : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C_l p.1 p.2) atTop Kset)
    (hCl_pos : 0 < C_l ρ₀ B₀) (hCl_b : HasDerivAt (C_l ρ₀) C_b B₀) (ubar : Space3)
    (hg_bd : ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      ∀ (x : Space3) (ξ : Fin l → Space3),
        (∀ j : Fin l, x + εm • ξ j ∈ R) →
        ∀ b : ℝ, |b - B₀| ≤ δ_b →
          m_corr ≤ g_Nkl (φ m) k₁ l K εm Φ R x ξ b ∧
            g_Nkl (φ m) k₁ l K εm Φ R x ξ b ≤ M_corr)
    {R' : Set Space3} (hR'_comp : IsCompact R') (hR'_sub : R' ⊆ interior R)
    {G : Set (Fin (l - 1) → Space3)} (hG_bdd : IsBounded G)
    (hG_inj : ∀ ξ' ∈ G, Function.Injective (extXi ξ'))
    {Γ : Set (Space3 × (Fin (l - 1) → Space3))} (hΓ_bdd : IsBounded Γ)
    {g_raw : Space3 → (Fin l → Space3) → ℝ}
    (hg_raw_bd : ∀ x ∈ R', ∀ ξ' ∈ G,
      0 ≤ g_raw x (prependZeroVec l ξ') ∧ g_raw x (prependZeroVec l ξ') ≤ B_g)
    (hg_unif :
      let εm := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      TendstoUniformlyOn
        (fun m (p : Space3 × (Fin l → Space3)) ↦ g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2 B₀)
        (fun p ↦ g_raw p.1 p.2) atTop (R' ×ˢ (prependZeroVec l '' G))) :
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let A₀ : ℝ := dressedTempInv B₀ (C_l ρ₀ B₀) C_b
    let r_dress : ℝ := 1 - (B₀ / C_l ρ₀ B₀) * C_b
    let g_phys : Space3 → (Fin (l - 1) → Space3) → ℝ := fun x ξ' ↦
      r_dress ^ (-(3 * (l : ℝ) / 2)) * (C_l ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) *
        g_raw x (prependZeroVec l ξ')
    TendstoUniformlyOn
      (fun m (q : Space3 × (Space3 × (Fin (l - 1) → Space3)) × (Fin (l - 1) → Space3)) ↦
        phiNl_oneCell_repaired (φ m) l K (εm m) Φ R ρ₀ B₀ ubar
          q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2))
      (fun q ↦ gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_phys q.1) q.2.1.1 q.2.2 q.2.1.2)
      atTop (R' ×ˢ (Γ ×ˢ G)) ∧
    ((IsCompact G ∨ (∀ r > 0, 0 ≤ Φ r)) →
      TendstoUniformlyOn
        (fun m (q : Space3 × (Space3 × (Fin (l - 1) → Space3)) × (Fin (l - 1) → Space3)) ↦
          phiNl_oneCell (φ m) l K (εm m) Φ R ρ₀ B₀ ubar
            q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2))
        (fun q ↦ (C_l ρ₀ B₀) ^ (3 * (l : ℝ) / 2) *
          gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_phys q.1) q.2.1.1 q.2.2 q.2.1.2)
        atTop (R' ×ˢ (Γ ×ˢ G))) := by
  intro εm A₀ r_dress g_phys
  let Ω := R' ×ˢ (Γ ×ˢ G)
  have hr_pos : 0 < r_dress :=
    one_sub_b_div_C_mul_deriv_pos hΦ l hK hD hρ₀ hB₀ hR_pos hφ hlim_l hCl_pos hCl_b
  have hA₀_pos : 0 < A₀ := by
    dsimp only [A₀]; rw [dressedTempInv_def]; exact mul_pos hB₀ hr_pos
  obtain ⟨m_bd, hm_bd_nn, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  have hin_R := compact_eventually_add_eps_in_R hR'_comp hR'_sub
    (isBounded_prependZeroVec_image hG_bdd) hρ₀ hD hR_pos hφ
  let C_W_lb : ℝ := K * ((l * l : ℕ) : ℝ) * m_bd
  have hW_lb_on_G : ∀ ξ' ∈ G, -C_W_lb ≤ configEnergyW l K Φ (prependZeroVec l ξ') := by
    intro ξ' hξ'
    have hinj : Function.Injective (prependZeroVec l ξ') :=
      (injective_prependZeroVec_iff hl ξ').mpr (hG_inj ξ' hξ')
    rw [configEnergyW_def]
    have hsum : -(((l * l : ℕ) : ℝ) * m_bd) ≤
        ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j,
          Φ ‖prependZeroVec l ξ' j - prependZeroVec l ξ' k‖ := by
      calc -(((l * l : ℕ) : ℝ) * m_bd)
          = ∑ _j : Fin l, ∑ _k : Fin l, (-m_bd) := by simp; ring
        _ ≤ ∑ j : Fin l, ∑ k : Fin l,
              (if k = j then 0 else Φ ‖prependZeroVec l ξ' j - prependZeroVec l ξ' k‖) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
              by_cases hkj : k = j
              · simp only [hkj, ↓reduceIte]; linarith
              · simp only [hkj, ↓reduceIte]
                exact hm_bd _ (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hkj (hinj h).symm))
        _ = _ := Finset.sum_congr rfl fun j _ ↦ (sum_univ_erase_ite_db j _).symm
    have hmul := mul_le_mul_of_nonneg_left hsum hK
    dsimp only [C_W_lb]; linarith only [hmul]
  let P_lim_cap : ℝ :=
    (A₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l *
      (r_dress ^ (-(3 * (l : ℝ) / 2)) * (C_l ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) * B_g)
  have hP_lim_nn : 0 ≤ P_lim_cap := by dsimp only [P_lim_cap]; positivity
  let a₁ : ℝ := max (B₀ - δ_b) (B₀ / 2)
  let d₁ : ℝ := B₀ + δ_b
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (half_pos hB₀) (le_max_right _ _)
  have hB₀_mem : B₀ ∈ Ioo a₁ d₁ :=
    ⟨max_lt (by linarith) (half_lt_self hB₀), by dsimp only [d₁]; linarith⟩
  let liftQ := fun q : Space3 × (Space3 × (Fin (l - 1) → Space3)) × (Fin (l - 1) → Space3) ↦
    (q.1, q.2.1.1, prependZeroVec l q.2.2, prependZeroVec l q.2.1.2)
  have hgibbs_eq : ∀ q ∈ Ω,
      gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_phys q.1) q.2.1.1 q.2.2 q.2.1.2 =
        (A₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
          Real.exp (-A₀ * (kineticFluctV l ubar q.2.1.1 (prependZeroVec l q.2.1.2) +
            configEnergyW l K Φ (prependZeroVec l q.2.2))) *
          ρ₀ ^ l * g_phys q.1 q.2.2 := fun q _ ↦ by
    have h1 := gibbsLocalPhi_of_oneCell_coords hl K Φ ρ₀ A₀ ubar q.2.1.1
      (prependZeroVec_zero hl q.2.2) (prependZeroVec_zero hl q.2.1.2) (g_phys q.1)
    have hξ' : (fun i : Fin (l - 1) ↦ prependZeroVec l q.2.2 ⟨i.1 + 1, by omega⟩) = q.2.2 := by
      ext1 i; exact prependZeroVec_succ hl q.2.2 i
    have hv' : (fun i : Fin (l - 1) ↦ prependZeroVec l q.2.1.2 ⟨i.1 + 1, by omega⟩) = q.2.1.2 := by
      ext1 i; exact prependZeroVec_succ hl q.2.1.2 i
    dsimp only at h1
    rwa [hξ', hv'] at h1
  have hlim_tail : ∀ q ∈ Ω,
      0 ≤ gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_phys q.1) q.2.1.1 q.2.2 q.2.1.2 ∧
      gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_phys q.1) q.2.1.1 q.2.2 q.2.1.2 ≤
        P_lim_cap * Real.exp (-A₀ * configEnergyW l K Φ (prependZeroVec l q.2.2)) := by
    intro q hq
    rw [hgibbs_eq q hq]
    obtain ⟨hg_nn, hg_ub⟩ := hg_raw_bd q.1 hq.1 q.2.2 hq.2.2
    have hV_nn : 0 ≤ kineticFluctV l ubar q.2.1.1 (prependZeroVec l q.2.1.2) := by
      rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpref_nn : 0 ≤ (A₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l * g_phys q.1 q.2.2 := by
      dsimp only [g_phys]; positivity
    have hpref_ub : (A₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l * g_phys q.1 q.2.2 ≤ P_lim_cap := by
      dsimp only [g_phys, P_lim_cap]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg_ub (by positivity)) (by positivity)
    have hexp_ub : Real.exp (-A₀ * (kineticFluctV l ubar q.2.1.1 (prependZeroVec l q.2.1.2) +
          configEnergyW l K Φ (prependZeroVec l q.2.2))) ≤
        Real.exp (-A₀ * configEnergyW l K Φ (prependZeroVec l q.2.2)) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg hA₀_pos.le hV_nn])
    refine ⟨by dsimp only [g_phys]; positivity, ?_⟩
    calc (A₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
          Real.exp (-A₀ * (kineticFluctV l ubar q.2.1.1 (prependZeroVec l q.2.1.2) +
            configEnergyW l K Φ (prependZeroVec l q.2.2))) *
          ρ₀ ^ l * g_phys q.1 q.2.2
        = ((A₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l * g_phys q.1 q.2.2) *
            Real.exp (-A₀ * (kineticFluctV l ubar q.2.1.1 (prependZeroVec l q.2.1.2) +
              configEnergyW l K Φ (prependZeroVec l q.2.2))) := by ring
      _ ≤ P_lim_cap * Real.exp (-A₀ * configEnergyW l K Φ (prependZeroVec l q.2.2)) :=
          mul_le_mul hpref_ub hexp_ub (Real.exp_pos _).le hP_lim_nn
  have hZ_uv_all : IsBounded
      ((fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
        (p.2.1, p.2.2.1, p.2.2.2)) '' (liftQ '' Ω)) := by
    obtain ⟨R_Γ, hR_Γ⟩ := hΓ_bdd.subset_closedBall (0 : Space3 × (Fin (l - 1) → Space3))
    obtain ⟨R_ξ, hR_ξ⟩ := (isBounded_prependZeroVec_image hG_bdd).subset_closedBall
      (0 : Fin l → Space3)
    refine isBounded_iff_forall_norm_le.mpr ⟨max R_Γ 0 + max R_ξ 0, ?_⟩
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    dsimp only [liftQ]
    have hΓ_n : ‖q.2.1‖ ≤ max R_Γ 0 :=
      (mem_closedBall_zero_iff.mp (hR_Γ hq.2.1)).trans (le_max_left _ _)
    have hu_n : ‖q.2.1.1‖ ≤ max R_Γ 0 := (norm_fst_le q.2.1).trans hΓ_n
    have hv_n : ‖prependZeroVec l q.2.1.2‖ ≤ max R_Γ 0 := by
      rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro j; rw [prependZeroVec_def]
      by_cases hj : j.1 = 0
      · simp [hj, le_max_right R_Γ 0]
      · simp only [hj, ↓reduceDIte]
        exact (norm_le_pi_norm q.2.1.2 _).trans ((norm_snd_le q.2.1).trans hΓ_n)
    have hξ_n : ‖prependZeroVec l q.2.2‖ ≤ max R_ξ 0 :=
      (mem_closedBall_zero_iff.mp (hR_ξ ⟨q.2.2, hq.2.2, rfl⟩)).trans (le_max_left _ _)
    have h23 : ‖(prependZeroVec l q.2.2, prependZeroVec l q.2.1.2)‖ ≤ max R_Γ 0 + max R_ξ 0 := by
      rw [Prod.norm_def]
      exact max_le (hξ_n.trans (le_add_of_nonneg_left (le_max_right _ _)))
        (hv_n.trans (le_add_of_nonneg_right (le_max_right _ _)))
    rw [Prod.norm_def]
    exact max_le (hu_n.trans (le_add_of_nonneg_right (le_max_right _ _))) h23
  have hlow_unif : ∀ M_W : ℝ, C_W_lb ≤ M_W →
      let Ω_low := {q ∈ Ω | configEnergyW l K Φ (prependZeroVec l q.2.2) ≤ M_W}
      TendstoUniformlyOn
        (fun m q ↦ phiNl_oneCell_repaired (φ m) l K (εm m) Φ R ρ₀ B₀ ubar
          q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2))
        (fun q ↦ gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_phys q.1) q.2.1.1 q.2.2 q.2.1.2)
        atTop Ω_low ∧
      TendstoUniformlyOn
        (fun m q ↦ phiNl_oneCell (φ m) l K (εm m) Φ R ρ₀ B₀ ubar
          q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2))
        (fun q ↦ (C_l ρ₀ B₀) ^ (3 * (l : ℝ) / 2) *
          gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_phys q.1) q.2.1.1 q.2.2 q.2.1.2)
        atTop Ω_low := by
    intro M_W hMW_ge Ω_low
    let Z := liftQ '' Ω_low
    have hZ_uv : IsBounded
        ((fun p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
          (p.2.1, p.2.2.1, p.2.2.2)) '' Z) :=
      hZ_uv_all.subset (Set.image_mono (Set.image_mono fun _ hq ↦ hq.1))
    have hMW_Z : ∀ p ∈ Z, |configEnergyW l K Φ p.2.2.1| ≤ M_W := by
      rintro _ ⟨q, ⟨hq_Ω, hq_ub⟩, rfl⟩
      exact abs_le.mpr ⟨(neg_le_neg hMW_ge).trans (hW_lb_on_G q.2.2 hq_Ω.2.2), hq_ub⟩
    have hg_bd_Z : ∀ᶠ m in atTop, ∀ p ∈ Z, ∀ b ∈ Icc a₁ d₁,
        let k₁ := (3 * (l : ℝ) + 5) / 2
        m_corr ≤ g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 b ∧
          g_Nkl (φ m) k₁ l K (εm m) Φ R p.1 p.2.2.1 b ≤ M_corr := by
      filter_upwards [hin_R, hg_bd] with m hm_in hm_bd
      rintro _ ⟨q, ⟨hq_Ω, _⟩, rfl⟩ b hb
      have hb_dist : |b - B₀| ≤ δ_b := abs_sub_le_iff.mpr
        ⟨by dsimp only [d₁] at hb; linarith [hb.2],
         by have : B₀ - δ_b ≤ a₁ := le_max_left _ _; linarith [hb.1]⟩
      exact hm_bd q.1 (prependZeroVec l q.2.2)
        (hm_in q.1 hq_Ω.1 (prependZeroVec l q.2.2) ⟨q.2.2, hq_Ω.2.2, rfl⟩) b hb_dist
    have hg_unif_Z : TendstoUniformlyOn
        (fun m (p : Space3 × Space3 × (Fin l → Space3) × (Fin l → Space3)) ↦
          g_Nkl (φ m) ((3 * (l : ℝ) + 5) / 2) l K (εm m) Φ R p.1 p.2.2.1 B₀)
        (fun p ↦ g_raw p.1 p.2.2.1) atTop Z := by
      rw [Metric.tendstoUniformlyOn_iff] at hg_unif ⊢
      intro ε hε
      filter_upwards [hg_unif ε hε] with m hm
      rintro _ ⟨q, ⟨hq_Ω, _⟩, rfl⟩
      exact hm (q.1, prependZeroVec l q.2.2) ⟨hq_Ω.1, ⟨q.2.2, hq_Ω.2.2, rfl⟩⟩
    obtain ⟨_, hrep_Z, hprt_Z⟩ := tendstoUniformlyOn_phiNl_repaired_of_g_Nkl hΦ l hK hD hρ₀
      ha₁_pos hB₀_mem hm_pos hR_pos hφ hlim_l hCl_pos hCl_b ubar hZ_uv hMW_Z hg_bd_Z hg_unif_Z
    refine ⟨?_, ?_⟩
    · rw [Metric.tendstoUniformlyOn_iff] at hrep_Z ⊢; intro ε hε
      filter_upwards [hrep_Z ε hε] with m hm q hq
      have h1 := hm (liftQ q) ⟨q, hq, rfl⟩
      rwa [hgibbs_eq q hq.1]
    · rw [Metric.tendstoUniformlyOn_iff] at hprt_Z ⊢; intro ε hε
      filter_upwards [hprt_Z ε hε] with m hm q hq
      have h1 := hm (liftQ q) ⟨q, hq, rfl⟩
      rwa [hgibbs_eq q hq.1]
  obtain ⟨β, hβ_pos, M_exp, hM_exp_nn, hexp_ev⟩ := phiNl_oneCell_repaired_exp_bound hΦ l hK hD
    hρ₀ hB₀ hδ_b hm_pos hR_pos hφ hlim_l hCl_pos hCl_b ubar hg_bd
  have hrep_full : TendstoUniformlyOn
      (fun m q ↦ phiNl_oneCell_repaired (φ m) l K (εm m) Φ R ρ₀ B₀ ubar
        q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2))
      (fun q ↦ gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_phys q.1) q.2.1.1 q.2.2 q.2.1.2)
      atTop Ω := by
    refine tendstoUniformlyOn_of_low_energy_and_exp_tail hβ_pos hA₀_pos hM_exp_nn hP_lim_nn
      (fun M_W hM ↦ (hlow_unif M_W hM).1) ?_ (fun q hq _ ↦ hlim_tail q hq)
    filter_upwards [hexp_ev, hin_R] with m hm_exp hm_in q hq _
    have hinj := (injective_prependZeroVec_iff hl q.2.2).mpr (hG_inj q.2.2 hq.2.2)
    have hx_in := hm_in q.1 hq.1 (prependZeroVec l q.2.2) ⟨q.2.2, hq.2.2, rfl⟩
    obtain ⟨hnn, hbd⟩ :=
      hm_exp q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2) hinj hx_in
    have hV_nn : 0 ≤ kineticFluctV l ubar q.2.1.1 (prependZeroVec l q.2.1.2) := by
      rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨hnn, le_mul_exp_neg_of_mul_exp_le hnn hβ_pos hV_nn hbd⟩
  refine ⟨hrep_full, fun hprt_cond ↦ ?_⟩
  rcases hprt_cond with hG_comp | hΦ_nn
  · obtain ⟨M_W0, hMW0⟩ := hG_comp.exists_bound_of_continuousOn
      (continuousOn_configEnergyW_prependZeroVec hΦ hl K hG_inj)
    let M_W : ℝ := max C_W_lb M_W0
    have hlow := (hlow_unif M_W (le_max_left _ _)).2
    have hsub : Ω ⊆ {q ∈ Ω | configEnergyW l K Φ (prependZeroVec l q.2.2) ≤ M_W} :=
      fun q hq ↦ by
        have h1 : |configEnergyW l K Φ (prependZeroVec l q.2.2)| ≤ M_W0 := by
          simpa only [Real.norm_eq_abs] using hMW0 q.2.2 hq.2.2
        exact ⟨hq, ((le_abs_self _).trans h1).trans (le_max_right _ _)⟩
    exact hlow.mono hsub
  · obtain ⟨β', hβ'_pos, M_exp', hM_exp'_nn, hexp'_ev⟩ := phiNl_oneCell_exp_bound_nonneg hΦ hΦ_nn
      l hK hD hρ₀ hB₀ hδ_b hm_pos hR_pos hφ hlim_l hCl_pos hCl_b ubar hg_bd
    have hc_nn : 0 ≤ (C_l ρ₀ B₀) ^ (3 * (l : ℝ) / 2) := Real.rpow_nonneg hCl_pos.le _
    refine tendstoUniformlyOn_of_low_energy_and_exp_tail hβ'_pos hA₀_pos hM_exp'_nn
      (mul_nonneg hc_nn hP_lim_nn) (fun M_W hM ↦ (hlow_unif M_W hM).2) ?_
      (fun q hq _ ↦ ⟨mul_nonneg hc_nn (hlim_tail q hq).1,
        (mul_le_mul_of_nonneg_left (hlim_tail q hq).2 hc_nn).trans_eq (mul_assoc _ _ _).symm⟩)
    filter_upwards [hexp'_ev, hin_R] with m hm_exp hm_in q hq _
    have hinj := (injective_prependZeroVec_iff hl q.2.2).mpr (hG_inj q.2.2 hq.2.2)
    have hx_in := hm_in q.1 hq.1 (prependZeroVec l q.2.2) ⟨q.2.2, hq.2.2, rfl⟩
    obtain ⟨hnn, hbd⟩ :=
      hm_exp q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2) hinj hx_in
    have hV_nn : 0 ≤ kineticFluctV l ubar q.2.1.1 (prependZeroVec l q.2.1.2) := by
      rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨hnn, le_mul_exp_neg_of_mul_exp_le hnn hβ'_pos hV_nn hbd⟩

/-! ### 3. Theorem 6.1 (`\label{Thm:limit}`) -/

/-- **Theorem 6.1a (`\label{Thm:limit}`, unconditional fixed-`x ∈ interior R` form)**:
Given a subsequence `ψ` along which `C_{ψ m, 0, l}(ρ, b) → C_fam l ρ b` uniformly on compact
subsets of `(0, ∞) × [0, ∞)` (extractable from any initial subsequence via
`exists_subseq_forall_l_C_Nkl_rho_tendstoUniformlyOn`), suppose `C_fam 0 ρ₀ B₀ > 0`,
`HasDerivAt (C_fam 0 ρ₀) C_b B₀`, and the correlation bound `(6.3)` (`OneCellCorrelationBound`)
holds. Then for any interior point `x ∈ interior R`, there exist a further diagonal subsequence
`φ` and continuous non-negative correlation functions `g_lim l` (`l ≥ 1`) such that with dressed
inverse temperature `A₀ = dressedTempInv B₀ (C_fam 0 ρ₀ B₀) C_b > 0` `(6.5)`, for every `l ≥ 1`:
1. the global exponential decay bound `(6.4)` holds uniformly in `m`,
2. `phiNl_oneCell_repaired` converges uniformly on `Γ ×ˢ G` to `gibbsLocalPhi` `(6.1)` for any
   bounded collision-free `G` and bounded `Γ`,
3. printed `phiNl_oneCell` converges uniformly on `Γ ×ˢ G` to `(C_fam 0 ρ₀ B₀)^{3l/2}` times
   `gibbsLocalPhi` whenever `G` is compact or `Φ ≥ 0`. -/
theorem theorem_6_1_oneCell_gibbs_limit_at_x {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {K D ρ₀ B₀ C_b : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    {R : Set Space3} (hR_meas : MeasurableSet R) (hR_pos : 0 < volume.real R)
    {x : Space3} (hx : x ∈ interior R) (ubar : Space3)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {C_fam : ℕ → ℝ → ℝ → ℝ}
    (hlim : ∀ (l : ℕ) (Kset : Set (ℝ × ℝ)), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C_fam l p.1 p.2) atTop Kset)
    (hC0_pos : 0 < C_fam 0 ρ₀ B₀) (hC0_b : HasDerivAt (C_fam 0 ρ₀) C_b B₀)
    (hcorr : OneCellCorrelationBound ψ K D Φ R ρ₀ B₀) :
    let A₀ : ℝ := dressedTempInv B₀ (C_fam 0 ρ₀ B₀) C_b
    0 < A₀ ∧
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ)
      (g_lim : (l : ℕ) → (Fin (l - 1) → Space3) → ℝ),
      let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)
      ∀ l : ℕ, 1 ≤ l →
        Continuous (g_lim l) ∧
        (∀ ξ', 0 ≤ g_lim l ξ') ∧
        (∃ β > 0, ∃ M_exp ≥ 0, ∀ᶠ m in atTop,
          ∀ (x' u : Space3) (ξ v : Fin l → Space3),
            Function.Injective ξ → (∀ j : Fin l, x' + εm m • ξ j ∈ R) →
            0 ≤ phiNl_oneCell_repaired (ψ (φ m)) l K (εm m) Φ R ρ₀ B₀ ubar x' u ξ v ∧
              phiNl_oneCell_repaired (ψ (φ m)) l K (εm m) Φ R ρ₀ B₀ ubar x' u ξ v *
                Real.exp (β * (kineticFluctV l ubar u v + configEnergyW l K Φ ξ)) ≤ M_exp) ∧
        (∀ (G : Set (Fin (l - 1) → Space3)) (Γ : Set (Space3 × (Fin (l - 1) → Space3))),
          IsBounded G → (∀ ξ' ∈ G, Function.Injective (extXi ξ')) → IsBounded Γ →
          TendstoUniformlyOn
            (fun m (p : (Space3 × (Fin (l - 1) → Space3)) × (Fin (l - 1) → Space3)) ↦
              phiNl_oneCell_repaired (ψ (φ m)) l K (εm m) Φ R ρ₀ B₀ ubar
                x p.1.1 (prependZeroVec l p.2) (prependZeroVec l p.1.2))
            (fun p ↦ gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_lim l) p.1.1 p.2 p.1.2)
            atTop (Γ ×ˢ G) ∧
          ((IsCompact G ∨ (∀ r > 0, 0 ≤ Φ r)) →
            TendstoUniformlyOn
              (fun m (p : (Space3 × (Fin (l - 1) → Space3)) × (Fin (l - 1) → Space3)) ↦
                phiNl_oneCell (ψ (φ m)) l K (εm m) Φ R ρ₀ B₀ ubar
                  x p.1.1 (prependZeroVec l p.2) (prependZeroVec l p.1.2))
              (fun p ↦ (C_fam 0 ρ₀ B₀) ^ (3 * (l : ℝ) / 2) *
                gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_lim l) p.1.1 p.2 p.1.2)
              atTop (Γ ×ˢ G))) := by
  intro A₀
  have hr0_pos : 0 < 1 - (B₀ / C_fam 0 ρ₀ B₀) * C_b :=
    one_sub_b_div_C_mul_deriv_pos hΦ 0 hK hD hρ₀ hB₀ hR_pos hψ.tendsto_atTop (hlim 0)
      hC0_pos hC0_b
  have hA₀_pos : 0 < A₀ := by
    dsimp only [A₀]; rw [dressedTempInv_def]; exact mul_pos hB₀ hr0_pos
  have hC_eq : ∀ l : ℕ, 1 ≤ l →
      C_fam l ρ₀ B₀ = C_fam 0 ρ₀ B₀ ∧ 0 < C_fam l ρ₀ B₀ ∧ HasDerivAt (C_fam l ρ₀) C_b B₀ := by
    intro l hl
    obtain ⟨δ_b, m_c, M_c, hδ_b, hm_c, hg_bd⟩ := hcorr l hl
    obtain ⟨heq_on, hCl_pos, hCl_b, _⟩ := C_limit_eq_C0_on_Icc hΦ l hK hD hρ₀ hB₀ hδ_b hm_c
      hR_meas hR_pos hψ.tendsto_atTop hlim hC0_pos hC0_b hg_bd
    have hB_in : B₀ ∈ Icc (max (B₀ - δ_b / 2) (B₀ / 2)) (B₀ + δ_b / 2) :=
      ⟨max_le (by linarith) (half_lt_self hB₀).le, by linarith⟩
    exact ⟨heq_on B₀ hB_in, hCl_pos, hCl_b⟩
  let P (l : ℕ) (f : ℕ → ℕ) : Prop :=
    1 ≤ l → ∃ (g_raw : (Fin l → Space3) → ℝ) (B_g : ℝ),
      0 ≤ B_g ∧ Continuous g_raw ∧ (∀ ξ, 0 ≤ g_raw ξ ∧ g_raw ξ ≤ B_g) ∧
      (∀ Gξ : Set (Fin l → Space3), IsBounded Gξ →
        let εm := fun m ↦ (ρ₀ * volume.real R / ((f m : ℝ) * D)) ^ (1 / 3 : ℝ)
        let k₁ := (3 * (l : ℝ) + 5) / 2
        TendstoUniformlyOn (fun m ξ ↦ g_Nkl (f m) k₁ l K (εm m) Φ R x ξ B₀)
          g_raw atTop Gξ)
  obtain ⟨φ, hφ_mono, hP_diag⟩ := cantor_diagonal_subseq (P := fun l τ ↦ P l (ψ ∘ τ))
    (fun l τ χ hχ hP hl ↦ by
      obtain ⟨g_raw, B_g, hBg, hcont, hbd, hunif⟩ := hP hl
      exact ⟨g_raw, B_g, hBg, hcont, hbd, fun Gξ hGξ ↦
        tendstoUniformlyOn_comp_subseq hχ.tendsto_atTop (hunif Gξ hGξ)⟩)
    (fun l τ hP hl ↦ by
      obtain ⟨g_raw, B_g, hBg, hcont, hbd, hunif⟩ := hP hl
      exact ⟨g_raw, B_g, hBg, hcont, hbd, fun Gξ hGξ ↦
        tendstoUniformlyOn_of_shift_nat (hunif Gξ hGξ)⟩)
    (fun l τ hτ ↦ by
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · exact ⟨id, strictMono_id, fun h0 ↦ absurd h0 (by omega)⟩
      · have hcorr_τ := oneCellCorrelationBound_comp hτ.tendsto_atTop hcorr
        obtain ⟨δ1, m1, M1, hδ1, hm1, hgb1⟩ := hcorr_τ l hl_pos
        obtain ⟨δ2, m2, M2, hδ2, hm2, hgb2⟩ := hcorr_τ (l + 1) (by omega)
        obtain ⟨_, hCl_pos, hCl_b⟩ := hC_eq l hl_pos
        have hlim_τ : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
            TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ (τ m)) 0 l K D Φ R p.1 p.2)
              (fun p ↦ C_fam l p.1 p.2) atTop Kset := fun Kset hsub hcomp ↦
          tendstoUniformlyOn_comp_subseq hτ.tendsto_atTop (hlim l Kset hsub hcomp)
        obtain ⟨χ, hχ, g_raw, hcont, hbd, hunif⟩ := exists_subseq_g_Nkl_at_x hΦ l hK hD hρ₀ hB₀
          hδ1 hm1 hδ2 hm2 hR_meas hR_pos hx (hψ.comp hτ) hlim_τ hCl_pos hCl_b hgb1 hgb2
        exact ⟨χ, hχ, fun _ ↦ ⟨g_raw, max M1 1, zero_le_one.trans (le_max_right _ _),
          hcont, hbd, hunif⟩⟩)
    strictMono_id
  let r_dress : ℝ := 1 - (B₀ / C_fam 0 ρ₀ B₀) * C_b
  let g_lim (l : ℕ) : (Fin (l - 1) → Space3) → ℝ :=
    if hl : 1 ≤ l then
      let g_raw := Classical.choose (hP_diag l hl)
      fun ξ' ↦ r_dress ^ (-(3 * (l : ℝ) / 2)) * (C_fam 0 ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) *
        g_raw (prependZeroVec l ξ')
    else fun _ ↦ 1
  refine ⟨hA₀_pos, φ, hφ_mono, g_lim, fun l hl ↦ ?_⟩
  let g_raw := Classical.choose (hP_diag l hl)
  obtain ⟨B_g, hBg_nn, hg_cont, hg_bd_raw, hg_unif⟩ := Classical.choose_spec (hP_diag l hl)
  have hgl_eq : g_lim l = fun ξ' ↦
      r_dress ^ (-(3 * (l : ℝ) / 2)) * (C_fam 0 ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) *
        g_raw (prependZeroVec l ξ') := by
    dsimp only [g_lim]; simp only [hl, ↓reduceDIte]; rfl
  obtain ⟨hCl_eq_0, hCl_pos, hCl_b⟩ := hC_eq l hl
  have hlim_φ : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ (φ m)) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C_fam l p.1 p.2) atTop Kset := fun Kset hsub hcomp ↦
    tendstoUniformlyOn_comp_subseq hφ_mono.tendsto_atTop (hlim l Kset hsub hcomp)
  obtain ⟨δ_b, m_corr, M_corr, hδ_b, hm_corr, hg_bd_φ⟩ :=
    oneCellCorrelationBound_comp hφ_mono.tendsto_atTop hcorr l hl
  have hexp_l := phiNl_oneCell_repaired_exp_bound hΦ l hK hD hρ₀ hB₀ hδ_b hm_corr hR_pos
    (hψ.comp hφ_mono).tendsto_atTop hlim_φ hCl_pos hCl_b ubar hg_bd_φ
  refine ⟨by rw [hgl_eq]; exact continuous_const.mul (hg_cont.comp (continuous_prependZeroVec l)),
    fun ξ' ↦ by
      rw [hgl_eq]; have := (hg_bd_raw (prependZeroVec l ξ')).1; dsimp only [r_dress]; positivity,
    hexp_l, fun G Γ hG_bdd hG_inj hΓ_bdd ↦ ?_⟩
  have hg_unif_prod : TendstoUniformlyOn
      (fun m (p : Space3 × (Fin l → Space3)) ↦
        g_Nkl (ψ (φ m)) ((3 * (l : ℝ) + 5) / 2) l K
          ((ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R p.1 p.2 B₀)
      (fun p ↦ g_raw p.2) atTop (({x} : Set Space3) ×ˢ (prependZeroVec l '' G)) := by
    have hu1 := hg_unif (prependZeroVec l '' G) (isBounded_prependZeroVec_image hG_bdd)
    rw [Metric.tendstoUniformlyOn_iff] at hu1 ⊢; intro ε hε
    filter_upwards [hu1 ε hε] with m hm p hp
    rw [mem_singleton_iff.mp hp.1]
    exact hm p.2 hp.2
  have hup := upgrade_gibbs_convergence_via_exp_bound hΦ hl hK hD hρ₀ hB₀ hδ_b hm_corr hBg_nn
    hR_pos (hψ.comp hφ_mono).tendsto_atTop hlim_φ hCl_pos hCl_b ubar hg_bd_φ
    isCompact_singleton (Set.singleton_subset_iff.mpr hx) hG_bdd hG_inj hΓ_bdd
    (g_raw := fun _ ξ ↦ g_raw ξ) (fun _ _ ξ' _ ↦ hg_bd_raw (prependZeroVec l ξ')) hg_unif_prod
  have hA_eq : dressedTempInv B₀ (C_fam l ρ₀ B₀) C_b = A₀ := by rw [hCl_eq_0]
  have hg_phys_eq : (fun ξ' ↦ (1 - (B₀ / C_fam l ρ₀ B₀) * C_b) ^ (-(3 * (l : ℝ) / 2)) *
      (C_fam l ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) * g_raw (prependZeroVec l ξ')) = g_lim l := by
    rw [hCl_eq_0, hgl_eq]
  refine ⟨?_, fun hcond ↦ ?_⟩
  · have h1 := hup.1
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢; intro ε hε
    filter_upwards [h1 ε hε] with m hm p hp
    have h2 := hm (x, p) ⟨mem_singleton x, hp⟩
    rwa [hA_eq, hg_phys_eq] at h2
  · have h1 := hup.2 hcond
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢; intro ε hε
    filter_upwards [h1 ε hε] with m hm p hp
    have h2 := hm (x, p) ⟨mem_singleton x, hp⟩
    rwa [hA_eq, hg_phys_eq, hCl_eq_0] at h2

/-- **Theorem 6.1b (`\label{Thm:limit}`, joint `(x, u, ξ, v)` form on `R' ⊆ interior R`)**:
Under the hypotheses of Theorem 6.1 together with Conjecture 4 (`DiffXBoundedConjecture`,
`\label{conj:deri}`, lines 2519–2525) for each `l ≥ 1`, there exist a further diagonal subsequence
`φ` and continuous non-negative correlation functions `g_lim l : Space3 → (Fin (l - 1) → Space3) →
ℝ` on `interior R ×ˢ univ` (`l ≥ 1`) such that with dressed inverse temperature
`A₀ = dressedTempInv B₀ (C_fam 0 ρ₀ B₀) C_b > 0` `(6.5)`, for every `l ≥ 1`:
1. the global exponential decay bound `(6.4)` holds uniformly in `m`,
2. `phiNl_oneCell_repaired` converges uniformly on `R' ×ˢ (Γ ×ˢ G)` to `gibbsLocalPhi` `(6.1)` for
   any compact `R' ⊆ interior R`, bounded collision-free `G`, and bounded `Γ`,
3. printed `phiNl_oneCell` converges uniformly on `R' ×ˢ (Γ ×ˢ G)` to `(C_fam 0 ρ₀ B₀)^{3l/2}`
   times `gibbsLocalPhi` whenever `G` is compact or `Φ ≥ 0`. -/
theorem theorem_6_1_oneCell_gibbs_limit_joint {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {K D ρ₀ B₀ C_b : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    {R : Set Space3} (hR_meas : MeasurableSet R) (hR_pos : 0 < volume.real R) (ubar : Space3)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {C_fam : ℕ → ℝ → ℝ → ℝ}
    (hlim : ∀ (l : ℕ) (Kset : Set (ℝ × ℝ)), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C_fam l p.1 p.2) atTop Kset)
    (hC0_pos : 0 < C_fam 0 ρ₀ B₀) (hC0_b : HasDerivAt (C_fam 0 ρ₀) C_b B₀)
    (hcorr : OneCellCorrelationBound ψ K D Φ R ρ₀ B₀)
    (hconj : ∀ l : ℕ, 1 ≤ l → ∃ δ_x > 0,
      DiffXBoundedConjecture ψ ((3 * (l : ℝ) + 5) / 2) l K D Φ R ρ₀ B₀ δ_x) :
    let A₀ : ℝ := dressedTempInv B₀ (C_fam 0 ρ₀ B₀) C_b
    0 < A₀ ∧
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ)
      (g_lim : (l : ℕ) → Space3 → (Fin (l - 1) → Space3) → ℝ),
      let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((ψ (φ m) : ℝ) * D)) ^ (1 / 3 : ℝ)
      ∀ l : ℕ, 1 ≤ l →
        ContinuousOn (fun p : Space3 × (Fin (l - 1) → Space3) ↦ g_lim l p.1 p.2)
          (interior R ×ˢ Set.univ) ∧
        (∀ x ∈ interior R, ∀ ξ', 0 ≤ g_lim l x ξ') ∧
        (∃ β > 0, ∃ M_exp ≥ 0, ∀ᶠ m in atTop,
          ∀ (x' u : Space3) (ξ v : Fin l → Space3),
            Function.Injective ξ → (∀ j : Fin l, x' + εm m • ξ j ∈ R) →
            0 ≤ phiNl_oneCell_repaired (ψ (φ m)) l K (εm m) Φ R ρ₀ B₀ ubar x' u ξ v ∧
              phiNl_oneCell_repaired (ψ (φ m)) l K (εm m) Φ R ρ₀ B₀ ubar x' u ξ v *
                Real.exp (β * (kineticFluctV l ubar u v + configEnergyW l K Φ ξ)) ≤ M_exp) ∧
        (∀ (R' : Set Space3) (G : Set (Fin (l - 1) → Space3))
            (Γ : Set (Space3 × (Fin (l - 1) → Space3))),
          IsCompact R' → R' ⊆ interior R →
          IsBounded G → (∀ ξ' ∈ G, Function.Injective (extXi ξ')) → IsBounded Γ →
          TendstoUniformlyOn
            (fun m (q : Space3 × (Space3 × (Fin (l - 1) → Space3)) × (Fin (l - 1) → Space3)) ↦
              phiNl_oneCell_repaired (ψ (φ m)) l K (εm m) Φ R ρ₀ B₀ ubar
                q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2))
            (fun q ↦ gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_lim l q.1) q.2.1.1 q.2.2 q.2.1.2)
            atTop (R' ×ˢ (Γ ×ˢ G)) ∧
          ((IsCompact G ∨ (∀ r > 0, 0 ≤ Φ r)) →
            TendstoUniformlyOn
              (fun m (q : Space3 × (Space3 × (Fin (l - 1) → Space3)) × (Fin (l - 1) → Space3)) ↦
                phiNl_oneCell (ψ (φ m)) l K (εm m) Φ R ρ₀ B₀ ubar
                  q.1 q.2.1.1 (prependZeroVec l q.2.2) (prependZeroVec l q.2.1.2))
              (fun q ↦ (C_fam 0 ρ₀ B₀) ^ (3 * (l : ℝ) / 2) *
                gibbsLocalPhi K Φ ρ₀ A₀ ubar (g_lim l q.1) q.2.1.1 q.2.2 q.2.1.2)
              atTop (R' ×ˢ (Γ ×ˢ G)))) := by
  intro A₀
  have hr0_pos : 0 < 1 - (B₀ / C_fam 0 ρ₀ B₀) * C_b :=
    one_sub_b_div_C_mul_deriv_pos hΦ 0 hK hD hρ₀ hB₀ hR_pos hψ.tendsto_atTop (hlim 0)
      hC0_pos hC0_b
  have hA₀_pos : 0 < A₀ := by
    dsimp only [A₀]; rw [dressedTempInv_def]; exact mul_pos hB₀ hr0_pos
  have hC_eq : ∀ l : ℕ, 1 ≤ l →
      C_fam l ρ₀ B₀ = C_fam 0 ρ₀ B₀ ∧ 0 < C_fam l ρ₀ B₀ ∧ HasDerivAt (C_fam l ρ₀) C_b B₀ := by
    intro l hl
    obtain ⟨δ_b, m_c, M_c, hδ_b, hm_c, hg_bd⟩ := hcorr l hl
    obtain ⟨heq_on, hCl_pos, hCl_b, _⟩ := C_limit_eq_C0_on_Icc hΦ l hK hD hρ₀ hB₀ hδ_b hm_c
      hR_meas hR_pos hψ.tendsto_atTop hlim hC0_pos hC0_b hg_bd
    have hB_in : B₀ ∈ Icc (max (B₀ - δ_b / 2) (B₀ / 2)) (B₀ + δ_b / 2) :=
      ⟨max_le (by linarith) (half_lt_self hB₀).le, by linarith⟩
    exact ⟨heq_on B₀ hB_in, hCl_pos, hCl_b⟩
  let P (l : ℕ) (f : ℕ → ℕ) : Prop :=
    1 ≤ l → ∃ (g_raw : Space3 → (Fin l → Space3) → ℝ) (B_g : ℝ),
      0 ≤ B_g ∧
      ContinuousOn (fun p : Space3 × (Fin l → Space3) ↦ g_raw p.1 p.2)
        (interior R ×ˢ Set.univ) ∧
      (∀ x ∈ interior R, ∀ ξ, 0 ≤ g_raw x ξ ∧ g_raw x ξ ≤ B_g) ∧
      (∀ (R' : Set Space3) (Gξ : Set (Fin l → Space3)),
        IsCompact R' → R' ⊆ interior R → IsBounded Gξ →
        let εm := fun m ↦ (ρ₀ * volume.real R / ((f m : ℝ) * D)) ^ (1 / 3 : ℝ)
        let k₁ := (3 * (l : ℝ) + 5) / 2
        TendstoUniformlyOn
          (fun m (p : Space3 × (Fin l → Space3)) ↦ g_Nkl (f m) k₁ l K (εm m) Φ R p.1 p.2 B₀)
          (fun p ↦ g_raw p.1 p.2) atTop (R' ×ˢ Gξ))
  obtain ⟨φ, hφ_mono, hP_diag⟩ := cantor_diagonal_subseq (P := fun l τ ↦ P l (ψ ∘ τ))
    (fun l τ χ hχ hP hl ↦ by
      obtain ⟨g_raw, B_g, hBg, hcont, hbd, hunif⟩ := hP hl
      exact ⟨g_raw, B_g, hBg, hcont, hbd, fun R' Gξ hR' hsub hGξ ↦
        tendstoUniformlyOn_comp_subseq hχ.tendsto_atTop (hunif R' Gξ hR' hsub hGξ)⟩)
    (fun l τ hP hl ↦ by
      obtain ⟨g_raw, B_g, hBg, hcont, hbd, hunif⟩ := hP hl
      exact ⟨g_raw, B_g, hBg, hcont, hbd, fun R' Gξ hR' hsub hGξ ↦
        tendstoUniformlyOn_of_shift_nat (hunif R' Gξ hR' hsub hGξ)⟩)
    (fun l τ hτ ↦ by
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · exact ⟨id, strictMono_id, fun h0 ↦ absurd h0 (by omega)⟩
      · have hcorr_τ := oneCellCorrelationBound_comp hτ.tendsto_atTop hcorr
        obtain ⟨δ1, m1, M1, hδ1, hm1, hgb1⟩ := hcorr_τ l hl_pos
        obtain ⟨δ2, m2, M2, hδ2, hm2, hgb2⟩ := hcorr_τ (l + 1) (by omega)
        obtain ⟨δ_x, hδ_x, hconj_l⟩ := hconj l hl_pos
        have hconj_τ := diffXBoundedConjecture_comp hτ.tendsto_atTop hconj_l
        obtain ⟨_, hCl_pos, hCl_b⟩ := hC_eq l hl_pos
        have hlim_τ : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
            TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ (τ m)) 0 l K D Φ R p.1 p.2)
              (fun p ↦ C_fam l p.1 p.2) atTop Kset := fun Kset hsub hcomp ↦
          tendstoUniformlyOn_comp_subseq hτ.tendsto_atTop (hlim l Kset hsub hcomp)
        obtain ⟨χ, hχ, g_raw, hcont, hbd, hunif⟩ := exists_subseq_g_Nkl_joint hΦ l hK hD hρ₀ hB₀
          hδ1 hm1 hδ2 hm2 hδ_x hR_meas hR_pos (hψ.comp hτ) hlim_τ hCl_pos hCl_b hgb1 hgb2 hconj_τ
        exact ⟨χ, hχ, fun _ ↦ ⟨g_raw, max M1 1, zero_le_one.trans (le_max_right _ _),
          hcont, hbd, hunif⟩⟩)
    strictMono_id
  let r_dress : ℝ := 1 - (B₀ / C_fam 0 ρ₀ B₀) * C_b
  let g_lim (l : ℕ) : Space3 → (Fin (l - 1) → Space3) → ℝ :=
    if hl : 1 ≤ l then
      let g_raw := Classical.choose (hP_diag l hl)
      fun x ξ' ↦ r_dress ^ (-(3 * (l : ℝ) / 2)) * (C_fam 0 ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) *
        g_raw x (prependZeroVec l ξ')
    else fun _ _ ↦ 1
  refine ⟨hA₀_pos, φ, hφ_mono, g_lim, fun l hl ↦ ?_⟩
  let g_raw := Classical.choose (hP_diag l hl)
  obtain ⟨B_g, hBg_nn, hg_cont, hg_bd_raw, hg_unif⟩ := Classical.choose_spec (hP_diag l hl)
  have hgl_eq : g_lim l = fun x ξ' ↦
      r_dress ^ (-(3 * (l : ℝ) / 2)) * (C_fam 0 ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) *
        g_raw x (prependZeroVec l ξ') := by
    dsimp only [g_lim]; simp only [hl, ↓reduceDIte]; rfl
  obtain ⟨hCl_eq_0, hCl_pos, hCl_b⟩ := hC_eq l hl
  have hlim_φ : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (ψ (φ m)) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C_fam l p.1 p.2) atTop Kset := fun Kset hsub hcomp ↦
    tendstoUniformlyOn_comp_subseq hφ_mono.tendsto_atTop (hlim l Kset hsub hcomp)
  obtain ⟨δ_b, m_corr, M_corr, hδ_b, hm_corr, hg_bd_φ⟩ :=
    oneCellCorrelationBound_comp hφ_mono.tendsto_atTop hcorr l hl
  have hexp_l := phiNl_oneCell_repaired_exp_bound hΦ l hK hD hρ₀ hB₀ hδ_b hm_corr hR_pos
    (hψ.comp hφ_mono).tendsto_atTop hlim_φ hCl_pos hCl_b ubar hg_bd_φ
  have hgl_cont : ContinuousOn (fun p : Space3 × (Fin (l - 1) → Space3) ↦ g_lim l p.1 p.2)
      (interior R ×ˢ Set.univ) := by
    rw [hgl_eq]
    have hmap_c : Continuous (fun p : Space3 × (Fin (l - 1) → Space3) ↦
        (p.1, prependZeroVec l p.2)) :=
      continuous_fst.prodMk ((continuous_prependZeroVec l).comp continuous_snd)
    exact continuousOn_const.mul
      (hg_cont.comp hmap_c.continuousOn fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩)
  refine ⟨hgl_cont,
    fun x hx ξ' ↦ by
      rw [hgl_eq]; have := (hg_bd_raw x hx (prependZeroVec l ξ')).1
      dsimp only [r_dress]; positivity,
    hexp_l, fun R' G Γ hR'_comp hR'_sub hG_bdd hG_inj hΓ_bdd ↦ ?_⟩
  have hup := upgrade_gibbs_convergence_via_exp_bound hΦ hl hK hD hρ₀ hB₀ hδ_b hm_corr hBg_nn
    hR_pos (hψ.comp hφ_mono).tendsto_atTop hlim_φ hCl_pos hCl_b ubar hg_bd_φ
    hR'_comp hR'_sub hG_bdd hG_inj hΓ_bdd
    (fun x hx ξ' _ ↦ hg_bd_raw x (hR'_sub hx) (prependZeroVec l ξ'))
    (hg_unif R' (prependZeroVec l '' G) hR'_comp hR'_sub (isBounded_prependZeroVec_image hG_bdd))
  have hA_eq : dressedTempInv B₀ (C_fam l ρ₀ B₀) C_b = A₀ := by rw [hCl_eq_0]
  have hg_phys_eq : (fun x ξ' ↦ (1 - (B₀ / C_fam l ρ₀ B₀) * C_b) ^ (-(3 * (l : ℝ) / 2)) *
      (C_fam l ρ₀ B₀) ^ (-(3 * (l : ℝ) / 2)) * g_raw x (prependZeroVec l ξ')) = g_lim l := by
    rw [hCl_eq_0, hgl_eq]
  refine ⟨?_, fun hcond ↦ ?_⟩
  · have h1 := hup.1
    rwa [hA_eq, hg_phys_eq] at h1
  · have h2 := hup.2 hcond
    rwa [hA_eq, hg_phys_eq, hCl_eq_0] at h2

end Papers.arxiv_2608_10612
