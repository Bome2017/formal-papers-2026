module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "Asynchronous
   Multi-Channel USF: Modified CRT for Modulo Unfolding", arXiv:2606.21012 (v1),
   https://arxiv.org/abs/2606.21012. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21012.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asynchronous Multi-Channel Unlimited Sensing: Recovery and Remarks

Exact residue and sample recovery guarantees for asynchronous multi-channel unlimited sensing
(`MC-USF`):

1. **Dynamic-range feasibility box (`groundTruthResidue_mem_box`, `residueBoxBound_lt`,
   `groundTruthResidue_isFeasible`)**:
   Under $\|g\|_{L_\infty} < \lambda_{\mathrm{lcm}} - \max_l \lambda_l$, the ground-truth
   residue $\gamma_l^n$ lies in $[-\Gamma_l, \Gamma_l]$ with
   $\Gamma_l = \lfloor (\|g\|_{L_\infty} + \lambda_l)/(2\lambda_l) \rfloor <
   \lambda_{\mathrm{lcm}} / (2\lambda_l)$.
2. **Pairwise coprime product divisibility (`coprime_prod_dvd_of_all_dvd`)**:
   Common divisibility by pairwise coprime $\kappa_0, \dots, \kappa_{L-1}$ implies divisibility by
   $\prod_{l=0}^{L-1} \kappa_l$.
3. **Deviation identity (`deviation_identity`)**:
   $\mathbf{B}\boldsymbol{\Lambda}(\boldsymbol{\gamma}_n - \widetilde{\boldsymbol{\gamma}}_n) =
   \frac{1}{2}(\mathbf{B}\mathbf{g}_n - \mathbf{B}\widetilde{\mathbf{g}}_n)$.
4. **Main recovery theorem (`unique_constrained_minimizer_of_smooth`,
   `exact_sample_reconstruction_of_smooth`)**:
   When $\max_n t_c^n \Omega \|g\|_{L_\infty} < \lambda$ and
   $\|g\|_{L_\infty} < \lambda_{\mathrm{lcm}} - \max_l \lambda_l$, the ground-truth residue
   vector is the unique constrained minimizer of
   $\|\mathbf{B}\mathbf{y}_n + 2\mathbf{B}\boldsymbol{\Lambda}\widetilde{\boldsymbol{\gamma}}\|$
   in $\ell_\infty$ over $|\widetilde{\gamma}_l| < \lambda_{\mathrm{lcm}} / (2\lambda_l)$, and
   reconstructs all unfolded samples $g_l^n$ exactly.
5. **Architectural remarks (`dynamic_range_strictMono_append`,
   `quantized_graph_smoothness_bound`, `quantized_unique_minimizer`,
   `pairwise_lookup_congruence`)**:
   Strict dynamic-range expansion upon appending a channel $\kappa_{\mathrm{new}} \ge 2$,
   quantized-measurement robustness, and pairwise look-up table congruence.

## Main declarations

* `groundTruthResidue_mem_box`, `residueBoxBound_lt`, `groundTruthResidue_isFeasible`
* `coprime_prod_dvd_of_all_dvd`
* `deviation_identity`
* `unique_constrained_minimizer_of_smooth`, `exact_sample_reconstruction_of_smooth`
* `dynamic_range_strictMono_append`
* `quantized_graph_smoothness_bound`, `quantized_unique_minimizer`
* `pairwise_lookup_congruence`

## Source correspondence

From `main.tex` (`arXiv:2606.21012v1`, Section 2):
* Equation `(12)`: `groundTruthResidue_mem_box`, `residueBoxBound_lt`,
  `groundTruthResidue_isFeasible`
* Equations `(10)`, `(16)`: `coprime_prod_dvd_of_all_dvd`
* Equation `(14)`: `deviation_identity`
* Theorem 1, Equations `(13)`–`(17)`:
  `unique_constrained_minimizer_of_smooth`, `exact_sample_reconstruction_of_smooth`
* Remarks `R1`, `R3`, `R4`: `dynamic_range_strictMono_append`,
  `quantized_graph_smoothness_bound`, `quantized_unique_minimizer`, `pairwise_lookup_congruence`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_21012

open Function
open scoped Matrix

public section

private lemma channelThreshold_pos {L : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l) (l : Fin L) :
    0 < channelThreshold lam κ l := by
  rw [channelThreshold_def]
  exact mul_pos hlam (Nat.cast_pos.mpr (hκ l))

private lemma channelThreshold_le_maxThreshold {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) (l : Fin L) :
    channelThreshold lam κ l ≤ maxThreshold lam κ := by
  rw [maxThreshold_def]
  exact le_csSup (Set.finite_range _).bddAbove ⟨l, rfl⟩

private lemma lcmThreshold_pos {L : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l) :
    0 < lcmThreshold lam κ := by
  rw [lcmThreshold_def]
  have hprod : 0 < ∏ l : Fin L, κ l :=
    lt_of_lt_of_le Nat.zero_lt_one (Finset.one_le_prod fun l _ ↦ hκ l)
  have hprodR : (0 : ℝ) < ∏ l : Fin L, (κ l : ℝ) := by exact_mod_cast hprod
  exact mul_pos hlam hprodR

/-! ### 1. Dynamic-Range Box and Residue Feasibility -/

/-- Ground-truth integer residues lie within the dynamic-range box $[-\Gamma_l, \Gamma_l]$. -/
theorem groundTruthResidue_mem_box {N L : ℕ} (g : ℝ → ℝ) (T : ℝ) {lam gNorm : ℝ}
    (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hSample : ∀ l : Fin L, |channelSample g T offset n l| ≤ gNorm) (l : Fin L) :
    -(residueBoxBound gNorm lam κ l) ≤ groundTruthResidue g T lam κ offset n l ∧
      groundTruthResidue g T lam κ offset n l ≤ residueBoxBound gNorm lam κ l := by
  have htl : 0 < channelThreshold lam κ l := channelThreshold_pos hlam hκ l
  have h2tl : 0 < 2 * channelThreshold lam κ l := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hSample l)
  rw [groundTruthResidue_def, foldIndex_def, residueBoxBound_def]
  constructor
  · rw [Int.le_floor]
    push_cast
    have hlt : (gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l) - 1 <
        (⌊(gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l)⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have h1 : 1 - (gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l) =
        (-gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l) := by
      field_simp [htl.ne']
      ring
    have h2 : (-gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l) ≤
        (channelSample g T offset n l + channelThreshold lam κ l) /
          (2 * channelThreshold lam κ l) :=
      div_le_div_of_nonneg_right (by linarith) h2tl.le
    have h3 : (channelSample g T offset n l + channelThreshold lam κ l) /
        (2 * channelThreshold lam κ l) =
        channelSample g T offset n l / (2 * channelThreshold lam κ l) + 1 / 2 := by
      field_simp [htl.ne']
    linarith
  · apply Int.floor_mono
    have h1 : channelSample g T offset n l / (2 * channelThreshold lam κ l) + 1 / 2 =
        (channelSample g T offset n l + channelThreshold lam κ l) /
          (2 * channelThreshold lam κ l) := by
      field_simp [htl.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) h2tl.le

/-- Under the dynamic-range condition $\|g\|_{L_\infty} < \lambda_{\mathrm{lcm}} - \max_l
\lambda_l$, the box bound satisfies $\Gamma_l < \lambda_{\mathrm{lcm}} / (2\lambda_l)$. -/
theorem residueBoxBound_lt {L : ℕ} {lam gNorm : ℝ} (hlam : 0 < lam)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ) (l : Fin L) :
    (residueBoxBound gNorm lam κ l : ℝ) <
      lcmThreshold lam κ / (2 * channelThreshold lam κ l) := by
  have htl : 0 < channelThreshold lam κ l := channelThreshold_pos hlam hκ l
  have h2tl : 0 < 2 * channelThreshold lam κ l := by linarith
  have hmax : channelThreshold lam κ l ≤ maxThreshold lam κ :=
    channelThreshold_le_maxThreshold lam κ l
  rw [residueBoxBound_def]
  calc
    (⌊(gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l)⌋ : ℝ)
      ≤ (gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l) := Int.floor_le _
    _ < lcmThreshold lam κ / (2 * channelThreshold lam κ l) :=
      div_lt_div_of_pos_right (by linarith) h2tl

/-- Ground-truth integer residues satisfy the feasibility constraint
$|\gamma_l^n| < \lambda_{\mathrm{lcm}} / (2\lambda_l)$ for all channels. -/
theorem groundTruthResidue_isFeasible {N L : ℕ} (g : ℝ → ℝ) (T : ℝ) {lam gNorm : ℝ}
    (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ)
    (hSample : ∀ l : Fin L, |channelSample g T offset n l| ≤ gNorm) :
    IsFeasibleResidue lam κ (groundTruthResidue g T lam κ offset n) := by
  rw [isFeasibleResidue_iff]
  intro l
  obtain ⟨hlo, hhi⟩ := groundTruthResidue_mem_box g T hlam hκ offset n hSample l
  have habs : |(groundTruthResidue g T lam κ offset n l : ℝ)| ≤
      (residueBoxBound gNorm lam κ l : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact lt_of_le_of_lt habs (residueBoxBound_lt hlam hκ hDR l)

/-! ### 2. Pairwise Coprime Divisibility and Deviation Identity -/

/-- If pairwise coprime moduli $\kappa_l$ each divide an integer $c$, their product divides $c$. -/
theorem coprime_prod_dvd_of_all_dvd {L : ℕ} {κ : Fin L → ℕ}
    (hcop : Pairwise (Nat.Coprime on κ)) {c : ℤ}
    (hdvd : ∀ l : Fin L, (κ l : ℤ) ∣ c) :
    (∏ l : Fin L, (κ l : ℤ)) ∣ c := by
  have hcopZ : Pairwise (IsCoprime on fun l : Fin L ↦ (κ l : ℤ)) :=
    fun i j hij ↦ Nat.isCoprime_iff_coprime.mpr (hcop hij)
  exact Fintype.prod_dvd_of_coprime hcopZ hdvd

/-- Exact algebraic identity relating residue deviation to reconstructed sample difference:
$\mathbf{B}\boldsymbol{\Lambda}(\boldsymbol{\gamma}_n - \widetilde{\boldsymbol{\gamma}}_n) =
\frac{1}{2}(\mathbf{B}\mathbf{g}_n - \mathbf{B}\widetilde{\mathbf{g}}_n)$. -/
theorem deviation_identity {N L : ℕ} (g : ℝ → ℝ) (T : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (γ' : Fin L → ℤ) :
    (completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun l ↦ channelThreshold lam κ l *
          ((groundTruthResidue g T lam κ offset n l : ℝ) - (γ' l : ℝ))) =
      (1 / 2 : ℝ) •
        (((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ channelSample g T offset n) -
         ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
           reconstructSample lam κ (foldedMeasurement g T lam κ offset n) γ')) := by
  ext e
  simp only [completeGraphIncidence_map_mulVec_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [channelSample_eq_reconstructSample g T hlam hκ offset n e.1.1,
    channelSample_eq_reconstructSample g T hlam hκ offset n e.1.2]
  simp only [reconstructSample_def]
  ring

/-! ### 3. Uniqueness and Exact Sample Reconstruction (Theorem 1) -/

private lemma residue_eq_of_objective_le {L : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (hcop : Pairwise (Nat.Coprime on κ))
    {y : Fin L → ℝ} {γ γ' : Fin L → ℤ}
    (hFeas : IsFeasibleResidue lam κ γ) (hFeas' : IsFeasibleResidue lam κ γ')
    {τ : ℝ} (hτ : τ < lam)
    (hObj : integerProgramObjective L lam κ y γ ≤ τ)
    (hObj' : integerProgramObjective L lam κ y γ' ≤ τ) :
    γ' = γ := by
  rcases isEmpty_or_nonempty (Fin L) with hemp | ⟨⟨l₀⟩⟩
  · exact Subsingleton.elim γ' γ
  · rw [integerProgramObjective_def] at hObj hObj'
    rw [isFeasibleResidue_iff] at hFeas hFeas'
    let B := (completeGraphIncidence L).map (Int.cast : ℤ → ℝ)
    let u : Fin L → ℝ := fun l ↦ y l + 2 * channelThreshold lam κ l * (γ l : ℝ)
    let u' : Fin L → ℝ := fun l ↦ y l + 2 * channelThreshold lam κ l * (γ' l : ℝ)
    let d : Fin L → ℤ := fun l ↦ (κ l : ℤ) * (γ l - γ' l)
    have hdev :
        B *ᵥ (fun l ↦ channelThreshold lam κ l * ((γ l : ℝ) - (γ' l : ℝ))) =
          (1 / 2 : ℝ) • ((B *ᵥ u) - (B *ᵥ u')) := by
      ext e
      simp only [B, u, u', completeGraphIncidence_map_mulVec_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    have hnorm1 :
        finLinftyNorm (B *ᵥ (fun l ↦ channelThreshold lam κ l * ((γ l : ℝ) - (γ' l : ℝ)))) ≤ τ := by
      rw [hdev, finLinftyNorm_smul]
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
      rw [hhalf]
      have hsub := finLinftyNorm_sub_le (B *ᵥ u) (B *ᵥ u')
      linarith
    have hscale :
        B *ᵥ (fun l ↦ channelThreshold lam κ l * ((γ l : ℝ) - (γ' l : ℝ))) =
          lam • (B *ᵥ fun l : Fin L ↦ (d l : ℝ)) := by
      ext e
      simp only [B, d, completeGraphIncidence_map_mulVec_apply, Pi.smul_apply, smul_eq_mul,
        channelThreshold_def, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
      ring
    have hnorm2 : finLinftyNorm (B *ᵥ fun l : Fin L ↦ (d l : ℝ)) < 1 := by
      have hlt : lam * finLinftyNorm (B *ᵥ fun l : Fin L ↦ (d l : ℝ)) < lam := by
        have h1 : finLinftyNorm (lam • (B *ᵥ fun l : Fin L ↦ (d l : ℝ))) < lam := by
          rw [← hscale]
          exact lt_of_le_of_lt hnorm1 hτ
        rwa [finLinftyNorm_smul, abs_of_pos hlam] at h1
      nlinarith
    have hBd : completeGraphIncidence L *ᵥ d = 0 := by
      ext e
      simp only [completeGraphIncidence_mulVec_int_apply, Pi.zero_apply]
      have he : |((d e.1.1 - d e.1.2 : ℤ) : ℝ)| < 1 := by
        have hlt := lt_of_le_of_lt
          (abs_apply_le_finLinftyNorm (B *ᵥ fun l : Fin L ↦ (d l : ℝ)) e) hnorm2
        simpa [B] using hlt
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast he)
    have hconst : ∀ l₁ l₂ : Fin L, d l₁ = d l₂ :=
      (completeGraphIncidence_mulVec_int_eq_zero_iff L d).mp hBd
    have hdvd : ∀ l : Fin L, (κ l : ℤ) ∣ d l₀ := fun l ↦
      ⟨γ l - γ' l, (hconst l₀ l).trans rfl⟩
    obtain ⟨hn, hprod⟩ := coprime_prod_dvd_of_all_dvd hcop hdvd
    have hlcmPos : 0 < lcmThreshold lam κ := lcmThreshold_pos hlam hκ
    have hhnZero : hn = 0 := by
      have htlPos : 0 < channelThreshold lam κ l₀ := channelThreshold_pos hlam hκ l₀
      have hreal : channelThreshold lam κ l₀ * ((γ l₀ : ℝ) - (γ' l₀ : ℝ)) =
          lcmThreshold lam κ * (hn : ℝ) := by
        have hcast : ((d l₀ : ℤ) : ℝ) = (((∏ l : Fin L, (κ l : ℤ)) * hn : ℤ) : ℝ) :=
          congrArg Int.cast hprod
        simp only [d, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_prod] at hcast
        rw [channelThreshold_def, lcmThreshold_def]
        calc
          lam * (κ l₀ : ℝ) * ((γ l₀ : ℝ) - (γ' l₀ : ℝ))
            = lam * ((κ l₀ : ℝ) * ((γ l₀ : ℝ) - (γ' l₀ : ℝ))) := by ring
          _ = lam * ((∏ l : Fin L, (κ l : ℝ)) * (hn : ℝ)) := by rw [hcast]
          _ = lam * (∏ l : Fin L, (κ l : ℝ)) * (hn : ℝ) := by ring
      have hdiffLt : |(γ l₀ : ℝ) - (γ' l₀ : ℝ)| <
          lcmThreshold lam κ / channelThreshold lam κ l₀ := by
        have h1 := hFeas l₀
        have h2 := hFeas' l₀
        have htri : |(γ l₀ : ℝ) - (γ' l₀ : ℝ)| ≤ |(γ l₀ : ℝ)| + |(γ' l₀ : ℝ)| := abs_sub _ _
        have hsum : lcmThreshold lam κ / (2 * channelThreshold lam κ l₀) +
            lcmThreshold lam κ / (2 * channelThreshold lam κ l₀) =
            lcmThreshold lam κ / channelThreshold lam κ l₀ := by
          field_simp [htlPos.ne']
          ring
        linarith
      have habsEq : lcmThreshold lam κ * |(hn : ℝ)| =
          channelThreshold lam κ l₀ * |(γ l₀ : ℝ) - (γ' l₀ : ℝ)| := by
        calc
          lcmThreshold lam κ * |(hn : ℝ)|
            = |lcmThreshold lam κ * (hn : ℝ)| := by
                rw [abs_mul, abs_of_pos hlcmPos]
          _ = |channelThreshold lam κ l₀ * ((γ l₀ : ℝ) - (γ' l₀ : ℝ))| := by rw [← hreal]
          _ = channelThreshold lam κ l₀ * |(γ l₀ : ℝ) - (γ' l₀ : ℝ)| := by
                rw [abs_mul, abs_of_pos htlPos]
      have hmulLt : lcmThreshold lam κ * |(hn : ℝ)| < lcmThreshold lam κ := by
        rw [habsEq, ← lt_div_iff₀' htlPos]
        exact hdiffLt
      have hhnLt : |(hn : ℝ)| < 1 := by nlinarith
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast hhnLt)
    ext l
    have hdl : d l = 0 := by
      rw [hconst l l₀, hprod, hhnZero, mul_zero]
    have hκne : (κ l : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hκ l).ne'
    have hsubZero : γ l - γ' l = 0 := (mul_eq_zero.mp hdl).resolve_left hκne
    linarith

private lemma constrainedMinimizer_summary_of_objective_le {L : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (hcop : Pairwise (Nat.Coprime on κ))
    {y : Fin L → ℝ} {γ : Fin L → ℤ}
    (hFeas : IsFeasibleResidue lam κ γ)
    {τ : ℝ} (hτ : τ < lam)
    (hObj : integerProgramObjective L lam κ y γ ≤ τ) :
    IsConstrainedMinimizer L lam κ y γ ∧
      (∀ γ' : Fin L → ℤ, IsConstrainedMinimizer L lam κ y γ' → γ' = γ) ∧
      (∃! γ' : Fin L → ℤ, IsConstrainedMinimizer L lam κ y γ') := by
  have hMin : IsConstrainedMinimizer L lam κ y γ := by
    rw [isConstrainedMinimizer_iff]
    refine ⟨hFeas, fun γ' hFeas' ↦ ?_⟩
    by_cases hle : integerProgramObjective L lam κ y γ' ≤ integerProgramObjective L lam κ y γ
    · rw [residue_eq_of_objective_le hlam hκ hcop hFeas hFeas' hτ hObj (hle.trans hObj)]
    · exact le_of_not_ge hle
  have hUniq : ∀ γ' : Fin L → ℤ, IsConstrainedMinimizer L lam κ y γ' → γ' = γ := by
    intro γ' hMin'
    rw [isConstrainedMinimizer_iff] at hMin'
    exact residue_eq_of_objective_le hlam hκ hcop hFeas hMin'.1 hτ hObj
      ((hMin'.2 γ hFeas).trans hObj)
  exact ⟨hMin, hUniq, ⟨γ, hMin, hUniq⟩⟩

private lemma graphSmoothnessBound_lt_lam {N L : ℕ} {lam Ω gNorm : ℝ}
    (hΩ : 0 ≤ Ω) (hgNorm : 0 ≤ gNorm)
    (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hSpread : maxOffsetSpread offset * Ω * gNorm < lam) :
    graphSmoothnessBound Ω gNorm offset n < lam := by
  rw [graphSmoothnessBound_def]
  have hle : offsetSpread offset n ≤ maxOffsetSpread offset := by
    rw [maxOffsetSpread_def]
    exact (le_abs_self _).trans (abs_apply_le_finLinftyNorm (offsetSpread offset) n)
  have hprod : Ω * offsetSpread offset n * gNorm ≤ maxOffsetSpread offset * Ω * gNorm := by
    have h1 : offsetSpread offset n * Ω ≤ maxOffsetSpread offset * Ω :=
      mul_le_mul_of_nonneg_right hle hΩ
    have h2 : offsetSpread offset n * Ω * gNorm ≤ maxOffsetSpread offset * Ω * gNorm :=
      mul_le_mul_of_nonneg_right h1 hgNorm
    linarith
  exact lt_of_le_of_lt hprod hSpread

/-- Main recovery guarantee (Theorem 1): under sufficient graph smoothness and dynamic range,
the ground-truth residue vector $\boldsymbol{\gamma}_n$ is the unique constrained minimizer of
the integer program at every frame $n$. -/
theorem unique_constrained_minimizer_of_smooth {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    {lam Ω gNorm : ℝ} (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (hcop : Pairwise (Nat.Coprime on κ)) (hΩ : 0 ≤ Ω) (hgNorm : 0 ≤ gNorm)
    (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hSample : ∀ l : Fin L, |channelSample g T offset n l| ≤ gNorm)
    (hSmooth : finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      channelSample g T offset n) ≤ graphSmoothnessBound Ω gNorm offset n)
    (hSpread : maxOffsetSpread offset * Ω * gNorm < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ) :
    IsConstrainedMinimizer L lam κ (foldedMeasurement g T lam κ offset n)
      (groundTruthResidue g T lam κ offset n) ∧
    (∀ γ' : Fin L → ℤ,
      IsConstrainedMinimizer L lam κ (foldedMeasurement g T lam κ offset n) γ' →
        γ' = groundTruthResidue g T lam κ offset n) ∧
    (∃! γ' : Fin L → ℤ,
      IsConstrainedMinimizer L lam κ (foldedMeasurement g T lam κ offset n) γ') := by
  have hFeas := groundTruthResidue_isFeasible g T hlam hκ offset n hDR hSample
  have hτ : graphSmoothnessBound Ω gNorm offset n < lam :=
    graphSmoothnessBound_lt_lam hΩ hgNorm offset n hSpread
  have hObj : integerProgramObjective L lam κ (foldedMeasurement g T lam κ offset n)
      (groundTruthResidue g T lam κ offset n) ≤ graphSmoothnessBound Ω gNorm offset n := by
    rw [integerProgramObjective_def]
    have heq : (fun l : Fin L ↦ foldedMeasurement g T lam κ offset n l +
        2 * channelThreshold lam κ l * (groundTruthResidue g T lam κ offset n l : ℝ)) =
        channelSample g T offset n := by
      ext l
      rw [channelSample_eq_reconstructSample g T hlam hκ offset n l, reconstructSample_def]
    rw [heq]
    exact hSmooth
  exact constrainedMinimizer_summary_of_objective_le hlam hκ hcop hFeas hτ hObj

/-- Exact sample reconstruction (Theorem 1): any constrained minimizer
$\widetilde{\boldsymbol{\gamma}}_n$ recovers every unfolded channel sample
$g_l^n = y_l^n + 2\lambda_l \widetilde{\gamma}_l^n$. -/
theorem exact_sample_reconstruction_of_smooth {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    {lam Ω gNorm : ℝ} (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (hcop : Pairwise (Nat.Coprime on κ)) (hΩ : 0 ≤ Ω) (hgNorm : 0 ≤ gNorm)
    (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hSample : ∀ l : Fin L, |channelSample g T offset n l| ≤ gNorm)
    (hSmooth : finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      channelSample g T offset n) ≤ graphSmoothnessBound Ω gNorm offset n)
    (hSpread : maxOffsetSpread offset * Ω * gNorm < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ)
    (γ' : Fin L → ℤ)
    (hMin : IsConstrainedMinimizer L lam κ (foldedMeasurement g T lam κ offset n) γ')
    (l : Fin L) :
    reconstructSample lam κ (foldedMeasurement g T lam κ offset n) γ' l =
      channelSample g T offset n l := by
  obtain ⟨_, hUniq, _⟩ := unique_constrained_minimizer_of_smooth g T hlam hκ hcop hΩ hgNorm
    offset n hSample hSmooth hSpread hDR
  rw [hUniq γ' hMin, ← channelSample_eq_reconstructSample g T hlam hκ offset n l]

/-! ### 4. Remarks R1, R3, and R4 -/

/-- Remark R1: appending an additional channel with modulus $\kappa_{\mathrm{new}} \ge 2$ strictly
expands the dynamic-range threshold $\lambda_{\mathrm{lcm}} - \max_l \lambda_l$. -/
theorem dynamic_range_strictMono_append {L : ℕ} (hL : 0 < L) {lam : ℝ} (hlam : 0 < lam)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 2 ≤ κ l) {κ_new : ℕ} (hnew : 2 ≤ κ_new) :
    lcmThreshold lam κ - maxThreshold lam κ <
      lcmThreshold lam (Fin.snoc κ κ_new) - maxThreshold lam (Fin.snoc κ κ_new) := by
  rw [lcmThreshold_def, lcmThreshold_def, maxThreshold_def, maxThreshold_def]
  let l₀ : Fin L := ⟨0, hL⟩
  let P : ℝ := ∏ l : Fin L, (κ l : ℝ)
  let M : ℝ := sSup (Set.range (channelThreshold lam κ))
  let M' : ℝ := sSup (Set.range (channelThreshold lam (Fin.snoc κ κ_new)))
  have hκ_ge2 : ∀ l : Fin L, (2 : ℝ) ≤ (κ l : ℝ) := fun l ↦ Nat.ofNat_le_cast.mpr (hκ l)
  have hnew_ge2 : (2 : ℝ) ≤ (κ_new : ℝ) := Nat.ofNat_le_cast.mpr hnew
  have hP_ge2 : 2 ≤ P := by
    have hnat : κ l₀ ≤ ∏ l : Fin L, κ l :=
      Finset.single_le_prod (fun l _ ↦ Nat.le_of_lt (hκ l)) (Finset.mem_univ l₀)
    have hcast : (κ l₀ : ℝ) ≤ ∏ l : Fin L, (κ l : ℝ) := by exact_mod_cast hnat
    exact (hκ_ge2 l₀).trans hcast
  have hM_ge : 2 * lam ≤ M := by
    have hle : channelThreshold lam κ l₀ ≤ M :=
      le_csSup (Set.finite_range _).bddAbove ⟨l₀, rfl⟩
    rw [channelThreshold_def] at hle
    nlinarith [hκ_ge2 l₀]
  have hprod_snoc :
      (∏ j : Fin (L + 1), ((Fin.snoc κ κ_new : Fin (L + 1) → ℕ) j : ℝ)) = P * (κ_new : ℝ) := by
    rw [Fin.prod_univ_castSucc
      (fun j : Fin (L + 1) ↦ ((Fin.snoc κ κ_new : Fin (L + 1) → ℕ) j : ℝ))]
    simp [P]
  have hM'_le : M' ≤ max M (lam * (κ_new : ℝ)) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j, rfl⟩
    refine Fin.lastCases ?_ ?_ j
    · simp only [channelThreshold_def, Fin.snoc_last]
      exact le_max_right _ _
    · intro l
      have hch : channelThreshold lam (Fin.snoc κ κ_new) (Fin.castSucc l) =
          channelThreshold lam κ l := by
        simp [channelThreshold_def]
      rw [hch]
      exact (le_csSup (Set.finite_range _).bddAbove ⟨l, rfl⟩).trans (le_max_left _ _)
  rw [hprod_snoc]
  change lam * P - M < lam * (P * (κ_new : ℝ)) - M'
  rcases le_total M (lam * (κ_new : ℝ)) with hle | hle
  · have hmax : max M (lam * (κ_new : ℝ)) = lam * (κ_new : ℝ) := max_eq_right hle
    have h1 : 1 ≤ (P - 1) * ((κ_new : ℝ) - 1) := by nlinarith
    nlinarith
  · have hmax : max M (lam * (κ_new : ℝ)) = M := max_eq_left hle
    have hlamP : 0 < lam * P := mul_pos hlam (by linarith)
    nlinarith

/-- Remark R3 (smoothness bound under quantization): if measurements are corrupted by bounded
quantization noise $q_l$, the graph objective at the ground-truth residue vector increases by at
most $\max_{l_1, l_2}(|q_{l_1}| + |q_{l_2}|)$. -/
theorem quantized_graph_smoothness_bound {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    {lam Ω gNorm : ℝ} (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (q : Fin L → ℝ)
    (hSmooth : finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      channelSample g T offset n) ≤ graphSmoothnessBound Ω gNorm offset n) :
    finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      fun l ↦ (foldedMeasurement g T lam κ offset n l + q l) +
        2 * channelThreshold lam κ l *
          (groundTruthResidue g T lam κ offset n l : ℝ)) ≤
      graphSmoothnessBound Ω gNorm offset n +
        finLinftyNorm (fun p : Fin L × Fin L ↦ |q p.1| + |q p.2|) := by
  have hnonneg : 0 ≤ graphSmoothnessBound Ω gNorm offset n +
      finLinftyNorm (fun p : Fin L × Fin L ↦ |q p.1| + |q p.2|) :=
    add_nonneg ((finLinftyNorm_nonneg _).trans hSmooth) (finLinftyNorm_nonneg _)
  rw [finLinftyNorm_le_iff _ hnonneg]
  intro e
  have hvec : ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      fun l ↦ (foldedMeasurement g T lam κ offset n l + q l) +
        2 * channelThreshold lam κ l *
          (groundTruthResidue g T lam κ offset n l : ℝ)) e =
      ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ channelSample g T offset n) e +
        (q e.1.1 - q e.1.2) := by
    simp only [completeGraphIncidence_map_mulVec_apply]
    rw [channelSample_eq_reconstructSample g T hlam hκ offset n e.1.1,
      channelSample_eq_reconstructSample g T hlam hκ offset n e.1.2]
    simp only [reconstructSample_def]
    ring
  rw [hvec]
  have h1 : |((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      channelSample g T offset n) e| ≤ graphSmoothnessBound Ω gNorm offset n :=
    (abs_apply_le_finLinftyNorm _ e).trans hSmooth
  have h2 : |q e.1.1 - q e.1.2| ≤
      finLinftyNorm (fun p : Fin L × Fin L ↦ |q p.1| + |q p.2|) := by
    have htri : |q e.1.1 - q e.1.2| ≤ |(|q e.1.1| + |q e.1.2|)| := by
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (q e.1.1)) (abs_nonneg (q e.1.2)))]
      exact abs_sub (q e.1.1) (q e.1.2)
    exact htri.trans (abs_apply_le_finLinftyNorm
      (fun p : Fin L × Fin L ↦ |q p.1| + |q p.2|) (e.1.1, e.1.2))
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Remark R3 (uniqueness under quantization): when the quantized graph smoothness bound remains
strictly below $\lambda$ and the dynamic-range condition holds, the ground-truth residue vector
remains the unique constrained minimizer for the quantized measurements. -/
theorem quantized_unique_minimizer {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    {lam Ω gNorm : ℝ} (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (hcop : Pairwise (Nat.Coprime on κ))
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (q : Fin L → ℝ)
    (hSample : ∀ l : Fin L, |channelSample g T offset n l| ≤ gNorm)
    (hSmooth : finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      channelSample g T offset n) ≤ graphSmoothnessBound Ω gNorm offset n)
    (hSmoothQ : graphSmoothnessBound Ω gNorm offset n +
      finLinftyNorm (fun p : Fin L × Fin L ↦ |q p.1| + |q p.2|) < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ) :
    let y_q : Fin L → ℝ := fun l ↦ foldedMeasurement g T lam κ offset n l + q l
    IsConstrainedMinimizer L lam κ y_q (groundTruthResidue g T lam κ offset n) ∧
    (∀ γ' : Fin L → ℤ,
      IsConstrainedMinimizer L lam κ y_q γ' →
        γ' = groundTruthResidue g T lam κ offset n) ∧
    (∃! γ' : Fin L → ℤ,
      IsConstrainedMinimizer L lam κ y_q γ') := by
  dsimp only
  have hFeas := groundTruthResidue_isFeasible g T hlam hκ offset n hDR hSample
  have hObj : integerProgramObjective L lam κ
      (fun l ↦ foldedMeasurement g T lam κ offset n l + q l)
      (groundTruthResidue g T lam κ offset n) ≤
      graphSmoothnessBound Ω gNorm offset n +
        finLinftyNorm (fun p : Fin L × Fin L ↦ |q p.1| + |q p.2|) := by
    rw [integerProgramObjective_def]
    exact quantized_graph_smoothness_bound g T hlam hκ offset n q hSmooth
  exact constrainedMinimizer_summary_of_objective_le hlam hκ hcop hFeas hSmoothQ hObj

/-- Remark R4 (pairwise look-up table congruence): when the graph smoothness bound is strictly
below $\lambda$, every pair of channels $(l_1, l_2)$ satisfies
$\kappa_{l_1}\gamma_{l_1}^n - \kappa_{l_2}\gamma_{l_2}^n =
\lfloor (y_{l_2}^n - y_{l_1}^n)/(2\lambda) + 1/2 \rfloor$. -/
theorem pairwise_lookup_congruence {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    {lam Ω gNorm : ℝ} (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hSmooth : finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
      channelSample g T offset n) ≤ graphSmoothnessBound Ω gNorm offset n)
    (hBound : graphSmoothnessBound Ω gNorm offset n < lam)
    (l₁ l₂ : Fin L) :
    (κ l₁ : ℤ) * groundTruthResidue g T lam κ offset n l₁ -
      (κ l₂ : ℤ) * groundTruthResidue g T lam κ offset n l₂ =
      foldIndex lam (foldedMeasurement g T lam κ offset n l₂ -
        foldedMeasurement g T lam κ offset n l₁) := by
  have hnonneg : 0 ≤ graphSmoothnessBound Ω gNorm offset n :=
    (finLinftyNorm_nonneg _).trans hSmooth
  have hdiff : |channelSample g T offset n l₂ - channelSample g T offset n l₁| < lam := by
    have hle := (finLinftyNorm_completeGraphIncidence_mulVec_le_iff L
      (channelSample g T offset n) hnonneg).mp hSmooth l₂ l₁
    exact lt_of_le_of_lt hle hBound
  have hmem : channelSample g T offset n l₂ - channelSample g T offset n l₁ ∈
      Set.Ico (-lam) lam := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hdiff
    exact ⟨hlo.le, hhi⟩
  have hy : foldedMeasurement g T lam κ offset n l₂ -
      foldedMeasurement g T lam κ offset n l₁ =
      (channelSample g T offset n l₂ - channelSample g T offset n l₁) +
        2 * lam * (((κ l₁ : ℤ) * groundTruthResidue g T lam κ offset n l₁ -
          (κ l₂ : ℤ) * groundTruthResidue g T lam κ offset n l₂ : ℤ) : ℝ) := by
    have h1 := channelSample_eq_reconstructSample g T hlam hκ offset n l₁
    have h2 := channelSample_eq_reconstructSample g T hlam hκ offset n l₂
    rw [reconstructSample_def, channelThreshold_def] at h1 h2
    push_cast
    linarith
  rw [hy, foldIndex_add_two_mul_int hlam.ne', foldIndex_eq_zero hlam hmem, zero_add]

end

end Papers.arxiv_2606_21012
