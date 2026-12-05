module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Papers.arxiv_2606_26065.Defs

/-!
# Power-Law Dyadic Summability and Paracontrolled Window

Formalizes the first half of Section 3.4 of `arXiv:2606.26065` ("Localized Centered
Second-Chaos Operators"): deterministic power-law dyadic summability of the Sobolev and Besov
majorants (`\label{prop:power-law}`, `\eqref{eq:power-envelope}`--`\eqref{eq:power-majorants}`),
the centered paracontrolled smoothing window (`\label{cor:lambda-window}`,
`\eqref{eq:lambda-window}`), and the nonemptiness criterion for the input regularity interval.

## Main declarations

* `Papers.arxiv_2606_26065.sobolevMajorant_le_besovMajorant`: unconditional `ℓ² ≤ ℓ¹` comparison
  between the Sobolev and Besov majorants.
* `Papers.arxiv_2606_26065.besovMajorant_lt_top_of_margin`,
  `Papers.arxiv_2606_26065.sobolevMajorant_lt_top_of_margin`,
  `Papers.arxiv_2606_26065.sobolevMajorant_add_besovMajorant_lt_top_of_margin`: finiteness of the
  deterministic majorants under explicit `ε`-margin inequalities.
* `Papers.arxiv_2606_26065.sobolevMajorant_add_besovMajorant_lt_top_of_eps`: existence of a
  positive threshold `ε₀ > 0` below which `𝔖_H^{(ε)}(β, σ) + 𝔖_B^{(ε)}(ζ, σ) < ∞`.
* `Papers.arxiv_2606_26065.sobolevMajorant_add_besovMajorant_lt_top`: power-law summability.
* `Papers.arxiv_2606_26065.sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window`,
  `Papers.arxiv_2606_26065.exists_eps_sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window`:
  centered paracontrolled window (`\label{cor:lambda-window}`, `\eqref{eq:lambda-window}`).
* `Papers.arxiv_2606_26065.nonempty_lambda_window_iff`: nonemptiness characterization of the
  `σ`-interval in the paracontrolled window.

## Source correspondence

Formalizes Section 3.4 (`\label{prop:power-law}`, `\eqref{eq:power-envelope}`,
`\eqref{eq:power-window-beta-zeta}`, `\eqref{eq:power-majorants}`,
`\eqref{eq:lambda-window}`, and the window nonemptiness criterion) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26065

open scoped ENNReal
open Set

/-! ### 1. Elementary `ℝ≥0∞`, Dyadic-Scale, and Geometric-Tail Estimates -/

private lemma lp2_rpow_half_le_tsum {ι : Type*} (f : ι → ℝ≥0∞) :
    (∑' i : ι, (f i) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ ∑' i : ι, f i := by
  classical
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, (f i) ^ (2 : ℕ) ≤ (∑ i ∈ s, f i) ^ (2 : ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hsq : f a ^ 2 + (∑ i ∈ s, f i) ^ 2 ≤ (f a + ∑ i ∈ s, f i) ^ 2 := by
          rw [add_sq]
          calc f a ^ 2 + (∑ i ∈ s, f i) ^ 2
              ≤ f a ^ 2 + (∑ i ∈ s, f i) ^ 2 + 2 * f a * ∑ i ∈ s, f i := le_self_add
            _ = f a ^ 2 + 2 * f a * ∑ i ∈ s, f i + (∑ i ∈ s, f i) ^ 2 := by ring
        exact (add_le_add_right ih _).trans hsq
  have hsum2 : ∑' i : ι, (f i) ^ (2 : ℝ) ≤ (∑' i : ι, f i) ^ (2 : ℝ) := by
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [h2, ENNReal.rpow_natCast]
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ (hfin s).trans ?_
    gcongr
    exact sum_le_tsum s
  calc (∑' i : ι, (f i) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
      ≤ ((∑' i : ι, f i) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hsum2 (by norm_num)
    _ = (∑' i : ι, f i) ^ ((2 : ℝ) * ((1 : ℝ) / 2)) := by rw [← ENNReal.rpow_mul]
    _ = ∑' i : ι, f i := by norm_num

private lemma dyadicScale_rpow_pos (j : ℕ) (α : ℝ) : 0 < (dyadicScale j) ^ α :=
  Real.rpow_pos_of_pos (dyadicScale_pos j) α

private lemma dyadicScale_rpow_nonneg (j : ℕ) (α : ℝ) : 0 ≤ (dyadicScale j) ^ α :=
  (dyadicScale_rpow_pos j α).le

private lemma dyadicScale_rpow_eq_two_rpow_pow (j : ℕ) (α : ℝ) :
    (dyadicScale j) ^ α = ((2 : ℝ) ^ α) ^ j := by
  rw [dyadicScale_apply, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
    mul_comm (j : ℝ) α, Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma nat_add_one_le_mul_dyadicScale_rpow {eps : ℝ} (heps : 0 < eps) (n : ℕ) :
    (n : ℝ) + 1 ≤ (1 + ((2 : ℝ) ^ eps - 1)⁻¹) * (dyadicScale n) ^ eps := by
  have hr : 1 < (2 : ℝ) ^ eps := Real.one_lt_rpow (by norm_num) heps
  set δ : ℝ := (2 : ℝ) ^ eps - 1
  have hδ : 0 < δ := sub_pos.mpr hr
  have hpow : 1 + (n : ℝ) * δ ≤ (dyadicScale n) ^ eps := by
    rw [dyadicScale_rpow_eq_two_rpow_pow, show (2 : ℝ) ^ eps = 1 + δ by simp [δ]]
    exact one_add_mul_le_pow (by linarith) n
  have hlin : (n : ℝ) + 1 ≤ (1 + δ⁻¹) * (1 + (n : ℝ) * δ) := by
    have hmul : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
    have hEq : (1 + δ⁻¹) * (1 + (n : ℝ) * δ) = (n : ℝ) + 1 + ((n : ℝ) * δ + δ⁻¹) := by
      calc (1 + δ⁻¹) * (1 + (n : ℝ) * δ)
          = 1 + (n : ℝ) * δ + δ⁻¹ + (n : ℝ) * (δ⁻¹ * δ) := by ring
        _ = (n : ℝ) + 1 + ((n : ℝ) * δ + δ⁻¹) := by rw [hmul]; ring
    have hnonneg : 0 ≤ (n : ℝ) * δ + δ⁻¹ := by positivity
    linarith
  exact hlin.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma tsum_ofReal_dyadicScale_rpow_eq (α : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal ((dyadicScale n) ^ α) = (1 - ENNReal.ofReal ((2 : ℝ) ^ α))⁻¹ := by
  have hr_nonneg : 0 ≤ (2 : ℝ) ^ α := (Real.rpow_pos_of_pos (by norm_num) α).le
  have hterm : (fun n : ℕ ↦ ENNReal.ofReal ((dyadicScale n) ^ α)) =
      fun n : ℕ ↦ (ENNReal.ofReal ((2 : ℝ) ^ α)) ^ n := by
    ext n; rw [dyadicScale_rpow_eq_two_rpow_pow, ENNReal.ofReal_pow hr_nonneg]
  rw [hterm, ENNReal.tsum_geometric]

private lemma tsum_ofReal_dyadicScale_rpow_lt_top {α : ℝ} (hα : α < 0) :
    ∑' n : ℕ, ENNReal.ofReal ((dyadicScale n) ^ α) < ⊤ := by
  rw [tsum_ofReal_dyadicScale_rpow_eq α, ENNReal.inv_lt_top]
  exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα))

private lemma tsum_ofReal_dyadicScale_tail_le {α : ℝ} (hα : α < 0) (m kOut : ℕ) :
    ∑' t : ℕ, ENNReal.ofReal ((dyadicScale (m - kOut + t)) ^ α) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-α * (kOut : ℝ))) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ α))⁻¹ * ENNReal.ofReal ((dyadicScale m) ^ α) := by
  have hm_le : m ≤ m - kOut + kOut := by omega
  have hexp_le : (m : ℝ) - (kOut : ℝ) ≤ ((m - kOut : ℕ) : ℝ) :=
    sub_le_iff_le_add.mpr (by exact_mod_cast hm_le)
  have hshift : (dyadicScale (m - kOut)) ^ α ≤
      (2 : ℝ) ^ (-α * (kOut : ℝ)) * (dyadicScale m) ^ α := by
    have hmul_le : α * ((m - kOut : ℕ) : ℝ) ≤ -α * (kOut : ℝ) + α * (m : ℝ) := by
      have : α * ((m - kOut : ℕ) : ℝ) ≤ α * ((m : ℝ) - (kOut : ℝ)) :=
        mul_le_mul_of_nonpos_left hexp_le hα.le
      linarith
    calc (dyadicScale (m - kOut)) ^ α
        = (2 : ℝ) ^ (α * ((m - kOut : ℕ) : ℝ)) := by
          rw [dyadicScale_apply, ← Real.rpow_natCast (2 : ℝ) (m - kOut),
            ← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (-α * (kOut : ℝ) + α * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul_le
      _ = (2 : ℝ) ^ (-α * (kOut : ℝ)) * (dyadicScale m) ^ α := by
          rw [Real.rpow_add (by norm_num), dyadicScale_apply,
            ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) α]
  have hpoint : ∀ t : ℕ, ENNReal.ofReal ((dyadicScale (m - kOut + t)) ^ α) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-α * (kOut : ℝ))) * ENNReal.ofReal ((dyadicScale m) ^ α) *
        ENNReal.ofReal ((dyadicScale t) ^ α) := by
    intro t
    have hreal : (dyadicScale (m - kOut + t)) ^ α ≤
        (2 : ℝ) ^ (-α * (kOut : ℝ)) * (dyadicScale m) ^ α * (dyadicScale t) ^ α := by
      rw [dyadicScale_apply (m - kOut + t), pow_add,
        Real.mul_rpow (by positivity) (by positivity),
        ← dyadicScale_apply (m - kOut), ← dyadicScale_apply t]
      exact mul_le_mul_of_nonneg_right hshift (dyadicScale_rpow_nonneg t α)
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (dyadicScale_rpow_nonneg m α)),
      ENNReal.ofReal_mul (by positivity)]
  calc ∑' t : ℕ, ENNReal.ofReal ((dyadicScale (m - kOut + t)) ^ α)
      ≤ ∑' t : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-α * (kOut : ℝ))) *
          ENNReal.ofReal ((dyadicScale m) ^ α)) * ENNReal.ofReal ((dyadicScale t) ^ α) :=
        tsum_le_tsum hpoint
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-α * (kOut : ℝ))) * ENNReal.ofReal ((dyadicScale m) ^ α) *
          ∑' t : ℕ, ENNReal.ofReal ((dyadicScale t) ^ α) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-α * (kOut : ℝ))) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ α))⁻¹ * ENNReal.ofReal ((dyadicScale m) ^ α) := by
        rw [tsum_ofReal_dyadicScale_rpow_eq α]; ring

private lemma finset_sum_dyadicScale_rpow_le_of_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∑ jQ ∈ Finset.range (n + 1), (dyadicScale jQ) ^ δ ≤
      ((2 : ℝ) ^ δ / ((2 : ℝ) ^ δ - 1)) * (dyadicScale n) ^ δ := by
  have hr : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hsum : ∑ jQ ∈ Finset.range (n + 1), (dyadicScale jQ) ^ δ =
      (((2 : ℝ) ^ δ) ^ (n + 1) - 1) / ((2 : ℝ) ^ δ - 1) := by
    simp_rw [dyadicScale_rpow_eq_two_rpow_pow]
    exact geom_sum_eq (ne_of_gt hr) (n + 1)
  rw [hsum, dyadicScale_rpow_eq_two_rpow_pow]
  have hdiv := div_le_div_of_nonneg_right
    (sub_le_self (((2 : ℝ) ^ δ) ^ (n + 1)) zero_le_one) (sub_pos.mpr hr).le
  refine hdiv.trans_eq ?_
  rw [pow_succ']
  ring

private lemma finset_sum_dyadicScale_rpow_le_of_nonpos {δ eps : ℝ} (hδ : δ ≤ 0) (heps : 0 < eps)
    (n : ℕ) :
    ∑ jQ ∈ Finset.range (n + 1), (dyadicScale jQ) ^ δ ≤
      (1 + ((2 : ℝ) ^ eps - 1)⁻¹) * (dyadicScale n) ^ eps := by
  have hle_one : ∑ jQ ∈ Finset.range (n + 1), (dyadicScale jQ) ^ δ ≤ (n : ℝ) + 1 := by
    calc ∑ jQ ∈ Finset.range (n + 1), (dyadicScale jQ) ^ δ
        ≤ ∑ _jQ ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun jQ _ ↦
            Real.rpow_le_one_of_one_le_of_nonpos (one_le_dyadicScale jQ) hδ
      _ = (n : ℝ) + 1 := by simp [Nat.cast_add]
  exact hle_one.trans (nat_add_one_le_mul_dyadicScale_rpow heps n)

/-! ### 2. Majorant Comparison and Admissible-Triad Reindexing -/

/-- The Sobolev majorant `𝔖_H^{(ε)}(β, σ)` is dominated by the corresponding Besov majorant
`𝔖_B^{(ε)}(β, σ)` via `ℓ² ≤ ℓ¹` over output dyadic shells. -/
theorem sobolevMajorant_le_besovMajorant (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps β σ : ℝ) :
    sobolevMajorant d adm gEnv eps β σ ≤ besovMajorant d adm gEnv eps β σ := by
  rw [sobolevMajorant_def, besovMajorant_def]
  exact lp2_rpow_half_le_tsum _

private lemma admissibleTriad_jQ_lt_jN {adm : DyadicAdmissibility} {jN jQ jM : ℕ}
    (h : IsAdmissibleTriad adm jN jQ jM) : jQ < jN := by
  rw [isAdmissibleTriad_iff] at h
  exact dyadicScale_strictMono.lt_iff_lt.mp
    (lt_of_le_of_lt h.1 (mul_lt_of_lt_one_left (dyadicScale_pos jN) adm.hcAp_lt_one))

private lemma exists_kOut_cOut_le (adm : DyadicAdmissibility) :
    ∃ kOut : ℕ, adm.cOut ≤ (2 : ℝ) ^ kOut := by
  obtain ⟨kOut, hkOut⟩ := pow_unbounded_of_one_lt adm.cOut (by norm_num : (1 : ℝ) < 2)
  exact ⟨kOut, hkOut.le⟩

private lemma admissibleTriad_jM_sub_le_jN {adm : DyadicAdmissibility} {kOut jN jQ jM : ℕ}
    (hkOut : adm.cOut ≤ (2 : ℝ) ^ kOut) (h : IsAdmissibleTriad adm jN jQ jM) :
    jM - kOut ≤ jN := by
  rw [isAdmissibleTriad_iff] at h
  have hle : dyadicScale jM ≤ dyadicScale (kOut + jN) := by
    calc dyadicScale jM ≤ adm.cOut * dyadicScale jN := h.2
      _ ≤ (2 : ℝ) ^ kOut * dyadicScale jN :=
          mul_le_mul_of_nonneg_right hkOut (dyadicScale_pos jN).le
      _ = dyadicScale (kOut + jN) := by rw [dyadicScale_apply, dyadicScale_apply, pow_add]
  have hnat : jM ≤ kOut + jN := dyadicScale_strictMono.le_iff_le.mp hle
  omega

private lemma tsum_admissibleTriad_le_tsum_range {adm : DyadicAdmissibility} {kOut jM : ℕ}
    (hkOut : adm.cOut ≤ (2 : ℝ) ^ kOut) (F : ℕ → ℕ → ℝ≥0∞) :
    ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM}, F p.1.1 p.1.2 ≤
      ∑' t : ℕ, ∑ jQ ∈ Finset.range (jM - kOut + t + 1), F (jM - kOut + t) jQ := by
  let φ : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM} → ℕ × ℕ :=
    fun p ↦ (p.1.1 - (jM - kOut), p.1.2)
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hp_ge := admissibleTriad_jM_sub_le_jN hkOut p.2
    have hq_ge := admissibleTriad_jM_sub_le_jN hkOut q.2
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hpq
    dsimp [φ] at h1 h2
    exact Subtype.ext (Prod.ext (by omega) h2)
  let G : ℕ × ℕ → ℝ≥0∞ :=
    fun x ↦ if x.2 ≤ jM - kOut + x.1 then F (jM - kOut + x.1) x.2 else 0
  have hmatch : ∀ p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
      F p.1.1 p.1.2 = G (φ p) := by
    intro p
    have hp_ge := admissibleTriad_jM_sub_le_jN hkOut p.2
    have hp_lt := admissibleTriad_jQ_lt_jN p.2
    have hadd : jM - kOut + (p.1.1 - (jM - kOut)) = p.1.1 := by omega
    simp only [φ, G, hadd]
    exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hp_lt.le)).symm
  calc ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM}, F p.1.1 p.1.2
      = ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM}, G (φ p) := tsum_congr hmatch
    _ ≤ ∑' x : ℕ × ℕ, G x := tsum_comp_le_tsum_of_injective hφ_inj G
    _ = ∑' t : ℕ, ∑' jQ : ℕ, G (t, jQ) := tsum_prod'
    _ = ∑' t : ℕ, ∑ jQ ∈ Finset.range (jM - kOut + t + 1), F (jM - kOut + t) jQ := by
          refine tsum_congr fun t ↦ ?_
          rw [tsum_eq_sum (s := Finset.range (jM - kOut + t + 1))]
          · refine Finset.sum_congr rfl fun jQ hjQ ↦ ?_
            simp [G, Nat.lt_succ_iff.mp (Finset.mem_range.mp hjQ)]
          · intro jQ hjQ
            have hnot : ¬ jQ ≤ jM - kOut + t :=
              fun hle ↦ hjQ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
            simp [G, hnot]

private lemma ofReal_blockProfile_mul_le {d : ℕ} {gEnv : ℕ → ℝ} {C_G Γ eps σ : ℝ}
    (hCG : 0 ≤ C_G) (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ)) (jN jQ jM : ℕ) :
    ENNReal.ofReal (blockProfile d gEnv eps jN jQ jM * (dyadicScale jQ) ^ (-σ)) ≤
      ENNReal.ofReal C_G *
        (ENNReal.ofReal ((dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) *
            ENNReal.ofReal ((dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps)) *
            ENNReal.ofReal ((dyadicScale jQ) ^ (-σ)) +
          ENNReal.ofReal ((dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps)) *
            ENNReal.ofReal ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ))) := by
  rw [blockProfile_apply]
  have hN := dyadicScale_pos jN
  have hQ := dyadicScale_pos jQ
  have hN_exp : (dyadicScale jN) ^ (-Γ) * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) =
      (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  have hQ_exp : (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) * (dyadicScale jQ) ^ (-σ) =
      (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ) := by
    rw [← Real.rpow_add hQ]; congr 1
  have hfactor : 0 ≤ (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
      ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) *
      (dyadicScale jQ) ^ (-σ) := by
    have hM := dyadicScale_rpow_nonneg jM ((d : ℝ) / 2 + eps)
    have hN' := dyadicScale_rpow_nonneg jN ((d : ℝ) / 2 + eps)
    have hQ1 := dyadicScale_rpow_nonneg jQ ((d : ℝ) / 2 + eps)
    have hQ2 := dyadicScale_rpow_nonneg jQ (-σ)
    positivity
  have hreal :
      gEnv jN * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) *
          (dyadicScale jQ) ^ (-σ) ≤
        C_G *
          ((dyadicScale jM) ^ ((d : ℝ) / 2 + eps) *
              (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps) * (dyadicScale jQ) ^ (-σ) +
            (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps) *
              (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ)) := by
    calc gEnv jN * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) +
              (dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) * (dyadicScale jQ) ^ (-σ)
        = gEnv jN * ((dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) +
              (dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) * (dyadicScale jQ) ^ (-σ)) := by ring
      _ ≤ (C_G * (dyadicScale jN) ^ (-Γ)) * ((dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) +
              (dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) * (dyadicScale jQ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_right (hg jN) hfactor
      _ = C_G *
            ((dyadicScale jM) ^ ((d : ℝ) / 2 + eps) *
                ((dyadicScale jN) ^ (-Γ) * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps)) *
                (dyadicScale jQ) ^ (-σ) +
              ((dyadicScale jN) ^ (-Γ) * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps)) *
                ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) * (dyadicScale jQ) ^ (-σ))) := by ring
      _ = _ := by rw [hN_exp, hQ_exp]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul hCG]
  gcongr
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · rw [ENNReal.ofReal_mul (mul_nonneg (dyadicScale_rpow_nonneg jM _)
      (dyadicScale_rpow_nonneg jN _)), ENNReal.ofReal_mul (dyadicScale_rpow_nonneg jM _)]
  · rw [ENNReal.ofReal_mul (dyadicScale_rpow_nonneg jN _)]

/-! ### 3. Branch Estimates and Explicit Margin Summability -/

private lemma tsum_outer_tail_lt_top (kOut : ℕ) (ζ θ α : ℝ) (C₁ : ℝ≥0∞) (hC₁ : C₁ < ⊤)
    (hα : α < 0) (hM_exp : ζ + θ + α < 0) (inner : ℕ → ℕ → ℝ≥0∞)
    (hbound : ∀ jM t : ℕ,
      inner jM t ≤
        C₁ * ENNReal.ofReal ((dyadicScale jM) ^ θ) *
          ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ α)) :
    ∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ ζ) * ∑' t : ℕ, inner jM t < ⊤ := by
  let Ctail : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ (-α * (kOut : ℝ))) * (1 - ENNReal.ofReal ((2 : ℝ) ^ α))⁻¹
  have hCtail : Ctail < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα))))
  have hterm_le : ∀ jM : ℕ,
      ENNReal.ofReal ((dyadicScale jM) ^ ζ) * ∑' t : ℕ, inner jM t ≤
        (C₁ * Ctail) * ENNReal.ofReal ((dyadicScale jM) ^ (ζ + θ + α)) := by
    intro jM
    have htsum_t :
        ∑' t : ℕ, inner jM t ≤
          (C₁ * Ctail) *
            (ENNReal.ofReal ((dyadicScale jM) ^ θ) * ENNReal.ofReal ((dyadicScale jM) ^ α)) := by
      calc ∑' t : ℕ, inner jM t
          ≤ ∑' t : ℕ, (C₁ * ENNReal.ofReal ((dyadicScale jM) ^ θ)) *
              ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ α) :=
            tsum_le_tsum fun t ↦ hbound jM t
        _ = (C₁ * ENNReal.ofReal ((dyadicScale jM) ^ θ)) *
              ∑' t : ℕ, ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ α) :=
            ENNReal.tsum_mul_left
        _ ≤ (C₁ * ENNReal.ofReal ((dyadicScale jM) ^ θ)) *
              (Ctail * ENNReal.ofReal ((dyadicScale jM) ^ α)) := by
            gcongr; exact tsum_ofReal_dyadicScale_tail_le hα jM kOut
        _ = _ := by ring
    have hexp :
        ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
            (ENNReal.ofReal ((dyadicScale jM) ^ θ) * ENNReal.ofReal ((dyadicScale jM) ^ α)) =
          ENNReal.ofReal ((dyadicScale jM) ^ (ζ + θ + α)) := by
      rw [← ENNReal.ofReal_mul (dyadicScale_rpow_nonneg jM _),
        ← ENNReal.ofReal_mul (dyadicScale_rpow_nonneg jM _),
        ← Real.rpow_add (dyadicScale_pos jM), ← Real.rpow_add (dyadicScale_pos jM), add_assoc]
    calc ENNReal.ofReal ((dyadicScale jM) ^ ζ) * ∑' t : ℕ, inner jM t
        ≤ ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
            ((C₁ * Ctail) *
              (ENNReal.ofReal ((dyadicScale jM) ^ θ) * ENNReal.ofReal ((dyadicScale jM) ^ α))) := by
          gcongr
      _ = (C₁ * Ctail) * ENNReal.ofReal ((dyadicScale jM) ^ (ζ + θ + α)) := by
          rw [← hexp]; ring
  calc ∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ ζ) * ∑' t : ℕ, inner jM t
      ≤ ∑' jM : ℕ, (C₁ * Ctail) * ENNReal.ofReal ((dyadicScale jM) ^ (ζ + θ + α)) :=
        tsum_le_tsum hterm_le
    _ = (C₁ * Ctail) * ∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ (ζ + θ + α)) :=
        ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₁ hCtail)
        (tsum_ofReal_dyadicScale_rpow_lt_top hM_exp)

private lemma mBranchSum_lt_top (d kOut : ℕ) (Γ ζ σ eps : ℝ)
    (hσ : 0 < σ) (hα₁ : (d : ℝ) / 2 - Γ + eps < 0)
    (hM_exp : ζ + (d : ℝ) - Γ + 2 * eps < 0) :
    ∑' jM : ℕ,
      ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
        ∑' t : ℕ, ∑ jQ ∈ Finset.range (jM - kOut + t + 1),
          ENNReal.ofReal ((dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) *
            ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ ((d : ℝ) / 2 - Γ + eps)) *
            ENNReal.ofReal ((dyadicScale jQ) ^ (-σ)) < ⊤ := by
  let Cσ : ℝ≥0∞ := ∑' jQ : ℕ, ENNReal.ofReal ((dyadicScale jQ) ^ (-σ))
  have hCσ : Cσ < ⊤ := tsum_ofReal_dyadicScale_rpow_lt_top (neg_lt_zero.mpr hσ)
  refine tsum_outer_tail_lt_top kOut ζ ((d : ℝ) / 2 + eps) ((d : ℝ) / 2 - Γ + eps)
    Cσ hCσ hα₁ (by linarith) _ fun jM t ↦ ?_
  rw [← Finset.mul_sum]
  calc (ENNReal.ofReal ((dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) *
          ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ ((d : ℝ) / 2 - Γ + eps))) *
          ∑ jQ ∈ Finset.range (jM - kOut + t + 1), ENNReal.ofReal ((dyadicScale jQ) ^ (-σ))
      ≤ (ENNReal.ofReal ((dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) *
          ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ ((d : ℝ) / 2 - Γ + eps))) * Cσ := by
        gcongr; exact sum_le_tsum _
    _ = _ := by ring

private lemma qBranchSum_lt_top (d kOut : ℕ) (Γ ζ σ eps : ℝ)
    (hσ : 0 < σ) (heps : 0 < eps)
    (hα₂ : (d : ℝ) - Γ - σ + 2 * eps < 0)
    (hα₃ : (d : ℝ) / 2 - Γ + 2 * eps < 0)
    (hM_exp : ζ + (d : ℝ) - Γ + 2 * eps < 0) :
    ∑' jM : ℕ,
      ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
        ∑' t : ℕ, ∑ jQ ∈ Finset.range (jM - kOut + t + 1),
          ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ ((d : ℝ) / 2 - Γ + eps)) *
            ENNReal.ofReal ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ)) < ⊤ := by
  have q_reduce : ∀ {Cq α : ℝ}, 0 ≤ Cq →
      (∀ jN : ℕ, (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps) *
          ∑ jQ ∈ Finset.range (jN + 1), (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ) ≤
        Cq * (dyadicScale jN) ^ α) →
      ∀ jM t : ℕ,
        ∑ jQ ∈ Finset.range (jM - kOut + t + 1),
            ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ ((d : ℝ) / 2 - Γ + eps)) *
              ENNReal.ofReal ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ)) ≤
          ENNReal.ofReal Cq * ENNReal.ofReal ((dyadicScale jM) ^ (0 : ℝ)) *
            ENNReal.ofReal ((dyadicScale (jM - kOut + t)) ^ α) := by
    intro Cq α hCq hle jM t
    rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one, ← Finset.mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg fun jQ _ ↦ dyadicScale_rpow_nonneg jQ _,
      ← ENNReal.ofReal_mul (dyadicScale_rpow_nonneg (jM - kOut + t) _), ← ENNReal.ofReal_mul hCq]
    exact ENNReal.ofReal_le_ofReal (hle (jM - kOut + t))
  by_cases hδ : 0 < (d : ℝ) / 2 + eps - σ
  · have hr : 1 < (2 : ℝ) ^ ((d : ℝ) / 2 + eps - σ) := Real.one_lt_rpow (by norm_num) hδ
    let Cq : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 + eps - σ) / ((2 : ℝ) ^ ((d : ℝ) / 2 + eps - σ) - 1)
    have hCq : 0 ≤ Cq := div_nonneg (by positivity) (sub_pos.mpr hr).le
    refine tsum_outer_tail_lt_top kOut ζ 0 ((d : ℝ) - Γ - σ + 2 * eps)
      (ENNReal.ofReal Cq) ENNReal.ofReal_lt_top hα₂ (by linarith) _ (q_reduce hCq fun jN ↦ ?_)
    calc (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps) *
            ∑ jQ ∈ Finset.range (jN + 1), (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ)
        ≤ (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps) *
            (Cq * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps - σ)) :=
          mul_le_mul_of_nonneg_left (finset_sum_dyadicScale_rpow_le_of_pos hδ jN)
            (dyadicScale_rpow_nonneg jN _)
      _ = Cq * (dyadicScale jN) ^ ((d : ℝ) - Γ - σ + 2 * eps) := by
          rw [mul_left_comm, ← Real.rpow_add (dyadicScale_pos jN)]; congr 2; ring
  · have hδ_le : (d : ℝ) / 2 + eps - σ ≤ 0 := le_of_not_gt hδ
    have hr : 1 < (2 : ℝ) ^ eps := Real.one_lt_rpow (by norm_num) heps
    let Cq : ℝ := 1 + ((2 : ℝ) ^ eps - 1)⁻¹
    have hCq : 0 ≤ Cq := by have : 0 < (2 : ℝ) ^ eps - 1 := sub_pos.mpr hr; positivity
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    refine tsum_outer_tail_lt_top kOut ζ 0 ((d : ℝ) / 2 - Γ + 2 * eps)
      (ENNReal.ofReal Cq) ENNReal.ofReal_lt_top hα₃ (by linarith) _ (q_reduce hCq fun jN ↦ ?_)
    calc (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps) *
            ∑ jQ ∈ Finset.range (jN + 1), (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ)
        ≤ (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps) * (Cq * (dyadicScale jN) ^ eps) :=
          mul_le_mul_of_nonneg_left (finset_sum_dyadicScale_rpow_le_of_nonpos hδ_le heps jN)
            (dyadicScale_rpow_nonneg jN _)
      _ = Cq * (dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + 2 * eps) := by
          rw [mul_left_comm, ← Real.rpow_add (dyadicScale_pos jN)]; congr 2; ring

/-- Finiteness of the Besov majorant `𝔖_B^{(ε)}(ζ, σ)` under explicit `ε`-margin inequalities. -/
theorem besovMajorant_lt_top_of_margin (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (C_G Γ ζ σ eps : ℝ) (hCG : 0 ≤ C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hσ : 0 < σ) (heps : 0 < eps)
    (hΓ_eps : (d : ℝ) / 2 - Γ + 2 * eps < 0)
    (hσ_eps : (d : ℝ) - Γ - σ + 2 * eps < 0)
    (hζ_eps : ζ + (d : ℝ) - Γ + 2 * eps < 0) :
    besovMajorant d adm gEnv eps ζ σ < ⊤ := by
  obtain ⟨kOut, hkOut⟩ := exists_kOut_cOut_le adm
  let A : ℕ → ℕ → ℕ → ℝ≥0∞ := fun jM jN jQ ↦
    ENNReal.ofReal ((dyadicScale jM) ^ ((d : ℝ) / 2 + eps)) *
      ENNReal.ofReal ((dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps)) *
      ENNReal.ofReal ((dyadicScale jQ) ^ (-σ))
  let B : ℕ → ℕ → ℝ≥0∞ := fun jN jQ ↦
    ENNReal.ofReal ((dyadicScale jN) ^ ((d : ℝ) / 2 - Γ + eps)) *
      ENNReal.ofReal ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps - σ))
  let SA : ℕ → ℝ≥0∞ := fun jM ↦
    ∑' t : ℕ, ∑ jQ ∈ Finset.range (jM - kOut + t + 1), A jM (jM - kOut + t) jQ
  let SB : ℕ → ℝ≥0∞ := fun jM ↦
    ∑' t : ℕ, ∑ jQ ∈ Finset.range (jM - kOut + t + 1), B (jM - kOut + t) jQ
  have hinner_le : ∀ jM : ℕ,
      ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
          ENNReal.ofReal (blockProfile d gEnv eps p.1.1 p.1.2 jM * (dyadicScale p.1.2) ^ (-σ)) ≤
        ENNReal.ofReal C_G * (SA jM + SB jM) := by
    intro jM
    calc ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM}, _
        ≤ ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
            ENNReal.ofReal C_G * (A jM p.1.1 p.1.2 + B p.1.1 p.1.2) :=
          tsum_le_tsum fun p ↦ ofReal_blockProfile_mul_le hCG hg p.1.1 p.1.2 jM
      _ = ENNReal.ofReal C_G *
            ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
              (A jM p.1.1 p.1.2 + B p.1.1 p.1.2) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C_G *
            ∑' t : ℕ, ∑ jQ ∈ Finset.range (jM - kOut + t + 1),
              (A jM (jM - kOut + t) jQ + B (jM - kOut + t) jQ) := by
          gcongr
          exact tsum_admissibleTriad_le_tsum_range hkOut (fun jN jQ ↦ A jM jN jQ + B jN jQ)
      _ = ENNReal.ofReal C_G * (SA jM + SB jM) := by
          simp_rw [Finset.sum_add_distrib, tsum_add, SA, SB]
  have houter_le :
      besovMajorant d adm gEnv eps ζ σ ≤
        ENNReal.ofReal C_G *
          ((∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ ζ) * SA jM) +
            ∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ ζ) * SB jM) := by
    rw [besovMajorant_def]
    calc ∑' jM : ℕ, _
        ≤ ∑' jM : ℕ, ENNReal.ofReal C_G *
            (ENNReal.ofReal ((dyadicScale jM) ^ ζ) * SA jM +
              ENNReal.ofReal ((dyadicScale jM) ^ ζ) * SB jM) := by
          refine tsum_le_tsum fun jM ↦ ?_
          calc ENNReal.ofReal ((dyadicScale jM) ^ ζ) * _
              ≤ ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
                  (ENNReal.ofReal C_G * (SA jM + SB jM)) := by gcongr; exact hinner_le jM
            _ = _ := by ring
      _ = _ := by rw [ENNReal.tsum_mul_left, tsum_add]
  have hm : ∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ ζ) * SA jM < ⊤ :=
    mBranchSum_lt_top d kOut Γ ζ σ eps hσ (by linarith) hζ_eps
  have hq : ∑' jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ ζ) * SB jM < ⊤ :=
    qBranchSum_lt_top d kOut Γ ζ σ eps hσ heps hσ_eps hΓ_eps hζ_eps
  exact lt_of_le_of_lt houter_le
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hm, hq⟩))

/-- Finiteness of the Sobolev majorant `𝔖_H^{(ε)}(β, σ)` under explicit `ε`-margin
inequalities. -/
theorem sobolevMajorant_lt_top_of_margin (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (C_G Γ β σ eps : ℝ) (hCG : 0 ≤ C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hσ : 0 < σ) (heps : 0 < eps)
    (hΓ_eps : (d : ℝ) / 2 - Γ + 2 * eps < 0)
    (hσ_eps : (d : ℝ) - Γ - σ + 2 * eps < 0)
    (hβ_eps : β + (d : ℝ) - Γ + 2 * eps < 0) :
    sobolevMajorant d adm gEnv eps β σ < ⊤ :=
  lt_of_le_of_lt (sobolevMajorant_le_besovMajorant d adm gEnv eps β σ)
    (besovMajorant_lt_top_of_margin d adm gEnv C_G Γ β σ eps hCG hg hσ heps
      hΓ_eps hσ_eps hβ_eps)

/-- Finiteness of the sum `𝔖_H^{(ε)}(β, σ) + 𝔖_B^{(ε)}(ζ, σ)` under explicit `ε`-margin
inequalities. -/
theorem sobolevMajorant_add_besovMajorant_lt_top_of_margin (d : ℕ) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (C_G Γ β ζ σ eps : ℝ) (hCG : 0 ≤ C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hσ : 0 < σ) (heps : 0 < eps)
    (hΓ_eps : (d : ℝ) / 2 - Γ + 2 * eps < 0)
    (hσ_eps : (d : ℝ) - Γ - σ + 2 * eps < 0)
    (hβ_eps : β + (d : ℝ) - Γ + 2 * eps < 0)
    (hζ_eps : ζ + (d : ℝ) - Γ + 2 * eps < 0) :
    sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤ :=
  ENNReal.add_lt_top.mpr
    ⟨sobolevMajorant_lt_top_of_margin d adm gEnv C_G Γ β σ eps hCG hg hσ heps
        hΓ_eps hσ_eps hβ_eps,
      besovMajorant_lt_top_of_margin d adm gEnv C_G Γ ζ σ eps hCG hg hσ heps
        hΓ_eps hσ_eps hζ_eps⟩

/-! ### 4. Power-Law Summability and Centered Paracontrolled Window -/

/-- Under the power-law envelope `𝒢(N) ≤ C_G N^{-Γ}` and the strict parameter window
`Γ > d / 2`, `σ > max 0 (d - Γ)`, `β < Γ - d`, `ζ < Γ - d`, there exists an explicit margin
`ε₀ > 0` such that `𝔖_H^{(ε)}(β, σ) + 𝔖_B^{(ε)}(ζ, σ) < ∞` for all `0 < ε < ε₀`. -/
theorem sobolevMajorant_add_besovMajorant_lt_top_of_eps (d : ℕ) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (C_G Γ β ζ σ : ℝ) (hCG : 0 ≤ C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ) (hσ : max 0 ((d : ℝ) - Γ) < σ)
    (hβ : β < Γ - (d : ℝ)) (hζ : ζ < Γ - (d : ℝ)) :
    ∃ eps0 : ℝ, 0 < eps0 ∧ ∀ eps : ℝ, 0 < eps → eps < eps0 →
      sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤ := by
  have hσ_pos : 0 < σ := (max_lt_iff.mp hσ).1
  have hσ_sub : (d : ℝ) - Γ < σ := (max_lt_iff.mp hσ).2
  let eps0 : ℝ :=
    min ((Γ - (d : ℝ) / 2) / 2)
      (min ((Γ + σ - (d : ℝ)) / 2)
        (min ((Γ - (d : ℝ) - β) / 2) ((Γ - (d : ℝ) - ζ) / 2)))
  refine ⟨eps0, ?_, fun eps heps_pos heps_lt ↦ ?_⟩
  · exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  · have h1 : eps < (Γ - (d : ℝ) / 2) / 2 := lt_of_lt_of_le heps_lt (min_le_left _ _)
    have h2 : eps < (Γ + σ - (d : ℝ)) / 2 :=
      lt_of_lt_of_le heps_lt ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : eps < (Γ - (d : ℝ) - β) / 2 :=
      lt_of_lt_of_le heps_lt
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 : eps < (Γ - (d : ℝ) - ζ) / 2 :=
      lt_of_lt_of_le heps_lt
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact sobolevMajorant_add_besovMajorant_lt_top_of_margin d adm gEnv C_G Γ β ζ σ eps
      hCG hg hσ_pos heps_pos (by linarith) (by linarith) (by linarith) (by linarith)

/-- Power-law summability (`\label{prop:power-law}`,
`\eqref{eq:power-envelope}`--`\eqref{eq:power-majorants}`): under `𝒢(N) ≤ C_G N^{-Γ}` (`C_G > 0`),
`Γ > d / 2`, `σ > max 0 (d - Γ)`, `β < Γ - d`, and `ζ < Γ - d`, there exists `ε > 0` with
`𝔖_H^{(ε)}(β, σ) + 𝔖_B^{(ε)}(ζ, σ) < ∞`. -/
theorem sobolevMajorant_add_besovMajorant_lt_top (d : ℕ) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (C_G Γ β ζ σ : ℝ) (hCG : 0 < C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ) (hσ : max 0 ((d : ℝ) - Γ) < σ)
    (hβ : β < Γ - (d : ℝ)) (hζ : ζ < Γ - (d : ℝ)) :
    ∃ eps : ℝ, 0 < eps ∧
      sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤ := by
  obtain ⟨eps0, heps0, hbound⟩ :=
    sobolevMajorant_add_besovMajorant_lt_top_of_eps d adm gEnv C_G Γ β ζ σ
      hCG.le hg hΓ hσ hβ hζ
  exact ⟨eps0 / 2, half_pos heps0, hbound (eps0 / 2) (half_pos heps0) (half_lt_self heps0)⟩

/-- Centered paracontrolled window (`\label{cor:lambda-window}`, `\eqref{eq:lambda-window}`),
explicit `ε₀`-margin form: for any shift `λ : ℝ` (in particular any smoothing gain `λ > 0`),
writing `β = s - λ` and `ζ = σ - λ`, under `Γ > d / 2`, `s < λ + Γ - d`, and
`max 0 (d - Γ) < σ < λ + Γ - d`, the majorant sum is finite for all `0 < ε < ε₀`. -/
theorem sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window (d : ℕ)
    (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (C_G Γ lam s σ : ℝ) (hCG : 0 < C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ) (hs : s < lam + Γ - (d : ℝ))
    (hσ_lo : max 0 ((d : ℝ) - Γ) < σ) (hσ_hi : σ < lam + Γ - (d : ℝ)) :
    ∃ eps0 : ℝ, 0 < eps0 ∧ ∀ eps : ℝ, 0 < eps → eps < eps0 →
      sobolevMajorant d adm gEnv eps (s - lam) σ +
        besovMajorant d adm gEnv eps (σ - lam) σ < ⊤ :=
  sobolevMajorant_add_besovMajorant_lt_top_of_eps d adm gEnv C_G Γ (s - lam) (σ - lam) σ
    hCG.le hg hΓ hσ_lo (by linarith) (by linarith)

/-- Centered paracontrolled window (`\label{cor:lambda-window}`, `\eqref{eq:lambda-window}`),
existential `ε > 0` form (valid for any `λ : ℝ`, in particular any smoothing gain `λ > 0`). -/
theorem exists_eps_sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window (d : ℕ)
    (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (C_G Γ lam s σ : ℝ) (hCG : 0 < C_G)
    (hg : ∀ jN, gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ) (hs : s < lam + Γ - (d : ℝ))
    (hσ_lo : max 0 ((d : ℝ) - Γ) < σ) (hσ_hi : σ < lam + Γ - (d : ℝ)) :
    ∃ eps : ℝ, 0 < eps ∧
      sobolevMajorant d adm gEnv eps (s - lam) σ +
        besovMajorant d adm gEnv eps (σ - lam) σ < ⊤ :=
  sobolevMajorant_add_besovMajorant_lt_top d adm gEnv C_G Γ (s - lam) (σ - lam) σ
    hCG hg hΓ hσ_lo (by linarith) (by linarith)

/-- Nonemptiness criterion for the input regularity `σ`-interval in the centered paracontrolled
window: `(max 0 (d - Γ), λ + Γ - d)` is nonempty if and only if `max 0 (d - Γ) < λ + Γ - d`. -/
theorem nonempty_lambda_window_iff (d : ℕ) (Γ lam : ℝ) :
    Set.Nonempty {σ : ℝ | max 0 ((d : ℝ) - Γ) < σ ∧ σ < lam + Γ - (d : ℝ)} ↔
      max 0 ((d : ℝ) - Γ) < lam + Γ - (d : ℝ) :=
  Set.nonempty_Ioo

end Papers.arxiv_2606_26065
