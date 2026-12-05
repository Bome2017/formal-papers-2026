module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Dimitrić, Đorđe Vučković,
   Milica Žigić, "An interpolation problem for extended Gevrey regularity", arXiv:2609.06258,
   https://arxiv.org/abs/2609.06258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06258.GelfandShilovSpaces
public import Papers.arxiv_2609_06258.GevreyInterpolation

import Mathlib.Analysis.Complex.RealDeriv

/-!
# Lacunary Interpolation in Extended Gelfand–Shilov Spaces

Formalization of Section 4.2 of Dimitrić, Vučković, and Žigić (`arXiv:2609.06258`), extending
the quantitative lacunary derivative interpolation theorems on compact intervals to global
extended Gelfand–Shilov spaces
$\mathcal{S}_{\{\mathcal{M}_\sigma\}}^{\{\mathcal{M}_\sigma\}}(\mathbb{R})$
and $\mathcal{S}_{(\mathcal{M}_\sigma)}^{(\mathcal{M}_\sigma)}(\mathbb{R})$, establishing the
subsequence associated function comparison $T_{\tau,\sigma,(d_n)}$, and deriving the five-way
lacunary characterizations of both spaces.

## Main declarations

- **Lacunary sequence condition (`\eqref{firstcondition}`)**:
  `Papers.arxiv_2609_06258.ExtGevrey.HasLacunaryGrowthZero`,
  `hasLacunaryGrowthZero_def`, `HasLacunaryGrowthZero.tail_pos`,
  `exists_lacunaryZero_bracket`, `hasLacunaryGrowthZero_zero_two_pow`.
- **Global Roumieu and Beurling lacunary interpolation (Theorems 4.3 and 4.4)**:
  `norm_iteratedDeriv_le_of_lacunary`, `norm_pow_mul_le_of_lacunary`,
  `memExtGSRoumieu_of_lacunary`, `memExtGSRoumieu_ofReal_of_lacunary`,
  `memExtGSBeurling_of_lacunary`, `memExtGSBeurling_ofReal_of_lacunary`.
- **Subsequence associated function and comparison (Lemma 4.5)**:
  `extAssocFunSubseq`, `extAssocFunSubseq_def`, `bddAbove_extAssocFunSubseq_range`,
  `extAssocFunSubseq_eq_zero_of_le_one`, `extAssocFunSubseq_nonneg`,
  `extAssocFunSubseq_le_extAssocFun`, `forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq`,
  `bddAbove_mul_exp_extAssocFunSubseq_iff`, `extAssocFun_le_extAssocFunSubseq_add`,
  `extAssocFun_le_extAssocFunSubseq_add_of_pos`,
  `not_extAssocFun_le_extAssocFunSubseq_add_on_Icc_zero_one_of_pos`.
- **Five-way lacunary characterizations (Theorems 4.6 and 4.7)**:
  `memExtGSRoumieu_lacunary_tfae`, `memExtGSRoumieu_iff_lacunary2`–`lacunary5`,
  `memExtGSBeurling_lacunary_tfae`, `memExtGSBeurling_iff_lacunary2`–`lacunary5`.
- **Non-vacuity witness**: `gaussianPi_lacunary_witness`.

## Source correspondence

Reference: `novo.tex` (`arXiv:2609.06258`, Section 4.2).

- `\eqref{firstcondition}` (`lines 735–741`): `HasLacunaryGrowthZero`,
  `HasLacunaryGrowthZero.tail_pos`, `exists_lacunaryZero_bracket`.
- `\label{12ekv}` / `\label{conditionsup}` (`lines 743–790`): `memExtGSRoumieu_of_lacunary`,
  `memExtGSRoumieu_ofReal_of_lacunary`.
- Beurling counterpart (`lines 794–801`): `memExtGSBeurling_of_lacunary`,
  `memExtGSBeurling_ofReal_of_lacunary`.
- Subsequence associated function (`lines 807–810`): `extAssocFunSubseq` and basic API.
- `\label{15ekv}` / `\label{associated_gap}` (`lines 812–840`):
  `extAssocFun_le_extAssocFunSubseq_add`.
- `\label{conditions gap}` (`lines 844–871`): `memExtGSRoumieu_lacunary_tfae` and
  `memExtGSRoumieu_iff_lacunary2`–`lacunary5`.
- `\label{conditions gap Beurling}` (`lines 875–893`): `memExtGSBeurling_lacunary_tfae` and
  `memExtGSBeurling_iff_lacunary2`–`lacunary5`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform

namespace Papers.arxiv_2609_06258.ExtGevrey

/-! ### Lacunary sequence condition `\eqref{firstcondition}` -/

/-- A strictly increasing divergent sequence `d : ℕ → ℕ` with `d 0 = 0` and bounded consecutive
ratios `d (n + 1) / d n ≤ L` for all `n ≥ 1` and some `L > 1` (`\eqref{firstcondition}`). -/
def HasLacunaryGrowthZero (d : ℕ → ℕ) (L : ℝ) : Prop :=
  StrictMono d ∧ Tendsto d atTop atTop ∧ d 0 = 0 ∧ 1 < L ∧
    ∀ n : ℕ, 1 ≤ n → (d (n + 1) : ℝ) / (d n : ℝ) ≤ L

/-- Definitional expansion of `HasLacunaryGrowthZero`. -/
theorem hasLacunaryGrowthZero_def (d : ℕ → ℕ) (L : ℝ) :
    HasLacunaryGrowthZero d L ↔
      StrictMono d ∧ Tendsto d atTop atTop ∧ d 0 = 0 ∧ 1 < L ∧
        ∀ n : ℕ, 1 ≤ n → (d (n + 1) : ℝ) / (d n : ℝ) ≤ L :=
  Iff.rfl

theorem HasLacunaryGrowthZero.strictMono {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthZero d L) :
    StrictMono d :=
  hd.1

theorem HasLacunaryGrowthZero.tendsto_atTop {d : ℕ → ℕ} {L : ℝ}
    (hd : HasLacunaryGrowthZero d L) : Tendsto d atTop atTop :=
  hd.2.1

theorem HasLacunaryGrowthZero.zero_eq {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthZero d L) :
    d 0 = 0 :=
  hd.2.2.1

theorem HasLacunaryGrowthZero.one_lt_ratio {d : ℕ → ℕ} {L : ℝ}
    (hd : HasLacunaryGrowthZero d L) : 1 < L :=
  hd.2.2.2.1

theorem HasLacunaryGrowthZero.ratio_le {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthZero d L)
    {n : ℕ} (hn : 1 ≤ n) : (d (n + 1) : ℝ) / (d n : ℝ) ≤ L :=
  hd.2.2.2.2 n hn

theorem HasLacunaryGrowthZero.one_le_of_pos {d : ℕ → ℕ} {L : ℝ}
    (hd : HasLacunaryGrowthZero d L) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ d n := by
  have hlt : d 0 < d n := hd.strictMono hn
  rw [hd.zero_eq] at hlt
  exact hlt

theorem HasLacunaryGrowthZero.succ_le_mul {d : ℕ → ℕ} {L : ℝ}
    (hd : HasLacunaryGrowthZero d L) {n : ℕ} (hn : 1 ≤ n) :
    (d (n + 1) : ℝ) ≤ L * (d n : ℝ) := by
  have hdn_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hd.one_le_of_pos hn)
  exact (div_le_iff₀ hdn_pos).mp (hd.ratio_le hn)

/-- Shifting `d` by `1` produces a positive lacunary sequence `n ↦ d (n + 1)` satisfying
`HasLacunaryGrowthPos`. -/
theorem HasLacunaryGrowthZero.tail_pos {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthZero d L) :
    HasLacunaryGrowthPos (fun n ↦ d (n + 1)) L :=
  ⟨hd.strictMono.comp (strictMono_nat_of_lt_succ fun n ↦ Nat.lt_succ_self (n + 1)),
    hd.tendsto_atTop.comp (tendsto_add_atTop_nat 1), hd.one_le_of_pos le_rfl,
    hd.one_lt_ratio, fun n ↦ hd.ratio_le (by omega)⟩

/-- Every positive integer `a ≥ 1` either lies in `[1, d 1)` or is bracketed by `[d n, d (n + 1))`
for some `n ≥ 1`. -/
theorem exists_lacunaryZero_bracket {d : ℕ → ℕ} {L : ℝ} (hd : HasLacunaryGrowthZero d L)
    {a : ℕ} (ha : 1 ≤ a) :
    (1 ≤ a ∧ a < d 1) ∨ ∃ n : ℕ, 1 ≤ n ∧ d n ≤ a ∧ a < d (n + 1) := by
  by_cases ha1 : a < d 1
  · exact Or.inl ⟨ha, ha1⟩
  · push Not at ha1
    obtain ⟨m, hdm_le, ha_lt⟩ := exists_lacunary_bracket hd.tail_pos ha1
    exact Or.inr ⟨m + 1, by omega, hdm_le, ha_lt⟩

/-- The sequence `0, 1, 2, 4, 8, ...` satisfies `HasLacunaryGrowthZero` with ratio bound `L = 2`. -/
theorem hasLacunaryGrowthZero_zero_two_pow :
    HasLacunaryGrowthZero (fun n ↦ if n = 0 then 0 else 2 ^ (n - 1)) 2 := by
  refine ⟨strictMono_nat_of_lt_succ fun n ↦ ?_, ?_, rfl, one_lt_two, fun n hn ↦ ?_⟩
  · cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k)
  · exact (tendsto_add_atTop_iff_nat 1).mp
      (tendsto_atTop_mono (fun n ↦ by simp) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  · have hn0 : n ≠ 0 := by omega
    have hn1 : n + 1 ≠ 0 := by omega
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := pow_pos zero_lt_two _
    simp only [hn0, hn1, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
    have hsucc : n = (n - 1) + 1 := by omega
    have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [hsucc, pow_succ']
    rw [hpow2, mul_div_cancel_right₀ _ hpow_pos.ne']

/-! ### Private real/complex and lacunary interpolation helpers -/

private lemma norm_ofReal_pow_mul' (x : ℝ) (α : ℕ) (z : ℂ) :
    ‖(x : ℂ) ^ α * z‖ = |x| ^ α * ‖z‖ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

private lemma iteratedDeriv_comp_ofReal' (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (x : ℝ) :
    iteratedDeriv n (Complex.ofReal ∘ f) x = Complex.ofReal (iteratedDeriv n f x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hf' := contDiff_succ_iff_deriv.mp (hf.of_le (by norm_cast : (n + 1 : ℕ∞ω) ≤ n + 1))
    have hderiv : deriv (Complex.ofReal ∘ f) = Complex.ofReal ∘ deriv f := by
      ext y; exact (hf'.1 y).hasDerivAt.ofReal_comp.deriv
    rw [iteratedDeriv_succ', hderiv, ih hf'.2.2, iteratedDeriv_succ']

private lemma norm_ofReal_pow_mul_iteratedDeriv' {φ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ φ)
    (α β : ℕ) (x : ℝ) :
    ‖(x : ℂ) ^ α * iteratedDeriv β (Complex.ofReal ∘ φ) x‖ =
      |x ^ α * iteratedDeriv β φ x| := by
  rw [iteratedDeriv_comp_ofReal' β (hcd.of_le (mod_cast le_top)) x]; norm_cast

private lemma iteratedDeriv_re (b : ℕ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ b φ) (x : ℝ) :
    iteratedDeriv b (fun y ↦ (φ y).re) x = (iteratedDeriv b φ x).re := by
  induction b generalizing φ with
  | zero => simp
  | succ b ih =>
    have hf' := contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_cast : (b + 1 : ℕ∞ω) ≤ b + 1))
    have hderiv : deriv (fun y ↦ (φ y).re) = fun y ↦ (deriv φ y).re := by
      ext y; exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hf'.1 y).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hderiv, ih hf'.2.2, iteratedDeriv_succ']

private lemma iteratedDeriv_im (b : ℕ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ b φ) (x : ℝ) :
    iteratedDeriv b (fun y ↦ (φ y).im) x = (iteratedDeriv b φ x).im := by
  induction b generalizing φ with
  | zero => simp
  | succ b ih =>
    have hf' := contDiff_succ_iff_deriv.mp (hφ.of_le (by norm_cast : (b + 1 : ℕ∞ω) ≤ b + 1))
    have hderiv : deriv (fun y ↦ (φ y).im) = fun y ↦ (deriv φ y).im := by
      ext y; exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hf'.1 y).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hderiv, ih hf'.2.2, iteratedDeriv_succ']

private lemma initInterpConst_mono_F₀ {σ τ₀ C₀ len : ℝ} (hlen : 0 ≤ len) (d₀ : ℕ)
    {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) :
    initInterpConst σ τ₀ C₀ len d₀ F₁ ≤ initInterpConst σ τ₀ C₀ len d₀ F₂ := by
  rw [initInterpConst_def, initInterpConst_def]
  split_ifs with hd₀
  · exact max_le_max_right 1 hF
  · have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM : max F₁ 1 ≤ max F₂ 1 := max_le_max_right 1 hF
    have hM_nn : 0 ≤ max F₁ 1 := le_trans zero_le_one (le_max_right _ _)
    have hpow_nn : 0 ≤ (2 / len) ^ d₀ := pow_nonneg (div_nonneg zero_le_two hlen) d₀
    gcongr

private lemma real_iteratedDeriv_le_of_lacunary {σ τ₀ C₀ L : ℝ} (hσ : 1 < σ)
    (hτ₀ : 0 < τ₀) (hC₀ : 0 < C₀) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {β : ℕ → ℕ} (hβ : HasLacunaryGrowthZero β L)
    (hbound : ∀ m : ℕ, ∀ x : ℝ, |iteratedDeriv (β m) f x| ≤ C₀ * extGevreyWeight τ₀ σ (β m))
    (b : ℕ) (x : ℝ) :
    |iteratedDeriv b f x| ≤
      max (interpConst σ τ₀ C₀ L 1) (initInterpConst σ τ₀ C₀ 1 (β 1) C₀) *
        extGevreyWeight (interpTau σ τ₀ L) σ b := by
  let k : ℤ := ⌊x⌋
  have hab : (k : ℝ) < (k : ℝ) + 1 := by linarith
  have hx_mem : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hne : (Set.Icc (k : ℝ) ((k : ℝ) + 1)).Nonempty := ⟨x, hx_mem⟩
  have hlen : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
  let d' : ℕ → ℕ := fun m ↦ β (m + 1)
  have hd' : HasLacunaryGrowthPos d' L := hβ.tail_pos
  have hbound' : ∀ m : ℕ,
      sSup ((fun y ↦ |iteratedDeriv (d' m) f y|) '' Set.Icc (k : ℝ) ((k : ℝ) + 1)) ≤
        C₀ * extGevreyWeight τ₀ σ (d' m) := by
    intro m
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, _, rfl⟩
    exact hbound (m + 1) y
  have hF₀_le : sSup ((fun y ↦ |f y|) '' Set.Icc (k : ℝ) ((k : ℝ) + 1)) ≤ C₀ := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, _, rfl⟩
    simpa [hβ.zero_eq] using hbound 0 y
  have hcont_b : ContinuousOn (fun y ↦ |iteratedDeriv b f y|) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    (hf.continuous_iteratedDeriv b (mod_cast le_top)).norm.continuousOn
  have hbdd_b : BddAbove
      ((fun y ↦ |iteratedDeriv b f y|) '' Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    (isCompact_Icc.image_of_continuousOn hcont_b).bddAbove
  have hpt : |iteratedDeriv b f x| ≤
      sSup ((fun y ↦ |iteratedDeriv b f y|) '' Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    le_csSup hbdd_b ⟨x, hx_mem, rfl⟩
  have hq := extGevrey_roumieu_interpolation_global_quantitative hσ hab hτ₀ hC₀ hf hd' hbound' b
  rw [hlen] at hq
  have hinit_le : initInterpConst σ τ₀ C₀ 1 (β 1)
      (sSup ((fun y ↦ |f y|) '' Set.Icc (k : ℝ) ((k : ℝ) + 1))) ≤
      initInterpConst σ τ₀ C₀ 1 (β 1) C₀ :=
    initInterpConst_mono_F₀ zero_le_one (β 1) hF₀_le
  have hmax_le : max (interpConst σ τ₀ C₀ L 1)
      (initInterpConst σ τ₀ C₀ 1 (d' 0)
        (sSup ((fun y ↦ |f y|) '' Set.Icc (k : ℝ) ((k : ℝ) + 1)))) ≤
      max (interpConst σ τ₀ C₀ L 1) (initInterpConst σ τ₀ C₀ 1 (β 1) C₀) :=
    max_le_max_left _ hinit_le
  exact hpt.trans (hq.trans (mul_le_mul_of_nonneg_right hmax_le (extGevreyWeight_pos _ _ _).le))

private lemma interp_weight_convex_bound {σ τ₀ L : ℝ} (hσ : 1 < σ) (hτ₀ : 0 < τ₀)
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthZero d L) {n k : ℕ} (hn : 1 ≤ n)
    (hnk : d n < k) (hk_lt : k < d (n + 1)) :
    (extGevreyWeight τ₀ σ (d n)) ^ (1 - ((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) *
        (extGevreyWeight τ₀ σ (d (n + 1))) ^
          (((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) ≤
      extGevreyAbsorbConst (L ^ (τ₀ * L ^ σ)) (interpTau σ τ₀ L) σ *
        extGevreyWeight (interpTau σ τ₀ L) σ k := by
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hh_pos : 0 < L ^ (τ₀ * L ^ σ) := Real.rpow_pos_of_pos hL_pos _
  have hτ_pos : 0 < interpTau σ τ₀ L := interpTau_pos hτ₀ hL_pos
  have habsorb := rpow_mul_extGevreyWeight_half_le hh_pos hτ_pos hσ k
  have hhalf : interpTau σ τ₀ L / 2 = τ₀ * L ^ σ := by rw [interpTau_def]; ring
  rw [hhalf] at habsorb
  let m : ℝ := ((d (n + 1) - d n : ℕ) : ℝ)
  let l : ℝ := ((k - d n : ℕ) : ℝ)
  let θ' : ℝ := l / m
  let θ : ℝ := 1 - θ'
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hθ'_nn : 0 ≤ θ' := by positivity
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr ((div_le_one hm_pos).mpr (Nat.cast_le.mpr (by omega)))
  have hdn_pos : 1 ≤ d n := hd.one_le_of_pos hn
  have hdn1_pos : 1 ≤ d (n + 1) := hd.one_le_of_pos (by omega)
  have hk1 : 1 ≤ k := (lt_of_le_of_lt hdn_pos hnk).le
  have hdn_rpos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr hdn_pos
  have hdn1_rpos : (0 : ℝ) < (d (n + 1) : ℝ) := Nat.cast_pos.mpr hdn1_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hdn_le_dn1 : (d n : ℝ) ≤ (d (n + 1) : ℝ) := Nat.cast_le.mpr (by omega)
  have hdn1_le_Lk : (d (n + 1) : ℝ) ≤ L * (k : ℝ) :=
    (hd.succ_le_mul hn).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnk.le) hL_pos.le)
  have hconv_exp : θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ ≤ (L * (k : ℝ)) ^ σ := by
    have hpow1 : (d n : ℝ) ^ σ ≤ (d (n + 1) : ℝ) ^ σ :=
      Real.rpow_le_rpow hdn_rpos.le hdn_le_dn1 hσ_pos.le
    have hpow2 : (d (n + 1) : ℝ) ^ σ ≤ (L * (k : ℝ)) ^ σ :=
      Real.rpow_le_rpow hdn1_rpos.le hdn1_le_Lk hσ_pos.le
    calc θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ
        ≤ θ * (d (n + 1) : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ := by gcongr
      _ = (d (n + 1) : ℝ) ^ σ := by dsimp [θ]; ring
      _ ≤ (L * (k : ℝ)) ^ σ := hpow2
  have hlog_dn_le : Real.log (d n : ℝ) ≤ Real.log (d (n + 1) : ℝ) :=
    Real.log_le_log hdn_rpos hdn_le_dn1
  have hlog_dn1_le : Real.log (d (n + 1) : ℝ) ≤ Real.log (L * (k : ℝ)) :=
    Real.log_le_log hdn1_rpos hdn1_le_Lk
  have hlog_dn1_nn : 0 ≤ Real.log (d (n + 1) : ℝ) := Real.log_natCast_nonneg (d (n + 1))
  have hexp_bound :
      θ * (τ₀ * (d n : ℝ) ^ σ * Real.log (d n : ℝ)) +
        θ' * (τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) ≤
      Real.log (L ^ (τ₀ * L ^ σ)) * (k : ℝ) ^ σ +
        τ₀ * L ^ σ * (k : ℝ) ^ σ * Real.log (k : ℝ) := by
    calc θ * (τ₀ * (d n : ℝ) ^ σ * Real.log (d n : ℝ)) +
          θ' * (τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ))
        ≤ θ * (τ₀ * (d n : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) +
            θ' * (τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) := by gcongr
      _ = τ₀ * (θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ) *
            Real.log (d (n + 1) : ℝ) := by ring
      _ ≤ τ₀ * (L * (k : ℝ)) ^ σ * Real.log (L * (k : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hconv_exp hτ₀.le) hlog_dn1_le
            hlog_dn1_nn (by positivity)
      _ = τ₀ * (L ^ σ * (k : ℝ) ^ σ) * (Real.log L + Real.log (k : ℝ)) := by
          rw [Real.mul_rpow hL_pos.le hk_rpos.le, Real.log_mul hL_pos.ne' hk_rpos.ne']
      _ = Real.log (L ^ (τ₀ * L ^ σ)) * (k : ℝ) ^ σ +
            τ₀ * L ^ σ * (k : ℝ) ^ σ * Real.log (k : ℝ) := by
          rw [Real.log_rpow hL_pos]; ring
  have hstep1 :
      (extGevreyWeight τ₀ σ (d n)) ^ (1 - ((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) *
          (extGevreyWeight τ₀ σ (d (n + 1))) ^
            (((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) ≤
        (L ^ (τ₀ * L ^ σ)) ^ ((k : ℝ) ^ σ) * extGevreyWeight (τ₀ * L ^ σ) σ k := by
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, extGevreyWeight_eq_exp,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
      Real.rpow_def_of_pos hh_pos, ← Real.exp_add, Real.exp_le_exp]
    calc τ₀ * (d n : ℝ) ^ σ * Real.log (d n : ℝ) *
            (1 - ((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ)) +
          τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ) *
            (((k - d n : ℕ) : ℝ) / ((d (n + 1) - d n : ℕ) : ℝ))
        = θ * (τ₀ * (d n : ℝ) ^ σ * Real.log (d n : ℝ)) +
            θ' * (τ₀ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) := by
          dsimp only [θ, θ', l, m]; ring
      _ ≤ Real.log (L ^ (τ₀ * L ^ σ)) * (k : ℝ) ^ σ +
            τ₀ * L ^ σ * (k : ℝ) ^ σ * Real.log (k : ℝ) := hexp_bound
  exact hstep1.trans habsorb

/-! ### Global Roumieu and Beurling lacunary interpolation (Theorems 4.3 and 4.4) -/

/-- **Derivative interpolation along a lacunary sequence on `ℝ`**: if `φ ∈ C^∞(ℝ)` satisfies
`‖φ^(β_m)(x)‖ ≤ C₀ * M_{β_m}^{τ₀,σ}` for all `m : ℕ` and `x : ℝ`, then `‖φ^(b)(x)‖` satisfies
the corresponding extended Gevrey bound for all `b : ℕ` and `x : ℝ` with parameter
`interpTau σ τ₀ L = 2 * τ₀ * L ^ σ`. -/
theorem norm_iteratedDeriv_le_of_lacunary {σ τ₀ C₀ L : ℝ} (hσ : 1 < σ) (hτ₀ : 0 < τ₀)
    (hC₀ : 0 < C₀) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {β : ℕ → ℕ}
    (hβ : HasLacunaryGrowthZero β L)
    (hbound : ∀ m : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv (β m) φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (β m)) :
    ∃ C' > (0 : ℝ), ∀ b : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv b φ x‖ ≤ C' * extGevreyWeight (interpTau σ τ₀ L) σ b := by
  let φ_re : ℝ → ℝ := fun x ↦ (φ x).re
  let φ_im : ℝ → ℝ := fun x ↦ (φ x).im
  have hφ_re : ContDiff ℝ ∞ φ_re := Complex.reCLM.contDiff.comp hφ
  have hφ_im : ContDiff ℝ ∞ φ_im := Complex.imCLM.contDiff.comp hφ
  have hbd_re : ∀ m : ℕ, ∀ x : ℝ,
      |iteratedDeriv (β m) φ_re x| ≤ C₀ * extGevreyWeight τ₀ σ (β m) := by
    intro m x
    rw [iteratedDeriv_re (β m) (hφ.of_le (mod_cast le_top)) x]
    exact (Complex.abs_re_le_norm _).trans (hbound m x)
  have hbd_im : ∀ m : ℕ, ∀ x : ℝ,
      |iteratedDeriv (β m) φ_im x| ≤ C₀ * extGevreyWeight τ₀ σ (β m) := by
    intro m x
    rw [iteratedDeriv_im (β m) (hφ.of_le (mod_cast le_top)) x]
    exact (Complex.abs_im_le_norm _).trans (hbound m x)
  let C_half : ℝ := max (interpConst σ τ₀ C₀ L 1) (initInterpConst σ τ₀ C₀ 1 (β 1) C₀)
  refine ⟨2 * C_half, mul_pos zero_lt_two
    (lt_of_lt_of_le (interpConst_pos hC₀) (le_max_left _ _)), fun b x ↦ ?_⟩
  have hre := real_iteratedDeriv_le_of_lacunary hσ hτ₀ hC₀ hφ_re hβ hbd_re b x
  have him := real_iteratedDeriv_le_of_lacunary hσ hτ₀ hC₀ hφ_im hβ hbd_im b x
  rw [iteratedDeriv_re b (hφ.of_le (mod_cast le_top)) x] at hre
  rw [iteratedDeriv_im b (hφ.of_le (mod_cast le_top)) x] at him
  calc ‖iteratedDeriv b φ x‖
      ≤ |(iteratedDeriv b φ x).re| + |(iteratedDeriv b φ x).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ C_half * extGevreyWeight (interpTau σ τ₀ L) σ b +
          C_half * extGevreyWeight (interpTau σ τ₀ L) σ b := add_le_add hre him
    _ = 2 * C_half * extGevreyWeight (interpTau σ τ₀ L) σ b := by ring

/-- **Polynomial-decay interpolation along a lacunary sequence on `ℝ`**: if `φ : ℝ → ℂ` satisfies
`‖x^{α_n} * φ(x)‖ ≤ C₀ * M_{α_n}^{τ₀,σ}` for all `n : ℕ` and `x : ℝ`, then `‖x^a * φ(x)‖`
satisfies the corresponding extended Gevrey bound for all `a : ℕ` and `x : ℝ` with parameter
`interpTau σ τ₀ L = 2 * τ₀ * L ^ σ`. -/
theorem norm_pow_mul_le_of_lacunary {σ τ₀ C₀ L : ℝ} (hσ : 1 < σ) (hτ₀ : 0 < τ₀)
    (hC₀ : 0 < C₀) (φ : ℝ → ℂ) {α : ℕ → ℕ} (hα : HasLacunaryGrowthZero α L)
    (hbound : ∀ n : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (α n)) :
    ∃ C'' > (0 : ℝ), ∀ a : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ a * φ x‖ ≤ C'' * extGevreyWeight (interpTau σ τ₀ L) σ a := by
  have hL : 1 < L := hα.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hτ_pos : 0 < interpTau σ τ₀ L := interpTau_pos hτ₀ hL_pos
  have hτ₀_le : τ₀ ≤ interpTau σ τ₀ L := by
    rw [interpTau_def]
    exact (le_mul_of_one_le_right hτ₀.le
      (one_le_mul_of_one_le_of_one_le one_le_two (Real.one_le_rpow hL.le hσ_pos.le))).trans_eq
      (by ring)
  let A : ℝ := extGevreyAbsorbConst (L ^ (τ₀ * L ^ σ)) (interpTau σ τ₀ L) σ
  have hA_ge1 : 1 ≤ A := one_le_extGevreyAbsorbConst
    (Real.rpow_pos_of_pos hL_pos _).le hτ_pos.le hσ_pos.le
  let C'' : ℝ := C₀ * max (extGevreyWeight τ₀ σ (α 1)) A
  have hC''_pos : 0 < C'' :=
    mul_pos hC₀ (lt_of_lt_of_le zero_lt_one (le_trans hA_ge1 (le_max_right _ _)))
  refine ⟨C'', hC''_pos, fun a x ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · have hC₀_le : C₀ ≤ C'' := le_mul_of_one_le_right hC₀.le
      (le_trans hA_ge1 (le_max_right _ _))
    have h0 : ‖φ x‖ ≤ C₀ := by simpa [hα.zero_eq] using hbound 0 x
    simpa using h0.trans hC₀_le
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    rcases exists_lacunaryZero_bracket hα ha1 with ⟨_, ha_lt⟩ | ⟨n, hn, hαn_le, ha_lt⟩
    · have hC_init : C₀ * extGevreyWeight τ₀ σ (α 1) ≤ C'' :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hC₀.le
      have hbase : ‖(x : ℂ) ^ a * φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (α 1) := by
        rw [norm_ofReal_pow_mul']
        by_cases hx1 : |x| ≤ 1
        · have h0 : ‖φ x‖ ≤ C₀ := by simpa [hα.zero_eq] using hbound 0 x
          calc |x| ^ a * ‖φ x‖
              ≤ 1 * ‖φ x‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg x) hx1)
                (norm_nonneg _)
            _ = ‖φ x‖ := one_mul _
            _ ≤ C₀ := h0
            _ ≤ C₀ * extGevreyWeight τ₀ σ (α 1) :=
                le_mul_of_one_le_right hC₀.le (one_le_extGevreyWeight hτ₀.le σ (α 1))
        · push Not at hx1
          calc |x| ^ a * ‖φ x‖
              ≤ |x| ^ (α 1) * ‖φ x‖ := mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ hx1.le ha_lt.le) (norm_nonneg _)
            _ = ‖(x : ℂ) ^ (α 1) * φ x‖ := (norm_ofReal_pow_mul' x (α 1) (φ x)).symm
            _ ≤ C₀ * extGevreyWeight τ₀ σ (α 1) := hbound 1 x
      calc ‖(x : ℂ) ^ a * φ x‖
          ≤ C₀ * extGevreyWeight τ₀ σ (α 1) := hbase
        _ ≤ C'' := hC_init
        _ = C'' * 1 := (mul_one C'').symm
        _ ≤ C'' * extGevreyWeight (interpTau σ τ₀ L) σ a :=
            mul_le_mul_of_nonneg_left (one_le_extGevreyWeight hτ_pos.le σ a) hC''_pos.le
    · rcases eq_or_lt_of_le hαn_le with rfl | hαn_lt
      · have hC₀_le : C₀ ≤ C'' := le_mul_of_one_le_right hC₀.le
          (le_trans hA_ge1 (le_max_right _ _))
        exact (hbound n x).trans (mul_le_mul hC₀_le (extGevreyWeight_mono_tau hτ₀_le (α n))
          (extGevreyWeight_pos _ _ _).le hC''_pos.le)
      · by_cases hx0 : x = 0
        · subst hx0
          simp [ha0, mul_nonneg hC''_pos.le (extGevreyWeight_pos _ _ _).le]
        · have hx_pos : 0 < |x| := abs_pos.mpr hx0
          by_cases hφx : φ x = 0
          · simp [hφx, mul_nonneg hC''_pos.le (extGevreyWeight_pos _ _ _).le]
          · have hφx_pos : 0 < ‖φ x‖ := norm_pos_iff.mpr hφx
            let m : ℝ := ((α (n + 1) - α n : ℕ) : ℝ)
            let l : ℝ := ((a - α n : ℕ) : ℝ)
            let θ' : ℝ := l / m
            let θ : ℝ := 1 - θ'
            have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
            have hl_pos : 0 < l := Nat.cast_pos.mpr (by omega)
            have hθ'_pos : 0 < θ' := div_pos hl_pos hm_pos
            have hθ_pos : 0 < θ :=
              sub_pos.mpr ((div_lt_one hm_pos).mpr (Nat.cast_lt.mpr (by omega)))
            have hθ_sum : θ + θ' = 1 := sub_add_cancel 1 θ'
            have ha_conv : θ * (α n : ℝ) + θ' * (α (n + 1) : ℝ) = (a : ℝ) := by
              have hsub1 : ((α (n + 1) - α n : ℕ) : ℝ) = (α (n + 1) : ℝ) - (α n : ℝ) :=
                Nat.cast_sub (by omega)
              have hsub2 : ((a - α n : ℕ) : ℝ) = (a : ℝ) - (α n : ℝ) := Nat.cast_sub hαn_le
              have hne : (α (n + 1) : ℝ) - (α n : ℝ) ≠ 0 :=
                sub_ne_zero.mpr
                  (ne_of_gt (Nat.cast_lt.mpr (by omega : α n < α (n + 1))))
              dsimp only [θ, θ', l, m]
              rw [hsub1, hsub2]
              field_simp [hne]
              ring
            have hsplit : |x| ^ a * ‖φ x‖ =
                (|x| ^ (α n) * ‖φ x‖) ^ θ * (|x| ^ (α (n + 1)) * ‖φ x‖) ^ θ' := by
              rw [Real.mul_rpow (pow_nonneg hx_pos.le _) hφx_pos.le,
                Real.mul_rpow (pow_nonneg hx_pos.le _) hφx_pos.le,
                ← Real.rpow_natCast |x| (α n), ← Real.rpow_natCast |x| (α (n + 1)),
                ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le,
                mul_mul_mul_comm, ← Real.rpow_add hx_pos, ← Real.rpow_add hφx_pos,
                show (α n : ℝ) * θ + (α (n + 1) : ℝ) * θ' =
                  θ * (α n : ℝ) + θ' * (α (n + 1) : ℝ) by ring,
                ha_conv, hθ_sum, Real.rpow_natCast, Real.rpow_one]
            have hb1 : |x| ^ (α n) * ‖φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (α n) := by
              simpa [norm_ofReal_pow_mul'] using hbound n x
            have hb2 : |x| ^ (α (n + 1)) * ‖φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (α (n + 1)) := by
              simpa [norm_ofReal_pow_mul'] using hbound (n + 1) x
            have hC₀_pow : C₀ ^ θ * C₀ ^ θ' = C₀ := by
              rw [← Real.rpow_add hC₀, hθ_sum, Real.rpow_one]
            have hw := interp_weight_convex_bound hσ hτ₀ hα hn hαn_lt ha_lt
            have hCA_le : C₀ * A ≤ C'' :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hC₀.le
            have hfac1_nn : 0 ≤ (C₀ * extGevreyWeight τ₀ σ (α n)) ^ θ :=
              Real.rpow_nonneg (mul_nonneg hC₀.le (extGevreyWeight_pos _ _ _).le) _
            calc ‖(x : ℂ) ^ a * φ x‖
                = |x| ^ a * ‖φ x‖ := norm_ofReal_pow_mul' x a (φ x)
              _ = (|x| ^ (α n) * ‖φ x‖) ^ θ * (|x| ^ (α (n + 1)) * ‖φ x‖) ^ θ' := hsplit
              _ ≤ (C₀ * extGevreyWeight τ₀ σ (α n)) ^ θ *
                    (C₀ * extGevreyWeight τ₀ σ (α (n + 1))) ^ θ' :=
                  mul_le_mul (Real.rpow_le_rpow (by positivity) hb1 hθ_pos.le)
                    (Real.rpow_le_rpow (by positivity) hb2 hθ'_pos.le)
                    (Real.rpow_nonneg (by positivity) _) hfac1_nn
              _ = C₀ * ((extGevreyWeight τ₀ σ (α n)) ^ θ *
                    (extGevreyWeight τ₀ σ (α (n + 1))) ^ θ') := by
                  rw [Real.mul_rpow hC₀.le (extGevreyWeight_pos _ _ _).le,
                    Real.mul_rpow hC₀.le (extGevreyWeight_pos _ _ _).le]
                  calc C₀ ^ θ * (extGevreyWeight τ₀ σ (α n)) ^ θ *
                        (C₀ ^ θ' * (extGevreyWeight τ₀ σ (α (n + 1))) ^ θ')
                      = (C₀ ^ θ * C₀ ^ θ') * ((extGevreyWeight τ₀ σ (α n)) ^ θ *
                          (extGevreyWeight τ₀ σ (α (n + 1))) ^ θ') := by ring
                    _ = C₀ * ((extGevreyWeight τ₀ σ (α n)) ^ θ *
                          (extGevreyWeight τ₀ σ (α (n + 1))) ^ θ') := by rw [hC₀_pow]
              _ ≤ C₀ * (A * extGevreyWeight (interpTau σ τ₀ L) σ a) :=
                  mul_le_mul_of_nonneg_left hw hC₀.le
              _ = (C₀ * A) * extGevreyWeight (interpTau σ τ₀ L) σ a := by ring
              _ ≤ C'' * extGevreyWeight (interpTau σ τ₀ L) σ a :=
                  mul_le_mul_of_nonneg_right hCA_le (extGevreyWeight_pos _ _ _).le

/-- **Theorem 4.3 (`\label{12ekv}`)**: if `σ > 1`, `α` and `β` satisfy `\eqref{firstcondition}`
with ratio bound `L > 1`, and `φ ∈ C^∞(ℝ)` satisfies
`‖x^{α_n} φ^{(β_m)}(x)‖ ≤ C₀ M_{α_n}^{τ₀,σ} M_{β_m}^{τ₀,σ}` for some `τ₀, C₀ > 0` and all
`m, n : ℕ`, `x : ℝ`, then `φ ∈ S_{{M_σ}}^{{M_σ}}(ℝ)`. -/
theorem memExtGSRoumieu_of_lacunary {σ L : ℝ} (hσ : 1 < σ) {α β : ℕ → ℕ}
    (hα : HasLacunaryGrowthZero α L) (hβ : HasLacunaryGrowthZero β L) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ)
    (hex : ∃ τ₀ > 0, ∃ C₀ > 0, ∀ m n : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ (α n) * iteratedDeriv (β m) φ x‖ ≤
        C₀ * extGevreyWeight τ₀ σ (α n) * extGevreyWeight τ₀ σ (β m)) :
    MemExtGSRoumieu σ φ := by
  obtain ⟨τ₀, hτ₀, C₀, hC₀, hbd⟩ := hex
  have hx_lac : ∀ n : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (α n) := fun n x ↦ by
    simpa [hβ.zero_eq] using hbd 0 n x
  have hd_lac : ∀ m : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv (β m) φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (β m) := fun m x ↦ by
    simpa [hα.zero_eq] using hbd m 0 x
  obtain ⟨C₁, hC₁, hx_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ₀ hC₀ φ hα hx_lac
  obtain ⟨C₂, hC₂, hd_all⟩ := norm_iteratedDeriv_le_of_lacunary hσ hτ₀ hC₀ hφ hβ hd_lac
  have hτ_pos : 0 < interpTau σ τ₀ L := interpTau_pos hτ₀ (zero_lt_one.trans hα.one_lt_ratio)
  rw [memExtGSRoumieu_iff_cond2 hσ hφ]
  refine ⟨interpTau σ τ₀ L, hτ_pos, max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun a x ↦ (hx_all a x).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (extGevreyWeight_pos _ _ _).le),
    fun b x ↦ (hd_all b x).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (extGevreyWeight_pos _ _ _).le)⟩

/-- Real-valued version of Theorem 4.3 (`\label{12ekv}`). -/
theorem memExtGSRoumieu_ofReal_of_lacunary {σ L : ℝ} (hσ : 1 < σ) {α β : ℕ → ℕ}
    (hα : HasLacunaryGrowthZero α L) (hβ : HasLacunaryGrowthZero β L) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hex : ∃ τ₀ > 0, ∃ C₀ > 0, ∀ m n : ℕ, ∀ x : ℝ,
      |x ^ (α n) * iteratedDeriv (β m) φ x| ≤
        C₀ * extGevreyWeight τ₀ σ (α n) * extGevreyWeight τ₀ σ (β m)) :
    MemExtGSRoumieu σ (Complex.ofReal ∘ φ) := by
  refine memExtGSRoumieu_of_lacunary hσ hα hβ (Complex.ofRealCLM.contDiff.comp hφ) ?_
  obtain ⟨τ₀, hτ₀, C₀, hC₀, hbd⟩ := hex
  exact ⟨τ₀, hτ₀, C₀, hC₀, fun m n x ↦
    (norm_ofReal_pow_mul_iteratedDeriv' hφ (α n) (β m) x).symm ▸ hbd m n x⟩

/-- **Theorem 4.4 (Beurling counterpart of Theorem 4.3)**: if `σ > 1`, `α` and `β` satisfy
`\eqref{firstcondition}`, and `φ ∈ C^∞(ℝ)` satisfies the lacunary extended Gevrey bounds for
every `τ₀ > 0`, then `φ ∈ S_{(M_σ)}^{(M_σ)}(ℝ)`. -/
theorem memExtGSBeurling_of_lacunary {σ L : ℝ} (hσ : 1 < σ) {α β : ℕ → ℕ}
    (hα : HasLacunaryGrowthZero α L) (hβ : HasLacunaryGrowthZero β L) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ)
    (hall : ∀ τ₀ > 0, ∃ C₀ > 0, ∀ m n : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ (α n) * iteratedDeriv (β m) φ x‖ ≤
        C₀ * extGevreyWeight τ₀ σ (α n) * extGevreyWeight τ₀ σ (β m)) :
    MemExtGSBeurling σ φ := by
  have hL : 1 < L := hα.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  rw [memExtGSBeurling_iff_cond2 hσ hφ]
  intro τ hτ
  let τ₀ : ℝ := τ / (2 * L ^ σ)
  have hτ₀ : 0 < τ₀ := div_pos hτ (by positivity)
  have htau_eq : interpTau σ τ₀ L = τ := by
    rw [interpTau_def]; dsimp [τ₀]
    field_simp [(Real.rpow_pos_of_pos hL_pos σ).ne']
  obtain ⟨C₀, hC₀, hbd⟩ := hall τ₀ hτ₀
  have hx_lac : ∀ n : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (α n) := fun n x ↦ by
    simpa [hβ.zero_eq] using hbd 0 n x
  have hd_lac : ∀ m : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv (β m) φ x‖ ≤ C₀ * extGevreyWeight τ₀ σ (β m) := fun m x ↦ by
    simpa [hα.zero_eq] using hbd m 0 x
  obtain ⟨C₁, hC₁, hx_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ₀ hC₀ φ hα hx_lac
  obtain ⟨C₂, hC₂, hd_all⟩ := norm_iteratedDeriv_le_of_lacunary hσ hτ₀ hC₀ hφ hβ hd_lac
  rw [htau_eq] at hx_all hd_all
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun a x ↦ (hx_all a x).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (extGevreyWeight_pos _ _ _).le),
    fun b x ↦ (hd_all b x).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (extGevreyWeight_pos _ _ _).le)⟩

/-- Real-valued version of Theorem 4.4. -/
theorem memExtGSBeurling_ofReal_of_lacunary {σ L : ℝ} (hσ : 1 < σ) {α β : ℕ → ℕ}
    (hα : HasLacunaryGrowthZero α L) (hβ : HasLacunaryGrowthZero β L) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hall : ∀ τ₀ > 0, ∃ C₀ > 0, ∀ m n : ℕ, ∀ x : ℝ,
      |x ^ (α n) * iteratedDeriv (β m) φ x| ≤
        C₀ * extGevreyWeight τ₀ σ (α n) * extGevreyWeight τ₀ σ (β m)) :
    MemExtGSBeurling σ (Complex.ofReal ∘ φ) := by
  refine memExtGSBeurling_of_lacunary hσ hα hβ (Complex.ofRealCLM.contDiff.comp hφ) ?_
  intro τ₀ hτ₀
  obtain ⟨C₀, hC₀, hbd⟩ := hall τ₀ hτ₀
  exact ⟨C₀, hC₀, fun m n x ↦
    (norm_ofReal_pow_mul_iteratedDeriv' hφ (α n) (β m) x).symm ▸ hbd m n x⟩

/-! ### Subsequence associated function `T_{τ,σ,(d_n)}` and Lemma 4.5 -/

/-- The subsequence associated function
`T_{τ,σ,(d_n)}(x) = sup_{n ∈ ℕ} log (x ^ (d n) / M_{d n}^{τ,σ})`. -/
@[expose] noncomputable def extAssocFunSubseq (τ σ : ℝ) (d : ℕ → ℕ) (x : ℝ) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ Real.log (x ^ d n / extGevreyWeight τ σ (d n)))

/-- Definitional expansion of `extAssocFunSubseq`. -/
theorem extAssocFunSubseq_def (τ σ : ℝ) (d : ℕ → ℕ) (x : ℝ) :
    extAssocFunSubseq τ σ d x =
      sSup (Set.range fun n : ℕ ↦ Real.log (x ^ d n / extGevreyWeight τ σ (d n))) :=
  rfl

/-- For `τ > 0` and `σ > 1`, the range defining `extAssocFunSubseq τ σ d x` is bounded above. -/
theorem bddAbove_extAssocFunSubseq_range {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    (d : ℕ → ℕ) (x : ℝ) :
    BddAbove (Set.range fun n : ℕ ↦ Real.log (x ^ d n / extGevreyWeight τ σ (d n))) :=
  (bddAbove_extAssocFun_range hτ hσ x).mono
    (Set.range_comp_subset_range d fun m : ℕ ↦ Real.log (x ^ m / extGevreyWeight τ σ m))

/-- When `d 0 = 0` and `0 ≤ τ`, `extAssocFunSubseq τ σ d x = 0` for all `x ∈ [0, 1]`. -/
theorem extAssocFunSubseq_eq_zero_of_le_one {τ : ℝ} (hτ : 0 ≤ τ) (σ : ℝ) {d : ℕ → ℕ}
    (hd0 : d 0 = 0) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    extAssocFunSubseq τ σ d x = 0 := by
  have hle0 : ∀ n : ℕ, Real.log (x ^ d n / extGevreyWeight τ σ (d n)) ≤ 0 := fun n ↦
    Real.log_nonpos (div_nonneg (pow_nonneg hx0 _) (extGevreyWeight_pos τ σ (d n)).le)
      ((div_le_one (extGevreyWeight_pos τ σ (d n))).mpr
        ((pow_le_one₀ hx0 hx1).trans (one_le_extGevreyWeight hτ σ (d n))))
  exact le_antisymm (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hle0))
    (le_csSup ⟨0, Set.forall_mem_range.mpr hle0⟩ ⟨0, by simp [hd0]⟩)

/-- Nonnegativity of `extAssocFunSubseq τ σ d x` when `d 0 = 0`, `τ > 0`, and `σ > 1`. -/
theorem extAssocFunSubseq_nonneg {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) {d : ℕ → ℕ}
    (hd0 : d 0 = 0) (x : ℝ) : 0 ≤ extAssocFunSubseq τ σ d x :=
  le_csSup (bddAbove_extAssocFunSubseq_range hτ hσ d x) ⟨0, by simp [hd0]⟩

/-- For all `0 ≤ x`, `T_{τ,σ,(d_n)}(x) ≤ T_{τ,σ}(x)`. -/
theorem extAssocFunSubseq_le_extAssocFun {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (d : ℕ → ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    extAssocFunSubseq τ σ d x ≤ extAssocFun τ σ x :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun n ↦
    log_pow_div_extGevreyWeight_le_extAssocFun hτ hσ hx (d n))

/-- Each logarithmic term `log (x ^ (d n) / M_{d n}^{τ,σ})` is bounded above by
`extAssocFunSubseq τ σ d x`. -/
theorem log_pow_div_extGevreyWeight_le_extAssocFunSubseq {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    (d : ℕ → ℕ) (x : ℝ) (n : ℕ) :
    Real.log (x ^ d n / extGevreyWeight τ σ (d n)) ≤ extAssocFunSubseq τ σ d x :=
  le_csSup (bddAbove_extAssocFunSubseq_range hτ hσ d x) (Set.mem_range_self n)

/-- Fundamental subsequence associated-function bound:
`x ^ (d n) / M_{d n}^{τ,σ} ≤ exp (T_{τ,σ,(d_k)}(x))` for `0 ≤ x`, `τ > 0`, and `σ > 1`. -/
theorem pow_div_extGevreyWeight_le_exp_extAssocFunSubseq {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    (d : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ d n / extGevreyWeight τ σ (d n) ≤ Real.exp (extAssocFunSubseq τ σ d x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_ne (d n) 0 with hdn0 | hdn0
    · have h0_le : 0 ≤ extAssocFunSubseq τ σ d 0 :=
        le_csSup (bddAbove_extAssocFunSubseq_range hτ hσ d 0) ⟨n, by simp [hdn0]⟩
      simpa [hdn0] using Real.one_le_exp h0_le
    · simp [hdn0, (Real.exp_pos _).le]
  · rw [← Real.exp_log (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos τ σ (d n))),
      Real.exp_le_exp]
    exact log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ hσ d x n

/-- Equivalence between lacunary polynomial-weight bounds `‖x ^ (d n) * f x‖ ≤ C * M_{d n}^{τ,σ}`
and subsequence associated-function exponential decay `‖f x‖ * exp (T_{τ,σ,(d_n)}(|x|)) ≤ C`. -/
theorem forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq {τ σ C : ℝ}
    (hτ : 0 < τ) (hσ : 1 < σ) (hC : 0 < C) {d : ℕ → ℕ} (hd0 : d 0 = 0) (f : ℝ → ℂ) :
    (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (d n) * f x‖ ≤ C * extGevreyWeight τ σ (d n)) ↔
      (∀ x : ℝ, ‖f x‖ * Real.exp (extAssocFunSubseq τ σ d |x|) ≤ C) := by
  constructor
  · intro hbd x
    by_cases hx1 : |x| ≤ 1
    · rw [extAssocFunSubseq_eq_zero_of_le_one hτ.le σ hd0 (abs_nonneg x) hx1, Real.exp_zero,
        mul_one]
      simpa [hd0] using hbd 0 x
    · have hx_pos : 0 < |x| := lt_trans zero_lt_one (lt_of_not_ge hx1)
      by_cases hfx : f x = 0
      · simp [hfx, hC.le]
      · have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
        have hsup : extAssocFunSubseq τ σ d |x| ≤ Real.log (C / ‖f x‖) := by
          refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun n ↦ ?_)
          refine Real.log_le_log (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos τ σ (d n))) ?_
          rw [div_le_div_iff₀ (extGevreyWeight_pos τ σ (d n)) hfx_pos, mul_comm,
            mul_comm ‖f x‖ (|x| ^ (d n)), ← norm_ofReal_pow_mul' x (d n) (f x)]
          exact (hbd n x).trans_eq (by ring)
        calc ‖f x‖ * Real.exp (extAssocFunSubseq τ σ d |x|)
            ≤ ‖f x‖ * Real.exp (Real.log (C / ‖f x‖)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsup) hfx_pos.le
          _ = C := by rw [Real.exp_log (div_pos hC hfx_pos), mul_div_cancel₀ _ hfx_pos.ne']
  · intro hbd n x
    have hmul : ‖f x‖ * (|x| ^ (d n) / extGevreyWeight τ σ (d n)) ≤ C :=
      (mul_le_mul_of_nonneg_left (pow_div_extGevreyWeight_le_exp_extAssocFunSubseq hτ hσ d
        (abs_nonneg x) n) (norm_nonneg _)).trans (hbd x)
    rw [norm_ofReal_pow_mul', mul_comm (|x| ^ (d n))]
    rwa [mul_div_assoc', div_le_iff₀ (extGevreyWeight_pos τ σ (d n))] at hmul

/-- Boundedness of `x ↦ ‖f x‖ * exp (T_{τ,σ,(d_n)}(|x|))` is equivalent to existence of a
positive uniform bound `C > 0`. -/
theorem bddAbove_mul_exp_extAssocFunSubseq_iff (τ σ : ℝ) (d : ℕ → ℕ) (f : ℝ → ℂ) :
    BddAbove (Set.range fun x : ℝ ↦ ‖f x‖ * Real.exp (extAssocFunSubseq τ σ d |x|)) ↔
      ∃ C > (0 : ℝ), ∀ x : ℝ, ‖f x‖ * Real.exp (extAssocFunSubseq τ σ d |x|) ≤ C :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦
    (hB (Set.mem_range_self x)).trans (le_max_left _ _)⟩,
   fun ⟨C, _, hC⟩ ↦ ⟨C, Set.forall_mem_range.mpr hC⟩⟩

private lemma log_pow_div_le_extAssocFunSubseq_bracket {τ σ L : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthZero d L) {n p : ℕ} (hn : 1 ≤ n)
    (hdn_le : d n ≤ p) (hp_lt : p < d (n + 1)) {x : ℝ} (hx : 1 < x) :
    Real.log (x ^ p / extGevreyWeight τ σ p) ≤
      extAssocFunSubseq (τ / (2 * L ^ σ)) σ d x +
        Real.log (extGevreyAbsorbConst (L ^ ((τ / L ^ σ) * L ^ σ)) (τ / L ^ σ) σ) := by
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hx_pos : 0 < x := zero_lt_one.trans hx
  let τ₂ : ℝ := τ / L ^ σ
  let τ₁ : ℝ := τ / (2 * L ^ σ)
  have hτ₂_pos : 0 < τ₂ := div_pos hτ (by positivity)
  have hτ₁_pos : 0 < τ₁ := div_pos hτ (by positivity)
  have hτ₁_half : τ₂ / 2 = τ₁ := by dsimp [τ₁, τ₂]; ring
  have hτ₂_mul : τ₂ * L ^ σ = τ := by
    dsimp [τ₂]; field_simp [(Real.rpow_pos_of_pos hL_pos σ).ne']
  let h : ℝ := L ^ (τ₂ * L ^ σ)
  have hh_gt1 : 1 < h := Real.one_lt_rpow hL (by positivity)
  have hh_pos : 0 < h := zero_lt_one.trans hh_gt1
  let A : ℝ := extGevreyAbsorbConst h τ₂ σ
  have hA_ge1 : 1 ≤ A := one_le_extGevreyAbsorbConst hh_pos.le hτ₂_pos.le hσ_pos.le
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  rcases eq_or_lt_of_le hdn_le with rfl | hdn_lt
  · have hτ₁_le : τ₁ ≤ τ := by
      rw [← hτ₂_mul]
      calc τ₁
          ≤ 2 * τ₁ := le_mul_of_one_le_left hτ₁_pos.le one_le_two
        _ = τ₂ := by dsimp [τ₁, τ₂]; ring
        _ ≤ τ₂ * L ^ σ :=
            le_mul_of_one_le_right hτ₂_pos.le (Real.one_le_rpow hL.le hσ_pos.le)
    have hdiv_le : x ^ d n / extGevreyWeight τ σ (d n) ≤
        x ^ d n / extGevreyWeight τ₁ σ (d n) :=
      div_le_div_of_nonneg_left (pow_nonneg hx_pos.le _) (extGevreyWeight_pos τ₁ σ (d n))
        (extGevreyWeight_mono_tau hτ₁_le (d n))
    calc Real.log (x ^ d n / extGevreyWeight τ σ (d n))
        ≤ Real.log (x ^ d n / extGevreyWeight τ₁ σ (d n)) :=
          Real.log_le_log (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos _ _ _)) hdiv_le
      _ ≤ extAssocFunSubseq τ₁ σ d x :=
          log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ₁_pos hσ d x n
      _ ≤ extAssocFunSubseq τ₁ σ d x + Real.log A :=
          le_add_of_nonneg_right (Real.log_nonneg hA_ge1)
  · let m : ℝ := ((d (n + 1) - d n : ℕ) : ℝ)
    let l : ℝ := ((p - d n : ℕ) : ℝ)
    let θ' : ℝ := l / m
    let θ : ℝ := 1 - θ'
    have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
    have hl_pos : 0 < l := Nat.cast_pos.mpr (by omega)
    have hθ'_pos : 0 < θ' := div_pos hl_pos hm_pos
    have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one hm_pos).mpr (Nat.cast_lt.mpr (by omega)))
    have hθ_sum : θ + θ' = 1 := sub_add_cancel 1 θ'
    have hp_conv : θ * (d n : ℝ) + θ' * (d (n + 1) : ℝ) = (p : ℝ) := by
      have hsub1 : ((d (n + 1) - d n : ℕ) : ℝ) = (d (n + 1) : ℝ) - (d n : ℝ) :=
        Nat.cast_sub (by omega)
      have hsub2 : ((p - d n : ℕ) : ℝ) = (p : ℝ) - (d n : ℝ) := Nat.cast_sub hdn_le
      have hne : (d (n + 1) : ℝ) - (d n : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (by omega : d n < d (n + 1))))
      dsimp only [θ, θ', l, m]
      rw [hsub1, hsub2]
      field_simp [hne]
      ring
    have hpσ_le : (p : ℝ) ^ σ ≤ θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ := by
      have hconv := convexOn_rpow hσ.le
      have h1 := hconv.2 (mem_Ici.mpr (Nat.cast_nonneg (d n)))
        (mem_Ici.mpr (Nat.cast_nonneg (d (n + 1)))) hθ_pos.le hθ'_pos.le hθ_sum
      simpa only [smul_eq_mul, hp_conv] using h1
    have hdn_pos : 1 ≤ d n := hd.one_le_of_pos hn
    have hdn1_pos : 1 ≤ d (n + 1) := hd.one_le_of_pos (by omega)
    have hp1 : 1 ≤ p := (lt_of_le_of_lt hdn_pos hdn_lt).le
    have hdn_rpos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr hdn_pos
    have hdn1_rpos : (0 : ℝ) < (d (n + 1) : ℝ) := Nat.cast_pos.mpr hdn1_pos
    have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    have hdn_le_dn1 : (d n : ℝ) ≤ (d (n + 1) : ℝ) := Nat.cast_le.mpr (by omega)
    have hdn1_le_Lp : (d (n + 1) : ℝ) ≤ L * (p : ℝ) :=
      (hd.succ_le_mul hn).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdn_lt.le) hL_pos.le)
    have hconv_exp : θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ ≤ (L * (p : ℝ)) ^ σ := by
      calc θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ
          ≤ θ * (d (n + 1) : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ := by gcongr
        _ = (d (n + 1) : ℝ) ^ σ := by dsimp [θ]; ring
        _ ≤ (L * (p : ℝ)) ^ σ := Real.rpow_le_rpow hdn1_rpos.le hdn1_le_Lp hσ_pos.le
    have hw_interp :
        (extGevreyWeight τ₂ σ (d n)) ^ θ * (extGevreyWeight τ₂ σ (d (n + 1))) ^ θ' ≤
          h ^ ((p : ℝ) ^ σ) * extGevreyWeight τ σ p := by
      rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, extGevreyWeight_eq_exp,
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
        Real.rpow_def_of_pos hh_pos, ← Real.exp_add, Real.exp_le_exp, ← hτ₂_mul]
      calc τ₂ * (d n : ℝ) ^ σ * Real.log (d n : ℝ) * θ +
            τ₂ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ) * θ'
          = θ * (τ₂ * (d n : ℝ) ^ σ * Real.log (d n : ℝ)) +
              θ' * (τ₂ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) := by ring
        _ ≤ θ * (τ₂ * (d n : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) +
              θ' * (τ₂ * (d (n + 1) : ℝ) ^ σ * Real.log (d (n + 1) : ℝ)) := by
            have hlog1 : Real.log (d n : ℝ) ≤ Real.log (d (n + 1) : ℝ) :=
              Real.log_le_log hdn_rpos hdn_le_dn1
            gcongr
        _ = τ₂ * (θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ) *
              Real.log (d (n + 1) : ℝ) := by ring
        _ ≤ τ₂ * (L * (p : ℝ)) ^ σ * Real.log (L * (p : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hconv_exp hτ₂_pos.le)
              (Real.log_le_log hdn1_rpos hdn1_le_Lp) (Real.log_natCast_nonneg (d (n + 1)))
              (by positivity)
        _ = τ₂ * (L ^ σ * (p : ℝ) ^ σ) * (Real.log L + Real.log (p : ℝ)) := by
            rw [Real.mul_rpow hL_pos.le hp_rpos.le, Real.log_mul hL_pos.ne' hp_rpos.ne']
        _ = Real.log h * (p : ℝ) ^ σ + (τ₂ * L ^ σ) * (p : ℝ) ^ σ * Real.log (p : ℝ) := by
            dsimp [h]; rw [Real.log_rpow hL_pos]; ring
    have hxp_eq : x ^ p = (x ^ d n) ^ θ * (x ^ d (n + 1)) ^ θ' := by
      rw [← Real.rpow_natCast x (d n), ← Real.rpow_natCast x (d (n + 1)),
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos,
        show (d n : ℝ) * θ + (d (n + 1) : ℝ) * θ' =
          θ * (d n : ℝ) + θ' * (d (n + 1) : ℝ) by ring,
        hp_conv, Real.rpow_natCast]
    have hhp_le : h ^ ((p : ℝ) ^ σ) ≤
        (h ^ ((d n : ℝ) ^ σ)) ^ θ * (h ^ ((d (n + 1) : ℝ) ^ σ)) ^ θ' := by
      calc h ^ ((p : ℝ) ^ σ)
          ≤ h ^ (θ * (d n : ℝ) ^ σ + θ' * (d (n + 1) : ℝ) ^ σ) :=
            Real.rpow_le_rpow_of_exponent_le hh_gt1.le hpσ_le
        _ = (h ^ ((d n : ℝ) ^ σ)) ^ θ * (h ^ ((d (n + 1) : ℝ) ^ σ)) ^ θ' := by
            rw [Real.rpow_add hh_pos, ← Real.rpow_mul hh_pos.le, ← Real.rpow_mul hh_pos.le]
            ring_nf
    have habs_n : h ^ ((d n : ℝ) ^ σ) / extGevreyWeight τ₂ σ (d n) ≤
        A / extGevreyWeight τ₁ σ (d n) := by
      rw [div_le_div_iff₀ (extGevreyWeight_pos _ _ _) (extGevreyWeight_pos _ _ _), ← hτ₁_half]
      exact (rpow_mul_extGevreyWeight_half_le hh_pos hτ₂_pos hσ (d n)).trans_eq (by ring)
    have habs_n1 : h ^ ((d (n + 1) : ℝ) ^ σ) / extGevreyWeight τ₂ σ (d (n + 1)) ≤
        A / extGevreyWeight τ₁ σ (d (n + 1)) := by
      rw [div_le_div_iff₀ (extGevreyWeight_pos _ _ _) (extGevreyWeight_pos _ _ _), ← hτ₁_half]
      exact (rpow_mul_extGevreyWeight_half_le hh_pos hτ₂_pos hσ (d (n + 1))).trans_eq (by ring)
    have hwn_pos : 0 < extGevreyWeight τ₂ σ (d n) := extGevreyWeight_pos _ _ _
    have hwn1_pos : 0 < extGevreyWeight τ₂ σ (d (n + 1)) := extGevreyWeight_pos _ _ _
    have hw1n_pos : 0 < extGevreyWeight τ₁ σ (d n) := extGevreyWeight_pos _ _ _
    have hw1n1_pos : 0 < extGevreyWeight τ₁ σ (d (n + 1)) := extGevreyWeight_pos _ _ _
    have hh_dn_nn : 0 ≤ h ^ ((d n : ℝ) ^ σ) := Real.rpow_nonneg hh_pos.le _
    have hh_dn1_nn : 0 ≤ h ^ ((d (n + 1) : ℝ) ^ σ) := Real.rpow_nonneg hh_pos.le _
    have hratio_le : x ^ p / extGevreyWeight τ σ p ≤
        A * ((x ^ d n / extGevreyWeight τ₁ σ (d n)) ^ θ *
          (x ^ d (n + 1) / extGevreyWeight τ₁ σ (d (n + 1))) ^ θ') := by
      have h1 : x ^ p / extGevreyWeight τ σ p ≤
          x ^ p * h ^ ((p : ℝ) ^ σ) /
            ((extGevreyWeight τ₂ σ (d n)) ^ θ * (extGevreyWeight τ₂ σ (d (n + 1))) ^ θ') := by
        rw [div_le_div_iff₀ (extGevreyWeight_pos _ _ _)
          (mul_pos (Real.rpow_pos_of_pos hwn_pos _) (Real.rpow_pos_of_pos hwn1_pos _))]
        calc x ^ p * ((extGevreyWeight τ₂ σ (d n)) ^ θ * (extGevreyWeight τ₂ σ (d (n + 1))) ^ θ')
            ≤ x ^ p * (h ^ ((p : ℝ) ^ σ) * extGevreyWeight τ σ p) :=
              mul_le_mul_of_nonneg_left hw_interp (pow_nonneg hx_pos.le _)
          _ = x ^ p * h ^ ((p : ℝ) ^ σ) * extGevreyWeight τ σ p := by ring
      have h2 : x ^ p * h ^ ((p : ℝ) ^ σ) /
            ((extGevreyWeight τ₂ σ (d n)) ^ θ * (extGevreyWeight τ₂ σ (d (n + 1))) ^ θ') ≤
          (x ^ d n * (h ^ ((d n : ℝ) ^ σ) / extGevreyWeight τ₂ σ (d n))) ^ θ *
            (x ^ d (n + 1) * (h ^ ((d (n + 1) : ℝ) ^ σ) / extGevreyWeight τ₂ σ (d (n + 1)))) ^
              θ' := by
        rw [Real.mul_rpow (pow_nonneg hx_pos.le _) (div_nonneg hh_dn_nn hwn_pos.le),
          Real.mul_rpow (pow_nonneg hx_pos.le _) (div_nonneg hh_dn1_nn hwn1_pos.le),
          Real.div_rpow hh_dn_nn hwn_pos.le,
          Real.div_rpow hh_dn1_nn hwn1_pos.le]
        have hrew : ((x ^ d n) ^ θ * ((h ^ ((d n : ℝ) ^ σ)) ^ θ /
              (extGevreyWeight τ₂ σ (d n)) ^ θ)) *
            ((x ^ d (n + 1)) ^ θ' * ((h ^ ((d (n + 1) : ℝ) ^ σ)) ^ θ' /
              (extGevreyWeight τ₂ σ (d (n + 1))) ^ θ')) =
            ((x ^ d n) ^ θ * (x ^ d (n + 1)) ^ θ') *
              ((h ^ ((d n : ℝ) ^ σ)) ^ θ * (h ^ ((d (n + 1) : ℝ) ^ σ)) ^ θ') /
              ((extGevreyWeight τ₂ σ (d n)) ^ θ * (extGevreyWeight τ₂ σ (d (n + 1))) ^ θ') := by
          ring
        rw [hrew, ← hxp_eq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhp_le (pow_nonneg hx_pos.le _))
          (mul_nonneg (Real.rpow_nonneg hwn_pos.le _) (Real.rpow_nonneg hwn1_pos.le _))
      have h3 : (x ^ d n * (h ^ ((d n : ℝ) ^ σ) / extGevreyWeight τ₂ σ (d n))) ^ θ *
            (x ^ d (n + 1) * (h ^ ((d (n + 1) : ℝ) ^ σ) / extGevreyWeight τ₂ σ (d (n + 1)))) ^
              θ' ≤
          (x ^ d n * (A / extGevreyWeight τ₁ σ (d n))) ^ θ *
            (x ^ d (n + 1) * (A / extGevreyWeight τ₁ σ (d (n + 1)))) ^ θ' :=
        mul_le_mul
          (Real.rpow_le_rpow (mul_nonneg (pow_nonneg hx_pos.le _) (div_nonneg hh_dn_nn hwn_pos.le))
            (mul_le_mul_of_nonneg_left habs_n (pow_nonneg hx_pos.le _)) hθ_pos.le)
          (Real.rpow_le_rpow
            (mul_nonneg (pow_nonneg hx_pos.le _) (div_nonneg hh_dn1_nn hwn1_pos.le))
            (mul_le_mul_of_nonneg_left habs_n1 (pow_nonneg hx_pos.le _)) hθ'_pos.le)
          (Real.rpow_nonneg
            (mul_nonneg (pow_nonneg hx_pos.le _) (div_nonneg hh_dn1_nn hwn1_pos.le)) _)
          (Real.rpow_nonneg
            (mul_nonneg (pow_nonneg hx_pos.le _) (div_nonneg hA_pos.le hw1n_pos.le)) _)
      have h4 : (x ^ d n * (A / extGevreyWeight τ₁ σ (d n))) ^ θ *
            (x ^ d (n + 1) * (A / extGevreyWeight τ₁ σ (d (n + 1)))) ^ θ' =
          A * ((x ^ d n / extGevreyWeight τ₁ σ (d n)) ^ θ *
            (x ^ d (n + 1) / extGevreyWeight τ₁ σ (d (n + 1))) ^ θ') := by
        have hA_pow : A ^ θ * A ^ θ' = A := by
          rw [← Real.rpow_add hA_pos, hθ_sum, Real.rpow_one]
        rw [← mul_div_assoc, ← mul_div_assoc,
          show x ^ d n * A / extGevreyWeight τ₁ σ (d n) =
            A * (x ^ d n / extGevreyWeight τ₁ σ (d n)) by ring,
          show x ^ d (n + 1) * A / extGevreyWeight τ₁ σ (d (n + 1)) =
            A * (x ^ d (n + 1) / extGevreyWeight τ₁ σ (d (n + 1))) by ring,
          Real.mul_rpow hA_pos.le (div_nonneg (pow_nonneg hx_pos.le _) hw1n_pos.le),
          Real.mul_rpow hA_pos.le (div_nonneg (pow_nonneg hx_pos.le _) hw1n1_pos.le)]
        calc A ^ θ * (x ^ d n / extGevreyWeight τ₁ σ (d n)) ^ θ *
              (A ^ θ' * (x ^ d (n + 1) / extGevreyWeight τ₁ σ (d (n + 1))) ^ θ')
            = (A ^ θ * A ^ θ') * ((x ^ d n / extGevreyWeight τ₁ σ (d n)) ^ θ *
                (x ^ d (n + 1) / extGevreyWeight τ₁ σ (d (n + 1))) ^ θ') := by ring
          _ = A * ((x ^ d n / extGevreyWeight τ₁ σ (d n)) ^ θ *
                (x ^ d (n + 1) / extGevreyWeight τ₁ σ (d (n + 1))) ^ θ') := by rw [hA_pow]
      exact h1.trans (h2.trans (h3.trans_eq h4))
    have hq_n_pos : 0 < x ^ d n / extGevreyWeight τ₁ σ (d n) :=
      div_pos (pow_pos hx_pos _) hw1n_pos
    have hq_n1_pos : 0 < x ^ d (n + 1) / extGevreyWeight τ₁ σ (d (n + 1)) :=
      div_pos (pow_pos hx_pos _) hw1n1_pos
    have hlog := Real.log_le_log (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos _ _ _)) hratio_le
    rw [Real.log_mul hA_pos.ne'
          (mul_pos (Real.rpow_pos_of_pos hq_n_pos _) (Real.rpow_pos_of_pos hq_n1_pos _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hq_n_pos _).ne' (Real.rpow_pos_of_pos hq_n1_pos _).ne',
      Real.log_rpow hq_n_pos, Real.log_rpow hq_n1_pos] at hlog
    have hsub1 := log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ₁_pos hσ d x n
    have hsub2 := log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ₁_pos hσ d x (n + 1)
    calc Real.log (x ^ p / extGevreyWeight τ σ p)
        ≤ Real.log A + (θ * Real.log (x ^ d n / extGevreyWeight τ₁ σ (d n)) +
            θ' * Real.log (x ^ d (n + 1) / extGevreyWeight τ₁ σ (d (n + 1)))) := hlog
      _ ≤ Real.log A + (θ * extAssocFunSubseq τ₁ σ d x +
            θ' * extAssocFunSubseq τ₁ σ d x) := by gcongr
      _ = extAssocFunSubseq τ₁ σ d x + Real.log A := by
          have : θ * extAssocFunSubseq τ₁ σ d x + θ' * extAssocFunSubseq τ₁ σ d x =
              (θ + θ') * extAssocFunSubseq τ₁ σ d x := by ring
          rw [this, hθ_sum, one_mul]; ring

/-- **Lemma 4.5 (`\label{15ekv}`, `\label{associated_gap}`)**: for `σ > 1`, `τ > 0`, and any
lacunary sequence `d` satisfying `\eqref{firstcondition}` (`d 0 = 0`), there exists `C₁ ≥ 0`
(depending only on `σ`, `τ`, `L`, and `d 1`) such that for all `x ≥ 0`:
`T_{τ,σ,(d_n)}(x) ≤ T_{τ,σ}(x) ≤ T_{τ / (2 * L^σ), σ, (d_n)}(x) + C₁`. -/
theorem extAssocFun_le_extAssocFunSubseq_add {σ τ L : ℝ} (hσ : 1 < σ) (hτ : 0 < τ)
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthZero d L) :
    ∃ C₁ ≥ (0 : ℝ), ∀ x : ℝ, 0 ≤ x →
      extAssocFunSubseq τ σ d x ≤ extAssocFun τ σ x ∧
        extAssocFun τ σ x ≤ extAssocFunSubseq (τ / (2 * L ^ σ)) σ d x + C₁ := by
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  let τ₁ : ℝ := τ / (2 * L ^ σ)
  have hτ₁_pos : 0 < τ₁ := div_pos hτ (by positivity)
  let A : ℝ := extGevreyAbsorbConst (L ^ ((τ / L ^ σ) * L ^ σ)) (τ / L ^ σ) σ
  have hA_ge1 : 1 ≤ A := one_le_extGevreyAbsorbConst
    (Real.rpow_pos_of_pos hL_pos _).le (div_pos hτ (by positivity)).le hσ_pos.le
  let C₁ : ℝ := Real.log A + Real.log (extGevreyWeight τ₁ σ (d 1))
  have hC₁_nn : 0 ≤ C₁ := add_nonneg (Real.log_nonneg hA_ge1)
    (Real.log_nonneg (one_le_extGevreyWeight hτ₁_pos.le σ (d 1)))
  refine ⟨C₁, hC₁_nn, fun x hx ↦ ⟨extAssocFunSubseq_le_extAssocFun hτ hσ d hx, ?_⟩⟩
  by_cases hx1 : x ≤ 1
  · rw [extAssocFun_eq_zero_of_le_one hτ.le σ hx1,
      extAssocFunSubseq_eq_zero_of_le_one hτ₁_pos.le σ hd.zero_eq hx hx1, zero_add]
    exact hC₁_nn
  · push Not at hx1
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    rw [extAssocFun_def, ite_eq_right hx_pos.not_ge]
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun p ↦ ?_)
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [pow_zero, extGevreyWeight_zero, div_one, Real.log_one]
      exact add_nonneg (extAssocFunSubseq_nonneg hτ₁_pos hσ hd.zero_eq x) hC₁_nn
    · rcases exists_lacunaryZero_bracket hd (Nat.pos_of_ne_zero hp0) with
        ⟨_, hp_lt⟩ | ⟨n, hn, hdn_le, hp_lt⟩
      · have hle_d1 : x ^ p / extGevreyWeight τ σ p ≤
            extGevreyWeight τ₁ σ (d 1) * (x ^ d 1 / extGevreyWeight τ₁ σ (d 1)) := by
          rw [mul_div_cancel₀ _ (extGevreyWeight_ne_zero _ _ _)]
          exact (div_le_self (pow_nonneg hx_pos.le _) (one_le_extGevreyWeight hτ.le σ p)).trans
            (pow_le_pow_right₀ hx1.le hp_lt.le)
        have hlog := Real.log_le_log (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos _ _ _)) hle_d1
        rw [Real.log_mul (extGevreyWeight_ne_zero _ _ _)
          (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos _ _ _)).ne'] at hlog
        have hsub := log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ₁_pos hσ d x 1
        linarith [Real.log_nonneg hA_ge1]
      · exact (log_pow_div_le_extAssocFunSubseq_bracket hτ hσ hd hn hdn_le hp_lt hx1).trans
          (by dsimp [C₁]; linarith [Real.log_nonneg (one_le_extGevreyWeight hτ₁_pos.le σ (d 1))])

/-- Positive-indexed variant of Lemma 4.5 (`1 ≤ d 0`, as written in `novo.tex:813`): the upper
bound `T_{τ,σ}(x) ≤ T_{τ / (2 * L^σ), σ, (d_n)}(x) + C₁` holds for all `x ≥ 1`. -/
theorem extAssocFun_le_extAssocFunSubseq_add_of_pos {σ τ L : ℝ} (hσ : 1 < σ) (hτ : 0 < τ)
    {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L) :
    ∃ C₁ ≥ (0 : ℝ), ∀ x : ℝ, 1 ≤ x →
      extAssocFunSubseq τ σ d x ≤ extAssocFun τ σ x ∧
        extAssocFun τ σ x ≤ extAssocFunSubseq (τ / (2 * L ^ σ)) σ d x + C₁ := by
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  let d₀ : ℕ → ℕ := fun n ↦ if n = 0 then 0 else d (n - 1)
  have hd₀ : HasLacunaryGrowthZero d₀ L := by
    refine ⟨strictMono_nat_of_lt_succ fun n ↦ ?_, ?_, rfl, hL, fun n hn ↦ ?_⟩
    · cases n with
      | zero =>
        simp only [d₀, ↓reduceIte, Nat.sub_self]
        exact hd.one_le 0
      | succ k =>
        simp only [d₀, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact hd.strictMono (Nat.lt_succ_self k)
    · exact (tendsto_add_atTop_iff_nat 1).mp (by simpa [d₀] using hd.tendsto_atTop)
    · have hn0 : n ≠ 0 := by omega
      have hn1 : n + 1 ≠ 0 := by omega
      simp only [d₀, hn0, hn1, ↓reduceIte, Nat.add_sub_cancel]
      have hsucc : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hsucc]
      exact hd.ratio_le (n - 1)
  let τ₁ : ℝ := τ / (2 * L ^ σ)
  have hτ₁_pos : 0 < τ₁ := div_pos hτ (by positivity)
  let A : ℝ := extGevreyAbsorbConst (L ^ ((τ / L ^ σ) * L ^ σ)) (τ / L ^ σ) σ
  have hA_ge1 : 1 ≤ A := one_le_extGevreyAbsorbConst
    (Real.rpow_pos_of_pos hL_pos _).le (div_pos hτ (by positivity)).le hσ_pos.le
  let C₁ : ℝ := Real.log A + Real.log (extGevreyWeight τ₁ σ (d 0))
  have hC₁_nn : 0 ≤ C₁ := add_nonneg (Real.log_nonneg hA_ge1)
    (Real.log_nonneg (one_le_extGevreyWeight hτ₁_pos.le σ (d 0)))
  refine ⟨C₁, hC₁_nn, fun x hx1 ↦ ⟨extAssocFunSubseq_le_extAssocFun hτ hσ d (by linarith), ?_⟩⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
  · rw [extAssocFun_eq_zero_of_le_one hτ.le σ le_rfl]
    have h0 : Real.log ((1 : ℝ) ^ d 0 / extGevreyWeight τ₁ σ (d 0)) =
        -Real.log (extGevreyWeight τ₁ σ (d 0)) := by
      simp [Real.log_inv]
    have hsub := log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ₁_pos hσ d 1 0
    linarith [Real.log_nonneg hA_ge1]
  · have hsub_le : extAssocFunSubseq τ₁ σ d₀ x ≤
        extAssocFunSubseq τ₁ σ d x + Real.log (extGevreyWeight τ₁ σ (d 0)) := by
      refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun k ↦ ?_)
      by_cases hk0 : k = 0
      · subst hk0
        simp only [d₀, ↓reduceIte, pow_zero, extGevreyWeight_zero, div_one, Real.log_one]
        have h1_le : 1 / extGevreyWeight τ₁ σ (d 0) ≤ x ^ d 0 / extGevreyWeight τ₁ σ (d 0) :=
          div_le_div_of_nonneg_right (one_le_pow₀ hx1) (extGevreyWeight_pos _ _ _).le
        have hlog0 : -Real.log (extGevreyWeight τ₁ σ (d 0)) ≤
            Real.log (x ^ d 0 / extGevreyWeight τ₁ σ (d 0)) := by
          rw [← Real.log_inv, inv_eq_one_div]
          exact Real.log_le_log (one_div_pos.mpr (extGevreyWeight_pos _ _ _)) h1_le
        have hsub0 := log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ₁_pos hσ d x 0
        linarith
      · have hd₀k : d₀ k = d (k - 1) := by simp [d₀, hk0]
        rw [hd₀k]
        exact (log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ₁_pos hσ d x (k - 1)).trans
          (le_add_of_nonneg_right (Real.log_nonneg (one_le_extGevreyWeight hτ₁_pos.le σ (d 0))))
    rw [extAssocFun_def, ite_eq_right hx_pos.not_ge]
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun p ↦ ?_)
    by_cases hp_lt : p < d 0
    · have hle_d0 : x ^ p / extGevreyWeight τ σ p ≤
          extGevreyWeight τ₁ σ (d 0) * (x ^ d 0 / extGevreyWeight τ₁ σ (d 0)) := by
        rw [mul_div_cancel₀ _ (extGevreyWeight_ne_zero _ _ _)]
        exact (div_le_self (pow_nonneg hx_pos.le _) (one_le_extGevreyWeight hτ.le σ p)).trans
          (pow_le_pow_right₀ hx1 hp_lt.le)
      have hlog := Real.log_le_log (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos _ _ _)) hle_d0
      rw [Real.log_mul (extGevreyWeight_ne_zero _ _ _)
        (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos _ _ _)).ne'] at hlog
      have hsub := log_pow_div_extGevreyWeight_le_extAssocFunSubseq hτ₁_pos hσ d x 0
      linarith [Real.log_nonneg hA_ge1]
    · push Not at hp_lt
      obtain ⟨n, hdn_le, hp_lt'⟩ := exists_lacunary_bracket hd hp_lt
      have hb := log_pow_div_le_extAssocFunSubseq_bracket hτ hσ hd₀ (by omega : 1 ≤ n + 1)
        (by simpa [d₀] using hdn_le) (by simpa [d₀] using hp_lt') hx_gt1
      linarith

/-- Counterexample on `[0, 1]` when `d 0 ≥ 1` (`HasLacunaryGrowthPos d L`, as literally stated
in `novo.tex:813`): `extAssocFun τ σ x ≤ extAssocFunSubseq τ₁ σ d x + C₁` fails for `x ∈ (0, 1)`
sufficiently close to `0`. -/
theorem not_extAssocFun_le_extAssocFunSubseq_add_on_Icc_zero_one_of_pos {σ τ L : ℝ}
    (hτ : 0 < τ) {d : ℕ → ℕ} (hd : HasLacunaryGrowthPos d L) :
    ¬ ∃ τ₁ > (0 : ℝ), ∃ C₁ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      extAssocFun τ σ x ≤ extAssocFunSubseq τ₁ σ d x + C₁ := by
  rintro ⟨τ₁, hτ₁, C₁, hbound⟩
  let x : ℝ := min (1 / 2) (Real.exp (-|C₁| - 2))
  have hx_pos : 0 < x := lt_min (by norm_num) (Real.exp_pos _)
  have hx_lt1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_pos.le, hx_lt1.le⟩
  have hT_zero : extAssocFun τ σ x = 0 := extAssocFun_eq_zero_of_le_one hτ.le σ hx_lt1.le
  have hsub_le_log : extAssocFunSubseq τ₁ σ d x ≤ Real.log x := by
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun n ↦ ?_)
    have hdn : 1 ≤ d n := hd.one_le n
    have hpow_le_x : x ^ d n ≤ x := by
      have hsplit : d n = (d n - 1) + 1 := by omega
      rw [hsplit, pow_succ]
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hx_pos.le hx_lt1.le) hx_pos.le
    have hdiv_le : x ^ d n / extGevreyWeight τ₁ σ (d n) ≤ x :=
      (div_le_self (pow_nonneg hx_pos.le _) (one_le_extGevreyWeight hτ₁.le σ (d n))).trans
        hpow_le_x
    exact Real.log_le_log (div_pos (pow_pos hx_pos _) (extGevreyWeight_pos _ _ _)) hdiv_le
  have hlog_lt : Real.log x < -|C₁| - 1 := by
    calc Real.log x
        ≤ Real.log (Real.exp (-|C₁| - 2)) := Real.log_le_log hx_pos (min_le_right _ _)
      _ = -|C₁| - 2 := Real.log_exp _
      _ < -|C₁| - 1 := by linarith
  have hcontra := hbound x hx_mem
  rw [hT_zero] at hcontra
  linarith [neg_le_neg (le_abs_self C₁)]

/-- Boundedness of `x ↦ ‖f x‖ * exp (T_{τ₀,σ,(d_n)}(|x|))` along a lacunary sequence `d`
(`d 0 = 0`) implies boundedness of `x ↦ ‖f x‖ * exp (T_{2 * τ₀ * L^σ, σ}(|x|))`. -/
theorem bddAbove_mul_exp_extAssocFun_of_subseq {σ τ₀ L C₀ : ℝ} (hσ : 1 < σ) (hτ₀ : 0 < τ₀)
    (hC₀ : 0 < C₀) {d : ℕ → ℕ} (hd : HasLacunaryGrowthZero d L) (f : ℝ → ℂ)
    (hbd : ∀ x : ℝ, ‖f x‖ * Real.exp (extAssocFunSubseq τ₀ σ d |x|) ≤ C₀) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, ‖f x‖ * Real.exp (extAssocFun (interpTau σ τ₀ L) σ |x|) ≤ C := by
  have hL : 1 < L := hd.one_lt_ratio
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hτ_pos : 0 < interpTau σ τ₀ L := interpTau_pos hτ₀ hL_pos
  obtain ⟨C₁, _, hcomp⟩ := extAssocFun_le_extAssocFunSubseq_add hσ hτ_pos hd
  have htau_div : interpTau σ τ₀ L / (2 * L ^ σ) = τ₀ := by
    rw [interpTau_def]; field_simp [(Real.rpow_pos_of_pos hL_pos σ).ne']
  refine ⟨C₀ * Real.exp C₁, mul_pos hC₀ (Real.exp_pos C₁), fun x ↦ ?_⟩
  have hT := (hcomp |x| (abs_nonneg x)).2
  rw [htau_div] at hT
  calc ‖f x‖ * Real.exp (extAssocFun (interpTau σ τ₀ L) σ |x|)
      ≤ ‖f x‖ * Real.exp (extAssocFunSubseq τ₀ σ d |x| + C₁) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hT) (norm_nonneg _)
    _ = (‖f x‖ * Real.exp (extAssocFunSubseq τ₀ σ d |x|)) * Real.exp C₁ := by
        rw [Real.exp_add]; ring
    _ ≤ C₀ * Real.exp C₁ :=
        mul_le_mul_of_nonneg_right (hbd x) (Real.exp_pos C₁).le

/-! ### Five-way lacunary characterizations (Theorems 4.6 and 4.7) -/

/-- **Theorem 4.6 (`\label{conditions gap}`)**: five-way lacunary characterization of the Roumieu
extended Gelfand–Shilov space
$\mathcal{S}_{\{\mathcal{M}_\sigma\}}^{\{\mathcal{M}_\sigma\}}(\mathbb{R})$
for `σ > 1` and `φ ∈ C^∞(ℝ)`. -/
theorem memExtGSRoumieu_lacunary_tfae {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    List.TFAE
      [ MemExtGSRoumieu σ φ,
        ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
          ∃ τ > 0, ∃ C > 0,
            (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
            (∀ m : ℕ, ∀ x : ℝ, ‖iteratedDeriv (β m) φ x‖ ≤ C * extGevreyWeight τ σ (β m)),
        ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
          ∃ τ > 0, ∃ C > 0,
            (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
            (∀ m : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ (β m) * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ (β m)),
        Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
          ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
            ∃ τ > 0, ∃ C > 0,
              (∀ n : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv (α n) (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
              (∀ m : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ (β m) * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ (β m)),
        ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
          ∃ τ > 0, ∃ C > 0,
            (∀ x : ℝ, ‖φ x‖ * Real.exp (extAssocFunSubseq τ σ α |x|) ≤ C) ∧
            (∀ ξ : ℝ, ‖𝓕 φ ξ‖ * Real.exp (extAssocFunSubseq τ σ β |ξ|) ≤ C) ] := by
  let d₂ : ℕ → ℕ := fun n ↦ if n = 0 then 0 else 2 ^ (n - 1)
  have hd₂ : HasLacunaryGrowthZero d₂ 2 := hasLacunaryGrowthZero_zero_two_pow
  tfae_have 1 → 2 := by
    intro h1
    obtain ⟨τ, hτ, C, hC, hx, hd⟩ := (memExtGSRoumieu_iff_cond2 hσ hφ).mp h1
    exact ⟨d₂, d₂, 2, hd₂, hd₂, τ, hτ, C, hC, fun n x ↦ hx (d₂ n) x, fun m x ↦ hd (d₂ m) x⟩
  tfae_have 2 → 1 := by
    rintro ⟨α, β, L, hα, hβ, τ, hτ, C, hC, hx, hd⟩
    obtain ⟨C₁, hC₁, hx_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ hC φ hα hx
    obtain ⟨C₂, hC₂, hd_all⟩ := norm_iteratedDeriv_le_of_lacunary hσ hτ hC hφ hβ hd
    have hτ_pos : 0 < interpTau σ τ L := interpTau_pos hτ (zero_lt_one.trans hα.one_lt_ratio)
    rw [memExtGSRoumieu_iff_cond2 hσ hφ]
    refine ⟨interpTau σ τ L, hτ_pos, max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
      fun a x ↦ (hx_all a x).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
        (extGevreyWeight_pos _ _ _).le),
      fun b x ↦ (hd_all b x).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 1 → 3 := by
    intro h1
    obtain ⟨τ, hτ, C, hC, hx, hF⟩ := (memExtGSRoumieu_iff_cond3 hσ hφ).mp h1
    exact ⟨d₂, d₂, 2, hd₂, hd₂, τ, hτ, C, hC, fun n x ↦ hx (d₂ n) x, fun m ξ ↦ hF (d₂ m) ξ⟩
  tfae_have 3 → 1 := by
    rintro ⟨α, β, L, hα, hβ, τ, hτ, C, hC, hx, hF⟩
    obtain ⟨C₁, hC₁, hx_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ hC φ hα hx
    obtain ⟨C₂, hC₂, hF_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ hC (𝓕 φ) hβ hF
    have hτ_pos : 0 < interpTau σ τ L := interpTau_pos hτ (zero_lt_one.trans hα.one_lt_ratio)
    rw [memExtGSRoumieu_iff_cond3 hσ hφ]
    refine ⟨interpTau σ τ L, hτ_pos, max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
      fun a x ↦ (hx_all a x).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
        (extGevreyWeight_pos _ _ _).le),
      fun b ξ ↦ (hF_all b ξ).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 1 → 4 := by
    intro h1
    obtain ⟨hφ_int, hF_cd, τ, hτ, C, hC, hFd, hFx⟩ := (memExtGSRoumieu_iff_cond4 hσ hφ).mp h1
    exact ⟨hφ_int, hF_cd, d₂, d₂, 2, hd₂, hd₂, τ, hτ, C, hC,
      fun n ξ ↦ hFd (d₂ n) ξ, fun m ξ ↦ hFx (d₂ m) ξ⟩
  tfae_have 4 → 1 := by
    rintro ⟨hφ_int, hF_cd, α, β, L, hα, hβ, τ, hτ, C, hC, hFd, hFx⟩
    obtain ⟨C₁, hC₁, hFd_all⟩ := norm_iteratedDeriv_le_of_lacunary hσ hτ hC hF_cd hα hFd
    obtain ⟨C₂, hC₂, hFx_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ hC (𝓕 φ) hβ hFx
    have hτ_pos : 0 < interpTau σ τ L := interpTau_pos hτ (zero_lt_one.trans hα.one_lt_ratio)
    rw [memExtGSRoumieu_iff_cond4 hσ hφ]
    refine ⟨hφ_int, hF_cd, interpTau σ τ L, hτ_pos, max C₁ C₂,
      lt_of_lt_of_le hC₁ (le_max_left _ _),
      fun a ξ ↦ (hFd_all a ξ).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
        (extGevreyWeight_pos _ _ _).le),
      fun b ξ ↦ (hFx_all b ξ).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 3 ↔ 5 := by
    constructor <;> rintro ⟨α, β, L, hα, hβ, τ, hτ, C, hC, h1, h2⟩
    · exact ⟨α, β, L, hα, hβ, τ, hτ, C, hC,
        (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hα.zero_eq φ).mp h1,
        (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hβ.zero_eq (𝓕 φ)).mp h2⟩
    · exact ⟨α, β, L, hα, hβ, τ, hτ, C, hC,
        (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hα.zero_eq φ).mpr h1,
        (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hβ.zero_eq (𝓕 φ)).mpr h2⟩
  tfae_finish

/-- Equivalence between `MemExtGSRoumieu` and lacunary separated spatial/derivative bounds. -/
theorem memExtGSRoumieu_iff_lacunary2 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSRoumieu σ φ ↔
      ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
        ∃ τ > 0, ∃ C > 0,
          (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
          (∀ m : ℕ, ∀ x : ℝ, ‖iteratedDeriv (β m) φ x‖ ≤ C * extGevreyWeight τ σ (β m)) :=
  (memExtGSRoumieu_lacunary_tfae hσ hφ).out 1 2

/-- Equivalence between `MemExtGSRoumieu` and lacunary spatial/Fourier-decay bounds. -/
theorem memExtGSRoumieu_iff_lacunary3 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSRoumieu σ φ ↔
      ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
        ∃ τ > 0, ∃ C > 0,
          (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
          (∀ m : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ (β m) * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ (β m)) :=
  (memExtGSRoumieu_lacunary_tfae hσ hφ).out 1 3

/-- Equivalence between `MemExtGSRoumieu` and lacunary Fourier-side separated bounds. -/
theorem memExtGSRoumieu_iff_lacunary4 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSRoumieu σ φ ↔
      Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
        ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
          ∃ τ > 0, ∃ C > 0,
            (∀ n : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv (α n) (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
            (∀ m : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ (β m) * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ (β m)) :=
  (memExtGSRoumieu_lacunary_tfae hσ hφ).out 1 4

/-- Equivalence between `MemExtGSRoumieu` and subsequence associated-function bounds. -/
theorem memExtGSRoumieu_iff_lacunary5 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSRoumieu σ φ ↔
      ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
        ∃ τ > 0, ∃ C > 0,
          (∀ x : ℝ, ‖φ x‖ * Real.exp (extAssocFunSubseq τ σ α |x|) ≤ C) ∧
          (∀ ξ : ℝ, ‖𝓕 φ ξ‖ * Real.exp (extAssocFunSubseq τ σ β |ξ|) ≤ C) :=
  (memExtGSRoumieu_lacunary_tfae hσ hφ).out 1 5

/-- **Theorem 4.7 (`\label{conditions gap Beurling}`)**: five-way lacunary characterization of the
Beurling extended Gelfand–Shilov space
$\mathcal{S}_{(\mathcal{M}_\sigma)}^{(\mathcal{M}_\sigma)}(\mathbb{R})$ for `σ > 1` and
`φ ∈ C^∞(ℝ)`. -/
theorem memExtGSBeurling_lacunary_tfae {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    List.TFAE
      [ MemExtGSBeurling σ φ,
        ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
          ∀ τ > 0, ∃ C > 0,
            (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
            (∀ m : ℕ, ∀ x : ℝ, ‖iteratedDeriv (β m) φ x‖ ≤ C * extGevreyWeight τ σ (β m)),
        ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
          ∀ τ > 0, ∃ C > 0,
            (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
            (∀ m : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ (β m) * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ (β m)),
        Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
          ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
            ∀ τ > 0, ∃ C > 0,
              (∀ n : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv (α n) (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
              (∀ m : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ (β m) * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ (β m)),
        ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
          ∀ τ > 0, ∃ C > 0,
            (∀ x : ℝ, ‖φ x‖ * Real.exp (extAssocFunSubseq τ σ α |x|) ≤ C) ∧
            (∀ ξ : ℝ, ‖𝓕 φ ξ‖ * Real.exp (extAssocFunSubseq τ σ β |ξ|) ≤ C) ] := by
  let d₂ : ℕ → ℕ := fun n ↦ if n = 0 then 0 else 2 ^ (n - 1)
  have hd₂ : HasLacunaryGrowthZero d₂ 2 := hasLacunaryGrowthZero_zero_two_pow
  tfae_have 1 → 2 := by
    intro h1
    refine ⟨d₂, d₂, 2, hd₂, hd₂, fun τ hτ ↦ ?_⟩
    obtain ⟨C, hC, hx, hd⟩ := (memExtGSBeurling_iff_cond2 hσ hφ).mp h1 τ hτ
    exact ⟨C, hC, fun n x ↦ hx (d₂ n) x, fun m x ↦ hd (d₂ m) x⟩
  tfae_have 2 → 1 := by
    rintro ⟨α, β, L, hα, hβ, hall⟩
    have hL : 1 < L := hα.one_lt_ratio
    have hL_pos : 0 < L := zero_lt_one.trans hL
    rw [memExtGSBeurling_iff_cond2 hσ hφ]
    intro τ hτ
    let τ₀ : ℝ := τ / (2 * L ^ σ)
    have hτ₀ : 0 < τ₀ := div_pos hτ (by positivity)
    have htau_eq : interpTau σ τ₀ L = τ := by
      rw [interpTau_def]; dsimp [τ₀]
      field_simp [(Real.rpow_pos_of_pos hL_pos σ).ne']
    obtain ⟨C, hC, hx, hd⟩ := hall τ₀ hτ₀
    obtain ⟨C₁, hC₁, hx_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ₀ hC φ hα hx
    obtain ⟨C₂, hC₂, hd_all⟩ := norm_iteratedDeriv_le_of_lacunary hσ hτ₀ hC hφ hβ hd
    rw [htau_eq] at hx_all hd_all
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
      fun a x ↦ (hx_all a x).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
        (extGevreyWeight_pos _ _ _).le),
      fun b x ↦ (hd_all b x).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 1 → 3 := by
    intro h1
    refine ⟨d₂, d₂, 2, hd₂, hd₂, fun τ hτ ↦ ?_⟩
    obtain ⟨C, hC, hx, hF⟩ := (memExtGSBeurling_iff_cond3 hσ hφ).mp h1 τ hτ
    exact ⟨C, hC, fun n x ↦ hx (d₂ n) x, fun m ξ ↦ hF (d₂ m) ξ⟩
  tfae_have 3 → 1 := by
    rintro ⟨α, β, L, hα, hβ, hall⟩
    have hL : 1 < L := hα.one_lt_ratio
    have hL_pos : 0 < L := zero_lt_one.trans hL
    rw [memExtGSBeurling_iff_cond3 hσ hφ]
    intro τ hτ
    let τ₀ : ℝ := τ / (2 * L ^ σ)
    have hτ₀ : 0 < τ₀ := div_pos hτ (by positivity)
    have htau_eq : interpTau σ τ₀ L = τ := by
      rw [interpTau_def]; dsimp [τ₀]
      field_simp [(Real.rpow_pos_of_pos hL_pos σ).ne']
    obtain ⟨C, hC, hx, hF⟩ := hall τ₀ hτ₀
    obtain ⟨C₁, hC₁, hx_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ₀ hC φ hα hx
    obtain ⟨C₂, hC₂, hF_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ₀ hC (𝓕 φ) hβ hF
    rw [htau_eq] at hx_all hF_all
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
      fun a x ↦ (hx_all a x).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
        (extGevreyWeight_pos _ _ _).le),
      fun b ξ ↦ (hF_all b ξ).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 1 → 4 := by
    intro h1
    obtain ⟨hφ_int, hF_cd, hall⟩ := (memExtGSBeurling_iff_cond4 hσ hφ).mp h1
    refine ⟨hφ_int, hF_cd, d₂, d₂, 2, hd₂, hd₂, fun τ hτ ↦ ?_⟩
    obtain ⟨C, hC, hFd, hFx⟩ := hall τ hτ
    exact ⟨C, hC, fun n ξ ↦ hFd (d₂ n) ξ, fun m ξ ↦ hFx (d₂ m) ξ⟩
  tfae_have 4 → 1 := by
    rintro ⟨hφ_int, hF_cd, α, β, L, hα, hβ, hall⟩
    have hL : 1 < L := hα.one_lt_ratio
    have hL_pos : 0 < L := zero_lt_one.trans hL
    rw [memExtGSBeurling_iff_cond4 hσ hφ]
    refine ⟨hφ_int, hF_cd, fun τ hτ ↦ ?_⟩
    let τ₀ : ℝ := τ / (2 * L ^ σ)
    have hτ₀ : 0 < τ₀ := div_pos hτ (by positivity)
    have htau_eq : interpTau σ τ₀ L = τ := by
      rw [interpTau_def]; dsimp [τ₀]
      field_simp [(Real.rpow_pos_of_pos hL_pos σ).ne']
    obtain ⟨C, hC, hFd, hFx⟩ := hall τ₀ hτ₀
    obtain ⟨C₁, hC₁, hFd_all⟩ := norm_iteratedDeriv_le_of_lacunary hσ hτ₀ hC hF_cd hα hFd
    obtain ⟨C₂, hC₂, hFx_all⟩ := norm_pow_mul_le_of_lacunary hσ hτ₀ hC (𝓕 φ) hβ hFx
    rw [htau_eq] at hFd_all hFx_all
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
      fun a ξ ↦ (hFd_all a ξ).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
        (extGevreyWeight_pos _ _ _).le),
      fun b ξ ↦ (hFx_all b ξ).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 3 ↔ 5 := by
    constructor <;> rintro ⟨α, β, L, hα, hβ, hall⟩
    · refine ⟨α, β, L, hα, hβ, fun τ hτ ↦ ?_⟩
      obtain ⟨C, hC, h1, h2⟩ := hall τ hτ
      exact ⟨C, hC,
        (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hα.zero_eq φ).mp h1,
        (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hβ.zero_eq (𝓕 φ)).mp h2⟩
    · refine ⟨α, β, L, hα, hβ, fun τ hτ ↦ ?_⟩
      obtain ⟨C, hC, h1, h2⟩ := hall τ hτ
      exact ⟨C, hC,
        (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hα.zero_eq φ).mpr h1,
        (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hβ.zero_eq (𝓕 φ)).mpr h2⟩
  tfae_finish

/-- Equivalence between `MemExtGSBeurling` and lacunary separated spatial/derivative bounds. -/
theorem memExtGSBeurling_iff_lacunary2 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSBeurling σ φ ↔
      ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
        ∀ τ > 0, ∃ C > 0,
          (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
          (∀ m : ℕ, ∀ x : ℝ, ‖iteratedDeriv (β m) φ x‖ ≤ C * extGevreyWeight τ σ (β m)) :=
  (memExtGSBeurling_lacunary_tfae hσ hφ).out 1 2

/-- Equivalence between `MemExtGSBeurling` and lacunary spatial/Fourier-decay bounds. -/
theorem memExtGSBeurling_iff_lacunary3 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSBeurling σ φ ↔
      ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
        ∀ τ > 0, ∃ C > 0,
          (∀ n : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ (α n) * φ x‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
          (∀ m : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ (β m) * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ (β m)) :=
  (memExtGSBeurling_lacunary_tfae hσ hφ).out 1 3

/-- Equivalence between `MemExtGSBeurling` and lacunary Fourier-side separated bounds. -/
theorem memExtGSBeurling_iff_lacunary4 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSBeurling σ φ ↔
      Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
        ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
          ∀ τ > 0, ∃ C > 0,
            (∀ n : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv (α n) (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ (α n)) ∧
            (∀ m : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ (β m) * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ (β m)) :=
  (memExtGSBeurling_lacunary_tfae hσ hφ).out 1 4

/-- Equivalence between `MemExtGSBeurling` and subsequence associated-function bounds. -/
theorem memExtGSBeurling_iff_lacunary5 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSBeurling σ φ ↔
      ∃ α β : ℕ → ℕ, ∃ L : ℝ, HasLacunaryGrowthZero α L ∧ HasLacunaryGrowthZero β L ∧
        ∀ τ > 0, ∃ C > 0,
          (∀ x : ℝ, ‖φ x‖ * Real.exp (extAssocFunSubseq τ σ α |x|) ≤ C) ∧
          (∀ ξ : ℝ, ‖𝓕 φ ξ‖ * Real.exp (extAssocFunSubseq τ σ β |ξ|) ≤ C) :=
  (memExtGSBeurling_lacunary_tfae hσ hφ).out 1 5

/-! ### Concrete non-vacuity witness -/

/-- Concrete non-vacuity witness for Theorems 4.3, 4.4, 4.6, and 4.7: along the lacunary sequence
`d n = if n = 0 then 0 else 2 ^ (n - 1)` (`L = 2`), the normalized Gaussian `gaussianPi` satisfies
all Beurling and Roumieu lacunary joint power-derivative bounds as well as the subsequence
associated-function decay bounds for every `σ > 1`. -/
theorem gaussianPi_lacunary_witness {σ : ℝ} (hσ : 1 < σ) :
    let d : ℕ → ℕ := fun n ↦ if n = 0 then 0 else 2 ^ (n - 1)
    HasLacunaryGrowthZero d 2 ∧
      (∀ τ₀ > 0, ∃ C₀ > 0, ∀ m n : ℕ, ∀ x : ℝ,
        ‖(x : ℂ) ^ (d n) * iteratedDeriv (d m) gaussianPi x‖ ≤
          C₀ * extGevreyWeight τ₀ σ (d n) * extGevreyWeight τ₀ σ (d m)) ∧
      (∀ τ > 0, ∃ C > 0,
        (∀ x : ℝ, ‖gaussianPi x‖ * Real.exp (extAssocFunSubseq τ σ d |x|) ≤ C) ∧
        (∀ ξ : ℝ, ‖𝓕 gaussianPi ξ‖ * Real.exp (extAssocFunSubseq τ σ d |ξ|) ≤ C)) ∧
      MemExtGSBeurling σ gaussianPi ∧ MemExtGSRoumieu σ gaussianPi := by
  intro d
  have hd : HasLacunaryGrowthZero d 2 := hasLacunaryGrowthZero_zero_two_pow
  have hbeurl : MemExtGSBeurling σ gaussianPi := gaussianPi_memExtGSBeurling hσ
  refine ⟨hd, ?_, ?_, hbeurl, gaussianPi_memExtGSRoumieu hσ⟩
  · intro τ₀ hτ₀
    obtain ⟨C₀, hC₀, hbd⟩ := hbeurl.2 τ₀ hτ₀
    exact ⟨C₀, hC₀, fun m n x ↦ hbd (d n) (d m) x⟩
  · intro τ hτ
    obtain ⟨C, hC, hbd⟩ := hbeurl.2 τ hτ
    have hx_sub : ∀ n : ℕ, ∀ x : ℝ,
        ‖(x : ℂ) ^ (d n) * gaussianPi x‖ ≤ C * extGevreyWeight τ σ (d n) := fun n x ↦ by
      simpa using hbd (d n) 0 x
    have hF_sub : ∀ n : ℕ, ∀ ξ : ℝ,
        ‖(ξ : ℂ) ^ (d n) * 𝓕 gaussianPi ξ‖ ≤ C * extGevreyWeight τ σ (d n) := by
      rw [fourier_gaussianPi]
      exact hx_sub
    exact ⟨C, hC,
      (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hd.zero_eq gaussianPi).mp
        hx_sub,
      (forall_norm_pow_subseq_le_iff_mul_exp_extAssocFunSubseq hτ hσ hC hd.zero_eq
        (𝓕 gaussianPi)).mp hF_sub⟩

end Papers.arxiv_2609_06258.ExtGevrey
