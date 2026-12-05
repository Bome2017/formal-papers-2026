module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente and Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495 (MHMP_full.tex), https://arxiv.org/abs/2608.27495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2608_27495.GammaRatioAndConvolution

import Mathlib.Topology.MetricSpace.Algebra

/-!
# Higher-Order Mehler--Heine Formulas for Classical Charlier and Meixner Families

This module formalizes Section 3 of `arXiv:2608.27495`: the unified family data `DiscreteFamily`,
`discreteFamilyKappa`, `discreteFamilyRho`, `discreteFamilyPhi`, and `discreteFamilyPolyC`, the
higher-order locally uniform Mehler--Heine formulas for forward and backward finite differences of
`monicCharlier` and `monicMeixner` under both `n ^ k` and `n.descFactorial k` normalisations, the
exact falling-factorial backward cancellation identities, the unified forward/backward limits,
backward quotient representations away from `{0, ..., k - 1}`, entirety and shifted zero lattices
`k + ℕ`, and the `k = 0` / `k = 1` specializations.

## Main declarations

* `Papers.arxiv_2608_27495.DiscreteFamily`,
  `Papers.arxiv_2608_27495.discreteFamilyKappa`,
  `Papers.arxiv_2608_27495.discreteFamilyRho`,
  `Papers.arxiv_2608_27495.discreteFamilyPhi`,
  `Papers.arxiv_2608_27495.discreteFamilyPolyC`: unified Charlier/Meixner family selector and
  parameter/polynomial/limit data.
* `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicCharlier`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicMeixner`:
  locally uniform higher-order Mehler--Heine limits for forward differences.
* `Papers.arxiv_2608_27495.mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicCharlier`,
  `Papers.arxiv_2608_27495.mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicMeixner`:
  exact backward falling-factorial cancellation identities.
* Backward falling-factorial limits: `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial`
  for `monicCharlier` and `monicMeixner`, plus power-normalised limits
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicCharlier`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicMeixner`:
  locally uniform higher-order Mehler--Heine limits for backward differences
  under falling-factorial and power normalisations.
* `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_unifiedFwd`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd`,
  `Papers.arxiv_2608_27495.tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd_descFactorial`,
  `Papers.arxiv_2608_27495.discreteFamilyPhi_sub_natCast_eq_div`: unified forward/backward
  limits, backward quotient representation, entirety, and zero-lattice properties.

## Source correspondence

* `MHMP_full.tex` (Section 3):
  - `\label{eq:unifieddata}`: `DiscreteFamily`, `discreteFamilyKappa`, `discreteFamilyRho`,
    `discreteFamilyPhi`, `discreteFamilyPolyC`, `norm_discreteFamilyKappa_eq_rho`.
  - `\label{thm:higherMH}`:
    `tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicCharlier`,
    `tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicMeixner`,
    `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicCharlier`,
    `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicMeixner`,
    `tendstoLocallyUniformlyOn_mehlerHeine_unifiedFwd`,
    `tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd`,
    `discreteFamilyPhi_sub_natCast_eq_div`, `differentiable_discreteFamilyPhi`,
    `zeroSet_discreteFamilyPhi_sub_natCast`.
  - Falling-factorial backward normalisation and exact cancellation (Section 3 closing discussion):
    `mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicCharlier`,
    `mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicMeixner`,
    `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicCharlier`,
    `tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicMeixner`,
    `tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd_descFactorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Filter Set Topology
open PaperLib.Polynomial (monicCharlier)
open scoped Nat Polynomial

/-! ### Private Helpers -/

private lemma tendstoLocallyUniformlyOn_comp_sub_nat {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n ↦ F (n - k)) f atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hF ⊢
  intro K hK_sub hK
  exact (hF K hK_sub hK).seq_tendstoUniformlyOn (· - k) (Filter.tendsto_sub_atTop_nat k)

private lemma tendstoLocallyUniformlyOn_congr_eventually {F G : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ)
    (hFG : ∀ᶠ n in atTop, ∀ z : ℂ, F n z = G n z) :
    TendstoLocallyUniformlyOn G f atTop univ :=
  hF.congr_inseparable (hFG.mono fun _ hn z _ ↦ (hn z) ▸ Inseparable.rfl)

private lemma tendstoLocallyUniformlyOn_of_eventually_eqOn_isCompact {F G : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ)
    (hFG : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, Set.EqOn (F n) (G n) K) :
    TendstoLocallyUniformlyOn G f atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hF ⊢
  intro K hK_sub hK
  exact (hF K hK_sub hK).congr (hFG K hK)

private lemma tendstoLocallyUniformlyOn_const_mul_univ {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (c : ℂ)
    (hF : TendstoLocallyUniformlyOn F f atTop univ) (hf : Continuous f) :
    TendstoLocallyUniformlyOn (fun n z ↦ c * F n z) (fun z ↦ c * f z) atTop univ :=
  ((tendsto_const_nhds (x := c)).tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn.mul₀
    hF continuousOn_const hf.continuousOn

private lemma tendstoLocallyUniformlyOn_descFactorial_div_prod (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (n.descFactorial k : ℂ) / ∏ j ∈ Finset.range k, ((n : ℂ) - 1 - (j : ℂ) - z))
      (fun _ ↦ (1 : ℂ)) atTop univ :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr fun _ _ hK ↦
    tendstoUniformlyOn_descFactorial_div_prod k hK

private lemma eventually_prod_sub_sub_ne_zero_on_compact (k : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      (∏ j ∈ Finset.range k, ((n : ℂ) - 1 - (j : ℂ) - z)) ≠ 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N, hN⟩ := exists_nat_gt (R + (k : ℝ))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hz_re : z.re ≤ R := (Complex.re_le_norm z).trans hzR
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hj_lt : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
  have hn_gt : R + (k : ℝ) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  linarith

private lemma tendstoLocallyUniformlyOn_bwdDiff_pow_of_descFactorial {κ : ℂ}
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (k : ℕ)
    (hF : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (mehlerHeineTheta κ n z / (n.descFactorial k : ℂ)) * F n z)
      f atTop univ)
    (hf : Continuous f) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (mehlerHeineTheta κ n z / (n : ℂ) ^ k) * F n z)
      f atTop univ := by
  have hrat : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (_ : ℂ) ↦ (n.descFactorial k : ℂ) / (n : ℂ) ^ k)
      (fun _ ↦ (1 : ℂ)) atTop univ :=
    ((tendsto_descFactorial_div_pow k).tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn
  have hmul := (hrat.mul₀ hF continuousOn_const hf.continuousOn).congr_right
    fun z _ ↦ one_mul (f z)
  refine tendstoLocallyUniformlyOn_congr_eventually hmul ?_
  filter_upwards [eventually_ge_atTop k] with n hkn z
  have hnd : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
  simp only [Pi.mul_apply]
  rw [← mul_assoc, div_mul_div_comm, mul_comm _ (mehlerHeineTheta κ n z),
    mul_div_mul_right _ _ hnd]

/-! ### Unified Family Selector and Data -/

section UnifiedData

/-- Selector between the classical monic Charlier and Meixner orthogonal polynomial families. -/
inductive DiscreteFamily
  /-- The monic Charlier orthogonal polynomial family `C_n^μ`. -/
  | charlier
  /-- The monic Meixner orthogonal polynomial family `M_n^{γ,μ}`. -/
  | meixner
  deriving DecidableEq, Repr

/-- Reciprocal-Gamma normalising base `κ` for a `DiscreteFamily`:
`-1` for Charlier and `μ - 1` for Meixner. -/
def discreteFamilyKappa (fam : DiscreteFamily) (μ : ℝ) : ℂ :=
  match fam with
  | .charlier => (-1 : ℂ)
  | .meixner => ((μ - 1 : ℝ) : ℂ)

/-- Backward-quotient scale `ρ = |κ|` for a `DiscreteFamily`:
`1` for Charlier and `1 - μ` for Meixner. -/
def discreteFamilyRho (fam : DiscreteFamily) (μ : ℝ) : ℝ :=
  match fam with
  | .charlier => 1
  | .meixner => 1 - μ

/-- Classical Mehler--Heine limit profile `φ` for a `DiscreteFamily`:
`charlierPhi μ` for Charlier and `meixnerPhi γ μ` for Meixner. -/
noncomputable def discreteFamilyPhi (fam : DiscreteFamily) (γ μ : ℝ) (z : ℂ) : ℂ :=
  match fam with
  | .charlier => charlierPhi μ z
  | .meixner => meixnerPhi γ μ z

/-- Complex-coefficient classical monic polynomial `P_n ∈ ℂ[X]` for a `DiscreteFamily`:
`monicCharlier (μ : ℂ) n` for Charlier and `monicMeixner ℂ (γ : ℂ) (μ : ℂ) n` for Meixner. -/
noncomputable def discreteFamilyPolyC (fam : DiscreteFamily) (γ μ : ℝ) (n : ℕ) : ℂ[X] :=
  match fam with
  | .charlier => monicCharlier (μ : ℂ) n
  | .meixner => monicMeixner ℂ (γ : ℂ) (μ : ℂ) n

@[simp, grind =]
theorem discreteFamilyKappa_charlier (μ : ℝ) :
    discreteFamilyKappa .charlier μ = (-1 : ℂ) := by rfl

@[simp, grind =]
theorem discreteFamilyKappa_meixner (μ : ℝ) :
    discreteFamilyKappa .meixner μ = ((μ - 1 : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem discreteFamilyRho_charlier (μ : ℝ) :
    discreteFamilyRho .charlier μ = 1 := by rfl

@[simp, grind =]
theorem discreteFamilyRho_meixner (μ : ℝ) :
    discreteFamilyRho .meixner μ = 1 - μ := by rfl

@[simp, grind =]
theorem discreteFamilyPhi_charlier (γ μ : ℝ) (z : ℂ) :
    discreteFamilyPhi .charlier γ μ z = charlierPhi μ z := by rfl

@[simp, grind =]
theorem discreteFamilyPhi_meixner (γ μ : ℝ) (z : ℂ) :
    discreteFamilyPhi .meixner γ μ z = meixnerPhi γ μ z := by rfl

@[simp, grind =]
theorem discreteFamilyPolyC_charlier (γ μ : ℝ) (n : ℕ) :
    discreteFamilyPolyC .charlier γ μ n = monicCharlier (μ : ℂ) n := by rfl

@[simp, grind =]
theorem discreteFamilyPolyC_meixner (γ μ : ℝ) (n : ℕ) :
    discreteFamilyPolyC .meixner γ μ n = monicMeixner ℂ (γ : ℂ) (μ : ℂ) n := by rfl

/-- For `.meixner` with `μ < 1` (and unconditionally for `.charlier`), `ρ` equals `‖κ‖`. -/
theorem norm_discreteFamilyKappa_eq_rho (fam : DiscreteFamily) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) :
    ‖discreteFamilyKappa fam μ‖ = discreteFamilyRho fam μ := by
  cases fam
  · simp only [discreteFamilyKappa_charlier, discreteFamilyRho_charlier, norm_neg, norm_one]
  · simp only [discreteFamilyKappa_meixner, discreteFamilyRho_meixner, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (hμ rfl)), neg_sub]

/-- For `.meixner` with `μ < 1` (and unconditionally for `.charlier`), the base `κ` is nonzero. -/
theorem discreteFamilyKappa_ne_zero (fam : DiscreteFamily) {μ : ℝ} (hμ : fam = .meixner → μ < 1) :
    discreteFamilyKappa fam μ ≠ 0 := by
  cases fam
  · simp only [discreteFamilyKappa_charlier, ne_eq, neg_eq_zero, one_ne_zero, not_false_eq_true]
  · simp only [discreteFamilyKappa_meixner, ne_eq, Complex.ofReal_eq_zero]
    linarith [hμ rfl]

/-- For `.meixner` with `μ < 1` (and unconditionally for `.charlier`),
`discreteFamilyPhi fam γ μ` is an entire function on `ℂ`. -/
theorem differentiable_discreteFamilyPhi (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) :
    Differentiable ℂ (discreteFamilyPhi fam γ μ) := by
  cases fam
  · rw [show discreteFamilyPhi .charlier γ μ = charlierPhi μ from
      funext (discreteFamilyPhi_charlier γ μ)]
    exact differentiable_charlierPhi μ
  · rw [show discreteFamilyPhi .meixner γ μ = meixnerPhi γ μ from
      funext (discreteFamilyPhi_meixner γ μ)]
    exact differentiable_meixnerPhi (hμ rfl) γ

/-- For `.meixner` with `μ < 1` (and unconditionally for `.charlier`), the zeros of
`discreteFamilyPhi fam γ μ` are precisely the nonnegative integers `m : ℕ`. -/
theorem discreteFamilyPhi_eq_zero_iff (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) (z : ℂ) :
    discreteFamilyPhi fam γ μ z = 0 ↔ ∃ m : ℕ, z = (m : ℂ) := by
  cases fam
  · simpa only [discreteFamilyPhi_charlier] using charlierPhi_eq_zero_iff μ z
  · simpa only [discreteFamilyPhi_meixner] using meixnerPhi_eq_zero_iff (hμ rfl) γ z

/-- Exact zero set of the forward Mehler--Heine limit profile
(under `μ < 1` when `fam = .meixner`). -/
theorem zeroSet_discreteFamilyPhi (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) :
    {z : ℂ | discreteFamilyPhi fam γ μ z = 0} = {(m : ℂ) | m : ℕ} := by
  ext z
  simp only [Set.mem_ofPred_eq, discreteFamilyPhi_eq_zero_iff fam γ hμ, eq_comm]

/-- For `.meixner` with `μ < 1` (and unconditionally for `.charlier`), the backward
Mehler--Heine limit profile `(-1) ^ k * φ(z - k)` is entire on `ℂ`. -/
theorem differentiable_bwdDiff_limit_discreteFamily (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) (k : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ))) :=
  (differentiable_const _).mul
    ((differentiable_discreteFamilyPhi fam γ hμ).comp (differentiable_id.sub_const _))

/-- For `.meixner` with `μ < 1` (and unconditionally for `.charlier`), the zeros of
`(-1) ^ k * φ(z - k)` are precisely `k + m` (`m : ℕ`). -/
theorem discreteFamilyPhi_sub_natCast_eq_zero_iff (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) (k : ℕ) (z : ℂ) :
    (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ)) = 0 ↔
      ∃ m : ℕ, z = ((k + m : ℕ) : ℂ) := by
  rw [mul_eq_zero, pow_eq_zero_iff',
    or_iff_right (fun h ↦ (neg_ne_zero.mpr one_ne_zero) h.1),
    discreteFamilyPhi_eq_zero_iff fam γ hμ]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by push_cast; linear_combination hm⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩

/-- Exact zero set `k + ℕ` of the backward Mehler--Heine limit profile
(under `μ < 1` when `fam = .meixner`). -/
theorem zeroSet_discreteFamilyPhi_sub_natCast (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) (k : ℕ) :
    {z : ℂ | (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ)) = 0} =
      {((k + m : ℕ) : ℂ) | m : ℕ} := by
  ext z
  simp only [Set.mem_ofPred_eq, discreteFamilyPhi_sub_natCast_eq_zero_iff fam γ hμ, eq_comm]

/-- Multiplicative backward-shift identity for `discreteFamilyPhi` (`μ < 1` when
`fam = .meixner`), exhibiting cancellation of the apparent poles of `[z]_k⁻¹`. -/
theorem descPochhammer_mul_discreteFamilyPhi_sub (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) (k : ℕ) (z : ℂ) :
    (descPochhammer ℂ k).eval z * ((-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ))) =
      ((discreteFamilyRho fam μ : ℝ) : ℂ) ^ k * discreteFamilyPhi fam γ μ z := by
  cases fam
  · simpa only [discreteFamilyPhi_charlier, discreteFamilyRho_charlier, Complex.ofReal_one,
      one_pow, one_mul] using descPochhammer_mul_charlierPhi_sub μ k z
  · simpa only [discreteFamilyPhi_meixner, discreteFamilyRho_meixner] using
      descPochhammer_mul_meixnerPhi_sub (hμ rfl) γ k z

/-- Unified backward quotient representation `(-1)^k φ(z - k) = (ρ^k / [z]_k) φ(z)` away from
`{0, ..., k - 1}` (`μ < 1` when `fam = .meixner`). -/
theorem discreteFamilyPhi_sub_natCast_eq_div (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ : fam = .meixner → μ < 1) (k : ℕ) {z : ℂ} (hz : ∀ j < k, z ≠ (j : ℂ)) :
    (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ)) =
      ((discreteFamilyRho fam μ : ℝ) : ℂ) ^ k / (descPochhammer ℂ k).eval z *
        discreteFamilyPhi fam γ μ z := by
  cases fam
  · simpa only [discreteFamilyPhi_charlier, discreteFamilyRho_charlier, Complex.ofReal_one,
      one_pow, one_div_mul_eq_div] using charlierPhi_sub_natCast_eq_div μ k hz
  · simpa only [discreteFamilyPhi_meixner, discreteFamilyRho_meixner] using
      meixnerPhi_sub_natCast_eq_div (hμ rfl) γ k hz

end UnifiedData

/-! ### Higher-Order Mehler--Heine Formulas for Classical Families -/

section HigherOrderMehlerHeine

/-- **Higher-order Mehler--Heine formula for forward differences of monic Charlier polynomials**:
for fixed `μ : ℝ` and `k : ℕ`, locally uniformly in `z ∈ ℂ`,
`θ_n(z) Δ^k C_n^μ(z) → (-1)^k φ_C(z)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicCharlier (μ : ℝ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (-1 : ℂ) n z *
          (fwdDiff (1 : ℂ))^[k] (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * charlierPhi μ z) atTop univ := by
  have hshift := tendstoLocallyUniformlyOn_comp_sub_nat
    (tendstoLocallyUniformlyOn_mehlerHeine_monicCharlier μ) k
  have hscaled := tendstoLocallyUniformlyOn_const_mul_univ ((-1 : ℂ) ^ k) hshift
    (differentiable_charlierPhi μ).continuous
  have hprod := ((tendstoLocallyUniformlyOn_descFactorial_div_prod k).mul₀ hscaled
    continuousOn_const
    ((continuous_const.mul (differentiable_charlierPhi μ).continuous)).continuousOn).congr_right
      fun z _ ↦ one_mul _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_isCompact hprod fun K hK ↦ ?_
  filter_upwards [eventually_ge_atTop k,
    eventually_prod_sub_sub_ne_zero_on_compact k hK] with n hkn hP z hz
  have hPz : (∏ j ∈ Finset.range k, ((n : ℂ) - 1 - (j : ℂ) - z)) ≠ 0 := hP z hz
  have hθ := prod_mul_mehlerHeineTheta_eq (-1 : ℂ) hkn z
  simp only [Pi.mul_apply]
  rw [fwdDiff_iter_eval_monicCharlier]
  field_simp [hPz]
  rw [mul_assoc (n.descFactorial k : ℂ), ← hθ]
  ring

/-- **Higher-order Mehler--Heine formula for forward differences of monic Meixner polynomials**:
for `γ : ℝ`, `0 < μ < 1`, and fixed `k : ℕ`, locally uniformly in `z ∈ ℂ`,
`θ_n(z) Δ^k M_n^{γ,μ}(z) → (-1)^k φ_M(z)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicMeixner (γ : ℝ) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z *
          (fwdDiff (1 : ℂ))^[k] (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * meixnerPhi γ μ z) atTop univ := by
  have hshift := tendstoLocallyUniformlyOn_comp_sub_nat
    (tendstoLocallyUniformlyOn_mehlerHeine_monicMeixner (γ + (k : ℝ)) hμ0 hμ1) k
  have hscaled := (tendstoLocallyUniformlyOn_const_mul_univ (((μ - 1 : ℝ) : ℂ) ^ k) hshift
    (differentiable_meixnerPhi hμ1 (γ + (k : ℝ))).continuous).congr_right fun z _ ↦
      mul_meixnerPhi_add_natCast hμ1 γ k z
  have hprod := ((tendstoLocallyUniformlyOn_descFactorial_div_prod k).mul₀ hscaled
    continuousOn_const
    ((continuous_const.mul (differentiable_meixnerPhi hμ1 γ).continuous)).continuousOn).congr_right
      fun z _ ↦ one_mul _
  refine tendstoLocallyUniformlyOn_of_eventually_eqOn_isCompact hprod fun K hK ↦ ?_
  filter_upwards [eventually_ge_atTop k,
    eventually_prod_sub_sub_ne_zero_on_compact k hK] with n hkn hP z hz
  have hPz : (∏ j ∈ Finset.range k, ((n : ℂ) - 1 - (j : ℂ) - z)) ≠ 0 := hP z hz
  have hθ := prod_mul_mehlerHeineTheta_eq ((μ - 1 : ℝ) : ℂ) hkn z
  have hcast : ((γ + (k : ℝ) : ℝ) : ℂ) = (γ : ℂ) + (k : ℂ) := by push_cast; rfl
  simp only [Pi.mul_apply]
  rw [fwdDiff_iter_eval_monicMeixner, ← hcast]
  field_simp [hPz]
  rw [mul_assoc (n.descFactorial k : ℂ), ← hθ]
  ring

/-- Exact falling-factorial backward cancellation identity for monic Charlier polynomials
(`k ≤ n`): `(θ_n(z) / [n]_k) ∇^k C_n^μ(z) = (-1)^k θ_{n - k}(z - k) C_{n - k}^μ(z - k)`. -/
theorem mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicCharlier (μ : ℝ) {k n : ℕ}
    (hk : k ≤ n) (z : ℂ) :
    (mehlerHeineTheta (-1 : ℂ) n z / (n.descFactorial k : ℂ)) *
        (backwardDiff (1 : ℂ))^[k] (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z =
      (-1 : ℂ) ^ k *
        (mehlerHeineTheta (-1 : ℂ) (n - k) (z - (k : ℂ)) *
          (monicCharlier (μ : ℂ) (n - k)).eval (z - (k : ℂ))) := by
  have hnd : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  rw [backwardDiff_iter_eval_monicCharlier, mehlerHeineTheta_eq_pow_mul_sub (-1 : ℂ) hk z]
  field_simp [hnd]

/-- Exact falling-factorial backward cancellation identity for monic Meixner polynomials
(`k ≤ n`):
`(θ_n(z) / [n]_k) ∇^k M_n^{γ,μ}(z) = (μ - 1)^k θ_{n - k}(z - k) M_{n - k}^{γ + k, μ}(z - k)`. -/
theorem mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicMeixner (γ μ : ℝ) {k n : ℕ}
    (hk : k ≤ n) (z : ℂ) :
    (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n.descFactorial k : ℂ)) *
        (backwardDiff (1 : ℂ))^[k] (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z =
      ((μ - 1 : ℝ) : ℂ) ^ k *
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) (n - k) (z - (k : ℂ)) *
          (monicMeixner ℂ ((γ + (k : ℝ) : ℝ) : ℂ) (μ : ℂ) (n - k)).eval (z - (k : ℂ))) := by
  have hnd : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  have hcast : ((γ + (k : ℝ) : ℝ) : ℂ) = (γ : ℂ) + (k : ℂ) := by push_cast; rfl
  rw [backwardDiff_iter_eval_monicMeixner, ← hcast,
    mehlerHeineTheta_eq_pow_mul_sub ((μ - 1 : ℝ) : ℂ) hk z]
  field_simp [hnd]

/-- **Higher-order Mehler--Heine formula for backward differences of monic Charlier polynomials
under falling-factorial normalisation**: for fixed `μ : ℝ` and `k : ℕ`, locally uniformly in
`z ∈ ℂ`, `(θ_n(z) / [n]_k) ∇^k C_n^μ(z) → (-1)^k φ_C(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicCharlier (μ : ℝ)
    (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (-1 : ℂ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * charlierPhi μ (z - (k : ℂ))) atTop univ := by
  have hshift := tendstoLocallyUniformlyOn_comp_sub_nat
    (tendstoLocallyUniformlyOn_mehlerHeine_monicCharlier μ) k
  have hcomp := hshift.comp (fun z : ℂ ↦ z - (k : ℂ)) (mapsTo_univ _ univ)
    (continuous_id.sub continuous_const).continuousOn
  have hscaled := tendstoLocallyUniformlyOn_const_mul_univ ((-1 : ℂ) ^ k) hcomp
    ((differentiable_charlierPhi μ).continuous.comp (continuous_id.sub continuous_const))
  refine tendstoLocallyUniformlyOn_congr_eventually hscaled ?_
  filter_upwards [eventually_ge_atTop k] with n hkn z
  exact (mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicCharlier μ hkn z).symm

/-- **Higher-order Mehler--Heine formula for backward differences of monic Meixner polynomials
under falling-factorial normalisation**: for `γ : ℝ`, `0 < μ < 1`, and fixed `k : ℕ`, locally
uniformly in `z ∈ ℂ`, `(θ_n(z) / [n]_k) ∇^k M_n^{γ,μ}(z) → (-1)^k φ_M(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicMeixner (γ : ℝ) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * meixnerPhi γ μ (z - (k : ℂ))) atTop univ := by
  have hshift := tendstoLocallyUniformlyOn_comp_sub_nat
    (tendstoLocallyUniformlyOn_mehlerHeine_monicMeixner (γ + (k : ℝ)) hμ0 hμ1) k
  have hcomp := hshift.comp (fun z : ℂ ↦ z - (k : ℂ)) (mapsTo_univ _ univ)
    (continuous_id.sub continuous_const).continuousOn
  have hscaled := (tendstoLocallyUniformlyOn_const_mul_univ (((μ - 1 : ℝ) : ℂ) ^ k) hcomp
    ((differentiable_meixnerPhi hμ1 (γ + (k : ℝ))).continuous.comp
      (continuous_id.sub continuous_const))).congr_right fun z _ ↦
        mul_meixnerPhi_add_natCast hμ1 γ k (z - (k : ℂ))
  refine tendstoLocallyUniformlyOn_congr_eventually hscaled ?_
  filter_upwards [eventually_ge_atTop k] with n hkn z
  exact (mehlerHeineTheta_div_descFactorial_mul_bwdDiff_monicMeixner γ μ hkn z).symm

/-- **Higher-order Mehler--Heine formula for backward differences of monic Charlier polynomials
under power normalisation**: for fixed `μ : ℝ` and `k : ℕ`, locally uniformly in `z ∈ ℂ`,
`(θ_n(z) / n^k) ∇^k C_n^μ(z) → (-1)^k φ_C(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicCharlier (μ : ℝ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (-1 : ℂ) n z / (n : ℂ) ^ k) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * charlierPhi μ (z - (k : ℂ))) atTop univ :=
  tendstoLocallyUniformlyOn_bwdDiff_pow_of_descFactorial k
    (tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicCharlier μ k)
    (continuous_const.mul ((differentiable_charlierPhi μ).continuous.comp
      (continuous_id.sub continuous_const)))

/-- **Higher-order Mehler--Heine formula for backward differences of monic Meixner polynomials
under power normalisation**: for `γ : ℝ`, `0 < μ < 1`, and fixed `k : ℕ`, locally uniformly in
`z ∈ ℂ`, `(θ_n(z) / n^k) ∇^k M_n^{γ,μ}(z) → (-1)^k φ_M(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicMeixner (γ : ℝ) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n : ℂ) ^ k) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * meixnerPhi γ μ (z - (k : ℂ))) atTop univ :=
  tendstoLocallyUniformlyOn_bwdDiff_pow_of_descFactorial k
    (tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicMeixner γ hμ0 hμ1 k)
    (continuous_const.mul ((differentiable_meixnerPhi hμ1 γ).continuous.comp
      (continuous_id.sub continuous_const)))

/-! ### Unified Formulations and `k = 0, 1` Specializations -/

/-- **Unified higher-order Mehler--Heine formula for forward differences**: for either classical
family `fam : DiscreteFamily`, `γ : ℝ`, `k : ℕ`, and (`fam = .meixner → 0 < μ < 1`), locally
uniformly in `z ∈ ℂ`, `θ_n(z) Δ^k P_n(z) → (-1)^k φ(z)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_unifiedFwd (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ0 : fam = .meixner → 0 < μ) (hμ1 : fam = .meixner → μ < 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (discreteFamilyKappa fam μ) n z *
          (fwdDiff (1 : ℂ))^[k] (fun w ↦ (discreteFamilyPolyC fam γ μ n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ z) atTop univ := by
  cases fam
  · simpa only [discreteFamilyKappa_charlier, discreteFamilyPolyC_charlier,
      discreteFamilyPhi_charlier] using
      tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicCharlier μ k
  · simpa only [discreteFamilyKappa_meixner, discreteFamilyPolyC_meixner,
      discreteFamilyPhi_meixner] using
      tendstoLocallyUniformlyOn_mehlerHeine_fwdDiff_monicMeixner γ (hμ0 rfl) (hμ1 rfl) k

/-- **Unified higher-order Mehler--Heine formula for backward differences under power
normalisation**: for either classical family `fam : DiscreteFamily`, `γ : ℝ`, `k : ℕ`, and
(`fam = .meixner → 0 < μ < 1`), locally uniformly in `z ∈ ℂ`,
`(θ_n(z) / n^k) ∇^k P_n(z) → (-1)^k φ(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ0 : fam = .meixner → 0 < μ) (hμ1 : fam = .meixner → μ < 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (discreteFamilyKappa fam μ) n z / (n : ℂ) ^ k) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (discreteFamilyPolyC fam γ μ n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ))) atTop univ := by
  cases fam
  · simpa only [discreteFamilyKappa_charlier, discreteFamilyPolyC_charlier,
      discreteFamilyPhi_charlier] using
      tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicCharlier μ k
  · simpa only [discreteFamilyKappa_meixner, discreteFamilyPolyC_meixner,
      discreteFamilyPhi_meixner] using
      tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicMeixner γ (hμ0 rfl) (hμ1 rfl) k

/-- **Unified higher-order Mehler--Heine formula for backward differences under falling-factorial
normalisation**: for either classical family `fam : DiscreteFamily`, `γ : ℝ`, `k : ℕ`, and
(`fam = .meixner → 0 < μ < 1`), locally uniformly in `z ∈ ℂ`,
`(θ_n(z) / [n]_k) ∇^k P_n(z) → (-1)^k φ(z - k)` as `n → ∞`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_unifiedBwd_descFactorial (fam : DiscreteFamily)
    (γ : ℝ) {μ : ℝ} (hμ0 : fam = .meixner → 0 < μ) (hμ1 : fam = .meixner → μ < 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (discreteFamilyKappa fam μ) n z / (n.descFactorial k : ℂ)) *
          (backwardDiff (1 : ℂ))^[k] (fun w ↦ (discreteFamilyPolyC fam γ μ n).eval w) z)
      (fun z ↦ (-1 : ℂ) ^ k * discreteFamilyPhi fam γ μ (z - (k : ℂ))) atTop univ := by
  cases fam
  · simpa only [discreteFamilyKappa_charlier, discreteFamilyPolyC_charlier,
      discreteFamilyPhi_charlier] using
      tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicCharlier μ k
  · simpa only [discreteFamilyKappa_meixner, discreteFamilyPolyC_meixner,
      discreteFamilyPhi_meixner] using
      tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_descFactorial_monicMeixner γ (hμ0 rfl)
        (hμ1 rfl) k

/-- Specialization `k = 0` of the unified forward Mehler--Heine limit: recovery of the classical
Mehler--Heine formula `θ_n(z) P_n(z) → φ(z)`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_unified_zero (fam : DiscreteFamily) (γ : ℝ) {μ : ℝ}
    (hμ0 : fam = .meixner → 0 < μ) (hμ1 : fam = .meixner → μ < 1) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        mehlerHeineTheta (discreteFamilyKappa fam μ) n z *
          (discreteFamilyPolyC fam γ μ n).eval z)
      (fun z ↦ discreteFamilyPhi fam γ μ z) atTop univ := by
  simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using
    tendstoLocallyUniformlyOn_mehlerHeine_unifiedFwd fam γ hμ0 hμ1 0

/-- First-order (`k = 1`) backward Mehler--Heine limit for monic Charlier polynomials:
`(θ_n(z) / n) ∇ C_n^μ(z) → -φ_C(z - 1)` locally uniformly in `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_one_monicCharlier (μ : ℝ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta (-1 : ℂ) n z / (n : ℂ)) *
          backwardDiff (1 : ℂ) (fun w ↦ (monicCharlier (μ : ℂ) n).eval w) z)
      (fun z ↦ -charlierPhi μ (z - 1)) atTop univ := by
  simpa only [pow_one, neg_one_mul, Function.iterate_one, Nat.cast_one] using
    tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicCharlier μ 1

/-- First-order (`k = 1`) backward Mehler--Heine limit for monic Meixner polynomials:
`(θ_n(z) / n) ∇ M_n^{γ,μ}(z) → -φ_M(z - 1)` locally uniformly in `ℂ`. -/
theorem tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_one_monicMeixner (γ : ℝ) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        (mehlerHeineTheta ((μ - 1 : ℝ) : ℂ) n z / (n : ℂ)) *
          backwardDiff (1 : ℂ) (fun w ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval w) z)
      (fun z ↦ -meixnerPhi γ μ (z - 1)) atTop univ := by
  simpa only [pow_one, neg_one_mul, Function.iterate_one, Nat.cast_one] using
    tendstoLocallyUniformlyOn_mehlerHeine_bwdDiff_monicMeixner γ hμ0 hμ1 1

end HigherOrderMehlerHeine

end Papers.arxiv_2608_27495
