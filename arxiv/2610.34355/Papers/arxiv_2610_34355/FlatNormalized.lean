module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, "Lempert left inverses of the
   Royal and Flat geodesics of the symmetrized bidisc", arXiv:2610.34355,
   https://arxiv.org/abs/2610.34355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34355.FlatDerivative

/-!
# Classification and Path Connectedness of Lempert Left Inverses of $f_0$

Explicit construction and verification of the family $G_c(s, p) = (p + cs) / (1 + \overline{c} s)$
for $\lvert c \rvert \le 1/2$, Zwonek-parameter identification $G_c = \Psi_{-2c}$, complete
classification of all Lempert left inverses of the normalized flat geodesic $f_0(\lambda) =
(0, \lambda)$, path connectedness in the compact-open and pointwise topologies, and the minus-sign
counterexample for Eq. (3.1). Formalizes Proposition 3.2, Remark 3.3, Theorem 3.4, and Theorem 3.5
of Naveen Gupta, *Lempert left inverses of the Royal and Flat geodesics of the symmetrized bidisc*
(`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.one_add_conj_mul_fst_ne_zero`,
  `Papers.arxiv_2610_34355.norm_flatLeftInverse_formula_lt_one`,
  `Papers.arxiv_2610_34355.flatLeftInverse`,
  `Papers.arxiv_2610_34355.coe_flatLeftInverse`,
  `Papers.arxiv_2610_34355.flatLeftInverse_preimage_singleton`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_flatLeftInverse`,
  `Papers.arxiv_2610_34355.partialS_flatLeftInverse`,
  `Papers.arxiv_2610_34355.partialP_flatLeftInverse`,
  `Papers.arxiv_2610_34355.isComplexGeodesic_flatGeodesicZero`: construction and Lempert
  left-inverse verification of $G_c$ for $\lvert c \rvert \le 1/2$.
* `Papers.arxiv_2610_34355.coe_flatLeftInverse_eq_zwonek`: Zwonek-parameter identity
  $G_c = \Psi_{-2c}$.
* `Papers.arxiv_2610_34355.not_norm_partialS_sub_mul_conj_le_flatLeftInverse`: counterexample to
  the literal minus sign in the radial-conjugate estimate.
* `Papers.arxiv_2610_34355.existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesicZero`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_flatGeodesicZero_iff`: complete classification of
  Lempert left inverses of $f_0$.
* `Papers.arxiv_2610_34355.isPathConnected_compactOpen_lempertLeftInverses_flatGeodesicZero`,
  `Papers.arxiv_2610_34355.isPathConnected_lempertLeftInverses_flatGeodesicZero`: path
  connectedness in the compact-open and pointwise topologies.

## Source correspondence

* Proposition 3.2 (`\label{prop:flat_Gc}`, `arXiv:2610.34355v1`, lines 326–351):
  `flatLeftInverse`, `flatLeftInverse_preimage_singleton`, `isLempertLeftInverse_flatLeftInverse`,
  `partialS_flatLeftInverse`, `partialP_flatLeftInverse`, `isComplexGeodesic_flatGeodesicZero`.
* Remark 3.3 (`arXiv:2610.34355v1`, lines 353–358): `coe_flatLeftInverse_eq_zwonek`.
* Theorem 3.4 (`\label{thm:flat_every}`, `arXiv:2610.34355v1`, lines 360–378):
  `existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesicZero`,
  `isLempertLeftInverse_flatGeodesicZero_iff`.
* Theorem 3.5 (`\label{thm:connected_flat}`, `arXiv:2610.34355v1`, lines 380–388):
  `isPathConnected_compactOpen_lempertLeftInverses_flatGeodesicZero`,
  `isPathConnected_lempertLeftInverses_flatGeodesicZero`.

## Formalization Notes

* In Lemma 3.1 (`\label{eq:lem_flat}`, line 314), Eq. (3.1) prints a minus sign
  $\lvert f(\zeta) - \zeta \overline{f(\zeta)} \rvert \le (1 - \lvert \zeta \rvert^2)/2$;
  `not_norm_partialS_sub_mul_conj_le_flatLeftInverse` exhibits $c = i/2$ and $\zeta = 1/2$ where
  the minus-sign quantity equals $9/8 > 3/8$.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Real Set Topology
open scoped Complex.UnitDisc

section NormalizedFlatClassification

/-- Nonvanishing of the denominator `1 + conj c * s` on `symmetrizedBidisc` whenever
`‖c‖ ≤ 1 / 2`. -/
theorem one_add_conj_mul_fst_ne_zero {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (q : symmetrizedBidisc) :
    1 + starRingEnd ℂ c * q.1.1 ≠ 0 := by
  intro h0
  have hmul : starRingEnd ℂ c * q.1.1 = -1 := eq_neg_of_add_eq_zero_right h0
  have hnorm : ‖starRingEnd ℂ c * q.1.1‖ = 1 := by rw [hmul, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  have hs : ‖q.1.1‖ < 2 := norm_fst_lt_two_of_mem_symmetrizedBidisc q.2
  nlinarith [norm_nonneg c, norm_nonneg q.1.1]

private lemma norm_sq_one_add_conj_mul_sub (c s p : ℂ) :
    ‖1 + starRingEnd ℂ c * s‖ ^ 2 - ‖p + c * s‖ ^ 2 =
      (1 - ‖p‖ ^ 2) + 2 * (starRingEnd ℂ c * (s - starRingEnd ℂ s * p)).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Unit-disc bound `‖(p + c * s) / (1 + conj c * s)‖ < 1` on `symmetrizedBidisc` whenever
`‖c‖ ≤ 1 / 2`. -/
theorem norm_flatLeftInverse_formula_lt_one {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (q : symmetrizedBidisc) :
    ‖(q.1.2 + c * q.1.1) / (1 + starRingEnd ℂ c * q.1.1)‖ < 1 := by
  have hden : 1 + starRingEnd ℂ c * q.1.1 ≠ 0 := one_add_conj_mul_fst_ne_zero hc q
  have hden_pos : 0 < ‖1 + starRingEnd ℂ c * q.1.1‖ := norm_pos_iff.mpr hden
  rw [norm_div, div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le]
  have hsym := (mem_symmetrizedBidisc_iff q.1.1 q.1.2).mp (Prod.mk.eta ▸ q.2)
  have hre : -‖starRingEnd ℂ c * (q.1.1 - starRingEnd ℂ q.1.1 * q.1.2)‖ ≤
      (starRingEnd ℂ c * (q.1.1 - starRingEnd ℂ q.1.1 * q.1.2)).re :=
    (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hmul : 2 * ‖starRingEnd ℂ c * (q.1.1 - starRingEnd ℂ q.1.1 * q.1.2)‖ ≤
      ‖q.1.1 - starRingEnd ℂ q.1.1 * q.1.2‖ := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg c, norm_nonneg (q.1.1 - starRingEnd ℂ q.1.1 * q.1.2)]
  have hid := norm_sq_one_add_conj_mul_sub c q.1.1 q.1.2
  linarith

/-- Explicit family of maps `symmetrizedBidisc → 𝔻`, given by `(p + c * s) / (1 + conj c * s)`
whenever this quotient has norm strictly less than `1` (which holds everywhere on
`symmetrizedBidisc` for `‖c‖ ≤ 1 / 2`), and `0` otherwise. -/
noncomputable def flatLeftInverse (c : ℂ) (q : symmetrizedBidisc) : 𝔻 :=
  @dite 𝔻 (‖(q.1.2 + c * q.1.1) / (1 + starRingEnd ℂ c * q.1.1)‖ < 1)
    (Classical.propDecidable _) (fun h ↦ .mk _ h) (fun _ ↦ 0)

/-- Definitional unfolding of `flatLeftInverse`. -/
theorem flatLeftInverse_def (c : ℂ) (q : symmetrizedBidisc) :
    flatLeftInverse c q =
      @dite 𝔻 (‖(q.1.2 + c * q.1.1) / (1 + starRingEnd ℂ c * q.1.1)‖ < 1)
        (Classical.propDecidable _) (fun h ↦ .mk _ h) (fun _ ↦ 0) := by rfl

/-- Explicit rational formula for `flatLeftInverse c q` when `‖c‖ ≤ 1 / 2`. -/
@[grind =] theorem coe_flatLeftInverse {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (q : symmetrizedBidisc) :
    (flatLeftInverse c q : ℂ) = (q.1.2 + c * q.1.1) / (1 + starRingEnd ℂ c * q.1.1) := by
  rw [flatLeftInverse_def]
  split_ifs with h
  · rfl
  · exact absurd (norm_flatLeftInverse_formula_lt_one hc q) h

/-- Fibre linear equation `flatLeftInverse c q = z ↔ (c - conj c * z) * s + p = z` for
`‖c‖ ≤ 1 / 2`. -/
theorem flatLeftInverse_eq_iff {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (q : symmetrizedBidisc) (z : 𝔻) :
    flatLeftInverse c q = z ↔ (c - starRingEnd ℂ c * (z : ℂ)) * q.1.1 + q.1.2 = (z : ℂ) := by
  have hden : 1 + starRingEnd ℂ c * q.1.1 ≠ 0 := one_add_conj_mul_fst_ne_zero hc q
  rw [← UnitDisc.coe_inj, coe_flatLeftInverse hc q, div_eq_iff hden]
  constructor <;> intro h <;> linear_combination h

/-- Fibre description of `flatLeftInverse c` for `‖c‖ ≤ 1 / 2`. -/
theorem flatLeftInverse_preimage_singleton {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (z : 𝔻) :
    flatLeftInverse c ⁻¹' {z} =
      {q : symmetrizedBidisc | (c - starRingEnd ℂ c * (z : ℂ)) * q.1.1 + q.1.2 = (z : ℂ)} := by
  ext q
  simp [flatLeftInverse_eq_iff hc q z]

/-- For every `c : ℂ` with `‖c‖ ≤ 1 / 2`, `flatLeftInverse c` is a Lempert left inverse of
`flatGeodesicZero`. -/
theorem isLempertLeftInverse_flatLeftInverse {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) :
    IsLempertLeftInverse flatGeodesicZero (flatLeftInverse c) := by
  have hhol : IsHolomorphicToDisc (flatLeftInverse c) := by
    rw [isHolomorphicToDisc_iff, isHolomorphicOnDomain_iff]
    refine ⟨fun x : ℂ × ℂ ↦ (x.2 + c * x.1) / (1 + starRingEnd ℂ c * x.1), ?_, fun q ↦ ?_⟩
    · have hnum : DifferentiableOn ℂ (fun x : ℂ × ℂ ↦ x.2 + c * x.1) symmetrizedBidisc :=
        (differentiable_snd.add ((differentiable_const c).mul differentiable_fst)).differentiableOn
      have hden : DifferentiableOn ℂ (fun x : ℂ × ℂ ↦ 1 + starRingEnd ℂ c * x.1)
          symmetrizedBidisc :=
        ((differentiable_const 1).add
          ((differentiable_const (starRingEnd ℂ c)).mul differentiable_fst)).differentiableOn
      simp_rw [div_eq_mul_inv]
      exact hnum.mul (hden.inv fun x hx ↦ one_add_conj_mul_fst_ne_zero hc ⟨x, hx⟩)
    · exact (coe_flatLeftInverse hc q).symm
  have hleft : ∀ z : 𝔻, flatLeftInverse c (flatGeodesicZero z) = z := fun z ↦ by
    rw [flatLeftInverse_eq_iff hc (flatGeodesicZero z) z, coe_flatGeodesicZero]; ring
  refine IsLempertLeftInverse.of_fibre_linear (isHolomorphicLeftInverse_iff.mpr ⟨hhol, hleft⟩)
    fun z ↦ ?_
  let L : ℂ × ℂ →ₗ[ℂ] ℂ :=
    (c - starRingEnd ℂ c * (z : ℂ)) • LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have h1 : L (0, 1) = 0 := by rw [h0]; rfl
    simp [L] at h1
  refine ⟨L, (z : ℂ), hL_ne, fun q ↦ ?_⟩
  simpa [L, smul_eq_mul] using flatLeftInverse_eq_iff hc q z

/-- $\partial_s G_c(0, z) = c - \overline{c} z$ for `‖c‖ ≤ 1 / 2`. -/
theorem partialS_flatLeftInverse {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (z : 𝔻) :
    partialS (flatLeftInverse c) (flatGeodesicZero z) = c - starRingEnd ℂ c * (z : ℂ) := by
  let g : ℂ × ℂ → ℂ := fun x ↦ (x.2 + c * x.1) / (1 + starRingEnd ℂ c * x.1)
  have hgd : DifferentiableOn ℂ g symmetrizedBidisc := by
    have hnum : DifferentiableOn ℂ (fun x : ℂ × ℂ ↦ x.2 + c * x.1) symmetrizedBidisc :=
      (differentiable_snd.add ((differentiable_const c).mul differentiable_fst)).differentiableOn
    have hden : DifferentiableOn ℂ (fun x : ℂ × ℂ ↦ 1 + starRingEnd ℂ c * x.1)
        symmetrizedBidisc :=
      ((differentiable_const 1).add
        ((differentiable_const (starRingEnd ℂ c)).mul differentiable_fst)).differentiableOn
    simp_rw [g, div_eq_mul_inv]
    exact hnum.mul (hden.inv fun x hx ↦ one_add_conj_mul_fst_ne_zero hc ⟨x, hx⟩)
  rw [partialS_eq_deriv hgd (fun r ↦ (coe_flatLeftInverse hc r).symm) (flatGeodesicZero z),
    coe_flatGeodesicZero]
  have hnum : HasDerivAt (fun s : ℂ ↦ (z : ℂ) + c * s) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c).const_add (z : ℂ)
  have hden : HasDerivAt (fun s : ℂ ↦ 1 + starRingEnd ℂ c * s) (starRingEnd ℂ c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ c)).const_add 1
  rw [(hnum.fun_div hden (by simp)).deriv]
  ring

/-- $\partial_p G_c(0, z) = 1$ for `‖c‖ ≤ 1 / 2`. -/
theorem partialP_flatLeftInverse {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (z : 𝔻) :
    partialP (flatLeftInverse c) (flatGeodesicZero z) = 1 :=
  partialP_flatGeodesicZero_eq_one
    (isLempertLeftInverse_flatLeftInverse hc).isHolomorphicLeftInverse z

/-- `flatGeodesicZero` is a complex geodesic of `symmetrizedBidisc`. -/
theorem isComplexGeodesic_flatGeodesicZero : IsComplexGeodesic flatGeodesicZero :=
  isComplexGeodesic_iff.mpr
    ⟨isHolomorphicDisc_flatGeodesicZero, flatLeftInverse 0,
      (isLempertLeftInverse_flatLeftInverse (by norm_num)).isHolomorphicLeftInverse⟩

/-- Zwonek-parameter representation of `flatLeftInverse c`: for `‖c‖ ≤ 1 / 2`, setting
$w = -2c$ gives `G_c(s, p) = (2p - w s) / (2 - conj w * s)`. -/
theorem coe_flatLeftInverse_eq_zwonek {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (q : symmetrizedBidisc) :
    (flatLeftInverse c q : ℂ) =
      (2 * q.1.2 - (-2 * c) * q.1.1) / (2 - starRingEnd ℂ (-2 * c) * q.1.1) := by
  have hden1 : 1 + starRingEnd ℂ c * q.1.1 ≠ 0 := one_add_conj_mul_fst_ne_zero hc q
  have hden2 : 2 - starRingEnd ℂ (-2 * c) * q.1.1 ≠ 0 := by
    have heq : 2 - starRingEnd ℂ (-2 * c) * q.1.1 = 2 * (1 + starRingEnd ℂ c * q.1.1) := by
      simp only [map_neg, map_mul, map_ofNat]
      ring
    rw [heq]
    exact mul_ne_zero two_ne_zero hden1
  rw [coe_flatLeftInverse hc q, div_eq_div_iff hden1 hden2]
  simp only [map_neg, map_mul, map_ofNat]
  ring

/-- Counterexample to the minus-sign radial-conjugate estimate: for `flatLeftInverse (I / 2)`
at `ζ = 1 / 2`, `‖∂_s G_{i/2}(0, 1/2) - (1/2) * conj (∂_s G_{i/2}(0, 1/2))‖` exceeds
`(1 - (1/2)^2) / 2`. -/
theorem not_norm_partialS_sub_mul_conj_le_flatLeftInverse :
    let ζ : 𝔻 := UnitDisc.mk (1 / 2) (by norm_num)
    ¬ (‖partialS (flatLeftInverse (Complex.I / 2)) (flatGeodesicZero ζ) -
        (ζ : ℂ) * starRingEnd ℂ (partialS (flatLeftInverse (Complex.I / 2))
          (flatGeodesicZero ζ))‖ ≤ (1 - ‖(ζ : ℂ)‖ ^ 2) / 2) := by
  intro ζ hle
  have hc : ‖Complex.I / 2‖ ≤ 1 / 2 := by norm_num
  rw [partialS_flatLeftInverse hc ζ] at hle
  have hζ : (ζ : ℂ) = 1 / 2 := UnitDisc.coe_mk _ _
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ 2
  have hval : Complex.I / 2 - starRingEnd ℂ (Complex.I / 2) * (1 / 2 : ℂ) -
      (1 / 2 : ℂ) * starRingEnd ℂ (Complex.I / 2 - starRingEnd ℂ (Complex.I / 2) * (1 / 2 : ℂ)) =
      ((9 / 8 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> norm_num [h2]
  rw [hζ, hval, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-- Uniqueness and existence for `flatGeodesicZero`: every Lempert left inverse `G` of
`flatGeodesicZero` equals `flatLeftInverse c` for a unique `c : ℂ` with `‖c‖ ≤ 1 / 2`. -/
theorem existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesicZero
    {G : symmetrizedBidisc → 𝔻} (hG : IsLempertLeftInverse flatGeodesicZero G) :
    ∃! c : ℂ, ‖c‖ ≤ 1 / 2 ∧ G = flatLeftInverse c := by
  obtain ⟨c, ⟨hc, _, hS, hP⟩, _⟩ :=
    existsUnique_norm_le_half_partialS_flatGeodesicZero hG.isHolomorphicLeftInverse
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · ext q
    obtain ⟨_, hker⟩ :=
      (isLempertLeftInverse_symmetrizedBidisc_iff isHolomorphicDisc_flatGeodesicZero G).mp hG
    have hEq := (hker (G q) q).mp rfl
    rw [coe_flatGeodesicZero, sub_zero, hS (G q), hP (G q), mul_one] at hEq
    have hfib : (c - starRingEnd ℂ c * ((G q : 𝔻) : ℂ)) * q.1.1 + q.1.2 = ((G q : 𝔻) : ℂ) := by
      linear_combination hEq
    exact congrArg UnitDisc.coe ((flatLeftInverse_eq_iff hc q (G q)).mpr hfib).symm
  · rintro c' ⟨hc', rfl⟩
    have h0 := partialS_flatLeftInverse hc' 0
    have h0' := hS 0
    simp only [UnitDisc.coe_zero, mul_zero, sub_zero] at h0 h0'
    exact h0.symm.trans h0'

/-- Characterization of Lempert left inverses of `flatGeodesicZero`: `G : symmetrizedBidisc → 𝔻`
is a Lempert left inverse of `flatGeodesicZero` if and only if `G = flatLeftInverse c` for some
`c : ℂ` with `‖c‖ ≤ 1 / 2`. -/
theorem isLempertLeftInverse_flatGeodesicZero_iff {G : symmetrizedBidisc → 𝔻} :
    IsLempertLeftInverse flatGeodesicZero G ↔ ∃ c : ℂ, ‖c‖ ≤ 1 / 2 ∧ G = flatLeftInverse c :=
  ⟨fun hG ↦ (existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesicZero hG).exists,
    fun ⟨_, hc, hEq⟩ ↦ hEq ▸ isLempertLeftInverse_flatLeftInverse hc⟩

/-- Path-connectedness in the compact-open topology: the collection of all Lempert left
inverses of `flatGeodesicZero` in `C(symmetrizedBidisc, 𝔻)` is path-connected. -/
theorem isPathConnected_compactOpen_lempertLeftInverses_flatGeodesicZero :
    IsPathConnected (lempertLeftInversesContinuous flatGeodesicZero) := by
  let Φ : closedBall (0 : ℂ) (1 / 2) → C(symmetrizedBidisc, 𝔻) := fun c ↦
    ⟨flatLeftInverse (c : ℂ),
      (isLempertLeftInverse_flatLeftInverse
        (mem_closedBall_zero_iff.mp c.2)).isHolomorphicLeftInverse.continuous⟩
  have hΦ_cont : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry Φ ?_
    rw [UnitDisc.isEmbedding_coe.continuous_iff]
    change Continuous fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
      ((Φ x.1 x.2 : 𝔻) : ℂ)
    have heq : (fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
        ((Φ x.1 x.2 : 𝔻) : ℂ)) =
        fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
          (x.2.1.2 + (x.1 : ℂ) * x.2.1.1) / (1 + starRingEnd ℂ (x.1 : ℂ) * x.2.1.1) := by
      ext ⟨c, q⟩; exact coe_flatLeftInverse (mem_closedBall_zero_iff.mp c.2) q
    rw [heq]
    have hq_cont : Continuous fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
        (x.2 : ℂ × ℂ) := continuous_subtype_val.comp continuous_snd
    have hq1 := continuous_fst.comp hq_cont
    have hq2 := continuous_snd.comp hq_cont
    have hc_cont : Continuous fun x : closedBall (0 : ℂ) (1 / 2) × symmetrizedBidisc ↦
        (x.1 : ℂ) := continuous_subtype_val.comp continuous_fst
    refine Continuous.div (hq2.add (hc_cont.mul hq1))
      (continuous_const.add ((Complex.continuous_conj.comp hc_cont).mul hq1)) fun ⟨c, q⟩ ↦
      one_add_conj_mul_fst_ne_zero (mem_closedBall_zero_iff.mp c.2) q
  have hpc : PathConnectedSpace (closedBall (0 : ℂ) (1 / 2)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : ℂ) (1 / 2)).isPathConnected (nonempty_closedBall.mpr (by norm_num)))
  have hrange : range Φ = lempertLeftInversesContinuous flatGeodesicZero := by
    ext G
    rw [mem_range, mem_lempertLeftInversesContinuous, isLempertLeftInverse_flatGeodesicZero_iff]
    refine ⟨fun ⟨c, hEq⟩ ↦ ⟨(c : ℂ), mem_closedBall_zero_iff.mp c.2, hEq ▸ rfl⟩, ?_⟩
    rintro ⟨c, hc, hEq⟩
    exact ⟨⟨c, mem_closedBall_zero_iff.mpr hc⟩, ContinuousMap.ext fun q ↦ (congrFun hEq q).symm⟩
  rw [← hrange]
  exact isPathConnected_range hΦ_cont

/-- Path-connectedness in the pointwise topology: the collection
`lempertLeftInverses flatGeodesicZero` is path-connected. -/
theorem isPathConnected_lempertLeftInverses_flatGeodesicZero :
    IsPathConnected (lempertLeftInverses flatGeodesicZero) :=
  isPathConnected_lempertLeftInverses_of_compactOpen
    isPathConnected_compactOpen_lempertLeftInverses_flatGeodesicZero

end NormalizedFlatClassification

end Papers.arxiv_2610_34355
