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

public import Papers.arxiv_2610_34355.RoyalImplicit

/-!
# Classification and Path Connectedness of Lempert Left Inverses of the Royal Geodesic

Complete bijection between the Schur class $\mathcal{S}$ and the collection $\mathcal{L}_r$ of
Lempert left inverses of the royal geodesic $f_r(\lambda) = (2\lambda, \lambda^2)$ via
$\varphi \mapsto H_\varphi$, special constant-$\varphi$ and $\varphi = \mathrm{Id}_{\mathbb{D}}$
cases, Zwonek representation, path connectedness of $\mathcal{L}_r$ in the compact-open and
pointwise topologies, non-vacuity witnesses, and the literal-$(\lambda, \lambda^2)$ counterexample.
Formalizes Theorems 2.4, 2.5, 2.8 and Remarks 2.6–2.7 of Naveen Gupta, *Lempert left inverses of
the Royal and Flat geodesics of the symmetrized bidisc* (`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.royalLeftInverse_royalGeodesic`,
  `Papers.arxiv_2610_34355.royalLeftInverse_preimage_singleton`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_royalLeftInverse`,
  `Papers.arxiv_2610_34355.isComplexGeodesic_royalGeodesic`: $H_\varphi$ is a Lempert left
  inverse of $f_r$ and $f_r$ is a complex geodesic.
* `Papers.arxiv_2610_34355.royalSchurOfLeftInverse_royalLeftInverse`,
  `Papers.arxiv_2610_34355.existsUnique_schurClass_eq_of_isLempertLeftInverse_royalGeodesic`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_royalGeodesic_iff`: complete classification of
  Lempert left inverses of $f_r$ via $\mathcal{S}$.
* `Papers.arxiv_2610_34355.two_sub_fst_mul_ne_zero`,
  `Papers.arxiv_2610_34355.coe_royalLeftInverse_const`,
  `Papers.arxiv_2610_34355.eq_royalLeftInverse_coe_iff`,
  `Papers.arxiv_2610_34355.royalLeftInverse_coe_quadratic`,
  `Papers.arxiv_2610_34355.coe_royalLeftInverse_eq_zwonekForm`,
  `Papers.arxiv_2610_34355.isLempertLeftInverse_royalGeodesic_iff_zwonekForm`: constant-$\varphi$,
  identity-$\varphi$, and Zwonek representations.
* `Papers.arxiv_2610_34355.isPathConnected_compactOpen_lempertLeftInverses_royalGeodesic`,
  `Papers.arxiv_2610_34355.isPathConnected_lempertLeftInverses_royalGeodesic`: path connectedness
  of $\mathcal{L}_r$.
* `Papers.arxiv_2610_34355.royalLeftInverse_zero_ne_coe`,
  `Papers.arxiv_2610_34355.royalGeodesicLiteral`,
  `Papers.arxiv_2610_34355.not_isHolomorphicLeftInverse_royalGeodesicLiteral_zero`: non-vacuity
  and line 135 formula counterexample.

## Source correspondence

* Theorem 2.4 (`arXiv:2610.34355v1`, lines 232–246):
  `royalLeftInverse_royalGeodesic`, `royalLeftInverse_preimage_singleton`,
  `isLempertLeftInverse_royalLeftInverse`, `isComplexGeodesic_royalGeodesic`.
* Theorem 2.5 (lines 247–268) and Remarks 2.6–2.7 (lines 270–282):
  `royalSchurOfLeftInverse_royalLeftInverse`,
  `existsUnique_schurClass_eq_of_isLempertLeftInverse_royalGeodesic`,
  `isLempertLeftInverse_royalGeodesic_iff`, `coe_royalLeftInverse_const`,
  `eq_royalLeftInverse_coe_iff`, `royalLeftInverse_coe_quadratic`,
  `coe_royalLeftInverse_eq_zwonekForm`, `isLempertLeftInverse_royalGeodesic_iff_zwonekForm`.
* Theorem 2.8 (lines 283–294):
  `isPathConnected_compactOpen_lempertLeftInverses_royalGeodesic`,
  `isPathConnected_lempertLeftInverses_royalGeodesic`.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Set Topology
open scoped Complex.UnitDisc

section RoyalLempertLeftInverses

/-- For any `φ ∈ schurClass`, `royalLeftInverse φ` is a left inverse of `royalGeodesic`. -/
@[simp] theorem royalLeftInverse_royalGeodesic {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass) (z : 𝔻) :
    royalLeftInverse φ (royalGeodesic z) = z := by
  symm
  rw [eq_royalLeftInverse_iff hφ (royalGeodesic z) z, royalImplicitEq_apply, coe_royalGeodesic]
  ring

/-- Explicit hyperplane-section formula for the fibres of `royalLeftInverse φ` when
`φ ∈ schurClass`. -/
theorem royalLeftInverse_preimage_singleton {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass) (z : 𝔻) :
    royalLeftInverse φ ⁻¹' {z} =
      {q : symmetrizedBidisc |
        2 * (z : ℂ) - q.1.1 + (2 * q.1.2 - q.1.1 * (z : ℂ)) * φ z = 0} := by
  ext q
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  rw [← royalImplicitEq_apply, eq_comm, eq_royalLeftInverse_iff hφ q z]

/-- For every `φ ∈ schurClass`, `royalLeftInverse φ` is a Lempert left inverse of
`royalGeodesic`. -/
theorem isLempertLeftInverse_royalLeftInverse {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass) :
    IsLempertLeftInverse royalGeodesic (royalLeftInverse φ) := by
  have hhol : IsHolomorphicLeftInverse royalGeodesic (royalLeftInverse φ) :=
    isHolomorphicLeftInverse_iff.mpr
      ⟨isHolomorphicToDisc_royalLeftInverse hφ, royalLeftInverse_royalGeodesic hφ⟩
  refine IsLempertLeftInverse.of_fibre_linear hhol fun z ↦ ?_
  let L : ℂ × ℂ →ₗ[ℂ] ℂ :=
    (1 + (z : ℂ) * φ z) • LinearMap.fst ℂ ℂ ℂ + (-2 * φ z) • LinearMap.snd ℂ ℂ ℂ
  have hL_ne : L ≠ 0 := by
    intro h0
    have hval : L (1, 0) = 0 := by rw [h0]; rfl
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at hval
    have hnorm : ‖(z : ℂ) * φ z‖ = 1 := by
      rw [show (z : ℂ) * φ z = -1 by linear_combination hval, norm_neg, norm_one]
    have hlt : ‖(z : ℂ) * φ z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_schurClass.mp hφ).2 z)).trans_lt
        z.norm_lt_one
    linarith
  refine ⟨L, 2 * (z : ℂ), hL_ne, fun q ↦ ?_⟩
  rw [eq_comm, eq_royalLeftInverse_iff hφ q z, royalImplicitEq_apply]
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]
  constructor <;> intro h <;> linear_combination -h

/-- The royal geodesic `royalGeodesic` is a complex geodesic of `symmetrizedBidisc`. -/
theorem isComplexGeodesic_royalGeodesic : IsComplexGeodesic royalGeodesic :=
  isComplexGeodesic_iff.mpr
    ⟨isHolomorphicDisc_royalGeodesic, royalLeftInverse (fun _ ↦ 0),
      (isLempertLeftInverse_royalLeftInverse
        (const_mem_schurClass (by norm_num))).isHolomorphicLeftInverse⟩

end RoyalLempertLeftInverses

section RoyalClassificationAndRemarks

/-- Inverse law: `royalSchurOfLeftInverse (royalLeftInverse φ) = φ` for all `φ ∈ schurClass`. -/
theorem royalSchurOfLeftInverse_royalLeftInverse {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass) :
    royalSchurOfLeftInverse (royalLeftInverse φ) = φ := by
  ext z
  let G := royalLeftInverse φ
  have hG : IsHolomorphicLeftInverse royalGeodesic G :=
    (isLempertLeftInverse_royalLeftInverse hφ).isHolomorphicLeftInverse
  obtain ⟨g, hg_diff, hGg⟩ :=
    isHolomorphicOnDomain_iff.mp (isHolomorphicToDisc_iff.mp hG.isHolomorphicToDisc)
  obtain ⟨Φ, hΦd, hΦ⟩ := Disc.isHolomorphic_iff.mp (mem_schurClass.mp hφ).1
  let s₀ : ℂ := 2 * (z : ℂ)
  let p₀ : ℂ := (z : ℂ) ^ 2
  let γ : ℂ → ℂ := fun p ↦ g (s₀, p)
  have hq₀ : (s₀, p₀) = (royalGeodesic z : ℂ × ℂ) := (coe_royalGeodesic z).symm
  have hmem₀ : (s₀, p₀) ∈ symmetrizedBidisc := hq₀ ▸ (royalGeodesic z).2
  have hg_at : DifferentiableAt ℂ g (s₀, p₀) :=
    hg_diff.differentiableAt (isOpen_symmetrizedBidisc.mem_nhds hmem₀)
  have hγ_at : DifferentiableAt ℂ γ p₀ :=
    hg_at.comp p₀ ((differentiableAt_const s₀).prodMk differentiableAt_id)
  have hB_eq : partialP G (royalGeodesic z) = deriv γ p₀ := by
    simpa [s₀, p₀, γ, coe_royalGeodesic] using partialP_eq_deriv hg_diff hGg (royalGeodesic z)
  have hγ : HasDerivAt γ (partialP G (royalGeodesic z)) p₀ := by
    rw [hB_eq]; exact hγ_at.hasDerivAt
  have hγ0 : γ p₀ = (z : ℂ) := by
    dsimp only [γ]
    rw [hq₀, hGg (royalGeodesic z), hG.left_inv z]
  have hΦ_at : DifferentiableAt ℂ Φ (γ p₀) := by
    rw [hγ0]
    exact hΦd.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr z.norm_lt_one))
  have hΦγ : HasDerivAt (fun p ↦ Φ (γ p)) (deriv Φ (γ p₀) * partialP G (royalGeodesic z)) p₀ :=
    hΦ_at.hasDerivAt.comp p₀ hγ
  have hleft : HasDerivAt (fun p ↦ 2 * γ p - s₀ + (2 * p - s₀ * γ p) * Φ (γ p))
      (2 * partialP G (royalGeodesic z) - 0 +
        ((2 - s₀ * partialP G (royalGeodesic z)) * Φ (γ p₀) +
          (2 * p₀ - s₀ * γ p₀) * (deriv Φ (γ p₀) * partialP G (royalGeodesic z)))) p₀ :=
    (((hasDerivAt_const p₀ (2 : ℂ)).mul hγ |>.congr_deriv (by ring)).sub_const s₀).add
      ((((hasDerivAt_id p₀).const_mul (2 : ℂ) |>.congr_deriv (by ring)).sub
        (hγ.const_mul s₀)).mul hΦγ)
  have hev0 : (fun p ↦ 2 * γ p - s₀ + (2 * p - s₀ * γ p) * Φ (γ p)) =ᶠ[𝓝 p₀] 0 := by
    have hopen : IsOpen {p : ℂ | (s₀, p) ∈ symmetrizedBidisc} :=
      isOpen_symmetrizedBidisc.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen.mem_nhds hmem₀] with p hp
    have hgp : γ p = (G ⟨(s₀, p), hp⟩ : ℂ) := hGg ⟨(s₀, p), hp⟩
    dsimp only [Pi.zero_apply]
    rw [hgp, hΦ (G ⟨(s₀, p), hp⟩), ← royalImplicitEq_apply]
    exact royalLeftInverse_spec hφ ⟨(s₀, p), hp⟩
  have hderiv0 := hleft.unique ((hasDerivAt_const p₀ (0 : ℂ)).congr_of_eventuallyEq hev0)
  rw [hγ0, hΦ z, show 2 * p₀ - s₀ * (z : ℂ) = 0 by dsimp only [s₀, p₀]; ring, zero_mul, add_zero,
    sub_zero] at hderiv0
  have hmul : partialP G (royalGeodesic z) =
      φ z * ((z : ℂ) * partialP G (royalGeodesic z) - 1) := by
    dsimp only [s₀] at hderiv0
    linear_combination hderiv0 / 2
  rw [royalSchurOfLeftInverse_apply]
  exact div_eq_of_eq_mul (mul_partialP_royalGeodesic_sub_one_ne_zero hG z) hmul

/-- Every Lempert left inverse of `royalGeodesic` equals `royalLeftInverse φ` for a unique
`φ ∈ schurClass`. -/
theorem existsUnique_schurClass_eq_of_isLempertLeftInverse_royalGeodesic
    {G : symmetrizedBidisc → 𝔻} (hG : IsLempertLeftInverse royalGeodesic G) :
    ∃! φ : 𝔻 → ℂ, φ ∈ schurClass ∧ G = royalLeftInverse φ := by
  let φ := royalSchurOfLeftInverse G
  have hφ : φ ∈ schurClass := royalSchurOfLeftInverse_mem_schurClass hG.isHolomorphicLeftInverse
  refine ⟨φ, ⟨hφ, ?_⟩, fun ψ ⟨hψ, hGψ⟩ ↦ ?_⟩
  · ext q
    let z : 𝔻 := G q
    have hker := (isLempertLeftInverse_symmetrizedBidisc_iff
      isHolomorphicDisc_royalGeodesic G).mp hG |>.2 z q
    have hlin := hker.mp rfl
    rw [coe_royalGeodesic, partialS_royalGeodesic_eq hG.isHolomorphicLeftInverse z,
      partialP_royalGeodesic_eq hG.isHolomorphicLeftInverse z] at hlin
    simp only at hlin
    have hden1 : 1 - (z : ℂ) * φ z ≠ 0 := one_sub_mul_royalSchur_ne_zero hφ z
    have hden2 : (z : ℂ) * φ z - 1 ≠ 0 := fun h0 ↦ hden1 (by linear_combination -h0)
    have hEq0 : royalImplicitEq φ q.1.1 q.1.2 z = 0 := by
      have hdiv : -(2 * (z : ℂ) - q.1.1 + (2 * q.1.2 - q.1.1 * (z : ℂ)) * φ z) /
          (2 * (1 - (z : ℂ) * φ z)) = 0 := by
        change ((q.1.1 - 2 * (z : ℂ)) * ((1 + (z : ℂ) * φ z) / (2 * (1 - (z : ℂ) * φ z))) +
          (q.1.2 - (z : ℂ) ^ 2) * (φ z / ((z : ℂ) * φ z - 1))) = 0 at hlin
        rw [← hlin]
        field_simp [hden1, hden2]
        ring
      rw [div_eq_zero_iff] at hdiv
      have h2den : (2 * (1 - (z : ℂ) * φ z)) ≠ 0 := mul_ne_zero (by norm_num) hden1
      rw [royalImplicitEq_apply]
      exact neg_eq_zero.mp (hdiv.resolve_right h2den)
    exact congrArg UnitDisc.coe ((eq_royalLeftInverse_iff hφ q z).mpr hEq0)
  · rw [← royalSchurOfLeftInverse_royalLeftInverse hψ, ← hGψ]

/-- Complete classification: `G : symmetrizedBidisc → 𝔻` is a Lempert left inverse of
`royalGeodesic` if and only if `G = royalLeftInverse φ` for some `φ ∈ schurClass`. -/
theorem isLempertLeftInverse_royalGeodesic_iff (G : symmetrizedBidisc → 𝔻) :
    IsLempertLeftInverse royalGeodesic G ↔ ∃ φ ∈ schurClass, G = royalLeftInverse φ :=
  ⟨fun hG ↦ let ⟨φ, hφ, _⟩ := existsUnique_schurClass_eq_of_isLempertLeftInverse_royalGeodesic hG
      ⟨φ, hφ⟩,
    fun ⟨_, hφ, hEq⟩ ↦ hEq ▸ isLempertLeftInverse_royalLeftInverse hφ⟩

/-- Denominator guard: for any `c : ℂ` with `‖c‖ ≤ 1` and `q : symmetrizedBidisc`,
`2 - q.1.1 * c ≠ 0`. -/
theorem two_sub_fst_mul_ne_zero {c : ℂ} (hc : ‖c‖ ≤ 1) (q : symmetrizedBidisc) :
    2 - q.1.1 * c ≠ 0 := by
  intro h0
  have h1 : q.1.1 * c = 2 := by linear_combination -h0
  have hlt : ‖q.1.1 * c‖ < 2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans_lt
      (norm_fst_lt_two_of_mem_symmetrizedBidisc q.2)
  rw [h1, Complex.norm_ofNat] at hlt
  exact lt_irrefl 2 hlt

/-- Explicit rational formula for `royalLeftInverse (fun _ ↦ c)` when `‖c‖ ≤ 1`. -/
theorem coe_royalLeftInverse_const {c : ℂ} (hc : ‖c‖ ≤ 1) (q : symmetrizedBidisc) :
    (royalLeftInverse (fun _ ↦ c) q : ℂ) = (q.1.1 - 2 * q.1.2 * c) / (2 - q.1.1 * c) := by
  have hspec := royalLeftInverse_spec (const_mem_schurClass hc) q
  rw [royalImplicitEq_apply] at hspec
  refine eq_div_of_mul_eq (two_sub_fst_mul_ne_zero hc q) ?_
  linear_combination hspec

/-- Quadratic fibre characterization of `royalLeftInverse (fun w : 𝔻 ↦ (w : ℂ))` on
`symmetrizedBidisc`. -/
theorem eq_royalLeftInverse_coe_iff (q : symmetrizedBidisc) (z : 𝔻) :
    z = royalLeftInverse (fun w : 𝔻 ↦ (w : ℂ)) q ↔
      q.1.1 * (z : ℂ) ^ 2 - 2 * (q.1.2 + 1) * (z : ℂ) + q.1.1 = 0 := by
  rw [eq_royalLeftInverse_iff coe_mem_schurClass q z, royalImplicitEq_apply]
  constructor <;> intro h <;> linear_combination -h

/-- Quadratic equation satisfied by `royalLeftInverse (fun w : 𝔻 ↦ (w : ℂ)) q` on
`symmetrizedBidisc`. -/
theorem royalLeftInverse_coe_quadratic (q : symmetrizedBidisc) :
    q.1.1 * (royalLeftInverse (fun w : 𝔻 ↦ (w : ℂ)) q : ℂ) ^ 2 -
      2 * (q.1.2 + 1) * (royalLeftInverse (fun w : 𝔻 ↦ (w : ℂ)) q : ℂ) + q.1.1 = 0 :=
  (eq_royalLeftInverse_coe_iff q (royalLeftInverse (fun w : 𝔻 ↦ (w : ℂ)) q)).mp rfl

/-- Zwonek representation of `royalLeftInverse φ q` for any `φ ∈ schurClass` and
`q : symmetrizedBidisc`. -/
theorem coe_royalLeftInverse_eq_zwonekForm {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass)
    (q : symmetrizedBidisc) :
    (royalLeftInverse φ q : ℂ) =
      (q.1.1 - 2 * q.1.2 * φ (royalLeftInverse φ q)) /
        (2 - q.1.1 * φ (royalLeftInverse φ q)) := by
  have hspec := royalLeftInverse_spec hφ q
  rw [royalImplicitEq_apply] at hspec
  have hden := two_sub_fst_mul_ne_zero ((mem_schurClass.mp hφ).2 (royalLeftInverse φ q)) q
  refine eq_div_of_mul_eq hden ?_
  linear_combination hspec

/-- Zwonek-form classification: `G` is a Lempert left inverse of `royalGeodesic` if and only if
there exists `φ ∈ schurClass` with `(G q : ℂ) = (q.1.1 - 2 * q.1.2 * φ (royalLeftInverse φ q)) /
(2 - q.1.1 * φ (royalLeftInverse φ q))` for all `q : symmetrizedBidisc`. -/
theorem isLempertLeftInverse_royalGeodesic_iff_zwonekForm (G : symmetrizedBidisc → 𝔻) :
    IsLempertLeftInverse royalGeodesic G ↔
      ∃ φ ∈ schurClass, ∀ q : symmetrizedBidisc,
        (G q : ℂ) =
          (q.1.1 - 2 * q.1.2 * φ (royalLeftInverse φ q)) /
            (2 - q.1.1 * φ (royalLeftInverse φ q)) := by
  rw [isLempertLeftInverse_royalGeodesic_iff]
  refine ⟨fun ⟨φ, hφ, hEq⟩ ↦ ⟨φ, hφ, fun q ↦ ?_⟩, fun ⟨φ, hφ, hform⟩ ↦ ⟨φ, hφ, ?_⟩⟩
  · rw [hEq]; exact coe_royalLeftInverse_eq_zwonekForm hφ q
  · ext q
    rw [hform q, ← coe_royalLeftInverse_eq_zwonekForm hφ q]

end RoyalClassificationAndRemarks

section RoyalPathConnectedness

private lemma continuous_royalLeftInverse_homotopy {φ₀ φ₁ : 𝔻 → ℂ} (hφ₀ : φ₀ ∈ schurClass)
    (hφ₁ : φ₁ ∈ schurClass) :
    Continuous (fun p : unitInterval × symmetrizedBidisc ↦
      royalLeftInverse ((1 - (p.1 : ℝ)) • φ₀ + (p.1 : ℝ) • φ₁) p.2) := by
  let φMix : ℝ → 𝔻 → ℂ := fun t ↦ (1 - t) • φ₀ + t • φ₁
  have hφMix : ∀ t : unitInterval, φMix (t : ℝ) ∈ schurClass := fun t ↦
    convex_schurClass hφ₀ hφ₁ (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  let F : unitInterval × symmetrizedBidisc → 𝔻 := fun p ↦ royalLeftInverse (φMix (p.1 : ℝ)) p.2
  change Continuous F
  rw [UnitDisc.isEmbedding_coe.continuous_iff, continuous_iff_continuousAt]
  intro p₀
  let u : unitInterval × symmetrizedBidisc → ℂ := fun p ↦ (F p : ℂ)
  refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun p ↦ mem_closedBall_zero_iff.mpr (F p).norm_lt_one.le)
    fun wStar hw_cb hw_cl ↦ ?_
  let l : Filter (unitInterval × symmetrizedBidisc) := 𝓝 p₀ ⊓ Filter.comap u (𝓝 wStar)
  have hl_ne : l.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    obtain ⟨U, hU, V, hV, hdisj⟩ := Filter.inf_eq_bot_iff.mp hbot
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV
    obtain ⟨p, hpW, hpU⟩ := ((hw_cl.frequently hW).and_eventually hU).exists
    have hmem : p ∈ U ∩ V := ⟨hpU, hWV hpW⟩
    rw [hdisj] at hmem
    exact hmem
  have hl_p : Tendsto id l (𝓝 p₀) := tendsto_id.mono_left inf_le_left
  have hl_u : Tendsto u l (𝓝 wStar) := tendsto_comap.mono_left inf_le_right
  have hl_s : Tendsto (fun p : unitInterval × symmetrizedBidisc ↦ p.2.1.1) l (𝓝 p₀.2.1.1) :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.tendsto.comp
      hl_p
  have hl_p2 : Tendsto (fun p : unitInterval × symmetrizedBidisc ↦ p.2.1.2) l (𝓝 p₀.2.1.2) :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.tendsto.comp
      hl_p
  have hle_pt : ∀ p : unitInterval × symmetrizedBidisc,
      ‖2 * u p - p.2.1.1‖ ≤ ‖2 * p.2.1.2 - p.2.1.1 * u p‖ := fun p ↦ by
    have hspec := royalLeftInverse_spec (hφMix p.1) p.2
    rw [royalImplicitEq_apply] at hspec
    have h2 : 2 * u p - p.2.1.1 = -((2 * p.2.1.2 - p.2.1.1 * u p) * φMix (p.1 : ℝ) (F p)) := by
      dsimp only [u, F]; linear_combination hspec
    rw [h2, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mem_schurClass.mp (hφMix p.1)).2 (F p))
  have hle_lim : ‖2 * wStar - p₀.2.1.1‖ ≤ ‖2 * p₀.2.1.2 - p₀.2.1.1 * wStar‖ :=
    le_of_tendsto_of_tendsto'
      ((hl_u.const_mul 2).sub hl_s |>.norm)
      ((hl_p2.const_mul 2).sub (hl_s.mul hl_u) |>.norm)
      hle_pt
  have hw_ne_one : ‖wStar‖ ≠ 1 := fun h1 ↦
    (norm_two_mul_snd_sub_fst_mul_lt p₀.2.2 h1).not_ge hle_lim
  have hw_lt : ‖wStar‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hw_cb) hw_ne_one
  let zStar : 𝔻 := UnitDisc.mk wStar hw_lt
  have hl_F : Tendsto F l (𝓝 zStar) := UnitDisc.isEmbedding_coe.tendsto_nhds_iff.mpr hl_u
  have hl_t : Tendsto (fun p : unitInterval × symmetrizedBidisc ↦ (p.1 : ℝ)) l (𝓝 (p₀.1 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hl_p
  have hφ₀_cont : Continuous φ₀ := (mem_schurClass.mp hφ₀).1.continuous
  have hφ₁_cont : Continuous φ₁ := (mem_schurClass.mp hφ₁).1.continuous
  have hl_φ₀ : Tendsto (fun p ↦ φ₀ (F p)) l (𝓝 (φ₀ zStar)) :=
    (hφ₀_cont.tendsto zStar).comp hl_F
  have hl_φ₁ : Tendsto (fun p ↦ φ₁ (F p)) l (𝓝 (φ₁ zStar)) :=
    (hφ₁_cont.tendsto zStar).comp hl_F
  have hl_eq : Tendsto (fun p ↦ royalImplicitEq (φMix (p.1 : ℝ)) p.2.1.1 p.2.1.2 (F p)) l
      (𝓝 (royalImplicitEq (φMix (p₀.1 : ℝ)) p₀.2.1.1 p₀.2.1.2 zStar)) := by
    simp only [royalImplicitEq_apply]
    have hl_mix : Tendsto (fun p ↦ φMix (p.1 : ℝ) (F p)) l (𝓝 (φMix (p₀.1 : ℝ) zStar)) := by
      have hm1 : Tendsto (fun p : unitInterval × symmetrizedBidisc ↦ ((1 - (p.1 : ℝ) : ℝ) : ℂ)) l
          (𝓝 ((1 - (p₀.1 : ℝ) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.sub hl_t))
      have hm2 : Tendsto (fun p : unitInterval × symmetrizedBidisc ↦ ((p.1 : ℝ) : ℂ)) l
          (𝓝 ((p₀.1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp hl_t
      simpa only [φMix, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using
        (hm1.mul hl_φ₀).add (hm2.mul hl_φ₁)
    exact ((hl_u.const_mul 2).sub hl_s).add (((hl_p2.const_mul 2).sub (hl_s.mul hl_u)).mul hl_mix)
  have heq0 : royalImplicitEq (φMix (p₀.1 : ℝ)) p₀.2.1.1 p₀.2.1.2 zStar = 0 := by
    have hconst : Tendsto (fun p : unitInterval × symmetrizedBidisc ↦
        royalImplicitEq (φMix (p.1 : ℝ)) p.2.1.1 p.2.1.2 (F p)) l (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Eventually.of_forall fun p ↦ (royalLeftInverse_spec (hφMix p.1) p.2).symm)
    exact tendsto_nhds_unique hl_eq hconst
  have hz_eq : zStar = F p₀ := (eq_royalLeftInverse_iff (hφMix p₀.1) p₀.2 zStar).mpr heq0
  exact congrArg UnitDisc.coe hz_eq

/-- The set `lempertLeftInversesContinuous royalGeodesic` of all Lempert left inverses of
`royalGeodesic` is path connected in the compact-open topology on `C(symmetrizedBidisc, 𝔻)`. -/
theorem isPathConnected_compactOpen_lempertLeftInverses_royalGeodesic :
    IsPathConnected (lempertLeftInversesContinuous royalGeodesic) := by
  let G₀ : C(symmetrizedBidisc, 𝔻) :=
    ⟨royalLeftInverse (fun _ ↦ 0),
      (isLempertLeftInverse_royalLeftInverse
        (const_mem_schurClass (by norm_num))).isHolomorphicLeftInverse.continuous⟩
  have hG₀ : G₀ ∈ lempertLeftInversesContinuous royalGeodesic :=
    mem_lempertLeftInversesContinuous.mpr
      (isLempertLeftInverse_royalLeftInverse (const_mem_schurClass (by norm_num)))
  refine ⟨G₀, hG₀, fun G₁ hG₁ ↦ ?_⟩
  rw [mem_lempertLeftInversesContinuous, isLempertLeftInverse_royalGeodesic_iff] at hG₁
  obtain ⟨φ₁, hφ₁, hEq₁⟩ := hG₁
  have hφ₀ : (fun _ : 𝔻 ↦ (0 : ℂ)) ∈ schurClass := const_mem_schurClass (by norm_num)
  let F : C(unitInterval × symmetrizedBidisc, 𝔻) :=
    ⟨_, continuous_royalLeftInverse_homotopy hφ₀ hφ₁⟩
  let γmap : C(unitInterval, C(symmetrizedBidisc, 𝔻)) := ContinuousMap.curry F
  refine ⟨⟨γmap, ?_, ?_⟩, fun t ↦ ?_⟩
  · refine ContinuousMap.ext fun q ↦ ?_
    change F (0, q) = G₀ q
    dsimp only [F, G₀, ContinuousMap.coe_mk]
    simp
  · refine ContinuousMap.ext fun q ↦ ?_
    change F (1, q) = G₁ q
    dsimp only [F, ContinuousMap.coe_mk]
    simp [hEq₁]
  · rw [mem_lempertLeftInversesContinuous]
    change IsLempertLeftInverse royalGeodesic (γmap t)
    have hmem : (1 - (t : ℝ)) • (fun _ : 𝔻 ↦ (0 : ℂ)) + (t : ℝ) • φ₁ ∈ schurClass :=
      convex_schurClass hφ₀ hφ₁ (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    have hfun : ⇑(γmap t) =
        royalLeftInverse ((1 - (t : ℝ)) • (fun _ : 𝔻 ↦ (0 : ℂ)) + (t : ℝ) • φ₁) := by
      ext q; rfl
    rw [hfun]
    exact isLempertLeftInverse_royalLeftInverse hmem

/-- The set `lempertLeftInverses royalGeodesic` of all Lempert left inverses of `royalGeodesic`
is path connected in the pointwise topology. -/
theorem isPathConnected_lempertLeftInverses_royalGeodesic :
    IsPathConnected (lempertLeftInverses royalGeodesic) :=
  isPathConnected_lempertLeftInverses_of_compactOpen
    isPathConnected_compactOpen_lempertLeftInverses_royalGeodesic

end RoyalPathConnectedness

section NonVacuityAndErrataWitness

/-- Intended-domain non-vacuity: `royalLeftInverse (fun _ ↦ 0)` and
`royalLeftInverse (fun z : 𝔻 ↦ (z : ℂ))` are distinct Lempert left inverses of `royalGeodesic`. -/
theorem royalLeftInverse_zero_ne_coe :
    royalLeftInverse (fun _ ↦ 0) ≠ royalLeftInverse (fun z : 𝔻 ↦ (z : ℂ)) ∧
      royalLeftInverse (fun _ ↦ 0) ∈ lempertLeftInverses royalGeodesic ∧
      royalLeftInverse (fun z : 𝔻 ↦ (z : ℂ)) ∈ lempertLeftInverses royalGeodesic := by
  have h0 : (fun _ : 𝔻 ↦ (0 : ℂ)) ∈ schurClass := const_mem_schurClass (by norm_num)
  have h1 : (fun z : 𝔻 ↦ (z : ℂ)) ∈ schurClass := coe_mem_schurClass
  refine ⟨fun hEq ↦ ?_, mem_lempertLeftInverses.mpr (isLempertLeftInverse_royalLeftInverse h0),
    mem_lempertLeftInverses.mpr (isLempertLeftInverse_royalLeftInverse h1)⟩
  let q₀ : symmetrizedBidisc :=
    ⟨((1 / 2 : ℂ), (0 : ℂ)), by rw [mem_symmetrizedBidisc_iff]; norm_num⟩
  have hval0 : (royalLeftInverse (fun _ ↦ 0) q₀ : ℂ) = 1 / 4 := by
    rw [coe_royalLeftInverse_const (by norm_num)]
    norm_num [q₀]
  have hspec1 := royalLeftInverse_spec h1 q₀
  rw [← hEq, royalImplicitEq_apply] at hspec1
  change 2 * (royalLeftInverse (fun _ ↦ 0) q₀ : ℂ) - q₀.1.1 +
    (2 * q₀.1.2 - q₀.1.1 * (royalLeftInverse (fun _ ↦ 0) q₀ : ℂ)) *
      (royalLeftInverse (fun _ ↦ 0) q₀ : ℂ) = 0 at hspec1
  rw [hval0] at hspec1
  norm_num [q₀] at hspec1

/-- For every `z : 𝔻`, the pair `((z : ℂ), (z : ℂ) ^ 2)` belongs to `symmetrizedBidisc`. -/
theorem royalGeodesicLiteral_mem_symmetrizedBidisc (z : 𝔻) :
    ((z : ℂ), (z : ℂ) ^ 2) ∈ symmetrizedBidisc := by
  rw [mem_symmetrizedBidisc_iff]
  have hid : (z : ℂ) - starRingEnd ℂ (z : ℂ) * (z : ℂ) ^ 2 =
      (z : ℂ) * ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ (z : ℂ) * (z : ℂ) = (‖(z : ℂ)‖ : ℂ) ^ 2 := by
      rw [Complex.conj_mul']
    push_cast
    linear_combination -(z : ℂ) * hconj
  have hpos : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := sub_pos.mpr z.sq_norm_lt_one
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_pow]
  have hfac : 1 - (‖(z : ℂ)‖ ^ 2) ^ 2 = (1 - ‖(z : ℂ)‖ ^ 2) * (1 + ‖(z : ℂ)‖ ^ 2) := by ring
  rw [hfac]
  nlinarith [z.norm_lt_one, sq_nonneg ‖(z : ℂ)‖]

/-- Literal map $\lambda \mapsto (\lambda, \lambda^2)$ from `𝔻` into `symmetrizedBidisc`. -/
def royalGeodesicLiteral (z : 𝔻) : symmetrizedBidisc :=
  ⟨((z : ℂ), (z : ℂ) ^ 2), royalGeodesicLiteral_mem_symmetrizedBidisc z⟩

/-- Definitional unfolding of `royalGeodesicLiteral`. -/
theorem royalGeodesicLiteral_def (z : 𝔻) :
    royalGeodesicLiteral z =
      ⟨((z : ℂ), (z : ℂ) ^ 2), royalGeodesicLiteral_mem_symmetrizedBidisc z⟩ := by rfl

@[simp, grind =] theorem coe_royalGeodesicLiteral (z : 𝔻) :
    (royalGeodesicLiteral z : ℂ × ℂ) = ((z : ℂ), (z : ℂ) ^ 2) := by rfl

/-- Counterexample showing that `royalLeftInverse (fun _ ↦ 0)` is not a holomorphic left inverse
of the literal formula `royalGeodesicLiteral` (`z ↦ (z, z^2)`). -/
theorem not_isHolomorphicLeftInverse_royalGeodesicLiteral_zero :
    ¬ IsHolomorphicLeftInverse royalGeodesicLiteral (royalLeftInverse (fun _ ↦ 0)) := by
  intro h
  let z₀ : 𝔻 := UnitDisc.mk (1 / 2 : ℂ) (by norm_num)
  have hinv := congrArg UnitDisc.coe (h.left_inv z₀)
  rw [coe_royalLeftInverse_const (c := 0) (by norm_num), coe_royalGeodesicLiteral] at hinv
  norm_num [z₀] at hinv

end NonVacuityAndErrataWitness

end Papers.arxiv_2610_34355
