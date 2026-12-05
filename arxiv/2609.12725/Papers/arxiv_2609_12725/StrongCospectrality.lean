module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarojini Mohapatra, Hiranmoy Pal,
   "Fractional revival in complementary prisms of graphs", arXiv:2609.12725,
   https://arxiv.org/abs/2609.12725v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12725.QuantumWalk

/-!
# Fixed States, Strong Cospectrality, and Isomorphism Transfer

Section 2 spectral characterizations and isomorphism transfer lemmas of Mohapatra and Pal
(*Fractional revival in complementary prisms of graphs*, `arXiv:2609.12725v1`):
characterization of fixed states as eigenvectors (Proposition, L150), necessity of strong
cospectrality and periodicity for PST (`\cite[Lemma 5.1]{god7}`), eigenvector characterization of
strong cospectrality for pair and plus states (Proposition `\label{6p2}`), and graph-isomorphism
invariance of quantum walks, `HasPairPST`, and `HasPlusPST`.

## Main declarations

- `exp_smul_eigenProjection_eq_of_walk`: eigenvalue-projection action of `U_M(τ) u = γ v`.
- `isFixedRealState_iff_eigenvector`, `isFixedRealState_iff_activeEigenvalues_singleton`:
  Proposition (L150).
- `HasRealPSTAt.isPeriodicRealAt_two_mul`, `HasRealPST.isPeriodicReal`,
  `HasRealPST.areStronglyCospectralReal`: Lemma 5.1 `[god7]` (L156, L162).
- `areStronglyCospectralReal_pairState_iff`, `areStronglyCospectralReal_plusState_iff`:
  Proposition `\label{6p2}` (L158).
- `graphMatrix_reindex`, `iso_matrixWalk_mulVec`, `iso_hasPairPST_iff`, `iso_hasPlusPST_iff`.

## Source correspondence

Corresponds to Section 2 of `ComplementaryPrism2026.tex` (`arXiv:2609.12725v1`):
- Prop. (L150): `isFixedRealState_iff_eigenvector`,
  `isFixedRealState_iff_activeEigenvalues_singleton`.
- Lemma 5.1 `[god7]` (L156, L162): `HasRealPST.areStronglyCospectralReal`,
  `HasRealPSTAt.isPeriodicRealAt_two_mul`, `HasRealPST.isPeriodicReal`.
- Prop. `\label{6p2}` (L158): `areStronglyCospectralReal_pairState_iff`,
  `areStronglyCospectralReal_plusState_iff`.

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2609_12725

section IsoAndSpectralProps

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma complex_eq_one_or_neg_one {z : ℂ} (hnorm : ‖z‖ = 1) (him : z.im = 0) :
    z = 1 ∨ z = -1 := by
  have hsq : z.re ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq, hnorm, one_pow] at h; exact h
  exact (sq_eq_one_iff.mp hsq).imp (fun h ↦ Complex.ext h him)
    fun h ↦ Complex.ext (by simpa using h) (by simpa using him)

/-- If `u, v : V → ℝ` satisfy `U_M(τ) u = γ v`, then `exp(i τ θ) • E_θ u = γ • E_θ v` for
every `θ : ℝ`. -/
theorem exp_smul_eigenProjection_eq_of_walk {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V → ℝ} {τ : ℝ} {γ : ℂ}
    (hpst : matrixWalk M τ *ᵥ (Complex.ofReal ∘ u) = γ • (Complex.ofReal ∘ v)) (θ : ℝ) :
    Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) •
        (Complex.ofReal ∘ ⇑(hM.eigenProjection θ (WithLp.toLp 2 u))) =
      γ • (Complex.ofReal ∘ ⇑(hM.eigenProjection θ (WithLp.toLp 2 v))) := by
  rw [matrixWalk_mulVec_eq_sum_eigenProjection hM τ u] at hpst
  have hdot (w : V → ℝ) (hw : M *ᵥ w = θ • w) :
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * ((u ⬝ᵥ w : ℝ) : ℂ) =
        γ * ((v ⬝ᵥ w : ℝ) : ℂ) := by
    have hdot_eq := congrArg (fun z : V → ℂ ↦ (Complex.ofReal ∘ w) ⬝ᵥ z) hpst
    simp only [dotProduct, Function.comp_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum] at hdot_eq
    rw [Finset.sum_comm] at hdot_eq
    have hsum_L : (∑ μ ∈ hM.spectrumFinset, ∑ x : V,
        (w x : ℂ) * (Complex.exp (Complex.I * (τ : ℂ) * (μ : ℂ)) *
          ((hM.eigenProjection μ (WithLp.toLp 2 u) x : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * ((u ⬝ᵥ w : ℝ) : ℂ) := by
      have hterm (μ : ℝ) : (∑ x : V, (w x : ℂ) * (Complex.exp (Complex.I * (τ : ℂ) * (μ : ℂ)) *
          ((hM.eigenProjection μ (WithLp.toLp 2 u) x : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (τ : ℂ) * (μ : ℂ)) *
            (((⇑(hM.eigenProjection μ (WithLp.toLp 2 u)) ⬝ᵥ w : ℝ)) : ℂ) := by
        simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      simp_rw [hterm]
      have hproj (μ : ℝ) (hμ : μ ≠ θ) :
          ⇑(hM.eigenProjection μ (WithLp.toLp 2 u)) ⬝ᵥ w = 0 := by
        have hv_eq : w = ⇑(hM.eigenProjection θ (WithLp.toLp 2 w)) := by
          rw [eigenProjection_of_eigenvector hM hw θ,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        rw [hv_eq]; exact dotProduct_eigenProjection_of_ne hM hμ _ _
      by_cases hθ : θ ∈ hM.spectrumFinset
      · rw [Finset.sum_eq_single θ]
        · rw [eigenProjection_dotProduct_eigenvector hM u hw]
        · intro μ _ hne; rw [hproj μ hne]; simp
        · intro hc; exact absurd hθ hc
      · rw [Finset.sum_eq_zero fun μ hμ ↦ by rw [hproj μ (fun heq ↦ hθ (heq ▸ hμ))]; simp]
        have huw : u ⬝ᵥ w = 0 := by
          rw [← eigenProjection_dotProduct_eigenvector hM u hw,
            hM.eigenProjection_eq_zero_of_notMem hθ]; simp
        simp [huw]
    have hsum_R : (∑ x : V, (w x : ℂ) * (γ * (v x : ℂ))) = γ * ((v ⬝ᵥ w : ℝ) : ℂ) := by
      rw [dotProduct_comm, dotProduct, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by push_cast; ring
    rw [hsum_L, hsum_R] at hdot_eq
    exact hdot_eq
  ext x
  let wx : V → ℝ := ⇑(hM.eigenProjection θ (WithLp.toLp 2 (Pi.single x 1)))
  have hwx_eig : M *ᵥ wx = θ • wx := eigenProjection_mulVec hM θ _
  have hxu : u ⬝ᵥ wx = (hM.eigenProjection θ (WithLp.toLp 2 u)) x := by
    have h1 := hM.inner_eigenProjection_left θ (WithLp.toLp 2 u) (WithLp.toLp 2 (Pi.single x 1))
    have h2 := hM.inner_eigenProjection_left θ (WithLp.toLp 2 (Pi.single x 1)) (WithLp.toLp 2 u)
    have h3 : inner ℝ (WithLp.toLp 2 u) (hM.eigenProjection θ (WithLp.toLp 2 (Pi.single x 1))) =
        inner ℝ (hM.eigenProjection θ (WithLp.toLp 2 u))
          (hM.eigenProjection θ (WithLp.toLp 2 (Pi.single x 1))) := by
      rw [real_inner_comm, h2, real_inner_comm]
    have heq := h1.trans h3.symm
    simpa [wx, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_single, dotProduct_comm] using
      heq.symm
  have hxv : v ⬝ᵥ wx = (hM.eigenProjection θ (WithLp.toLp 2 v)) x := by
    have h1 := hM.inner_eigenProjection_left θ (WithLp.toLp 2 v) (WithLp.toLp 2 (Pi.single x 1))
    have h2 := hM.inner_eigenProjection_left θ (WithLp.toLp 2 (Pi.single x 1)) (WithLp.toLp 2 v)
    have h3 : inner ℝ (WithLp.toLp 2 v) (hM.eigenProjection θ (WithLp.toLp 2 (Pi.single x 1))) =
        inner ℝ (hM.eigenProjection θ (WithLp.toLp 2 v))
          (hM.eigenProjection θ (WithLp.toLp 2 (Pi.single x 1))) := by
      rw [real_inner_comm, h2, real_inner_comm]
    have heq := h1.trans h3.symm
    simpa [wx, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_single, dotProduct_comm] using
      heq.symm
  have hdx := hdot wx hwx_eig
  rw [hxu, hxv] at hdx
  simpa only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] using hdx

/-- **Fixed state characterization (Prop, Sec. 2, citing Godsil–Kirkland–Monterde)**:
`u ≠ 0` is a fixed state relative to real symmetric `M` iff `u` is an eigenvector of `M`. -/
theorem isFixedRealState_iff_eigenvector {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V → ℝ) :
    IsFixedRealState M u ↔ u ≠ 0 ∧ ∃ θ : ℝ, M *ᵥ u = θ • u := by
  rw [isFixedRealState_def]
  constructor
  · rintro ⟨hu, hfix⟩
    refine ⟨hu, ?_⟩
    obtain ⟨θ₀, hθ₀⟩ := activeEigenvalues_nonempty_of_ne_zero hM hu
    have huniq : ∀ θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u), θ = θ₀ := by
      intro θ hθ
      by_contra hne
      let t : ℝ := Real.pi / (θ - θ₀)
      obtain ⟨γ, _, hwalk⟩ := hfix t
      have hpe := exp_smul_eigenProjection_eq_of_walk hM hwalk
      have get_exp : ∀ μ ∈ hM.activeEigenvalues (WithLp.toLp 2 u),
          Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ)) = γ := fun μ hμ ↦ by
        have hneμ := (hM.mem_activeEigenvalues_iff _ _).mp hμ
        obtain ⟨x, hx⟩ : ∃ x : V, (hM.eigenProjection μ (WithLp.toLp 2 u)) x ≠ 0 := by
          by_contra hall; push Not at hall; exact hneμ (WithLp.ofLp_injective 2 (funext hall))
        have hpx := congrFun (hpe μ) x
        simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hpx
        exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hx) hpx
      have heq := (get_exp θ hθ).trans (get_exp θ₀ hθ₀).symm
      have hdiv : Complex.exp (Complex.I * (t : ℂ) * ((θ - θ₀ : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * (t : ℂ) * ((θ - θ₀ : ℝ) : ℂ) =
            Complex.I * (t : ℂ) * (θ : ℂ) - Complex.I * (t : ℂ) * (θ₀ : ℂ) by push_cast; ring,
          Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
      have hpi : Complex.I * (t : ℂ) * ((θ - θ₀ : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
        dsimp [t]
        rw [mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hne), mul_comm]
      rw [hpi, Complex.exp_pi_mul_I] at hdiv
      norm_num at hdiv
    refine ⟨θ₀, ?_⟩
    have hu_eq : u = ⇑(hM.eigenProjection θ₀ (WithLp.toLp 2 u)) := by
      have hs := sum_eigenProjection_ofLp hM u
      by_cases hθ₀_spec : θ₀ ∈ hM.spectrumFinset
      · rw [Finset.sum_eq_single θ₀] at hs
        · exact hs.symm
        · intro θ _ hne
          by_contra h0
          have hmem : θ ∈ hM.activeEigenvalues (WithLp.toLp 2 u) :=
            (hM.mem_activeEigenvalues_iff _ _).mpr (fun heq ↦ h0 (by simp [heq]))
          exact hne (huniq θ hmem)
        · intro hc; exact absurd hθ₀_spec hc
      · exact absurd ((hM.activeEigenvalues_subset_spectrumFinset _) hθ₀) hθ₀_spec
    rw [hu_eq, eigenProjection_mulVec]
  · rintro ⟨hu, θ, heig⟩
    refine ⟨hu, fun t ↦ ⟨Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)), ?_, ?_⟩⟩
    · rw [show Complex.I * (t : ℂ) * (θ : ℂ) = ((t * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · rw [matrixWalk_mulVec_eq_sum_eigenProjection hM t u]
      have heig_proj : ∀ μ : ℝ,
          ⇑(hM.eigenProjection μ (WithLp.toLp 2 u)) = if μ = θ then u else 0 :=
        fun μ ↦ eigenProjection_of_eigenvector hM heig μ
      by_cases hθ : θ ∈ hM.spectrumFinset
      · rw [Finset.sum_eq_single θ]
        · ext x; simp [heig_proj θ]
        · intro μ _ hne; ext x; simp [heig_proj μ, hne]
        · intro hc; exact absurd hθ hc
      · have h0 : u = 0 := by
          have hs := sum_eigenProjection_ofLp hM u
          rw [Finset.sum_eq_zero fun μ hμ ↦ ?_] at hs
          · exact hs.symm
          · rw [heig_proj μ]
            split_ifs with heq
            · exact absurd (heq ▸ hμ) hθ
            · rfl
        exact absurd h0 hu

/-- Singleton support characterization of fixed states: `u` is a fixed state relative to `M` iff
`u ≠ 0` and `σ_u(M) = {θ}` for an eigenvalue `θ` with `M *ᵥ u = θ • u`. -/
theorem isFixedRealState_iff_activeEigenvalues_singleton {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u : V → ℝ) :
    IsFixedRealState M u ↔
      ∃ θ : ℝ, hM.activeEigenvalues (WithLp.toLp 2 u) = {θ} ∧ M *ᵥ u = θ • u := by
  rw [isFixedRealState_iff_eigenvector hM]
  constructor
  · rintro ⟨hu, θ, heig⟩
    refine ⟨θ, ?_, heig⟩
    ext μ
    rw [Finset.mem_singleton, hM.mem_activeEigenvalues_iff]
    have hp := eigenProjection_of_eigenvector hM heig μ
    constructor
    · intro hne
      by_contra hne'
      apply hne; apply WithLp.ofLp_injective 2
      rw [hp, ite_eq_right_iff.mpr (fun h ↦ absurd h hne')]; rfl
    · rintro rfl
      intro h0
      apply hu
      have h0' := congrArg WithLp.ofLp h0
      rw [hp, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0'
      exact h0'
  · rintro ⟨θ, hsing, heig⟩
    have hu : u ≠ 0 := fun h0 ↦ by
      rw [h0, WithLp.toLp_zero, hM.activeEigenvalues_zero] at hsing
      exact Finset.singleton_ne_empty θ hsing.symm
    exact ⟨hu, θ, heig⟩

/-- **PST implies periodicity at `2 * τ`** (`\cite[Lemma 5.1]{god7}`). -/
theorem HasRealPSTAt.isPeriodicRealAt_two_mul {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V → ℝ} {τ : ℝ} (h : HasRealPSTAt M u v τ) : IsPeriodicRealAt M u (2 * τ) := by
  obtain ⟨hu, _, _, hτ, γ, hγ, hwalk⟩ := (hasRealPSTAt_def M u v τ).mp h
  have hSymm := (isHermitian_iff_isSymm_real M).mp hM
  have hwalk_v : matrixWalk M τ *ᵥ (Complex.ofReal ∘ v) = γ • (Complex.ofReal ∘ u) := by
    have hconj : star (matrixWalk M τ *ᵥ (Complex.ofReal ∘ u)) =
        star (γ • (Complex.ofReal ∘ v)) := congrArg star hwalk
    have hL : star (matrixWalk M τ *ᵥ (Complex.ofReal ∘ u)) =
        matrixWalk M (-τ) *ᵥ (Complex.ofReal ∘ u) := by
      ext i
      simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Function.comp_apply, star_sum,
        star_mul', Complex.star_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj_ent : starRingEnd ℂ (matrixWalk M τ i j) = matrixWalk M (-τ) i j := by
        have h1 := congrArg (fun A : Matrix V V ℂ ↦ A j i) (matrixWalk_conjTranspose hSymm τ)
        have h2 := congrArg (fun A : Matrix V V ℂ ↦ A i j) (matrixWalk_transpose hSymm (-τ))
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using h1.trans h2
      rw [hconj_ent, mul_comm]
      simp [mul_comm]
    have hR : star (γ • (Complex.ofReal ∘ v)) = star γ • (Complex.ofReal ∘ v) := by
      ext i; simp [mul_comm]
    rw [hL, hR] at hconj
    have hmul := congrArg (matrixWalk M τ *ᵥ ·) hconj
    rw [Matrix.mulVec_mulVec, ← matrixWalk_add, add_neg_cancel, matrixWalk_zero,
      Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
    have hγ_star : γ * star γ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ]
      norm_num
    have hinv := congrArg (γ • ·) hmul
    rw [smul_smul, hγ_star, one_smul] at hinv
    exact hinv.symm
  refine (isPeriodicRealAt_def M u (2 * τ)).mpr
    ⟨hu.ne_zero, by linarith, γ ^ 2, by rw [norm_pow, hγ, one_pow], ?_⟩
  rw [two_mul, matrixWalk_add, ← Matrix.mulVec_mulVec, hwalk, Matrix.mulVec_smul, hwalk_v,
    smul_smul, sq]

theorem HasRealPST.isPeriodicReal {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V → ℝ}
    (h : HasRealPST M u v) : IsPeriodicReal M u := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def M u v).mp h
  exact (isPeriodicReal_def M u).mpr ⟨2 * τ, hτ.isPeriodicRealAt_two_mul hM⟩

/-- **PST implies strong cospectrality** (`\cite[Lemma 5.1]{god7}`). -/
theorem HasRealPST.areStronglyCospectralReal {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V → ℝ} (h : HasRealPST M u v) : AreStronglyCospectralReal hM u v := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def M u v).mp h
  obtain ⟨hu, hv, hli, _, γ, hγ, hwalk⟩ := (hasRealPSTAt_def M u v τ).mp hτ
  have hne_pm := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  refine (areStronglyCospectralReal_def hM u v).mpr ⟨hu, hv, hne_pm, fun θ hθ ↦ ?_⟩
  have hp := exp_smul_eigenProjection_eq_of_walk hM hwalk θ
  have hne : hM.eigenProjection θ (WithLp.toLp 2 u) ≠ 0 :=
    (hM.mem_activeEigenvalues_iff _ _).mp hθ
  obtain ⟨x, hx⟩ : ∃ x : V, (hM.eigenProjection θ (WithLp.toLp 2 u)) x ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (WithLp.ofLp_injective 2 (funext hall))
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
  let α : ℂ := γ⁻¹ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))
  have hα_norm : ‖α‖ = 1 := by
    simp only [α, norm_mul, norm_inv, hγ, inv_one, one_mul]
    rw [show Complex.I * (τ : ℂ) * (θ : ℂ) = ((τ * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hα_coord (y : V) :
      α * ((hM.eigenProjection θ (WithLp.toLp 2 u) y : ℝ) : ℂ) =
        ((hM.eigenProjection θ (WithLp.toLp 2 v) y : ℝ) : ℂ) := by
    have hpy := congrFun hp y
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hpy
    rw [show α * ((hM.eigenProjection θ (WithLp.toLp 2 u) y : ℝ) : ℂ) =
        γ⁻¹ * (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) *
          ((hM.eigenProjection θ (WithLp.toLp 2 u) y : ℝ) : ℂ)) by ring, hpy,
      inv_mul_cancel_left₀ hγ_ne]
  have him : α.im = 0 := by
    have h0 := congrArg Complex.im (hα_coord x)
    simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right hx
  rcases complex_eq_one_or_neg_one hα_norm him with hα1 | hαneg
  · left; apply WithLp.ofLp_injective 2; ext y
    have hy := hα_coord y; rw [hα1, one_mul] at hy; exact Complex.ofReal_inj.mp hy
  · right; apply WithLp.ofLp_injective 2; ext y
    have hy := hα_coord y; rw [hαneg, neg_one_mul, ← Complex.ofReal_neg] at hy
    exact neg_eq_iff_eq_neg.mp (Complex.ofReal_inj.mp hy)

/-- **Proposition `\label{6p2}` (pair state version)**:
`pairState a b` and `pairState c d` (`a ≠ b`, `c ≠ d`, linearly independent) are strongly
cospectral relative to `M` iff for every eigenvalue `θ` of `M`, there exists `δ ∈ {1, -1}` such
that every `θ`-eigenvector `v` satisfies `v a - v b = δ * (v c - v d)`. -/
theorem areStronglyCospectralReal_pairState_iff {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    AreStronglyCospectralReal hM (pairState a b) (pairState c d) ↔
      ∀ θ ∈ hM.spectrumFinset, ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
        ∀ v : V → ℝ, M *ᵥ v = θ • v → v a - v b = δ * (v c - v d) := by
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [areStronglyCospectralReal_def]
  have hne_pm : pairState a b ≠ pairState c d ∧ pairState a b ≠ -pairState c d := by
    by_contra hc; push Not at hc
    have hiff := (pairState_eq_pm_pairState_iff hab).mp (by
      by_cases h1 : pairState a b = pairState c d
      · exact Or.inl h1
      · exact Or.inr (hc h1))
    exact hne hiff
  constructor
  · rintro ⟨_, _, _, hspec⟩ θ _
    by_cases hθ : θ ∈ hM.activeEigenvalues (WithLp.toLp 2 (pairState a b))
    · rcases hspec θ hθ with hpos | hneg
      · refine ⟨1, Or.inl rfl, fun v hv ↦ ?_⟩
        have h1 := ((eigenProjection_eq_smul_iff_forall_eigenvector hM (pairState a b)
          (pairState c d) θ 1).mp (by simpa using hpos)) v hv
        rw [dotProduct_comm _ v, dotProduct_comm (pairState c d) v, pairState_dotProduct,
          pairState_dotProduct, one_mul] at h1
        simpa [one_mul] using mul_left_cancel₀ hs h1
      · refine ⟨-1, Or.inr rfl, fun v hv ↦ ?_⟩
        have h1 := ((eigenProjection_eq_smul_iff_forall_eigenvector hM (pairState a b)
          (pairState c d) θ (-1)).mp (by simpa using hneg)) v hv
        rw [dotProduct_comm _ v, dotProduct_comm (pairState c d) v, pairState_dotProduct,
          pairState_dotProduct] at h1
        have h2 := mul_left_cancel₀ hs (by linear_combination h1 :
          (1 / Real.sqrt 2) * (v a - v b) = (1 / Real.sqrt 2) * (-1 * (v c - v d)))
        linarith
    · have hu0 : hM.eigenProjection θ (WithLp.toLp 2 (pairState a b)) = 0 := by
        rw [hM.mem_activeEigenvalues_iff] at hθ; push Not at hθ; exact hθ
      have hv0 : hM.eigenProjection θ (WithLp.toLp 2 (pairState c d)) = 0 := by
        have hsum_u : ∑ μ ∈ hM.activeEigenvalues (WithLp.toLp 2 (pairState a b)),
            ‖hM.eigenProjection μ (WithLp.toLp 2 (pairState a b))‖ ^ 2 = 1 := by
          have hs' := hM.norm_sq_aeval_toEuclideanLin_eq_sum 1 (WithLp.toLp 2 (pairState a b))
          simp only [Polynomial.eval_one, one_pow, one_mul, map_one, one_apply_eq_self,
            (isRealPureState_pairState hab).norm_toLp] at hs'
          rw [hs']
          refine Finset.sum_subset (hM.activeEigenvalues_subset_spectrumFinset _) fun μ _ hnot ↦ ?_
          rw [hM.mem_activeEigenvalues_iff] at hnot; push Not at hnot; simp [hnot]
        have hsum_v : ∑ μ ∈ hM.spectrumFinset,
            ‖hM.eigenProjection μ (WithLp.toLp 2 (pairState c d))‖ ^ 2 = 1 := by
          have hs' := hM.norm_sq_aeval_toEuclideanLin_eq_sum 1 (WithLp.toLp 2 (pairState c d))
          simp only [Polynomial.eval_one, one_pow, one_mul, map_one, one_apply_eq_self,
            (isRealPureState_pairState hcd).norm_toLp] at hs'
          exact hs'.symm
        have hsub : ∑ μ ∈ hM.activeEigenvalues (WithLp.toLp 2 (pairState a b)),
            ‖hM.eigenProjection μ (WithLp.toLp 2 (pairState c d))‖ ^ 2 = 1 := by
          rw [← hsum_u]
          refine Finset.sum_congr rfl fun μ hμ ↦ ?_
          rcases hspec μ hμ with heq | heq
          · rw [heq]
          · rw [heq, norm_neg]
        have hzero : ∑ μ ∈ hM.spectrumFinset \ hM.activeEigenvalues (WithLp.toLp 2 (pairState a b)),
            ‖hM.eigenProjection μ (WithLp.toLp 2 (pairState c d))‖ ^ 2 = 0 := by
          have hadd := Finset.sum_sdiff (hM.activeEigenvalues_subset_spectrumFinset
            (WithLp.toLp 2 (pairState a b)))
            (f := fun μ ↦ ‖hM.eigenProjection μ (WithLp.toLp 2 (pairState c d))‖ ^ 2)
          rw [hsub, hsum_v] at hadd; linarith
        by_cases hθs : θ ∈ hM.spectrumFinset
        · have hmem :
              θ ∈ hM.spectrumFinset \ hM.activeEigenvalues (WithLp.toLp 2 (pairState a b)) :=
            Finset.mem_sdiff.mpr ⟨hθs, hθ⟩
          have hnorm0 : ‖hM.eigenProjection θ (WithLp.toLp 2 (pairState c d))‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero θ hmem
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
        · exact hM.eigenProjection_eq_zero_of_notMem hθs _
      refine ⟨1, Or.inl rfl, fun v hv ↦ ?_⟩
      have h1 := ((eigenProjection_eq_smul_iff_forall_eigenvector hM (pairState a b)
        (pairState c d) θ 1).mp (by rw [hu0, hv0, smul_zero])) v hv
      rw [dotProduct_comm _ v, dotProduct_comm (pairState c d) v, pairState_dotProduct,
        pairState_dotProduct, one_mul] at h1
      simpa [one_mul] using mul_left_cancel₀ hs h1
  · intro hall
    refine ⟨isRealPureState_pairState hab, isRealPureState_pairState hcd, hne_pm, fun θ hθ ↦ ?_⟩
    obtain ⟨δ, hδ, hv⟩ := hall θ ((hM.activeEigenvalues_subset_spectrumFinset _) hθ)
    have hiff : hM.eigenProjection θ (WithLp.toLp 2 (pairState a b)) =
        δ • hM.eigenProjection θ (WithLp.toLp 2 (pairState c d)) := by
      rw [eigenProjection_eq_smul_iff_forall_eigenvector]
      intro w hw
      rw [dotProduct_comm _ w, dotProduct_comm (pairState c d) w, pairState_dotProduct,
        pairState_dotProduct, hv w hw]
      ring
    rcases hδ with rfl | rfl
    · left; simpa using hiff
    · right; simpa using hiff

/-- **Proposition `\label{6p2}` (plus state version)**:
`plusState a b` and `plusState c d` (`a ≠ b`, `c ≠ d`, linearly independent) are strongly
cospectral relative to `M` iff for every eigenvalue `θ` of `M`, there exists `δ ∈ {1, -1}` such
that every `θ`-eigenvector `v` satisfies `v a + v b = δ * (v c + v d)`. -/
theorem areStronglyCospectralReal_plusState_iff {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    AreStronglyCospectralReal hM (plusState a b) (plusState c d) ↔
      ∀ θ ∈ hM.spectrumFinset, ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
        ∀ v : V → ℝ, M *ᵥ v = θ • v → v a + v b = δ * (v c + v d) := by
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [areStronglyCospectralReal_def]
  have hne_pm : plusState a b ≠ plusState c d ∧ plusState a b ≠ -plusState c d := by
    by_contra hc; push Not at hc
    have hiff := (plusState_eq_pm_plusState_iff hab).mp (by
      by_cases h1 : plusState a b = plusState c d
      · exact Or.inl h1
      · exact Or.inr (hc h1))
    exact hne hiff
  constructor
  · rintro ⟨_, _, _, hspec⟩ θ _
    by_cases hθ : θ ∈ hM.activeEigenvalues (WithLp.toLp 2 (plusState a b))
    · rcases hspec θ hθ with hpos | hneg
      · refine ⟨1, Or.inl rfl, fun v hv ↦ ?_⟩
        have h1 := ((eigenProjection_eq_smul_iff_forall_eigenvector hM (plusState a b)
          (plusState c d) θ 1).mp (by simpa using hpos)) v hv
        rw [dotProduct_comm _ v, dotProduct_comm (plusState c d) v, plusState_dotProduct,
          plusState_dotProduct, one_mul] at h1
        simpa [one_mul] using mul_left_cancel₀ hs h1
      · refine ⟨-1, Or.inr rfl, fun v hv ↦ ?_⟩
        have h1 := ((eigenProjection_eq_smul_iff_forall_eigenvector hM (plusState a b)
          (plusState c d) θ (-1)).mp (by simpa using hneg)) v hv
        rw [dotProduct_comm _ v, dotProduct_comm (plusState c d) v, plusState_dotProduct,
          plusState_dotProduct] at h1
        have h2 := mul_left_cancel₀ hs (by linear_combination h1 :
          (1 / Real.sqrt 2) * (v a + v b) = (1 / Real.sqrt 2) * (-1 * (v c + v d)))
        linarith
    · have hu0 : hM.eigenProjection θ (WithLp.toLp 2 (plusState a b)) = 0 := by
        rw [hM.mem_activeEigenvalues_iff] at hθ; push Not at hθ; exact hθ
      have hv0 : hM.eigenProjection θ (WithLp.toLp 2 (plusState c d)) = 0 := by
        have hsum_u : ∑ μ ∈ hM.activeEigenvalues (WithLp.toLp 2 (plusState a b)),
            ‖hM.eigenProjection μ (WithLp.toLp 2 (plusState a b))‖ ^ 2 = 1 := by
          have hs' := hM.norm_sq_aeval_toEuclideanLin_eq_sum 1 (WithLp.toLp 2 (plusState a b))
          simp only [Polynomial.eval_one, one_pow, one_mul, map_one, one_apply_eq_self,
            (isRealPureState_plusState hab).norm_toLp] at hs'
          rw [hs']
          refine Finset.sum_subset (hM.activeEigenvalues_subset_spectrumFinset _) fun μ _ hnot ↦ ?_
          rw [hM.mem_activeEigenvalues_iff] at hnot; push Not at hnot; simp [hnot]
        have hsum_v : ∑ μ ∈ hM.spectrumFinset,
            ‖hM.eigenProjection μ (WithLp.toLp 2 (plusState c d))‖ ^ 2 = 1 := by
          have hs' := hM.norm_sq_aeval_toEuclideanLin_eq_sum 1 (WithLp.toLp 2 (plusState c d))
          simp only [Polynomial.eval_one, one_pow, one_mul, map_one, one_apply_eq_self,
            (isRealPureState_plusState hcd).norm_toLp] at hs'
          exact hs'.symm
        have hsub : ∑ μ ∈ hM.activeEigenvalues (WithLp.toLp 2 (plusState a b)),
            ‖hM.eigenProjection μ (WithLp.toLp 2 (plusState c d))‖ ^ 2 = 1 := by
          rw [← hsum_u]
          refine Finset.sum_congr rfl fun μ hμ ↦ ?_
          rcases hspec μ hμ with heq | heq
          · rw [heq]
          · rw [heq, norm_neg]
        have hzero : ∑ μ ∈ hM.spectrumFinset \ hM.activeEigenvalues (WithLp.toLp 2 (plusState a b)),
            ‖hM.eigenProjection μ (WithLp.toLp 2 (plusState c d))‖ ^ 2 = 0 := by
          have hadd := Finset.sum_sdiff (hM.activeEigenvalues_subset_spectrumFinset
            (WithLp.toLp 2 (plusState a b)))
            (f := fun μ ↦ ‖hM.eigenProjection μ (WithLp.toLp 2 (plusState c d))‖ ^ 2)
          rw [hsub, hsum_v] at hadd; linarith
        by_cases hθs : θ ∈ hM.spectrumFinset
        · have hmem :
              θ ∈ hM.spectrumFinset \ hM.activeEigenvalues (WithLp.toLp 2 (plusState a b)) :=
            Finset.mem_sdiff.mpr ⟨hθs, hθ⟩
          have hnorm0 : ‖hM.eigenProjection θ (WithLp.toLp 2 (plusState c d))‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero θ hmem
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
        · exact hM.eigenProjection_eq_zero_of_notMem hθs _
      refine ⟨1, Or.inl rfl, fun v hv ↦ ?_⟩
      have h1 := ((eigenProjection_eq_smul_iff_forall_eigenvector hM (plusState a b)
        (plusState c d) θ 1).mp (by rw [hu0, hv0, smul_zero])) v hv
      rw [dotProduct_comm _ v, dotProduct_comm (plusState c d) v, plusState_dotProduct,
        plusState_dotProduct, one_mul] at h1
      simpa [one_mul] using mul_left_cancel₀ hs h1
  · intro hall
    refine ⟨isRealPureState_plusState hab, isRealPureState_plusState hcd, hne_pm, fun θ hθ ↦ ?_⟩
    obtain ⟨δ, hδ, hv⟩ := hall θ ((hM.activeEigenvalues_subset_spectrumFinset _) hθ)
    have hiff : hM.eigenProjection θ (WithLp.toLp 2 (plusState a b)) =
        δ • hM.eigenProjection θ (WithLp.toLp 2 (plusState c d)) := by
      rw [eigenProjection_eq_smul_iff_forall_eigenvector]
      intro w hw
      rw [dotProduct_comm _ w, dotProduct_comm (plusState c d) w, plusState_dotProduct,
        plusState_dotProduct, hv w hw]
      ring
    rcases hδ with rfl | rfl
    · left; simpa using hiff
    · right; simpa using hiff

/-- Strong cospectrality is necessary for PST (`\cite[Lemma 5.1]{god7}`). -/
theorem not_hasRealPST_of_not_areStronglyCospectral {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V → ℝ} (h : ¬ AreStronglyCospectralReal hM u v) : ¬ HasRealPST M u v :=
  fun hpst ↦ h (hpst.areStronglyCospectralReal hM)

omit [Fintype V] [DecidableEq V] in
private lemma relIso_symm_eq_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : W) (a : V) : e.symm w = a ↔ w = e a :=
  ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩

omit [Fintype V] [DecidableEq V] in
private lemma relIso_eq_symm_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a : V) (w : W) : a = e.symm w ↔ e a = w :=
  ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩

/-- Graph isomorphism transfer for `graphMatrix`. -/
theorem graphMatrix_reindex {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (kind : GraphMatrixKind) :
    Matrix.reindex e.toEquiv e.toEquiv (graphMatrix G kind) = graphMatrix H kind := by
  have hdeg (w : W) : G.degree (e.symm w) = H.degree w := by simp
  have hadj_iff (x y : W) :
      G.Adj (e.toEquiv.symm x) (e.toEquiv.symm y) ↔ H.Adj x y := e.symm.map_rel_iff
  ext u v
  cases kind
  · simp [SimpleGraph.adjMatrix_apply, hadj_iff]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, graphMatrix_lap,
      SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, Nat.cast_inj]
      exact hdeg u
    · have huv' : e.toEquiv.symm u ≠ e.toEquiv.symm v := e.toEquiv.symm.injective.ne huv
      simp [huv, huv', hadj_iff]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, graphMatrix_signless,
      SimpleGraph.signlessLapMatrix_def, Matrix.add_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, SimpleGraph.irrefl, add_zero, Nat.cast_inj]
      exact hdeg u
    · have huv' : e.toEquiv.symm u ≠ e.toEquiv.symm v := e.toEquiv.symm.injective.ne huv
      simp [huv, huv', hadj_iff]

private lemma matrixWalk_summable_series {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matrix U U ℝ) (t : ℝ) :
    Summable (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
      ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) := by
  have hsumm_entry (i j : U) : Summable
      (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) i j) := by
    open scoped Matrix.Norms.Operator in
    have hsummA : Summable
        (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
          ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) :=
      NormedSpace.expSeries_summable' (𝕂 := ℚ)
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom)
    let evalHom : Matrix U U ℂ →+ ℂ :=
      { toFun := fun B ↦ B i j
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hbound (B : Matrix U U ℂ) : ‖evalHom B‖ ≤ 1 * ‖B‖ := by
      rw [one_mul]
      change ‖B i j‖ ≤ ‖B‖
      have h1 : ‖B i j‖₊ ≤ ∑ k : U, ‖B i k‖₊ :=
        Finset.single_le_sum (f := fun k : U ↦ ‖B i k‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
      have h2 : (∑ k : U, ‖B i k‖₊) ≤
          Finset.sup Finset.univ (fun r : U ↦ ∑ k : U, ‖B r k‖₊) :=
        Finset.le_sup (f := fun r : U ↦ ∑ k : U, ‖B r k‖₊) (Finset.mem_univ i)
      exact NNReal.coe_le_coe.mpr (h1.trans (h2.trans_eq (Matrix.linfty_opNNNorm_def B).symm))
    exact hsummA.map evalHom (AddMonoidHomClass.continuous_of_bound evalHom 1 hbound)
  exact Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsumm_entry i j

private lemma matrix_reindex_pow {W : Type*} [Fintype W] [DecidableEq W]
    (e : V ≃ W) (A : Matrix V V ℂ) (k : ℕ) :
    (Matrix.reindex e e A) ^ k = Matrix.reindex e e (A ^ k) := by
  induction k with
  | zero =>
    ext x y
    by_cases h : x = y
    · subst h; simp
    · have h' : e.symm x ≠ e.symm y := e.symm.injective.ne h
      simp [h, h']
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext x y
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm fun z ↦ (A ^ k) (e.symm x) z * A z (e.symm y)

/-- Graph isomorphism transfer for `matrixWalk` of `graphMatrix`. -/
theorem iso_matrixWalk_mulVec {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (kind : GraphMatrixKind) (t : ℝ) (u : V → ℝ) :
    matrixWalk (graphMatrix H kind) t *ᵥ (Complex.ofReal ∘ (u ∘ e.symm)) =
      (matrixWalk (graphMatrix G kind) t *ᵥ (Complex.ofReal ∘ u)) ∘ e.symm := by
  have hpow (k : ℕ) :
      ((graphMatrix H kind).map Complex.ofRealHom) ^ k =
        Matrix.reindex e.toEquiv e.toEquiv (((graphMatrix G kind).map Complex.ofRealHom) ^ k) := by
    rw [← graphMatrix_reindex e kind]
    have hmap : (Matrix.reindex e.toEquiv e.toEquiv (graphMatrix G kind)).map Complex.ofRealHom =
        Matrix.reindex e.toEquiv e.toEquiv ((graphMatrix G kind).map Complex.ofRealHom) := by
      ext x y; simp
    rw [hmap, matrix_reindex_pow]
  have hwalk : matrixWalk (graphMatrix H kind) t =
      Matrix.reindex e.toEquiv e.toEquiv (matrixWalk (graphMatrix G kind) t) := by
    have hsummH := matrixWalk_summable_series (graphMatrix H kind) t
    have hsummG := matrixWalk_summable_series (graphMatrix G kind) t
    have hhasH : HasSum
        (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
          ((Complex.I * (t : ℂ)) • (graphMatrix H kind).map Complex.ofRealHom) ^ k)
        (matrixWalk (graphMatrix H kind) t) := by
      rw [matrixWalk_def, NormedSpace.exp_eq_tsum_rat]; exact hsummH.hasSum
    have hhasG : HasSum
        (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ •
          ((Complex.I * (t : ℂ)) • (graphMatrix G kind).map Complex.ofRealHom) ^ k)
        (matrixWalk (graphMatrix G kind) t) := by
      rw [matrixWalk_def, NormedSpace.exp_eq_tsum_rat]; exact hsummG.hasSum
    ext x y
    have hx := Pi.hasSum.mp (Pi.hasSum.mp hhasH x) y
    have hy := Pi.hasSum.mp (Pi.hasSum.mp hhasG (e.symm x)) (e.symm y)
    have hterm (k : ℕ) :
        ((k.factorial : ℚ)⁻¹ •
            ((Complex.I * (t : ℂ)) • (graphMatrix H kind).map Complex.ofRealHom) ^ k) x y =
          ((k.factorial : ℚ)⁻¹ •
            ((Complex.I * (t : ℂ)) • (graphMatrix G kind).map Complex.ofRealHom) ^ k)
            (e.symm x) (e.symm y) := by
      rw [smul_pow, smul_pow, hpow k]
      simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
      rfl
    simp_rw [hterm] at hx
    exact hx.unique hy
  rw [hwalk]
  ext w
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp e.symm.toEquiv fun v ↦
    matrixWalk (graphMatrix G kind) t (e.symm w) v * (u v : ℂ)

theorem iso_hasPairPST_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (kind : GraphMatrixKind) : HasPairPST G kind ↔ HasPairPST H kind := by
  have hvec (a b : V) : pairState (e a) (e b) = pairState a b ∘ e.symm := by
    ext w; simp [pairState_apply, relIso_symm_eq_iff e]
  have hvec_inv (c d : W) : pairState (e.symm c) (e.symm d) ∘ e.symm = pairState c d := by
    ext w; simp [pairState_apply, relIso_symm_eq_iff e]
  have hli (a b c d : V) : LinearIndependent ℝ ![pairState a b, pairState c d] ↔
      LinearIndependent ℝ ![pairState (e a) (e b), pairState (e c) (e d)] := by
    constructor <;> intro h
    · rw [Fintype.linearIndependent_iff] at h ⊢
      intro f hf i
      apply h f ?_ i
      ext v
      have hfv := congrFun hf (e v)
      simpa [Fin.sum_univ_two, pairState_apply] using hfv
    · rw [Fintype.linearIndependent_iff] at h ⊢
      intro f hf i
      apply h f ?_ i
      ext w
      have hfw := congrFun hf (e.symm w)
      simpa [Fin.sum_univ_two, pairState_apply, relIso_symm_eq_iff e] using hfw
  constructor
  · intro h
    obtain ⟨a, b, c, d, hab, hcd, hpst⟩ := (hasPairPST_def G kind).mp h
    obtain ⟨τ, hτ_at⟩ := (hasRealPST_def _ _ _).mp hpst
    obtain ⟨hua, hvc, hli_ab, hτ, γ, hγ, hwalk⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ_at
    refine (hasPairPST_def H kind).mpr ⟨e a, e b, e c, e d, e.injective.ne hab,
      e.injective.ne hcd, (hasRealPST_def _ _ _).mpr ⟨τ, (hasRealPSTAt_def _ _ _ τ).mpr
        ⟨isRealPureState_pairState (e.injective.ne hab),
        isRealPureState_pairState (e.injective.ne hcd), (hli a b c d).mp hli_ab, hτ, γ, hγ, ?_⟩⟩⟩
    rw [hvec a b, iso_matrixWalk_mulVec e, hwalk, hvec c d]
    ext w; simp
  · intro h
    obtain ⟨c, d, x, y, hcd, hxy, hpst⟩ := (hasPairPST_def H kind).mp h
    obtain ⟨τ, hτ_at⟩ := (hasRealPST_def _ _ _).mp hpst
    obtain ⟨_, _, hli_cd, hτ, γ, hγ, hwalk⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ_at
    refine (hasPairPST_def G kind).mpr ⟨e.symm c, e.symm d, e.symm x, e.symm y,
      e.symm.injective.ne hcd, e.symm.injective.ne hxy,
      (hasRealPST_def _ _ _).mpr ⟨τ, (hasRealPSTAt_def _ _ _ τ).mpr
        ⟨isRealPureState_pairState (e.symm.injective.ne hcd),
        isRealPureState_pairState (e.symm.injective.ne hxy), ?_, hτ, γ, hγ, ?_⟩⟩⟩
    · refine (hli (e.symm c) (e.symm d) (e.symm x) (e.symm y)).mpr ?_
      simpa using hli_cd
    · have hwalk' := iso_matrixWalk_mulVec e kind τ (pairState (e.symm c) (e.symm d))
      rw [hvec_inv c d, hwalk] at hwalk'
      ext v
      have hv := congrFun hwalk' (e v)
      simpa [Function.comp_apply, pairState_apply, relIso_eq_symm_iff e] using hv.symm

theorem iso_hasPlusPST_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (kind : GraphMatrixKind) : HasPlusPST G kind ↔ HasPlusPST H kind := by
  have hvec (a b : V) : plusState (e a) (e b) = plusState a b ∘ e.symm := by
    ext w; simp [plusState_apply, relIso_symm_eq_iff e]
  have hvec_inv (c d : W) : plusState (e.symm c) (e.symm d) ∘ e.symm = plusState c d := by
    ext w; simp [plusState_apply, relIso_symm_eq_iff e]
  have hli (a b c d : V) : LinearIndependent ℝ ![plusState a b, plusState c d] ↔
      LinearIndependent ℝ ![plusState (e a) (e b), plusState (e c) (e d)] := by
    constructor <;> intro h
    · rw [Fintype.linearIndependent_iff] at h ⊢
      intro f hf i
      apply h f ?_ i
      ext v
      have hfv := congrFun hf (e v)
      simpa [Fin.sum_univ_two, plusState_apply] using hfv
    · rw [Fintype.linearIndependent_iff] at h ⊢
      intro f hf i
      apply h f ?_ i
      ext w
      have hfw := congrFun hf (e.symm w)
      simpa [Fin.sum_univ_two, plusState_apply, relIso_symm_eq_iff e] using hfw
  constructor
  · intro h
    obtain ⟨a, b, c, d, hab, hcd, hpst⟩ := (hasPlusPST_def G kind).mp h
    obtain ⟨τ, hτ_at⟩ := (hasRealPST_def _ _ _).mp hpst
    obtain ⟨hua, hvc, hli_ab, hτ, γ, hγ, hwalk⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ_at
    refine (hasPlusPST_def H kind).mpr ⟨e a, e b, e c, e d, e.injective.ne hab,
      e.injective.ne hcd, (hasRealPST_def _ _ _).mpr ⟨τ, (hasRealPSTAt_def _ _ _ τ).mpr
        ⟨isRealPureState_plusState (e.injective.ne hab),
        isRealPureState_plusState (e.injective.ne hcd), (hli a b c d).mp hli_ab, hτ, γ, hγ, ?_⟩⟩⟩
    rw [hvec a b, iso_matrixWalk_mulVec e, hwalk, hvec c d]
    ext w; simp
  · intro h
    obtain ⟨c, d, x, y, hcd, hxy, hpst⟩ := (hasPlusPST_def H kind).mp h
    obtain ⟨τ, hτ_at⟩ := (hasRealPST_def _ _ _).mp hpst
    obtain ⟨_, _, hli_cd, hτ, γ, hγ, hwalk⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ_at
    refine (hasPlusPST_def G kind).mpr ⟨e.symm c, e.symm d, e.symm x, e.symm y,
      e.symm.injective.ne hcd, e.symm.injective.ne hxy,
      (hasRealPST_def _ _ _).mpr ⟨τ, (hasRealPSTAt_def _ _ _ τ).mpr
        ⟨isRealPureState_plusState (e.symm.injective.ne hcd),
        isRealPureState_plusState (e.symm.injective.ne hxy), ?_, hτ, γ, hγ, ?_⟩⟩⟩
    · refine (hli (e.symm c) (e.symm d) (e.symm x) (e.symm y)).mpr ?_
      simpa using hli_cd
    · have hwalk' := iso_matrixWalk_mulVec e kind τ (plusState (e.symm c) (e.symm d))
      rw [hvec_inv c d, hwalk] at hwalk'
      ext v
      have hv := congrFun hwalk' (e v)
      simpa [Function.comp_apply, plusState_apply, relIso_eq_symm_iff e] using hv.symm

end IsoAndSpectralProps

end Papers.arxiv_2609_12725
