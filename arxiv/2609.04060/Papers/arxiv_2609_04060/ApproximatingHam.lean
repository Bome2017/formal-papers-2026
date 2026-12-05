module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hainzl, Riccardo Panza, "A simple
   derivation of the zero-temperature BCS functional from the reduced BCS Hamiltonian",
   arXiv:2609.04060 (v1), https://arxiv.org/abs/2609.04060. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04060.Defs
public import Papers.arxiv_2609_04060.FockAlgebra
public import Papers.arxiv_2609_04060.BCSFunctionals

/-!
# Approximating Hamiltonian and Square Completion

Formalizes the square-completion identity around $\omega \in \mathbb{C}$, the decoupling of the
approximating Hamiltonian $H_{\mathrm{app}}(\omega)$ into four-dimensional Cooper-pair momentum
sectors, the explicit lowest-eigenvalue bound on each local block $h_p(\omega)$, and the
resulting lower bounds for $H_{\mathrm{out}} + H_{\mathrm{app}}(\omega)$ and the reduced BCS
quadratic form $\langle \psi, H_{L,\mu} \psi \rangle$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_04060.outerKineticTrunc`, `Papers.arxiv_2609_04060.outerKineticForm`:
  momentum-cutoff and quadratic-form outer kinetic energy $H_{\mathrm{out}}$ outside
  $\Omega_{L,\mu}$.
* `Papers.arxiv_2609_04060.localPairBlock`, `Papers.arxiv_2609_04060.approxHam`: local
  Cooper-pair Hamiltonian block $h_p(\omega)$ and approximating Hamiltonian
  $H_{\mathrm{app}}(\omega)$.
* `Papers.arxiv_2609_04060.bcsHamTrunc_eq_square_completion`,
  `Papers.arxiv_2609_04060.bcsQuadForm_eq_square_completion`: exact square-completion identities
  for $H_{L,\mu}^{(M)}$ and $\langle \psi, H_{L,\mu} \psi \rangle$.
* `Papers.arxiv_2609_04060.outerKineticForm_ge`,
  `Papers.arxiv_2609_04060.localPairBlock_re_inner_ge`,
  `Papers.arxiv_2609_04060.approxHam_lower_bound`,
  `Papers.arxiv_2609_04060.bcsQuadForm_ge_approx_bound`: spectral lower bounds for the outer
  kinetic energy, the $4 \times 4$ local pair blocks, $H_{\mathrm{out}} + H_{\mathrm{app}}(\omega)$,
  and $\langle \psi, H_{L,\mu} \psi \rangle$.

## Source correspondence

Corresponds to `BCS_HP.tex` (`arXiv:2609.04060v1`), Section 4
(`eq:Z-def`, `eq:square-completion`, `eq:H-out`, `eq:H-app`, `eq:h-p`, `eq:local-matrix`,
`lem:approximating-bound`, `eq:app-operator-bound`, `eq:app-form-bound`, `eq:H-out-lower`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2609_04060

/-! ### Outer Kinetic Energy and Approximating Hamiltonian Definitions -/

private def outerPred (L μ M : ℝ) (i : Mode) : Prop :=
  i.1 ∉ shellFinset L μ ∧ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M

private noncomputable instance instDecidablePredOuterPred (L μ M : ℝ) :
    DecidablePred (outerPred L μ M) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def outerKineticTruncLinear (L μ M : ℝ) : FockSpace →ₗ[ℂ] FockSpace where
  toFun ψ :=
    ⟨fun S ↦ ((∑ i ∈ S.filter (outerPred L μ M), modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S, by
      have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      let B : Finset Mode := (latticeBox L M) ×ˢ (Finset.univ : Finset Bool)
      let C : ℝ := (∑ i ∈ B, |modeEnergy L μ i.1|) ^ 2 + 1
      have hnonneg : ∀ j ∈ B, (0 : ℝ) ≤ |modeEnergy L μ j.1| := fun _ _ ↦ abs_nonneg _
      have hbound : ∀ S : Finset Mode,
          ‖((∑ i ∈ S.filter (outerPred L μ M), modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S‖ ^ (2 : ℝ) ≤
            C * ‖ψ S‖ ^ (2 : ℝ) := by
        intro S
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.norm_real,
          Real.norm_eq_abs, Real.rpow_two, Real.rpow_two]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hsub : S.filter (outerPred L μ M) ⊆ B := by
          intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_product.mpr ⟨hi.2.2.1, Finset.mem_univ _⟩
        have habs :
            |∑ i ∈ S.filter (outerPred L μ M), modeEnergy L μ i.1| ≤
              ∑ i ∈ B, |modeEnergy L μ i.1| := by
          calc
            |∑ i ∈ S.filter (outerPred L μ M), modeEnergy L μ i.1|
              ≤ ∑ i ∈ S.filter (outerPred L μ M), |modeEnergy L μ i.1| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ B, |modeEnergy L μ i.1| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ ↦ hnonneg j hj)
        have hsq := sq_le_sq₀ (abs_nonneg _)
          (Finset.sum_nonneg hnonneg) |>.mpr habs
        linarith
      change Memℓp _ 2
      rw [memℓp_gen_iff hp2]
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
        (((lp.memℓp ψ).summable hp2).mul_left C)⟩
  map_add' ψ φ := by
    ext S
    simp only [lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext S
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma norm_outerKineticTruncLinear_le (L μ M : ℝ) (ψ : FockSpace) :
    ‖outerKineticTruncLinear L μ M ψ‖ ≤
      (∑ i ∈ (latticeBox L M) ×ˢ (Finset.univ : Finset Bool), |modeEnergy L μ i.1| + 1) * ‖ψ‖ := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let B : Finset Mode := (latticeBox L M) ×ˢ (Finset.univ : Finset Bool)
  let C : ℝ := ∑ i ∈ B, |modeEnergy L μ i.1| + 1
  have hC : 0 ≤ C := by positivity
  have hnonneg : ∀ j ∈ B, (0 : ℝ) ≤ |modeEnergy L μ j.1| := fun _ _ ↦ abs_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow]
  have h1 : ‖outerKineticTruncLinear L μ M ψ‖ ^ (2 : ℝ≥0∞).toReal =
      ∑' S : Finset Mode, ‖(outerKineticTruncLinear L μ M ψ) S‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp2 (outerKineticTruncLinear L μ M ψ)
  have h2 : ‖ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' S : Finset Mode, ‖ψ S‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp2 ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun S ↦ ?_)
    (((lp.memℓp (outerKineticTruncLinear L μ M ψ)).summable hp2).congr
      (fun S ↦ by simp [ENNReal.toReal_ofNat]))
    ((((lp.memℓp ψ).summable hp2).congr
      (fun S ↦ by simp [ENNReal.toReal_ofNat])).mul_left _)
  simp only [outerKineticTruncLinear, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsub : S.filter (outerPred L μ M) ⊆ B := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_product.mpr ⟨hi.2.2.1, Finset.mem_univ _⟩
  have habs : |∑ i ∈ S.filter (outerPred L μ M), modeEnergy L μ i.1| ≤ C := by
    calc
      |∑ i ∈ S.filter (outerPred L μ M), modeEnergy L μ i.1|
        ≤ ∑ i ∈ S.filter (outerPred L μ M), |modeEnergy L μ i.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ B, |modeEnergy L μ i.1| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ ↦ hnonneg j hj)
      _ ≤ C := by simp [C]
  exact (sq_le_sq₀ (abs_nonneg _) hC).mpr habs

/-- Bounded momentum-cutoff outer kinetic operator $H_{\mathrm{out},\le M}$ acting diagonally on
occupied modes outside the interacting shell $\Omega_{L,\mu}$. -/
def outerKineticTrunc (L μ M : ℝ) : FockSpace →L[ℂ] FockSpace :=
  (outerKineticTruncLinear L μ M).mkContinuous
    (∑ i ∈ (latticeBox L M) ×ˢ (Finset.univ : Finset Bool), |modeEnergy L μ i.1| + 1)
    (norm_outerKineticTruncLinear_le L μ M)

/-- Definitional coordinate action of `outerKineticTrunc L μ M`. -/
lemma outerKineticTrunc_def (L μ M : ℝ) (ψ : FockSpace) (S : Finset Mode) :
    (outerKineticTrunc L μ M ψ) S =
      ((∑ i ∈ S.filter (fun i ↦ i.1 ∉ shellFinset L μ ∧ i.1 ∈ latticeBox L M ∧
          ‖latticePoint L i.1‖ ^ 2 ≤ M), modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S := by
  change ((∑ i ∈ S.filter (outerPred L μ M), modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S = _
  congr 3

/-- Coordinate action of `outerKineticTrunc L μ M`. -/
@[simp]
lemma outerKineticTrunc_apply (L μ M : ℝ) (ψ : FockSpace) (S : Finset Mode) :
    (outerKineticTrunc L μ M ψ) S =
      ((∑ i ∈ S.filter (fun i ↦ i.1 ∉ shellFinset L μ ∧ i.1 ∈ latticeBox L M ∧
          ‖latticePoint L i.1‖ ^ 2 ≤ M), modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S :=
  outerKineticTrunc_def L μ M ψ S

/-- Quadratic form $\langle \psi, H_{\mathrm{out}} \psi \rangle$ of the outer kinetic energy
outside the interacting shell $\Omega_{L,\mu}$. -/
def outerKineticForm (L μ : ℝ) (ψ : FockSpace) : ℝ :=
  ∑' S : Finset Mode,
    (∑ i ∈ S.filter (fun i ↦ i.1 ∉ shellFinset L μ), modeEnergy L μ i.1) * ‖ψ S‖ ^ 2

/-- Definitional equation for `outerKineticForm`. -/
lemma outerKineticForm_def (L μ : ℝ) (ψ : FockSpace) :
    outerKineticForm L μ ψ =
      ∑' S : Finset Mode,
        (∑ i ∈ S.filter (fun i ↦ i.1 ∉ shellFinset L μ), modeEnergy L μ i.1) * ‖ψ S‖ ^ 2 := by
  rfl

/-- Local Cooper-pair Hamiltonian block
$h_p(\omega) := (|p|^2 - \mu)(n_{p,\uparrow} + n_{-p,\downarrow}) - \overline{\omega} b_p -
\omega b_p^*$ at momentum index $n \in \mathbb{Z}^3$. -/
def localPairBlock (L μ : ℝ) (n : Fin 3 → ℤ) (ω : ℂ) : FockSpace →L[ℂ] FockSpace :=
  ((modeEnergy L μ n : ℝ) : ℂ) • (numOp (n, true) + numOp (-n, false)) -
    star ω • pairAnnihilate n - ω • pairCreate n

/-- Definitional equation for `localPairBlock`. -/
lemma localPairBlock_def (L μ : ℝ) (n : Fin 3 → ℤ) (ω : ℂ) :
    localPairBlock L μ n ω =
      ((modeEnergy L μ n : ℝ) : ℂ) • (numOp (n, true) + numOp (-n, false)) -
        star ω • pairAnnihilate n - ω • pairCreate n := by
  rfl

/-- Approximating BCS Hamiltonian
$H_{\mathrm{app}}(\omega) := \frac{\sqrt{\mu}L^3}{g}|\omega|^2 + \sum_{p \in \Omega_{L,\mu}}
h_p(\omega)$. -/
def approxHam (L μ g : ℝ) (ω : ℂ) : FockSpace →L[ℂ] FockSpace :=
  ((Real.sqrt μ * L ^ 3 / g * ‖ω‖ ^ 2 : ℝ) : ℂ) • (1 : FockSpace →L[ℂ] FockSpace) +
    ∑ n ∈ shellFinset L μ, localPairBlock L μ n ω

/-- Definitional equation for `approxHam`. -/
lemma approxHam_def (L μ g : ℝ) (ω : ℂ) :
    approxHam L μ g ω =
      ((Real.sqrt μ * L ^ 3 / g * ‖ω‖ ^ 2 : ℝ) : ℂ) • (1 : FockSpace →L[ℂ] FockSpace) +
        ∑ n ∈ shellFinset L μ, localPairBlock L μ n ω := by
  rfl

/-! ### Coordinate Actions and Hilbert-Space Inner Product Helpers -/

private lemma numOp_apply (i : Mode) (ψ : FockSpace) (S : Finset Mode) :
    (numOp i ψ) S = if i ∈ S then ψ S else 0 := by
  rw [numOp_def, ContinuousLinearMap.comp_apply, create_apply]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, annihilate_apply, Finset.notMem_erase, not_false_eq_true,
      Finset.insert_erase hi, ← mul_assoc, fermionSign_mul_self, one_mul]
  · simp [hi]

private lemma sum_shellFinset_spin_eq (L μ : ℝ) (S : Finset Mode) (b : Bool) :
    (∑ i ∈ (S.filter (fun i ↦ i.1 ∈ shellFinset L μ)).filter (fun i ↦ i.2 = b),
      modeEnergy L μ i.1) =
      ∑ n ∈ shellFinset L μ, if (n, b) ∈ S then modeEnergy L μ n else 0 := by
  let S_b : Finset (Fin 3 → ℤ) :=
    ((S.filter (fun i ↦ i.1 ∈ shellFinset L μ)).filter (fun i ↦ i.2 = b)).image Prod.fst
  have himg :
      (S.filter (fun i ↦ i.1 ∈ shellFinset L μ)).filter (fun i ↦ i.2 = b) =
        S_b.image (fun n : Fin 3 → ℤ ↦ ((n, b) : Mode)) := by
    ext i
    simp only [S_b, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hiS, hish⟩, hib⟩
      refine ⟨i.1, ?_, Prod.ext rfl hib.symm⟩
      exact ⟨i, ⟨⟨hiS, hish⟩, hib⟩, rfl⟩
    · rintro ⟨n, ⟨j, h⟩, hnb⟩
      rw [← hnb, ← h.2]
      have hj_eq : (j.1, b) = j := Prod.ext rfl h.1.2.symm
      rw [hj_eq]
      exact h.1
  have hsub : S_b ⊆ shellFinset L μ := by
    intro n hn
    simp only [S_b, Finset.mem_image, Finset.mem_filter] at hn
    rcases hn with ⟨i, ⟨⟨_, hish⟩, _⟩, rfl⟩
    exact hish
  have hmem_Sb : ∀ n ∈ shellFinset L μ, n ∈ S_b ↔ (n, b) ∈ S := by
    intro n hn
    simp only [S_b, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨⟨hiS, _⟩, hib⟩, rfl⟩
      convert hiS using 1
      exact Prod.ext rfl hib.symm
    · intro hnS
      exact ⟨(n, b), ⟨⟨hnS, hn⟩, rfl⟩, rfl⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
    ← Finset.sum_subset hsub (fun n hn hn_not ↦ by simp [(hmem_Sb n hn).not.mp hn_not])]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  by_cases hnS : (n, b) ∈ S
  · simp [hnS]
  · exact absurd ((hmem_Sb n (hsub hn)).mp hn) hnS

private lemma sum_shellFinset_mode_eq (L μ : ℝ) (hL : 0 < L) (S : Finset Mode) :
    (∑ i ∈ S.filter (fun i ↦ i.1 ∈ shellFinset L μ), modeEnergy L μ i.1) =
      ∑ n ∈ shellFinset L μ,
        modeEnergy L μ n *
          ((if (n, true) ∈ S then (1 : ℝ) else 0) + (if (-n, false) ∈ S then 1 else 0)) := by
  have hspin :
      (∑ i ∈ S.filter (fun i ↦ i.1 ∈ shellFinset L μ), modeEnergy L μ i.1) =
        (∑ i ∈ (S.filter (fun i ↦ i.1 ∈ shellFinset L μ)).filter (fun i ↦ i.2 = true),
          modeEnergy L μ i.1) +
        (∑ i ∈ (S.filter (fun i ↦ i.1 ∈ shellFinset L μ)).filter (fun i ↦ i.2 = false),
          modeEnergy L μ i.1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun i ↦ i.1 ∈ shellFinset L μ))
      (fun i ↦ i.2 = true)]
    congr 1
  have hfalse :
      (∑ n ∈ shellFinset L μ, if (n, false) ∈ S then modeEnergy L μ n else 0) =
        ∑ n ∈ shellFinset L μ, if (-n, false) ∈ S then modeEnergy L μ n else 0 := by
    refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
    · intro n hn
      exact (neg_mem_shellFinset_iff hL n).mpr hn
    · intro n₁ _ n₂ _ h
      exact neg_inj.mp h
    · intro n hn
      exact ⟨-n, (neg_mem_shellFinset_iff hL n).mpr hn, neg_neg n⟩
    · intro n _
      simp [modeEnergy_neg]
  rw [hspin, sum_shellFinset_spin_eq L μ S true, sum_shellFinset_spin_eq L μ S false, hfalse,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> ring

private def shellKineticOp (L μ : ℝ) : FockSpace →L[ℂ] FockSpace :=
  ∑ n ∈ shellFinset L μ, ((modeEnergy L μ n : ℝ) : ℂ) • (numOp (n, true) + numOp (-n, false))

private lemma shellKineticOp_apply {L μ : ℝ} (hL : 0 < L) (ψ : FockSpace) (S : Finset Mode) :
    (shellKineticOp L μ ψ) S =
      ((∑ i ∈ S.filter (fun i ↦ i.1 ∈ shellFinset L μ), modeEnergy L μ i.1 : ℝ) : ℂ) * ψ S := by
  have hsum :
      (shellKineticOp L μ ψ) S =
        ∑ n ∈ shellFinset L μ,
          ((modeEnergy L μ n : ℝ) : ℂ) * ((numOp (n, true) ψ) S + (numOp (-n, false) ψ) S) := by
    simp only [shellKineticOp, sum_apply, smul_apply, add_apply, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hsum]
  simp_rw [numOp_apply]
  rw [sum_shellFinset_mode_eq L μ hL S]
  push_cast
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero] <;> ring

private lemma summable_re_inner_fockSpace (ψ φ : FockSpace) :
    Summable (fun S : Finset Mode ↦ RCLike.re (inner ℂ (ψ S) (φ S))) :=
  (Complex.reCLM.hasSum (lp.hasSum_inner ψ φ)).summable

private lemma re_inner_fockSpace (ψ φ : FockSpace) :
    RCLike.re (inner ℂ ψ φ) = ∑' S : Finset Mode, RCLike.re (inner ℂ (ψ S) (φ S)) := by
  rw [lp.inner_eq_tsum]
  change (inner ℂ ψ φ).re = ∑' S : Finset Mode, (inner ℂ (ψ S) (φ S)).re
  exact (Complex.reCLM.hasSum (lp.hasSum_inner ψ φ)).tsum_eq.symm

private lemma norm_sq_fockSpace (ψ : FockSpace) :
    ‖ψ‖ ^ 2 = ∑' S : Finset Mode, ‖ψ S‖ ^ 2 := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp2 ψ

private lemma summable_norm_sq_fockSpace (ψ : FockSpace) :
    Summable (fun S : Finset Mode ↦ ‖ψ S‖ ^ 2) := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp ψ).summable hp2

private lemma re_inner_ofReal_mul_self (a : ℝ) (z : ℂ) :
    RCLike.re (inner ℂ z ((a : ℂ) * z)) = a * ‖z‖ ^ 2 := by
  have h : inner ℂ z ((a : ℂ) * z) = ((a * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.inner_apply, mul_assoc, Complex.mul_conj']
    push_cast
    ring
  change (inner ℂ z ((a : ℂ) * z)).re = a * ‖z‖ ^ 2
  rw [h, Complex.ofReal_re]

private lemma re_inner_shellKineticOp {L μ : ℝ} (hL : 0 < L) (ψ : FockSpace) :
    RCLike.re (inner ℂ ψ (shellKineticOp L μ ψ)) =
      ∑' S : Finset Mode,
        (∑ i ∈ S.filter (fun i ↦ i.1 ∈ shellFinset L μ), modeEnergy L μ i.1) * ‖ψ S‖ ^ 2 := by
  rw [re_inner_fockSpace]
  refine tsum_congr fun S ↦ ?_
  rw [shellKineticOp_apply hL, re_inner_ofReal_mul_self]

private lemma summable_shellKinetic_term (L μ : ℝ) (ψ : FockSpace) :
    Summable (fun S : Finset Mode ↦
      (∑ i ∈ S.filter (fun i ↦ i.1 ∈ shellFinset L μ), modeEnergy L μ i.1) * ‖ψ S‖ ^ 2) := by
  let B : Finset Mode := (shellFinset L μ) ×ˢ (Finset.univ : Finset Bool)
  let C : ℝ := ∑ i ∈ B, |modeEnergy L μ i.1|
  refine Summable.of_norm_bounded ((summable_norm_sq_fockSpace ψ).mul_left C) fun S ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ S‖)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsub : S.filter (fun i ↦ i.1 ∈ shellFinset L μ) ⊆ B := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_product.mpr ⟨hi.2, Finset.mem_univ _⟩
  calc
    |∑ i ∈ S.filter (fun i ↦ i.1 ∈ shellFinset L μ), modeEnergy L μ i.1|
      ≤ ∑ i ∈ S.filter (fun i ↦ i.1 ∈ shellFinset L μ), |modeEnergy L μ i.1| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ C := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)

/-! ### Square-Completion Identities -/

private lemma adjoint_smul_op (c : ℂ) (A : FockSpace →L[ℂ] FockSpace) :
    (c • A).adjoint = star c • A.adjoint := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint]

private lemma adjoint_one_op :
    (1 : FockSpace →L[ℂ] FockSpace).adjoint = 1 := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_one]

private lemma interactionOp_eq_square_completion {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ)
    (hg : 0 < g) (ω : ℂ) :
    interactionOp L μ g =
      ((Real.sqrt μ * L ^ 3 / g * ‖ω‖ ^ 2 : ℝ) : ℂ) • (1 : FockSpace →L[ℂ] FockSpace) -
        (∑ n ∈ shellFinset L μ, (star ω • pairAnnihilate n + ω • pairCreate n)) -
        ((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) •
          ((pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace)).adjoint ∘L
            (pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace))) := by
  have hμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr (by linarith)
  set c : ℝ := Real.sqrt μ * L ^ 3 / g
  have hc_ne : c ≠ 0 := by simp only [c]; positivity
  have hc_inv : c⁻¹ = g / (Real.sqrt μ * L ^ 3) := by simp only [c, inv_div]
  have hZ_adj : (pairFieldZ L μ g).adjoint =
      ((c⁻¹ : ℝ) : ℂ) • ∑ n ∈ shellFinset L μ, pairCreate n := by
    rw [pairFieldZ_def, ← hc_inv, adjoint_smul_op, Complex.star_def, Complex.conj_ofReal, map_sum]
    rfl
  set I1 : FockSpace →L[ℂ] FockSpace := 1
  set Z := pairFieldZ L μ g
  have hquad :
      (Z - ω • I1).adjoint ∘L (Z - ω • I1) =
        Z.adjoint ∘L Z - star ω • Z - ω • Z.adjoint + (star ω * ω) • I1 := by
    rw [map_sub, adjoint_smul_op, adjoint_one_op]
    simp only [I1, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    module
  have hc_cancel : ((c : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hc_ne, Complex.ofReal_one]
  have hcZ : ((c : ℝ) : ℂ) • (star ω • Z) = ∑ n ∈ shellFinset L μ, star ω • pairAnnihilate n := by
    dsimp only [Z]
    rw [smul_comm, pairFieldZ_def, ← hc_inv, smul_smul, smul_smul, mul_assoc, hc_cancel, mul_one,
      Finset.smul_sum]
  have hcZ_adj : ((c : ℝ) : ℂ) • (ω • Z.adjoint) = ∑ n ∈ shellFinset L μ, ω • pairCreate n := by
    rw [smul_comm, hZ_adj, smul_smul, smul_smul, mul_assoc, hc_cancel, mul_one, Finset.smul_sum]
  have hstar_mul : star ω * ω = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by
    simp [RCLike.star_def, Complex.conj_mul']
  have hc_norm : ((c : ℝ) : ℂ) • ((star ω * ω) • I1) =
      ((c * ‖ω‖ ^ 2 : ℝ) : ℂ) • I1 := by
    rw [smul_smul, hstar_mul, ← Complex.ofReal_mul]
  rw [interactionOp_def, hquad, smul_add, smul_sub, smul_sub, hcZ, hcZ_adj, hc_norm]
  change -(((c : ℝ) : ℂ) • (Z.adjoint ∘L Z)) =
    ((c * ‖ω‖ ^ 2 : ℝ) : ℂ) • I1 -
      (∑ n ∈ shellFinset L μ, (star ω • pairAnnihilate n + ω • pairCreate n)) -
      (((c : ℝ) : ℂ) • (Z.adjoint ∘L Z) -
        (∑ n ∈ shellFinset L μ, star ω • pairAnnihilate n) -
        (∑ n ∈ shellFinset L μ, ω • pairCreate n) +
        ((c * ‖ω‖ ^ 2 : ℝ) : ℂ) • I1)
  rw [Finset.sum_add_distrib]
  abel

private lemma kineticTrunc_eq_outer_add_shell {L μ M : ℝ} (hL : 0 < L) (hM : μ + 1 ≤ M) :
    kineticTrunc L μ M = outerKineticTrunc L μ M + shellKineticOp L μ := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  ext S
  simp only [add_apply, lp.coeFn_add, Pi.add_apply, kineticTrunc_apply,
    outerKineticTrunc_apply, shellKineticOp_apply hL]
  let P_M : Mode → Prop := fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M
  have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter P_M)
    (fun i : Mode ↦ i.1 ∈ shellFinset L μ) (fun i : Mode ↦ modeEnergy L μ i.1)
  have h1 :
      (S.filter P_M).filter (fun i : Mode ↦ i.1 ∈ shellFinset L μ) =
        S.filter (fun i : Mode ↦ i.1 ∈ shellFinset L μ) := by
    ext i
    simp only [Finset.mem_filter, P_M]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hiS, hishell⟩ ↦ ?_⟩
    have hnorm : ‖latticePoint L i.1‖ ^ 2 ≤ M := by
      have h1' : |‖latticePoint L i.1‖ ^ 2 - μ| ≤ 1 := (mem_shellFinset_iff hL).mp hishell
      linarith [le_abs_self (‖latticePoint L i.1‖ ^ 2 - μ)]
    exact ⟨⟨hiS, mem_latticeBox_of_norm_sq_le hL (by linarith), hnorm⟩, hishell⟩
  have h2 :
      (S.filter P_M).filter (fun i : Mode ↦ i.1 ∉ shellFinset L μ) =
        S.filter (fun i : Mode ↦ i.1 ∉ shellFinset L μ ∧ i.1 ∈ latticeBox L M ∧
          ‖latticePoint L i.1‖ ^ 2 ≤ M) := by
    ext i
    simp only [Finset.mem_filter, P_M]
    tauto
  rw [h1, h2] at hsplit
  rw [← hsplit]
  push_cast
  ring

private lemma approxHam_eq_shell_sub {L μ g : ℝ} (ω : ℂ) :
    approxHam L μ g ω =
      ((Real.sqrt μ * L ^ 3 / g * ‖ω‖ ^ 2 : ℝ) : ℂ) • (1 : FockSpace →L[ℂ] FockSpace) +
        shellKineticOp L μ -
        ∑ n ∈ shellFinset L μ, (star ω • pairAnnihilate n + ω • pairCreate n) := by
  rw [approxHam_def, shellKineticOp]
  simp only [localPairBlock_def, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-- Exact square-completion identity for the momentum-cutoff reduced BCS Hamiltonian
$H_{L,\mu}^{(M)} = H_{\mathrm{out},\le M} + H_{\mathrm{app}}(\omega) -
\frac{\sqrt{\mu}L^3}{g}(Z - \omega)^*(Z - \omega)$. -/
theorem bcsHamTrunc_eq_square_completion {L μ g M : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g)
    (hM : μ + 1 ≤ M) (ω : ℂ) :
    bcsHamTrunc L μ g M =
      outerKineticTrunc L μ M + approxHam L μ g ω -
        ((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) •
          ((pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace)).adjoint ∘L
            (pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace))) := by
  rw [bcsHamTrunc_def, kineticTrunc_eq_outer_add_shell hL hM,
    interactionOp_eq_square_completion hL hμ hg ω, approxHam_eq_shell_sub ω]
  abel

/-- Exact square-completion identity for the reduced BCS quadratic form
$\langle \psi, H_{L,\mu} \psi \rangle$ on the kinetic form domain. -/
theorem bcsQuadForm_eq_square_completion {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g)
    (ω : ℂ) {ψ : FockSpace} (hψ : InFormDomain L μ ψ) :
    bcsQuadForm L μ g ψ =
      outerKineticForm L μ ψ + RCLike.re (inner ℂ ψ (approxHam L μ g ω ψ)) -
        (Real.sqrt μ * L ^ 3 / g) *
          ‖(pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace)) ψ‖ ^ 2 := by
  have hinter :
      interactionOp L μ g =
        approxHam L μ g ω - shellKineticOp L μ -
          ((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) •
            ((pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace)).adjoint ∘L
              (pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace))) := by
    rw [interactionOp_eq_square_completion hL hμ hg ω, approxHam_eq_shell_sub ω]
    abel
  set A := pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace)
  have hfluct :
      RCLike.re (inner ℂ ψ ((((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) • (A.adjoint ∘L A)) ψ)) =
        (Real.sqrt μ * L ^ 3 / g) * ‖A ψ‖ ^ 2 := by
    rw [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow]
    have hco : (RCLike.ofReal (‖A ψ‖ ^ 2) : ℂ) = ((‖A ψ‖ ^ 2 : ℝ) : ℂ) := rfl
    rw [hco, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have hkin_split :
      kineticForm L μ ψ - RCLike.re (inner ℂ ψ (shellKineticOp L μ ψ)) =
        outerKineticForm L μ ψ := by
    rw [kineticForm_def, re_inner_shellKineticOp hL ψ, outerKineticForm_def]
    have hsum_kin : Summable (fun S : Finset Mode ↦ basisKineticEnergy L μ S * ‖ψ S‖ ^ 2) := by
      refine Summable.of_abs ?_
      have heq : (fun S : Finset Mode ↦ |basisKineticEnergy L μ S * ‖ψ S‖ ^ 2|) =
          fun S : Finset Mode ↦ |basisKineticEnergy L μ S| * ‖ψ S‖ ^ 2 := by
        ext S
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ S‖)]
      rw [heq]
      exact hψ
    have hsum_shell := summable_shellKinetic_term L μ ψ
    rw [← hsum_kin.tsum_sub hsum_shell]
    refine tsum_congr fun S ↦ ?_
    rw [basisKineticEnergy_def, ← Finset.sum_filter_add_sum_filter_not S
      (fun i : Mode ↦ i.1 ∈ shellFinset L μ) (fun i : Mode ↦ modeEnergy L μ i.1)]
    ring
  rw [bcsQuadForm_def, hinter]
  simp only [sub_apply, inner_sub_right, map_sub]
  rw [hfluct]
  linarith

/-! ### Outer Kinetic Energy Lower Bound -/

private lemma outer_mode_sum_ge {L μ : ℝ} (hL : 0 < L) (S : Finset Mode) :
    2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n ≤
      ∑ i ∈ S.filter (fun i ↦ i.1 ∉ shellFinset L μ), modeEnergy L μ i.1 := by
  let F_out := (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ)
  let M_out : Finset Mode := F_out ×ˢ (Finset.univ : Finset Bool)
  let S_out := S.filter (fun i ↦ i.1 ∉ shellFinset L μ)
  have hM_sum :
      (∑ i ∈ M_out, modeEnergy L μ i.1) =
        2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n := by
    simp only [M_out, F_out, Finset.sum_product, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum]
  change _ ≤ ∑ i ∈ S_out, modeEnergy L μ i.1
  have h1 : ∑ i ∈ M_out, modeEnergy L μ i.1 ≤ ∑ i ∈ S_out ∩ M_out, modeEnergy L μ i.1 := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right : S_out ∩ M_out ⊆ M_out)]
    have hnonpos : ∑ i ∈ M_out \ (S_out ∩ M_out), modeEnergy L μ i.1 ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_inter] at hi
      have hiF : i.1 ∈ fermiSeaFinset L μ :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hi.1).1).1
      have hlt : ‖latticePoint L i.1‖ ^ 2 < μ := (mem_fermiSeaFinset_iff hL).mp hiF
      rw [modeEnergy_def]
      linarith
    linarith
  have h2 : 0 ≤ ∑ i ∈ S_out \ M_out, modeEnergy L μ i.1 := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_filter] at hi
    have hnotM : i.1 ∉ fermiSeaFinset L μ := by
      intro hmem
      exact hi.2 (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hmem, hi.1.2⟩, Finset.mem_univ _⟩)
    have hge : μ ≤ ‖latticePoint L i.1‖ ^ 2 := by
      rw [mem_fermiSeaFinset_iff hL] at hnotM
      linarith
    rw [modeEnergy_def]
    linarith
  have hS_split :
      (∑ i ∈ S_out, modeEnergy L μ i.1) =
        (∑ i ∈ S_out ∩ M_out, modeEnergy L μ i.1) +
          (∑ i ∈ S_out \ M_out, modeEnergy L μ i.1) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_out (fun i ↦ i ∈ M_out)
        (fun i ↦ modeEnergy L μ i.1), Finset.filter_mem_eq_inter]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext i
    simp
  linarith

/-- Lower bound for the outer kinetic energy form $H_{\mathrm{out}}$ obtained by filling all
modes below the Fermi surface outside $\Omega_{L,\mu}$. -/
theorem outerKineticForm_ge {L μ : ℝ} (hL : 0 < L) (hμ : 1 < μ) {ψ : FockSpace}
    (hψ : InFormDomain L μ ψ) :
    (2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n) *
        ‖ψ‖ ^ 2 ≤
      outerKineticForm L μ ψ := by
  have _ := hμ
  generalize hE :
    2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n = E_out
  have hsum_kin : Summable (fun S : Finset Mode ↦ basisKineticEnergy L μ S * ‖ψ S‖ ^ 2) := by
    refine Summable.of_abs ?_
    have heq : (fun S : Finset Mode ↦ |basisKineticEnergy L μ S * ‖ψ S‖ ^ 2|) =
        fun S : Finset Mode ↦ |basisKineticEnergy L μ S| * ‖ψ S‖ ^ 2 := by
      ext S
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ S‖)]
    rw [heq]
    exact hψ
  have hsum_out :
      Summable (fun S : Finset Mode ↦
        (∑ i ∈ S.filter (fun i ↦ i.1 ∉ shellFinset L μ), modeEnergy L μ i.1) * ‖ψ S‖ ^ 2) := by
    have heq :
        (fun S : Finset Mode ↦
          (∑ i ∈ S.filter (fun i ↦ i.1 ∉ shellFinset L μ), modeEnergy L μ i.1) * ‖ψ S‖ ^ 2) =
        fun S : Finset Mode ↦
          basisKineticEnergy L μ S * ‖ψ S‖ ^ 2 -
            (∑ i ∈ S.filter (fun i ↦ i.1 ∈ shellFinset L μ), modeEnergy L μ i.1) * ‖ψ S‖ ^ 2 := by
      ext S
      rw [basisKineticEnergy_def, ← Finset.sum_filter_add_sum_filter_not S
        (fun i : Mode ↦ i.1 ∈ shellFinset L μ) (fun i : Mode ↦ modeEnergy L μ i.1)]
      ring
    rw [heq]
    exact hsum_kin.sub (summable_shellKinetic_term L μ ψ)
  rw [outerKineticForm_def, norm_sq_fockSpace, ← tsum_mul_left]
  refine ((summable_norm_sq_fockSpace ψ).mul_left E_out).tsum_le_tsum (fun S ↦ ?_) hsum_out
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← hE]
  exact outer_mode_sum_ge hL S

private lemma outerTrunc_mode_sum_ge {L μ M : ℝ} (hL : 0 < L) (S : Finset Mode) :
    2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n ≤
      ∑ i ∈ S.filter (fun i ↦ i.1 ∉ shellFinset L μ ∧ i.1 ∈ latticeBox L M ∧
        ‖latticePoint L i.1‖ ^ 2 ≤ M), modeEnergy L μ i.1 := by
  let F_out := (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ)
  let M_out : Finset Mode := F_out ×ˢ (Finset.univ : Finset Bool)
  let S_outM := S.filter (fun i ↦ i.1 ∉ shellFinset L μ ∧ i.1 ∈ latticeBox L M ∧
    ‖latticePoint L i.1‖ ^ 2 ≤ M)
  have hM_sum :
      (∑ i ∈ M_out, modeEnergy L μ i.1) =
        2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n := by
    simp only [M_out, F_out, Finset.sum_product, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum]
  change _ ≤ ∑ i ∈ S_outM, modeEnergy L μ i.1
  have h1 : ∑ i ∈ M_out, modeEnergy L μ i.1 ≤ ∑ i ∈ S_outM ∩ M_out, modeEnergy L μ i.1 := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right : S_outM ∩ M_out ⊆ M_out)]
    have hnonpos : ∑ i ∈ M_out \ (S_outM ∩ M_out), modeEnergy L μ i.1 ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_inter] at hi
      have hiF : i.1 ∈ fermiSeaFinset L μ :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hi.1).1).1
      have hlt : ‖latticePoint L i.1‖ ^ 2 < μ := (mem_fermiSeaFinset_iff hL).mp hiF
      rw [modeEnergy_def]
      linarith
    linarith
  have h2 : 0 ≤ ∑ i ∈ S_outM \ M_out, modeEnergy L μ i.1 := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_filter] at hi
    have hnotM : i.1 ∉ fermiSeaFinset L μ := by
      intro hmem
      exact hi.2 (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hmem, hi.1.2.1⟩, Finset.mem_univ _⟩)
    have hge : μ ≤ ‖latticePoint L i.1‖ ^ 2 := by
      rw [mem_fermiSeaFinset_iff hL] at hnotM
      linarith
    rw [modeEnergy_def]
    linarith
  have hS_split :
      (∑ i ∈ S_outM, modeEnergy L μ i.1) =
        (∑ i ∈ S_outM ∩ M_out, modeEnergy L μ i.1) +
          (∑ i ∈ S_outM \ M_out, modeEnergy L μ i.1) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_outM (fun i ↦ i ∈ M_out)
        (fun i ↦ modeEnergy L μ i.1), Finset.filter_mem_eq_inter]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext i
    simp
  linarith

private lemma outerKineticTrunc_re_inner_ge {L μ M : ℝ} (hL : 0 < L) (hM : μ + 1 ≤ M)
    (ψ : FockSpace) :
    (2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n) *
        ‖ψ‖ ^ 2 ≤
      RCLike.re (inner ℂ ψ (outerKineticTrunc L μ M ψ)) := by
  have _ := hM
  set E_out :=
    2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n
  set φ := outerKineticTrunc L μ M ψ
  have hsum_re : Summable (fun S : Finset Mode ↦ RCLike.re (inner ℂ (ψ S) (φ S))) :=
    summable_re_inner_fockSpace ψ φ
  have hterm : ∀ S : Finset Mode,
      E_out * ‖ψ S‖ ^ 2 ≤ RCLike.re (inner ℂ (ψ S) (φ S)) := fun S ↦ by
    dsimp only [φ]
    rw [outerKineticTrunc_apply, re_inner_ofReal_mul_self]
    exact mul_le_mul_of_nonneg_right (outerTrunc_mode_sum_ge hL S) (sq_nonneg _)
  rw [re_inner_fockSpace ψ φ, norm_sq_fockSpace, ← tsum_mul_left]
  exact ((summable_norm_sq_fockSpace ψ).mul_left E_out).tsum_le_tsum hterm hsum_re

/-! ### Four-Dimensional Local Cooper-Pair Block Lower Bound -/

private def pairSign (n : Fin 3 → ℤ) (S : Finset Mode) : ℂ :=
  fermionSign (-n, false) (insert (-n, false) S) *
    fermionSign (n, true) (insert (n, true) (insert (-n, false) S))

private lemma star_pairSign (n : Fin 3 → ℤ) (S : Finset Mode) :
    star (pairSign n S) = pairSign n S := by
  simp [pairSign]

private lemma norm_pairSign (n : Fin 3 → ℤ) (S : Finset Mode) :
    ‖pairSign n S‖ = 1 := by
  simp [pairSign]

private lemma pairAnnihilate_apply (n : Fin 3 → ℤ) (ψ : FockSpace) (S : Finset Mode) :
    (pairAnnihilate n ψ) S =
      if (n, true) ∉ S ∧ (-n, false) ∉ S then
        pairSign n S * ψ (insert (n, true) (insert (-n, false) S))
      else 0 := by
  rw [pairAnnihilate_def, ContinuousLinearMap.comp_apply, annihilate_apply]
  by_cases h2 : (-n, false) ∈ S
  · simp [h2]
  · simp only [h2, not_false_eq_true, ↓reduceIte, annihilate_apply]
    have h1_mem : (n, true) ∈ insert (-n, false) S ↔ (n, true) ∈ S := by
      simp [show (n, true) ≠ (-n, false) from fun h ↦ by cases (Prod.mk.inj h).2]
    by_cases h1 : (n, true) ∈ S
    · have h1' : (n, true) ∈ insert (-n, false) S := h1_mem.mpr h1
      simp [h1, h1']
    · have h1' : (n, true) ∉ insert (-n, false) S := fun h ↦ h1 (h1_mem.mp h)
      simp only [h1, h1', not_false_eq_true, and_self, ↓reduceIte, pairSign, mul_assoc]

private lemma pairCreate_apply_orbit (n : Fin 3 → ℤ) (ψ : FockSpace) {S₀ : Finset Mode}
    (h1 : (n, true) ∉ S₀) (h2 : (-n, false) ∉ S₀) :
    (pairCreate n ψ) S₀ = 0 ∧
      (pairCreate n ψ) (insert (n, true) S₀) = 0 ∧
      (pairCreate n ψ) (insert (-n, false) S₀) = 0 ∧
      (pairCreate n ψ) (insert (n, true) (insert (-n, false) S₀)) = pairSign n S₀ * ψ S₀ := by
  have h12 : (n, true) ≠ (-n, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h1_ins2 : (n, true) ∉ insert (-n, false) S₀ := by simp [h12, h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairCreate_eq_comp, ContinuousLinearMap.comp_apply, create_apply]
    simp [h1]
  · rw [pairCreate_eq_comp, ContinuousLinearMap.comp_apply, create_apply, Finset.erase_insert h1,
      create_apply]
    simp [h2]
  · rw [pairCreate_eq_comp, ContinuousLinearMap.comp_apply, create_apply]
    simp [h1_ins2]
  · rw [pairCreate_eq_comp, ContinuousLinearMap.comp_apply, create_apply,
      Finset.erase_insert h1_ins2, create_apply, Finset.erase_insert h2]
    simp only [Finset.mem_insert_self, ↓reduceIte, pairSign]
    ring

private def pairOrbitEquiv (i₁ i₂ : Mode) (h12 : i₁ ≠ i₂) :
    {S₀ : Finset Mode // i₁ ∉ S₀ ∧ i₂ ∉ S₀} × (Bool × Bool) ≃ Finset Mode where
  toFun p := (if p.2.1 then insert i₁ else id) ((if p.2.2 then insert i₂ else id) p.1.1)
  invFun S :=
    (⟨(S.erase i₁).erase i₂,
      ⟨fun h ↦ Finset.notMem_erase i₁ S (Finset.mem_of_mem_erase h), Finset.notMem_erase i₂ _⟩⟩,
      (decide (i₁ ∈ S), decide (i₂ ∈ S)))
  left_inv := by
    rintro ⟨⟨S₀, h1, h2⟩, b1, b2⟩
    ext : 1
    · ext x
      cases b1 <;> cases b2 <;> simp [h1, h2, h12]
    · cases b1 <;> cases b2 <;> simp [h1, h2, h12, h12.symm]
  right_inv S := by
    by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S
    · simp only [h1, h2, decide_true, ↓reduceIte]
      have h2' : i₂ ∈ S.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
      rw [Finset.insert_erase h2', Finset.insert_erase h1]
    · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, id_eq]
      rw [Finset.erase_eq_of_notMem (fun h ↦ h2 (Finset.mem_of_mem_erase h)),
        Finset.insert_erase h1]
    · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, id_eq]
      rw [Finset.erase_eq_of_notMem h1, Finset.insert_erase h2]
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, id_eq]
      rw [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2]

private lemma two_re_pair_cross_le (ω η x₀ x₁₂ : ℂ) (hη_star : star η = η) (hη_norm : ‖η‖ = 1) :
    -2 * (‖ω‖ * ‖x₀‖ * ‖x₁₂‖) ≤
      RCLike.re (inner ℂ x₀ (-star ω * η * x₁₂)) +
        RCLike.re (inner ℂ x₁₂ (-ω * η * x₀)) := by
  set u : ℂ := ω * η * x₀ * star x₁₂
  have h1 : inner ℂ x₀ (-star ω * η * x₁₂) = -star u := by
    simp only [u, RCLike.inner_apply, RCLike.star_def, star_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, hη_star]
    ring
  have h2 : inner ℂ x₁₂ (-ω * η * x₀) = -u := by
    simp only [u, RCLike.inner_apply, RCLike.star_def]
    ring
  have hre_star : RCLike.re (star u) = RCLike.re u := by
    change (star u).re = u.re
    rw [RCLike.star_def, Complex.conj_re]
  rw [h1, h2, map_neg, map_neg, hre_star]
  have hre : RCLike.re u ≤ ‖u‖ := RCLike.re_le_norm u
  have hu_norm : ‖u‖ = ‖ω‖ * ‖x₀‖ * ‖x₁₂‖ := by
    simp only [u, norm_mul, norm_star, hη_norm, mul_one]
  linarith

private lemma four_by_four_block_lower (ε : ℝ) (ω η x₀ x₁ x₂ x₁₂ : ℂ)
    (hη_star : star η = η) (hη_norm : ‖η‖ = 1) :
    let lam := ε - Real.sqrt (ε ^ 2 + ‖ω‖ ^ 2)
    lam * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₁₂‖ ^ 2) ≤
      RCLike.re (inner ℂ x₀ (-star ω * η * x₁₂)) +
        RCLike.re (inner ℂ x₁ ((ε : ℂ) * x₁)) +
        RCLike.re (inner ℂ x₂ ((ε : ℂ) * x₂)) +
        RCLike.re (inner ℂ x₁₂ ((2 * ε : ℝ) • x₁₂ - ω * η * x₀)) := by
  intro lam
  set r := Real.sqrt (ε ^ 2 + ‖ω‖ ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ε ^ 2 + ‖ω‖ ^ 2 := Real.sq_sqrt (by positivity)
  have habs_le : |ε| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hsub_nonneg : 0 ≤ r - ε := by linarith [le_abs_self ε]
  have hadd_nonneg : 0 ≤ r + ε := by linarith [neg_abs_le ε]
  have hprod : Real.sqrt (r - ε) * Real.sqrt (r + ε) = ‖ω‖ := by
    rw [← Real.sqrt_mul hsub_nonneg]
    have hmul : (r - ε) * (r + ε) = ‖ω‖ ^ 2 := by nlinarith
    rw [hmul, Real.sqrt_sq (norm_nonneg ω)]
  have hamgm :
      2 * (‖ω‖ * ‖x₀‖ * ‖x₁₂‖) ≤ (r - ε) * ‖x₀‖ ^ 2 + (r + ε) * ‖x₁₂‖ ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt (r - ε) * ‖x₀‖ - Real.sqrt (r + ε) * ‖x₁₂‖)
    have h1 : (Real.sqrt (r - ε) * ‖x₀‖) ^ 2 = (r - ε) * ‖x₀‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsub_nonneg]
    have h2 : (Real.sqrt (r + ε) * ‖x₁₂‖) ^ 2 = (r + ε) * ‖x₁₂‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hadd_nonneg]
    have h3 :
        2 * (Real.sqrt (r - ε) * ‖x₀‖) * (Real.sqrt (r + ε) * ‖x₁₂‖) =
          2 * (‖ω‖ * ‖x₀‖ * ‖x₁₂‖) := by
      calc
        2 * (Real.sqrt (r - ε) * ‖x₀‖) * (Real.sqrt (r + ε) * ‖x₁₂‖)
          = 2 * ((Real.sqrt (r - ε) * Real.sqrt (r + ε)) * ‖x₀‖ * ‖x₁₂‖) := by ring
        _ = 2 * (‖ω‖ * ‖x₀‖ * ‖x₁₂‖) := by rw [hprod]
    linarith
  have hcross := two_re_pair_cross_le ω η x₀ x₁₂ hη_star hη_norm
  have hdiag1 : RCLike.re (inner ℂ x₁ ((ε : ℂ) * x₁)) = ε * ‖x₁‖ ^ 2 :=
    re_inner_ofReal_mul_self ε x₁
  have hdiag2 : RCLike.re (inner ℂ x₂ ((ε : ℂ) * x₂)) = ε * ‖x₂‖ ^ 2 :=
    re_inner_ofReal_mul_self ε x₂
  have hdiag12 :
      RCLike.re (inner ℂ x₁₂ ((2 * ε : ℝ) • x₁₂ - ω * η * x₀)) =
        (2 * ε) * ‖x₁₂‖ ^ 2 + RCLike.re (inner ℂ x₁₂ (-ω * η * x₀)) := by
    rw [inner_sub_right, map_sub, Complex.real_smul, re_inner_ofReal_mul_self (2 * ε) x₁₂]
    have hneg : -RCLike.re (inner ℂ x₁₂ (ω * η * x₀)) =
        RCLike.re (inner ℂ x₁₂ (-ω * η * x₀)) := by
      rw [← map_neg, ← inner_neg_right]
      congr 2
      ring
    rw [sub_eq_add_neg, hneg]
  have h12_nonneg : 0 ≤ r * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by positivity
  dsimp only [lam, r] at h12_nonneg hamgm ⊢
  linarith

private lemma energy_sub_sqrt_eq (L μ : ℝ) (n : Fin 3 → ℤ) (ω : ℂ) :
    |modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖ω‖ ^ 2) +
        2 * modeEnergy L μ n * (if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0) =
      modeEnergy L μ n - Real.sqrt (modeEnergy L μ n ^ 2 + ‖ω‖ ^ 2) := by
  rw [sq_abs]
  by_cases hlt : ‖latticePoint L n‖ ^ 2 < μ
  · have hneg : modeEnergy L μ n < 0 := by rw [modeEnergy_def]; linarith
    simp only [hlt, ↓reduceIte, abs_of_neg hneg]
    ring
  · have hnonneg : 0 ≤ modeEnergy L μ n := by rw [modeEnergy_def]; linarith
    simp only [hlt, ↓reduceIte, abs_of_nonneg hnonneg]
    ring

private lemma localPairBlock_orbit_nonneg (L μ : ℝ) (n : Fin 3 → ℤ) (ω : ℂ) (ψ : FockSpace)
    (S₀ : Finset Mode) (h1 : (n, true) ∉ S₀) (h2 : (-n, false) ∉ S₀) :
    let lam := modeEnergy L μ n - Real.sqrt (modeEnergy L μ n ^ 2 + ‖ω‖ ^ 2)
    0 ≤
      (RCLike.re (inner ℂ (ψ (insert (n, true) (insert (-n, false) S₀)))
          ((localPairBlock L μ n ω ψ) (insert (n, true) (insert (-n, false) S₀)))) -
        lam * ‖ψ (insert (n, true) (insert (-n, false) S₀))‖ ^ 2) +
      (RCLike.re (inner ℂ (ψ (insert (n, true) S₀))
          ((localPairBlock L μ n ω ψ) (insert (n, true) S₀))) -
        lam * ‖ψ (insert (n, true) S₀)‖ ^ 2) +
      ((RCLike.re (inner ℂ (ψ (insert (-n, false) S₀))
          ((localPairBlock L μ n ω ψ) (insert (-n, false) S₀))) -
        lam * ‖ψ (insert (-n, false) S₀)‖ ^ 2) +
      (RCLike.re (inner ℂ (ψ S₀) ((localPairBlock L μ n ω ψ) S₀)) -
        lam * ‖ψ S₀‖ ^ 2)) := by
  intro lam
  have h12 : (n, true) ≠ (-n, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h1_ins2 : (n, true) ∉ insert (-n, false) S₀ := by simp [h12, h1]
  have h2_ins1 : (-n, false) ∉ insert (n, true) S₀ := by simp [h12.symm, h2]
  have horb := pairCreate_apply_orbit n ψ h1 h2
  have hblock0 :
      (localPairBlock L μ n ω ψ) S₀ =
        -star ω * pairSign n S₀ * ψ (insert (n, true) (insert (-n, false) S₀)) := by
    simp only [localPairBlock_def, sub_apply, smul_apply, add_apply, lp.coeFn_sub, lp.coeFn_smul,
      lp.coeFn_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, numOp_apply, h1, h2,
      not_false_eq_true, ↓reduceIte, pairAnnihilate_apply, and_self, horb.1]
    ring
  have hblock1 :
      (localPairBlock L μ n ω ψ) (insert (n, true) S₀) =
        ((modeEnergy L μ n : ℝ) : ℂ) * ψ (insert (n, true) S₀) := by
    simp only [localPairBlock_def, sub_apply, smul_apply, add_apply, lp.coeFn_sub, lp.coeFn_smul,
      lp.coeFn_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, numOp_apply,
      Finset.mem_insert_self, h2_ins1, not_false_eq_true, ↓reduceIte, pairAnnihilate_apply,
      not_true_eq_false, false_and, horb.2.1]
    ring
  have hblock2 :
      (localPairBlock L μ n ω ψ) (insert (-n, false) S₀) =
        ((modeEnergy L μ n : ℝ) : ℂ) * ψ (insert (-n, false) S₀) := by
    simp only [localPairBlock_def, sub_apply, smul_apply, add_apply, lp.coeFn_sub, lp.coeFn_smul,
      lp.coeFn_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, numOp_apply, h1_ins2,
      Finset.mem_insert_self, not_false_eq_true, ↓reduceIte, pairAnnihilate_apply,
      not_true_eq_false, and_false, horb.2.2.1]
    ring
  have hblock12 :
      (localPairBlock L μ n ω ψ) (insert (n, true) (insert (-n, false) S₀)) =
        (2 * modeEnergy L μ n : ℝ) • ψ (insert (n, true) (insert (-n, false) S₀)) -
          ω * pairSign n S₀ * ψ S₀ := by
    simp only [localPairBlock_def, sub_apply, smul_apply, add_apply, lp.coeFn_sub, lp.coeFn_smul,
      lp.coeFn_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, numOp_apply,
      Finset.mem_insert_self, Finset.mem_insert_of_mem, ↓reduceIte, pairAnnihilate_apply,
      not_true_eq_false, false_and, horb.2.2.2, Complex.real_smul]
    push_cast
    ring
  have h4 := four_by_four_block_lower (modeEnergy L μ n) ω (pairSign n S₀) (ψ S₀)
    (ψ (insert (n, true) S₀)) (ψ (insert (-n, false) S₀))
    (ψ (insert (n, true) (insert (-n, false) S₀)))
    (star_pairSign n S₀) (norm_pairSign n S₀)
  rw [hblock0, hblock1, hblock2, hblock12]
  dsimp only at h4
  linarith

/-- Lowest-eigenvalue bound on each four-dimensional Cooper-pair block $h_p(\omega)$ for
$p \in \Omega_{L,\mu}$, obtained by decomposing Fock space into four-state orbits of
$\{(p,\uparrow), (-p,\downarrow)\}$. -/
theorem localPairBlock_re_inner_ge {L μ : ℝ} (hL : 0 < L) (hμ : 1 < μ) {n : Fin 3 → ℤ}
    (hn : n ∈ shellFinset L μ) (ω : ℂ) (ψ : FockSpace) :
    (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖ω‖ ^ 2) +
        2 * modeEnergy L μ n * (if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0)) *
      ‖ψ‖ ^ 2 ≤
      RCLike.re (inner ℂ ψ (localPairBlock L μ n ω ψ)) := by
  have _ := ne_neg_of_mem_shellFinset hL hμ hn
  rw [energy_sub_sqrt_eq]
  generalize hlam : modeEnergy L μ n - Real.sqrt (modeEnergy L μ n ^ 2 + ‖ω‖ ^ 2) = lam
  set φ := localPairBlock L μ n ω ψ
  have hsum_re : Summable (fun S : Finset Mode ↦ RCLike.re (inner ℂ (ψ S) (φ S))) :=
    summable_re_inner_fockSpace ψ φ
  let f : Finset Mode → ℝ := fun S ↦ RCLike.re (inner ℂ (ψ S) (φ S)) - lam * ‖ψ S‖ ^ 2
  have hf_sum : Summable f := hsum_re.sub ((summable_norm_sq_fockSpace ψ).mul_left lam)
  have htsum_eq :
      ∑' S : Finset Mode, f S = RCLike.re (inner ℂ ψ φ) - lam * ‖ψ‖ ^ 2 := by
    rw [hsum_re.tsum_sub ((summable_norm_sq_fockSpace ψ).mul_left lam), re_inner_fockSpace ψ φ,
      norm_sq_fockSpace, tsum_mul_left]
  suffices hnonneg : 0 ≤ ∑' S : Finset Mode, f S by linarith
  have h12 : (n, true) ≠ (-n, false) := fun h ↦ by cases (Prod.mk.inj h).2
  let e := pairOrbitEquiv (n, true) (-n, false) h12
  rw [← e.tsum_eq f]
  have hf_prod : Summable (fun p ↦ f (e p)) := e.summable_iff.mpr hf_sum
  rw [hf_prod.tsum_prod' (fun _ ↦ Summable.of_finite)]
  refine tsum_nonneg fun S₀ ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  rcases S₀ with ⟨S₀, h1, h2⟩
  have horb := localPairBlock_orbit_nonneg L μ n ω ψ S₀ h1 h2
  simp only [f, φ, e, pairOrbitEquiv, Equiv.coe_fn_mk, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, id_eq] at horb ⊢
  rw [← hlam]
  exact horb

/-! ### Approximating-Hamiltonian and Reduced BCS Lower Bounds -/

private lemma fermiSea_add_bcsScalar_eq (L μ g : ℝ) (hL : 0 < L) (ω : ℂ) :
    fermiSeaEnergyFin L μ + bcsScalarEnergyFin L μ g ω =
      (2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n) +
        ((Real.sqrt μ * L ^ 3 / g) * ‖ω‖ ^ 2 +
          ∑ n ∈ shellFinset L μ,
            (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖ω‖ ^ 2) +
              2 * modeEnergy L μ n * (if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0))) := by
  have hfs_split :
      fermiSeaEnergyFin L μ =
        (2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n) +
          ∑ n ∈ shellFinset L μ,
            2 * modeEnergy L μ n * (if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0) := by
    rw [fermiSeaEnergyFin_def,
      ← Finset.sum_filter_add_sum_filter_not (fermiSeaFinset L μ) (fun n ↦ n ∈ shellFinset L μ)
        (fun n ↦ modeEnergy L μ n), mul_add, add_comm]
    congr 1
    have hfilt :
        (fermiSeaFinset L μ).filter (fun n ↦ n ∈ shellFinset L μ) =
          (shellFinset L μ).filter (fun n ↦ ‖latticePoint L n‖ ^ 2 < μ) := by
      ext n
      simp only [Finset.mem_filter, mem_fermiSeaFinset_iff hL]
      exact and_comm
    rw [hfilt, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  rw [hfs_split, bcsScalarEnergyFin_def]
  calc
    (2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n +
          ∑ n ∈ shellFinset L μ,
            2 * modeEnergy L μ n * (if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0)) +
        ((Real.sqrt μ * L ^ 3 / g) * ‖ω‖ ^ 2 +
          ∑ n ∈ shellFinset L μ,
            (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖ω‖ ^ 2)))
      = (2 * ∑ n ∈ (fermiSeaFinset L μ).filter (fun n ↦ n ∉ shellFinset L μ), modeEnergy L μ n) +
          ((Real.sqrt μ * L ^ 3 / g) * ‖ω‖ ^ 2 +
            (∑ n ∈ shellFinset L μ,
              (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖ω‖ ^ 2)) +
             ∑ n ∈ shellFinset L μ,
              2 * modeEnergy L μ n * (if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0))) := by ring
    _ = _ := by rw [← Finset.sum_add_distrib]

private lemma approxHam_re_inner_ge {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) (ω : ℂ)
    (ψ : FockSpace) :
    ((Real.sqrt μ * L ^ 3 / g) * ‖ω‖ ^ 2 +
        ∑ n ∈ shellFinset L μ,
          (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖ω‖ ^ 2) +
            2 * modeEnergy L μ n * (if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0))) *
      ‖ψ‖ ^ 2 ≤
      RCLike.re (inner ℂ ψ (approxHam L μ g ω ψ)) := by
  rw [approxHam_def, add_apply, smul_apply, one_apply_eq_self, sum_apply, inner_add_right,
    inner_smul_right, inner_sum, inner_self_eq_norm_sq_to_K, map_add, map_sum, add_mul,
    Finset.sum_mul, ← RCLike.ofReal_pow]
  refine add_le_add ?_ (Finset.sum_le_sum fun n hn ↦ localPairBlock_re_inner_ge hL hμ hn ω ψ)
  have hco : (RCLike.ofReal (‖ψ‖ ^ 2) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := rfl
  rw [hco, ← Complex.ofReal_mul]
  exact (Complex.ofReal_re _).le

/-- Operator lower bound $H_{\mathrm{out},\le M} + H_{\mathrm{app}}(\omega) \ge
E_{\mathrm{FS}}(L,\mu) + \mathscr{E}^{\mathrm{BCS}}_{L,\mu}(\omega)$ on $\mathcal{F}_f$. -/
theorem approxHam_lower_bound {L μ g M : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g)
    (hM : μ + 1 ≤ M) (ω : ℂ) (ψ : FockSpace) :
    (fermiSeaEnergyFin L μ + bcsScalarEnergyFin L μ g ω) * ‖ψ‖ ^ 2 ≤
      RCLike.re (inner ℂ ψ ((outerKineticTrunc L μ M + approxHam L μ g ω) ψ)) := by
  have _ := hg
  rw [fermiSea_add_bcsScalar_eq L μ g hL ω, add_mul, add_apply, inner_add_right, map_add]
  exact add_le_add (outerKineticTrunc_re_inner_ge hL hM ψ) (approxHam_re_inner_ge hL hμ ω ψ)

/-- Lower bound for the reduced BCS quadratic form $\langle \psi, H_{L,\mu} \psi \rangle$ in
terms of the finite-volume BCS minimum $E^{\mathrm{BCS}}_{L,\mu}$ and the pair-field fluctuation
$\|(Z - \omega)\psi\|^2$. -/
theorem bcsQuadForm_ge_approx_bound {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g)
    (ω : ℂ) {ψ : FockSpace} (hψ : InFormDomain L μ ψ) :
    (fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g) * ‖ψ‖ ^ 2 -
        (Real.sqrt μ * L ^ 3 / g) *
          ‖(pairFieldZ L μ g - ω • (1 : FockSpace →L[ℂ] FockSpace)) ψ‖ ^ 2 ≤
      bcsQuadForm L μ g ψ := by
  rw [bcsQuadForm_eq_square_completion hL hμ hg ω hψ]
  have h1 :
      (fermiSeaEnergyFin L μ + bcsScalarEnergyFin L μ g ω) * ‖ψ‖ ^ 2 ≤
        outerKineticForm L μ ψ + RCLike.re (inner ℂ ψ (approxHam L μ g ω ψ)) := by
    rw [fermiSea_add_bcsScalar_eq L μ g hL ω, add_mul]
    exact add_le_add (outerKineticForm_ge hL hμ hψ) (approxHam_re_inner_ge hL hμ ω ψ)
  have hmin : bcsMinEnergyFin L μ g ≤ bcsScalarEnergyFin L μ g ω :=
    csInf_le (bddBelow_range_bcsScalarEnergyFin hL hμ hg) ⟨ω, rfl⟩
  have h2 :
      (fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g) * ‖ψ‖ ^ 2 ≤
        (fermiSeaEnergyFin L μ + bcsScalarEnergyFin L μ g ω) * ‖ψ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (add_le_add_right hmin _) (sq_nonneg _)
  linarith

end Papers.arxiv_2609_04060
