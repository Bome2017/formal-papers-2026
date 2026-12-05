module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.ConvolvedSequence

/-!
# PDO Convolution Growth Relations

Formalizes Section 4.1 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Roumieu and Beurling PDO convolution growth relations (`PDOGrowthRoumieu`, `PDOGrowthBeurling`,
  `PDOAssocRoumieu`, `PDOAssocBeurling`, and 1D counterparts),
- Parameter-reduction equivalences `\eqref{PDOmainrelationgen2}` and `\eqref{PDOmainrelationgen3}`,
- `Lemma \ref{PDOmainrelationgenlemma}` and `Lemma \ref{PDOmainrelationgenlemma1}`.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 4.1
  (`\eqref{PDOmainrelationgen}`–`Lemma \ref{PDOmainrelationgenlemma1}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter Finset MultiIndex Real

/-! ### Section 4.1: PDO Growth Relations -/

section PDOPreliminaries

/-- Roumieu PDO convolution growth relation `\eqref{PDOmainrelationgen}`:
`∀ a ≥ 1, ∀ b > 0, ∃ c > 0, ∃ A ≥ 1, ∀ α, M^{1/b}_α ≤ A (N^{1/c} ⋆ L^{1/a})_α`. -/
def PDOGrowthRoumieu {d : ℕ} (M N L : MultiIndex d → ℝ) : Prop :=
  ∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ α,
    scaleSeq M b⁻¹ α ≤ A * convolveSeq (scaleSeq N c⁻¹) (scaleSeq L a⁻¹) α
theorem pdoGrowthRoumieu_def {d : ℕ} (M N L : MultiIndex d → ℝ) :
    PDOGrowthRoumieu M N L = (∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ α,
      scaleSeq M b⁻¹ α ≤ A * convolveSeq (scaleSeq N c⁻¹) (scaleSeq L a⁻¹) α) := by rfl
@[simp, grind =] theorem pdoGrowthRoumieu_iff {d : ℕ} {M N L : MultiIndex d → ℝ} :
    PDOGrowthRoumieu M N L ↔ ∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ α,
      scaleSeq M b⁻¹ α ≤ A * convolveSeq (scaleSeq N c⁻¹) (scaleSeq L a⁻¹) α := Iff.rfl

/-- Beurling PDO convolution growth relation `\eqref{PDOmainrelationgen1}`:
`∀ a ≥ 1, ∀ b ≥ 1, ∃ c ≥ 1, ∃ A ≥ 1, ∀ α, M^{1/c}_α ≤ A (N^{1/b} ⋆ L^{1/a})_α`. -/
def PDOGrowthBeurling {d : ℕ} (M N L : MultiIndex d → ℝ) : Prop :=
  ∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ A ≥ (1 : ℝ), ∀ α,
    scaleSeq M c⁻¹ α ≤ A * convolveSeq (scaleSeq N b⁻¹) (scaleSeq L a⁻¹) α
theorem pdoGrowthBeurling_def {d : ℕ} (M N L : MultiIndex d → ℝ) :
    PDOGrowthBeurling M N L = (∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ A ≥ (1 : ℝ), ∀ α,
      scaleSeq M c⁻¹ α ≤ A * convolveSeq (scaleSeq N b⁻¹) (scaleSeq L a⁻¹) α) := by rfl
@[simp, grind =] theorem pdoGrowthBeurling_iff {d : ℕ} {M N L : MultiIndex d → ℝ} :
    PDOGrowthBeurling M N L ↔ ∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ A ≥ (1 : ℝ), ∀ α,
      scaleSeq M c⁻¹ α ≤ A * convolveSeq (scaleSeq N b⁻¹) (scaleSeq L a⁻¹) α := Iff.rfl

/-- One-dimensional Roumieu PDO convolution growth relation. -/
def PDOGrowthRoumieu1D (m n l : ℕ → ℝ) : Prop :=
  ∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ p,
    scaleSeq1D m b⁻¹ p ≤ A * convolveSeq1D (scaleSeq1D n c⁻¹) (scaleSeq1D l a⁻¹) p
theorem pdoGrowthRoumieu1D_def (m n l : ℕ → ℝ) :
    PDOGrowthRoumieu1D m n l = (∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ p,
      scaleSeq1D m b⁻¹ p ≤ A * convolveSeq1D (scaleSeq1D n c⁻¹) (scaleSeq1D l a⁻¹) p) := by rfl
@[simp, grind =] theorem pdoGrowthRoumieu1D_iff {m n l : ℕ → ℝ} :
    PDOGrowthRoumieu1D m n l ↔ ∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ p,
      scaleSeq1D m b⁻¹ p ≤ A * convolveSeq1D (scaleSeq1D n c⁻¹) (scaleSeq1D l a⁻¹) p := Iff.rfl

/-- One-dimensional Beurling PDO convolution growth relation. -/
def PDOGrowthBeurling1D (m n l : ℕ → ℝ) : Prop :=
  ∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ A ≥ (1 : ℝ), ∀ p,
    scaleSeq1D m c⁻¹ p ≤ A * convolveSeq1D (scaleSeq1D n b⁻¹) (scaleSeq1D l a⁻¹) p
theorem pdoGrowthBeurling1D_def (m n l : ℕ → ℝ) :
    PDOGrowthBeurling1D m n l = (∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ A ≥ (1 : ℝ), ∀ p,
      scaleSeq1D m c⁻¹ p ≤ A * convolveSeq1D (scaleSeq1D n b⁻¹) (scaleSeq1D l a⁻¹) p) := by rfl
@[simp, grind =] theorem pdoGrowthBeurling1D_iff {m n l : ℕ → ℝ} :
    PDOGrowthBeurling1D m n l ↔ ∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ A ≥ (1 : ℝ), ∀ p,
      scaleSeq1D m c⁻¹ p ≤ A * convolveSeq1D (scaleSeq1D n b⁻¹) (scaleSeq1D l a⁻¹) p := Iff.rfl

/-- Isotropic lift equivalence for `PDOGrowthRoumieu` in dimension `d ≥ 1`. -/
theorem pdoGrowthRoumieu_isotropicLift_iff {d : ℕ} [NeZero d] {m n l : ℕ → ℝ} :
    PDOGrowthRoumieu (isotropicLift (d := d) m) (isotropicLift (d := d) n)
      (isotropicLift (d := d) l) ↔ PDOGrowthRoumieu1D m n l := by
  simp only [pdoGrowthRoumieu_iff, pdoGrowthRoumieu1D_iff, ← isotropicLift_scaleSeq1D,
    ← isotropicLift_convolveSeq1D, isotropicLift_apply]
  exact ⟨fun H a ha b hb ↦ let ⟨c, hc, A, hA, bd⟩ := H a ha b hb
      ⟨c, hc, A, hA, fun p ↦ by simpa using bd (Pi.single 0 p)⟩,
    fun H a ha b hb ↦ let ⟨c, hc, A, hA, bd⟩ := H a ha b hb
      ⟨c, hc, A, hA, fun α ↦ bd α.degree⟩⟩

/-- Isotropic lift equivalence for `PDOGrowthBeurling` in dimension `d ≥ 1`. -/
theorem pdoGrowthBeurling_isotropicLift_iff {d : ℕ} [NeZero d] {m n l : ℕ → ℝ} :
    PDOGrowthBeurling (isotropicLift (d := d) m) (isotropicLift (d := d) n)
      (isotropicLift (d := d) l) ↔ PDOGrowthBeurling1D m n l := by
  simp only [pdoGrowthBeurling_iff, pdoGrowthBeurling1D_iff, ← isotropicLift_scaleSeq1D,
    ← isotropicLift_convolveSeq1D, isotropicLift_apply]
  exact ⟨fun H a ha b hb ↦ let ⟨c, hc, A, hA, bd⟩ := H a ha b hb
      ⟨c, hc, A, hA, fun p ↦ by simpa using bd (Pi.single 0 p)⟩,
    fun H a ha b hb ↦ let ⟨c, hc, A, hA, bd⟩ := H a ha b hb
      ⟨c, hc, A, hA, fun α ↦ bd α.degree⟩⟩

/-- Roumieu PDO associated-weight relation `\eqref{PDOmainrelationgenasso}`:
`∀ a ≥ 1, ∀ b > 0, ∃ c > 0, ∃ B ≥ 1, ∀ t, ω_N(c t) + ω_L(a t) ≤ ω_M(b t) + B`. -/
def PDOAssocRoumieu {d : ℕ} (M N L : MultiIndex d → ℝ) : Prop :=
  ∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∀ t : Fin d → ℝ,
    assocFun N (c • t) + assocFun L (a • t) ≤ assocFun M (b • t) + B
theorem pdoAssocRoumieu_def {d : ℕ} (M N L : MultiIndex d → ℝ) :
    PDOAssocRoumieu M N L = (∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ t : Fin d → ℝ, assocFun N (c • t) + assocFun L (a • t) ≤ assocFun M (b • t) + B) := by rfl
@[simp, grind =] theorem pdoAssocRoumieu_iff {d : ℕ} {M N L : MultiIndex d → ℝ} :
    PDOAssocRoumieu M N L ↔ ∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ t : Fin d → ℝ, assocFun N (c • t) + assocFun L (a • t) ≤ assocFun M (b • t) + B := Iff.rfl

/-- Beurling PDO associated-weight relation `\eqref{PDOmainrelationgenasso1}`:
`∀ a ≥ 1, ∀ b ≥ 1, ∃ c ≥ 1, ∃ B ≥ 1, ∀ t, ω_N(b t) + ω_L(a t) ≤ ω_M(c t) + B`. -/
def PDOAssocBeurling {d : ℕ} (M N L : MultiIndex d → ℝ) : Prop :=
  ∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ t : Fin d → ℝ,
    assocFun N (b • t) + assocFun L (a • t) ≤ assocFun M (c • t) + B
theorem pdoAssocBeurling_def {d : ℕ} (M N L : MultiIndex d → ℝ) :
    PDOAssocBeurling M N L = (∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ t : Fin d → ℝ, assocFun N (b • t) + assocFun L (a • t) ≤ assocFun M (c • t) + B) := by rfl
@[simp, grind =] theorem pdoAssocBeurling_iff {d : ℕ} {M N L : MultiIndex d → ℝ} :
    PDOAssocBeurling M N L ↔ ∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ t : Fin d → ℝ, assocFun N (b • t) + assocFun L (a • t) ≤ assocFun M (c • t) + B := Iff.rfl

/-- One-dimensional Roumieu PDO associated-weight relation. -/
def PDOAssocRoumieu1D (m n l : ℕ → ℝ) : Prop :=
  ∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
    assocFun1D n (c * t) + assocFun1D l (a * t) ≤ assocFun1D m (b * t) + B
theorem pdoAssocRoumieu1D_def (m n l : ℕ → ℝ) :
    PDOAssocRoumieu1D m n l = (∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ t ≥ (0 : ℝ),
        assocFun1D n (c * t) + assocFun1D l (a * t) ≤ assocFun1D m (b * t) + B) := by rfl
@[simp, grind =] theorem pdoAssocRoumieu1D_iff {m n l : ℕ → ℝ} :
    PDOAssocRoumieu1D m n l ↔ ∀ a ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ t ≥ (0 : ℝ),
        assocFun1D n (c * t) + assocFun1D l (a * t) ≤ assocFun1D m (b * t) + B := Iff.rfl

/-- One-dimensional Beurling PDO associated-weight relation. -/
def PDOAssocBeurling1D (m n l : ℕ → ℝ) : Prop :=
  ∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
    assocFun1D n (b * t) + assocFun1D l (a * t) ≤ assocFun1D m (c * t) + B
theorem pdoAssocBeurling1D_def (m n l : ℕ → ℝ) :
    PDOAssocBeurling1D m n l = (∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ t ≥ (0 : ℝ),
        assocFun1D n (b * t) + assocFun1D l (a * t) ≤ assocFun1D m (c * t) + B) := by rfl
@[simp, grind =] theorem pdoAssocBeurling1D_iff {m n l : ℕ → ℝ} :
    PDOAssocBeurling1D m n l ↔ ∀ a ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ t ≥ (0 : ℝ),
        assocFun1D n (b * t) + assocFun1D l (a * t) ≤ assocFun1D m (c * t) + B := Iff.rfl

private lemma sup'_abs_smul {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 ≤ c) (t : Fin d → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |(c • t) i|) =
      c * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |t i|) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |t i|)
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ |t j|) (Finset.mem_univ i)) hc
  · rw [hi₀, show c * |t i₀| = |(c • t) i₀| by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]]
    exact Finset.le_sup' (fun j ↦ |(c • t) j|) (Finset.mem_univ i₀)

private lemma assocFun_isotropicLift_eq {d : ℕ} [NeZero d] {m : ℕ → ℝ} (hm : IsPosSeq1D m)
    (t : Fin d → ℝ) :
    assocFun (isotropicLift (d := d) m) t =
      assocFun1D m (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |t i|) := by
  let r : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |t i|
  have hr_nn : 0 ≤ r :=
    (abs_nonneg (t 0)).trans (Finset.le_sup' (fun i ↦ |t i|) (Finset.mem_univ 0))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |t i|)
  have hrm : ∀ i, |t i| ≤ r := fun i ↦ Finset.le_sup' (fun j ↦ |t j|) (Finset.mem_univ i)
  have hm0 : ∀ α : MultiIndex d, |monomial t α| ≤ r ^ α.degree := fun α ↦ by
    rw [abs_monomial, monomial_def, degree_def, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦
      pow_le_pow_left₀ (abs_nonneg _) (hrm i) _
  have hmp := isPosSeq1D_iff.mp hm
  have hereal : assocFunEReal (isotropicLift (d := d) m) t =
      assocFunEReal (isotropicLift (d := 1) m) (fun _ ↦ r) := by
    rcases eq_or_lt_of_le hr_nn with hr0 | hrpos
    · have ht0 : t = 0 := funext fun i ↦ abs_eq_zero.mp
        (le_antisymm ((hrm i).trans hr0.symm.le) (abs_nonneg _))
      rw [ht0, ← hr0, show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl,
        assocFunEReal_zero, assocFunEReal_zero]
    · rw [assocFunEReal_def, assocFunEReal_def]
      refine le_antisymm (iSup_le fun α ↦ ?_) (iSup_le fun α ↦ ?_)
      · split_ifs with h0
        · exact bot_le
        · have hmon_pos : 0 < |monomial t α| := abs_pos.mpr (by rwa [← abs_ne_zero, abs_monomial])
          refine le_iSup_of_le (fun _ ↦ α.degree) ?_
          have hne : monomial (fun i : Fin 1 ↦ |(fun _ : Fin 1 ↦ r) i|)
              (fun _ ↦ α.degree) ≠ 0 := by simp [monomial_def, hrpos.ne']
          split_ifs with h1
          · exact absurd h1 hne
          · have hdeg : MultiIndex.degree (fun _ : Fin 1 ↦ α.degree) = α.degree := by
              rw [MultiIndex.degree_def, Fin.sum_univ_one]
            have hmon_eq : |monomial (fun _ : Fin 1 ↦ r) (fun _ ↦ α.degree)| = r ^ α.degree := by
              simp [monomial_def, abs_of_pos hrpos]
            simp only [EReal.coe_le_coe_iff, isotropicLift_apply, MultiIndex.degree_zero,
              hdeg, hmon_eq]
            exact Real.log_le_log (div_pos (mul_pos (hmp 0) hmon_pos) (hmp _))
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm0 α) (hmp 0).le)
                (hmp _).le)
      · split_ifs with h0
        · exact bot_le
        · refine le_iSup_of_le (Pi.single i₀ (α 0)) ?_
          have hne : monomial (fun i : Fin d ↦ |t i|) (Pi.single i₀ (α 0)) ≠ 0 := by
            rw [monomial_single, ← hi₀]; exact pow_ne_zero _ hrpos.ne'
          split_ifs with h1
          · exact absurd h1 hne
          · have h1' : |monomial (fun _ : Fin 1 ↦ r) α| = r ^ α 0 := by
              simp [monomial_def, abs_of_pos hrpos]
            have h2' : |monomial t (Pi.single i₀ (α 0))| = r ^ α 0 := by
              rw [abs_monomial, monomial_single, ← hi₀]
            have h4' : α.degree = α 0 := by rw [MultiIndex.degree_def, Fin.sum_univ_one]
            simp only [isotropicLift_apply, MultiIndex.degree_zero,
              MultiIndex.degree_single, h1', h2', h4', le_rfl]
  rw [assocFun_def, assocFun1D_def, assocFun_def, hereal]

private lemma assocFun_isotropicLift_smul {d : ℕ} [NeZero d] {m : ℕ → ℝ} (hm : IsPosSeq1D m)
    {c : ℝ} (hc : 0 ≤ c) (t : Fin d → ℝ) :
    assocFun (isotropicLift (d := d) m) (c • t) =
      assocFun1D m (c * Finset.univ.sup' Finset.univ_nonempty fun i ↦ |t i|) := by
  rw [assocFun_isotropicLift_eq hm, sup'_abs_smul hc]

private lemma assocFun_isotropicLift_const {d : ℕ} [NeZero d] {m : ℕ → ℝ} (hm : IsPosSeq1D m)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    assocFun (isotropicLift (d := d) m) (c • fun _ ↦ t) = assocFun1D m (c * t) := by
  rw [assocFun_isotropicLift_smul hm hc]; simp [abs_of_nonneg ht]

/-- Isotropic lift equivalence for `PDOAssocRoumieu` in dimension `d ≥ 1`. -/
theorem pdoAssocRoumieu_isotropicLift_iff {d : ℕ} [NeZero d] {m n l : ℕ → ℝ}
    (hm : IsPosSeq1D m) (hn : IsPosSeq1D n) (hl : IsPosSeq1D l) :
    PDOAssocRoumieu (isotropicLift (d := d) m) (isotropicLift (d := d) n)
      (isotropicLift (d := d) l) ↔ PDOAssocRoumieu1D m n l := by
  refine ⟨fun H a ha b hb ↦ ?_, fun H a ha b hb ↦ ?_⟩
  · obtain ⟨c, hc, B, hB, bd⟩ := H a ha b hb
    refine ⟨c, hc, B, hB, fun t ht ↦ ?_⟩
    simpa only [assocFun_isotropicLift_const hn hc.le ht,
      assocFun_isotropicLift_const hl (zero_le_one.trans ha) ht,
      assocFun_isotropicLift_const hm hb.le ht] using bd (fun _ ↦ t)
  · obtain ⟨c, hc, B, hB, bd⟩ := H a ha b hb
    refine ⟨c, hc, B, hB, fun t ↦ ?_⟩
    rw [assocFun_isotropicLift_smul hn hc.le,
      assocFun_isotropicLift_smul hl (zero_le_one.trans ha),
      assocFun_isotropicLift_smul hm hb.le]
    exact bd _ ((abs_nonneg (t 0)).trans (Finset.le_sup' (fun i ↦ |t i|) (Finset.mem_univ 0)))

/-- Isotropic lift equivalence for `PDOAssocBeurling` in dimension `d ≥ 1`. -/
theorem pdoAssocBeurling_isotropicLift_iff {d : ℕ} [NeZero d] {m n l : ℕ → ℝ}
    (hm : IsPosSeq1D m) (hn : IsPosSeq1D n) (hl : IsPosSeq1D l) :
    PDOAssocBeurling (isotropicLift (d := d) m) (isotropicLift (d := d) n)
      (isotropicLift (d := d) l) ↔ PDOAssocBeurling1D m n l := by
  refine ⟨fun H a ha b hb ↦ ?_, fun H a ha b hb ↦ ?_⟩
  · obtain ⟨c, hc, B, hB, bd⟩ := H a ha b hb
    refine ⟨c, hc, B, hB, fun t ht ↦ ?_⟩
    simpa only [assocFun_isotropicLift_const hn (zero_le_one.trans hb) ht,
      assocFun_isotropicLift_const hl (zero_le_one.trans ha) ht,
      assocFun_isotropicLift_const hm (zero_le_one.trans hc) ht] using bd (fun _ ↦ t)
  · obtain ⟨c, hc, B, hB, bd⟩ := H a ha b hb
    refine ⟨c, hc, B, hB, fun t ↦ ?_⟩
    rw [assocFun_isotropicLift_smul hn (zero_le_one.trans hb),
      assocFun_isotropicLift_smul hl (zero_le_one.trans ha),
      assocFun_isotropicLift_smul hm (zero_le_one.trans hc)]
    exact bd _ ((abs_nonneg (t 0)).trans (Finset.le_sup' (fun i ↦ |t i|) (Finset.mem_univ 0)))

private lemma convolveSeq_scaleSeq_mono {d : ℕ} {N L : MultiIndex d → ℝ}
    (hN : IsPosSeq N) (hL : IsPosSeq L) {r₁ r₁' r₂ r₂' : ℝ}
    (hr₁ : 0 ≤ r₁) (h1 : r₁ ≤ r₁') (hr₂ : 0 ≤ r₂) (h2 : r₂ ≤ r₂') (γ : MultiIndex d) :
    convolveSeq (scaleSeq N r₁) (scaleSeq L r₂) γ ≤
      convolveSeq (scaleSeq N r₁') (scaleSeq L r₂') γ := by
  have hNp := isPosSeq_iff.mp hN
  have hLp := isPosSeq_iff.mp hL
  obtain ⟨α, hα, heq⟩ := exists_eq_convolveSeq (scaleSeq N r₁') (scaleSeq L r₂') γ
  refine (convolveSeq_le (scaleSeq N r₁) (scaleSeq L r₂) hα).trans ?_
  rw [heq, scaleSeq_def, scaleSeq_def, scaleSeq_def, scaleSeq_def]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₁ h1 _) (hNp _).le)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₂ h2 _) (hLp _).le)
    (mul_nonneg (pow_nonneg hr₂ _) (hLp _).le)
    (mul_nonneg (pow_nonneg (hr₁.trans h1) _) (hNp _).le)

/-- `\eqref{PDOmainrelationgen2}`: equivalence of `PDOGrowthRoumieu` with its positive-power
form. -/
theorem pdoGrowthRoumieu_iff_pos_pow {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hM : IsPosSeq M) (hN : IsPosSeq N) (hL : IsPosSeq L) :
    PDOGrowthRoumieu M N L ↔
      ∀ a ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ α,
        scaleSeq M a α ≤ A * convolveSeq (scaleSeq N c⁻¹) (scaleSeq L a⁻¹) α := by
  have hMp := isPosSeq_iff.mp hM
  refine ⟨fun H a ha ↦ ?_, fun H a ha b hb ↦ ?_⟩
  · simpa only [inv_inv] using H a ha a⁻¹ (inv_pos.mpr (lt_of_lt_of_le zero_lt_one ha))
  · let a' : ℝ := max a b⁻¹
    have ha' : 1 ≤ a' := le_trans ha (le_max_left _ _)
    obtain ⟨c, hc, A, hA, bd⟩ := H a' ha'
    refine ⟨c, hc, A, hA, fun γ ↦ ?_⟩
    have hMle : scaleSeq M b⁻¹ γ ≤ scaleSeq M a' γ := by
      rw [scaleSeq_def, scaleSeq_def]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_pos.mpr hb).le (le_max_right _ _) _) (hMp γ).le
    have hcon := convolveSeq_scaleSeq_mono hN hL (inv_pos.mpr hc).le le_rfl
      (inv_pos.mpr (lt_of_lt_of_le zero_lt_one ha')).le
      (inv_anti₀ (lt_of_lt_of_le zero_lt_one ha) (le_max_left a b⁻¹)) γ
    exact hMle.trans ((bd γ).trans (mul_le_mul_of_nonneg_left hcon (by linarith)))

/-- 1D counterpart of `\eqref{PDOmainrelationgen2}`. -/
theorem pdoGrowthRoumieu1D_iff_pos_pow {m n l : ℕ → ℝ}
    (hm : IsPosSeq1D m) (hn : IsPosSeq1D n) (hl : IsPosSeq1D l) :
    PDOGrowthRoumieu1D m n l ↔
      ∀ a ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ p,
        scaleSeq1D m a p ≤ A * convolveSeq1D (scaleSeq1D n c⁻¹) (scaleSeq1D l a⁻¹) p := by
  rw [← pdoGrowthRoumieu_isotropicLift_iff (d := 1), pdoGrowthRoumieu_iff_pos_pow
    (isPosSeq_isotropicLift_iff.mpr hm) (isPosSeq_isotropicLift_iff.mpr hn)
    (isPosSeq_isotropicLift_iff.mpr hl)]
  simp only [← isotropicLift_scaleSeq1D, ← isotropicLift_convolveSeq1D, isotropicLift_apply]
  exact ⟨fun H a ha ↦ let ⟨c, hc, A, hA, bd⟩ := H a ha; ⟨c, hc, A, hA, fun p ↦ by
      simpa using bd (Pi.single 0 p)⟩,
    fun H a ha ↦ let ⟨c, hc, A, hA, bd⟩ := H a ha; ⟨c, hc, A, hA, fun α ↦ bd α.degree⟩⟩

/-- `\eqref{PDOmainrelationgen3}`: equivalence of `PDOGrowthBeurling` with its equal-parameter
form `∀ a ≥ 1, ∃ c ≥ 1, ∃ A ≥ 1, ∀ α, M^{1/c}_α ≤ A (N^{1/a} ⋆ L^{1/a})_α`. -/
theorem pdoGrowthBeurling_iff_same_param {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hN : IsPosSeq N) (hL : IsPosSeq L) :
    PDOGrowthBeurling M N L ↔
      ∀ a ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ A ≥ (1 : ℝ), ∀ α,
        scaleSeq M c⁻¹ α ≤ A * convolveSeq (scaleSeq N a⁻¹) (scaleSeq L a⁻¹) α := by
  refine ⟨fun H a ha ↦ H a ha a ha, fun H a ha b hb ↦ ?_⟩
  let m : ℝ := max a b
  have hm : 1 ≤ m := le_trans ha (le_max_left _ _)
  have hm_pos : 0 ≤ m⁻¹ := (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hm)).le
  obtain ⟨c, hc, A, hA, bd⟩ := H m hm
  refine ⟨c, hc, A, hA, fun γ ↦ (bd γ).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))⟩
  exact convolveSeq_scaleSeq_mono hN hL hm_pos
    (inv_anti₀ (lt_of_lt_of_le zero_lt_one hb) (le_max_right _ _)) hm_pos
    (inv_anti₀ (lt_of_lt_of_le zero_lt_one ha) (le_max_left _ _)) γ

/-- 1D counterpart of `\eqref{PDOmainrelationgen3}`. -/
theorem pdoGrowthBeurling1D_iff_same_param {m n l : ℕ → ℝ}
    (hn : IsPosSeq1D n) (hl : IsPosSeq1D l) :
    PDOGrowthBeurling1D m n l ↔
      ∀ a ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∃ A ≥ (1 : ℝ), ∀ p,
        scaleSeq1D m c⁻¹ p ≤ A * convolveSeq1D (scaleSeq1D n a⁻¹) (scaleSeq1D l a⁻¹) p := by
  rw [← pdoGrowthBeurling_isotropicLift_iff (d := 1), pdoGrowthBeurling_iff_same_param
    (isPosSeq_isotropicLift_iff.mpr hn) (isPosSeq_isotropicLift_iff.mpr hl)]
  simp only [← isotropicLift_scaleSeq1D, ← isotropicLift_convolveSeq1D, isotropicLift_apply]
  exact ⟨fun H a ha ↦ let ⟨c, hc, A, hA, bd⟩ := H a ha; ⟨c, hc, A, hA, fun p ↦ by
      simpa using bd (Pi.single 0 p)⟩,
    fun H a ha ↦ let ⟨c, hc, A, hA, bd⟩ := H a ha; ⟨c, hc, A, hA, fun α ↦ bd α.degree⟩⟩

private lemma assoc_of_growth_step {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hM : IsWeightSeq M) (hN : IsWeightSeq N) (hL : IsWeightSeq L)
    {a b c A : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hA : 1 ≤ A)
    (bd : ∀ α, scaleSeq M b⁻¹ α ≤ A * convolveSeq (scaleSeq N c⁻¹) (scaleSeq L a⁻¹) α) :
    ∃ B ≥ (1 : ℝ), ∀ t : Fin d → ℝ,
      assocFun N (c • t) + assocFun L (a • t) ≤ assocFun M (b • t) + B := by
  have hMs := (isWeightSeq_scaleSeq_iff (inv_pos.mpr hb)).mpr hM
  have hNs := (isWeightSeq_scaleSeq_iff (inv_pos.mpr hc)).mpr hN
  have hLs := (isWeightSeq_scaleSeq_iff (inv_pos.mpr ha)).mpr hL
  have hRs := isWeightSeq_convolveSeq hNs hLs
  refine ⟨max 1 (Real.log (A * (N 0 * L 0) / M 0)), le_max_left _ _, fun t ↦ ?_⟩
  have hE := assocFunEReal_le_mul hMs (isWeightSeq_iff.mp hRs).1 zero_lt_one (by linarith)
    (fun α ↦ by simpa only [one_pow, mul_one] using bd α) t
  rw [one_smul, scaleSeq_zero, convolveSeq_zero, scaleSeq_zero, scaleSeq_zero,
    ← coe_assocFun_eq_assocFunEReal hRs, ← coe_assocFun_eq_assocFunEReal hMs, ← EReal.coe_add,
    EReal.coe_le_coe_iff, assocFun_convolveSeq hNs hLs, assocFun_scaleSeq N (inv_pos.mpr hc),
    assocFun_scaleSeq L (inv_pos.mpr ha), assocFun_scaleSeq M (inv_pos.mpr hb),
    inv_inv, inv_inv, inv_inv] at hE
  exact hE.trans (add_le_add_right (le_max_right _ _) _)

/-- `Lemma \ref{PDOmainrelationgenlemma}` (Roumieu forward): `PDOGrowthRoumieu` implies
`PDOAssocRoumieu`. -/
theorem pdoGrowthRoumieu_implies_assoc {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hM : IsWeightSeq M) (hN : IsWeightSeq N) (hL : IsWeightSeq L)
    (h : PDOGrowthRoumieu M N L) : PDOAssocRoumieu M N L := fun a ha b hb ↦ by
  obtain ⟨c, hc, A, hA, bd⟩ := h a ha b hb
  obtain ⟨B, hB, hbd⟩ := assoc_of_growth_step hM hN hL (by linarith) hb hc hA bd
  exact ⟨c, hc, B, hB, hbd⟩

/-- `Lemma \ref{PDOmainrelationgenlemma}` (Beurling forward): `PDOGrowthBeurling` implies
`PDOAssocBeurling`. -/
theorem pdoGrowthBeurling_implies_assoc {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hM : IsWeightSeq M) (hN : IsWeightSeq N) (hL : IsWeightSeq L)
    (h : PDOGrowthBeurling M N L) : PDOAssocBeurling M N L := fun a ha b hb ↦ by
  obtain ⟨c, hc, A, hA, bd⟩ := h a ha b hb
  obtain ⟨B, hB, hbd⟩ :=
    assoc_of_growth_step hM hN hL (by linarith) (by linarith) (by linarith) hA bd
  exact ⟨c, hc, B, hB, hbd⟩

/-- 1D `Lemma \ref{PDOmainrelationgenlemma}` (Roumieu forward). -/
theorem pdoGrowthRoumieu1D_implies_assoc {m n l : ℕ → ℝ}
    (hm : IsWeightSeq1D m) (hn : IsWeightSeq1D n) (hl : IsWeightSeq1D l)
    (h : PDOGrowthRoumieu1D m n l) : PDOAssocRoumieu1D m n l :=
  (pdoAssocRoumieu_isotropicLift_iff (d := 1) (isWeightSeq1D_iff.mp hm).1
    (isWeightSeq1D_iff.mp hn).1 (isWeightSeq1D_iff.mp hl).1).mp
    (pdoGrowthRoumieu_implies_assoc (isWeightSeq_isotropicLift_iff.mpr hm)
      (isWeightSeq_isotropicLift_iff.mpr hn) (isWeightSeq_isotropicLift_iff.mpr hl)
      (pdoGrowthRoumieu_isotropicLift_iff.mpr h))

/-- 1D `Lemma \ref{PDOmainrelationgenlemma}` (Beurling forward). -/
theorem pdoGrowthBeurling1D_implies_assoc {m n l : ℕ → ℝ}
    (hm : IsWeightSeq1D m) (hn : IsWeightSeq1D n) (hl : IsWeightSeq1D l)
    (h : PDOGrowthBeurling1D m n l) : PDOAssocBeurling1D m n l :=
  (pdoAssocBeurling_isotropicLift_iff (d := 1) (isWeightSeq1D_iff.mp hm).1
    (isWeightSeq1D_iff.mp hn).1 (isWeightSeq1D_iff.mp hl).1).mp
    (pdoGrowthBeurling_implies_assoc (isWeightSeq_isotropicLift_iff.mpr hm)
      (isWeightSeq_isotropicLift_iff.mpr hn) (isWeightSeq_isotropicLift_iff.mpr hl)
      (pdoGrowthBeurling_isotropicLift_iff.mpr h))

private lemma growth_step_of_assoc {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hMlc : IsAnisoLogConvex M) (hMw : IsWeightSeq M) (hNw : IsWeightSeq N) (hLw : IsWeightSeq L)
    {a b c B : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (bd : ∀ t : Fin d → ℝ, assocFun N (c • t) + assocFun L (a • t) ≤ assocFun M (b • t) + B) :
    ∃ A ≥ (1 : ℝ), ∀ α,
      scaleSeq M b⁻¹ α ≤ A * convolveSeq (scaleSeq N c⁻¹) (scaleSeq L a⁻¹) α := by
  let M' := scaleSeq M b⁻¹
  let R' := convolveSeq (scaleSeq N c⁻¹) (scaleSeq L a⁻¹)
  have hM'lc : IsAnisoLogConvex M' := (isAnisoLogConvex_scaleSeq_iff (inv_pos.mpr hb)).mpr hMlc
  have hM'w : IsWeightSeq M' := (isWeightSeq_scaleSeq_iff (inv_pos.mpr hb)).mpr hMw
  have hNs := (isWeightSeq_scaleSeq_iff (inv_pos.mpr hc)).mpr hNw
  have hLs := (isWeightSeq_scaleSeq_iff (inv_pos.mpr ha)).mpr hLw
  have hR'w : IsWeightSeq R' := isWeightSeq_convolveSeq hNs hLs
  have hR'0 : 0 < R' 0 := isPosSeq_iff.mp (isWeightSeq_iff.mp hR'w).1 0
  have hM'0 : 0 < M' 0 := isPosSeq_iff.mp (isWeightSeq_iff.mp hM'w).1 0
  refine ⟨max 1 (M 0 * Real.exp B / (N 0 * L 0)), le_max_left _ _, fun α ↦ ?_⟩
  have hR'α : 0 < R' α := isPosSeq_iff.mp (isWeightSeq_iff.mp hR'w).1 α
  have hle_sup : sSup ((fun t : Fin d → ℝ ↦
      monomial t α / Real.exp (assocFun M' t)) '' {t | ∀ i, 0 < t i}) ≤
      Real.exp B * (R' α / R' 0) := by
    refine csSup_le ⟨_, 1, fun _ ↦ zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hmon_pos : 0 ≤ monomial t α := by
      rw [monomial_def]; exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (ht i).le _
    have hexp_R := abs_of_nonneg hmon_pos ▸ mul_abs_monomial_div_le_exp_assocFun hR'w t α
    have hassoc : assocFun R' t ≤ assocFun M' t + B := by
      dsimp only [M', R']
      rw [assocFun_convolveSeq hNs hLs, assocFun_scaleSeq N (inv_pos.mpr hc),
        assocFun_scaleSeq L (inv_pos.mpr ha), assocFun_scaleSeq M (inv_pos.mpr hb),
        inv_inv, inv_inv, inv_inv]
      exact bd t
    have hmul : R' 0 * monomial t α ≤ Real.exp (B + assocFun M' t) * R' α :=
      (div_le_iff₀ hR'α).mp (hexp_R.trans (Real.exp_le_exp.mpr (by linarith)))
    rw [div_le_iff₀ (Real.exp_pos _)]
    calc monomial t α
        = (R' 0 * monomial t α) / R' 0 := by field_simp [hR'0.ne']
      _ ≤ (Real.exp (B + assocFun M' t) * R' α) / R' 0 := div_le_div_of_nonneg_right hmul hR'0.le
      _ = Real.exp B * (R' α / R' 0) * Real.exp (assocFun M' t) := by rw [Real.exp_add]; ring
  have hM'_eq : M' α = M' 0 * sSup ((fun t : Fin d → ℝ ↦
      monomial t α / Real.exp (assocFun M' t)) '' {t | ∀ i, 0 < t i}) := by
    rw [← anisoLogConvex_eq_logConvexMinorant hM'lc hM'w α, logConvexMinorant_def]
  have hR'0_eq : R' 0 = N 0 * L 0 := by
    dsimp only [R']; rw [convolveSeq_zero, scaleSeq_zero, scaleSeq_zero]
  calc M' α ≤ M' 0 * (Real.exp B * (R' α / R' 0)) :=
        hM'_eq ▸ mul_le_mul_of_nonneg_left hle_sup hM'0.le
    _ = (M 0 * Real.exp B / (N 0 * L 0)) * R' α := by
        rw [show M' 0 = M 0 from scaleSeq_zero M b⁻¹, hR'0_eq]; ring
    _ ≤ max 1 (M 0 * Real.exp B / (N 0 * L 0)) * R' α :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hR'α.le

/-- `Lemma \ref{PDOmainrelationgenlemma}` (Roumieu equivalence for log-convex `M`):
`PDOGrowthRoumieu M N L ↔ PDOAssocRoumieu M N L`. -/
theorem pdoGrowthRoumieu_iff_assoc_of_logConvex {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hMlc : IsAnisoLogConvex M) (hMw : IsWeightSeq M) (hNw : IsWeightSeq N)
    (hLw : IsWeightSeq L) : PDOGrowthRoumieu M N L ↔ PDOAssocRoumieu M N L := by
  refine ⟨pdoGrowthRoumieu_implies_assoc hMw hNw hLw, fun H a ha b hb ↦ ?_⟩
  obtain ⟨c, hc, B, _, bd⟩ := H a ha b hb
  obtain ⟨A, hA, hbd⟩ := growth_step_of_assoc hMlc hMw hNw hLw (by linarith) hb hc bd
  exact ⟨c, hc, A, hA, hbd⟩

/-- `Lemma \ref{PDOmainrelationgenlemma}` (Beurling equivalence for log-convex `M`):
`PDOGrowthBeurling M N L ↔ PDOAssocBeurling M N L`. -/
theorem pdoGrowthBeurling_iff_assoc_of_logConvex {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hMlc : IsAnisoLogConvex M) (hMw : IsWeightSeq M) (hNw : IsWeightSeq N)
    (hLw : IsWeightSeq L) : PDOGrowthBeurling M N L ↔ PDOAssocBeurling M N L := by
  refine ⟨pdoGrowthBeurling_implies_assoc hMw hNw hLw, fun H a ha b hb ↦ ?_⟩
  obtain ⟨c, hc, B, _, bd⟩ := H a ha b hb
  obtain ⟨A, hA, hbd⟩ := growth_step_of_assoc hMlc hMw hNw hLw
    (by linarith) (by linarith) (by linarith) bd
  exact ⟨c, hc, A, hA, hbd⟩

/-- 1D `Lemma \ref{PDOmainrelationgenlemma}` (Roumieu equivalence for log-convex `m`). -/
theorem pdoGrowthRoumieu1D_iff_assoc_of_logConvex {m n l : ℕ → ℝ} (hmlc : IsLogConvex1D m)
    (hmw : IsWeightSeq1D m) (hnw : IsWeightSeq1D n) (hlw : IsWeightSeq1D l) :
    PDOGrowthRoumieu1D m n l ↔ PDOAssocRoumieu1D m n l := by
  rw [← pdoGrowthRoumieu_isotropicLift_iff (d := 1),
    ← pdoAssocRoumieu_isotropicLift_iff (d := 1) (isWeightSeq1D_iff.mp hmw).1
      (isWeightSeq1D_iff.mp hnw).1 (isWeightSeq1D_iff.mp hlw).1]
  exact pdoGrowthRoumieu_iff_assoc_of_logConvex (isAnisoLogConvex_isotropicLift_iff.mpr hmlc)
    (isWeightSeq_isotropicLift_iff.mpr hmw) (isWeightSeq_isotropicLift_iff.mpr hnw)
    (isWeightSeq_isotropicLift_iff.mpr hlw)

/-- 1D `Lemma \ref{PDOmainrelationgenlemma}` (Beurling equivalence for log-convex `m`). -/
theorem pdoGrowthBeurling1D_iff_assoc_of_logConvex {m n l : ℕ → ℝ} (hmlc : IsLogConvex1D m)
    (hmw : IsWeightSeq1D m) (hnw : IsWeightSeq1D n) (hlw : IsWeightSeq1D l) :
    PDOGrowthBeurling1D m n l ↔ PDOAssocBeurling1D m n l := by
  rw [← pdoGrowthBeurling_isotropicLift_iff (d := 1),
    ← pdoAssocBeurling_isotropicLift_iff (d := 1) (isWeightSeq1D_iff.mp hmw).1
      (isWeightSeq1D_iff.mp hnw).1 (isWeightSeq1D_iff.mp hlw).1]
  exact pdoGrowthBeurling_iff_assoc_of_logConvex (isAnisoLogConvex_isotropicLift_iff.mpr hmlc)
    (isWeightSeq_isotropicLift_iff.mpr hmw) (isWeightSeq_isotropicLift_iff.mpr hnw)
    (isWeightSeq_isotropicLift_iff.mpr hlw)

private lemma convolveSeq_scaleSeq_self {d : ℕ} (N L : MultiIndex d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (γ : MultiIndex d) :
    convolveSeq (scaleSeq N r) (scaleSeq L r) γ = scaleSeq (convolveSeq N L) r γ := by
  obtain ⟨α, hα, heq⟩ := exists_eq_convolveSeq N L γ
  have hdeg : ∀ β ≤ γ, β.degree + (γ - β).degree = γ.degree := fun β hβ ↦ by
    rw [degree_sub hβ]; exact Nat.add_sub_of_le (Finset.sum_le_sum fun i _ ↦ hβ i)
  refine le_antisymm ?_ (le_convolveSeq fun β hβ ↦ ?_)
  · refine (convolveSeq_le _ _ hα).trans_eq ?_
    rw [scaleSeq_def, scaleSeq_def, scaleSeq_def, heq, ← hdeg α hα, pow_add]; ring
  · rw [scaleSeq_def, scaleSeq_def, scaleSeq_def]
    calc r ^ γ.degree * convolveSeq N L γ
        ≤ r ^ γ.degree * (N β * L (γ - β)) :=
          mul_le_mul_of_nonneg_left (convolveSeq_le N L hβ) (pow_nonneg hr _)
      _ = r ^ β.degree * N β * (r ^ (γ - β).degree * L (γ - β)) := by
          rw [← hdeg β hβ, pow_add]; ring

/-- `Lemma \ref{PDOmainrelationgenlemma1}` (i): `M ◁ N ⋆ L` implies both `PDOGrowthRoumieu M N L`
and `PDOGrowthBeurling M N L`. -/
theorem pdoGrowth_of_seqLittleO {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hMN : SeqLittleO M (convolveSeq N L)) (hN : IsPosSeq N) (hL : IsPosSeq L) :
    PDOGrowthRoumieu M N L ∧ PDOGrowthBeurling M N L := by
  refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · obtain ⟨C, hC, bd⟩ := seqLittleO_iff.mp hMN (b / a) (div_pos hb (by linarith))
    refine ⟨a, by linarith, C, hC, fun γ ↦ ?_⟩
    rw [convolveSeq_scaleSeq_self N L (inv_pos.mpr (by linarith)).le γ,
      scaleSeq_def, scaleSeq_def]
    have hinv : b⁻¹ * (b / a) = a⁻¹ := by field_simp [hb.ne', (by linarith : a ≠ 0)]
    calc (b⁻¹) ^ γ.degree * M γ
        ≤ (b⁻¹) ^ γ.degree * (C * (b / a) ^ γ.degree * convolveSeq N L γ) :=
          mul_le_mul_of_nonneg_left (bd γ) (pow_nonneg (inv_pos.mpr hb).le _)
      _ = C * ((a⁻¹) ^ γ.degree * convolveSeq N L γ) := by rw [← hinv, mul_pow]; ring
  · let m : ℝ := max a b
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans ha (le_max_left _ _))
    obtain ⟨C, hC, bd⟩ := seqLittleO_iff.mp hMN m⁻¹ (inv_pos.mpr hm_pos)
    refine ⟨1, le_rfl, C, hC, fun γ ↦ ?_⟩
    rw [inv_one, scaleSeq_def, one_pow, one_mul]
    refine (bd γ).trans ?_
    rw [mul_assoc, ← scaleSeq_def, ← convolveSeq_scaleSeq_self N L (inv_pos.mpr hm_pos).le γ]
    exact mul_le_mul_of_nonneg_left (convolveSeq_scaleSeq_mono hN hL (inv_pos.mpr hm_pos).le
      (inv_anti₀ (by linarith) (le_max_right _ _)) (inv_pos.mpr hm_pos).le
      (inv_anti₀ (by linarith) (le_max_left _ _)) γ) (by linarith)

/-- 1D counterpart of `Lemma \ref{PDOmainrelationgenlemma1}` (i). -/
theorem pdoGrowth1D_of_seqLittleO1D {m n l : ℕ → ℝ}
    (hmn : SeqLittleO1D m (convolveSeq1D n l)) (hn : IsPosSeq1D n) (hl : IsPosSeq1D l) :
    PDOGrowthRoumieu1D m n l ∧ PDOGrowthBeurling1D m n l := by
  have h := pdoGrowth_of_seqLittleO (d := 1)
    (by rw [← isotropicLift_convolveSeq1D]; exact seqLittleO_isotropicLift_iff.mpr hmn)
    (isPosSeq_isotropicLift_iff.mpr hn) (isPosSeq_isotropicLift_iff.mpr hl)
  exact ⟨pdoGrowthRoumieu_isotropicLift_iff.mp h.1, pdoGrowthBeurling_isotropicLift_iff.mp h.2⟩

/-- `Lemma \ref{PDOmainrelationgenlemma1}` (ii): `(M, N)_{mg}` and `N ◁ L` imply both
`PDOAssocRoumieu M N L` and `PDOAssocBeurling M N L`. -/
theorem pdoAssoc_of_hasMixedModGrowth {d : ℕ} {M N L : MultiIndex d → ℝ}
    (hM : IsWeightSeq M) (hN : IsWeightSeq N) (hL : IsWeightSeq L)
    (hmg : HasMixedModGrowth M N) (hNL : SeqLittleO N L) :
    PDOAssocRoumieu M N L ∧ PDOAssocBeurling M N L := by
  obtain ⟨H, hH, h6⟩ := hasOmega6Aniso_of_hasMixedModGrowth hM hN hmg
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hLp : IsPosSeq L := (isWeightSeq_iff.mp hL).1
  refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · have hh : 0 < b / (H * a) := div_pos hb (mul_pos hHp (by linarith))
    obtain ⟨C, _, hlo⟩ := inclusioncharacterization_littleO hN hLp hNL (b / (H * a)) hh
    refine ⟨b / H, div_pos hb hHp, H + C, by linarith, fun t ↦ ?_⟩
    have hLbd := hlo (a • t)
    rw [smul_smul, show (b / (H * a)) * a = b / H by field_simp [hHp.ne', (by linarith : a ≠ 0)]]
      at hLbd
    have hMbd := h6 ((b / H) • t)
    rw [smul_smul, show H * (b / H) = b by field_simp [hHp.ne']] at hMbd
    linarith
  · have hh : 0 < b / a := div_pos (by linarith) (by linarith)
    obtain ⟨C, _, hlo⟩ := inclusioncharacterization_littleO hN hLp hNL (b / a) hh
    refine ⟨H * b, by nlinarith, H + C, by linarith, fun t ↦ ?_⟩
    have hLbd := hlo (a • t)
    rw [smul_smul, show (b / a) * a = b by field_simp [(by linarith : a ≠ 0)]] at hLbd
    have hMbd := h6 (b • t); rw [smul_smul] at hMbd; linarith

/-- 1D counterpart of `Lemma \ref{PDOmainrelationgenlemma1}` (ii). -/
theorem pdoAssoc1D_of_hasMixedModGrowth1D {m n l : ℕ → ℝ}
    (hm : IsWeightSeq1D m) (hn : IsWeightSeq1D n) (hl : IsWeightSeq1D l)
    (hmg : HasMixedModGrowth1D m n) (hnl : SeqLittleO1D n l) :
    PDOAssocRoumieu1D m n l ∧ PDOAssocBeurling1D m n l := by
  have h := pdoAssoc_of_hasMixedModGrowth (d := 1)
    (isWeightSeq_isotropicLift_iff.mpr hm) (isWeightSeq_isotropicLift_iff.mpr hn)
    (isWeightSeq_isotropicLift_iff.mpr hl) (hasMixedModGrowth_isotropicLift_iff.mpr hmg)
    (seqLittleO_isotropicLift_iff.mpr hnl)
  exact ⟨(pdoAssocRoumieu_isotropicLift_iff (isWeightSeq1D_iff.mp hm).1
    (isWeightSeq1D_iff.mp hn).1 (isWeightSeq1D_iff.mp hl).1).mp h.1,
    (pdoAssocBeurling_isotropicLift_iff (isWeightSeq1D_iff.mp hm).1
      (isWeightSeq1D_iff.mp hn).1 (isWeightSeq1D_iff.mp hl).1).mp h.2⟩

end PDOPreliminaries

end Papers.arxiv_2607_28112
