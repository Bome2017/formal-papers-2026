module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus M. Noack, Maher B. Alghalayini, Mark
   D. Risser, "A General Kernel Framework for Non-CND Distance Measures Using |D|-Dimensional
   Sparse Landmark Embeddings", arXiv:2609.19083 (v2), https://arxiv.org/abs/2609.19083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sparse Landmark Embedding (SLE) Definitions and Bump-Function API

Core definitions and elementary properties for the Sparse Landmark Embedding (SLE) kernel
framework of Noack, Alghalayini, and Risser (`arXiv:2609.19083v2`):

1. **Normalized compactly supported bump function (`sleBump`)**: smooth transition realization
   via `expNegInvGlue`, support characterization, strict positivity and strict monotonicity on
   `[0, r)`, and shape-parameter monotonicity.
2. **Landmark embeddings (`bumpEmbedding`, `sleEmbedding`, `sleStationaryEmbedding`,
   `sleNsEmbedding`)**: stationary, heterogeneous-parameter, and spatially varying
   non-stationary feature maps into `EuclideanSpace ℝ (Fin m)`.
3. **SLE kernels (`rbfKernel`, `composedKernel`, `sleRbfKernel`, `sleStationaryRbfKernel`,
   `sleNsRbfKernel`, `sleNsVarRbfKernel`)**: Euclidean RBF inner kernel, general composed
   kernels, and stationary / non-stationary SLE-RBF kernels.
4. **Sparsity and matrix-support quantities (`activeSupport`, `l0Norm`, `jointSupport`,
   `jointL0Norm`, `overlapSupport`, `overlapL0Norm`, `embeddingMatrix`, `avgSparsity`)**.

## Main declarations

* `Papers.arxiv_2609_19083.sleBump`: normalized compactly supported bump function `b(d; a, r, β)`.
* `Papers.arxiv_2609_19083.sleBump_eq_expNegInvGlue`: smooth global representation via
  `expNegInvGlue`.
* `Papers.arxiv_2609_19083.sleBump_strictAntiOn`: strict decay on `[0, r)`.
* `Papers.arxiv_2609_19083.sleBump_strictAnti_shape`: strict decay in the shape parameter `β` on
  `(0, r)`.
* `Papers.arxiv_2609_19083.bumpEmbedding`, `Papers.arxiv_2609_19083.sleEmbedding`,
  `Papers.arxiv_2609_19083.sleStationaryEmbedding`, `Papers.arxiv_2609_19083.sleNsEmbedding`:
  landmark feature embeddings into `EuclideanSpace ℝ (Fin m)`.
* `Papers.arxiv_2609_19083.rbfKernel`, `Papers.arxiv_2609_19083.composedKernel`,
  `Papers.arxiv_2609_19083.sleRbfKernel`, `Papers.arxiv_2609_19083.sleStationaryRbfKernel`,
  `Papers.arxiv_2609_19083.sleNsRbfKernel`, `Papers.arxiv_2609_19083.sleNsVarRbfKernel`:
  composed and SLE-RBF kernels.
* `Papers.arxiv_2609_19083.activeSupport`, `Papers.arxiv_2609_19083.l0Norm`,
  `Papers.arxiv_2609_19083.jointSupport`, `Papers.arxiv_2609_19083.jointL0Norm`,
  `Papers.arxiv_2609_19083.overlapSupport`, `Papers.arxiv_2609_19083.overlapL0Norm`,
  `Papers.arxiv_2609_19083.embeddingMatrix`, `Papers.arxiv_2609_19083.avgSparsity`:
  coordinate support counts and empirical dataset sparsity.

## Source correspondence

`sle_paper_revised.tex` (`arXiv:2609.19083v2`):
* Section 4.1, Eq. (1)–(2) (lines 251–262): `composedKernel`.
* Section 4.4, Eq. (4) (`eq:bump`, lines 375–382) & Appendix I, Eq. (9)
  (`eq:bump-app`, lines 1399–1406): `sleBump`.
* Section 4.4, Eq. (5) (`eq:embedding`, lines 388–392) & Appendix I (line 1408):
  `sleEmbedding`, `sleStationaryEmbedding`, `bumpEmbedding`.
* Section 4.4, Eq. (6) (`eq:sle`, lines 397–400): `rbfKernel`, `sleRbfKernel`,
  `sleStationaryRbfKernel`.
* Appendix B, Eq. (7)–(8) (`eq:sle_ns`, `eq:ns_embedding`, lines 984–996) &
  Appendix B.1 (line 1045): `sleNsEmbedding`, `sleNsRbfKernel`, `sleNsVarRbfKernel`.
* Appendices A.3, A.6, A.10 & Appendix I (lines 722, 830, 941, 950, 1449): `activeSupport`,
  `l0Norm`, `jointSupport`, `jointL0Norm`, `overlapSupport`, `overlapL0Norm`, `embeddingMatrix`,
  `avgSparsity`, `sleBump_strictAnti_shape`.
-/

public section

namespace Papers.arxiv_2609_19083

open scoped InnerProductSpace

/-! ### Normalized Compactly Supported Bump Function -/

/-- The normalized compactly supported bump function `b(d; a, r, β)`: equal to
`a * exp (-β / (1 - (d / r)^2) + β)` for `|d| < r` (matching `d < r` for all nonnegative
distances `d ≥ 0`) and `0` otherwise. -/
noncomputable def sleBump (a r β d : ℝ) : ℝ :=
  if |d| < r then a * Real.exp (-β / (1 - (d / r) ^ 2) + β) else 0

/-- Definitional unfolding of `sleBump`. -/
theorem sleBump_def (a r β d : ℝ) :
    sleBump a r β d = if |d| < r then a * Real.exp (-β / (1 - (d / r) ^ 2) + β) else 0 := by
  rfl

/-- Evaluation of `sleBump` strictly inside the support `|d| < r`. -/
@[simp]
theorem sleBump_of_abs_lt {a r β : ℝ} (d : ℝ) (hd : |d| < r) :
    sleBump a r β d = a * Real.exp (-β / (1 - (d / r) ^ 2) + β) := by
  simp [sleBump, hd]

/-- Evaluation of `sleBump` for a nonnegative distance `0 ≤ d < r`. -/
theorem sleBump_of_lt_of_nonneg {a r β : ℝ} (d : ℝ) (hd0 : 0 ≤ d) (hdr : d < r) :
    sleBump a r β d = a * Real.exp (-β / (1 - (d / r) ^ 2) + β) :=
  sleBump_of_abs_lt d (by rwa [abs_of_nonneg hd0])

/-- Evaluation of `sleBump` outside the support `r ≤ |d|`. -/
@[simp]
theorem sleBump_of_le_abs {a r β : ℝ} (d : ℝ) (hd : r ≤ |d|) :
    sleBump a r β d = 0 := by
  simp [sleBump, not_lt.mpr hd]

/-- Evaluation of `sleBump` for `r ≤ d`. -/
theorem sleBump_of_le {a r β : ℝ} (d : ℝ) (hd : r ≤ d) :
    sleBump a r β d = 0 :=
  sleBump_of_le_abs d (hd.trans (le_abs_self d))

/-- On nonnegative inputs `0 ≤ d`, `sleBump` coincides verbatim with the piecewise formula on
`d < r` vs `r ≤ d`. -/
theorem sleBump_eq_ite_of_nonneg {a r β : ℝ} (d : ℝ) (hd0 : 0 ≤ d) :
    sleBump a r β d = if d < r then a * Real.exp (-β / (1 - (d / r) ^ 2) + β) else 0 := by
  rw [sleBump_def, abs_of_nonneg hd0]

/-- At `d = 0` with `0 < r`, `sleBump` attains its peak amplitude `a`. -/
theorem sleBump_zero (a : ℝ) {r : ℝ} (hr : 0 < r) (β : ℝ) :
    sleBump a r β 0 = a := by
  simp [sleBump, hr]

/-- Even symmetry `sleBump a r β (-d) = sleBump a r β d`. -/
@[simp]
theorem sleBump_neg (a r β d : ℝ) :
    sleBump a r β (-d) = sleBump a r β d := by
  simp [sleBump, neg_div]

/-- Global representation of `sleBump` in terms of Mathlib's smooth transition primitive
`expNegInvGlue`, valid for all `d : ℝ` when `0 < r` and `0 < β`. -/
theorem sleBump_eq_expNegInvGlue {a r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (d : ℝ) :
    sleBump a r β d = a * Real.exp β * expNegInvGlue ((1 - (d / r) ^ 2) / β) := by
  rw [sleBump_def]
  by_cases hd : |d| < r
  · have hdiv : |d / r| < 1 := by
      rw [abs_div, abs_of_pos hr]
      exact (div_lt_one hr).mpr hd
    have hsq : (d / r) ^ 2 < 1 := by
      have h1 : |d / r| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hdiv)
      simpa [sq_abs] using h1
    have hpos : 0 < (1 - (d / r) ^ 2) / β := div_pos (sub_pos.mpr hsq) hβ
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hd).elim), expNegInvGlue,
      ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hpos h).elim), inv_div, neg_div, mul_assoc,
      ← Real.exp_add, add_comm β]
  · have hle : r ≤ |d| := not_lt.mp hd
    have hdiv : 1 ≤ |d / r| := by
      rw [abs_div, abs_of_pos hr]
      exact (one_le_div hr).mpr hle
    have hsq : 1 ≤ (d / r) ^ 2 := by
      have h1 : 1 ^ 2 ≤ |d / r| ^ 2 := by gcongr
      simpa [sq_abs] using h1
    have hnonpos : (1 - (d / r) ^ 2) / β ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) hβ.le
    rw [ite_eq_right_iff.mpr (fun h ↦ (hd h).elim), expNegInvGlue.zero_of_nonpos hnonpos,
      mul_zero]

/-- Nonnegativity of `sleBump` for nonnegative amplitude `0 ≤ a`. -/
theorem sleBump_nonneg {a : ℝ} (ha : 0 ≤ a) (r β d : ℝ) :
    0 ≤ sleBump a r β d := by
  rw [sleBump_def]
  split_ifs
  · exact mul_nonneg ha (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `sleBump` inside its support `|d| < r` when `0 < a`. -/
theorem sleBump_pos_of_abs_lt {a r β : ℝ} (d : ℝ) (ha : 0 < a) (hd : |d| < r) :
    0 < sleBump a r β d := by
  rw [sleBump_of_abs_lt d hd]
  exact mul_pos ha (Real.exp_pos _)

/-- Strict positivity of `sleBump` on `[0, r)` when `0 < a`. -/
theorem sleBump_pos_of_lt_of_nonneg {a r β : ℝ} (d : ℝ) (ha : 0 < a) (hd0 : 0 ≤ d) (hdr : d < r) :
    0 < sleBump a r β d :=
  sleBump_pos_of_abs_lt d ha (by rwa [abs_of_nonneg hd0])

/-- Characterization of strict positivity of `sleBump` for `0 < a`. -/
theorem sleBump_pos_iff {a r β : ℝ} (d : ℝ) (ha : 0 < a) :
    0 < sleBump a r β d ↔ |d| < r := by
  refine ⟨fun h ↦ ?_, sleBump_pos_of_abs_lt d ha⟩
  by_contra hnot
  rw [sleBump_of_le_abs d (not_lt.mp hnot)] at h
  exact lt_irrefl 0 h

/-- Characterization of the zero locus of `sleBump` for `a ≠ 0`. -/
theorem sleBump_eq_zero_iff {a r β : ℝ} (d : ℝ) (ha : a ≠ 0) :
    sleBump a r β d = 0 ↔ r ≤ |d| := by
  rw [sleBump_def]
  split_ifs with hd
  · simp [ha, Real.exp_ne_zero, not_le.mpr hd]
  · simp [not_lt.mp hd]

/-- On nonnegative inputs `0 ≤ d`, `sleBump a r β d ≠ 0 ↔ d < r` when `a ≠ 0`. -/
theorem sleBump_ne_zero_iff_of_nonneg {a r β : ℝ} (d : ℝ) (ha : a ≠ 0) (hd0 : 0 ≤ d) :
    sleBump a r β d ≠ 0 ↔ d < r := by
  rw [ne_eq, sleBump_eq_zero_iff d ha, abs_of_nonneg hd0, not_le]

/-- Upper bound `sleBump a r β d ≤ a` for `0 ≤ a` and `0 < β`. -/
theorem sleBump_le_self {a r β : ℝ} (d : ℝ) (ha : 0 ≤ a) (hβ : 0 < β) :
    sleBump a r β d ≤ a := by
  rw [sleBump_def]
  split_ifs with hd
  · by_cases hr : r = 0
    · subst hr; linarith [abs_nonneg d]
    · have hsq_nonneg : 0 ≤ (d / r) ^ 2 := sq_nonneg _
      have hsq_lt : (d / r) ^ 2 < 1 := by
        have hr_pos : 0 < r := (abs_nonneg d).trans_lt hd
        have hdiv : |d / r| < 1 := by
          rw [abs_div, abs_of_pos hr_pos]
          exact (div_lt_one hr_pos).mpr hd
        have h1 : |d / r| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hdiv)
        simpa [sq_abs] using h1
      have hden_pos : 0 < 1 - (d / r) ^ 2 := sub_pos.mpr hsq_lt
      have hden_le : 1 - (d / r) ^ 2 ≤ 1 := sub_le_self 1 hsq_nonneg
      have hdiv_ge : 1 ≤ 1 / (1 - (d / r) ^ 2) := (one_le_div hden_pos).mpr hden_le
      have hexp_le : -β / (1 - (d / r) ^ 2) + β ≤ 0 := by
        have hmul : β ≤ β * (1 / (1 - (d / r) ^ 2)) := by
          simpa using mul_le_mul_of_nonneg_left hdiv_ge hβ.le
        have hrew : -β / (1 - (d / r) ^ 2) + β = β - β * (1 / (1 - (d / r) ^ 2)) := by ring
        linarith
      calc a * Real.exp (-β / (1 - (d / r) ^ 2) + β)
          ≤ a * Real.exp 0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) ha
        _ = a := by simp
  · exact ha

/-- Strict monotonicity (decay) of `sleBump a r β` on `[0, r)` when `0 < a`, `0 < r`, `0 < β`. -/
theorem sleBump_strictAntiOn {a r β : ℝ} (ha : 0 < a) (hr : 0 < r) (hβ : 0 < β) :
    StrictAntiOn (sleBump a r β) (Set.Ico 0 r) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  rw [sleBump_of_lt_of_nonneg d₁ hd₁.1 hd₁.2, sleBump_of_lt_of_nonneg d₂ hd₂.1 hd₂.2]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) ha
  have hdiv : d₁ / r < d₂ / r := div_lt_div_of_pos_right hlt hr
  have hsq : (d₁ / r) ^ 2 < (d₂ / r) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg (div_nonneg hd₁.1 hr.le), abs_of_nonneg (div_nonneg hd₂.1 hr.le)]
    exact hdiv)
  have hden₂ : 0 < 1 - (d₂ / r) ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (div_nonneg hd₂.1 hr.le) ((div_lt_one hr).mpr hd₂.2) two_ne_zero)
  have hden_lt : 1 - (d₂ / r) ^ 2 < 1 - (d₁ / r) ^ 2 := sub_lt_sub_left hsq 1
  have hinv : (1 - (d₁ / r) ^ 2)⁻¹ < (1 - (d₂ / r) ^ 2)⁻¹ :=
    inv_strictAnti₀ hden₂ hden_lt
  have hmul : β * (1 - (d₁ / r) ^ 2)⁻¹ < β * (1 - (d₂ / r) ^ 2)⁻¹ :=
    mul_lt_mul_of_pos_left hinv hβ
  have heq₁ : -β / (1 - (d₁ / r) ^ 2) + β = -(β * (1 - (d₁ / r) ^ 2)⁻¹) + β := by ring
  have heq₂ : -β / (1 - (d₂ / r) ^ 2) + β = -(β * (1 - (d₂ / r) ^ 2)⁻¹) + β := by ring
  linarith

/-- Strict decay of `sleBump a r β d` with respect to the shape parameter `β` on `0 < d < r`. -/
theorem sleBump_strictAnti_shape {a r : ℝ} (d : ℝ) {β₁ β₂ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd0 : 0 < d) (hdr : d < r) (hβ : β₁ < β₂) :
    sleBump a r β₂ d < sleBump a r β₁ d := by
  rw [sleBump_of_lt_of_nonneg d hd0.le hdr, sleBump_of_lt_of_nonneg d hd0.le hdr]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) ha
  have hdiv_pos : 0 < d / r := div_pos hd0 hr
  have hdiv_lt : d / r < 1 := (div_lt_one hr).mpr hdr
  have hsq_pos : 0 < (d / r) ^ 2 := sq_pos_of_pos hdiv_pos
  have hsq_lt : (d / r) ^ 2 < 1 := pow_lt_one₀ hdiv_pos.le hdiv_lt two_ne_zero
  have hden_pos : 0 < 1 - (d / r) ^ 2 := sub_pos.mpr hsq_lt
  have hratio_pos : 0 < (d / r) ^ 2 / (1 - (d / r) ^ 2) := div_pos hsq_pos hden_pos
  have hid (β : ℝ) : -β / (1 - (d / r) ^ 2) + β = -β * ((d / r) ^ 2 / (1 - (d / r) ^ 2)) := by
    rw [← mul_div_assoc, div_add' _ _ _ hden_pos.ne']
    congr 1
    ring
  rw [hid β₁, hid β₂]
  nlinarith

/-! ### Landmark Embeddings and SLE Kernels -/

/-- General bump-function landmark embedding `φ : X → EuclideanSpace ℝ (Fin m)` sending `x` to
`[b_1(d(x, x_1)), ..., b_m(d(x, x_m))]ᵀ`. -/
noncomputable def bumpEmbedding {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (b : Fin m → ℝ → ℝ) (x : X) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ b i (d x (landmarks i)))

/-- Definitional unfolding of `bumpEmbedding`. -/
theorem bumpEmbedding_def {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (b : Fin m → ℝ → ℝ) (x : X) :
    bumpEmbedding d landmarks b x = WithLp.toLp 2 (fun i : Fin m ↦ b i (d x (landmarks i))) := by
  rfl

/-- Coordinate evaluation of `bumpEmbedding`. -/
@[simp]
theorem bumpEmbedding_apply {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (b : Fin m → ℝ → ℝ) (x : X) (i : Fin m) :
    bumpEmbedding d landmarks b x i = b i (d x (landmarks i)) := by
  rfl

/-- The Sparse Landmark Embedding (SLE) `φ : X → EuclideanSpace ℝ (Fin m)` with per-landmark
parameters `(a_i, r_i, β_i)`. -/
noncomputable def sleEmbedding {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) (x : X) : EuclideanSpace ℝ (Fin m) :=
  bumpEmbedding d landmarks (fun i t ↦ sleBump (a i) (r i) (β i) t) x

/-- Definitional unfolding of `sleEmbedding`. -/
theorem sleEmbedding_def {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) (x : X) :
    sleEmbedding d landmarks a r β x =
      bumpEmbedding d landmarks (fun i t ↦ sleBump (a i) (r i) (β i) t) x := by
  rfl

/-- Coordinate evaluation of `sleEmbedding`. -/
@[simp]
theorem sleEmbedding_apply {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) (x : X) (i : Fin m) :
    sleEmbedding d landmarks a r β x i = sleBump (a i) (r i) (β i) (d x (landmarks i)) := by
  rfl

/-- The stationary Sparse Landmark Embedding with shared amplitude `a`, radius `r`, and shape `β`
across all landmarks. -/
noncomputable def sleStationaryEmbedding {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : ℝ) (x : X) : EuclideanSpace ℝ (Fin m) :=
  sleEmbedding d landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β) x

/-- Definitional unfolding of `sleStationaryEmbedding`. -/
theorem sleStationaryEmbedding_def {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : ℝ) (x : X) :
    sleStationaryEmbedding d landmarks a r β x =
      sleEmbedding d landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β) x := by
  rfl

/-- Coordinate evaluation of `sleStationaryEmbedding`. -/
@[simp]
theorem sleStationaryEmbedding_apply {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : ℝ) (x : X) (i : Fin m) :
    sleStationaryEmbedding d landmarks a r β x i = sleBump a r β (d x (landmarks i)) := by
  rfl

/-- The Euclidean Radial Basis Function (RBF) / squared-exponential kernel
`k_RBF(z, z') = σ^2 * exp (- ‖z - z'‖^2 / (2 * ℓ^2))` on a seminormed group `E`. -/
noncomputable def rbfKernel {E : Type*} [SeminormedAddCommGroup E] (σ ℓ : ℝ) (z z' : E) : ℝ :=
  σ ^ 2 * Real.exp (-(‖z - z'‖ ^ 2 / (2 * ℓ ^ 2)))

/-- Definitional unfolding of `rbfKernel`. -/
theorem rbfKernel_def {E : Type*} [SeminormedAddCommGroup E] (σ ℓ : ℝ) (z z' : E) :
    rbfKernel σ ℓ z z' = σ ^ 2 * Real.exp (-(‖z - z'‖ ^ 2 / (2 * ℓ ^ 2))) := by
  rfl

/-- Symmetry of `rbfKernel`. -/
theorem rbfKernel_symm {E : Type*} [SeminormedAddCommGroup E] (σ ℓ : ℝ) (z z' : E) :
    rbfKernel σ ℓ z z' = rbfKernel σ ℓ z' z := by
  simp [rbfKernel, norm_sub_rev]

/-- Diagonal value of `rbfKernel`. -/
@[simp]
theorem rbfKernel_self {E : Type*} [SeminormedAddCommGroup E] (σ ℓ : ℝ) (z : E) :
    rbfKernel σ ℓ z z = σ ^ 2 := by
  simp [rbfKernel]

/-- Nonnegativity of `rbfKernel`. -/
theorem rbfKernel_nonneg {E : Type*} [SeminormedAddCommGroup E] (σ ℓ : ℝ) (z z' : E) :
    0 ≤ rbfKernel σ ℓ z z' :=
  mul_nonneg (sq_nonneg σ) (Real.exp_pos _).le

/-- Upper bound `rbfKernel σ ℓ z z' ≤ σ ^ 2`. -/
theorem rbfKernel_le_sq {E : Type*} [SeminormedAddCommGroup E] (σ ℓ : ℝ) (z z' : E) :
    rbfKernel σ ℓ z z' ≤ σ ^ 2 := by
  rw [rbfKernel_def]
  have hnonpos : -(‖z - z'‖ ^ 2 / (2 * ℓ ^ 2)) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
  calc σ ^ 2 * Real.exp (-(‖z - z'‖ ^ 2 / (2 * ℓ ^ 2)))
      ≤ σ ^ 2 * Real.exp 0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnonpos) (sq_nonneg σ)
    _ = σ ^ 2 := by simp

/-- Composed kernel `k(x, x') = h(φ(x), φ(x'))` pulled back along a feature map `φ : X → Y`. -/
def composedKernel {X Y : Type*} (h : Y → Y → ℝ) (φ : X → Y) (x x' : X) : ℝ :=
  h (φ x) (φ x')

/-- Definitional unfolding of `composedKernel`. -/
theorem composedKernel_def {X Y : Type*} (h : Y → Y → ℝ) (φ : X → Y) (x x' : X) :
    composedKernel h φ x x' = h (φ x) (φ x') := by
  rfl

/-- The SLE-RBF kernel with per-landmark parameters `(a_i, r_i, β_i)`. -/
noncomputable def sleRbfKernel {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) (σ ℓ : ℝ) (x x' : X) : ℝ :=
  rbfKernel σ ℓ (sleEmbedding d landmarks a r β x) (sleEmbedding d landmarks a r β x')

/-- Definitional unfolding of `sleRbfKernel`. -/
theorem sleRbfKernel_def {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : Fin m → ℝ) (σ ℓ : ℝ) (x x' : X) :
    sleRbfKernel d landmarks a r β σ ℓ x x' =
      rbfKernel σ ℓ (sleEmbedding d landmarks a r β x) (sleEmbedding d landmarks a r β x') := by
  rfl

/-- The stationary SLE-RBF kernel `k_{SLE-RBF}` with shared parameters `(a, r, β)`. -/
noncomputable def sleStationaryRbfKernel {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β σ ℓ : ℝ) (x x' : X) : ℝ :=
  rbfKernel σ ℓ (sleStationaryEmbedding d landmarks a r β x)
    (sleStationaryEmbedding d landmarks a r β x')

/-- Definitional unfolding of `sleStationaryRbfKernel`. -/
theorem sleStationaryRbfKernel_def {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β σ ℓ : ℝ) (x x' : X) :
    sleStationaryRbfKernel d landmarks a r β σ ℓ x x' =
      rbfKernel σ ℓ (sleStationaryEmbedding d landmarks a r β x)
        (sleStationaryEmbedding d landmarks a r β x') := by
  rfl

/-- The non-stationary SLE embedding `φ^{NS}(x)` where each landmark `x_i` carries spatially
evaluated parameters `a(x_i)`, `r(x_i)`, `β(x_i)`. -/
noncomputable def sleNsEmbedding {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : X → ℝ) (x : X) : EuclideanSpace ℝ (Fin m) :=
  sleEmbedding d landmarks (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i))
    (fun i ↦ β (landmarks i)) x

/-- Definitional unfolding of `sleNsEmbedding`. -/
theorem sleNsEmbedding_def {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : X → ℝ) (x : X) :
    sleNsEmbedding d landmarks a r β x =
      sleEmbedding d landmarks (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i))
        (fun i ↦ β (landmarks i)) x := by
  rfl

/-- Coordinate evaluation of `sleNsEmbedding`. -/
@[simp]
theorem sleNsEmbedding_apply {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : X → ℝ) (x : X) (i : Fin m) :
    sleNsEmbedding d landmarks a r β x i =
      sleBump (a (landmarks i)) (r (landmarks i)) (β (landmarks i)) (d x (landmarks i)) := by
  rfl

/-- The non-stationary SLE-RBF kernel `k_{SLE-RBF}^{NS}` induced by `sleNsEmbedding`. -/
noncomputable def sleNsRbfKernel {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : X → ℝ) (σ ℓ : ℝ) (x x' : X) : ℝ :=
  rbfKernel σ ℓ (sleNsEmbedding d landmarks a r β x) (sleNsEmbedding d landmarks a r β x')

/-- Definitional unfolding of `sleNsRbfKernel`. -/
theorem sleNsRbfKernel_def {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β : X → ℝ) (σ ℓ : ℝ) (x x' : X) :
    sleNsRbfKernel d landmarks a r β σ ℓ x x' =
      rbfKernel σ ℓ (sleNsEmbedding d landmarks a r β x) (sleNsEmbedding d landmarks a r β x') := by
  rfl

/-- The non-stationary SLE-RBF kernel with spatially varying signal amplitude `σ(x)`. -/
noncomputable def sleNsVarRbfKernel {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β σ : X → ℝ) (ℓ : ℝ) (x x' : X) : ℝ :=
  σ x * σ x' *
    Real.exp (-(‖sleNsEmbedding d landmarks a r β x - sleNsEmbedding d landmarks a r β x'‖ ^ 2 /
      (2 * ℓ ^ 2)))

/-- Definitional unfolding of `sleNsVarRbfKernel`. -/
theorem sleNsVarRbfKernel_def {X : Type*} {m : ℕ} (d : X → X → ℝ) (landmarks : Fin m → X)
    (a r β σ : X → ℝ) (ℓ : ℝ) (x x' : X) :
    sleNsVarRbfKernel d landmarks a r β σ ℓ x x' =
      σ x * σ x' *
        Real.exp (-(‖sleNsEmbedding d landmarks a r β x - sleNsEmbedding d landmarks a r β x'‖ ^ 2 /
          (2 * ℓ ^ 2))) := by
  rfl

/-! ### Sparsity Counts and Embedding Matrix Definitions -/

section SparsityDefs

/-- Set of active (nonzero) coordinate indices `S_x = {i | v_i ≠ 0}` of a vector `v ∈ ℝ^m`. -/
noncomputable def activeSupport {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ v i ≠ 0) (fun i ↦ Classical.propDecidable (v i ≠ 0))
    Finset.univ

/-- Membership characterization of `activeSupport`. -/
@[simp]
theorem mem_activeSupport {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    i ∈ activeSupport v ↔ v i ≠ 0 := by
  classical
  simp [activeSupport]

/-- The `ℓ₀` sparsity count `‖v‖₀ = |{i | v_i ≠ 0}|` of a vector `v ∈ ℝ^m`. -/
noncomputable def l0Norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ℕ :=
  (activeSupport v).card

/-- Definitional unfolding of `l0Norm`. -/
theorem l0Norm_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    l0Norm v = (activeSupport v).card := by
  rfl

/-- Union of active coordinate supports `activeSupport u ∪ activeSupport v`. -/
noncomputable def jointSupport {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  activeSupport u ∪ activeSupport v

/-- Cardinality `s_{x,x'} = |activeSupport u ∪ activeSupport v|` of the joint active support. -/
noncomputable def jointL0Norm {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) : ℕ :=
  (jointSupport u v).card

/-- Definitional unfolding of `jointL0Norm`. -/
theorem jointL0Norm_def {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    jointL0Norm u v = (jointSupport u v).card := by
  rfl

/-- Intersection of active coordinate supports `activeSupport u ∩ activeSupport v`. -/
noncomputable def overlapSupport {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  activeSupport u ∩ activeSupport v

/-- Cardinality of the overlapping active coordinate support. -/
noncomputable def overlapL0Norm {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) : ℕ :=
  (overlapSupport u v).card

/-- Definitional unfolding of `overlapL0Norm`. -/
theorem overlapL0Norm_def {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    overlapL0Norm u v = (overlapSupport u v).card := by
  rfl

/-- The `N × m` embedding matrix `Φ` with rows `Φ_a = φ(z_a)` for a dataset `Z : Fin N → X`. -/
def embeddingMatrix {X : Type*} {N m : ℕ} (φ : X → EuclideanSpace ℝ (Fin m))
    (Z : Fin N → X) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun a i ↦ φ (Z a) i

/-- Entry evaluation of `embeddingMatrix`. -/
@[simp]
theorem embeddingMatrix_apply {X : Type*} {N m : ℕ} (φ : X → EuclideanSpace ℝ (Fin m))
    (Z : Fin N → X) (a : Fin N) (i : Fin m) :
    embeddingMatrix φ Z a i = φ (Z a) i := by
  rfl

/-- Average sparsity `s̄ = (1 / N) * ∑_{a=1}^N ‖φ(z_a)‖₀` across a dataset `Z : Fin N → X`. -/
noncomputable def avgSparsity {X : Type*} {N m : ℕ} (φ : X → EuclideanSpace ℝ (Fin m))
    (Z : Fin N → X) : ℝ :=
  (∑ a : Fin N, (l0Norm (φ (Z a)) : ℝ)) / (N : ℝ)

/-- Definitional unfolding of `avgSparsity`. -/
theorem avgSparsity_def {X : Type*} {N m : ℕ} (φ : X → EuclideanSpace ℝ (Fin m))
    (Z : Fin N → X) :
    avgSparsity φ Z = (∑ a : Fin N, (l0Norm (φ (Z a)) : ℝ)) / (N : ℝ) := by
  rfl

end SparsityDefs

end Papers.arxiv_2609_19083
