module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.VariableReturnsModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic Coordinates and Domains

Formalization of the logarithmic coordinate diffeomorphism and ratio domain from Section 3
(`\label{S3}`, lines 306–374) of Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki,
Alina-Daniela Vîlcu, and Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions* (`arXiv:2609.27646`):

1. **Logarithmic ratio and scale coordinates**: `Papers.arxiv_2609_27646.logRatioCoord`,
   `Papers.arxiv_2609_27646.logScaleCoord`, `Papers.arxiv_2609_27646.logCoord`,
   `Papers.arxiv_2609_27646.expFromLogCoords`, mutual inverse identities, `C^∞` regularity,
   and the open partial homeomorphism `Papers.arxiv_2609_27646.logCoordPartialHomeomorph`.
2. **Logarithmic coordinate and ratio domains**: `Papers.arxiv_2609_27646.logCoordDomain`,
   `Papers.arxiv_2609_27646.logRatioDomain`, openness, preconnectedness, and nonemptiness
   transfer from `U ⊆ posOrthant n`.

## Main declarations

- `Papers.arxiv_2609_27646.logRatioCoord`, `Papers.arxiv_2609_27646.logScaleCoord`,
  `Papers.arxiv_2609_27646.logCoord`, `Papers.arxiv_2609_27646.expFromLogCoords`,
  `Papers.arxiv_2609_27646.logCoordPartialHomeomorph`,
  `Papers.arxiv_2609_27646.logCoordPartialHomeomorph_apply`,
  `Papers.arxiv_2609_27646.logCoordPartialHomeomorph_symm_apply`,
  `Papers.arxiv_2609_27646.logCoordDomain`,
  `Papers.arxiv_2609_27646.isOpen_logCoordDomain`,
  `Papers.arxiv_2609_27646.isPreconnected_logCoordDomain`,
  `Papers.arxiv_2609_27646.logRatioDomain`,
  `Papers.arxiv_2609_27646.isOpen_logRatioDomain`,
  `Papers.arxiv_2609_27646.isPreconnected_logRatioDomain`,
  `Papers.arxiv_2609_27646.logRatioDomain_nonempty_iff`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
(Section 3, lines 313–374):
- Logarithmic coordinates `(u, v)` and inverse `x(u, v)` (`expFromLogCoords`, `logCoord`,
  `logCoordPartialHomeomorph`).
- Logarithmic domains `Ω` and `D = π(Ω)` (`logCoordDomain`, `logRatioDomain`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

open Filter Set Topology
open scoped ContDiff

noncomputable section

private lemma contDiffOn_coord_log {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ∞ω}
    (α : Fin n) : ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ x α) U := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj α
  change ContDiffOn ℝ m (⇑L) U
  exact L.contDiff.contDiffOn

section Coordinates

/-- Logarithmic ratio coordinates `u_i = Real.log (x_i / x_{n-1})` for `i : Fin (n - 1)`. -/
def logRatioCoord {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i : Fin (n - 1) ↦
    Real.log (x (Fin.castLE (Nat.sub_le n 1) i) / x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)

/-- Unfolding identity for `Papers.arxiv_2609_27646.logRatioCoord`. -/
theorem logRatioCoord_def {n : ℕ} (hn : 0 < n) :
    logRatioCoord hn = fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun i : Fin (n - 1) ↦
        Real.log (x (Fin.castLE (Nat.sub_le n 1) i) / x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :=
  rfl

/-- Componentwise evaluation of `Papers.arxiv_2609_27646.logRatioCoord`. -/
@[simp]
theorem logRatioCoord_apply {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) :
    logRatioCoord hn x i =
      Real.log (x (Fin.castLE (Nat.sub_le n 1) i) / x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :=
  rfl

/-- Logarithmic scale coordinate `v = Real.log (x_{n-1})`. -/
def logScaleCoord {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)

/-- Unfolding identity for `Papers.arxiv_2609_27646.logScaleCoord`. -/
theorem logScaleCoord_def {n : ℕ} (hn : 0 < n) :
    logScaleCoord hn = fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.log (x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_27646.logScaleCoord`. -/
@[simp]
theorem logScaleCoord_apply {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    logScaleCoord hn x = Real.log (x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :=
  rfl

/-- Combined logarithmic coordinate map `x ↦ (logRatioCoord hn x, logScaleCoord hn x)`. -/
def logCoord {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1)) × ℝ :=
  (logRatioCoord hn x, logScaleCoord hn x)

/-- Unfolding identity for `Papers.arxiv_2609_27646.logCoord`. -/
theorem logCoord_def {n : ℕ} (hn : 0 < n) :
    logCoord hn = fun x : EuclideanSpace ℝ (Fin n) ↦
      (logRatioCoord hn x, logScaleCoord hn x) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_27646.logCoord`. -/
@[simp]
theorem logCoord_apply {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    logCoord hn x = (logRatioCoord hn x, logScaleCoord hn x) :=
  rfl

/-- Inverse exponential coordinate map sending `(u, v)` to
`(exp (u_0 + v), ..., exp (u_{n-2} + v), exp v)`. -/
def expFromLogCoords {n : ℕ} (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun α : Fin n ↦
    if h : α.1 < n - 1 then Real.exp (q.1 ⟨α.1, h⟩ + q.2) else Real.exp q.2

/-- Unfolding identity for `Papers.arxiv_2609_27646.expFromLogCoords`. -/
theorem expFromLogCoords_def {n : ℕ} :
    expFromLogCoords (n := n) = fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      WithLp.toLp 2 fun α : Fin n ↦
        if h : α.1 < n - 1 then Real.exp (q.1 ⟨α.1, h⟩ + q.2) else Real.exp q.2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2609_27646.expFromLogCoords` at any ratio index
`i : Fin (n - 1)`. -/
@[simp]
theorem expFromLogCoords_apply_cast {n : ℕ} (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ)
    (i : Fin (n - 1)) :
    expFromLogCoords q (Fin.castLE (Nat.sub_le n 1) i) = Real.exp (q.1 i + q.2) := by
  change (if h : i.1 < n - 1 then Real.exp (q.1 ⟨i.1, h⟩ + q.2) else Real.exp q.2) =
    Real.exp (q.1 i + q.2)
  simp [i.isLt]

/-- Evaluation of `Papers.arxiv_2609_27646.expFromLogCoords` at the last index `n - 1`. -/
@[simp]
theorem expFromLogCoords_apply_last {n : ℕ} (hn : 0 < n)
    (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    expFromLogCoords q ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = Real.exp q.2 := by
  change (if h : n - 1 < n - 1 then Real.exp (q.1 ⟨n - 1, h⟩ + q.2) else Real.exp q.2) =
    Real.exp q.2
  simp

/-- Every point in the image of `Papers.arxiv_2609_27646.expFromLogCoords` belongs to
`posOrthant n`. -/
theorem expFromLogCoords_mem_posOrthant {n : ℕ} (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    expFromLogCoords q ∈ posOrthant n := by
  intro α
  change 0 < if h : α.1 < n - 1 then Real.exp (q.1 ⟨α.1, h⟩ + q.2) else Real.exp q.2
  split_ifs <;> exact Real.exp_pos _

/-- Scaling property of `Papers.arxiv_2609_27646.expFromLogCoords` under shifting the scale
variable `v`: `expFromLogCoords (u, v₂) = Real.exp (v₂ - v₁) • expFromLogCoords (u, v₁)`. -/
theorem expFromLogCoords_shift_scale {n : ℕ} (u : EuclideanSpace ℝ (Fin (n - 1))) (v₁ v₂ : ℝ) :
    expFromLogCoords (n := n) (u, v₂) = Real.exp (v₂ - v₁) • expFromLogCoords (u, v₁) := by
  ext α
  rw [PiLp.smul_apply, smul_eq_mul]
  change (if h : α.1 < n - 1 then Real.exp (u ⟨α.1, h⟩ + v₂) else Real.exp v₂) =
    Real.exp (v₂ - v₁) * (if h : α.1 < n - 1 then Real.exp (u ⟨α.1, h⟩ + v₁) else Real.exp v₁)
  split_ifs with h
  · rw [← Real.exp_add]
    congr 1
    ring
  · rw [← Real.exp_add]
    congr 1
    ring

/-- Right inverse identity: `expFromLogCoords (logCoord hn x) = x` for every `x ∈ posOrthant n`. -/
theorem expFromLogCoords_logCoord {n : ℕ} (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) :
    expFromLogCoords (logCoord hn x) = x := by
  ext α
  change (if h : α.1 < n - 1 then
      Real.exp (logRatioCoord hn x ⟨α.1, h⟩ + logScaleCoord hn x)
    else Real.exp (logScaleCoord hn x)) = x α
  split_ifs with h
  · rw [logRatioCoord_apply, logScaleCoord_apply]
    have hxLast : 0 < x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := hx _
    have hxAlpha : 0 < x (Fin.castLE (Nat.sub_le n 1) ⟨α.1, h⟩) := hx _
    rw [Real.exp_add, Real.exp_log (div_pos hxAlpha hxLast), Real.exp_log hxLast,
      div_mul_cancel₀ _ hxLast.ne']
    rfl
  · rw [logScaleCoord_apply, Real.exp_log (hx _)]
    have hlt : α.1 < n := α.isLt
    have hge : n - 1 ≤ α.1 := Nat.le_of_not_lt h
    have hval : α.1 = n - 1 := by omega
    have hLast : α = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := Fin.ext hval
    rw [hLast]

/-- Left inverse identity on ratio coordinates:
`logRatioCoord hn (expFromLogCoords (u, v)) = u`. -/
@[simp]
theorem logRatioCoord_expFromLogCoords {n : ℕ} (hn : 0 < n)
    (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    logRatioCoord hn (expFromLogCoords q) = q.1 := by
  ext i
  rw [logRatioCoord_apply, expFromLogCoords_apply_cast, expFromLogCoords_apply_last hn,
    ← Real.exp_sub, add_sub_cancel_right, Real.log_exp]

/-- Left inverse identity on the scale coordinate:
`logScaleCoord hn (expFromLogCoords (u, v)) = v`. -/
theorem logScaleCoord_expFromLogCoords {n : ℕ} (hn : 0 < n)
    (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    logScaleCoord hn (expFromLogCoords q) = q.2 := by
  rw [logScaleCoord_apply, expFromLogCoords_apply_last hn, Real.log_exp]

/-- Left inverse identity: `logCoord hn (expFromLogCoords q) = q` for every `(u, v)`. -/
theorem logCoord_expFromLogCoords {n : ℕ} (hn : 0 < n)
    (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    logCoord hn (expFromLogCoords q) = q :=
  Prod.ext (logRatioCoord_expFromLogCoords hn q) (logScaleCoord_expFromLogCoords hn q)

/-- The inverse coordinate map `Papers.arxiv_2609_27646.expFromLogCoords` is `C^∞` everywhere.
-/
theorem contDiff_expFromLogCoords {n : ℕ} :
    ContDiff ℝ ∞ (expFromLogCoords (n := n)) := by
  rw [expFromLogCoords_def]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp ?_
  refine contDiff_pi.mpr fun α ↦ ?_
  by_cases h : α.1 < n - 1
  · simp only [h, ↓reduceDIte]
    let p : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ := EuclideanSpace.proj ⟨α.1, h⟩
    exact Real.contDiff_exp.comp ((p.contDiff.comp contDiff_fst).add contDiff_snd)
  · simp only [h, ↓reduceDIte]
    exact Real.contDiff_exp.comp contDiff_snd

/-- Continuity of `Papers.arxiv_2609_27646.expFromLogCoords`. -/
theorem continuous_expFromLogCoords {n : ℕ} :
    Continuous (expFromLogCoords (n := n)) :=
  contDiff_expFromLogCoords.continuous

/-- The logarithmic ratio map `Papers.arxiv_2609_27646.logRatioCoord` is `C^∞` on
`posOrthant n`. -/
theorem contDiffOn_logRatioCoord {n : ℕ} (hn : 0 < n) :
    ContDiffOn ℝ ∞ (logRatioCoord hn) (posOrthant n) := by
  rw [logRatioCoord_def]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n - 1) ↦ ℝ)).symm.contDiff.comp_contDiffOn ?_
  refine contDiffOn_pi.mpr fun i ↦ ContDiffOn.log ?_ fun x hx ↦ ?_
  · exact (contDiffOn_coord_log _).div (contDiffOn_coord_log _)
      fun x hx ↦ (hx _).ne'
  · exact (div_pos (hx _) (hx _)).ne'

/-- Continuity of `Papers.arxiv_2609_27646.logRatioCoord` on `posOrthant n`. -/
theorem continuousOn_logRatioCoord {n : ℕ} (hn : 0 < n) :
    ContinuousOn (logRatioCoord hn) (posOrthant n) :=
  (contDiffOn_logRatioCoord hn).continuousOn

/-- The logarithmic scale map `Papers.arxiv_2609_27646.logScaleCoord` is `C^∞` on
`posOrthant n`. -/
theorem contDiffOn_logScaleCoord {n : ℕ} (hn : 0 < n) :
    ContDiffOn ℝ ∞ (logScaleCoord hn) (posOrthant n) := by
  rw [logScaleCoord_def]
  exact (contDiffOn_coord_log _).log fun x hx ↦ (hx _).ne'

/-- The combined logarithmic coordinate map `Papers.arxiv_2609_27646.logCoord` is `C^∞` on
`posOrthant n`. -/
theorem contDiffOn_logCoord {n : ℕ} (hn : 0 < n) :
    ContDiffOn ℝ ∞ (logCoord hn) (posOrthant n) := by
  rw [logCoord_def]
  exact (contDiffOn_logRatioCoord hn).prodMk (contDiffOn_logScaleCoord hn)

/-- Continuity of `Papers.arxiv_2609_27646.logCoord` on `posOrthant n`. -/
theorem continuousOn_logCoord {n : ℕ} (hn : 0 < n) :
    ContinuousOn (logCoord hn) (posOrthant n) :=
  (contDiffOn_logCoord hn).continuousOn

/-- Global open partial homeomorphism on `posOrthant n → Set.univ` realizing the logarithmic
coordinate diffeomorphism `(x₁, ..., xₙ) ↦ (ln(x₁/xₙ), ..., ln(x_{n-1}/xₙ), ln xₙ)`. -/
def logCoordPartialHomeomorph {n : ℕ} (hn : 0 < n) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) where
  toFun := logCoord hn
  invFun := expFromLogCoords
  source := posOrthant n
  target := Set.univ
  map_source' := fun _ _ ↦ Set.mem_univ _
  map_target' := fun q _ ↦ expFromLogCoords_mem_posOrthant q
  left_inv' := fun _ hx ↦ expFromLogCoords_logCoord hn hx
  right_inv' := fun q _ ↦ logCoord_expFromLogCoords hn q
  open_source := isOpen_posOrthant n
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_logCoord hn
  continuousOn_invFun := continuous_expFromLogCoords.continuousOn

@[simp]
theorem logCoordPartialHomeomorph_apply {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    logCoordPartialHomeomorph hn x = logCoord hn x :=
  rfl

@[simp]
theorem logCoordPartialHomeomorph_symm_apply {n : ℕ} (hn : 0 < n)
    (q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    (logCoordPartialHomeomorph hn).symm q = expFromLogCoords q :=
  rfl

@[simp]
theorem logCoordPartialHomeomorph_source {n : ℕ} (hn : 0 < n) :
    (logCoordPartialHomeomorph hn).source = posOrthant n :=
  rfl

@[simp]
theorem logCoordPartialHomeomorph_target {n : ℕ} (hn : 0 < n) :
    (logCoordPartialHomeomorph hn).target = Set.univ :=
  rfl

/-- The logarithmic coordinate domain `Ω = logCoord hn '' U`. -/
def logCoordDomain {n : ℕ} (hn : 0 < n) (U : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
  logCoord hn '' U

/-- Unfolding identity for `Papers.arxiv_2609_27646.logCoordDomain`. -/
theorem logCoordDomain_def {n : ℕ} (hn : 0 < n) (U : Set (EuclideanSpace ℝ (Fin n))) :
    logCoordDomain hn U = logCoord hn '' U :=
  rfl

/-- For `U ⊆ posOrthant n`, `q ∈ logCoordDomain hn U` if and only if
`expFromLogCoords q ∈ U`. -/
@[simp]
theorem mem_logCoordDomain_iff {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ⊆ posOrthant n) {q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ} :
    q ∈ logCoordDomain hn U ↔ expFromLogCoords q ∈ U := by
  constructor
  · rintro ⟨x, hxU, rfl⟩
    rwa [expFromLogCoords_logCoord hn (hU hxU)]
  · intro hq
    exact ⟨expFromLogCoords q, hq, logCoord_expFromLogCoords hn q⟩

/-- For `U ⊆ posOrthant n`, `logCoordDomain hn U` equals the preimage `expFromLogCoords ⁻¹' U`. -/
theorem logCoordDomain_eq_preimage {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ⊆ posOrthant n) :
    logCoordDomain hn U = expFromLogCoords ⁻¹' U := by
  ext q
  exact mem_logCoordDomain_iff hn hU

/-- If `U ⊆ posOrthant n` is open, then `logCoordDomain hn U` is open. -/
theorem isOpen_logCoordDomain {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_sub : U ⊆ posOrthant n) :
    IsOpen (logCoordDomain hn U) := by
  rw [logCoordDomain_def]
  exact (logCoordPartialHomeomorph hn).isOpen_image_of_subset_source hU_open hU_sub

/-- If `U ⊆ posOrthant n` is preconnected, then `logCoordDomain hn U` is preconnected. -/
theorem isPreconnected_logCoordDomain {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conn : IsPreconnected U) (hU_sub : U ⊆ posOrthant n) :
    IsPreconnected (logCoordDomain hn U) :=
  hU_conn.image _ ((continuousOn_logCoord hn).mono hU_sub)

/-- `logCoordDomain hn U` is nonempty if and only if `U` is nonempty. -/
theorem logCoordDomain_nonempty_iff {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    (logCoordDomain hn U).Nonempty ↔ U.Nonempty :=
  Set.image_nonempty

/-- The logarithmic ratio domain `D = Prod.fst '' logCoordDomain hn U ⊆ ℝ^{n-1}`. -/
def logRatioDomain {n : ℕ} (hn : 0 < n) (U : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n - 1))) :=
  Prod.fst '' logCoordDomain hn U

/-- Unfolding identity for `Papers.arxiv_2609_27646.logRatioDomain`. -/
theorem logRatioDomain_def {n : ℕ} (hn : 0 < n) (U : Set (EuclideanSpace ℝ (Fin n))) :
    logRatioDomain hn U = Prod.fst '' logCoordDomain hn U :=
  rfl

/-- `logRatioDomain hn U` coincides with `logRatioCoord hn '' U`. -/
theorem logRatioDomain_eq_image {n : ℕ} (hn : 0 < n) (U : Set (EuclideanSpace ℝ (Fin n))) :
    logRatioDomain hn U = logRatioCoord hn '' U := by
  rw [logRatioDomain_def, logCoordDomain_def, Set.image_image]
  rfl

/-- Membership characterization: for `U ⊆ posOrthant n`, `u ∈ logRatioDomain hn U` if and only
if there exists `v : ℝ` such that `expFromLogCoords (u, v) ∈ U`. -/
@[simp]
theorem mem_logRatioDomain_iff {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ⊆ posOrthant n) {u : EuclideanSpace ℝ (Fin (n - 1))} :
    u ∈ logRatioDomain hn U ↔ ∃ v : ℝ, expFromLogCoords (u, v) ∈ U := by
  rw [logRatioDomain_def]
  constructor
  · rintro ⟨⟨u', v⟩, hmem, rfl⟩
    exact ⟨v, (mem_logCoordDomain_iff hn hU).mp hmem⟩
  · rintro ⟨v, hv⟩
    exact ⟨(u, v), (mem_logCoordDomain_iff hn hU).mpr hv, rfl⟩

/-- Every point `x ∈ U` projects via `logRatioCoord hn` into `logRatioDomain hn U`. -/
theorem logRatioCoord_mem_logRatioDomain {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    logRatioCoord hn x ∈ logRatioDomain hn U := by
  rw [logRatioDomain_eq_image]
  exact Set.mem_image_of_mem _ hx

/-- If `U ⊆ posOrthant n` is open, then `logRatioDomain hn U` is open in `ℝ^{n-1}`. -/
theorem isOpen_logRatioDomain {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_sub : U ⊆ posOrthant n) :
    IsOpen (logRatioDomain hn U) := by
  rw [logRatioDomain_def]
  exact isOpenMap_fst _ (isOpen_logCoordDomain hn hU_open hU_sub)

/-- If `U ⊆ posOrthant n` is preconnected, then `logRatioDomain hn U` is preconnected. -/
theorem isPreconnected_logRatioDomain {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conn : IsPreconnected U) (hU_sub : U ⊆ posOrthant n) :
    IsPreconnected (logRatioDomain hn U) := by
  rw [logRatioDomain_def]
  exact (isPreconnected_logCoordDomain hn hU_conn hU_sub).image _ continuous_fst.continuousOn

/-- `logRatioDomain hn U` is nonempty if and only if `U` is nonempty. -/
theorem logRatioDomain_nonempty_iff {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    (logRatioDomain hn U).Nonempty ↔ U.Nonempty := by
  rw [logRatioDomain_eq_image]
  exact Set.image_nonempty

end Coordinates

end

end Papers.arxiv_2609_27646
