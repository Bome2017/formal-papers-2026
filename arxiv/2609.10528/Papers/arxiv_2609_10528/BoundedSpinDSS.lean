module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Hsuan Ho, "The Ding--Song--Sun
   inequality via a maximum principle", arXiv:2609.10528, https://arxiv.org/abs/2609.10528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10528.Interpolation
public import Papers.arxiv_2609_10528.OneSite
public import Papers.arxiv_2609_10528.TruncationFKG

/-!
# Edge-Restoration Interpolation and Double Induction for Bounded-Support Models

This module formalizes Section 3.3 (*Completion of the proof of Theorem 1.3*, lines 431--525) of
Fu-Hsuan Ho, *The Ding--Song--Sun inequality via a maximum principle* (`arXiv:2609.10528`),
establishing the Ding--Song--Sun midpoint inequality `\eqref{eq:midpoint}` for all finite
ferromagnetic graphs with single-site measures in the Ellis--Monroe--Newman class supported in
`[-M, M]`:

1. **Base cases of the lexicographic induction on `(n, p) = (|V|, |V_+|)` (lines 439--440)**:
   - `dss_midpoint_eq_zero_of_card_posCoordFinset_eq_zero` (`p = 0`, line 439): when `|V_+| = 0`
     and `h ≥ 0`, `h = 0` and `2 m_o(h) - m_o(h + g) - m_o(h - g) = 0` by global spin-flip
     symmetry.
   - `magnetization_eq_oneSiteMagnetization_of_subsingleton` and
     `dss_midpoint_nonneg_of_card_le_one` (`n = 1`, line 440): reduction of the 1-vertex Gibbs
     magnetization to `oneSiteMagnetization` and application of Lemma 2.1 (`\label{lem:one-site}`).
2. **Edge-deletion coupling matrix and rank-one edge-restoration weights (lines 447--472)**:
   - `deletedCoordIncrement h v`: `k = h - h_v e_v` with `p - 1` positive coordinates.
   - `edgeRestoreWeight J v ε`: `w_v = ε^{-1/2}` and `w_u = ε^{1/2} J_{v u}` for `u ≠ v`.
   - `deletedVertexCoupling J v`: coupling matrix `K` obtained by deleting all edges incident to
     `v`.
   - Time-`t` coupling identities `interpCoupling_deletedVertexCoupling_incident` and
     `interpCoupling_deletedVertexCoupling_other` (lines 465--468).
3. **Parabolic boundary conditions at `t = 0` and `q = 0` (lines 473--498)**:
   - `interpMagnetization_deletedVertexCoupling_zero_self` and
     `interpMagnetization_deletedVertexCoupling_zero_of_ne`: exact decoupling of vertex `v` from
     `{u : V // u ≠ v}` at `t = 0`.
   - `magnetizationDeficit_init_nonneg` (`D_o(0, q, r) ≥ 0`, line 479) and
     `magnetizationDeficit_bdry_nonneg` (`D_o(t, 0, r) ≥ 0`, line 488).
4. **Recovery of the target model as `\varepsilon \downarrow 0` and double induction
   (lines 500--525)**:
   - `deletedCoordIncrement_add_sqrt_smul_edgeRestoreWeight` (lines 507--508) and
     `tendsto_magnetizationDeficit_edgeRestore` (lines 519--520).
   - `dss_midpoint_nonneg_of_boundedSupport`: Theorem 1.3 (`\eqref{eq:midpoint}`) for all
     bounded-support Ellis--Monroe--Newman models by double induction on `(|V|, |V_+|)`.
-/

public section

namespace Papers.arxiv_2609_10528

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Base Cases of the Lexicographic Induction (`p = 0` and `n = 1`) -/

/-- If `h ≥ 0` has zero strictly positive coordinates (`|V_+| = 0`), then `h = 0`
(Section 3.3, line 439). -/
theorem eq_zero_of_card_posCoordFinset_eq_zero {V : Type*} [Fintype V]
    {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v) (hp : (posCoordFinset h).card = 0) :
    h = 0 := by
  ext v
  have hnot : v ∉ posCoordFinset h := by
    rw [Finset.card_eq_zero.mp hp]
    exact Finset.notMem_empty v
  rw [mem_posCoordFinset_iff] at hnot
  exact le_antisymm (not_lt.mp hnot) (hh v)

/-- Base case `p = 0` of Section 3.3 (line 439): when `h ≥ 0` and `|V_+| = 0`, the midpoint
expression `2 m_o(h) - m_o(h + g) - m_o(h - g)` vanishes identically by spin-flip symmetry. -/
theorem dss_midpoint_eq_zero_of_card_posCoordFinset_eq_zero {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (o : V) (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v)
    (hp : (posCoordFinset h).card = 0) :
    2 * magnetization J ν o h - magnetization J ν o (h + g) - magnetization J ν o (h - g) = 0 := by
  have hh0 : h = 0 := eq_zero_of_card_posCoordFinset_eq_zero hh hp
  subst hh0
  rw [zero_add, zero_sub, magnetization_zero J hν o, magnetization_neg J hν o g]
  ring

/-- On a 1-vertex graph (`[Subsingleton V]`), the multi-site Gibbs magnetization `magnetization`
coincides with the one-site magnetization `oneSiteMagnetization (ν o) (f o)`
(Section 3.3, line 440). -/
theorem magnetization_eq_oneSiteMagnetization_of_subsingleton {V : Type*} [Fintype V]
    [Subsingleton V] {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v)) (o : V) (f : V → ℝ) :
    magnetization J ν o f = oneSiteMagnetization (ν o) (f o) := by
  let _ : Unique V := uniqueOfSubsingleton o
  have hdef : (default : V) = o := rfl
  have hmp : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : V ↦ ℝ)) (Measure.pi ν) (ν o) := by
    simpa [hdef] using measurePreserving_piUnique ν
  have hemb : MeasurableEmbedding (MeasurableEquiv.piUnique (fun _ : V ↦ ℝ)) :=
    (MeasurableEquiv.piUnique (fun _ : V ↦ ℝ)).measurableEmbedding
  have hJoo : J o o = 0 := (isFerromagneticCoupling_iff.mp hJ).2.2 o
  have huniv : (Finset.univ : Finset V) = {o} := by
    ext v; simp [Subsingleton.elim v o, hdef]
  have hexp : ∀ x : V → ℝ, gibbsWeight J f x = Real.exp (f o * x o) := fun x ↦ by
    rw [gibbsWeight_def, gibbsExponent_def, huniv]
    simp [hJoo]
  have hZ_eq : gibbsPartition J ν f = oneSitePartition (ν o) (f o) := by
    rw [gibbsPartition_def, oneSitePartition_def,
      ← hmp.integral_comp hemb (fun y : ℝ ↦ Real.exp (f o * y))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact hexp x
  have hZ_pos : 0 < oneSitePartition (ν o) (f o) := (hν o).oneSitePartition_pos (f o)
  have hZ_nn : 0 ≤ gibbsPartition J ν f := by rw [hZ_eq]; exact hZ_pos.le
  rw [magnetization_def, integral_gibbsMeasure J ν hZ_nn, hZ_eq,
    (hν o).oneSiteMagnetization_eq (f o)]
  congr 1
  rw [← hmp.integral_comp hemb (fun y : ℝ ↦ y * Real.exp (f o * y))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hexp x]
  rfl

/-- Base case `n ≤ 1` of Section 3.3 (line 440): when `Fintype.card V ≤ 1`, the Ding--Song--Sun
midpoint inequality holds by Lemma 2.1 (`\label{lem:one-site}`). -/
theorem dss_midpoint_nonneg_of_card_le_one {V : Type*} [Fintype V]
    (hcard : Fintype.card V ≤ 1) {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (o : V) (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v) :
    0 ≤ 2 * magnetization J ν o h - magnetization J ν o (h + g) - magnetization J ν o (h - g) := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
  rw [magnetization_eq_oneSiteMagnetization_of_subsingleton hJ hν o h,
    magnetization_eq_oneSiteMagnetization_of_subsingleton hJ hν o (h + g),
    magnetization_eq_oneSiteMagnetization_of_subsingleton hJ hν o (h - g)]
  have hadd : (h + g) o = g o + h o := add_comm (h o) (g o)
  have hsub : (h - g) o = -(g o - h o) := by simp only [Pi.sub_apply]; ring
  rw [hadd, hsub, (hν o).oneSiteMagnetization_neg (g o - h o)]
  have h1 := (hν o).oneSiteMagnetization_add_sub_le_two_mul (hh o) (g o)
  linarith

/-! ### 2. Edge-Deletion Coupling Matrix and Rank-One Perturbation Weights (Section 3.3) -/

/-- Field increment `k = h - h_v e_v` obtained by zeroing out the `v`-th coordinate of `h`
(Section 3.3, line 450). -/
def deletedCoordIncrement {V : Type*} [DecidableEq V] (h : V → ℝ) (v : V) : V → ℝ :=
  h - h v • Pi.single v 1

/-- Definitional expansion of `deletedCoordIncrement`. -/
theorem deletedCoordIncrement_def {V : Type*} [DecidableEq V] (h : V → ℝ) (v : V) :
    deletedCoordIncrement h v = h - h v • Pi.single v 1 := by rfl

@[simp]
theorem deletedCoordIncrement_apply {V : Type*} [DecidableEq V] (h : V → ℝ) (v u : V) :
    deletedCoordIncrement h v u = if u = v then 0 else h u := by
  rw [deletedCoordIncrement_def]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

theorem deletedCoordIncrement_self {V : Type*} [DecidableEq V] (h : V → ℝ) (v : V) :
    deletedCoordIncrement h v v = 0 := by
  simp

theorem deletedCoordIncrement_of_ne {V : Type*} [DecidableEq V] (h : V → ℝ) {v u : V}
    (huv : u ≠ v) :
    deletedCoordIncrement h v u = h u := by
  simp [huv]

theorem deletedCoordIncrement_nonneg {V : Type*} [DecidableEq V] {h : V → ℝ}
    (hh : ∀ u : V, 0 ≤ h u) (v u : V) :
    0 ≤ deletedCoordIncrement h v u := by
  rw [deletedCoordIncrement_apply]
  split_ifs
  · exact le_rfl
  · exact hh u

theorem posCoordFinset_deletedCoordIncrement {V : Type*} [Fintype V] [DecidableEq V]
    (h : V → ℝ) (v : V) :
    posCoordFinset (deletedCoordIncrement h v) = (posCoordFinset h).erase v := by
  ext u
  rw [Finset.mem_erase, mem_posCoordFinset_iff, mem_posCoordFinset_iff,
    deletedCoordIncrement_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- If `v ∈ posCoordFinset h`, then `deletedCoordIncrement h v` has `(posCoordFinset h).card - 1`
strictly positive coordinates (Section 3.3, line 452). -/
theorem card_posCoordFinset_deletedCoordIncrement {V : Type*} [Fintype V] [DecidableEq V]
    {h : V → ℝ} {v : V} (hv : v ∈ posCoordFinset h) :
    (posCoordFinset (deletedCoordIncrement h v)).card + 1 = (posCoordFinset h).card := by
  rw [posCoordFinset_deletedCoordIncrement, Finset.card_erase_add_one hv]

/-- Rank-one edge-restoration weight vector `w` from Section 3.3 (lines 454--455):
`w_v = \varepsilon^{-1/2}` and `w_u = \varepsilon^{1/2} J_{v u}` for `u ≠ v`. -/
noncomputable def edgeRestoreWeight {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (ε : ℝ) (u : V) : ℝ :=
  if u = v then (Real.sqrt ε)⁻¹ else Real.sqrt ε * J v u

/-- Definitional expansion of `edgeRestoreWeight`. -/
theorem edgeRestoreWeight_def {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (ε : ℝ) (u : V) :
    edgeRestoreWeight J v ε u = if u = v then (Real.sqrt ε)⁻¹ else Real.sqrt ε * J v u := by rfl

@[simp]
theorem edgeRestoreWeight_apply {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (ε : ℝ) (u : V) :
    edgeRestoreWeight J v ε u = if u = v then (Real.sqrt ε)⁻¹ else Real.sqrt ε * J v u := by rfl

theorem edgeRestoreWeight_self {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (ε : ℝ) :
    edgeRestoreWeight J v ε v = (Real.sqrt ε)⁻¹ := by
  simp

theorem edgeRestoreWeight_of_ne {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (ε : ℝ) {u : V} (huv : u ≠ v) :
    edgeRestoreWeight J v ε u = Real.sqrt ε * J v u := by
  simp [huv]

theorem edgeRestoreWeight_nonneg {V : Type*} [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (v : V) (ε : ℝ) (u : V) :
    0 ≤ edgeRestoreWeight J v ε u := by
  rw [edgeRestoreWeight_apply]
  split_ifs
  · exact inv_nonneg.mpr (Real.sqrt_nonneg ε)
  · exact mul_nonneg (Real.sqrt_nonneg ε) (hJ.nonneg v u)

/-- Coupling matrix `K` obtained from `J` by deleting all edges incident to vertex `v`
(Section 3.3, lines 457--461): `K_{u v} = K_{v u} = 0` and `K_{u \ell} = J_{u \ell}` for
`u, \ell ≠ v`. -/
def deletedVertexCoupling {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) : Matrix V V ℝ :=
  Matrix.of fun u ℓ ↦ if u = v ∨ ℓ = v then 0 else J u ℓ

/-- Definitional expansion of `deletedVertexCoupling`. -/
theorem deletedVertexCoupling_def {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) :
    deletedVertexCoupling J v = Matrix.of fun u ℓ ↦ if u = v ∨ ℓ = v then 0 else J u ℓ := by rfl

@[simp]
theorem deletedVertexCoupling_apply {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v u ℓ : V) :
    deletedVertexCoupling J v u ℓ = if u = v ∨ ℓ = v then 0 else J u ℓ := by rfl

/-- If `J` is a ferromagnetic coupling matrix, then `deletedVertexCoupling J v` is also a
ferromagnetic coupling matrix (Section 3.3, lines 457--461). -/
theorem isFerromagneticCoupling_deletedVertexCoupling {V : Type*} [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (v : V) :
    IsFerromagneticCoupling (deletedVertexCoupling J v) := by
  rw [isFerromagneticCoupling_iff]
  refine ⟨?_, ?_, fun u ↦ by simp [(isFerromagneticCoupling_iff.mp hJ).2.2 u]⟩
  · ext u ℓ
    simp only [Matrix.transpose_apply, deletedVertexCoupling_apply]
    by_cases h : u = v ∨ ℓ = v
    · have h' : ℓ = v ∨ u = v := h.symm
      simp [h, h']
    · have h' : ¬(ℓ = v ∨ u = v) := fun h'' ↦ h h''.symm
      simp [h, h', hJ.symm_apply ℓ u]
  · rw [ProbabilityTheory.isFerromagnetic_iff]
    intro u ℓ _
    rw [deletedVertexCoupling_apply]
    split_ifs
    · exact le_rfl
    · exact hJ.nonneg u ℓ

/-- Time-`t` interpolated coupling incident to `v` (Section 3.3, line 466):
`J_{v u}(t) = t J_{v u}` for `u ≠ v` and `ε > 0`. -/
theorem interpCoupling_deletedVertexCoupling_incident {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {u : V} (huv : u ≠ v) :
    interpCoupling (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) t v u = t * J v u := by
  have hvu : v ≠ u := huv.symm
  have hsqrt : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  simp only [interpCoupling_apply, hvu, ↓reduceIte, deletedVertexCoupling_apply, true_or,
    edgeRestoreWeight_apply, huv, zero_add]
  calc
    t * (Real.sqrt ε)⁻¹ * (Real.sqrt ε * J v u) =
        t * ((Real.sqrt ε)⁻¹ * Real.sqrt ε) * J v u := by ring
    _ = t * J v u := by rw [inv_mul_cancel₀ hsqrt, mul_one]

/-- Time-`t` interpolated coupling between vertices `u, \ell ≠ v` with `u ≠ \ell`
(Section 3.3, lines 467--468):
`J_{u \ell}(t) = J_{u \ell} + t \varepsilon J_{v u} J_{v \ell}`. -/
theorem interpCoupling_deletedVertexCoupling_other {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    {u ℓ : V} (huv : u ≠ v) (hℓv : ℓ ≠ v) (huℓ : u ≠ ℓ) :
    interpCoupling (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) t u ℓ =
      J u ℓ + t * ε * J v u * J v ℓ := by
  simp only [interpCoupling_apply, huℓ, ↓reduceIte, deletedVertexCoupling_apply, huv, hℓv,
    or_self, edgeRestoreWeight_apply]
  calc
    J u ℓ + t * (Real.sqrt ε * J v u) * (Real.sqrt ε * J v ℓ) =
        J u ℓ + t * (Real.sqrt ε * Real.sqrt ε) * J v u * J v ℓ := by ring
    _ = J u ℓ + t * ε * J v u * J v ℓ := by rw [Real.mul_self_sqrt hε]

/-! ### 3. Initial-Time (`t = 0`) Vertex Decoupling and Boundary Conditions -/

/-- The restriction `J.submatrix Subtype.val Subtype.val` of a ferromagnetic coupling matrix `J`
to `{u : V // u ≠ v}` is a ferromagnetic coupling matrix. -/
theorem isFerromagneticCoupling_submatrix_ne {V : Type*} {J : Matrix V V ℝ}
    (hJ : IsFerromagneticCoupling J) (v : V) :
    IsFerromagneticCoupling (J.submatrix (Subtype.val : {u : V // u ≠ v} → V) Subtype.val) := by
  rw [isFerromagneticCoupling_iff]
  refine ⟨?_, ?_, fun u ↦ (isFerromagneticCoupling_iff.mp hJ).2.2 u.1⟩
  · ext u ℓ
    simpa [Matrix.submatrix_apply] using hJ.symm_apply ℓ.1 u.1
  · rw [ProbabilityTheory.isFerromagnetic_iff]
    intro u ℓ _
    exact hJ.nonneg u.1 ℓ.1

private def measurableEquivPiSplitAt {V : Type*} [DecidableEq V] (v : V) :
    (V → ℝ) ≃ᵐ ℝ × ({u : V // u ≠ v} → ℝ) :=
  let _ : Unique {u : V // u = v} := ⟨⟨⟨v, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (· = v)).trans
    ((MeasurableEquiv.piUnique (fun _ : {u : V // u = v} ↦ ℝ)).prodCongr
      (MeasurableEquiv.refl ({u : V // u ≠ v} → ℝ)))

private theorem measurableEquivPiSplitAt_apply {V : Type*} [DecidableEq V]
    (v : V) (x : V → ℝ) :
    measurableEquivPiSplitAt v x = (x v, fun u : {u : V // u ≠ v} ↦ x u) := by
  rfl

private theorem measurableEquivPiSplitAt_symm_self {V : Type*} [DecidableEq V]
    (v : V) (p : ℝ × ({u : V // u ≠ v} → ℝ)) :
    (measurableEquivPiSplitAt v).symm p v = p.1 := by
  have h := congr_arg Prod.fst
    (measurableEquivPiSplitAt_apply v ((measurableEquivPiSplitAt v).symm p))
  simpa using h.symm

private theorem measurableEquivPiSplitAt_symm_of_ne {V : Type*} [DecidableEq V]
    (v : V) (p : ℝ × ({u : V // u ≠ v} → ℝ)) (u : {u : V // u ≠ v}) :
    (measurableEquivPiSplitAt v).symm p u = p.2 u := by
  have h := congr_fun
    (congr_arg Prod.snd (measurableEquivPiSplitAt_apply v ((measurableEquivPiSplitAt v).symm p))) u
  simpa using h.symm

private theorem measurePreserving_measurableEquivPiSplitAt {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → Measure ℝ) [∀ u, SigmaFinite (μ u)] (v : V) :
    MeasurePreserving (measurableEquivPiSplitAt v) (Measure.pi μ)
      ((μ v).prod (Measure.pi fun u : {u : V // u ≠ v} ↦ μ u)) := by
  let _ : Unique {u : V // u = v} := ⟨⟨⟨v, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
  let _ : Fintype {u : V // u = v} := Subtype.fintype _
  dsimp [measurableEquivPiSplitAt]
  exact ((measurePreserving_piUnique (fun u : {u : V // u = v} ↦ μ u)).prod
    (MeasurePreserving.id (Measure.pi fun u : {u : V // u ≠ v} ↦ μ u))).comp
    (measurePreserving_piEquivPiSubtypeProd μ (· = v))

private theorem integral_pi_split_mul {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → Measure ℝ) [∀ u, SigmaFinite (μ u)] (v : V)
    (A : ℝ → ℝ) (B : ({u : V // u ≠ v} → ℝ) → ℝ) :
    (∫ x : V → ℝ, A (x v) * B (fun u : {u : V // u ≠ v} ↦ x u) ∂Measure.pi μ) =
      (∫ y : ℝ, A y ∂μ v) *
        (∫ z : {u : V // u ≠ v} → ℝ, B z ∂Measure.pi fun u : {u : V // u ≠ v} ↦ μ u) := by
  have hmp := (measurePreserving_measurableEquivPiSplitAt μ v).symm
  have hemb := (measurableEquivPiSplitAt v).symm.measurableEmbedding
  rw [← hmp.integral_comp hemb (fun x : V → ℝ ↦ A (x v) * B (fun u : {u : V // u ≠ v} ↦ x u))]
  have hcongr :
      (fun p : ℝ × ({u : V // u ≠ v} → ℝ) ↦
        A ((measurableEquivPiSplitAt v).symm p v) *
          B (fun u : {u : V // u ≠ v} ↦ (measurableEquivPiSplitAt v).symm p u)) =
      fun p : ℝ × ({u : V // u ≠ v} → ℝ) ↦ A p.1 * B p.2 := by
    ext p
    rw [measurableEquivPiSplitAt_symm_self]
    congr 2
    ext u
    exact measurableEquivPiSplitAt_symm_of_ne v p u
  rw [hcongr, integral_prod_mul]

private theorem sum_eq_add_sum_subtype_ne {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (α : V → ℝ) :
    (∑ u : V, α u) = α v + ∑ u : {u : V // u ≠ v}, α u := by
  rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ v)]
  congr 1
  exact Finset.sum_subtype (p := fun u ↦ u ≠ v) (Finset.univ.erase v)
    (fun u ↦ by simp [Finset.mem_erase]) α

private theorem gibbsExponent_deletedVertexCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (f x : V → ℝ) :
    gibbsExponent (deletedVertexCoupling J v) f x =
      f v * x v +
        gibbsExponent (J.submatrix (Subtype.val : {u : V // u ≠ v} → V) Subtype.val)
          (fun u : {u : V // u ≠ v} ↦ f u) (fun u : {u : V // u ≠ v} ↦ x u) := by
  rw [gibbsExponent_def, gibbsExponent_def]
  have hlin : (∑ u : V, f u * x u) =
      f v * x v + ∑ u : {u : V // u ≠ v}, f u * x u :=
    sum_eq_add_sum_subtype_ne v (fun u ↦ f u * x u)
  have hquad :
      (∑ u : V, ∑ ℓ : V, deletedVertexCoupling J v u ℓ * x u * x ℓ) =
        ∑ u : {u : V // u ≠ v}, ∑ ℓ : {u : V // u ≠ v}, J u ℓ * x u * x ℓ := by
    rw [sum_eq_add_sum_subtype_ne v]
    have hv0 : (∑ ℓ : V, deletedVertexCoupling J v v ℓ * x v * x ℓ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ by simp
    rw [hv0, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sum_eq_add_sum_subtype_ne v]
    have hℓ0 : deletedVertexCoupling J v u v * x u * x v = 0 := by simp
    rw [hℓ0, zero_add]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [u.2, ℓ.2]
  rw [hlin, hquad]
  simp only [Matrix.submatrix_apply]
  ring

private theorem gibbsWeight_deletedVertexCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (f x : V → ℝ) :
    gibbsWeight (deletedVertexCoupling J v) f x =
      Real.exp (f v * x v) *
        gibbsWeight (J.submatrix (Subtype.val : {u : V // u ≠ v} → V) Subtype.val)
          (fun u : {u : V // u ≠ v} ↦ f u) (fun u : {u : V // u ≠ v} ↦ x u) := by
  rw [gibbsWeight_def, gibbsWeight_def, gibbsExponent_deletedVertexCoupling, Real.exp_add]

private theorem gibbsPartition_deletedVertexCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (μ : V → Measure ℝ) [∀ u, SigmaFinite (μ u)] (f : V → ℝ) :
    gibbsPartition (deletedVertexCoupling J v) μ f =
      oneSitePartition (μ v) (f v) *
        gibbsPartition (J.submatrix (Subtype.val : {u : V // u ≠ v} → V) Subtype.val)
          (fun u : {u : V // u ≠ v} ↦ μ u) (fun u : {u : V // u ≠ v} ↦ f u) := by
  rw [gibbsPartition_def, oneSitePartition_def, gibbsPartition_def]
  simp_rw [gibbsWeight_deletedVertexCoupling]
  exact integral_pi_split_mul μ v (fun y ↦ Real.exp (f v * y))
    (gibbsWeight (J.submatrix (Subtype.val : {u : V // u ≠ v} → V) Subtype.val)
      (fun u : {u : V // u ≠ v} ↦ f u))

private theorem interpCoupling_zero {V : Type*} [DecidableEq V]
    {K : Matrix V V ℝ} (hK : ∀ u : V, K u u = 0) (w : V → ℝ) :
    interpCoupling K w 0 = K := by
  ext u ℓ
  rw [interpCoupling_apply]
  split_ifs with h
  · subst h; exact (hK u).symm
  · ring

private theorem integrable_gibbsWeight_of_bounded {V : Type*} [Fintype V] {M : ℝ}
    {μ : V → Measure ℝ} (hμ : ∀ v : V, IsBoundedSupportMeasure M (μ v))
    (J : Matrix V V ℝ) (f : V → ℝ) :
    Integrable (gibbsWeight J f) (Measure.pi μ) := by
  have : ∀ v, IsProbabilityMeasure (μ v) := fun v ↦ (hμ v).isProbabilityMeasure
  have hK : IsCompact (Set.univ.pi fun _ : V ↦ Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn (f := gibbsWeight J f) (continuous_gibbsWeight J f).continuousOn
  have hmem : ∀ᵐ x ∂Measure.pi μ, x ∈ Set.univ.pi fun _ : V ↦ Set.Icc (-M) M := by
    rw [ae_iff]; exact pi_measure_Icc_compl_eq_zero hμ
  refine Integrable.of_bound (continuous_gibbsWeight J f).aestronglyMeasurable C ?_
  filter_upwards [hmem] with x hx using hC x hx

/-- At initial time `t = 0`, the interpolated magnetization at the isolated vertex `v` under
`deletedVertexCoupling J v` equals the one-site magnetization of the quadratically tilted
single-site measure `quadraticTiltMeasure (ν v) (w v ^ 2 / 2)` (Section 3.3, lines 473--477). -/
theorem interpMagnetization_deletedVertexCoupling_zero_self
    {V : Type*} [Fintype V] [DecidableEq V] {M : ℝ}
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (v : V) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ u : V, IsEMNSingleSiteMeasure (ν u))
    (hν_bd : ∀ u : V, IsBoundedSupportMeasure M (ν u)) (f : V → ℝ) :
    interpMagnetization (deletedVertexCoupling J v) w ν v 0 f =
      oneSiteMagnetization (quadraticTiltMeasure (ν v) (w v ^ 2 / 2)) (f v) := by
  have : ∀ u, IsProbabilityMeasure (ν u) := fun u ↦ (hν_bd u).isProbabilityMeasure
  let μ : V → Measure ℝ := fun u ↦ quadraticTiltMeasure (ν u) (w u ^ 2 / 2)
  have hμ_emn : ∀ u : V, IsEMNSingleSiteMeasure (μ u) :=
    fun u ↦ (hν u).quadraticTiltMeasure (by positivity)
  have hμ_bd : ∀ u : V, IsBoundedSupportMeasure M (μ u) :=
    fun u ↦ (hν_bd u).quadraticTiltMeasure (w u ^ 2 / 2)
  have : ∀ u : V, IsProbabilityMeasure (μ u) := fun u ↦ (hμ_bd u).isProbabilityMeasure
  have hK0 : ∀ u : V, deletedVertexCoupling J v u u = 0 :=
    (isFerromagneticCoupling_iff.mp (isFerromagneticCoupling_deletedVertexCoupling hJ v)).2.2
  rw [interpMagnetization_eq_magnetization hK0 w ν v 0 f
    (fun u ↦ (hν_bd u).quadraticTiltPartition_pos ((1 - 0) * w u ^ 2 / 2))]
  simp only [sub_zero, one_mul, interpCoupling_zero hK0]
  change magnetization (deletedVertexCoupling J v) μ v f = oneSiteMagnetization (μ v) (f v)
  let J' : Matrix {u : V // u ≠ v} {u : V // u ≠ v} ℝ := J.submatrix Subtype.val Subtype.val
  let μ' : {u : V // u ≠ v} → Measure ℝ := fun u ↦ μ u
  let f' : {u : V // u ≠ v} → ℝ := fun u ↦ f u
  have hZ₁_pos : 0 < oneSitePartition (μ v) (f v) := (hμ_emn v).oneSitePartition_pos (f v)
  have hZ₂_pos : 0 < gibbsPartition J' μ' f' :=
    gibbsPartition_pos J' μ'
      (integrable_gibbsWeight_of_bounded (fun u : {u : V // u ≠ v} ↦ hμ_bd u.1) J' f')
  have hZ_eq : gibbsPartition (deletedVertexCoupling J v) μ f =
      oneSitePartition (μ v) (f v) * gibbsPartition J' μ' f' :=
    gibbsPartition_deletedVertexCoupling J v μ f
  have hZ_nn : 0 ≤ gibbsPartition (deletedVertexCoupling J v) μ f := by
    rw [hZ_eq]; exact (mul_pos hZ₁_pos hZ₂_pos).le
  rw [magnetization_def, integral_gibbsMeasure (deletedVertexCoupling J v) μ hZ_nn, hZ_eq]
  have hnum :
      (∫ x : V → ℝ, x v * gibbsWeight (deletedVertexCoupling J v) f x ∂Measure.pi μ) =
        (∫ y : ℝ, y * Real.exp (f v * y) ∂μ v) * gibbsPartition J' μ' f' := by
    have hcongr :
        (fun x : V → ℝ ↦ x v * gibbsWeight (deletedVertexCoupling J v) f x) =
          fun x : V → ℝ ↦
            (x v * Real.exp (f v * x v)) *
              gibbsWeight J' f' (fun u : {u : V // u ≠ v} ↦ x u) := by
      ext x
      rw [gibbsWeight_deletedVertexCoupling, mul_assoc]
    rw [hcongr, integral_pi_split_mul μ v (fun y ↦ y * Real.exp (f v * y)) (gibbsWeight J' f'),
      ← gibbsPartition_def]
  rw [hnum, mul_div_mul_right _ _ hZ₂_pos.ne', ← (hμ_emn v).oneSiteMagnetization_eq (f v)]

/-- At initial time `t = 0`, the interpolated magnetization at any vertex `o ≠ v` under
`deletedVertexCoupling J v` equals the `(n - 1)`-vertex Gibbs magnetization on `{u : V // u ≠ v}`
with restricted coupling matrix `J.submatrix Subtype.val Subtype.val` and quadratically tilted
single-site measures (Section 3.3, lines 473--478). -/
theorem interpMagnetization_deletedVertexCoupling_zero_of_ne
    {V : Type*} [Fintype V] [DecidableEq V] {M : ℝ}
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (v : V) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ u : V, IsEMNSingleSiteMeasure (ν u))
    (hν_bd : ∀ u : V, IsBoundedSupportMeasure M (ν u))
    {o : V} (ho : o ≠ v) (f : V → ℝ) :
    interpMagnetization (deletedVertexCoupling J v) w ν o 0 f =
      magnetization (J.submatrix (Subtype.val : {u : V // u ≠ v} → V) Subtype.val)
        (fun u : {u : V // u ≠ v} ↦ quadraticTiltMeasure (ν u) (w u ^ 2 / 2))
        ⟨o, ho⟩ (fun u : {u : V // u ≠ v} ↦ f u) := by
  have : ∀ u, IsProbabilityMeasure (ν u) := fun u ↦ (hν_bd u).isProbabilityMeasure
  let μ : V → Measure ℝ := fun u ↦ quadraticTiltMeasure (ν u) (w u ^ 2 / 2)
  have hμ_emn : ∀ u : V, IsEMNSingleSiteMeasure (μ u) :=
    fun u ↦ (hν u).quadraticTiltMeasure (by positivity)
  have hμ_bd : ∀ u : V, IsBoundedSupportMeasure M (μ u) :=
    fun u ↦ (hν_bd u).quadraticTiltMeasure (w u ^ 2 / 2)
  have : ∀ u : V, IsProbabilityMeasure (μ u) := fun u ↦ (hμ_bd u).isProbabilityMeasure
  have hK0 : ∀ u : V, deletedVertexCoupling J v u u = 0 :=
    (isFerromagneticCoupling_iff.mp (isFerromagneticCoupling_deletedVertexCoupling hJ v)).2.2
  rw [interpMagnetization_eq_magnetization hK0 w ν o 0 f
    (fun u ↦ (hν_bd u).quadraticTiltPartition_pos ((1 - 0) * w u ^ 2 / 2))]
  simp only [sub_zero, one_mul, interpCoupling_zero hK0]
  let J' : Matrix {u : V // u ≠ v} {u : V // u ≠ v} ℝ := J.submatrix Subtype.val Subtype.val
  let μ' : {u : V // u ≠ v} → Measure ℝ := fun u ↦ μ u
  let f' : {u : V // u ≠ v} → ℝ := fun u ↦ f u
  change magnetization (deletedVertexCoupling J v) μ o f = magnetization J' μ' ⟨o, ho⟩ f'
  have hZ₁_pos : 0 < oneSitePartition (μ v) (f v) := (hμ_emn v).oneSitePartition_pos (f v)
  have hZ₂_pos : 0 < gibbsPartition J' μ' f' :=
    gibbsPartition_pos J' μ'
      (integrable_gibbsWeight_of_bounded (fun u : {u : V // u ≠ v} ↦ hμ_bd u.1) J' f')
  have hZ_eq : gibbsPartition (deletedVertexCoupling J v) μ f =
      oneSitePartition (μ v) (f v) * gibbsPartition J' μ' f' :=
    gibbsPartition_deletedVertexCoupling J v μ f
  have hZ_nn : 0 ≤ gibbsPartition (deletedVertexCoupling J v) μ f := by
    rw [hZ_eq]; exact (mul_pos hZ₁_pos hZ₂_pos).le
  rw [magnetization_def, integral_gibbsMeasure (deletedVertexCoupling J v) μ hZ_nn, hZ_eq,
    magnetization_def, integral_gibbsMeasure J' μ' hZ₂_pos.le]
  have hnum :
      (∫ x : V → ℝ, x o * gibbsWeight (deletedVertexCoupling J v) f x ∂Measure.pi μ) =
        oneSitePartition (μ v) (f v) *
          (∫ z : {u : V // u ≠ v} → ℝ, z ⟨o, ho⟩ * gibbsWeight J' f' z ∂Measure.pi μ') := by
    have hcongr :
        (fun x : V → ℝ ↦ x o * gibbsWeight (deletedVertexCoupling J v) f x) =
          fun x : V → ℝ ↦
            Real.exp (f v * x v) *
              ((fun u : {u : V // u ≠ v} ↦ x u) ⟨o, ho⟩ *
                gibbsWeight J' f' (fun u : {u : V // u ≠ v} ↦ x u)) := by
      ext x
      rw [gibbsWeight_deletedVertexCoupling]
      ring
    rw [hcongr,
      integral_pi_split_mul μ v (fun y ↦ Real.exp (f v * y))
        (fun z ↦ z ⟨o, ho⟩ * gibbsWeight J' f' z),
      ← oneSitePartition_def]
  rw [hnum, mul_div_mul_left _ _ hZ₁_pos.ne']

/-- Initial-time parabolic boundary condition `D_o(0, q, r) ≥ 0` (Section 3.3, lines 473--480):
at `t = 0`, nonnegativity of `magnetizationDeficit` follows from Lemma 2.1 when `o = v` and from the
`(n - 1)`-vertex induction hypothesis on `{u : V // u ≠ v}` when `o ≠ v`. -/
theorem magnetizationDeficit_init_nonneg {V : Type*} [Fintype V] [DecidableEq V] {M : ℝ}
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (v : V)
    {w : V → ℝ} (hw : ∀ u : V, 0 ≤ w u) {ν : V → Measure ℝ}
    (hν : ∀ u : V, IsEMNSingleSiteMeasure (ν u))
    (hν_bd : ∀ u : V, IsBoundedSupportMeasure M (ν u))
    {k : V → ℝ} (hk : ∀ u : V, 0 ≤ k u) (g : V → ℝ)
    (h_ind_sub :
      ∀ (J' : Matrix {u : V // u ≠ v} {u : V // u ≠ v} ℝ),
        IsFerromagneticCoupling J' →
        ∀ (μ' : {u : V // u ≠ v} → Measure ℝ),
          (∀ u, IsEMNSingleSiteMeasure (μ' u)) →
          (∀ u, IsBoundedSupportMeasure M (μ' u)) →
          ∀ (o' : {u : V // u ≠ v}) (g' h' : {u : V // u ≠ v} → ℝ),
            (∀ u, 0 ≤ h' u) →
            0 ≤ 2 * magnetization J' μ' o' h' -
              magnetization J' μ' o' (h' + g') - magnetization J' μ' o' (h' - g'))
    (o : V) {q : ℝ} (hq : 0 ≤ q) (r : ℝ) :
    0 ≤ magnetizationDeficit (deletedVertexCoupling J v) w ν k g o 0 q r := by
  rw [magnetizationDeficit_def]
  by_cases ho : o = v
  · subst ho
    rw [interpMagnetization_deletedVertexCoupling_zero_self hJ o w hν hν_bd (k + q • w),
      interpMagnetization_deletedVertexCoupling_zero_self hJ o w hν hν_bd
        (k + (q + r) • w + g),
      interpMagnetization_deletedVertexCoupling_zero_self hJ o w hν hν_bd
        (k + (q - r) • w - g)]
    have hμv : IsEMNSingleSiteMeasure (quadraticTiltMeasure (ν o) (w o ^ 2 / 2)) :=
      (hν o).quadraticTiltMeasure (by positivity)
    let h₀ : ℝ := (k + q • w) o
    let g₀ : ℝ := (r • w + g) o
    have hh₀ : 0 ≤ h₀ := add_nonneg (hk o) (mul_nonneg hq (hw o))
    have hplus : (k + (q + r) • w + g) o = g₀ + h₀ := by
      dsimp [h₀, g₀]; simp [add_mul]; ring
    have hminus : (k + (q - r) • w - g) o = -(g₀ - h₀) := by
      dsimp [h₀, g₀]; simp [sub_mul]; ring
    change 0 ≤ 2 * oneSiteMagnetization (quadraticTiltMeasure (ν o) (w o ^ 2 / 2)) h₀ -
      oneSiteMagnetization (quadraticTiltMeasure (ν o) (w o ^ 2 / 2))
        ((k + (q + r) • w + g) o) -
      oneSiteMagnetization (quadraticTiltMeasure (ν o) (w o ^ 2 / 2))
        ((k + (q - r) • w - g) o)
    rw [hplus, hminus, hμv.oneSiteMagnetization_neg (g₀ - h₀)]
    have h1 := hμv.oneSiteMagnetization_add_sub_le_two_mul hh₀ g₀
    linarith
  · rw [interpMagnetization_deletedVertexCoupling_zero_of_ne hJ v w hν hν_bd ho (k + q • w),
      interpMagnetization_deletedVertexCoupling_zero_of_ne hJ v w hν hν_bd ho
        (k + (q + r) • w + g),
      interpMagnetization_deletedVertexCoupling_zero_of_ne hJ v w hν hν_bd ho
        (k + (q - r) • w - g)]
    let J' : Matrix {u : V // u ≠ v} {u : V // u ≠ v} ℝ := J.submatrix Subtype.val Subtype.val
    let μ' : {u : V // u ≠ v} → Measure ℝ :=
      fun u ↦ quadraticTiltMeasure (ν u) (w u ^ 2 / 2)
    let h' : {u : V // u ≠ v} → ℝ := fun u ↦ (k + q • w) u
    let g' : {u : V // u ≠ v} → ℝ := fun u ↦ (r • w + g) u
    have hplus : (fun u : {u : V // u ≠ v} ↦ (k + (q + r) • w + g) u) = h' + g' := by
      ext u; dsimp [h', g']; simp [add_mul]; ring
    have hminus : (fun u : {u : V // u ≠ v} ↦ (k + (q - r) • w - g) u) = h' - g' := by
      ext u; dsimp [h', g']; simp [sub_mul]; ring
    rw [hplus, hminus]
    exact h_ind_sub J' (isFerromagneticCoupling_submatrix_ne hJ v) μ'
      (fun u ↦ (hν u).quadraticTiltMeasure (by positivity))
      (fun u ↦ (hν_bd u).quadraticTiltMeasure (w u ^ 2 / 2))
      ⟨o, ho⟩ g' h' (fun u ↦ add_nonneg (hk u) (mul_nonneg hq (hw u)))

/-- Half-plane boundary condition `D_o(t, 0, r) ≥ 0` at `q = 0` (Section 3.3, lines 482--492):
at `q = 0`, the increment is `k`, and for every `t ∈ [0, 1]` the intermediate model on `V` has
ferromagnetic couplings `interpCoupling K w t` and single-site measures in the allowed
bounded-support Ellis--Monroe--Newman class. -/
theorem magnetizationDeficit_bdry_nonneg {V : Type*} [Fintype V] {M : ℝ}
    {K : Matrix V V ℝ} (hK : IsFerromagneticCoupling K)
    {w : V → ℝ} (hw : ∀ u : V, 0 ≤ w u) {ν : V → Measure ℝ}
    (hν : ∀ u : V, IsEMNSingleSiteMeasure (ν u))
    (hν_bd : ∀ u : V, IsBoundedSupportMeasure M (ν u))
    (k g : V → ℝ)
    (h_ind_k :
      ∀ (J' : Matrix V V ℝ),
        IsFerromagneticCoupling J' →
        ∀ (μ' : V → Measure ℝ),
          (∀ u, IsEMNSingleSiteMeasure (μ' u)) →
          (∀ u, IsBoundedSupportMeasure M (μ' u)) →
          ∀ (o' : V) (g' : V → ℝ),
            0 ≤ 2 * magnetization J' μ' o' k -
              magnetization J' μ' o' (k + g') - magnetization J' μ' o' (k - g'))
    (o : V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) :
    0 ≤ magnetizationDeficit K w ν k g o t 0 r := by
  classical
  have : ∀ u, IsProbabilityMeasure (ν u) := fun u ↦ (hν_bd u).isProbabilityMeasure
  have hK0 : ∀ u : V, K u u = 0 := (isFerromagneticCoupling_iff.mp hK).2.2
  have hZ : ∀ u : V, 0 < ∫ y, Real.exp (-((1 - t) * w u ^ 2 / 2) * y ^ 2) ∂ν u :=
    fun u ↦ (hν_bd u).quadraticTiltPartition_pos ((1 - t) * w u ^ 2 / 2)
  rw [magnetizationDeficit_def,
    interpMagnetization_eq_magnetization hK0 w ν o t (k + (0 : ℝ) • w) hZ,
    interpMagnetization_eq_magnetization hK0 w ν o t (k + ((0 : ℝ) + r) • w + g) hZ,
    interpMagnetization_eq_magnetization hK0 w ν o t (k + ((0 : ℝ) - r) • w - g) hZ]
  have h0 : k + (0 : ℝ) • w = k := by simp
  have hplus : k + ((0 : ℝ) + r) • w + g = k + (r • w + g) := by
    ext u; simp; ring
  have hminus : k + ((0 : ℝ) - r) • w - g = k - (r • w + g) := by
    ext u; simp; ring
  rw [h0, hplus, hminus]
  have hc_nn : ∀ u : V, 0 ≤ (1 - t) * w u ^ 2 / 2 := fun u ↦ by
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    positivity
  exact h_ind_k (interpCoupling K w t) (isFerromagneticCoupling_interpCoupling hK hw ht.1)
    (fun u ↦ quadraticTiltMeasure (ν u) ((1 - t) * w u ^ 2 / 2))
    (fun u ↦ (hν u).quadraticTiltMeasure (hc_nn u))
    (fun u ↦ (hν_bd u).quadraticTiltMeasure ((1 - t) * w u ^ 2 / 2))
    o (r • w + g)

/-! ### 4. Recovery of the Target Model as `\varepsilon \downarrow 0` and Double Induction -/

/-- Field recovery identity at `q = \sqrt{\varepsilon} h_v` (Section 3.3, lines 507--508):
for `ε > 0`, `k + \sqrt{\varepsilon} h_v w = h + \varepsilon h_v \sum_{u ≠ v} J_{v u} e_u`. -/
theorem deletedCoordIncrement_add_sqrt_smul_edgeRestoreWeight
    {V : Type*} [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (v : V)
    {ε : ℝ} (hε : 0 < ε) (u : V) :
    (deletedCoordIncrement h v + (Real.sqrt ε * h v) • edgeRestoreWeight J v ε) u =
      h u + if u = v then 0 else ε * h v * J v u := by
  have hsqrt : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, deletedCoordIncrement_apply,
    edgeRestoreWeight_apply]
  split_ifs with huv
  · subst huv
    calc
      0 + Real.sqrt ε * h u * (Real.sqrt ε)⁻¹ =
          (Real.sqrt ε * (Real.sqrt ε)⁻¹) * h u := by ring
      _ = h u + 0 := by rw [mul_inv_cancel₀ hsqrt, one_mul, add_zero]
  · calc
      h u + Real.sqrt ε * h v * (Real.sqrt ε * J v u) =
          h u + (Real.sqrt ε * Real.sqrt ε) * h v * J v u := by ring
      _ = h u + ε * h v * J v u := by rw [Real.mul_self_sqrt hε.le]

private def restoredCoupling {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) (ε : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u ℓ ↦
    J u ℓ + ε * (if u ≠ v ∧ ℓ ≠ v ∧ u ≠ ℓ then J v u * J v ℓ else 0)

private def restoredField {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (v : V) (ε : ℝ) (u : V) : ℝ :=
  h u + ε * (if u = v then 0 else h v * J v u)

private theorem restoredCoupling_zero {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) :
    restoredCoupling J v 0 = J := by
  ext u ℓ
  simp [restoredCoupling]

private theorem restoredField_zero {V : Type*} [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (v : V) :
    restoredField J h v 0 = h := by
  ext u
  simp [restoredField]

private theorem interpCoupling_deletedVertexCoupling_one_eq_restoredCoupling
    {V : Type*} [DecidableEq V] {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    (v : V) {ε : ℝ} (hε : 0 < ε) :
    interpCoupling (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) 1 =
      restoredCoupling J v ε := by
  ext u ℓ
  by_cases huℓ : u = ℓ
  · subst huℓ
    simp [restoredCoupling, (isFerromagneticCoupling_iff.mp hJ).2.2 u]
  · by_cases huv : u = v
    · subst huv
      have hℓv : ℓ ≠ u := Ne.symm huℓ
      rw [interpCoupling_deletedVertexCoupling_incident J u hε 1 hℓv]
      simp [restoredCoupling]
    · by_cases hℓv : ℓ = v
      · subst hℓv
        have hsymm := (isFerromagneticCoupling_interpCoupling
          (isFerromagneticCoupling_deletedVertexCoupling hJ ℓ)
          (edgeRestoreWeight_nonneg hJ ℓ ε) zero_le_one).symm_apply u ℓ
        rw [hsymm, interpCoupling_deletedVertexCoupling_incident J ℓ hε 1 huv]
        simp [restoredCoupling, hJ.symm_apply u ℓ]
      · rw [interpCoupling_deletedVertexCoupling_other J v hε.le 1 huv hℓv huℓ]
        simp [restoredCoupling, huv, hℓv, huℓ, mul_assoc]

private theorem interpMagnetization_edgeRestore_one_eq
    {V : Type*} [Fintype V] [DecidableEq V] {M : ℝ}
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (v : V)
    {ν : V → Measure ℝ} (hν_bd : ∀ u : V, IsBoundedSupportMeasure M (ν u))
    (h d : V → ℝ) (o : V) {ε : ℝ} (hε : 0 < ε) :
    interpMagnetization (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) ν o 1
      (deletedCoordIncrement h v + (Real.sqrt ε * h v) • edgeRestoreWeight J v ε + d) =
      magnetization (restoredCoupling J v ε) ν o (restoredField J h v ε + d) := by
  have : ∀ u, IsProbabilityMeasure (ν u) := fun u ↦ (hν_bd u).isProbabilityMeasure
  have hK0 : ∀ u : V, deletedVertexCoupling J v u u = 0 :=
    (isFerromagneticCoupling_iff.mp (isFerromagneticCoupling_deletedVertexCoupling hJ v)).2.2
  have hfield :
      deletedCoordIncrement h v + (Real.sqrt ε * h v) • edgeRestoreWeight J v ε + d =
        restoredField J h v ε + d := by
    ext u
    simp only [Pi.add_apply, deletedCoordIncrement_add_sqrt_smul_edgeRestoreWeight J h v hε u,
      restoredField]
    split_ifs <;> ring
  have hweight : ∀ x : V → ℝ,
      interpWeight (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) 1
        (restoredField J h v ε + d) x =
      gibbsWeight (restoredCoupling J v ε) (restoredField J h v ε + d) x := fun x ↦ by
    rw [interpWeight_def, gibbsWeight_def, interpExponent_eq_gibbsExponent_sub hK0,
      interpCoupling_deletedVertexCoupling_one_eq_restoredCoupling hJ v hε]
    simp
  have hZ :
      interpPartition (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) ν 1
        (restoredField J h v ε + d) =
      gibbsPartition (restoredCoupling J v ε) ν (restoredField J h v ε + d) := by
    rw [interpPartition_def, gibbsPartition_def]
    simp_rw [hweight]
  have hZ_nn : 0 ≤ gibbsPartition (restoredCoupling J v ε) ν (restoredField J h v ε + d) := by
    rw [gibbsPartition_def]
    exact integral_nonneg fun x ↦ gibbsWeight_nonneg _ _ x
  rw [hfield, interpMagnetization_def, integral_interpMeasure,
    magnetization_def, integral_gibbsMeasure _ _ hZ_nn, hZ]
  simp_rw [hweight]

private theorem continuous_integral_restoredWeight
    {V : Type*} [Fintype V] [DecidableEq V] {M : ℝ}
    (J : Matrix V V ℝ) (v : V) {ν : V → Measure ℝ}
    (hν_bd : ∀ u : V, IsBoundedSupportMeasure M (ν u))
    (h d : V → ℝ) {G : (V → ℝ) → ℝ} (hG : Continuous G) :
    Continuous (fun ε : ℝ ↦
      ∫ x : V → ℝ, G x * gibbsWeight (restoredCoupling J v ε) (restoredField J h v ε + d) x
        ∂Measure.pi ν) := by
  have : ∀ u, IsProbabilityMeasure (ν u) := fun u ↦ (hν_bd u).isProbabilityMeasure
  let F : ℝ → (V → ℝ) → ℝ := fun ε x ↦
    G x * gibbsWeight (restoredCoupling J v ε) (restoredField J h v ε + d) x
  have hF_unc : Continuous F.uncurry := by
    have hEq : F.uncurry = fun p : ℝ × (V → ℝ) ↦
        G p.2 * Real.exp
          ((1 / 2 : ℝ) * (∑ u : V, ∑ ℓ : V,
            (J u ℓ + p.1 * (if u ≠ v ∧ ℓ ≠ v ∧ u ≠ ℓ then J v u * J v ℓ else 0)) *
              p.2 u * p.2 ℓ) +
          ∑ u : V, ((h u + p.1 * (if u = v then 0 else h v * J v u)) + d u) * p.2 u) := by
      ext ⟨ε, x⟩
      simp [F, Function.uncurry, gibbsWeight_def, gibbsExponent_def, restoredCoupling,
        restoredField]
    rw [hEq]
    fun_prop
  rw [continuous_iff_continuousAt]
  intro ε₀
  let u : Set ℝ := Set.Icc (ε₀ - 1) (ε₀ + 1)
  have hu : u ∈ 𝓝 ε₀ := Icc_mem_nhds (by linarith) (by linarith)
  let K : Set (V → ℝ) := Set.univ.pi fun _ : V ↦ Set.Icc (-M) M
  have hK : IsCompact (u ×ˢ K) := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := F.uncurry) hF_unc.continuousOn
  have hmem : ∀ᵐ x ∂Measure.pi ν, x ∈ K := by
    rw [ae_iff]; exact pi_measure_Icc_compl_eq_zero hν_bd
  have hF_cont : ∀ ε : ℝ, Continuous (F ε) :=
    fun ε ↦ hF_unc.comp (continuous_const.prodMk continuous_id)
  refine continuousAt_of_dominated (bound := fun _ ↦ C)
    (Eventually.of_forall fun ε ↦ (hF_cont ε).aestronglyMeasurable) ?_ (integrable_const C)
    (Eventually.of_forall fun x ↦
      (hF_unc.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [hu] with ε hε
  filter_upwards [hmem] with x hx using hC (ε, x) ⟨hε, hx⟩

private theorem tendsto_interpMagnetization_edgeRestore
    {V : Type*} [Fintype V] [DecidableEq V] {M : ℝ}
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (v : V)
    {ν : V → Measure ℝ} (hν_bd : ∀ u : V, IsBoundedSupportMeasure M (ν u))
    (h d : V → ℝ) (o : V) :
    Tendsto
      (fun ε : ℝ ↦
        interpMagnetization (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) ν o 1
          (deletedCoordIncrement h v + (Real.sqrt ε * h v) • edgeRestoreWeight J v ε + d))
      (𝓝[>] 0) (𝓝 (magnetization J ν o (h + d))) := by
  have : ∀ u, IsProbabilityMeasure (ν u) := fun u ↦ (hν_bd u).isProbabilityMeasure
  have hnum_cont := continuous_integral_restoredWeight J v hν_bd h d (continuous_apply o)
  have hden_cont := continuous_integral_restoredWeight J v hν_bd h d
    (continuous_const : Continuous fun _ : V → ℝ ↦ (1 : ℝ))
  have hZ_pos : 0 < gibbsPartition J ν (h + d) :=
    gibbsPartition_pos J ν (integrable_gibbsWeight_of_bounded hν_bd J (h + d))
  have hden0 :
      (∫ x : V → ℝ, (1 : ℝ) * gibbsWeight (restoredCoupling J v 0) (restoredField J h v 0 + d) x
        ∂Measure.pi ν) = gibbsPartition J ν (h + d) := by
    simp [restoredCoupling_zero, restoredField_zero, gibbsPartition_def]
  have hnum0 :
      (∫ x : V → ℝ, x o * gibbsWeight (restoredCoupling J v 0) (restoredField J h v 0 + d) x
        ∂Measure.pi ν) =
      ∫ x : V → ℝ, x o * gibbsWeight J (h + d) x ∂Measure.pi ν := by
    simp [restoredCoupling_zero, restoredField_zero]
  have hcont_at :
      ContinuousAt
        (fun ε : ℝ ↦
          (∫ x : V → ℝ, x o *
              gibbsWeight (restoredCoupling J v ε) (restoredField J h v ε + d) x
              ∂Measure.pi ν) /
          (∫ x : V → ℝ, (1 : ℝ) *
              gibbsWeight (restoredCoupling J v ε) (restoredField J h v ε + d) x
              ∂Measure.pi ν)) 0 :=
    hnum_cont.continuousAt.div hden_cont.continuousAt (by rw [hden0]; exact hZ_pos.ne')
  have htend :
      Tendsto
        (fun ε : ℝ ↦
          magnetization (restoredCoupling J v ε) ν o (restoredField J h v ε + d))
        (𝓝[>] 0) (𝓝 (magnetization J ν o (h + d))) := by
    have h1 := hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [hnum0, hden0, ← integral_gibbsMeasure J ν hZ_pos.le, ← magnetization_def] at h1
    refine h1.congr fun ε ↦ ?_
    have hZε_nn : 0 ≤ gibbsPartition (restoredCoupling J v ε) ν (restoredField J h v ε + d) := by
      rw [gibbsPartition_def]; exact integral_nonneg fun x ↦ gibbsWeight_nonneg _ _ x
    rw [magnetization_def, integral_gibbsMeasure _ _ hZε_nn, gibbsPartition_def]
    simp [one_mul]
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (interpMagnetization_edgeRestore_one_eq hJ v hν_bd h d o hε).symm

/-- Recovery of the target model as `\varepsilon \downarrow 0` (Section 3.3, lines 500--521):
at `(t, q, r) = (1, \sqrt{\varepsilon} h_v, 0)`, the magnetization deficit
`D_o(1, \sqrt{\varepsilon} h_v, 0)` converges as `\varepsilon \downarrow 0` (`𝓝[>] 0`) to
`2 m_o(h) - m_o(h + g) - m_o(h - g)`. -/
theorem tendsto_magnetizationDeficit_edgeRestore
    {V : Type*} [Fintype V] [DecidableEq V] {M : ℝ}
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (v : V)
    {ν : V → Measure ℝ} (hν_bd : ∀ u : V, IsBoundedSupportMeasure M (ν u))
    (h g : V → ℝ) (o : V) :
    Tendsto
      (fun ε : ℝ ↦
        magnetizationDeficit (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) ν
          (deletedCoordIncrement h v) g o 1 (Real.sqrt ε * h v) 0)
      (𝓝[>] 0)
      (𝓝 (2 * magnetization J ν o h -
        magnetization J ν o (h + g) - magnetization J ν o (h - g))) := by
  have h0 : Tendsto
      (fun ε : ℝ ↦
        interpMagnetization (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) ν o 1
          (deletedCoordIncrement h v + (Real.sqrt ε * h v) • edgeRestoreWeight J v ε))
      (𝓝[>] 0) (𝓝 (magnetization J ν o h)) := by
    simpa using tendsto_interpMagnetization_edgeRestore hJ v hν_bd h 0 o
  have hp := tendsto_interpMagnetization_edgeRestore hJ v hν_bd h g o
  have hm : Tendsto
      (fun ε : ℝ ↦
        interpMagnetization (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) ν o 1
          (deletedCoordIncrement h v + (Real.sqrt ε * h v) • edgeRestoreWeight J v ε - g))
      (𝓝[>] 0) (𝓝 (magnetization J ν o (h - g))) := by
    simpa [sub_eq_add_neg] using tendsto_interpMagnetization_edgeRestore hJ v hν_bd h (-g) o
  have hcomb := ((h0.const_mul 2).sub hp).sub hm
  refine hcomb.congr fun ε ↦ ?_
  simp [magnetizationDeficit_def]

private theorem dss_midpoint_nonneg_of_boundedSupport_aux.{u} :
    ∀ (n p : ℕ) {V : Type u} [Fintype V],
      Fintype.card V = n →
      ∀ {M : ℝ}, 0 ≤ M →
      ∀ {J : Matrix V V ℝ}, IsFerromagneticCoupling J →
      ∀ {ν : V → Measure ℝ}, (∀ v : V, IsEMNSingleSiteMeasure (ν v)) →
        (∀ v : V, IsBoundedSupportMeasure M (ν v)) →
      ∀ (o : V) (g : V → ℝ) {h : V → ℝ}, (∀ v : V, 0 ≤ h v) →
        (posCoordFinset h).card = p →
        0 ≤ 2 * magnetization J ν o h -
          magnetization J ν o (h + g) - magnetization J ν o (h - g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro p
    induction p with
    | zero =>
      intro V _ _ _ _ J _ _ hν _ o g h hh hp
      rw [dss_midpoint_eq_zero_of_card_posCoordFinset_eq_zero J hν o g hh hp]
    | succ p ihp =>
      intro V _ hcard M hM J hJ ν hν hν_bd o g h hh hp
      by_cases hn : n ≤ 1
      · exact dss_midpoint_nonneg_of_card_le_one (hcard.trans_le hn) hJ hν o g hh
      · classical
        have hpos_card : 0 < (posCoordFinset h).card := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_card
        have hk_nn : ∀ u : V, 0 ≤ deletedCoordIncrement h v u :=
          deletedCoordIncrement_nonneg hh v
        have hk_card : (posCoordFinset (deletedCoordIncrement h v)).card = p := by
          have := card_posCoordFinset_deletedCoordIncrement hv
          omega
        have hsub_card : Fintype.card {u : V // u ≠ v} = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        have hsub_lt : n - 1 < n := by omega
        have hD_nonneg : ∀ ε ∈ Set.Ioi (0 : ℝ),
            0 ≤ magnetizationDeficit (deletedVertexCoupling J v) (edgeRestoreWeight J v ε) ν
              (deletedCoordIncrement h v) g o 1 (Real.sqrt ε * h v) 0 := by
          intro ε _
          refine magnetizationDeficit_nonneg_of_parabolic_boundary hM
            (isFerromagneticCoupling_deletedVertexCoupling hJ v)
            (edgeRestoreWeight_nonneg hJ v ε) hν_bd (deletedCoordIncrement h v) g
            (fun o' q' hq' r' ↦
              magnetizationDeficit_init_nonneg hJ v (edgeRestoreWeight_nonneg hJ v ε)
                hν hν_bd hk_nn g
                (fun J' hJ' μ' hμ' hμ'_bd o'' g'' h'' hh'' ↦
                  ihn (n - 1) hsub_lt (posCoordFinset h'').card hsub_card hM hJ' hμ' hμ'_bd
                    o'' g'' hh'' rfl)
                o' hq' r')
            (fun o' t' ht' r' ↦
              magnetizationDeficit_bdry_nonneg
                (isFerromagneticCoupling_deletedVertexCoupling hJ v)
                (edgeRestoreWeight_nonneg hJ v ε) hν hν_bd (deletedCoordIncrement h v) g
                (fun J' hJ' μ' hμ' hμ'_bd o'' g'' ↦
                  ihp hcard hM hJ' hμ' hμ'_bd o'' g'' hk_nn hk_card)
                o' ht' r')
            o ⟨zero_le_one, le_rfl⟩ (mul_nonneg (Real.sqrt_nonneg ε) (hh v)) 0
        have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact ge_of_tendsto (tendsto_magnetizationDeficit_edgeRestore hJ v hν_bd h g o)
          (eventually_nhdsWithin_of_forall hD_nonneg)

/-- **Ding--Song--Sun midpoint inequality for bounded-support Ellis--Monroe--Newman models
(Section 3.3, lines 431--525)**:
For any finite ferromagnetic graph `(V, J)`, single-site measures `ν_v` in the Ellis--Monroe--Newman
potential class of Definition 1.1 supported in `[-M, M]` (`M ≥ 0`), vertex `o ∈ V`, external field
`g ∈ ℝ^V`, and nonnegative field increment `h ∈ [0, ∞)^V`,
`2 m_o(h) - m_o(h + g) - m_o(h - g) ≥ 0`. -/
theorem dss_midpoint_nonneg_of_boundedSupport {V : Type*} [Fintype V] {M : ℝ} (hM : 0 ≤ M)
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v : V, IsEMNSingleSiteMeasure (ν v))
    (hν_bd : ∀ v : V, IsBoundedSupportMeasure M (ν v))
    (o : V) (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, 0 ≤ h v) :
    0 ≤ 2 * magnetization J ν o h - magnetization J ν o (h + g) - magnetization J ν o (h - g) :=
  dss_midpoint_nonneg_of_boundedSupport_aux (Fintype.card V) (posCoordFinset h).card rfl
    hM hJ hν hν_bd o g hh rfl

end Papers.arxiv_2609_10528

end
