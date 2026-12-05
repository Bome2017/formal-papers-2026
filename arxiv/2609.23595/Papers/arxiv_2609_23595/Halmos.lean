module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, "On Kahn's flow conjecture",
   arXiv:2609.23595, https://arxiv.org/abs/2609.23595. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2609_23595.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Geometry of Two Subspaces (Halmos Decomposition)

Formalization of Halmos's two-subspace theorem for a pair of subspaces $U, V$ of a
finite-dimensional real inner product space, together with the spectral and trace identities for
the compression operator $C = PQP|_U$.

## Main results
- `compression_isSymmetric`, `inner_compression_self`, `eigenvalue_mem_Icc`:
  self-adjointness and spectral bounds of $C = PQP|_U$.
- `eigenspace_compression_one`, `eigenspace_compression_zero`,
  `finrank_eigenspace_compression_one`, `finrank_eigenspace_compression_zero`:
  identification of the $1$- and $0$-eigenspaces with $U \cap V$ and $U \cap V^\perp$.
- `halmosRemainder_le`, `finrank_halmosRemainder`, `compression_mapsTo_halmosRemainder`,
  `halmosCompression`, `halmosCompression_isSymmetric`:
  invariance and restriction of $C$ to $U_* = U \cap ((U \cap V) \oplus (U \cap V^\perp))^\perp$.
- `halmosEigenvalues`, `halmosEigenvalues_mem_Ioo`:
  canonical eigenvalues of $C|_{U_*}$ in $(0, 1)$.
- `halmos_decomposition`:
  Halmos's simultaneous $2 \times 2$ block decomposition of $P$ and $Q$ with principal angles.
- `trace_compression_eq`, `trace_compression_sub_sq_eq`, `trace_compression_sub_sq_le`:
  trace identities for $C$ and $C - C^2$.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_23595

open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Basic Properties of the Compression Operator -/

private lemma inner_starProjection_of_mem_left (K : Submodule ℝ E) {x : E} (hx : x ∈ K) (y : E) :
    ⟪x, K.starProjection y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h := K.starProjection_inner_eq_zero y x hx
  rw [inner_sub_left, sub_eq_zero] at h
  rw [real_inner_comm (K.starProjection y) x, real_inner_comm y x, h]

private lemma inner_starProjection_of_mem_right (K : Submodule ℝ E) (x : E) {y : E} (hy : y ∈ K) :
    ⟪K.starProjection x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [real_inner_comm, inner_starProjection_of_mem_left K hy x, real_inner_comm]

private lemma starProjection_isSymmetric (K : Submodule ℝ E) :
    (K.starProjection.toLinearMap).IsSymmetric := by
  intro x y
  calc
    ⟪K.starProjection x, y⟫_ℝ
        = ⟪K.starProjection x, K.starProjection y⟫_ℝ := by
          rw [inner_starProjection_of_mem_left K (K.starProjection_apply_mem x) y]
    _ = ⟪x, K.starProjection y⟫_ℝ := by
          rw [inner_starProjection_of_mem_right K x (K.starProjection_apply_mem y)]

private lemma starProjection_idem (K : Submodule ℝ E) (x : E) :
    K.starProjection (K.starProjection x) = K.starProjection x :=
  K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)

private lemma starProjection_eq_zero_iff (K : Submodule ℝ E) (x : E) :
    K.starProjection x = 0 ↔ x ∈ Kᗮ := by
  rw [Submodule.starProjection_apply, Submodule.coe_eq_zero,
    Submodule.orthogonalProjectionOnto_eq_zero_iff]

/-- The compression operator $C = PQP|_U : U \to U$ is symmetric (self-adjoint). -/
theorem compression_isSymmetric (U V : Submodule ℝ E) :
    (compression U V).IsSymmetric := by
  intro x y
  change ⟪((compression U V x : U) : E), (y : E)⟫_ℝ =
    ⟪(x : E), ((compression U V y : U) : E)⟫_ℝ
  simp only [compression_apply, ← Submodule.starProjection_apply]
  rw [inner_starProjection_of_mem_right U _ y.2, inner_starProjection_of_mem_left U x.2]
  exact starProjection_isSymmetric V (x : E) (y : E)

/-- For $u \in U$, $\langle u, C u \rangle = \|Q u\|^2$. -/
theorem inner_compression_self (U V : Submodule ℝ E) (u : U) :
    ⟪(u : E), ((compression U V u : U) : E)⟫_ℝ = ‖V.starProjection (u : E)‖ ^ 2 := by
  simp only [compression_apply, ← Submodule.starProjection_apply]
  rw [inner_starProjection_of_mem_left U u.2]
  rw [← inner_starProjection_of_mem_right V (u : E) (V.starProjection_apply_mem (u : E))]
  exact real_inner_self_eq_norm_sq _

/-- Every eigenvalue of $C = PQP|_U$ lies in $[0, 1]$. -/
theorem eigenvalue_mem_Icc (U V : Submodule ℝ E) {u : U} {μ : ℝ}
    (hu : u ≠ 0) (heig : compression U V u = μ • u) : μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hu0 : (u : E) ≠ 0 := fun h0 => hu (Subtype.ext h0)
  have hnorm_pos : 0 < ‖(u : E)‖ ^ 2 := by
    positivity [norm_pos_iff.mpr hu0]
  have hinner : μ * ‖(u : E)‖ ^ 2 = ‖V.starProjection (u : E)‖ ^ 2 := by
    calc
      μ * ‖(u : E)‖ ^ 2 = μ * ⟪(u : E), (u : E)⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq]
      _ = ⟪(u : E), μ • (u : E)⟫_ℝ := by rw [inner_smul_right]
      _ = ⟪(u : E), ((compression U V u : U) : E)⟫_ℝ := by rw [heig]; rfl
      _ = ‖V.starProjection (u : E)‖ ^ 2 := inner_compression_self U V u
  have hle : ‖V.starProjection (u : E)‖ ≤ ‖(u : E)‖ := by
    have h1 := ContinuousLinearMap.le_opNorm V.starProjection (u : E)
    have h2 : ‖V.starProjection‖ ≤ 1 := V.starProjection_norm_le
    nlinarith [norm_nonneg (u : E)]
  have hsq : ‖V.starProjection (u : E)‖ ^ 2 ≤ ‖(u : E)‖ ^ 2 := by
    nlinarith [norm_nonneg (V.starProjection (u : E)), norm_nonneg (u : E)]
  constructor
  · nlinarith [sq_nonneg ‖V.starProjection (u : E)‖]
  · nlinarith

/-- For $u \in U$, $Cu = u$ if and only if $u \in U \cap V$. -/
theorem compression_eq_self_iff (U V : Submodule ℝ E) (u : U) :
    compression U V u = u ↔ (u : E) ∈ U ⊓ V := by
  constructor
  · intro h
    refine ⟨u.2, ?_⟩
    have h1 : ‖V.starProjection (u : E)‖ ^ 2 = ‖(u : E)‖ ^ 2 := by
      rw [← inner_compression_self U V u, h, real_inner_self_eq_norm_sq]
    have hortho : ⟪(u : E) - V.starProjection (u : E), V.starProjection (u : E)⟫_ℝ = 0 :=
      V.starProjection_inner_eq_zero (u : E) (V.starProjection (u : E))
        (V.starProjection_apply_mem (u : E))
    have hpyth : ‖(u : E)‖ ^ 2 =
        ‖(u : E) - V.starProjection (u : E)‖ ^ 2 + ‖V.starProjection (u : E)‖ ^ 2 := by
      have hdecomp : (u : E) = ((u : E) - V.starProjection (u : E)) + V.starProjection (u : E) := by
        abel
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, hortho]
      ring
    have hdiff_zero : (u : E) - V.starProjection (u : E) = 0 := by
      have hsq : ‖(u : E) - V.starProjection (u : E)‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact V.starProjection_eq_self_iff.mp (sub_eq_zero.mp hdiff_zero).symm
  · intro ⟨_, huV⟩
    apply Subtype.ext
    simp only [compression_apply, ← Submodule.starProjection_apply]
    rw [V.starProjection_eq_self_iff.mpr huV, U.starProjection_eq_self_iff.mpr u.2]

/-- For $u \in U$, $Cu = 0$ if and only if $u \in U \cap V^\perp$. -/
theorem compression_eq_zero_iff (U V : Submodule ℝ E) (u : U) :
    compression U V u = 0 ↔ (u : E) ∈ U ⊓ Vᗮ := by
  constructor
  · intro h
    refine ⟨u.2, ?_⟩
    have hsq : ‖V.starProjection (u : E)‖ ^ 2 = 0 := by
      rw [← inner_compression_self U V u, h]
      simp
    have hq : V.starProjection (u : E) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (starProjection_eq_zero_iff V (u : E)).mp hq
  · intro ⟨_, huV⟩
    apply Subtype.ext
    simp only [compression_apply, ← Submodule.starProjection_apply, ZeroMemClass.coe_zero]
    rw [(starProjection_eq_zero_iff V (u : E)).mpr huV, map_zero]

/-- The $1$-eigenspace of $C$ is $(U \cap V)$ viewed inside $U$. -/
theorem eigenspace_compression_one (U V : Submodule ℝ E) :
    Module.End.eigenspace (compression U V) 1 = (U ⊓ V).comap U.subtype := by
  ext u
  rw [Module.End.mem_eigenspace_iff, one_smul, compression_eq_self_iff]
  rfl

/-- The $0$-eigenspace of $C$ is $(U \cap V^\perp)$ viewed inside $U$. -/
theorem eigenspace_compression_zero (U V : Submodule ℝ E) :
    Module.End.eigenspace (compression U V) 0 = (U ⊓ Vᗮ).comap U.subtype := by
  ext u
  rw [Module.End.mem_eigenspace_iff, zero_smul, compression_eq_zero_iff]
  rfl

/-- The dimension of the $1$-eigenspace of $C$ equals $\dim(U \cap V)$. -/
theorem finrank_eigenspace_compression_one (U V : Submodule ℝ E) :
    Module.finrank ℝ (Module.End.eigenspace (compression U V) 1) =
      Module.finrank ℝ (U ⊓ V : Submodule ℝ E) := by
  rw [eigenspace_compression_one]
  exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : U ⊓ V ≤ U)).finrank_eq

/-- The dimension of the $0$-eigenspace of $C$ equals $\dim(U \cap V^\perp)$. -/
theorem finrank_eigenspace_compression_zero (U V : Submodule ℝ E) :
    Module.finrank ℝ (Module.End.eigenspace (compression U V) 0) =
      Module.finrank ℝ (U ⊓ Vᗮ : Submodule ℝ E) := by
  rw [eigenspace_compression_zero]
  exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : U ⊓ Vᗮ ≤ U)).finrank_eq

/-! ### Halmos Remainder Subspace and Invariance -/

omit [FiniteDimensional ℝ E] in
/-- The Halmos remainder subspace $U_*$ is contained in $U$. -/
theorem halmosRemainder_le (U V : Submodule ℝ E) : halmosRemainder U V ≤ U := by
  rw [halmosRemainder_def]
  exact inf_le_left

omit [FiniteDimensional ℝ E] in
private lemma halmosRemainder_mem_orthogonal (U V : Submodule ℝ E) {x : E}
    (hx : x ∈ halmosRemainder U V) : x ∈ ((U ⊓ V) ⊔ (U ⊓ Vᗮ))ᗮ := by
  rw [halmosRemainder_def] at hx
  exact hx.2

omit [FiniteDimensional ℝ E] in
private lemma orthogonal_comap_eq_halmosRemainder (U V : Submodule ℝ E) :
    (((U ⊓ V) ⊔ (U ⊓ Vᗮ)).comap U.subtype)ᗮ = (halmosRemainder U V).comap U.subtype := by
  ext u
  simp only [Submodule.mem_orthogonal, Submodule.mem_comap, Submodule.coe_subtype,
    halmosRemainder_def, Submodule.mem_inf]
  constructor
  · intro h
    refine ⟨u.2, fun w hw => ?_⟩
    have hwU : w ∈ U := (sup_le inf_le_left inf_le_left : (U ⊓ V) ⊔ (U ⊓ Vᗮ) ≤ U) hw
    exact h ⟨w, hwU⟩ hw
  · intro ⟨_, hu⟩ w hw
    exact hu w hw

/-- Dimension identity $\dim U_* + \dim(U \cap V) + \dim(U \cap V^\perp) = \dim U$. -/
theorem finrank_halmosRemainder (U V : Submodule ℝ E) :
    Module.finrank ℝ (halmosRemainder U V) +
      Module.finrank ℝ (U ⊓ V : Submodule ℝ E) +
      Module.finrank ℝ (U ⊓ Vᗮ : Submodule ℝ E) = Module.finrank ℝ U := by
  set W : Submodule ℝ U := ((U ⊓ V) ⊔ (U ⊓ Vᗮ)).comap U.subtype
  have horth : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = Module.finrank ℝ U :=
    Submodule.finrank_add_finrank_orthogonal W
  have hW_dim : Module.finrank ℝ W =
      Module.finrank ℝ ((U ⊓ V) ⊔ (U ⊓ Vᗮ) : Submodule ℝ E) :=
    (Submodule.comapSubtypeEquivOfLe (sup_le inf_le_left inf_le_left)).finrank_eq
  have hW_orth_dim : Module.finrank ℝ Wᗮ = Module.finrank ℝ (halmosRemainder U V) := by
    rw [orthogonal_comap_eq_halmosRemainder]
    exact (Submodule.comapSubtypeEquivOfLe (halmosRemainder_le U V)).finrank_eq
  have hdisj : (U ⊓ V) ⊓ (U ⊓ Vᗮ) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨⟨_, hxV⟩, ⟨_, hxV'⟩⟩
    simp [inner_self_eq_zero.mp (hxV' x hxV)]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) (U ⊓ Vᗮ)
  rw [hdisj, finrank_bot, add_zero] at hsup
  omega

/-- The compression operator $C$ leaves the Halmos remainder $U_*$ invariant. -/
theorem compression_mapsTo_halmosRemainder (U V : Submodule ℝ E) {u : U}
    (hu : (u : E) ∈ halmosRemainder U V) :
    ((compression U V u : U) : E) ∈ halmosRemainder U V := by
  rw [halmosRemainder_def] at hu ⊢
  refine ⟨(compression U V u).2, ?_⟩
  intro w hw
  rw [Submodule.mem_sup] at hw
  rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [inner_add_left]
  have h1 : ⟪w₁, ((compression U V u : U) : E)⟫_ℝ = 0 := by
    have hw' : compression U V ⟨w₁, hw₁.1⟩ = ⟨w₁, hw₁.1⟩ :=
      (compression_eq_self_iff U V ⟨w₁, hw₁.1⟩).mpr hw₁
    have hsym := compression_isSymmetric U V ⟨w₁, hw₁.1⟩ u
    change ⟪((compression U V ⟨w₁, hw₁.1⟩ : U) : E), (u : E)⟫_ℝ =
      ⟪w₁, ((compression U V u : U) : E)⟫_ℝ at hsym
    rw [← hsym, hw']
    exact hu.2 w₁ (Submodule.mem_sup_left hw₁)
  have h2 : ⟪w₂, ((compression U V u : U) : E)⟫_ℝ = 0 := by
    have hw' : compression U V ⟨w₂, hw₂.1⟩ = 0 :=
      (compression_eq_zero_iff U V ⟨w₂, hw₂.1⟩).mpr hw₂
    have hsym := compression_isSymmetric U V ⟨w₂, hw₂.1⟩ u
    change ⟪((compression U V ⟨w₂, hw₂.1⟩ : U) : E), (u : E)⟫_ℝ =
      ⟪w₂, ((compression U V u : U) : E)⟫_ℝ at hsym
    rw [← hsym, hw']
    simp
  rw [h1, h2, add_zero]

/-- The restriction of $C = PQP|_U$ to the $C$-invariant subspace $U_*$. -/
def halmosCompression (U V : Submodule ℝ E) :
    halmosRemainder U V →ₗ[ℝ] halmosRemainder U V where
  toFun u := ⟨((compression U V ⟨(u : E), halmosRemainder_le U V u.2⟩ : U) : E),
    compression_mapsTo_halmosRemainder U V u.2⟩
  map_add' x y := by
    apply Subtype.ext
    have h : (⟨((x + y : halmosRemainder U V) : E),
        halmosRemainder_le U V (x + y).2⟩ : U) =
        ⟨(x : E), halmosRemainder_le U V x.2⟩ + ⟨(y : E), halmosRemainder_le U V y.2⟩ := rfl
    change ((compression U V ⟨((x + y : halmosRemainder U V) : E),
        halmosRemainder_le U V (x + y).2⟩ : U) : E) = _
    rw [h, map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    have h : (⟨((c • x : halmosRemainder U V) : E),
        halmosRemainder_le U V (c • x).2⟩ : U) =
        c • (⟨(x : E), halmosRemainder_le U V x.2⟩ : U) := rfl
    change ((compression U V ⟨((c • x : halmosRemainder U V) : E),
        halmosRemainder_le U V (c • x).2⟩ : U) : E) = _
    rw [h, map_smul]
    rfl

@[simp]
lemma halmosCompression_apply_coe (U V : Submodule ℝ E) (u : halmosRemainder U V) :
    ((halmosCompression U V u : halmosRemainder U V) : E) =
      ((compression U V ⟨(u : E), halmosRemainder_le U V u.2⟩ : U) : E) := by rfl

/-- The restricted compression operator $C|_{U_*}$ is symmetric (self-adjoint). -/
theorem halmosCompression_isSymmetric (U V : Submodule ℝ E) :
    (halmosCompression U V).IsSymmetric := by
  intro x y
  change ⟪((halmosCompression U V x : halmosRemainder U V) : E), (y : E)⟫_ℝ =
    ⟪(x : E), ((halmosCompression U V y : halmosRemainder U V) : E)⟫_ℝ
  simp only [halmosCompression_apply_coe]
  exact compression_isSymmetric U V ⟨(x : E), halmosRemainder_le U V x.2⟩
    ⟨(y : E), halmosRemainder_le U V y.2⟩

/-! ### Canonical Eigenvalues on $U_*$ -/

/-- The canonical eigenvalues $\lambda_1, \dots, \lambda_r$ of $C|_{U_*}$, indexed by
`Fin (Module.finrank ℝ (halmosRemainder U V))`. -/
def halmosEigenvalues (U V : Submodule ℝ E) :
    Fin (Module.finrank ℝ (halmosRemainder U V)) → ℝ :=
  (halmosCompression_isSymmetric U V).eigenvalues rfl

lemma halmosEigenvalues_def (U V : Submodule ℝ E) :
    halmosEigenvalues U V = (halmosCompression_isSymmetric U V).eigenvalues rfl := by rfl

/-- Every eigenvalue $\lambda_j$ of $C|_{U_*}$ satisfies $0 < \lambda_j < 1$. -/
theorem halmosEigenvalues_mem_Ioo (U V : Submodule ℝ E)
    (j : Fin (Module.finrank ℝ (halmosRemainder U V))) :
    halmosEigenvalues U V j ∈ Set.Ioo (0 : ℝ) 1 := by
  set b := (halmosCompression_isSymmetric U V).eigenvectorBasis rfl
  set u : halmosRemainder U V := b j
  set uU : U := ⟨(u : E), halmosRemainder_le U V u.2⟩
  have hu_ne : u ≠ 0 := by
    intro h
    have hnorm : ‖u‖ = 1 := b.orthonormal.1 j
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have huU_ne : uU ≠ 0 := fun h => hu_ne (Subtype.ext (congrArg (fun x : U => (x : E)) h))
  have heig_sub : halmosCompression U V u = halmosEigenvalues U V j • u :=
    (halmosCompression_isSymmetric U V).apply_eigenvectorBasis rfl j
  have heig : compression U V uU = halmosEigenvalues U V j • uU := by
    apply Subtype.ext
    have hcoe : ((halmosCompression U V u : halmosRemainder U V) : E) =
        halmosEigenvalues U V j • (u : E) := by
      rw [heig_sub]; rfl
    simpa only [halmosCompression_apply_coe, SetLike.val_smul] using hcoe
  have hIcc : halmosEigenvalues U V j ∈ Set.Icc (0 : ℝ) 1 :=
    eigenvalue_mem_Icc U V huU_ne heig
  have hne0 : halmosEigenvalues U V j ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at heig
    have hmem : (u : E) ∈ U ⊓ Vᗮ := (compression_eq_zero_iff U V uU).mp heig
    have hmem_orth := halmosRemainder_mem_orthogonal U V u.2
    have hzero : (u : E) = 0 :=
      inner_self_eq_zero.mp (hmem_orth (u : E) (Submodule.mem_sup_right hmem))
    exact hu_ne (Subtype.ext hzero)
  have hne1 : halmosEigenvalues U V j ≠ 1 := by
    intro h1
    rw [h1, one_smul] at heig
    have hmem : (u : E) ∈ U ⊓ V := (compression_eq_self_iff U V uU).mp heig
    have hmem_orth := halmosRemainder_mem_orthogonal U V u.2
    have hzero : (u : E) = 0 :=
      inner_self_eq_zero.mp (hmem_orth (u : E) (Submodule.mem_sup_left hmem))
    exact hu_ne (Subtype.ext hzero)
  exact ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hne0), lt_of_le_of_ne hIcc.2 hne1⟩

/-! ### Halmos's Two-Subspace Decomposition -/

omit [FiniteDimensional ℝ E] in
private lemma inner_add_smul_of_ortho {a b d e : ℝ} {x y z w : E}
    (hxw : ⟪x, w⟫_ℝ = 0) (hyz : ⟪y, z⟫_ℝ = 0) :
    ⟪a • x + b • y, d • z + e • w⟫_ℝ = (a * d) * ⟪x, z⟫_ℝ + (b * e) * ⟪y, w⟫_ℝ := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  rw [hxw, hyz]
  ring

/-- Halmos's two-subspace decomposition: $U_*$ has an orthonormal eigenbasis $u_1, \dots, u_r$
of $C$ with eigenvalues $\lambda_j \in (0, 1)$, and there exist orthonormal vectors
$v_1, \dots, v_r \in U^\perp$ such that the $2$-dimensional planes
$L_j = \mathrm{span}\{u_j, v_j\}$ are pairwise orthogonal and preserved by both $P$ and $Q$,
with the block matrices $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and
$\begin{pmatrix} c_j^2 & c_j s_j \\ c_j s_j & s_j^2 \end{pmatrix}$ where
$c_j = \sqrt{\lambda_j} = \cos\theta_j$ and $s_j = \sqrt{1 - \lambda_j}$. -/
theorem halmos_decomposition (U V : Submodule ℝ E) :
    ∃ (u : OrthonormalBasis (Fin (Module.finrank ℝ (halmosRemainder U V))) ℝ
          (halmosRemainder U V))
      (lam : Fin (Module.finrank ℝ (halmosRemainder U V)) → ℝ)
      (v : Fin (Module.finrank ℝ (halmosRemainder U V)) → E),
      (∀ j, 0 < lam j ∧ lam j < 1) ∧
      (∀ j, compression U V ⟨(u j : E), halmosRemainder_le U V (u j).2⟩ =
        lam j • ⟨(u j : E), halmosRemainder_le U V (u j).2⟩) ∧
      (∀ j, v j ∈ Uᗮ) ∧
      Orthonormal ℝ v ∧
      (∀ j, U.starProjection (u j : E) = (u j : E) ∧ U.starProjection (v j) = 0) ∧
      (∀ j, V.starProjection (u j : E) =
        (Real.sqrt (lam j) ^ 2) • (u j : E) +
          (Real.sqrt (lam j) * Real.sqrt (1 - lam j)) • v j) ∧
      (∀ j, V.starProjection (v j) =
        (Real.sqrt (lam j) * Real.sqrt (1 - lam j)) • (u j : E) +
          (Real.sqrt (1 - lam j) ^ 2) • v j) ∧
      (∀ j k, j ≠ k →
        Submodule.span ℝ {(u j : E), v j} ⟂ Submodule.span ℝ {(u k : E), v k}) ∧
      (∀ j, ∀ x ∈ Submodule.span ℝ {(u j : E), v j},
        U.starProjection x ∈ Submodule.span ℝ {(u j : E), v j} ∧
        V.starProjection x ∈ Submodule.span ℝ {(u j : E), v j}) ∧
      (∀ j,
        let c := Real.sqrt (lam j)
        let s := Real.sqrt (1 - lam j)
        Matrix.of (fun a b : Fin 2 =>
          ⟪![(u j : E), v j] a, U.starProjection (![(u j : E), v j] b)⟫_ℝ) =
          !![1, 0; 0, 0] ∧
        Matrix.of (fun a b : Fin 2 =>
          ⟪![(u j : E), v j] a, V.starProjection (![(u j : E), v j] b)⟫_ℝ) =
          !![c ^ 2, c * s; c * s, s ^ 2]) ∧
      (∀ j,
        let c := Real.sqrt (lam j)
        let θ := Real.arccos c
        θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧ Real.cos θ = c ∧ Real.cos θ ^ 2 = lam j) := by
  let r := Module.finrank ℝ (halmosRemainder U V)
  let u : OrthonormalBasis (Fin r) ℝ (halmosRemainder U V) :=
    (halmosCompression_isSymmetric U V).eigenvectorBasis rfl
  let lam : Fin r → ℝ := halmosEigenvalues U V
  let c : Fin r → ℝ := fun j => Real.sqrt (lam j)
  let s : Fin r → ℝ := fun j => Real.sqrt (1 - lam j)
  let v : Fin r → E := fun j => (c j * s j)⁻¹ • (V.starProjection (u j : E) - lam j • (u j : E))
  have hlam : ∀ j, 0 < lam j ∧ lam j < 1 := halmosEigenvalues_mem_Ioo U V
  have hc_pos : ∀ j, 0 < c j := fun j => Real.sqrt_pos.mpr (hlam j).1
  have hs_pos : ∀ j, 0 < s j := fun j => Real.sqrt_pos.mpr (by linarith [(hlam j).2])
  have hcs_ne : ∀ j, c j * s j ≠ 0 := fun j => mul_ne_zero (hc_pos j).ne' (hs_pos j).ne'
  have hc_sq : ∀ j, c j ^ 2 = lam j := fun j => Real.sq_sqrt (hlam j).1.le
  have hs_sq : ∀ j, s j ^ 2 = 1 - lam j := fun j => Real.sq_sqrt (by linarith [(hlam j).2])
  have heig : ∀ j, compression U V ⟨(u j : E), halmosRemainder_le U V (u j).2⟩ =
      lam j • ⟨(u j : E), halmosRemainder_le U V (u j).2⟩ := by
    intro j
    apply Subtype.ext
    have hsub : halmosCompression U V (u j) = lam j • u j :=
      (halmosCompression_isSymmetric U V).apply_eigenvectorBasis rfl j
    have hcoe : ((halmosCompression U V (u j) : halmosRemainder U V) : E) =
        lam j • (u j : E) := by
      rw [hsub]; rfl
    simpa only [halmosCompression_apply_coe, SetLike.val_smul] using hcoe
  have hu_norm : ∀ j, ‖(u j : E)‖ = 1 := fun j => u.orthonormal.1 j
  have hu_inner : ∀ j k, ⟪(u j : E), (u k : E)⟫_ℝ = if j = k then 1 else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp [hu_norm]
    · simp only [hjk, ↓reduceIte]
      exact u.orthonormal.2 hjk
  have hPu : ∀ j, U.starProjection (u j : E) = (u j : E) :=
    fun j => U.starProjection_eq_self_iff.mpr (halmosRemainder_le U V (u j).2)
  have hPQu : ∀ j, U.starProjection (V.starProjection (u j : E)) = lam j • (u j : E) := by
    intro j
    have h : ((compression U V ⟨(u j : E), halmosRemainder_le U V (u j).2⟩ : U) : E) =
        lam j • (u j : E) := by
      rw [heig j]; rfl
    simpa only [compression_apply, ← Submodule.starProjection_apply] using h
  have hv_mem_orth : ∀ j, v j ∈ Uᗮ := by
    intro j
    rw [← starProjection_eq_zero_iff]
    change U.starProjection ((c j * s j)⁻¹ • (V.starProjection (u j : E) - lam j • (u j : E))) = 0
    rw [map_smul, map_sub, map_smul, hPQu j, hPu j, sub_self, smul_zero]
  have hPv : ∀ j, U.starProjection (v j) = 0 :=
    fun j => (starProjection_eq_zero_iff U (v j)).mpr (hv_mem_orth j)
  have hQu_eq : ∀ j, V.starProjection (u j : E) = (c j ^ 2) • (u j : E) + (c j * s j) • v j := by
    intro j
    have hinv : (c j * s j) • v j = V.starProjection (u j : E) - lam j • (u j : E) := by
      change (c j * s j) • ((c j * s j)⁻¹ • (V.starProjection (u j : E) - lam j • (u j : E))) = _
      rw [smul_smul, mul_inv_cancel₀ (hcs_ne j), one_smul]
    rw [hc_sq j, hinv]
    abel
  have hQv_eq : ∀ j, V.starProjection (v j) = (c j * s j) • (u j : E) + (s j ^ 2) • v j := by
    intro j
    have hQQu : V.starProjection (V.starProjection (u j : E)) = V.starProjection (u j : E) :=
      starProjection_idem V (u j : E)
    have h1 : V.starProjection (u j : E) =
        (c j ^ 2) • V.starProjection (u j : E) + (c j * s j) • V.starProjection (v j) := by
      conv_lhs => rw [← hQQu, hQu_eq j]
      rw [map_add, map_smul, map_smul]
    have h2 : (c j * s j) • V.starProjection (v j) =
        (1 - c j ^ 2) • V.starProjection (u j : E) := by
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq' h1.symm
    have hcs_id : 1 - c j ^ 2 = s j ^ 2 := by linarith [hc_sq j, hs_sq j]
    have h3 : (c j * s j) • V.starProjection (v j) =
        (c j * s j) • ((c j * s j) • (u j : E) + (s j ^ 2) • v j) := by
      rw [h2, hQu_eq j, hcs_id]
      generalize v j = w
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    exact smul_right_injective E (hcs_ne j) h3
  have hinner_u_Qu : ∀ j k, ⟪(u j : E), V.starProjection (u k : E)⟫_ℝ =
      if j = k then lam k else 0 := by
    intro j k
    calc
      ⟪(u j : E), V.starProjection (u k : E)⟫_ℝ
          = ⟪(u j : E), U.starProjection (V.starProjection (u k : E))⟫_ℝ := by
            rw [inner_starProjection_of_mem_left U (halmosRemainder_le U V (u j).2)]
      _ = ⟪(u j : E), lam k • (u k : E)⟫_ℝ := by rw [hPQu k]
      _ = lam k * ⟪(u j : E), (u k : E)⟫_ℝ := by rw [inner_smul_right]
      _ = if j = k then lam k else 0 := by
            rw [hu_inner j k]
            split_ifs <;> ring
  have hinner_Qu_Qu : ∀ j k, ⟪V.starProjection (u j : E), V.starProjection (u k : E)⟫_ℝ =
      if j = k then lam k else 0 := by
    intro j k
    rw [inner_starProjection_of_mem_right V (u j : E) (V.starProjection_apply_mem (u k : E))]
    exact hinner_u_Qu j k
  have huv_orth : ∀ j k, ⟪(u j : E), v k⟫_ℝ = 0 :=
    fun j k => hv_mem_orth k (u j : E) (halmosRemainder_le U V (u j).2)
  have hv_inner : ∀ j k, ⟪v j, v k⟫_ℝ = if j = k then 1 else 0 := by
    intro j k
    have hexpand :
        ⟪V.starProjection (u j : E), V.starProjection (u k : E)⟫_ℝ =
          (c j ^ 2 * c k ^ 2) * ⟪(u j : E), (u k : E)⟫_ℝ +
          (c j * s j * (c k * s k)) * ⟪v j, v k⟫_ℝ := by
      rw [hQu_eq j, hQu_eq k]
      exact inner_add_smul_of_ortho (huv_orth j k) (by rw [real_inner_comm]; exact huv_orth k j)
    rw [hinner_Qu_Qu j k, hu_inner j k] at hexpand
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_one] at hexpand
      have hcs_sq : (c j * s j) * (c j * s j) = lam j - lam j * lam j := by
        calc
          (c j * s j) * (c j * s j) = c j ^ 2 * s j ^ 2 := by ring
          _ = lam j * (1 - lam j) := by rw [hc_sq j, hs_sq j]
          _ = lam j - lam j * lam j := by ring
      have hval : c j * s j * (c j * s j) * ⟪v j, v j⟫_ℝ = c j * s j * (c j * s j) * 1 := by
        rw [hc_sq j] at hexpand
        linarith
      simp only [↓reduceIte]
      exact mul_left_cancel₀ (mul_ne_zero (hcs_ne j) (hcs_ne j)) hval
    · simp only [hjk, ↓reduceIte, mul_zero, zero_add] at hexpand
      simp only [hjk, ↓reduceIte]
      exact (mul_eq_zero.mp hexpand.symm).resolve_left (mul_ne_zero (hcs_ne j) (hcs_ne k))
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    exact hv_inner
  refine ⟨u, lam, v, hlam, heig, hv_mem_orth, hv_ortho,
    fun j => ⟨hPu j, hPv j⟩, hQu_eq, hQv_eq, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx y hy
    rw [Submodule.mem_span_pair] at hx hy
    rcases hx with ⟨a₁, b₁, rfl⟩
    rcases hy with ⟨a₂, b₂, rfl⟩
    rw [inner_add_smul_of_ortho (huv_orth j k) (by rw [real_inner_comm]; exact huv_orth k j),
      hu_inner j k, hv_inner j k]
    simp [hjk]
  · intro j x hx
    rw [Submodule.mem_span_pair] at hx
    rcases hx with ⟨a, b, rfl⟩
    constructor
    · rw [map_add, map_smul, map_smul, hPu j, hPv j, smul_zero, add_zero]
      exact Submodule.smul_mem _ a (Submodule.subset_span (by simp))
    · rw [map_add, map_smul, map_smul, hQu_eq j, hQv_eq j]
      refine Submodule.add_mem _ (Submodule.smul_mem _ a ?_) (Submodule.smul_mem _ b ?_)
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro j
    have hv_norm : ‖v j‖ = 1 := hv_ortho.1 j
    have huv : ⟪(u j : E), v j⟫_ℝ = 0 := huv_orth j j
    have hvu : ⟪v j, (u j : E)⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
    constructor
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [hPu j, hPv j, hu_norm j, hvu]
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [hQu_eq j, hQv_eq j, inner_add_right, inner_smul_right, hu_norm j, hv_norm,
          huv, hvu, c, s]
  · intro j
    have hc_lt : c j < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (hlam j).1.le (hlam j).2
    have hc_Icc : c j ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hc_pos j], hc_lt.le⟩
    have hθ_pos : 0 < Real.arccos (c j) := by
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos hc_Icc.1 hc_lt le_rfl
    have hθ_lt : Real.arccos (c j) < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (hc_pos j) hc_Icc.2
    have hcos : Real.cos (Real.arccos (c j)) = c j := Real.cos_arccos hc_Icc.1 hc_Icc.2
    exact ⟨⟨hθ_pos, hθ_lt⟩, hcos, by rw [hcos, hc_sq j]⟩

/-! ### Trace Identities for $C$ and $C - C^2$ -/

private lemma halmos_orthonormalBasis_of_U (U V : Submodule ℝ E) :
    ∃ B : OrthonormalBasis
        (Fin (Module.finrank ℝ (U ⊓ V : Submodule ℝ E)) ⊕
         Fin (Module.finrank ℝ (U ⊓ Vᗮ : Submodule ℝ E)) ⊕
         Fin (Module.finrank ℝ (halmosRemainder U V))) ℝ U,
      (∀ i, compression U V (B (Sum.inl i)) = B (Sum.inl i)) ∧
      (∀ i, compression U V (B (Sum.inr (Sum.inl i))) = 0) ∧
      (∀ j, compression U V (B (Sum.inr (Sum.inr j))) =
        halmosEigenvalues U V j • B (Sum.inr (Sum.inr j))) := by
  let b1 := stdOrthonormalBasis ℝ (U ⊓ V : Submodule ℝ E)
  let b0 := stdOrthonormalBasis ℝ (U ⊓ Vᗮ : Submodule ℝ E)
  let bs := (halmosCompression_isSymmetric U V).eigenvectorBasis rfl
  let f : Fin (Module.finrank ℝ (U ⊓ V : Submodule ℝ E)) ⊕
      Fin (Module.finrank ℝ (U ⊓ Vᗮ : Submodule ℝ E)) ⊕
      Fin (Module.finrank ℝ (halmosRemainder U V)) → U
    | Sum.inl i => ⟨(b1 i : E), (b1 i).2.1⟩
    | Sum.inr (Sum.inl i) => ⟨(b0 i : E), (b0 i).2.1⟩
    | Sum.inr (Sum.inr j) => ⟨(bs j : E), halmosRemainder_le U V (bs j).2⟩
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (i | (i | i)) (j | (j | j))
    · simp only [Sum.inl.injEq]
      exact orthonormal_iff_ite.mp b1.orthonormal i j
    · simp only [reduceCtorEq, ↓reduceIte]
      change ⟪(b1 i : E), (b0 j : E)⟫_ℝ = 0
      exact (b0 j).2.2 (b1 i : E) (b1 i).2.2
    · simp only [reduceCtorEq, ↓reduceIte]
      change ⟪(b1 i : E), (bs j : E)⟫_ℝ = 0
      exact halmosRemainder_mem_orthogonal U V (bs j).2 (b1 i : E)
        (Submodule.mem_sup_left (b1 i).2)
    · simp only [reduceCtorEq, ↓reduceIte]
      change ⟪(b0 i : E), (b1 j : E)⟫_ℝ = 0
      rw [real_inner_comm]
      exact (b0 i).2.2 (b1 j : E) (b1 j).2.2
    · simp only [Sum.inr.injEq, Sum.inl.injEq]
      exact orthonormal_iff_ite.mp b0.orthonormal i j
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      change ⟪(b0 i : E), (bs j : E)⟫_ℝ = 0
      exact halmosRemainder_mem_orthogonal U V (bs j).2 (b0 i : E)
        (Submodule.mem_sup_right (b0 i).2)
    · simp only [reduceCtorEq, ↓reduceIte]
      change ⟪(bs i : E), (b1 j : E)⟫_ℝ = 0
      rw [real_inner_comm]
      exact halmosRemainder_mem_orthogonal U V (bs i).2 (b1 j : E)
        (Submodule.mem_sup_left (b1 j).2)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      change ⟪(bs i : E), (b0 j : E)⟫_ℝ = 0
      rw [real_inner_comm]
      exact halmosRemainder_mem_orthogonal U V (bs i).2 (b0 j : E)
        (Submodule.mem_sup_right (b0 j).2)
    · simp only [Sum.inr.injEq]
      exact orthonormal_iff_ite.mp bs.orthonormal i j
  have hcard : Fintype.card
      (Fin (Module.finrank ℝ (U ⊓ V : Submodule ℝ E)) ⊕
       Fin (Module.finrank ℝ (U ⊓ Vᗮ : Submodule ℝ E)) ⊕
       Fin (Module.finrank ℝ (halmosRemainder U V))) = Module.finrank ℝ U := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h := finrank_halmosRemainder U V
    omega
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [top_le_iff]
    exact Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hf_orth.linearIndependent).trans hcard)
  let B := (Module.Basis.mk hf_orth.linearIndependent hspan).toOrthonormalBasis
    (by rw [Module.Basis.coe_mk]; exact hf_orth)
  have hB : ∀ idx, B idx = f idx := fun idx => by
    change ((Module.Basis.mk hf_orth.linearIndependent hspan).toOrthonormalBasis _ : _ → U) idx = _
    rw [Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    rw [hB]
    exact (compression_eq_self_iff U V (f (Sum.inl i))).mpr (b1 i).2
  · intro i
    rw [hB]
    exact (compression_eq_zero_iff U V (f (Sum.inr (Sum.inl i)))).mpr (b0 i).2
  · intro j
    rw [hB]
    apply Subtype.ext
    have hsub : halmosCompression U V (bs j) = halmosEigenvalues U V j • bs j :=
      (halmosCompression_isSymmetric U V).apply_eigenvectorBasis rfl j
    have hcoe : ((halmosCompression U V (bs j) : halmosRemainder U V) : E) =
        halmosEigenvalues U V j • (bs j : E) := by
      rw [hsub]; rfl
    simpa only [halmosCompression_apply_coe, SetLike.val_smul] using hcoe

/-- Trace of $C = PQP|_U$: $\mathrm{tr}(C) = \dim(U \cap V) + \sum_j \lambda_j$. -/
theorem trace_compression_eq (U V : Submodule ℝ E) :
    LinearMap.trace ℝ U (compression U V) =
      (Module.finrank ℝ (U ⊓ V : Submodule ℝ E) : ℝ) + ∑ j, halmosEigenvalues U V j := by
  obtain ⟨B, hB1, hB0, hBs⟩ := halmos_orthonormalBasis_of_U U V
  rw [LinearMap.trace_eq_sum_inner (compression U V) B, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ i, ⟪B (Sum.inl i), compression U V (B (Sum.inl i))⟫_ℝ =
      (Module.finrank ℝ (U ⊓ V : Submodule ℝ E) : ℝ) := by
    have hterm : ∀ i, ⟪B (Sum.inl i), compression U V (B (Sum.inl i))⟫_ℝ = 1 := by
      intro i
      rw [hB1 i, real_inner_self_eq_norm_sq, B.orthonormal.1, one_pow]
    simp_rw [hterm]
    simp
  have h0 : ∑ i, ⟪B (Sum.inr (Sum.inl i)), compression U V (B (Sum.inr (Sum.inl i)))⟫_ℝ = 0 := by
    simp [hB0]
  have hs : ∑ j, ⟪B (Sum.inr (Sum.inr j)), compression U V (B (Sum.inr (Sum.inr j)))⟫_ℝ =
      ∑ j, halmosEigenvalues U V j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hBs j, inner_smul_right, real_inner_self_eq_norm_sq, B.orthonormal.1, one_pow, mul_one]
  rw [h1, h0, hs, zero_add]

/-- Trace of $C - C^2$: $\mathrm{tr}(C - C^2) = \sum_j \lambda_j (1 - \lambda_j)$. -/
theorem trace_compression_sub_sq_eq (U V : Submodule ℝ E) :
    LinearMap.trace ℝ U (compression U V - compression U V ^ 2) =
      ∑ j, halmosEigenvalues U V j * (1 - halmosEigenvalues U V j) := by
  obtain ⟨B, hB1, hB0, hBs⟩ := halmos_orthonormalBasis_of_U U V
  have hsq_apply : ∀ x : U, (compression U V ^ 2) x = compression U V (compression U V x) := by
    intro x
    rw [sq]
    rfl
  rw [LinearMap.trace_eq_sum_inner (compression U V - compression U V ^ 2) B,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ i, ⟪B (Sum.inl i),
      (compression U V - compression U V ^ 2) (B (Sum.inl i))⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.sub_apply, hsq_apply, hB1 i, hB1 i, sub_self, inner_zero_right]
  have h0 : ∑ i, ⟪B (Sum.inr (Sum.inl i)),
      (compression U V - compression U V ^ 2) (B (Sum.inr (Sum.inl i)))⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.sub_apply, hsq_apply, hB0 i, map_zero, sub_self, inner_zero_right]
  have hs : ∑ j, ⟪B (Sum.inr (Sum.inr j)),
      (compression U V - compression U V ^ 2) (B (Sum.inr (Sum.inr j)))⟫_ℝ =
      ∑ j, halmosEigenvalues U V j * (1 - halmosEigenvalues U V j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : (compression U V ^ 2) (B (Sum.inr (Sum.inr j))) =
        (halmosEigenvalues U V j ^ 2) • B (Sum.inr (Sum.inr j)) := by
      rw [hsq_apply, hBs j, map_smul, hBs j, smul_smul, sq]
    rw [LinearMap.sub_apply, hBs j, hsq, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, B.orthonormal.1, one_pow, mul_one, mul_one]
    ring
  rw [h1, h0, hs, zero_add, zero_add]

/-- Since $\lambda(1 - \lambda) \le 1/4$ for all $\lambda \in \mathbb{R}$,
$\mathrm{tr}(C - C^2) \le \frac{1}{4} \dim U_*$. -/
theorem trace_compression_sub_sq_le (U V : Submodule ℝ E) :
    LinearMap.trace ℝ U (compression U V - compression U V ^ 2) ≤
      (Module.finrank ℝ (halmosRemainder U V) : ℝ) / 4 := by
  rw [trace_compression_sub_sq_eq]
  calc
    ∑ j : Fin (Module.finrank ℝ (halmosRemainder U V)),
        halmosEigenvalues U V j * (1 - halmosEigenvalues U V j)
        ≤ ∑ _j : Fin (Module.finrank ℝ (halmosRemainder U V)), (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          nlinarith [sq_nonneg (halmosEigenvalues U V j - 1 / 2)]
    _ = (Module.finrank ℝ (halmosRemainder U V) : ℝ) / 4 := by
          simp [div_eq_mul_inv]

end Papers.arxiv_2609_23595

end
end
