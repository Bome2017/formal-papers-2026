module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.StarSubalgebra
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import Papers.arxiv_2609_37375.InfiniteProduct

/-!
# Quasi-Local $C^*$-Algebra, Local Register Operators, and Sector Superselection

This module constructs single-register bounded operators $B_{(m)}$ on von Neumann's complete
infinite tensor product $\mathcal{H}_{\mathrm{reg}}^{\otimes \infty}$, finite-prefix rank-one
transfer products, the quasi-local register $C^*$-algebra
$\mathfrak{A} = \bigotimes_{m \ge 1} \mathcal{B}(\mathcal{H}_{\mathrm{reg}})$, sector
invariance under $\mathfrak{A}$, and superselection across weakly inequivalent sectors for
Section 4 of Andrew Lesniewski, *"Consistent histories and the
ultrametric on infinite tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`), under standard
Lean axioms.

## Main declarations

* `sectorSiteOp`, `localRegisterOp`, `norm_localRegisterOp_le`, `localRegisterOp_comm`,
  `localRegisterOp_adjoint`, `localRegisterOp_star`: single-register $*$-homomorphic embeddings of
  $\mathcal{B}(\mathcal{H}_{\mathrm{reg}})$ into
  $\mathcal{B}(\mathcal{H}_{\mathrm{reg}}^{\otimes \infty})$.
* `updateRecordSeq`, `localRegisterOp_infiniteProductVec_of_eq_smul`,
  `inner_infiniteProductVec_localRegisterOp_self`, `rankOneProj`, `prefixTransferProd`,
  `prefixRankOneProd`, `norm_prefixRankOneProd_infiniteProductVec`, `star_prefixRankOneProd`:
  action of local operators and prefix rank-one products on product vectors.
* `quasiLocalAlgebra`, `isClosed_quasiLocalAlgebra`, `quasiLocalAlgebra_mapsTo_of_localRegisterOp`,
  `quasiLocalAlgebra_mapsTo_sectorSubspace`, `superselection_of_not_strongEquiv`,
  `superselection_of_not_weakEquiv`: the quasi-local $C^*$-algebra, sector invariance, and
  superselection across distinct weak equivalence classes.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ENNReal ComplexInnerProductSpace BigOperators Topology TensorProduct lp

universe u

section QuasiLocal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def sectorSiteLevel (R₀ : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H) (N : ℕ) :
    IteratedRegister H N →L[ℂ] IncompleteSector R₀ :=
  (embedIterated R₀ (max N (m + 1))).toContinuousLinearMap.comp
    ((iteratedSiteOp m B (max N (m + 1))).comp
      (towerEmbed R₀ (le_max_left N (m + 1))).toContinuousLinearMap)

private theorem sectorSiteLevel_bound (R₀ : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H) (N : ℕ)
    (x : IteratedRegister H N) : ‖sectorSiteLevel R₀ m B N x‖ ≤ ‖B‖ * ‖x‖ := by
  let K := max N (m + 1)
  have hm : m < K := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right N (m + 1))
  change ‖embedIterated R₀ K (iteratedSiteOp m B K (towerEmbed R₀ (le_max_left N (m + 1)) x))‖ ≤
    ‖B‖ * ‖x‖
  rw [(embedIterated R₀ K).norm_map]
  exact ((iteratedSiteOp m B K).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (norm_iteratedSiteOp_le hm B) (norm_nonneg _)).trans
      (by rw [norm_towerEmbed]))

private theorem sectorSiteLevel_step (R₀ : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H) (N : ℕ)
    (x : IteratedRegister H N) :
    sectorSiteLevel R₀ m B (N + 1) (stepEmbed R₀ N x) = sectorSiteLevel R₀ m B N x := by
  let K₁ := max N (m + 1); let K₂ := max (N + 1) (m + 1)
  have hK : K₁ ≤ K₂ := max_le_max_right (m + 1) (Nat.le_succ N)
  have hm₁ : m < K₁ := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right N (m + 1))
  change embedIterated R₀ K₂
      (iteratedSiteOp m B K₂ (towerEmbed R₀ (le_max_left (N + 1) (m + 1)) (stepEmbed R₀ N x))) =
    embedIterated R₀ K₁ (iteratedSiteOp m B K₁ (towerEmbed R₀ (le_max_left N (m + 1)) x))
  have hs : stepEmbed R₀ N x = towerEmbed R₀ (Nat.le_succ N) x := by
    rw [towerEmbed_succ_apply R₀ (le_refl N), towerEmbed_refl, LinearIsometry.id_apply,
      stepEmbed_apply]
  rw [hs, towerEmbed_comp_apply, ← towerEmbed_comp_apply R₀ (le_max_left N (m + 1)) hK,
    iteratedSiteOp_towerEmbed R₀ hm₁ hK B, embedIterated_towerEmbed_apply]

/-- Continuous linear action of a single-site operator $B$ at register $m$ on
`IncompleteSector R₀`. -/
noncomputable def sectorSiteOp (R₀ : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H) :
    IncompleteSector R₀ →L[ℂ] IncompleteSector R₀ :=
  liftTowerCLM R₀ (sectorSiteLevel R₀ m B) ‖B‖ (sectorSiteLevel_bound R₀ m B)
    (sectorSiteLevel_step R₀ m B)

@[simp] theorem sectorSiteOp_embedIterated_of_lt (R₀ : RecordSeq H) {m N : ℕ} (hm : m < N)
    (B : H →L[ℂ] H) (x : IteratedRegister H N) :
    sectorSiteOp R₀ m B (embedIterated R₀ N x) = embedIterated R₀ N (iteratedSiteOp m B N x) := by
  rw [sectorSiteOp, liftTowerCLM_embedIterated]
  change embedIterated R₀ (max N (m + 1))
      (iteratedSiteOp m B (max N (m + 1)) (towerEmbed R₀ (le_max_left N (m + 1)) x)) = _
  rw [iteratedSiteOp_towerEmbed R₀ hm (le_max_left N (m + 1)) B x, embedIterated_towerEmbed_apply]

theorem norm_sectorSiteOp_le (R₀ : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H) :
    ‖sectorSiteOp R₀ m B‖ ≤ ‖B‖ := norm_liftTowerCLM_le R₀ _ (norm_nonneg B) _ _

theorem sectorSiteOp_one (R₀ : RecordSeq H) (m : ℕ) :
    sectorSiteOp R₀ m (1 : H →L[ℂ] H) = 1 := by
  refine IncompleteSector.clm_ext_of_ge R₀ (m + 1) fun N hN x => ?_
  rw [sectorSiteOp_embedIterated_of_lt R₀ (Nat.lt_of_succ_le hN),
    iteratedSiteOp_one (Nat.lt_of_succ_le hN)]; rfl

theorem sectorSiteOp_mul (R₀ : RecordSeq H) (m : ℕ) (B₁ B₂ : H →L[ℂ] H) :
    sectorSiteOp R₀ m (B₁ * B₂) = sectorSiteOp R₀ m B₁ * sectorSiteOp R₀ m B₂ := by
  refine IncompleteSector.clm_ext_of_ge R₀ (m + 1) fun N hN x => ?_
  have hm : m < N := Nat.lt_of_succ_le hN
  change sectorSiteOp R₀ m (B₁ * B₂) (embedIterated R₀ N x) =
    sectorSiteOp R₀ m B₁ (sectorSiteOp R₀ m B₂ (embedIterated R₀ N x))
  rw [sectorSiteOp_embedIterated_of_lt R₀ hm, sectorSiteOp_embedIterated_of_lt R₀ hm,
    sectorSiteOp_embedIterated_of_lt R₀ hm, iteratedSiteOp_mul hm]; rfl

theorem sectorSiteOp_add (R₀ : RecordSeq H) (m : ℕ) (B₁ B₂ : H →L[ℂ] H) :
    sectorSiteOp R₀ m (B₁ + B₂) = sectorSiteOp R₀ m B₁ + sectorSiteOp R₀ m B₂ := by
  refine IncompleteSector.clm_ext_of_ge R₀ (m + 1) fun N hN x => ?_
  have hm : m < N := Nat.lt_of_succ_le hN
  rw [add_apply, sectorSiteOp_embedIterated_of_lt R₀ hm, sectorSiteOp_embedIterated_of_lt R₀ hm,
    sectorSiteOp_embedIterated_of_lt R₀ hm, iteratedSiteOp_add hm, add_apply, map_add]

theorem sectorSiteOp_smul (R₀ : RecordSeq H) (m : ℕ) (c : ℂ) (B : H →L[ℂ] H) :
    sectorSiteOp R₀ m (c • B) = c • sectorSiteOp R₀ m B := by
  refine IncompleteSector.clm_ext_of_ge R₀ (m + 1) fun N hN x => ?_
  have hm : m < N := Nat.lt_of_succ_le hN
  rw [smul_apply, sectorSiteOp_embedIterated_of_lt R₀ hm,
    sectorSiteOp_embedIterated_of_lt R₀ hm, iteratedSiteOp_smul hm, smul_apply, map_smul]

theorem sectorSiteOp_comm (R₀ : RecordSeq H) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) (B₁ B₂ : H →L[ℂ] H) :
    sectorSiteOp R₀ m₁ B₁ * sectorSiteOp R₀ m₂ B₂ =
      sectorSiteOp R₀ m₂ B₂ * sectorSiteOp R₀ m₁ B₁ := by
  refine IncompleteSector.clm_ext_of_ge R₀ (max m₁ m₂ + 1) fun N hN x => ?_
  have hm₁ : m₁ < N := lt_of_le_of_lt (le_max_left m₁ m₂) (Nat.lt_of_succ_le hN)
  have hm₂ : m₂ < N := lt_of_le_of_lt (le_max_right m₁ m₂) (Nat.lt_of_succ_le hN)
  change sectorSiteOp R₀ m₁ B₁ (sectorSiteOp R₀ m₂ B₂ (embedIterated R₀ N x)) =
    sectorSiteOp R₀ m₂ B₂ (sectorSiteOp R₀ m₁ B₁ (embedIterated R₀ N x))
  rw [sectorSiteOp_embedIterated_of_lt R₀ hm₂, sectorSiteOp_embedIterated_of_lt R₀ hm₁,
    sectorSiteOp_embedIterated_of_lt R₀ hm₁, sectorSiteOp_embedIterated_of_lt R₀ hm₂]
  exact congrArg (embedIterated R₀ N) (DFunLike.congr_fun (iteratedSiteOp_comm hne B₁ B₂ N) x)

theorem sectorSiteOp_adjoint [CompleteSpace H] (R₀ : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (sectorSiteOp R₀ m B) =
      sectorSiteOp R₀ m (ContinuousLinearMap.adjoint B) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  refine IncompleteSector.forall_of_closed_ge R₀ (m + 1)
    (isClosed_eq ((sectorSiteOp R₀ m (ContinuousLinearMap.adjoint B)).continuous.inner
      continuous_const) (continuous_id.inner continuous_const))
    (fun N₁ hN₁ x₁ => IncompleteSector.forall_of_closed_ge R₀ (m + 1)
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (sectorSiteOp R₀ m B).continuous))
      (fun N₂ _ x₂ => ?_) v) u
  let K := max N₁ N₂
  have hmK : m < K := lt_of_lt_of_le (Nat.lt_of_succ_le hN₁) (le_max_left N₁ N₂)
  change ⟪sectorSiteOp R₀ m (ContinuousLinearMap.adjoint B) (embedIterated R₀ N₁ x₁),
      embedIterated R₀ N₂ x₂⟫ =
    ⟪embedIterated R₀ N₁ x₁, sectorSiteOp R₀ m B (embedIterated R₀ N₂ x₂)⟫
  rw [← embedIterated_towerEmbed_apply R₀ (le_max_left N₁ N₂) x₁,
    ← embedIterated_towerEmbed_apply R₀ (le_max_right N₁ N₂) x₂,
    sectorSiteOp_embedIterated_of_lt R₀ hmK, sectorSiteOp_embedIterated_of_lt R₀ hmK,
    (embedIterated R₀ K).inner_map_map, (embedIterated R₀ K).inner_map_map,
    inner_iteratedSiteOp_adjoint]

/-- Single-register bounded operator $B_{(m)} \in
\mathcal{B}(\mathcal{H}_{\mathrm{reg}}^{\otimes \infty})$ acting coordinatewise across strong
equivalence sectors. -/
noncomputable def localRegisterOp (m : ℕ) (B : H →L[ℂ] H) :
    InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H :=
  lp.mapCLM 2 (fun c : StrongEquivClass H => sectorSiteOp (Quotient.out c) m B)
    (norm_nonneg B) (fun c => norm_sectorSiteOp_le (Quotient.out c) m B)

@[simp] theorem localRegisterOp_apply (m : ℕ) (B : H →L[ℂ] H) (Φ : InfiniteTensorSpace H)
    (c : StrongEquivClass H) :
    localRegisterOp m B Φ c = sectorSiteOp (Quotient.out c) m B (Φ c) := by
  rw [localRegisterOp]
  have h := DFunLike.congr_fun
    (lp.evalCLM_comp_mapCLM (𝕜 := ℂ) (p := 2)
      (fun c' : StrongEquivClass H => sectorSiteOp (Quotient.out c') m B)
      (norm_nonneg B) (fun c' => norm_sectorSiteOp_le (Quotient.out c') m B) c) Φ
  simpa only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply] using h

theorem localRegisterOp_single (m : ℕ) (B : H →L[ℂ] H)
    (c : StrongEquivClass H) [DecidableEq (StrongEquivClass H)]
    (w : IncompleteSector (Quotient.out c)) :
    localRegisterOp m B (lp.single 2 c w) = lp.single 2 c (sectorSiteOp (Quotient.out c) m B w) :=
  lp.mapCLM_single (fun c' : StrongEquivClass H => sectorSiteOp (Quotient.out c') m B)
    (norm_nonneg B) (fun c' => norm_sectorSiteOp_le (Quotient.out c') m B) c w

theorem norm_localRegisterOp_le (m : ℕ) (B : H →L[ℂ] H) : ‖localRegisterOp m B‖ ≤ ‖B‖ := by
  by_cases hne : Nonempty (StrongEquivClass H)
  · have := hne; rw [localRegisterOp, lp.norm_mapCLM]
    exact ciSup_le fun c => norm_sectorSiteOp_le (Quotient.out c) m B
  · have : IsEmpty (StrongEquivClass H) := not_nonempty_iff.mp hne
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun Φ => ?_
    rw [show localRegisterOp m B Φ = 0 by
        apply lp.ext; funext c; exact IsEmpty.elim inferInstance c,
      norm_zero]
    positivity

theorem localRegisterOp_one (m : ℕ) : localRegisterOp m (1 : H →L[ℂ] H) = 1 :=
  ContinuousLinearMap.ext fun Φ => by apply lp.ext; funext c; simp [sectorSiteOp_one]

theorem localRegisterOp_mul (m : ℕ) (B₁ B₂ : H →L[ℂ] H) :
    localRegisterOp m (B₁ * B₂) = localRegisterOp m B₁ * localRegisterOp m B₂ :=
  ContinuousLinearMap.ext fun Φ => by apply lp.ext; funext c; simp [sectorSiteOp_mul]

theorem localRegisterOp_add (m : ℕ) (B₁ B₂ : H →L[ℂ] H) :
    localRegisterOp m (B₁ + B₂) = localRegisterOp m B₁ + localRegisterOp m B₂ :=
  ContinuousLinearMap.ext fun Φ => by apply lp.ext; funext c; simp [sectorSiteOp_add]

theorem localRegisterOp_smul (m : ℕ) (z : ℂ) (B : H →L[ℂ] H) :
    localRegisterOp m (z • B) = z • localRegisterOp m B :=
  ContinuousLinearMap.ext fun Φ => by apply lp.ext; funext c; simp [sectorSiteOp_smul]

theorem localRegisterOp_comm {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) (B₁ B₂ : H →L[ℂ] H) :
    localRegisterOp m₁ B₁ * localRegisterOp m₂ B₂ =
      localRegisterOp m₂ B₂ * localRegisterOp m₁ B₁ :=
  ContinuousLinearMap.ext fun Φ => by
    apply lp.ext; funext c
    simpa using DFunLike.congr_fun (sectorSiteOp_comm (Quotient.out c) hne B₁ B₂) (Φ c)

theorem localRegisterOp_commute {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) (B₁ B₂ : H →L[ℂ] H) :
    Commute (localRegisterOp m₁ B₁) (localRegisterOp m₂ B₂) := localRegisterOp_comm hne B₁ B₂

theorem localRegisterOp_adjoint [CompleteSpace H] (m : ℕ) (B : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (localRegisterOp m B) =
      localRegisterOp m (ContinuousLinearMap.adjoint B) := by
  have hadj := lp.adjoint_mapCLM
    (fun c : StrongEquivClass H => sectorSiteOp (Quotient.out c) m B)
    (norm_nonneg B) (fun c => norm_sectorSiteOp_le (Quotient.out c) m B)
    (norm_nonneg (ContinuousLinearMap.adjoint B)) (fun c => by
      rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]
      exact norm_sectorSiteOp_le (Quotient.out c) m B)
  rw [localRegisterOp, hadj, localRegisterOp]
  apply lp.mapCLM_congr; ext c w : 2; rw [sectorSiteOp_adjoint]

theorem localRegisterOp_star [CompleteSpace H] (m : ℕ) (B : H →L[ℂ] H) :
    star (localRegisterOp m B) = localRegisterOp m (star B) := localRegisterOp_adjoint m B

/-! ### Action of Local Operators and Rank-One Products on Product Vectors -/

/-- Update a single register of a `RecordSeq` with a new unit vector. -/
@[expose] def updateRecordSeq (R : RecordSeq H) (m : ℕ) (v : H) (hv : ‖v‖ = 1) : RecordSeq H where
  vec k := Function.update R.vec m v k
  norm_vec k := by by_cases hk : k = m <;> simp [hk, hv, R.norm_vec k]

@[simp] theorem updateRecordSeq_vec (R : RecordSeq H) (m : ℕ) (v : H) (hv : ‖v‖ = 1) (k : ℕ) :
    (updateRecordSeq R m v hv).vec k = Function.update R.vec m v k := rfl

theorem strongEquiv_updateRecordSeq (R : RecordSeq H) (m : ℕ) (v : H) (hv : ‖v‖ = 1) :
    StrongEquiv (updateRecordSeq R m v hv) R := by
  rw [strongEquiv_iff]; refine summable_of_ne_finset_zero (s := {m}) fun k hk => ?_
  rw [updateRecordSeq_vec, Function.update_of_ne (Finset.notMem_singleton.mp hk),
    inner_self_eq_norm_sq_to_K, R.norm_vec k]; simp

private theorem iteratedVec_update_smul (w : ℕ → H) {m N : ℕ} (hm : m < N) (z : ℂ) (v : H) :
    iteratedVec (Function.update w m (z • v)) N = z • iteratedVec (Function.update w m v) N := by
  induction N with
  | zero => exact (Nat.not_lt_zero m hm).elim
  | succ N ih =>
    by_cases hEq : m = N
    · subst hEq; rw [iteratedVec_succ, iteratedVec_succ,
        iteratedVec_congr fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) _ _,
        iteratedVec_congr fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) _ _]
      change iteratedVec w m ⊗ₜ[ℂ] Function.update w m (z • v) m =
        z • (iteratedVec w m ⊗ₜ[ℂ] Function.update w m v m)
      simp [TensorProduct.tmul_smul]
    · have hmN : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hEq
      rw [iteratedVec_succ, iteratedVec_succ, ih hmN,
        Function.update_of_ne (Ne.symm hEq), Function.update_of_ne (Ne.symm hEq)]
      exact ((TensorProduct.mk ℂ (IteratedRegister H N) H).flip (w N)).map_smul
        z (iteratedVec (Function.update w m v) N)

/-- If $B r_m = z v$ with $\|v\| = 1$, then $B_{(m)} \bigotimes_k r_k = z \bigotimes_k r'_k$ where
$r'_m = v$ and $r'_k = r_k$ for $k \neq m$. -/
theorem localRegisterOp_infiniteProductVec_of_eq_smul (R : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H)
    {z : ℂ} {v : H} (hv : ‖v‖ = 1) (hB : B (R.vec m) = z • v) :
    localRegisterOp m B (infiniteProductVec R) =
      z • infiniteProductVec (updateRecordSeq R m v hv) := by
  classical
  let c : StrongEquivClass H := Quotient.mk (strongEquivSetoid H) R
  let R₀ := Quotient.out c; let R' := updateRecordSeq R m v hv
  have hR'R : StrongEquiv R' R := strongEquiv_updateRecordSeq R m v hv
  have hc' : (Quotient.mk (strongEquivSetoid H) R' : StrongEquivClass H) = c := Quotient.sound hR'R
  have hRR₀ : StrongEquiv R R₀ := strongEquiv_out R
  have hR'R₀ : StrongEquiv R' R₀ := strongEquiv_trans hR'R hRR₀
  rw [infiniteProductVec_eq_single_of_mk_eq (c := c) rfl hRR₀,
    infiniteProductVec_eq_single_of_mk_eq hc' hR'R₀, localRegisterOp_single, ← lp.single_smul]
  congr 1
  refine tendsto_nhds_unique
    ((sectorSiteOp R₀ m B).continuous.tendsto _ |>.comp (tendsto_approxProductVec R₀ hRR₀))
    (((tendsto_approxProductVec R₀ hR'R₀).const_smul z).congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop m] with N hmN
  dsimp only [Function.comp_apply]
  rw [approxProductVec_def R₀ R' N, approxProductVec_def R₀ R N,
    sectorSiteOp_embedIterated_of_lt R₀ hmN, iteratedSiteOp_apply_iteratedVec m B R.vec hmN, hB,
    iteratedVec_update_smul R.vec hmN z v, map_smul]; rfl

/-- Diagonal matrix element of a single-register operator on a product vector:
$\langle \bigotimes_k r_k, B_{(m)} \bigotimes_k r_k\rangle = \langle r_m, B r_m\rangle$. -/
theorem inner_infiniteProductVec_localRegisterOp_self (R : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H) :
    ⟪infiniteProductVec R, localRegisterOp m B (infiniteProductVec R)⟫ =
      ⟪R.vec m, B (R.vec m)⟫ := by
  by_cases h0 : B (R.vec m) = 0
  · rw [localRegisterOp_infiniteProductVec_of_eq_smul R m B (R.norm_vec m)
      (by rw [h0, zero_smul] : B (R.vec m) = (0 : ℂ) • R.vec m),
      zero_smul, h0, inner_zero_right, inner_zero_right]
  · have hnorm : ‖B (R.vec m)‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    let zc : ℂ := (‖B (R.vec m)‖ : ℂ)
    have hzc : zc ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    let v : H := zc⁻¹ • B (R.vec m)
    have hv : ‖v‖ = 1 := by
      dsimp [v, zc]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hnorm]
    have hB : B (R.vec m) = zc • v := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hzc, one_smul]
    let R' := updateRecordSeq R m v hv
    rw [localRegisterOp_infiniteProductVec_of_eq_smul R m B hv hB, inner_smul_right]
    have htend := tendsto_inner_infiniteProductVec_of_strongEquiv
      (strongEquiv_symm (strongEquiv_updateRecordSeq R m v hv))
    have hev : (fun N => ∏ k ∈ Finset.range N, ⟪R.vec k, R'.vec k⟫) =ᶠ[atTop]
        fun _ => ⟪R.vec m, v⟫ := by
      filter_upwards [Filter.eventually_gt_atTop m] with N hmN
      rw [← Finset.mul_prod_erase (Finset.range N) (fun k => ⟪R.vec k, R'.vec k⟫)
        (Finset.mem_range.mpr hmN)]
      have h1 : (∏ k ∈ (Finset.range N).erase m, ⟪R.vec k, R'.vec k⟫) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hvec : R'.vec k = R.vec k := by
            simp [R', Function.update_of_ne (Finset.mem_erase.mp hk).1]
          rw [hvec, inner_self_eq_norm_sq_to_K, R.norm_vec k]; simp
      rw [h1, mul_one, show R'.vec m = v by simp [R']]
    rw [tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)]
    conv_rhs => rw [hB, inner_smul_right]

/-- Rank-one projection $P_u(\psi) = \langle u, \psi\rangle u$ associated with $u \in H$. -/
@[expose] noncomputable def rankOneProj (u : H) : H →L[ℂ] H := InnerProductSpace.rankOne ℂ u u

@[simp] theorem rankOneProj_apply (u ψ : H) : rankOneProj u ψ = ⟪u, ψ⟫ • u :=
  InnerProductSpace.rankOne_apply u u ψ

theorem adjoint_rankOne [CompleteSpace H] (u v : H) :
    ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ u v) =
      InnerProductSpace.rankOne ℂ v u := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [InnerProductSpace.inner_left_rankOne_apply, InnerProductSpace.inner_right_rankOne_apply,
    mul_comm]

theorem rankOneProj_adjoint [CompleteSpace H] (u : H) :
    ContinuousLinearMap.adjoint (rankOneProj u) = rankOneProj u := adjoint_rankOne u u

/-- Prefix product $\prod_{m < N} (\ket{r_{1, m}}\bra{r_{2, m}})_{(m)}$ of rank-one single-site
transfer operators on the first $N$ registers. -/
noncomputable def prefixTransferProd (R₁ R₂ : RecordSeq H) :
    ℕ → (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)
  | 0 => 1
  | N + 1 => localRegisterOp N (InnerProductSpace.rankOne ℂ (R₁.vec N) (R₂.vec N)) *
      prefixTransferProd R₁ R₂ N

@[simp] theorem prefixTransferProd_zero (R₁ R₂ : RecordSeq H) :
    prefixTransferProd R₁ R₂ 0 = 1 := by
  rw [prefixTransferProd]

@[simp] theorem prefixTransferProd_succ (R₁ R₂ : RecordSeq H) (N : ℕ) :
    prefixTransferProd R₁ R₂ (N + 1) =
      localRegisterOp N (InnerProductSpace.rankOne ℂ (R₁.vec N) (R₂.vec N)) *
        prefixTransferProd R₁ R₂ N := by
  rw [prefixTransferProd]

theorem norm_prefixTransferProd_le_one (R₁ R₂ : RecordSeq H) (N : ℕ) :
    ‖prefixTransferProd R₁ R₂ N‖ ≤ 1 := by
  induction N with
  | zero => rw [prefixTransferProd_zero]; exact ContinuousLinearMap.norm_id_le
  | succ N ih =>
    rw [prefixTransferProd_succ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hloc :
        ‖localRegisterOp N (InnerProductSpace.rankOne ℂ (R₁.vec N) (R₂.vec N))‖ ≤ 1 := by
      refine (norm_localRegisterOp_le N _).trans ?_
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [InnerProductSpace.rankOne_apply, norm_smul, R₁.norm_vec N, mul_one, one_mul]
        exact (norm_inner_le_norm (R₂.vec N) x).trans (by rw [R₂.norm_vec N, one_mul])
    exact (mul_le_mul hloc ih (norm_nonneg _) zero_le_one).trans (by norm_num)

/-- Prefix product $\prod_{m < N} (\ket{r_{1, m}}\bra{r_{1, m}})_{(m)}$ of single-site rank-one
projections onto $R_1$. -/
noncomputable def prefixRankOneProd (R₁ : RecordSeq H) (N : ℕ) :
    InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H := prefixTransferProd R₁ R₁ N

theorem prefixRankOneProd_eq (R₁ : RecordSeq H) (N : ℕ) :
    prefixRankOneProd R₁ N = prefixTransferProd R₁ R₁ N := by
  unfold prefixRankOneProd; rfl

theorem norm_prefixRankOneProd_le_one (R₁ : RecordSeq H) (N : ℕ) :
    ‖prefixRankOneProd R₁ N‖ ≤ 1 :=
  norm_prefixTransferProd_le_one R₁ R₁ N

private theorem recordSeq_eq {R₁ R₂ : RecordSeq H} (h : R₁.vec = R₂.vec) : R₁ = R₂ := by
  cases R₁; cases R₂; dsimp at h; subst h; rfl

theorem prefixTransferProd_infiniteProductVec (R₁ R₂ R₃ : RecordSeq H) (N : ℕ) :
    prefixTransferProd R₁ R₂ N (infiniteProductVec R₃) =
      (∏ m ∈ Finset.range N, ⟪R₂.vec m, R₃.vec m⟫) •
        infiniteProductVec (spliceRecordSeq R₁ R₃ N) := by
  induction N with
  | zero =>
    rw [prefixTransferProd, Finset.range_zero, Finset.prod_empty, one_smul,
      spliceRecordSeq_zero]; rfl
  | succ N ih =>
    change localRegisterOp N (InnerProductSpace.rankOne ℂ (R₁.vec N) (R₂.vec N))
        (prefixTransferProd R₁ R₂ N (infiniteProductVec R₃)) = _
    rw [ih, map_smul]
    have hB : InnerProductSpace.rankOne ℂ (R₁.vec N) (R₂.vec N)
        ((spliceRecordSeq R₁ R₃ N).vec N) = ⟪R₂.vec N, R₃.vec N⟫ • R₁.vec N := by
      rw [spliceRecordSeq_vec_of_ge R₁ R₃ (le_refl N), InnerProductSpace.rankOne_apply]
    rw [localRegisterOp_infiniteProductVec_of_eq_smul _ N _ (R₁.norm_vec N) hB, smul_smul,
      Finset.prod_range_succ]
    refine congrArg (fun S => _ • infiniteProductVec S) (recordSeq_eq (funext fun k => ?_))
    rw [updateRecordSeq_vec]
    by_cases hk : k = N
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      by_cases hlt : k < N
      · rw [spliceRecordSeq_vec_of_lt R₁ R₃ hlt,
          spliceRecordSeq_vec_of_lt R₁ R₃ (Nat.lt_succ_of_lt hlt)]
      · rw [spliceRecordSeq_vec_of_ge R₁ R₃ (not_lt.mp hlt), spliceRecordSeq_vec_of_ge R₁ R₃
          (Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hk)))]

theorem prefixTransferProd_infiniteProductVec_self (R' R : RecordSeq H) (N : ℕ) :
    prefixTransferProd R' R N (infiniteProductVec R) =
      infiniteProductVec (spliceRecordSeq R' R N) := by
  rw [prefixTransferProd_infiniteProductVec,
    Finset.prod_eq_one (fun m _ => by rw [inner_self_eq_norm_sq_to_K, R.norm_vec m]; simp),
    one_smul]

theorem norm_prefixRankOneProd_infiniteProductVec (R₁ R₂ : RecordSeq H) (N : ℕ) :
    ‖prefixRankOneProd R₁ N (infiniteProductVec R₂)‖ = partialOverlapProd R₁ R₂ N := by
  rw [prefixRankOneProd, prefixTransferProd_infiniteProductVec, norm_smul,
    norm_infiniteProductVec, mul_one, norm_prod]; rfl

@[simp] theorem prefixRankOneProd_infiniteProductVec_self (R₁ : RecordSeq H) (N : ℕ) :
    prefixRankOneProd R₁ N (infiniteProductVec R₁) = infiniteProductVec R₁ := by
  rw [prefixRankOneProd, prefixTransferProd_infiniteProductVec_self, spliceRecordSeq_self]

theorem localRegisterOp_comm_prefixTransferProd {m N : ℕ} (hm : N ≤ m) (B : H →L[ℂ] H)
    (R₁ R₂ : RecordSeq H) : Commute (localRegisterOp m B) (prefixTransferProd R₁ R₂ N) := by
  induction N with
  | zero => exact Commute.one_right _
  | succ N ih => exact (localRegisterOp_commute (by omega) B _).mul_right (ih (by omega))

theorem star_prefixRankOneProd [CompleteSpace H] (R₁ : RecordSeq H) (N : ℕ) :
    star (prefixRankOneProd R₁ N) = prefixRankOneProd R₁ N := by
  unfold prefixRankOneProd
  induction N with
  | zero => simp [prefixTransferProd]
  | succ N ih =>
    simp only [prefixTransferProd, star_mul, ih]
    change prefixTransferProd R₁ R₁ N * star (localRegisterOp N (rankOneProj (R₁.vec N))) =
      localRegisterOp N (rankOneProj (R₁.vec N)) * prefixTransferProd R₁ R₁ N
    rw [localRegisterOp_star, ContinuousLinearMap.star_eq_adjoint, rankOneProj_adjoint]
    exact (localRegisterOp_comm_prefixTransferProd (le_refl N) _ R₁ R₁).symm

/-! ### The Quasi-Local $C^*$-Algebra, Sector Invariance, and Superselection -/

variable (H) in
/-- The quasi-local register $C^*$-algebra
$\mathfrak{A} = \bigotimes_{m \ge 1} \mathcal{B}(\mathcal{H}_{\mathrm{reg}})$, defined as the
operator-norm topological closure of the $*$-subalgebra generated by all single-register
operators. -/
@[expose] noncomputable def quasiLocalAlgebra :
    StarSubalgebra ℂ (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H) :=
  (StarAlgebra.adjoin ℂ
    {A | ∃ (m : ℕ) (B : H →L[ℂ] H), A = localRegisterOp m B}).topologicalClosure

theorem quasiLocalAlgebra_def :
    quasiLocalAlgebra H = (StarAlgebra.adjoin ℂ
      {A | ∃ (m : ℕ) (B : H →L[ℂ] H), A = localRegisterOp m B}).topologicalClosure := by
  unfold quasiLocalAlgebra; rfl

theorem isClosed_quasiLocalAlgebra :
    IsClosed (quasiLocalAlgebra H : Set (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

noncomputable instance instIsClosedQuasiLocalAlgebra :
    IsClosed (quasiLocalAlgebra H : Set (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)) :=
  isClosed_quasiLocalAlgebra

noncomputable instance instCStarAlgebraQuasiLocalAlgebra :
    CStarAlgebra (quasiLocalAlgebra H) :=
  inferInstance

noncomputable instance instPartialOrderQuasiLocalAlgebra :
    PartialOrder (quasiLocalAlgebra H) :=
  CStarAlgebra.spectralOrder _

noncomputable instance instStarOrderedRingQuasiLocalAlgebra :
    StarOrderedRing (quasiLocalAlgebra H) :=
  CStarAlgebra.spectralOrderedRing _

theorem localRegisterOp_mem_quasiLocalAlgebra (m : ℕ) (B : H →L[ℂ] H) :
    localRegisterOp m B ∈ quasiLocalAlgebra H :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨m, B, rfl⟩)

theorem prefixTransferProd_mem_quasiLocalAlgebra (R₁ R₂ : RecordSeq H)
    (N : ℕ) : prefixTransferProd R₁ R₂ N ∈ quasiLocalAlgebra H := by
  induction N with
  | zero => exact (quasiLocalAlgebra H).one_mem
  | succ N ih => exact (quasiLocalAlgebra H).mul_mem (localRegisterOp_mem_quasiLocalAlgebra N _) ih

theorem prefixRankOneProd_mem_quasiLocalAlgebra (R₁ : RecordSeq H) (N : ℕ) :
    prefixRankOneProd R₁ N ∈ quasiLocalAlgebra H :=
  prefixTransferProd_mem_quasiLocalAlgebra R₁ R₁ N

private def biInvariantStarSubalgebra
    (M : Submodule ℂ (InfiniteTensorSpace H)) :
    StarSubalgebra ℂ (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H) where
  carrier := {A | (∀ Φ ∈ M, A Φ ∈ M) ∧ (∀ Φ ∈ M, (star A) Φ ∈ M)}
  mul_mem' h₁ h₂ := ⟨fun Φ hΦ => h₁.1 _ (h₂.1 Φ hΦ),
    fun Φ hΦ => by rw [star_mul]; exact h₂.2 _ (h₁.2 Φ hΦ)⟩
  one_mem' := ⟨fun _ hΦ => hΦ, fun _ hΦ => by rw [star_one]; exact hΦ⟩
  add_mem' h₁ h₂ := ⟨fun Φ hΦ => M.add_mem (h₁.1 Φ hΦ) (h₂.1 Φ hΦ),
    fun Φ hΦ => by rw [star_add]; exact M.add_mem (h₁.2 Φ hΦ) (h₂.2 Φ hΦ)⟩
  zero_mem' := ⟨fun _ _ => M.zero_mem, fun Φ hΦ => by
    change (star (0 : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)) Φ ∈ M
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero, zero_apply]
    exact M.zero_mem⟩
  algebraMap_mem' z := ⟨fun Φ hΦ => M.smul_mem z hΦ, fun Φ hΦ => by
    change (star (algebraMap ℂ (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H) z)) Φ ∈ M
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]; exact M.smul_mem (star z) hΦ⟩
  star_mem' hA := ⟨hA.2, fun Φ hΦ => by rw [star_star]; exact hA.1 Φ hΦ⟩

private theorem isClosed_biInvariantStarSubalgebra
    {M : Submodule ℂ (InfiniteTensorSpace H)} (hM : IsClosed (M : Set (InfiniteTensorSpace H))) :
    IsClosed (biInvariantStarSubalgebra M :
      Set (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)) := by
  have heq : (biInvariantStarSubalgebra M :
      Set (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)) =
      (⋂ (Φ : InfiniteTensorSpace H) (_ : Φ ∈ M), {A | A Φ ∈ M}) ∩
      (⋂ (Φ : InfiniteTensorSpace H) (_ : Φ ∈ M), {A | (star A) Φ ∈ M}) := by
    ext A; simp [biInvariantStarSubalgebra]
  rw [heq]; exact IsClosed.inter
    (isClosed_iInter fun Φ => isClosed_iInter fun _ =>
      hM.preimage (ContinuousLinearMap.apply ℂ (InfiniteTensorSpace H) Φ).continuous)
    (isClosed_iInter fun Φ => isClosed_iInter fun _ =>
      hM.preimage ((ContinuousLinearMap.apply ℂ (InfiniteTensorSpace H) Φ).continuous.comp
        continuous_star))

/-- Any closed subspace $M \subset \mathcal{H}_{\mathrm{reg}}^{\otimes \infty}$ invariant under all
single-register operators is invariant under the entire quasi-local $C^*$-algebra $\mathfrak{A}$. -/
theorem quasiLocalAlgebra_mapsTo_of_localRegisterOp [CompleteSpace H]
    {M : Submodule ℂ (InfiniteTensorSpace H)} (hM : IsClosed (M : Set (InfiniteTensorSpace H)))
    (hloc : ∀ (m : ℕ) (B : H →L[ℂ] H) ⦃Φ : InfiniteTensorSpace H⦄,
      Φ ∈ M → localRegisterOp m B Φ ∈ M)
    {A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H} (hA : A ∈ quasiLocalAlgebra H)
    {Φ : InfiniteTensorSpace H} (hΦ : Φ ∈ M) : A Φ ∈ M := by
  have hle : quasiLocalAlgebra H ≤ biInvariantStarSubalgebra M := by
    refine StarSubalgebra.topologicalClosure_minimal ?_ (isClosed_biInvariantStarSubalgebra hM)
    rw [StarAlgebra.adjoin_le_iff]; rintro _ ⟨m, B, rfl⟩
    refine ⟨fun Ψ hΨ => hloc m B hΨ, fun Ψ hΨ => ?_⟩
    rw [localRegisterOp_star]; exact hloc m (star B) hΨ
  exact (hle hA).1 Φ hΦ

theorem localRegisterOp_mapsTo_sectorSubspace (R : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H)
    {Φ : InfiniteTensorSpace H} (hΦ : Φ ∈ sectorSubspace R) :
    localRegisterOp m B Φ ∈ sectorSubspace R := by
  rw [mem_sectorSubspace_iff] at hΦ ⊢; intro c hc; rw [localRegisterOp_apply, hΦ c hc, map_zero]

/-- Every operator $A$ in the quasi-local $C^*$-algebra $\mathfrak{A}$ leaves each sector
$\mathcal{H}_R$ invariant. -/
theorem quasiLocalAlgebra_mapsTo_sectorSubspace [CompleteSpace H] (R : RecordSeq H)
    {A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H} (hA : A ∈ quasiLocalAlgebra H)
    {Φ : InfiniteTensorSpace H} (hΦ : Φ ∈ sectorSubspace R) : A Φ ∈ sectorSubspace R :=
  quasiLocalAlgebra_mapsTo_of_localRegisterOp (isClosed_sectorSubspace R)
    (fun m B _ h => localRegisterOp_mapsTo_sectorSubspace R m B h) hA hΦ

/-- Superselection across strongly inequivalent sectors: $\langle \Phi, A \Psi\rangle = 0$ for all
$A \in \mathfrak{A}$, $\Phi \in \mathcal{H}_R$, $\Psi \in \mathcal{H}_{R'}$. -/
theorem superselection_of_not_strongEquiv [CompleteSpace H] {R R' : RecordSeq H}
    (h : ¬ StrongEquiv R R') {A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H}
    (hA : A ∈ quasiLocalAlgebra H) {Φ Ψ : InfiniteTensorSpace H}
    (hΦ : Φ ∈ sectorSubspace R) (hΨ : Ψ ∈ sectorSubspace R') : ⟪Φ, A Ψ⟫ = 0 :=
  sectorSubspace_orthogonal_of_not_strongEquiv h hΦ
    (quasiLocalAlgebra_mapsTo_sectorSubspace R' hA hΨ)

/-- Superselection across weakly inequivalent sectors: for
$R \not\sim_w R'$, $\langle \Phi, A \Psi\rangle = 0$ for all $A \in \mathfrak{A}$,
$\Phi \in \mathcal{H}_R$, and $\Psi \in \mathcal{H}_{R'}$. -/
theorem superselection_of_not_weakEquiv [CompleteSpace H] {R R' : RecordSeq H}
    (h : ¬ WeakEquiv R R') {A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H}
    (hA : A ∈ quasiLocalAlgebra H) {Φ Ψ : InfiniteTensorSpace H}
    (hΦ : Φ ∈ sectorSubspace R) (hΨ : Ψ ∈ sectorSubspace R') : ⟪Φ, A Ψ⟫ = 0 :=
  superselection_of_not_strongEquiv (fun hs => h hs.weakEquiv) hA hΦ hΨ

end QuasiLocal
end Papers.arxiv_2609_37375
