module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Alexandros I. Papadopoulos,
   Petros Andreas Pantazopoulos, Antonios Lalas, Konstantinos Votis, Christos Liaskos,
   "Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing",
   arXiv:2608.04133 (v1), https://arxiv.org/abs/2608.04133. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04133.GeometricStructure
public import Papers.arxiv_2608_04133.ProblemReduction

/-!
# Integrated Sensing and Communication (ISAC) Framework (`arXiv:2608.04133v1`, Section 4 & 5.2)

Formalizes the RIS-assisted ISAC extension from Section 4 and the concrete
Section 5.2 ISAC benchmark from Gkekas et al., "Geometry-Informed Optimization of Binary RIS
Configurations for Communication and Sensing" (`arXiv:2608.04133v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_04133.SensingRegion`: 3D rectangular target search box
  `A = [xMin, xMax] × [yMin, yMax] × [zMin, zMax]` (Eq. (20)).
* `Papers.arxiv_2608_04133.ISACModel`, `ISACModel.targetTxChannel`, `ISACModel.targetRxChannel`,
  `ISACModel.directTargetVec`, `ISACModel.risTargetVec`, `ISACModel.expectedSensingSignal`,
  `ISACModel.sensingSignal`, `ISACModel.commSignal`, `ISACModel.isacTotalSignal`,
  `ISACModel.expectedTotalSignal`, `isacTotalSignal_sub_commSignal`: target-reflected channel
  vectors and superposition of sensing, communication, and noise components (Eqs. (21)–(24),
  (28)–(31)).
* `Papers.arxiv_2608_04133.RISPartition`, `combineConfig`, `ISACModel.effectiveLOSSignal`,
  `isac_comm_reduction_to_canonical`: partitioning RIS cells into communication subset `S₁` and
  sensing subset `S₂`, and reducing communication optimization on `S₁` to canonical homogeneous
  signed-vector norm maximization (Eqs. (25)–(26)).
* `Papers.arxiv_2608_04133.ISACModel.sensingTemplate`, `ISACModel.sensingConfidence`,
  `sensingConfidence_noiseless_at_realTarget`, `erratum2_sensingConfidence_ne_norm`,
  `sensingConfidence_argmax_iff_norm_argmax`, `ISACModel.sensingFixedOffset`,
  `expectedSensingSignal_combineConfig`, `isac_sensing_reduction_to_canonical`: target
  localization confidence `η` (Eq. (32)), correction of the missing target reflection factor `α` in
  Eq. (33) while preserving argmax equivalence when `0 < Re(α)`, and reduction of the
  sensing subproblem on `S₂` to canonical homogeneous form (Eqs. (34)–(36)).
* `Papers.arxiv_2608_04133.sec5SensingRegion`, `sec5ISACChannelModel`, `sec5ISACModel`:
  concrete Section 5.2 non-vacuity witness with proven non-vanishing target reflection channels.

## Source correspondence

* `main.tex` (`arXiv:2608.04133v1`), Section 4 (Sections 4.1–4.2, Fig. 2, Eqs. (20)–(36)):
  ISAC channel decomposition, RIS partitioning, communication and sensing subproblem reductions.
* `main.tex` (`arXiv:2608.04133v1`), Section 5.2 ("ISAC Evaluation", Eq. (37)):
  concrete `8 × 8` RIS, `1 × 3` SIMO geometry, sensing box, and `α = 0.8`.

## Formalization notes

* Section 4.2, Eq. (33): writes `η = ‖r_{exp,sen}‖` at `ψ_t = ψ_{real}` with `w = 0`, omitting the
  target reflection factor `α` from `r_{sen} = α • r_{exp,sen}`. Formalized in
  `erratum2_sensingConfidence_ne_norm` and `sensingConfidence_argmax_iff_norm_argmax`.
-/

@[expose] public section

namespace Papers.arxiv_2608_04133

open scoped InnerProductSpace

/-! ### Sensing Region `A` (Eq. (20)) -/

/-- Three-dimensional rectangular sensing region
`A = [xMin, xMax] × [yMin, yMax] × [zMin, zMax]`. -/
@[ext]
structure SensingRegion where
  /-- Lower `x`-coordinate bound `x_min`. -/
  xMin : ℝ
  /-- Upper `x`-coordinate bound `x_max`. -/
  xMax : ℝ
  /-- Lower `y`-coordinate bound `y_min`. -/
  yMin : ℝ
  /-- Upper `y`-coordinate bound `y_max`. -/
  yMax : ℝ
  /-- Lower `z`-coordinate bound `z_min`. -/
  zMin : ℝ
  /-- Upper `z`-coordinate bound `z_max`. -/
  zMax : ℝ
  /-- Lower-to-upper `x` bound `xMin ≤ xMax`. -/
  hx : xMin ≤ xMax
  /-- Lower-to-upper `y` bound `yMin ≤ yMax`. -/
  hy : yMin ≤ yMax
  /-- Lower-to-upper `z` bound `zMin ≤ zMax`. -/
  hz : zMin ≤ zMax

namespace SensingRegion

/-- Set of 3D points lying in the rectangular sensing box `r`. -/
def toSet (r : SensingRegion) : Set Point3D :=
  { ψ : Point3D |
      r.xMin ≤ ψ 0 ∧ ψ 0 ≤ r.xMax ∧
      r.yMin ≤ ψ 1 ∧ ψ 1 ≤ r.yMax ∧
      r.zMin ≤ ψ 2 ∧ ψ 2 ≤ r.zMax }

theorem toSet_def (r : SensingRegion) :
    r.toSet =
      { ψ : Point3D |
          r.xMin ≤ ψ 0 ∧ ψ 0 ≤ r.xMax ∧
          r.yMin ≤ ψ 1 ∧ ψ 1 ≤ r.yMax ∧
          r.zMin ≤ ψ 2 ∧ ψ 2 ≤ r.zMax } :=
  rfl

@[simp, grind =]
theorem mem_toSet_iff (r : SensingRegion) (ψ : Point3D) :
    ψ ∈ r.toSet ↔
      r.xMin ≤ ψ 0 ∧ ψ 0 ≤ r.xMax ∧
      r.yMin ≤ ψ 1 ∧ ψ 1 ≤ r.yMax ∧
      r.zMin ≤ ψ 2 ∧ ψ 2 ≤ r.zMax :=
  Iff.rfl

/-- Every sensing region is nonempty, containing its minimum corner `(xMin, yMin, zMin)`. -/
theorem nonempty (r : SensingRegion) : r.toSet.Nonempty := by
  refine ⟨!₂[r.xMin, r.yMin, r.zMin], ?_⟩
  simp [mem_toSet_iff, r.hx, r.hy, r.hz]

end SensingRegion

/-! ### ISAC Channel Model & Target Reflection Decomposition (Eqs. (21)–(24), (28)–(31)) -/

/-- RIS-assisted Integrated Sensing and Communication (ISAC) system model extending
`RISChannelModel` with a rectangular sensing region, true target position, and complex target
reflection coefficient `α`. -/
@[ext]
structure ISACModel where
  /-- Underlying RIS-assisted MIMO communication channel model. -/
  base : RISChannelModel
  /-- Three-dimensional sensing search box `A`. -/
  sensingRegion : SensingRegion
  /-- True 3D position `ψ_t^{real}` of the point target. -/
  realTarget : Point3D
  /-- Membership of the true target position in `sensingRegion`. -/
  hRealTarget : realTarget ∈ sensingRegion.toSet
  /-- Complex target reflection coefficient `α`. -/
  alpha : ℂ

namespace ISACModel

/-- Tx → target channel vector `h_t^T ∈ ℂ^{N_T}` for candidate target position `ψt`. -/
noncomputable def targetTxChannel (m : ISACModel) (ψt : Point3D) :
    EuclideanSpace ℂ (Fin m.base.nT) :=
  (WithLp.equiv 2 (Fin m.base.nT → ℂ)).symm fun i ↦
    channel m.base.wavelength (m.base.txPos i) ψt

theorem targetTxChannel_def (m : ISACModel) (ψt : Point3D) :
    m.targetTxChannel ψt =
      (WithLp.equiv 2 (Fin m.base.nT → ℂ)).symm fun i ↦
        channel m.base.wavelength (m.base.txPos i) ψt :=
  rfl

@[simp]
theorem targetTxChannel_apply (m : ISACModel) (ψt : Point3D) (i : Fin m.base.nT) :
    m.targetTxChannel ψt i = channel m.base.wavelength (m.base.txPos i) ψt :=
  rfl

/-- Target → Rx channel vector `h_t^R ∈ ℂ^{N_R}` for candidate target position `ψt`. -/
noncomputable def targetRxChannel (m : ISACModel) (ψt : Point3D) :
    EuclideanSpace ℂ (Fin m.base.nR) :=
  (WithLp.equiv 2 (Fin m.base.nR → ℂ)).symm fun j ↦
    channel m.base.wavelength ψt (m.base.rxPos j)

theorem targetRxChannel_def (m : ISACModel) (ψt : Point3D) :
    m.targetRxChannel ψt =
      (WithLp.equiv 2 (Fin m.base.nR → ℂ)).symm fun j ↦
        channel m.base.wavelength ψt (m.base.rxPos j) :=
  rfl

@[simp]
theorem targetRxChannel_apply (m : ISACModel) (ψt : Point3D) (j : Fin m.base.nR) :
    m.targetRxChannel ψt j = channel m.base.wavelength ψt (m.base.rxPos j) :=
  rfl

/-- Direct Tx → target → Rx path vector `h_t^T ⊗ h_t^R`. -/
noncomputable def directTargetVec (m : ISACModel) (ψt : Point3D) :
    EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  vecKron (m.targetTxChannel ψt) (m.targetRxChannel ψt)

theorem directTargetVec_def (m : ISACModel) (ψt : Point3D) :
    m.directTargetVec ψt = vecKron (m.targetTxChannel ψt) (m.targetRxChannel ψt) :=
  rfl

@[simp]
theorem directTargetVec_apply (m : ISACModel) (ψt : Point3D) (p : Fin m.base.nT × Fin m.base.nR) :
    m.directTargetVec ψt p = m.targetTxChannel ψt p.1 * m.targetRxChannel ψt p.2 :=
  rfl

/-- RIS-assisted Tx → RIS_n → target → Rx path vector
`C(ψ_n^{RIS}, ψ_t) • (h_n^T ⊗ h_t^R)` for RIS cell `n`. -/
noncomputable def risTargetVec (m : ISACModel) (ψt : Point3D)
    (n : Fin m.base.ris.numCells) : EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  channel m.base.wavelength (m.base.ris.cellPos n) ψt •
    vecKron (m.base.txChannel n) (m.targetRxChannel ψt)

theorem risTargetVec_def (m : ISACModel) (ψt : Point3D) (n : Fin m.base.ris.numCells) :
    m.risTargetVec ψt n =
      channel m.base.wavelength (m.base.ris.cellPos n) ψt •
        vecKron (m.base.txChannel n) (m.targetRxChannel ψt) :=
  rfl

@[simp]
theorem risTargetVec_apply (m : ISACModel) (ψt : Point3D) (n : Fin m.base.ris.numCells)
    (p : Fin m.base.nT × Fin m.base.nR) :
    m.risTargetVec ψt n p =
      channel m.base.wavelength (m.base.ris.cellPos n) ψt *
        (m.base.txChannel n p.1 * m.targetRxChannel ψt p.2) :=
  rfl

/-- `targetTxChannel` is nonzero whenever some Tx antenna is distinct from `ψt`. -/
theorem targetTxChannel_ne_zero {m : ISACModel} {ψt : Point3D} (i : Fin m.base.nT)
    (h : m.base.txPos i ≠ ψt) : m.targetTxChannel ψt ≠ 0 := by
  intro hz
  have h0 : m.targetTxChannel ψt i = 0 := congrArg (fun v ↦ v i) hz
  rw [targetTxChannel_apply] at h0
  exact channel_ne_zero m.base.wavelength h h0

/-- `targetRxChannel` is nonzero whenever some Rx antenna is distinct from `ψt`. -/
theorem targetRxChannel_ne_zero {m : ISACModel} {ψt : Point3D} (j : Fin m.base.nR)
    (h : ψt ≠ m.base.rxPos j) : m.targetRxChannel ψt ≠ 0 := by
  intro hz
  have h0 : m.targetRxChannel ψt j = 0 := congrArg (fun v ↦ v j) hz
  rw [targetRxChannel_apply] at h0
  exact channel_ne_zero m.base.wavelength h h0

/-- `directTargetVec` is nonzero whenever some Tx and Rx antennas are distinct from `ψt`. -/
theorem directTargetVec_ne_zero {m : ISACModel} {ψt : Point3D} (i : Fin m.base.nT)
    (j : Fin m.base.nR) (htx : m.base.txPos i ≠ ψt) (hrx : ψt ≠ m.base.rxPos j) :
    m.directTargetVec ψt ≠ 0 :=
  vecKron_ne_zero (targetTxChannel_ne_zero i htx) (targetRxChannel_ne_zero j hrx)

/-- `risTargetVec` for cell `n` is nonzero whenever cell `n` differs from `ψt` and some Tx and
Rx antennas differ from cell `n` and `ψt` respectively. -/
theorem risTargetVec_ne_zero {m : ISACModel} {ψt : Point3D} (n : Fin m.base.ris.numCells)
    (i : Fin m.base.nT) (j : Fin m.base.nR)
    (hcell : m.base.ris.cellPos n ≠ ψt) (htx : m.base.txPos i ≠ m.base.ris.cellPos n)
    (hrx : ψt ≠ m.base.rxPos j) :
    m.risTargetVec ψt n ≠ 0 := by
  rw [risTargetVec_def]
  exact smul_ne_zero (channel_ne_zero m.base.wavelength hcell)
    (vecKron_ne_zero (m.base.txChannel_ne_zero n i htx) (targetRxChannel_ne_zero j hrx))

/-- Unscaled expected target-reflection signal
`r_{exp,sen}(ψ_t, x) = h_t^T ⊗ h_t^R + ∑_n x_n C(ψ_n^{RIS}, ψ_t) h_n^T ⊗ h_t^R` (Eq. (31)). -/
noncomputable def expectedSensingSignal (m : ISACModel) (ψt : Point3D)
    (x : BinaryConfig m.base.ris.numCells) :
    EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  m.directTargetVec ψt + signedSum (m.risTargetVec ψt) x

theorem expectedSensingSignal_def (m : ISACModel) (ψt : Point3D)
    (x : BinaryConfig m.base.ris.numCells) :
    m.expectedSensingSignal ψt x = m.directTargetVec ψt + signedSum (m.risTargetVec ψt) x :=
  rfl

/-- True target-reflected sensing component `r_{sen} = α • r_{exp,sen}(ψ_{real}, x)` (Eq. (24)). -/
noncomputable def sensingSignal (m : ISACModel) (x : BinaryConfig m.base.ris.numCells) :
    EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  m.alpha • m.expectedSensingSignal m.realTarget x

theorem sensingSignal_def (m : ISACModel) (x : BinaryConfig m.base.ris.numCells) :
    m.sensingSignal x = m.alpha • m.expectedSensingSignal m.realTarget x :=
  rfl

/-- Non-target communication CSI component `r_{com} = h^{TR} + ∑_n x_n h_n^T ⊗ h_n^R` (Eq. (24)). -/
noncomputable def commSignal (m : ISACModel) (x : BinaryConfig m.base.ris.numCells) :
    EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  m.base.csiClean x

theorem commSignal_def (m : ISACModel) (x : BinaryConfig m.base.ris.numCells) :
    m.commSignal x = m.base.csiClean x :=
  rfl

/-- Total received ISAC CSI vector `r_{total} = r_{sen} + r_{com} + w` (Eq. (24)). -/
noncomputable def isacTotalSignal (m : ISACModel) (x : BinaryConfig m.base.ris.numCells)
    (w : EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR)) :
    EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  m.sensingSignal x + m.commSignal x + w

theorem isacTotalSignal_def (m : ISACModel) (x : BinaryConfig m.base.ris.numCells)
    (w : EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR)) :
    m.isacTotalSignal x w = m.sensingSignal x + m.commSignal x + w :=
  rfl

/-- Expected total CSI vector `r_{exp}(ψ_t, x) = r_{com}(x) + α • r_{exp,sen}(ψ_t, x)`
for candidate target position `ψ_t` (Eq. (30)). -/
noncomputable def expectedTotalSignal (m : ISACModel) (ψt : Point3D)
    (x : BinaryConfig m.base.ris.numCells) :
    EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  m.commSignal x + m.alpha • m.expectedSensingSignal ψt x

theorem expectedTotalSignal_def (m : ISACModel) (ψt : Point3D)
    (x : BinaryConfig m.base.ris.numCells) :
    m.expectedTotalSignal ψt x = m.commSignal x + m.alpha • m.expectedSensingSignal ψt x :=
  rfl

/-- Subtracting the known communication component `r_{com}` from `r_{total}` leaves
`r_{sen} + w` (Section 4.2). -/
theorem isacTotalSignal_sub_commSignal (m : ISACModel)
    (x : BinaryConfig m.base.ris.numCells)
    (w : EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR)) :
    m.isacTotalSignal x w - m.commSignal x = m.sensingSignal x + w := by
  rw [isacTotalSignal_def]
  abel

end ISACModel

/-! ### RIS Element Partition `(S₁, S₂)` & Communication Subproblem (Eqs. (25)–(26)) -/

/-- Partition of the `N` RIS elements into disjoint subsets `s1` (communication) and `s2`
(sensing) covering `Finset.univ`. -/
@[ext]
structure RISPartition (N : ℕ) where
  /-- RIS cell indices allocated to communication (`S₁`). -/
  s1 : Finset (Fin N)
  /-- RIS cell indices allocated to sensing (`S₂`). -/
  s2 : Finset (Fin N)
  /-- Disjointness of `s1` and `s2`. -/
  disjoint : Disjoint s1 s2
  /-- Coverage `s1 ∪ s2 = Finset.univ`. -/
  cover : s1 ∪ s2 = Finset.univ

namespace RISPartition

/-- Every RIS element belongs to `P.s1` or `P.s2`. -/
theorem mem_s1_or_mem_s2 {N : ℕ} (P : RISPartition N) (n : Fin N) : n ∈ P.s1 ∨ n ∈ P.s2 :=
  Finset.mem_union.mp (P.cover ▸ Finset.mem_univ n)

/-- Elements of `P.s1` do not belong to `P.s2`. -/
theorem not_mem_s2_of_mem_s1 {N : ℕ} {P : RISPartition N} {n : Fin N} (hn : n ∈ P.s1) :
    n ∉ P.s2 :=
  Finset.disjoint_left.mp P.disjoint hn

/-- Elements of `P.s2` do not belong to `P.s1`. -/
theorem not_mem_s1_of_mem_s2 {N : ℕ} {P : RISPartition N} {n : Fin N} (hn : n ∈ P.s2) :
    n ∉ P.s1 :=
  Finset.disjoint_right.mp P.disjoint hn

/-- The cardinalities of `P.s1` and `P.s2` sum to `N`. -/
theorem card_add_card {N : ℕ} (P : RISPartition N) : P.s1.card + P.s2.card = N := by
  rw [← Finset.card_union_of_disjoint P.disjoint, P.cover, Finset.card_univ, Fintype.card_fin]

end RISPartition

/-- Combine a communication configuration `x₁ : BinaryConfig P.s1.card` on `P.s1` and a sensing
configuration `x₂ : BinaryConfig P.s2.card` on `P.s2` into a full binary configuration on
`Fin N`. -/
noncomputable def combineConfig {N : ℕ} (P : RISPartition N)
    (x₁ : BinaryConfig P.s1.card) (x₂ : BinaryConfig P.s2.card) : BinaryConfig N := by
  classical
  exact fun n ↦
    if h1 : n ∈ P.s1 then
      x₁ ((P.s1.orderIsoOfFin rfl).symm ⟨n, h1⟩)
    else if h2 : n ∈ P.s2 then
      x₂ ((P.s2.orderIsoOfFin rfl).symm ⟨n, h2⟩)
    else
      1

@[simp]
theorem combineConfig_apply_s1 {N : ℕ} (P : RISPartition N)
    (x₁ : BinaryConfig P.s1.card) (x₂ : BinaryConfig P.s2.card) (k : Fin P.s1.card) :
    combineConfig P x₁ x₂ (P.s1.orderEmbOfFin rfl k) = x₁ k := by
  classical
  have hmem : P.s1.orderEmbOfFin rfl k ∈ P.s1 := P.s1.orderEmbOfFin_mem rfl k
  dsimp only [combineConfig]
  split_ifs
  congr 1
  exact (P.s1.orderIsoOfFin rfl).symm_apply_apply k

@[simp]
theorem combineConfig_apply_s2 {N : ℕ} (P : RISPartition N)
    (x₁ : BinaryConfig P.s1.card) (x₂ : BinaryConfig P.s2.card) (k : Fin P.s2.card) :
    combineConfig P x₁ x₂ (P.s2.orderEmbOfFin rfl k) = x₂ k := by
  classical
  have hmem2 : P.s2.orderEmbOfFin rfl k ∈ P.s2 := P.s2.orderEmbOfFin_mem rfl k
  have hnot1 : P.s2.orderEmbOfFin rfl k ∉ P.s1 := P.not_mem_s1_of_mem_s2 hmem2
  dsimp only [combineConfig]
  split_ifs
  congr 1
  exact (P.s2.orderIsoOfFin rfl).symm_apply_apply k

private theorem map_univ_orderEmbOfFin_eq {N : ℕ} (s : Finset (Fin N)) :
    Finset.map (s.orderEmbOfFin rfl).toEmbedding Finset.univ = s := by
  ext n
  simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
  have hrange : Set.range (s.orderEmbOfFin rfl) = (s : Set (Fin N)) :=
    Finset.range_orderEmbOfFin s rfl
  exact Set.ext_iff.mp hrange n

/-- A signed sum over `combineConfig P x₁ x₂` splits into the signed sum over `P.s1` under `x₁`
plus the signed sum over `P.s2` under `x₂`. -/
theorem signedSum_combineConfig {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (P : RISPartition N) (a : Fin N → E)
    (x₁ : BinaryConfig P.s1.card) (x₂ : BinaryConfig P.s2.card) :
    signedSum a (combineConfig P x₁ x₂) =
      signedSum (fun k ↦ a (P.s1.orderEmbOfFin rfl k)) x₁ +
        signedSum (fun k ↦ a (P.s2.orderEmbOfFin rfl k)) x₂ := by
  rw [signedSum_def, ← P.cover, Finset.sum_union P.disjoint]
  have hs1 :
      ∑ n ∈ P.s1, ((combineConfig P x₁ x₂ n : ℤ) : ℝ) • a n =
        signedSum (fun k ↦ a (P.s1.orderEmbOfFin rfl k)) x₁ := by
    conv_lhs => rw [← map_univ_orderEmbOfFin_eq P.s1]
    rw [Finset.sum_map, signedSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hs2 :
      ∑ n ∈ P.s2, ((combineConfig P x₁ x₂ n : ℤ) : ℝ) • a n =
        signedSum (fun k ↦ a (P.s2.orderEmbOfFin rfl k)) x₂ := by
    conv_lhs => rw [← map_univ_orderEmbOfFin_eq P.s2]
    rw [Finset.sum_map, signedSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hs1, hs2]

private theorem complex_inhomogeneous_reduction_to_canonical (m : ISACModel) {M : ℕ}
    (c : EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR))
    (a : Fin M → EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR)) :
    let vHom := homogenizeVectors (m.base.complexToReal c) (fun k ↦ m.base.complexToReal (a k))
    nonzeroCount vHom ≤ M + 1 ∧
      (∀ k : Fin (nonzeroCount vHom), nonzeroVectors vHom k ≠ 0) ∧
      ∀ y : BinaryConfig (nonzeroCount vHom),
        IsBinaryMax (nonzeroVectors vHom) y →
          ∀ x : BinaryConfig M,
            ‖c + signedSum a x‖ ≤
              ‖c + signedSum a (recoverInhomogeneousMax (extendFromNonzero vHom y))‖ := by
  dsimp only
  set vHom := homogenizeVectors (m.base.complexToReal c) (fun k ↦ m.base.complexToReal (a k))
  refine ⟨nonzeroCount_le vHom, nonzeroVectors_ne_zero vHom, ?_⟩
  intro y hy x
  have hyHom : IsBinaryMax vHom (extendFromNonzero vHom y) :=
    (eq9_nonzero_extend_iff vHom y).mp hy
  have hnorm : ∀ z : BinaryConfig M,
      ‖c + signedSum a z‖ =
        ‖m.base.complexToReal c + signedSum (fun k ↦ m.base.complexToReal (a k)) z‖ := by
    intro z
    rw [← m.base.complexToReal_norm, map_add, m.base.complexToReal_signedSum]
  rw [hnorm x, hnorm (recoverInhomogeneousMax (extendFromNonzero vHom y))]
  exact eq7_homogenize_maximizer hyHom x

namespace ISACModel

/-- Effective LOS communication signal
`r_{LOS}(x₁) = h^{TR} + ∑_{n ∈ S₁} x_n (h_n^T ⊗ h_n^R)` on subset `S₁` (Eq. (25)). -/
noncomputable def effectiveLOSSignal (m : ISACModel) (P : RISPartition m.base.ris.numCells)
    (x₁ : BinaryConfig P.s1.card) : EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  m.base.directChannel +
    signedSum (fun k ↦ m.base.risChannelVec (P.s1.orderEmbOfFin rfl k)) x₁

theorem effectiveLOSSignal_def (m : ISACModel) (P : RISPartition m.base.ris.numCells)
    (x₁ : BinaryConfig P.s1.card) :
    m.effectiveLOSSignal P x₁ =
      m.base.directChannel +
        signedSum (fun k ↦ m.base.risChannelVec (P.s1.orderEmbOfFin rfl k)) x₁ :=
  rfl

/-- Homogenized real vector family for the ISAC communication subproblem on `P.s1`. -/
noncomputable def commHomogenizedRealVectors (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) :
    Fin (P.s1.card + 1) → EuclideanSpace ℝ (Fin (2 * (m.base.nT * m.base.nR))) :=
  homogenizeVectors
    (m.base.complexToReal m.base.directChannel)
    (fun k ↦ m.base.complexToReal (m.base.risChannelVec (P.s1.orderEmbOfFin rfl k)))

theorem commHomogenizedRealVectors_def (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) :
    m.commHomogenizedRealVectors P =
      homogenizeVectors
        (m.base.complexToReal m.base.directChannel)
        (fun k ↦ m.base.complexToReal (m.base.risChannelVec (P.s1.orderEmbOfFin rfl k))) :=
  rfl

end ISACModel

/-- Reduction of the ISAC communication subproblem on `P.s1` (Eqs. (25)–(26)) to canonical
homogeneous nonzero signed-vector norm maximization of `K_com ≤ P.s1.card + 1` nonzero real
vectors, so `lemma_essential_x` and `informedSampling` apply directly. -/
theorem isac_comm_reduction_to_canonical (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) :
    nonzeroCount (m.commHomogenizedRealVectors P) ≤ P.s1.card + 1 ∧
      (∀ k : Fin (nonzeroCount (m.commHomogenizedRealVectors P)),
        nonzeroVectors (m.commHomogenizedRealVectors P) k ≠ 0) ∧
      ∀ y : BinaryConfig (nonzeroCount (m.commHomogenizedRealVectors P)),
        IsBinaryMax (nonzeroVectors (m.commHomogenizedRealVectors P)) y →
          ∀ x₁ : BinaryConfig P.s1.card,
            ‖m.effectiveLOSSignal P x₁‖ ≤
              ‖m.effectiveLOSSignal P
                (recoverInhomogeneousMax
                  (extendFromNonzero (m.commHomogenizedRealVectors P) y))‖ :=
  complex_inhomogeneous_reduction_to_canonical m m.base.directChannel
    (fun k ↦ m.base.risChannelVec (P.s1.orderEmbOfFin rfl k))

/-! ### Sensing Confidence Function `η`, Formalization Note 2, & Sensing Reduction (Eqs.
(31)–(36)) -/

namespace ISACModel

/-- Unit-norm matched-filter sensing template `H = r_{exp,sen} / ‖r_{exp,sen}‖` (Section 4.2). -/
noncomputable def sensingTemplate (m : ISACModel) (ψt : Point3D)
    (x : BinaryConfig m.base.ris.numCells) :
    EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  (‖m.expectedSensingSignal ψt x‖)⁻¹ • m.expectedSensingSignal ψt x

theorem sensingTemplate_def (m : ISACModel) (ψt : Point3D)
    (x : BinaryConfig m.base.ris.numCells) :
    m.sensingTemplate ψt x =
      (‖m.expectedSensingSignal ψt x‖)⁻¹ • m.expectedSensingSignal ψt x :=
  rfl

/-- Target localization confidence `η = Re(H† r_{meas}) = Re ⟪H, r_{meas}⟫_ℂ` (Eq. (32)). -/
noncomputable def sensingConfidence (m : ISACModel) (ψt : Point3D)
    (x : BinaryConfig m.base.ris.numCells)
    (rMeas : EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR)) : ℝ :=
  Complex.re ⟪m.sensingTemplate ψt x, rMeas⟫_ℂ

theorem sensingConfidence_def (m : ISACModel) (ψt : Point3D)
    (x : BinaryConfig m.base.ris.numCells)
    (rMeas : EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR)) :
    m.sensingConfidence ψt x rMeas = Complex.re ⟪m.sensingTemplate ψt x, rMeas⟫_ℂ :=
  rfl

end ISACModel

/-- In the noiseless case (`w = 0`) at the true target `ψ_t = ψ_{real}`, the sensing confidence
evaluates to `Re(α) * ‖r_{exp,sen}(ψ_{real}, x)‖` whenever `r_{exp,sen}(ψ_{real}, x) ≠ 0`. -/
theorem sensingConfidence_noiseless_at_realTarget (m : ISACModel)
    (x : BinaryConfig m.base.ris.numCells)
    (h : m.expectedSensingSignal m.realTarget x ≠ 0) :
    m.sensingConfidence m.realTarget x (m.sensingSignal x) =
      Complex.re m.alpha * ‖m.expectedSensingSignal m.realTarget x‖ := by
  set v := m.expectedSensingSignal m.realTarget x
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hinner :
      ⟪m.sensingTemplate m.realTarget x, m.sensingSignal x⟫_ℂ =
        (((‖v‖)⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) * m.alpha := by
    rw [ISACModel.sensingTemplate_def, ISACModel.sensingSignal_def, ← algebraMap_smul ℂ,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.algebraMap_eq_ofReal, map_inv₀, RCLike.conj_ofReal]
    dsimp only [v]
    push_cast
    rw [mul_left_comm, mul_comm m.alpha]
    rfl
  rw [ISACModel.sensingConfidence_def, hinner, Complex.re_ofReal_mul]
  calc
    (‖v‖)⁻¹ * ‖v‖ ^ 2 * Complex.re m.alpha
      = Complex.re m.alpha * ((‖v‖)⁻¹ * ‖v‖ * ‖v‖) := by ring
    _ = Complex.re m.alpha * ‖v‖ := by rw [inv_mul_cancel₀ hnorm, one_mul]

/-- **Formalization Note 2** (Section 4.2, Eq. (33)): In the noiseless case at the true target
`ψ_t = ψ_{real}`, Eq. (33) writes `η = ‖r_{exp,sen}‖`, omitting the target reflection
coefficient `α` from `r_{sen} = α • r_{exp,sen}`. Whenever `Re(α) ≠ 1` and
`r_{exp,sen}(ψ_{real}, x) ≠ 0`, the true confidence `Re(α) * ‖r_{exp,sen}‖` differs from
`‖r_{exp,sen}‖`. -/
theorem erratum2_sensingConfidence_ne_norm (m : ISACModel)
    (x : BinaryConfig m.base.ris.numCells)
    (hα : Complex.re m.alpha ≠ 1)
    (h : m.expectedSensingSignal m.realTarget x ≠ 0) :
    m.sensingConfidence m.realTarget x (m.sensingSignal x) ≠
      ‖m.expectedSensingSignal m.realTarget x‖ := by
  rw [sensingConfidence_noiseless_at_realTarget m x h]
  intro heq
  have hnorm : ‖m.expectedSensingSignal m.realTarget x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have h1 : Complex.re m.alpha * ‖m.expectedSensingSignal m.realTarget x‖ =
      1 * ‖m.expectedSensingSignal m.realTarget x‖ := by
    rw [one_mul, heq]
  exact hα (mul_right_cancel₀ hnorm h1)

/-- Despite the missing factor `Re(α)` in Eq. (33), whenever `0 < Re(α)` and
`r_{exp,sen}(ψ_{real}, ·)` is non-vanishing, maximizing the noiseless confidence `η` at
`ψ_{real}` over binary configurations is equivalent to maximizing `‖r_{exp,sen}(ψ_{real}, ·)‖`. -/
theorem sensingConfidence_argmax_iff_norm_argmax (m : ISACModel)
    (hα : 0 < Complex.re m.alpha)
    (hne : ∀ z : BinaryConfig m.base.ris.numCells,
      m.expectedSensingSignal m.realTarget z ≠ 0)
    (x : BinaryConfig m.base.ris.numCells) :
    (∀ y : BinaryConfig m.base.ris.numCells,
      m.sensingConfidence m.realTarget y (m.sensingSignal y) ≤
        m.sensingConfidence m.realTarget x (m.sensingSignal x)) ↔
      ∀ y : BinaryConfig m.base.ris.numCells,
        ‖m.expectedSensingSignal m.realTarget y‖ ≤
          ‖m.expectedSensingSignal m.realTarget x‖ := by
  simp only [sensingConfidence_noiseless_at_realTarget m _ (hne _),
    mul_le_mul_iff_right₀ hα]

namespace ISACModel

/-- Fixed sensing offset `c = h_t^T ⊗ h_t^R + ∑_{n ∈ S₁} x_n C(ψ_n^{RIS}, ψ_t) h_n^T ⊗ h_t^R`
induced by the fixed communication configuration `x₁` on `P.s1` (Eq. (36)). -/
noncomputable def sensingFixedOffset (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) (ψt : Point3D)
    (x₁ : BinaryConfig P.s1.card) :
    EuclideanSpace ℂ (Fin m.base.nT × Fin m.base.nR) :=
  m.directTargetVec ψt +
    signedSum (fun k ↦ m.risTargetVec ψt (P.s1.orderEmbOfFin rfl k)) x₁

theorem sensingFixedOffset_def (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) (ψt : Point3D)
    (x₁ : BinaryConfig P.s1.card) :
    m.sensingFixedOffset P ψt x₁ =
      m.directTargetVec ψt +
        signedSum (fun k ↦ m.risTargetVec ψt (P.s1.orderEmbOfFin rfl k)) x₁ :=
  rfl

/-- Homogenized real vector family for the ISAC sensing subproblem on `P.s2` with fixed `x₁` and
candidate target `ψt`. -/
noncomputable def sensingHomogenizedRealVectors (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) (ψt : Point3D)
    (x₁ : BinaryConfig P.s1.card) :
    Fin (P.s2.card + 1) → EuclideanSpace ℝ (Fin (2 * (m.base.nT * m.base.nR))) :=
  homogenizeVectors
    (m.base.complexToReal (m.sensingFixedOffset P ψt x₁))
    (fun k ↦ m.base.complexToReal (m.risTargetVec ψt (P.s2.orderEmbOfFin rfl k)))

theorem sensingHomogenizedRealVectors_def (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) (ψt : Point3D)
    (x₁ : BinaryConfig P.s1.card) :
    m.sensingHomogenizedRealVectors P ψt x₁ =
      homogenizeVectors
        (m.base.complexToReal (m.sensingFixedOffset P ψt x₁))
        (fun k ↦ m.base.complexToReal (m.risTargetVec ψt (P.s2.orderEmbOfFin rfl k))) :=
  rfl

end ISACModel

/-- Decomposition of `expectedSensingSignal` under a partition `(P.s1, P.s2)` into the fixed
offset `c` on `P.s1` plus the signed sum over `P.s2` (Eq. (35)). -/
theorem expectedSensingSignal_combineConfig (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) (ψt : Point3D)
    (x₁ : BinaryConfig P.s1.card) (x₂ : BinaryConfig P.s2.card) :
    m.expectedSensingSignal ψt (combineConfig P x₁ x₂) =
      m.sensingFixedOffset P ψt x₁ +
        signedSum (fun k ↦ m.risTargetVec ψt (P.s2.orderEmbOfFin rfl k)) x₂ := by
  rw [ISACModel.expectedSensingSignal_def, signedSum_combineConfig,
    ISACModel.sensingFixedOffset_def, add_assoc]

/-- Reduction of the ISAC sensing subproblem on `P.s2` for fixed `x₁` and `ψt` (Eqs. (34)–(36))
to canonical homogeneous nonzero signed-vector norm maximization of `K_sen ≤ P.s2.card + 1`
nonzero real vectors. -/
theorem isac_sensing_reduction_to_canonical (m : ISACModel)
    (P : RISPartition m.base.ris.numCells) (ψt : Point3D)
    (x₁ : BinaryConfig P.s1.card) :
    nonzeroCount (m.sensingHomogenizedRealVectors P ψt x₁) ≤ P.s2.card + 1 ∧
      (∀ k : Fin (nonzeroCount (m.sensingHomogenizedRealVectors P ψt x₁)),
        nonzeroVectors (m.sensingHomogenizedRealVectors P ψt x₁) k ≠ 0) ∧
      ∀ y : BinaryConfig (nonzeroCount (m.sensingHomogenizedRealVectors P ψt x₁)),
        IsBinaryMax (nonzeroVectors (m.sensingHomogenizedRealVectors P ψt x₁)) y →
          ∀ x₂ : BinaryConfig P.s2.card,
            ‖m.expectedSensingSignal ψt (combineConfig P x₁ x₂)‖ ≤
              ‖m.expectedSensingSignal ψt
                (combineConfig P x₁
                  (recoverInhomogeneousMax
                    (extendFromNonzero (m.sensingHomogenizedRealVectors P ψt x₁) y)))‖ := by
  simp only [expectedSensingSignal_combineConfig]
  exact complex_inhomogeneous_reduction_to_canonical m (m.sensingFixedOffset P ψt x₁)
    (fun k ↦ m.risTargetVec ψt (P.s2.orderEmbOfFin rfl k))

/-! ### Concrete Section 5.2 ISAC Non-Vacuity Witness -/

/-- Concrete sensing region `A = [0, 5] × [-2.5, 2.5] × [0, 5]` from Section 5.2 (`λ_c = 1`). -/
noncomputable def sec5SensingRegion : SensingRegion where
  xMin := 0
  xMax := 5
  yMin := -(5 / 2)
  yMax := 5 / 2
  zMin := 0
  zMax := 5
  hx := by norm_num
  hy := by norm_num
  hz := by norm_num

/-- Three receiving antenna coordinates `(5, 1.25, 0)`, `(2.5, 2.5, 5)`, and `(5, -2.5, 2.5)`
from the Section 5.2 ISAC evaluation (`λ_c = 1`). -/
noncomputable def sec5ISACRxPos : Fin 3 → Point3D :=
  ![!₂[5, 5 / 4, 0], !₂[5 / 2, 5 / 2, 5], !₂[5, -(5 / 2), 5 / 2]]

/-- Concrete `8 × 8` RIS, `1 × 3` SIMO channel model from Section 5.2 (`λ_c = 1`, `P = 1`,
`σ² = 1`). -/
noncomputable def sec5ISACChannelModel : RISChannelModel where
  nT := 1
  nR := 3
  txPos := fun _ ↦ !₂[0, 0, 5 / 2]
  rxPos := sec5ISACRxPos
  ris := sec5RISGrid 8 8 (by decide) (by decide) 1 zero_lt_one
  wavelength := 1
  power := 1
  variance := 1
  hwavelength := zero_lt_one
  hP := zero_lt_one
  hσ := zero_lt_one

/-- Concrete Section 5.2 ISAC benchmark with true target `(2.5, 0, 2.5)` inside
`sec5SensingRegion` and target reflection coefficient `α = 0.8`. -/
noncomputable def sec5ISACModel : ISACModel where
  base := sec5ISACChannelModel
  sensingRegion := sec5SensingRegion
  realTarget := !₂[5 / 2, 0, 5 / 2]
  hRealTarget := by
    simp only [sec5SensingRegion, SensingRegion.mem_toSet_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  alpha := ((4 / 5 : ℝ) : ℂ)

/-- The true target position in `sec5ISACModel` lies inside `sec5ISACModel.sensingRegion`. -/
theorem sec5ISACModel_realTarget_mem :
    sec5ISACModel.realTarget ∈ sec5ISACModel.sensingRegion.toSet :=
  sec5ISACModel.hRealTarget

/-- The direct Tx → target → Rx vector at `sec5ISACModel.realTarget` is nonzero. -/
theorem sec5ISACModel_directTargetVec_ne_zero :
    sec5ISACModel.directTargetVec sec5ISACModel.realTarget ≠ 0 := by
  let i₀ : Fin sec5ISACModel.base.nT := ⟨0, by decide⟩
  let j₀ : Fin sec5ISACModel.base.nR := ⟨0, by decide⟩
  refine ISACModel.directTargetVec_ne_zero i₀ j₀ ?_ ?_
  · intro h
    have h0 : sec5ISACModel.base.txPos i₀ 0 = sec5ISACModel.realTarget 0 :=
      congrArg (fun v ↦ v 0) h
    simp only [sec5ISACModel, sec5ISACChannelModel, Matrix.cons_val_zero] at h0
    norm_num at h0
  · intro h
    have h0 : sec5ISACModel.realTarget 0 = sec5ISACModel.base.rxPos j₀ 0 :=
      congrArg (fun v ↦ v 0) h
    change (!₂[(5 / 2 : ℝ), 0, 5 / 2] : Point3D) 0 =
      sec5ISACRxPos (0 : Fin 3) 0 at h0
    simp only [sec5ISACRxPos, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- Every RIS cell `n` in `sec5ISACModel` induces a nonzero target-reflection channel vector
`risTargetVec` at `sec5ISACModel.realTarget`. -/
theorem sec5ISACModel_risTargetVec_ne_zero
    (n : Fin sec5ISACModel.base.ris.numCells) :
    sec5ISACModel.risTargetVec sec5ISACModel.realTarget n ≠ 0 := by
  let i₀ : Fin sec5ISACModel.base.nT := ⟨0, by decide⟩
  let j₀ : Fin sec5ISACModel.base.nR := ⟨0, by decide⟩
  have hcellOrth := sec5ISACModel.base.ris.cellPos_sub_center_orth_normal n
  have hcenter : sec5ISACModel.base.ris.center = !₂[0, 0, 5 * 1] := rfl
  have hnormal : sec5ISACModel.base.ris.normal = (Real.sqrt 26)⁻¹ • !₂[5, 0, -1] := rfl
  refine ISACModel.risTargetVec_ne_zero n i₀ j₀ ?_ ?_ ?_
  · intro hcell
    have hin :
        ⟪sec5ISACModel.realTarget - sec5ISACModel.base.ris.center,
          sec5ISACModel.base.ris.normal⟫_ℝ = 0 := by
      rw [← hcell]
      exact hcellOrth
    rw [hcenter, hnormal] at hin
    simp only [sec5ISACModel, sec5ISACChannelModel, inner_smul_right,
      PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_three] at hin
    norm_num at hin
  · intro htx
    have hin :
        ⟪sec5ISACModel.base.txPos i₀ - sec5ISACModel.base.ris.center,
          sec5ISACModel.base.ris.normal⟫_ℝ = 0 := by
      rw [htx]
      exact hcellOrth
    rw [hcenter, hnormal] at hin
    simp only [sec5ISACModel, sec5ISACChannelModel, inner_smul_right,
      PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_three] at hin
    norm_num at hin
  · intro hrx
    have h0 : sec5ISACModel.realTarget 0 = sec5ISACModel.base.rxPos j₀ 0 :=
      congrArg (fun v ↦ v 0) hrx
    change (!₂[(5 / 2 : ℝ), 0, 5 / 2] : Point3D) 0 =
      sec5ISACRxPos (0 : Fin 3) 0 at h0
    simp only [sec5ISACRxPos, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- Concrete Section 5.2 (`α = 0.8`) instantiation of Formalization Note 2: whenever
`r_{exp,sen}(ψ_{real}, x) ≠ 0`, the noiseless confidence equals `(4 / 5) * ‖r_{exp,sen}‖` and is
strictly distinct from `‖r_{exp,sen}‖`. -/
theorem sec5ISACModel_erratum2_eval
    (x : BinaryConfig sec5ISACModel.base.ris.numCells)
    (h : sec5ISACModel.expectedSensingSignal sec5ISACModel.realTarget x ≠ 0) :
    sec5ISACModel.sensingConfidence sec5ISACModel.realTarget x (sec5ISACModel.sensingSignal x) =
      (4 / 5 : ℝ) * ‖sec5ISACModel.expectedSensingSignal sec5ISACModel.realTarget x‖ ∧
    sec5ISACModel.sensingConfidence sec5ISACModel.realTarget x (sec5ISACModel.sensingSignal x) ≠
      ‖sec5ISACModel.expectedSensingSignal sec5ISACModel.realTarget x‖ := by
  have hre : Complex.re sec5ISACModel.alpha = 4 / 5 := by
    simp [sec5ISACModel]
  refine ⟨?_, erratum2_sensingConfidence_ne_norm sec5ISACModel x (by norm_num [hre]) h⟩
  rw [sensingConfidence_noiseless_at_realTarget sec5ISACModel x h, hre]

end Papers.arxiv_2608_04133
