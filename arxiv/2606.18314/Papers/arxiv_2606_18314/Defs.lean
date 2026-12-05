module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Repair
   Entropy in Dynamic Geometric Nearest-Neighbour Structures", arXiv:2606.18314,
   https://arxiv.org/abs/2606.18314. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Finset.Max

/-!
# Repair-Frontier Certificates, Uniform Spatial Grids, and Repair-Frontier Entropy

Core definitions and foundational API for `arXiv:2606.18314` ("Repair Entropy in Dynamic Geometric
Nearest-Neighbour Structures" by Faruk Alpay and Buğra Kılıçtaş):

* **Nearest-neighbour certificates (Definition 1, `main.tex:141-144`)**: `NNCertificate`,
  `NNCertificate.clearance`, `NNCertificate.validityRadius`, `IsValidNNCertificateOn`,
  `IsValidNNCertificate`, and canonical deterministic instantiation `canonicalNNCertOn` /
  `canonicalNNCert`.
* **Uniform spatial grid (`main.tex:135-138`)**: `gridCell`, `GridRecord`, `cellBlock`, and
  `gridBlockPoints`, including exact block cardinality `(2 * r + 1) ^ d` (`3 ^ d` for `r = 1`).
* **Repair frontier, clearance pressure, and normalized entropy (Definition 2,
  `main.tex:160-170`)**: `repairFrontierOf`, `repairFrontier`, `clearancePressure`,
  `occupiedCells`, `frontierCells`, `cellFraction`, `frontierCellPMF`, and
  `repairFrontierEntropy` via `Cslib.Probability.PMF.entropy`.
-/

public section

namespace Papers.arxiv_2606_18314

/-! ### 1. Nearest-neighbour certificates, clearance, and validity radius -/

/-- A $k=2$ nearest-neighbour certificate $(\mathrm{nn}_i, d_1^i, d_2^i)$ for a point among `N`
points (`main.tex:141-144`). -/
@[ext]
structure NNCertificate (N : ℕ) where
  /-- Index of the certified nearest neighbour. -/
  nn : Fin N
  /-- Distance to the nearest neighbour. -/
  d₁ : ℝ
  /-- Distance to the runner-up (second nearest) neighbour. -/
  d₂ : ℝ

namespace NNCertificate

/-- The Voronoi-style clearance $c_i = d_2^i - d_1^i$ (`main.tex:143`). -/
@[expose] noncomputable def clearance {N : ℕ} (cert : NNCertificate N) : ℝ :=
  cert.d₂ - cert.d₁

/-- Constructor equation lemma for `NNCertificate.clearance`. -/
@[simp]
theorem clearance_mk {N : ℕ} (nn : Fin N) (d₁ d₂ : ℝ) :
    (NNCertificate.mk nn d₁ d₂).clearance = d₂ - d₁ := rfl

/-- The kinetic validity radius $r_i = c_i / 4$ (`main.tex:143`). -/
@[expose] noncomputable def validityRadius {N : ℕ} (cert : NNCertificate N) : ℝ :=
  cert.clearance / 4

/-- `4 * cert.validityRadius = cert.clearance`. -/
theorem four_mul_validityRadius {N : ℕ} (cert : NNCertificate N) :
    4 * cert.validityRadius = cert.clearance := by
  dsimp only [validityRadius]; ring

/-- `4 * ε < cert.clearance ↔ ε < cert.validityRadius`. -/
theorem four_mul_lt_clearance_iff {N : ℕ} (cert : NNCertificate N) {ε : ℝ} :
    4 * ε < cert.clearance ↔ ε < cert.validityRadius := by
  dsimp only [validityRadius]; constructor <;> intro h <;> linarith

end NNCertificate

section MetricCertificates

variable {X : Type*} [PseudoMetricSpace X]

/-- `j` is a nearest neighbour of `i` in `B` (`j ∈ B.erase i` minimizing `dist (p i) (p ·)`). -/
def IsNearestNeighborOn {N : ℕ} (p : Fin N → X) (B : Finset (Fin N)) (i j : Fin N) : Prop :=
  j ∈ B.erase i ∧ ∀ k ∈ B.erase i, dist (p i) (p j) ≤ dist (p i) (p k)

/-- Membership characterization of `IsNearestNeighborOn`. -/
theorem isNearestNeighborOn_iff {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i j : Fin N} :
    IsNearestNeighborOn p B i j ↔
      j ∈ B.erase i ∧ ∀ k ∈ B.erase i, dist (p i) (p j) ≤ dist (p i) (p k) := Iff.rfl

/-- `j` is a global nearest neighbour of `i` among all `k ≠ i`. -/
def IsNearestNeighbor {N : ℕ} (p : Fin N → X) (i j : Fin N) : Prop :=
  IsNearestNeighborOn p Finset.univ i j

/-- Characterization of `IsNearestNeighbor`. -/
theorem isNearestNeighbor_iff {N : ℕ} {p : Fin N → X} {i j : Fin N} :
    IsNearestNeighbor p i j ↔ j ≠ i ∧ ∀ k : Fin N, k ≠ i → dist (p i) (p j) ≤ dist (p i) (p k) := by
  simp [IsNearestNeighbor, isNearestNeighborOn_iff]

/-- Validity of a $k=2$ nearest-neighbour certificate `cert` for point `i` restricted to subset
`B : Finset (Fin N)`. -/
structure IsValidNNCertificateOn {N : ℕ} (p : Fin N → X) (B : Finset (Fin N))
    (i : Fin N) (cert : NNCertificate N) : Prop where
  /-- The certified nearest neighbour belongs to `B.erase i`. -/
  nn_mem : cert.nn ∈ B.erase i
  /-- `d₁` is the distance from `p i` to `p cert.nn`. -/
  d₁_eq : cert.d₁ = dist (p i) (p cert.nn)
  /-- No point in `B.erase i` is strictly closer to `p i` than `d₁`. -/
  d₁_le : ∀ k ∈ B.erase i, cert.d₁ ≤ dist (p i) (p k)
  /-- `d₂` is achieved by some second distinct neighbour in `(B.erase i).erase cert.nn`. -/
  exists_second : ∃ k₂ ∈ (B.erase i).erase cert.nn, cert.d₂ = dist (p i) (p k₂)
  /-- No point in `(B.erase i).erase cert.nn` is strictly closer to `p i` than `d₂`. -/
  d₂_le : ∀ k ∈ (B.erase i).erase cert.nn, cert.d₂ ≤ dist (p i) (p k)

/-- Global validity of a $k=2$ certificate `cert` for point `i` among all `Fin N`. -/
abbrev IsValidNNCertificate {N : ℕ} (p : Fin N → X) (i : Fin N) (cert : NNCertificate N) : Prop :=
  IsValidNNCertificateOn p Finset.univ i cert

namespace IsValidNNCertificateOn

/-- A valid certificate yields a valid nearest neighbour on `B`. -/
theorem isNearestNeighborOn {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N}
    {cert : NNCertificate N} (h : IsValidNNCertificateOn p B i cert) :
    IsNearestNeighborOn p B i cert.nn :=
  ⟨h.nn_mem, fun k hk ↦ h.d₁_eq ▸ h.d₁_le k hk⟩

/-- Global certificate validity gives a global nearest neighbour. -/
theorem isNearestNeighbor {N : ℕ} {p : Fin N → X} {i : Fin N} {cert : NNCertificate N}
    (h : IsValidNNCertificate p i cert) : IsNearestNeighbor p i cert.nn :=
  h.isNearestNeighborOn

/-- Every valid certificate satisfies $d_1^i \le d_2^i$. -/
theorem d₁_le_d₂ {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N}
    {cert : NNCertificate N} (h : IsValidNNCertificateOn p B i cert) :
    cert.d₁ ≤ cert.d₂ := by
  obtain ⟨k₂, hk₂, hd₂⟩ := h.exists_second
  exact hd₂ ▸ h.d₁_le k₂ (Finset.erase_subset _ _ hk₂)

/-- Every valid certificate has nonnegative clearance $c_i \ge 0$. -/
theorem clearance_nonneg {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N}
    {cert : NNCertificate N} (h : IsValidNNCertificateOn p B i cert) :
    0 ≤ cert.clearance :=
  sub_nonneg.mpr h.d₁_le_d₂

/-- Every valid certificate has nonnegative validity radius $r_i \ge 0$. -/
theorem validityRadius_nonneg {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N}
    {cert : NNCertificate N} (h : IsValidNNCertificateOn p B i cert) :
    0 ≤ cert.validityRadius :=
  div_nonneg h.clearance_nonneg (by norm_num)

/-- Nearest-neighbour distance `d₁` is independent of tie-breaking among valid certificates. -/
theorem d₁_eq_of_valid {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N}
    {c₁ c₂ : NNCertificate N} (h₁ : IsValidNNCertificateOn p B i c₁)
    (h₂ : IsValidNNCertificateOn p B i c₂) : c₁.d₁ = c₂.d₁ :=
  le_antisymm (h₂.d₁_eq ▸ h₁.d₁_le c₂.nn h₂.nn_mem) (h₁.d₁_eq ▸ h₂.d₁_le c₁.nn h₁.nn_mem)

/-- Second-nearest distance `d₂` is independent of tie-breaking among valid certificates. -/
theorem d₂_eq_of_valid {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N}
    {c₁ c₂ : NNCertificate N} (h₁ : IsValidNNCertificateOn p B i c₁)
    (h₂ : IsValidNNCertificateOn p B i c₂) : c₁.d₂ = c₂.d₂ := by
  by_cases hnn : c₁.nn = c₂.nn
  · obtain ⟨k₂, hk₂, hd₂⟩ := h₂.exists_second
    obtain ⟨k₁, hk₁, hd₁⟩ := h₁.exists_second
    have hk₂' : k₂ ∈ (B.erase i).erase c₁.nn := hnn ▸ hk₂
    have hk₁' : k₁ ∈ (B.erase i).erase c₂.nn := hnn.symm ▸ hk₁
    exact le_antisymm (hd₂ ▸ h₁.d₂_le k₂ hk₂') (hd₁ ▸ h₂.d₂_le k₁ hk₁')
  · have hd1 : c₁.d₁ = c₂.d₁ := d₁_eq_of_valid h₁ h₂
    have hc₂_mem : c₂.nn ∈ (B.erase i).erase c₁.nn :=
      Finset.mem_erase.mpr ⟨Ne.symm hnn, h₂.nn_mem⟩
    have hc₁_mem : c₁.nn ∈ (B.erase i).erase c₂.nn :=
      Finset.mem_erase.mpr ⟨hnn, h₁.nn_mem⟩
    have h1eq : c₁.d₂ = c₁.d₁ := le_antisymm
      ((h₁.d₂_le c₂.nn hc₂_mem).trans (by rw [← h₂.d₁_eq, hd1])) h₁.d₁_le_d₂
    have h2eq : c₂.d₂ = c₂.d₁ := le_antisymm
      ((h₂.d₂_le c₁.nn hc₁_mem).trans (by rw [← h₁.d₁_eq, hd1])) h₂.d₁_le_d₂
    rw [h1eq, hd1, ← h2eq]

/-- Clearance `c_i` is independent of tie-breaking among valid certificates. -/
theorem clearance_eq_of_valid {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N}
    {c₁ c₂ : NNCertificate N} (h₁ : IsValidNNCertificateOn p B i c₁)
    (h₂ : IsValidNNCertificateOn p B i c₂) : c₁.clearance = c₂.clearance := by
  simp only [NNCertificate.clearance, d₁_eq_of_valid h₁ h₂, d₂_eq_of_valid h₁ h₂]

/-- Strictly positive clearance uniquely determines the nearest neighbour among all
`IsNearestNeighborOn` witnesses. -/
theorem nn_eq_of_clearance_pos {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N}
    {cert : NNCertificate N} (h : IsValidNNCertificateOn p B i cert) (hc : 0 < cert.clearance)
    {j : Fin N} (hj : IsNearestNeighborOn p B i j) : j = cert.nn := by
  by_contra hne
  have hjmem : j ∈ (B.erase i).erase cert.nn := Finset.mem_erase.mpr ⟨hne, hj.1⟩
  have h1 : cert.d₂ ≤ dist (p i) (p j) := h.d₂_le j hjmem
  have h2 : dist (p i) (p j) ≤ cert.d₁ := h.d₁_eq ▸ hj.2 cert.nn h.nn_mem
  have hlt : cert.d₁ < cert.d₂ := sub_pos.mp hc
  linarith

end IsValidNNCertificateOn

private theorem erase_nonempty_of_two_le {N : ℕ} {B : Finset (Fin N)} {i : Fin N}
    (hB : 2 ≤ (B.erase i).card) : (B.erase i).Nonempty :=
  Finset.card_pos.mp (by omega)

private theorem erase_erase_nonempty_of_two_le {N : ℕ} {B : Finset (Fin N)} {i j : Fin N}
    (hB : 2 ≤ (B.erase i).card) : ((B.erase i).erase j).Nonempty := by
  classical
  refine Finset.card_pos.mp ?_
  have hle := Finset.pred_card_le_card_erase (s := B.erase i) (a := j)
  omega

private noncomputable def minDistFinset {N : ℕ} (p : Fin N → X) (S : Finset (Fin N))
    (i : Fin N) : Finset (Fin N) :=
  S.filter (fun j ↦ ∀ k ∈ S, dist (p i) (p j) ≤ dist (p i) (p k))

private theorem minDistFinset_nonempty {N : ℕ} (p : Fin N → X) (S : Finset (Fin N))
    (hS : S.Nonempty) (i : Fin N) : (minDistFinset p S i).Nonempty := by
  obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image (fun k ↦ dist (p i) (p k)) hS
  exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjmin⟩⟩

private noncomputable def minDistIndex {N : ℕ} (p : Fin N → X) (S : Finset (Fin N))
    (hS : S.Nonempty) (i : Fin N) : Fin N :=
  (minDistFinset p S i).min' (minDistFinset_nonempty p S hS i)

private theorem minDistIndex_mem {N : ℕ} (p : Fin N → X) (S : Finset (Fin N)) (hS : S.Nonempty)
    (i : Fin N) : minDistIndex p S hS i ∈ S :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (minDistFinset_nonempty p S hS i))).1

private theorem minDistIndex_dist_le {N : ℕ} (p : Fin N → X) (S : Finset (Fin N))
    (hS : S.Nonempty) (i : Fin N) {k : Fin N} (hk : k ∈ S) :
    dist (p i) (p (minDistIndex p S hS i)) ≤ dist (p i) (p k) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (minDistFinset_nonempty p S hS i))).2 k hk

/-- Canonical deterministic $k=2$ nearest-neighbour certificate on subset `B`, breaking ties by
minimum index in `Fin N`. -/
noncomputable def canonicalNNCertOn {N : ℕ} (p : Fin N → X) (B : Finset (Fin N)) (i : Fin N)
    (hB : 2 ≤ (B.erase i).card) : NNCertificate N :=
  let h1 : (B.erase i).Nonempty := erase_nonempty_of_two_le hB
  let nn := minDistIndex p (B.erase i) h1 i
  let h2 : ((B.erase i).erase nn).Nonempty := erase_erase_nonempty_of_two_le hB
  let k₂ := minDistIndex p ((B.erase i).erase nn) h2 i
  ⟨nn, dist (p i) (p nn), dist (p i) (p k₂)⟩

/-- Helper lemma: `(Finset.univ.erase i).card ≥ 2` whenever `3 ≤ N`. -/
theorem two_le_card_univ_erase {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    2 ≤ ((Finset.univ : Finset (Fin N)).erase i).card := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

/-- Canonical deterministic $k=2$ nearest-neighbour certificate on all `N ≥ 3` points. -/
noncomputable def canonicalNNCert {N : ℕ} (p : Fin N → X) (i : Fin N) (hN : 3 ≤ N) :
    NNCertificate N :=
  canonicalNNCertOn p Finset.univ i (two_le_card_univ_erase hN i)

/-- `canonicalNNCertOn` is always a valid $k=2$ certificate on `B`. -/
theorem canonicalNNCertOn_valid {N : ℕ} (p : Fin N → X) (B : Finset (Fin N)) (i : Fin N)
    (hB : 2 ≤ (B.erase i).card) :
    IsValidNNCertificateOn p B i (canonicalNNCertOn p B i hB) := by
  dsimp only [canonicalNNCertOn]
  set h1 := erase_nonempty_of_two_le hB
  set nn := minDistIndex p (B.erase i) h1 i
  set h2 : ((B.erase i).erase nn).Nonempty := erase_erase_nonempty_of_two_le hB
  set k₂ := minDistIndex p ((B.erase i).erase nn) h2 i
  refine ⟨minDistIndex_mem p (B.erase i) h1 i, rfl, ?_, ?_, ?_⟩
  · intro k hk
    exact minDistIndex_dist_le p (B.erase i) h1 i hk
  · exact ⟨k₂, minDistIndex_mem p ((B.erase i).erase nn) h2 i, rfl⟩
  · intro k hk
    exact minDistIndex_dist_le p ((B.erase i).erase nn) h2 i hk

/-- `canonicalNNCert` is always globally valid for `3 ≤ N`. -/
theorem canonicalNNCert_valid {N : ℕ} (p : Fin N → X) (i : Fin N) (hN : 3 ≤ N) :
    IsValidNNCertificate p i (canonicalNNCert p i hN) :=
  canonicalNNCertOn_valid p Finset.univ i (two_le_card_univ_erase hN i)

/-- The nearest-neighbour index of `canonicalNNCertOn` agrees with any global valid certificate
whenever `0 < clearance`. -/
theorem canonicalNNCertOn_nn_eq_of_clearance_pos {N : ℕ} {p : Fin N → X} {B : Finset (Fin N)}
    {i : Fin N} (hB : 2 ≤ (B.erase i).card) {cert : NNCertificate N}
    (hcert : IsValidNNCertificateOn p B i cert) (hc : 0 < cert.clearance) :
    (canonicalNNCertOn p B i hB).nn = cert.nn :=
  hcert.nn_eq_of_clearance_pos hc (canonicalNNCertOn_valid p B i hB).isNearestNeighborOn

end MetricCertificates

/-! ### 2. Uniform spatial grid and grid records -/

/-- The integer grid cell containing `x ∈ ℝ^d` in a uniform grid of side width `h`
(`main.tex:135-136`). -/
@[expose] noncomputable def gridCell {d : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun j ↦ ⌊x j / h⌋

/-- Coordinate evaluation of `gridCell`. -/
theorem gridCell_apply {d : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    gridCell h x j = ⌊x j / h⌋ := rfl

/-- Per-point record keeping a $k=2$ certificate and its grid cell (`main.tex:133-135`). -/
@[ext]
structure GridRecord (d N : ℕ) where
  /-- The $k=2$ nearest-neighbour certificate. -/
  cert : NNCertificate N
  /-- The index cell containing the point. -/
  cell : Fin d → ℤ

/-- The $(2r + 1)^d$ Chebyshev neighbour block of grid cell `κ` at radius `r` (`r = 1` gives the
$3^d$ block in `alg:repair`, `main.tex:189`). -/
def cellBlock {d : ℕ} (κ : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (κ j - (r : ℤ)) (κ j + (r : ℤ))

/-- Membership characterization of `cellBlock`. -/
theorem mem_cellBlock_iff {d : ℕ} {κ κ' : Fin d → ℤ} {r : ℕ} :
    κ' ∈ cellBlock κ r ↔ ∀ j : Fin d, |κ' j - κ j| ≤ (r : ℤ) := by
  simp only [cellBlock, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  refine forall_congr' fun j ↦ ?_
  omega

/-- Exact cardinality of the radius-`r` grid block: `(2 * r + 1) ^ d`. -/
theorem card_cellBlock {d : ℕ} (κ : Fin d → ℤ) (r : ℕ) :
    (cellBlock κ r).card = (2 * r + 1) ^ d := by
  rw [cellBlock, Fintype.card_piFinset]
  have hcard : ∀ j : Fin d, (Finset.Icc (κ j - (r : ℤ)) (κ j + (r : ℤ))).card = 2 * r + 1 := by
    intro j
    rw [Int.card_Icc]
    omega
  simp [hcard]

/-- Exact $3^d$ cardinality of the unit neighbour block (`alg:repair`, `main.tex:189`). -/
theorem card_cellBlock_one {d : ℕ} (κ : Fin d → ℤ) :
    (cellBlock κ 1).card = 3 ^ d := by
  simpa using card_cellBlock κ 1

/-- All point indices whose grid cell lies inside `cellBlock κ r`. -/
noncomputable def gridBlockPoints {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (κ : Fin d → ℤ) (r : ℕ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j ↦ gridCell h (p j) ∈ cellBlock κ r)

/-- Membership characterization of `gridBlockPoints`. -/
theorem mem_gridBlockPoints_iff {d N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {κ : Fin d → ℤ} {r : ℕ} {j : Fin N} :
    j ∈ gridBlockPoints p h κ r ↔ gridCell h (p j) ∈ cellBlock κ r := by
  classical
  simp [gridBlockPoints]

/-! ### 3. Repair frontier, clearance pressure, and normalized entropy -/

/-- The repair frontier `F_t` for a pair of nearest-neighbour maps: indices whose nearest
neighbour changes (`main.tex:161`). -/
def repairFrontierOf {N : ℕ} (nn nn' : Fin N → Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun i ↦ nn' i ≠ nn i)

/-- Membership characterization of `repairFrontierOf`. -/
@[simp]
theorem mem_repairFrontierOf_iff {N : ℕ} {nn nn' : Fin N → Fin N} {i : Fin N} :
    i ∈ repairFrontierOf nn nn' ↔ nn' i ≠ nn i := by
  simp [repairFrontierOf]

/-- The canonical repair frontier `F_t` between pre-step points `p` and post-step points `p'`
(`main.tex:161`). -/
noncomputable def repairFrontier {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (p p' : Fin N → X) (hN : 3 ≤ N) : Finset (Fin N) :=
  repairFrontierOf (fun i ↦ (canonicalNNCert p i hN).nn)
    (fun i ↦ (canonicalNNCert p' i hN).nn)

/-- Membership characterization of `repairFrontier`. -/
theorem mem_repairFrontier_iff {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    {p p' : Fin N → X} (hN : 3 ≤ N) {i : Fin N} :
    i ∈ repairFrontier p p' hN ↔
      (canonicalNNCert p' i hN).nn ≠ (canonicalNNCert p i hN).nn := by
  simp [repairFrontier]

/-- Clearance pressure $P_t = |F_t| / N$ (`main.tex:162`). -/
@[expose] noncomputable def clearancePressure {N : ℕ} (F : Finset (Fin N)) : ℝ :=
  (F.card : ℝ) / (N : ℝ)

/-- Clearance pressure is always nonnegative. -/
theorem clearancePressure_nonneg {N : ℕ} (F : Finset (Fin N)) :
    0 ≤ clearancePressure F :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Clearance pressure is at most `1`. -/
theorem clearancePressure_le_one {N : ℕ} (F : Finset (Fin N)) :
    clearancePressure F ≤ 1 := by
  by_cases hN : N = 0
  · simp [clearancePressure, hN]
  · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [clearancePressure, div_le_one hpos]
    exact_mod_cast (F.card_le_univ.trans_eq (Fintype.card_fin N))

/-- Occupied index cells (`C = |occupiedCells cell|`, `main.tex:137`). -/
@[expose] def occupiedCells {N : ℕ} {Cell : Type*} [DecidableEq Cell] (cell : Fin N → Cell) :
    Finset Cell :=
  Finset.univ.image cell

/-- Membership characterization of `occupiedCells`. -/
theorem mem_occupiedCells_iff {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    {cell : Fin N → Cell} {κ : Cell} :
    κ ∈ occupiedCells cell ↔ ∃ i : Fin N, cell i = κ := by
  simp [occupiedCells]

/-- Occupied cells met by the frontier `F` (`m = |frontierCells cell F|`, `main.tex:500`). -/
@[expose] def frontierCells {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) : Finset Cell :=
  F.image cell

/-- Membership characterization of `frontierCells`. -/
theorem mem_frontierCells_iff {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    {cell : Fin N → Cell} {F : Finset (Fin N)} {κ : Cell} :
    κ ∈ frontierCells cell F ↔ ∃ i ∈ F, cell i = κ := by
  simp [frontierCells]

/-- Every cell met by `F` is an occupied cell. -/
theorem frontierCells_subset_occupiedCells {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) :
    frontierCells cell F ⊆ occupiedCells cell :=
  Finset.image_subset_image (Finset.subset_univ F)

/-- Hence $m \le C$ (`main.tex:500`). -/
theorem card_frontierCells_le_card_occupiedCells {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) :
    (frontierCells cell F).card ≤ (occupiedCells cell).card :=
  Finset.card_le_card (frontierCells_subset_occupiedCells cell F)

/-- Fraction $q_\kappa = |F \cap \mathrm{cell}^{-1}(\kappa)| / |F|$ of frontier points in cell
`κ` (`main.tex:163`). -/
noncomputable def cellFraction {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) (κ : Cell) : ℝ :=
  ((F.filter (fun i ↦ cell i = κ)).card : ℝ) / (F.card : ℝ)

/-- Ratio formula for `cellFraction`. -/
theorem cellFraction_eq_card_filter_div {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) (κ : Cell) :
    cellFraction cell F κ = ((F.filter (fun i ↦ cell i = κ)).card : ℝ) / (F.card : ℝ) := by
  rw [cellFraction]

/-- Probability distribution of a nonempty frontier `F` over the finite subtype of occupied cells
(`main.tex:163`). -/
noncomputable def frontierCellPMF {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) (hF : F.Nonempty) :
    PMF {κ : Cell // κ ∈ occupiedCells cell} :=
  (Cslib.Probability.PMF.uniformOfFinset F hF).map
    fun i ↦ ⟨cell i, Finset.mem_image_of_mem cell (Finset.mem_univ i)⟩

/-- The probability mass `frontierCellPMF cell F hF κ` equals `cellFraction cell F κ.1`. -/
theorem frontierCellPMF_toReal_eq_cellFraction {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) (hF : F.Nonempty)
    (κ : {κ : Cell // κ ∈ occupiedCells cell}) :
    (frontierCellPMF cell F hF κ).toReal = cellFraction cell F κ.1 := by
  classical
  rw [frontierCellPMF, Cslib.Probability.PMF.map_apply_toReal]
  have hterm : ∀ i : Fin N,
      (if κ = ⟨cell i, Finset.mem_image_of_mem cell (Finset.mem_univ i)⟩
       then (Cslib.Probability.PMF.uniformOfFinset F hF i).toReal else 0) =
        if i ∈ F.filter (fun j ↦ cell j = κ.1) then (F.card : ℝ)⁻¹ else 0 := by
    intro i
    simp only [Subtype.ext_iff, Cslib.Probability.PMF.uniformOfFinset_apply,
      Finset.mem_filter]
    by_cases hκ : κ.1 = cell i <;> by_cases hiF : i ∈ F <;>
      simp [hκ, hiF, eq_comm, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ← div_eq_mul_inv, cellFraction]

/-- Support of `frontierCellPMF` consists of the occupied cells met by `F`. -/
theorem support_frontierCellPMF_subset {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) (hF : F.Nonempty) :
    (frontierCellPMF cell F hF).support ⊆
      ((frontierCells cell F).attach.map
        ⟨fun κ ↦ ⟨κ.1, frontierCells_subset_occupiedCells cell F κ.2⟩,
          fun a b hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab)⟩ :
        Finset {κ : Cell // κ ∈ occupiedCells cell}) := by
  rintro ⟨κ, hκ⟩ hmem
  rw [frontierCellPMF, PMF.support_map] at hmem
  obtain ⟨i, hiF, hi_eq⟩ := hmem
  simp only [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hiF
  have hκ_eq : cell i = κ := congrArg Subtype.val hi_eq
  rw [Finset.mem_coe, Finset.mem_map]
  exact ⟨⟨κ, Finset.mem_image.mpr ⟨i, hiF, hκ_eq⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Normalized repair-frontier entropy $H(F_t) \in [0, 1]$ (`main.tex:166`), defined as
`entropy (frontierCellPMF cell F hF) / logb 2 C` (and `0` when `F = ∅`, matching `C = 1`). -/
noncomputable def repairFrontierEntropy {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) : ℝ :=
  if hF : F.Nonempty then
    Cslib.Probability.PMF.entropy (frontierCellPMF cell F hF) /
      Real.logb 2 (occupiedCells cell).card
  else 0

/-- Evaluation of `repairFrontierEntropy` on a nonempty frontier `F`. -/
theorem repairFrontierEntropy_of_nonempty {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) {F : Finset (Fin N)} (hF : F.Nonempty) :
    repairFrontierEntropy cell F =
      Cslib.Probability.PMF.entropy (frontierCellPMF cell F hF) /
        Real.logb 2 (occupiedCells cell).card := by
  simp [repairFrontierEntropy, hF]

/-- Evaluation of `repairFrontierEntropy` on the empty frontier `∅`. -/
@[simp]
theorem repairFrontierEntropy_empty {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) : repairFrontierEntropy cell ∅ = 0 := by
  simp [repairFrontierEntropy]

end Papers.arxiv_2606_18314
