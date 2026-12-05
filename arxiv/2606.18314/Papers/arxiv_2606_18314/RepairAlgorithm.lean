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

public import Papers.arxiv_2606_18314.Safety

import Mathlib.Data.Finset.Max

/-!
# Repair-Frontier Maintenance Algorithm and Exactness (`alg:repair` and `cor:nomiss`)

Formalizes Algorithm 1 (`\label{alg:repair}`, `main.tex:180-194`) and Corollary 1
(`\label{cor:nomiss}`, `main.tex:462-473`) for `arXiv:2606.18314`:

* **Step displacement and candidate frontier**: `maxStepDisp`, `candidateFrontier`, and the
  no-missed-failure inclusion `repairFrontier_subset_candidateFrontier`.
* **Uniform-grid ball enclosure**: `mem_gridBlockPoints_of_dist_le` (points within Euclidean
  distance `r * h` lie in the `(2r + 1)^d` Chebyshev grid block) and
  `isValidNNCertificate_of_ball_enclosed` (any $k=2$ certificate valid on a block enclosing two
  neighbours within radius `R` is globally valid).
* **Repair-frontier maintenance (`repairStep`, `repairStepFixedBlock`) and Corollary 1
  (`corollary_nomiss`)**: the detected set `{i : c_i ≤ 4 * ε}` contains the true failure frontier
  `F_t`, undetected points retain exact unique nearest neighbours, and recomputing detected points
  from adaptively widened enclosing blocks keeps the global nearest-neighbour relation (and full
  $k=2$ certificates on the detected set) exact after every step.
-/

public section

namespace Papers.arxiv_2606_18314

/-! ### 1. Maximum step displacement and candidate frontier -/

section StepFrontier

variable {X : Type*} [PseudoMetricSpace X]

/-- Maximum per-step displacement $\varepsilon_t = \max_i d(p_i, p'_i)$ (`main.tex:173, 185`),
totalized to `0` when `N = 0`. -/
noncomputable def maxStepDisp {N : ℕ} (p p' : Fin N → X) : ℝ :=
  if hN : 0 < N then
    (Finset.univ : Finset (Fin N)).sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
      (fun i ↦ dist (p i) (p' i))
  else 0

/-- Every point moves by at most `maxStepDisp p p'`. -/
theorem dist_le_maxStepDisp {N : ℕ} (p p' : Fin N → X) (i : Fin N) :
    dist (p i) (p' i) ≤ maxStepDisp p p' := by
  have hN : 0 < N := Fin.pos i
  simp only [maxStepDisp, hN, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j ↦ dist (p j) (p' j)) (Finset.mem_univ i)

/-- Maximum step displacement is nonnegative. -/
theorem maxStepDisp_nonneg {N : ℕ} (p p' : Fin N → X) : 0 ≤ maxStepDisp p p' := by
  by_cases hN : 0 < N
  · exact dist_nonneg.trans (dist_le_maxStepDisp p p' ⟨0, hN⟩)
  · simp [maxStepDisp, hN]

/-- The candidate repair frontier $F_{\mathrm{cand}} = \{i : c_i \le 4\varepsilon\}$
(`alg:repair`, line 2, `main.tex:186`). -/
noncomputable def candidateFrontier {N : ℕ} (cert : Fin N → NNCertificate N) (ε : ℝ) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i ↦ (cert i).clearance ≤ 4 * ε)

/-- Membership characterization of `candidateFrontier`. -/
theorem mem_candidateFrontier_iff {N : ℕ} {cert : Fin N → NNCertificate N} {ε : ℝ} {i : Fin N} :
    i ∈ candidateFrontier cert ε ↔ (cert i).clearance ≤ 4 * ε := by
  classical
  simp [candidateFrontier]

/-- **No missed failures (`cor:nomiss`, part 1, `main.tex:464`)**: for any valid pre-step and
post-step certificates and step bound `ε`, every failed certificate lies in `candidateFrontier`. -/
theorem repairFrontierOf_subset_candidateFrontier {N : ℕ} {p p' : Fin N → X}
    {cert cert' : Fin N → NNCertificate N} {ε : ℝ}
    (hcert : ∀ i : Fin N, IsValidNNCertificate p i (cert i))
    (hcert' : ∀ i : Fin N, IsValidNNCertificate p' i (cert' i))
    (hstep : ∀ j : Fin N, dist (p j) (p' j) ≤ ε) :
    repairFrontierOf (fun i ↦ (cert i).nn) (fun i ↦ (cert' i).nn) ⊆
      candidateFrontier cert ε := by
  intro i hi
  rw [mem_repairFrontierOf_iff] at hi
  rw [mem_candidateFrontier_iff]
  by_contra hnot
  push Not at hnot
  exact hi (lemma_safe_valid (hcert i) (hcert' i) hstep hnot)

/-- Canonical no-missed-failure inclusion using `maxStepDisp p p'` (`main.tex:172, 464`). -/
theorem repairFrontier_subset_candidateFrontier {N : ℕ} (hN : 3 ≤ N) (p p' : Fin N → X) :
    repairFrontier p p' hN ⊆
      candidateFrontier (fun i ↦ canonicalNNCert p i hN) (maxStepDisp p p') := by
  intro i hi
  rw [mem_repairFrontier_iff] at hi
  exact repairFrontierOf_subset_candidateFrontier
    (fun j ↦ canonicalNNCert_valid p j hN)
    (fun j ↦ canonicalNNCert_valid p' j hN)
    (dist_le_maxStepDisp p p')
    (mem_repairFrontierOf_iff.mpr hi)

end StepFrontier

/-! ### 2. Uniform-grid ball enclosure and block exactness -/

/-- **Grid block ball enclosure**: in a uniform grid of side width `h > 0`, every point `p j`
within Euclidean distance `r * h` of `p i` belongs to the radius-`r` grid block around
`gridCell h (p i)`. -/
theorem mem_gridBlockPoints_of_dist_le {d N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin d)}
    {h : ℝ} (hh : 0 < h) {i j : Fin N} {r : ℕ} (hdist : dist (p i) (p j) ≤ (r : ℝ) * h) :
    j ∈ gridBlockPoints p h (gridCell h (p i)) r := by
  rw [mem_gridBlockPoints_iff, mem_cellBlock_iff]
  intro a
  have hcoord : |p j a - p i a| ≤ (r : ℝ) * h := by
    have hle : ‖(p j - p i) a‖ ≤ ‖p j - p i‖ := PiLp.norm_apply_le (p j - p i) a
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hle
    rw [dist_comm, dist_eq_norm] at hdist
    exact hle.trans hdist
  have hdiv : |p j a / h - p i a / h| ≤ (r : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr hcoord
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
  have hfl_hi : ⌊p j a / h⌋ ≤ ⌊p i a / h⌋ + (r : ℤ) := by
    have h1 : p j a / h ≤ p i a / h + ((r : ℤ) : ℝ) := by
      push_cast; linarith
    calc ⌊p j a / h⌋ ≤ ⌊p i a / h + ((r : ℤ) : ℝ)⌋ := Int.floor_mono h1
      _ = ⌊p i a / h⌋ + (r : ℤ) := Int.floor_add_intCast (p i a / h) (r : ℤ)
  have hfl_lo : ⌊p i a / h⌋ - (r : ℤ) ≤ ⌊p j a / h⌋ := by
    have h1 : p i a / h - ((r : ℤ) : ℝ) ≤ p j a / h := by
      push_cast; linarith
    calc ⌊p i a / h⌋ - (r : ℤ) = ⌊p i a / h - ((r : ℤ) : ℝ)⌋ :=
        (Int.floor_sub_intCast (p i a / h) (r : ℤ)).symm
      _ ≤ ⌊p j a / h⌋ := Int.floor_mono h1
  rw [gridCell_apply, gridCell_apply, abs_le]
  omega

/-- **Block-enclosure global exactness (`cor:nomiss`, `main.tex:470-471`)**: if a search block `B`
contains every point within distance `R` of `p i`, and at least two distinct neighbours of `i` lie
within distance `R`, then any $k=2$ certificate valid on `B` is globally valid on all `Fin N`. -/
theorem isValidNNCertificate_of_ball_enclosed {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    {p : Fin N → X} {B : Finset (Fin N)} {i : Fin N} {R : ℝ}
    (hball : ∀ j : Fin N, dist (p i) (p j) ≤ R → j ∈ B)
    (htwo : 2 ≤ ((Finset.univ.erase i).filter (fun j ↦ dist (p i) (p j) ≤ R)).card)
    {cert : NNCertificate N} (hcert : IsValidNNCertificateOn p B i cert) :
    IsValidNNCertificate p i cert := by
  classical
  set ballN := (Finset.univ.erase i).filter (fun j ↦ dist (p i) (p j) ≤ R)
  have hsub : ballN ⊆ B.erase i := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_erase] at hj
    exact Finset.mem_erase.mpr ⟨hj.1.1, hball j hj.2⟩
  have hd1_le_R : cert.d₁ ≤ R := by
    have hne : ballN.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    have haR : dist (p i) (p a) ≤ R := (Finset.mem_filter.mp ha).2
    exact (hcert.d₁_le a (hsub ha)).trans haR
  have hd2_le_R : cert.d₂ ≤ R := by
    have hcard_er : 1 ≤ (ballN.erase cert.nn).card := by
      have hpred := Finset.pred_card_le_card_erase (s := ballN) (a := cert.nn)
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (ballN.erase cert.nn).card)
    have hb_ne : b ≠ cert.nn := (Finset.mem_erase.mp hb).1
    have hb_ball : b ∈ ballN := (Finset.mem_erase.mp hb).2
    have hbR : dist (p i) (p b) ≤ R := (Finset.mem_filter.mp hb_ball).2
    have hb_mem : b ∈ (B.erase i).erase cert.nn := Finset.mem_erase.mpr ⟨hb_ne, hsub hb_ball⟩
    exact (hcert.d₂_le b hb_mem).trans hbR
  refine ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hcert.nn_mem).1, Finset.mem_univ _⟩,
    hcert.d₁_eq, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkR : dist (p i) (p k) ≤ R
    · exact hcert.d₁_le k (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, hball k hkR⟩)
    · push Not at hkR
      exact hd1_le_R.trans hkR.le
  · obtain ⟨k₂, hk₂, hd₂⟩ := hcert.exists_second
    have hk₂_ne_nn : k₂ ≠ cert.nn := (Finset.mem_erase.mp hk₂).1
    have hk₂_ne_i : k₂ ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).1
    exact ⟨k₂, Finset.mem_erase.mpr ⟨hk₂_ne_nn,
      Finset.mem_erase.mpr ⟨hk₂_ne_i, Finset.mem_univ k₂⟩⟩, hd₂⟩
  · intro k hk
    by_cases hkR : dist (p i) (p k) ≤ R
    · have hk_ne_nn : k ≠ cert.nn := (Finset.mem_erase.mp hk).1
      have hk_ne_i : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact hcert.d₂_le k (Finset.mem_erase.mpr
        ⟨hk_ne_nn, Finset.mem_erase.mpr ⟨hk_ne_i, hball k hkR⟩⟩)
    · push Not at hkR
      exact hd2_le_R.trans hkR.le

/-- Existence of a finite Chebyshev grid radius `r ≥ 1` enclosing at least two neighbours of `i`
within Euclidean ball radius `r * h`, for any `3 ≤ N` and `0 < h`. -/
theorem exists_enclosing_grid_radius {d N : ℕ} (p' : Fin N → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (hN : 3 ≤ N) (i : Fin N) :
    ∃ r : ℕ, 1 ≤ r ∧
      2 ≤ ((Finset.univ.erase i).filter (fun j ↦ dist (p' i) (p' j) ≤ (r : ℝ) * h)).card := by
  classical
  have hne : (Finset.univ.erase i).Nonempty :=
    Finset.card_pos.mp (by have := two_le_card_univ_erase hN i; omega)
  let D : ℝ := (Finset.univ.erase i).sup' hne (fun j ↦ dist (p' i) (p' j))
  let r : ℕ := max 1 ⌈D / h⌉₊
  refine ⟨r, le_max_left 1 _, ?_⟩
  have hall : (Finset.univ.erase i).filter (fun j ↦ dist (p' i) (p' j) ≤ (r : ℝ) * h) =
      Finset.univ.erase i := by
    rw [Finset.filter_eq_self]
    intro j hj
    have hjD : dist (p' i) (p' j) ≤ D := Finset.le_sup' (f := fun k ↦ dist (p' i) (p' k)) hj
    have hceil : D / h ≤ (r : ℝ) :=
      (Nat.le_ceil (D / h)).trans (by exact_mod_cast le_max_right 1 ⌈D / h⌉₊)
    exact hjD.trans ((div_le_iff₀ hh).mp hceil)
  rw [hall]
  exact two_le_card_univ_erase hN i

/-- Minimal adaptive grid block radius `r ≥ 1` enclosing at least two neighbours of `i` within
Euclidean distance `r * h` (`cor:nomiss`, `main.tex:470`). -/
noncomputable def adaptiveBlockRadius {d N : ℕ} (p' : Fin N → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (hN : 3 ≤ N) (i : Fin N) : ℕ := by
  classical
  exact Nat.find (exists_enclosing_grid_radius p' hh hN i)

/-- The adaptive block radius satisfies `1 ≤ r` and encloses at least two neighbours within
distance `r * h`. -/
theorem adaptiveBlockRadius_spec {d N : ℕ} (p' : Fin N → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (hN : 3 ≤ N) (i : Fin N) :
    1 ≤ adaptiveBlockRadius p' hh hN i ∧
      2 ≤ ((Finset.univ.erase i).filter
        (fun j ↦ dist (p' i) (p' j) ≤ (adaptiveBlockRadius p' hh hN i : ℝ) * h)).card := by
  classical
  exact Nat.find_spec (exists_enclosing_grid_radius p' hh hN i)

/-- The adaptively widened grid block contains at least two distinct neighbours of `i`. -/
theorem two_le_card_adaptiveGridBlock_erase {d N : ℕ} (p' : Fin N → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (hN : 3 ≤ N) (i : Fin N) :
    2 ≤ ((gridBlockPoints p' h (gridCell h (p' i))
      (adaptiveBlockRadius p' hh hN i)).erase i).card := by
  classical
  have hspec := (adaptiveBlockRadius_spec p' hh hN i).2
  refine hspec.trans (Finset.card_le_card fun j hj ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_erase] at hj
  exact Finset.mem_erase.mpr ⟨hj.1.1, mem_gridBlockPoints_of_dist_le hh hj.2⟩

/-! ### 3. Algorithm 1 (`alg:repair`) and Corollary 1 (`cor:nomiss`) -/

/-- **Algorithm 1 (`alg:repair`, `main.tex:180-194`, with adaptive widening per `cor:nomiss`)**:
computes $\varepsilon = \max_i \|p'_i - p_i\|$, forms the candidate frontier
$F = \{i : c_i \le 4\varepsilon\}$, updates all grid cells, and for each occupied cell $\kappa$
meeting $F$ recomputes the $k=2$ certificates of $i \in F \cap \kappa$ from the adaptively widened
grid block around $\kappa$. -/
noncomputable def repairStep {d N : ℕ} (p p' : Fin N → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (hN : 3 ≤ N) (rec : Fin N → GridRecord d N) :
    Fin N → GridRecord d N := by
  classical
  let ε := maxStepDisp p p'
  let F := candidateFrontier (fun i ↦ (rec i).cert) ε
  exact fun i ↦
    let κ' := gridCell h (p' i)
    if i ∈ F then
      let B := gridBlockPoints p' h κ' (adaptiveBlockRadius p' hh hN i)
      ⟨canonicalNNCertOn p' B i (two_le_card_adaptiveGridBlock_erase p' hh hN i), κ'⟩
    else
      ⟨(rec i).cert, κ'⟩

/-- Fixed unit-$3^d$ block pass of Algorithm 1 (`main.tex:189`), used when the $3^d$ block around
each frontier point already contains at least two neighbours. -/
noncomputable def repairStepFixedBlock {d N : ℕ} (p p' : Fin N → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (rec : Fin N → GridRecord d N)
    (hblock : ∀ i ∈ candidateFrontier (fun j ↦ (rec j).cert) (maxStepDisp p p'),
      2 ≤ ((gridBlockPoints p' h (gridCell h (p' i)) 1).erase i).card) :
    Fin N → GridRecord d N := by
  classical
  let ε := maxStepDisp p p'
  let F := candidateFrontier (fun i ↦ (rec i).cert) ε
  exact fun i ↦
    let κ' := gridCell h (p' i)
    if hi : i ∈ F then
      let B := gridBlockPoints p' h κ' 1
      ⟨canonicalNNCertOn p' B i (hblock i hi), κ'⟩
    else
      ⟨(rec i).cert, κ'⟩

/-- Every point updated by `repairStep` has its grid cell updated to `gridCell h (p' i)`. -/
theorem repairStep_cell {d N : ℕ} (p p' : Fin N → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (hN : 3 ≤ N) (rec : Fin N → GridRecord d N) (i : Fin N) :
    (repairStep p p' hh hN rec i).cell = gridCell h (p' i) := by
  classical
  dsimp only [repairStep]
  split_ifs <;> rfl

/-- **Corollary 1 (`cor:nomiss`, `main.tex:462-473`)**: for any valid pre-step certificates `rec`,
Algorithm 1 (`repairStep`) misses no invalidated certificate, recomputes exact global $k=2$
certificates on every detected point `i ∈ {j : c_j ≤ 4ε}`, keeps the strictly unique nearest
neighbour intact on every undetected point, and preserves exactness of the nearest-neighbour
relation across all `N` points after the step. -/
theorem corollary_nomiss {d N : ℕ} (p p' : Fin N → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (hN : 3 ≤ N) {rec : Fin N → GridRecord d N}
    (hvalid : ∀ i : Fin N, IsValidNNCertificate p i (rec i).cert) :
    let ε := maxStepDisp p p'
    let F := candidateFrontier (fun i ↦ (rec i).cert) ε
    let rec' := repairStep p p' hh hN rec
    (repairFrontierOf (fun i ↦ (rec i).cert.nn) (fun i ↦ (rec' i).cert.nn) ⊆ F) ∧
    (∀ i : Fin N, (rec' i).cell = gridCell h (p' i)) ∧
    (∀ i : Fin N, IsNearestNeighbor p' i (rec' i).cert.nn) ∧
    (∀ i ∈ F, IsValidNNCertificate p' i (rec' i).cert) ∧
    (∀ i ∉ F, (rec' i).cert = (rec i).cert ∧
      ∀ j : Fin N, IsNearestNeighbor p' i j → j = (rec' i).cert.nn) := by
  classical
  dsimp only
  set ε := maxStepDisp p p'
  set F := candidateFrontier (fun i ↦ (rec i).cert) ε
  set rec' := repairStep p p' hh hN rec
  have hrecomp : ∀ i ∈ F, IsValidNNCertificate p' i (rec' i).cert := by
    intro i hi
    have hi' : i ∈ candidateFrontier (fun j ↦ (rec j).cert) (maxStepDisp p p') := hi
    have hcert_eq : (rec' i).cert =
        canonicalNNCertOn p' (gridBlockPoints p' h (gridCell h (p' i))
          (adaptiveBlockRadius p' hh hN i)) i
          (two_le_card_adaptiveGridBlock_erase p' hh hN i) := by
      simp only [rec', repairStep, hi', ↓reduceIte]
    rw [hcert_eq]
    exact isValidNNCertificate_of_ball_enclosed
      (R := (adaptiveBlockRadius p' hh hN i : ℝ) * h)
      (fun j hj ↦ mem_gridBlockPoints_of_dist_le hh hj)
      (adaptiveBlockRadius_spec p' hh hN i).2
      (canonicalNNCertOn_valid p' _ i _)
  have hundet : ∀ i ∉ F, (rec' i).cert = (rec i).cert ∧
      ∀ j : Fin N, IsNearestNeighbor p' i j → j = (rec' i).cert.nn := by
    intro i hi
    have hi' : i ∉ candidateFrontier (fun j ↦ (rec j).cert) (maxStepDisp p p') := hi
    have hcert_eq : (rec' i).cert = (rec i).cert := by
      simp only [rec', repairStep, hi', ↓reduceIte]
    refine ⟨hcert_eq, fun j hj ↦ ?_⟩
    have hsafe : 4 * ε < (rec i).cert.clearance := by
      rw [mem_candidateFrontier_iff] at hi
      linarith
    rw [hcert_eq]
    exact lemma_safe (hvalid i) (dist_le_maxStepDisp p p') hsafe hj
  have hnn_all : ∀ i : Fin N, IsNearestNeighbor p' i (rec' i).cert.nn := by
    intro i
    by_cases hi : i ∈ F
    · exact (hrecomp i hi).isNearestNeighbor
    · have hcanon := (canonicalNNCert_valid p' i hN).isNearestNeighbor
      have heq := (hundet i hi).2 _ hcanon
      exact heq ▸ hcanon
  have hsub : repairFrontierOf (fun i ↦ (rec i).cert.nn) (fun i ↦ (rec' i).cert.nn) ⊆ F := by
    intro i hi
    rw [mem_repairFrontierOf_iff] at hi
    by_contra hnot
    exact hi (congrArg NNCertificate.nn (hundet i hnot).1)
  exact ⟨hsub, repairStep_cell p p' hh hN rec, hnn_all, hrecomp, hundet⟩

/-- Exactness of the fixed-$3^d$ block pass (`repairStepFixedBlock`) whenever every detected point
has at least two neighbours within distance `h` (`main.tex:189, 414-416`). -/
theorem repairStepFixedBlock_exact {d N : ℕ} (p p' : Fin N → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (hN : 3 ≤ N) {rec : Fin N → GridRecord d N}
    (hvalid : ∀ i : Fin N, IsValidNNCertificate p i (rec i).cert)
    (henclose : ∀ i ∈ candidateFrontier (fun j ↦ (rec j).cert) (maxStepDisp p p'),
      2 ≤ ((Finset.univ.erase i).filter (fun j ↦ dist (p' i) (p' j) ≤ h)).card) :
    let hblock : ∀ i ∈ candidateFrontier (fun j ↦ (rec j).cert) (maxStepDisp p p'),
        2 ≤ ((gridBlockPoints p' h (gridCell h (p' i)) 1).erase i).card := fun i hi ↦
      (henclose i hi).trans (Finset.card_le_card fun j hj ↦ by
        rw [Finset.mem_filter, Finset.mem_erase] at hj
        exact Finset.mem_erase.mpr ⟨hj.1.1,
          mem_gridBlockPoints_of_dist_le (r := 1) hh (by simpa using hj.2)⟩)
    ∀ i : Fin N, IsNearestNeighbor p' i (repairStepFixedBlock p p' h rec hblock i).cert.nn := by
  classical
  intro hblock i
  by_cases hi : i ∈ candidateFrontier (fun j ↦ (rec j).cert) (maxStepDisp p p')
  · have hcert_eq : (repairStepFixedBlock p p' h rec hblock i).cert =
        canonicalNNCertOn p' (gridBlockPoints p' h (gridCell h (p' i)) 1) i (hblock i hi) := by
      simp only [repairStepFixedBlock, hi, ↓reduceDIte]
    rw [hcert_eq]
    have hval := isValidNNCertificate_of_ball_enclosed (R := h)
      (fun j hj ↦ mem_gridBlockPoints_of_dist_le (r := 1) hh (by simpa using hj))
      (henclose i hi)
      (canonicalNNCertOn_valid p' (gridBlockPoints p' h (gridCell h (p' i)) 1) i (hblock i hi))
    exact hval.isNearestNeighbor
  · have hcert_eq : (repairStepFixedBlock p p' h rec hblock i).cert = (rec i).cert := by
      simp only [repairStepFixedBlock, hi, ↓reduceDIte]
    rw [hcert_eq]
    have hsafe : 4 * maxStepDisp p p' < (rec i).cert.clearance := by
      rw [mem_candidateFrontier_iff] at hi
      linarith
    have hcanon := (canonicalNNCert_valid p' i hN).isNearestNeighbor
    have heq := lemma_safe (hvalid i) (dist_le_maxStepDisp p p') hsafe hcanon
    exact heq ▸ hcanon

end Papers.arxiv_2606_18314
