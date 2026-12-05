module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Hai, V. S. T. Long, N. M. Nam, and
   N. D. Yen, "Stability Analysis of Generalized Multi-Source Weber Problems",
   arXiv:2609.16703 (v1), https://arxiv.org/abs/2609.16703v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16703.LipschitzStability

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Stability Analysis of Global Solution Mappings for Generalized Multi-Source Weber Problems

Explicit generalized-ball localization and compactness of the global optimal solution set,
one-dimensional counterexamples to lower and inner semicontinuity of the global solution mapping,
and topological upper semicontinuity of the global solution mapping under pairwise distinct demand
points, from N. H. Hai, V. S. T. Long, N. M. Nam, and N. D. Yen, *Stability Analysis of Generalized
Multi-Source Weber Problems* (`arXiv:2609.16703v1`).

## Main declarations

- `MultiSourceWeber.demandCoverRadius`, `MultiSourceWeber.demandCoverRadius_nonneg`,
  `MultiSourceWeber.mem_iInter_genClosedBall_of_mem_gmwpGlobalSol`,
  `MultiSourceWeber.gmwpGlobalSol_subset_piLpSet_iInter`,
  `MultiSourceWeber.isCompact_gmwpGlobalSol`: explicit generalized closed-ball intersection bound
  and compactness of the global optimal solution set $S(a)$.
- `MultiSourceWeber.ex44UnitBall`, `MultiSourceWeber.euc1`, `MultiSourceWeber.ex44BaseData`,
  `MultiSourceWeber.ex44PerturbedData`, `MultiSourceWeber.ex44OpenSet`,
  `MultiSourceWeber.ex44GraphWitness`, `MultiSourceWeber.gmwpOptVal_ex44BaseData`,
  `MultiSourceWeber.gmwpOptVal_ex44PerturbedData`,
  `MultiSourceWeber.gmwpGlobalSol_ex44BaseData_eq`,
  `MultiSourceWeber.gmwpGlobalSol_ex44PerturbedData_eq`,
  `MultiSourceWeber.ex44_swapped_mem_and_notMem_unswapped`,
  `MultiSourceWeber.ex44_perturbed_swapped_mem_and_notMem_unswapped`,
  `MultiSourceWeber.not_isInnerSemicontinuousAt_gmwpGlobalSol_ex44`,
  `MultiSourceWeber.not_isLowerSemicontinuousAt_gmwpGlobalSol_ex44`: explicit $1$-dimensional
  $3$-demand, $2$-facility benchmark demonstrating failure of inner and lower semicontinuity of $S$.
- `MultiSourceWeber.isUpperSemicontinuousAt_gmwpGlobalSol`,
  `MultiSourceWeber.isUpperSemicontinuousAt_gmwpGlobalSol_closedBall_one`,
  `MultiSourceWeber.isUpperSemicontinuousAt_paramGlobalSol_euclideanWeber`: upper semicontinuity of
  the global solution mapping $S$ at pairwise distinct demand configurations and its Euclidean-norm
  specialization.

## Source correspondence

Source preprint: `arXiv:2609.16703v1` (`HLNY-GMWP-260915.tex`, Section 4, `\label{sec4}`).

- `\label{Compactball}`, `\label{coverball}`, `\label{indexradius}`, `\label{defsolutionfunctions}`,
  `\label{solutionfunctionwp}`: `demandCoverRadius`, `demandCoverRadius_nonneg`,
  `mem_iInter_genClosedBall_of_mem_gmwpGlobalSol`, `gmwpGlobalSol_subset_piLpSet_iInter`,
  `isCompact_gmwpGlobalSol`.
- `\label{ex_LSC_failure}`, `\label{reinner}`: `ex44UnitBall`, `euc1`, `norm_euc1`,
  `gauge_ex44UnitBall`, `ex44BaseData`, `injective_ex44BaseData`, `ex44PerturbedData`,
  `tendsto_ex44PerturbedData`, `tendsto_ex44PerturbedData_atTop`, `ex44OpenSet`,
  `isOpen_ex44OpenSet`, `ex44GraphWitness`, `gmwpOptVal_ex44BaseData`,
  `gmwpOptVal_ex44PerturbedData`, `gmwpGlobalSol_ex44BaseData_eq`,
  `gmwpGlobalSol_ex44PerturbedData_eq`, `ex44_swapped_mem_and_notMem_unswapped`,
  `ex44_perturbed_swapped_mem_and_notMem_unswapped`, `ex44GraphWitness_mem_inter`,
  `gmwpGlobalSol_ex44PerturbedData_inter_eq_empty`,
  `not_isInnerSemicontinuousAt_gmwpGlobalSol_ex44`,
  `not_isLowerSemicontinuousAt_gmwpGlobalSol_ex44`.
- `\label{uscw}` and the concluding Euclidean-norm remark of Section 4:
  `isUpperSemicontinuousAt_gmwpGlobalSol`, `isUpperSemicontinuousAt_gmwpGlobalSol_closedBall_one`,
  `isUpperSemicontinuousAt_paramGlobalSol_euclideanWeber`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2609_16703.MultiSourceWeber

/-! ### Demand cover radius and generalized-ball localization of global solutions -/

/-- Radius $r^i = (\|F\| \|F^\circ\| + 1) \max_{p \in I} \rho_F(a^i - a^p)$ of the generalized
closed ball centered at demand point $a^i$ covering every component of any global optimal solution
of GMWP. -/
noncomputable def demandCoverRadius {n m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) (i : Fin m) : ℝ :=
  (setNorm F * setNorm (InnerProductSpace.oneSidedPolar F) + 1) *
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun p : Fin m ↦ gauge F (a i - a p))

theorem demandCoverRadius_def {n m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) (i : Fin m) :
    demandCoverRadius F a i =
      (setNorm F * setNorm (InnerProductSpace.oneSidedPolar F) + 1) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i⟩)
          (fun p : Fin m ↦ gauge F (a i - a p)) := rfl

/-- Nonnegativity of `demandCoverRadius F a i` when $0 \in \mathrm{int}(F)$. -/
theorem demandCoverRadius_nonneg {n m : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) (i : Fin m) :
    0 ≤ demandCoverRadius F a i := by
  rw [demandCoverRadius_def]
  refine mul_nonneg (add_nonneg (mul_nonneg (setNorm_nonneg_of_zero_mem_interior hF_int)
    (setNorm_oneSidedPolar_nonneg F)) zero_le_one) ?_
  exact (gauge_nonneg _).trans
    (Finset.le_sup' (fun p : Fin m ↦ gauge F (a i - a p)) (Finset.mem_univ i))

/-- For $1 \le k \le m$, compact convex $F \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(F)$, and
pairwise distinct demand points $a^1, \dots, a^m$, every facility $x^j$ of any global optimal
solution $x \in S(a)$ of GMWP belongs to $\bigcap_{i \in I} \mathbb{B}_F[a^i; r^i]$. -/
theorem mem_iInter_genClosedBall_of_mem_gmwpGlobalSol {n k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} (ha_inj : Function.Injective a)
    {x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))} (hx : x ∈ gmwpGlobalSol F a)
    (j : Fin k) :
    x j ∈ ⋂ i : Fin m, genClosedBall F (a i) (demandCoverRadius F a i) := by
  classical
  rw [mem_iInter]
  intro i₀
  by_contra hxj_not
  have hgt_rad : demandCoverRadius F a i₀ < gauge F (x j - a i₀) :=
    lt_of_not_ge (mt mem_genClosedBall_iff.mpr hxj_not)
  have hmauthuan : ∀ i : Fin m, gauge F (a i₀ - a i) < gauge F (x j - a i) := fun i ↦ by
    let C : ℝ := setNorm F * setNorm (InnerProductSpace.oneSidedPolar F)
    have hC_nonneg : 0 ≤ C := mul_nonneg (setNorm_nonneg_of_zero_mem_interior hF_int)
      (setNorm_oneSidedPolar_nonneg F)
    let M₀ : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
      (fun p : Fin m ↦ gauge F (a i₀ - a p))
    have hrad_eq : demandCoverRadius F a i₀ = (C + 1) * M₀ := demandCoverRadius_def F a i₀
    have hsub_le : gauge F (x j - a i₀) - gauge F (a i - a i₀) ≤ gauge F (x j - a i) := by
      have hvec : (x j - a i₀) - (a i - a i₀) = x j - a i := by abel
      rw [← hvec]
      exact gauge_sub_le_gauge_sub hF_conv hF_int (x j - a i₀) (a i - a i₀)
    have hasym : gauge F (a i - a i₀) ≤ C * gauge F (a i₀ - a i) := by
      have hneg : -(a i - a i₀) = a i₀ - a i := by abel
      simpa only [C, hneg] using
        gauge_le_setNorm_mul_polar_mul_gauge_neg hF_cpt hF_conv hF_int (a i - a i₀)
    have hle_M₀ : gauge F (a i₀ - a i) ≤ M₀ :=
      Finset.le_sup' (fun p : Fin m ↦ gauge F (a i₀ - a p)) (Finset.mem_univ i)
    have hC_mul : C * gauge F (a i₀ - a i) ≤ C * M₀ := mul_le_mul_of_nonneg_left hle_M₀ hC_nonneg
    linarith
  by_cases hatt : IsAttractive F a x j
  · obtain ⟨iStar, hiStar⟩ := isAttractive_iff_exists_index.mp hatt
    let xBar : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) :=
      WithLp.toLp 2 (Function.update x.ofLp j (a i₀))
    have hle_all : ∀ i : Fin m, minFacilityGauge F xBar (a i) ≤ minFacilityGauge F x (a i) :=
      fun i ↦ by
        obtain ⟨s, hs⟩ := exists_eq_minFacilityGauge F x (a i) hk
        by_cases hsj : s = j
        · subst hsj
          calc minFacilityGauge F xBar (a i)
              ≤ gauge F (xBar s - a i) := minFacilityGauge_le F xBar (a i) s
            _ = gauge F (a i₀ - a i) := by simp [xBar]
            _ ≤ gauge F (x s - a i) := (hmauthuan i).le
            _ = minFacilityGauge F x (a i) := hs
        · calc minFacilityGauge F xBar (a i)
              ≤ gauge F (xBar s - a i) := minFacilityGauge_le F xBar (a i) s
            _ = gauge F (x s - a i) := by simp [xBar, hsj]
            _ = minFacilityGauge F x (a i) := hs
    have hlt_star : minFacilityGauge F xBar (a iStar) < minFacilityGauge F x (a iStar) := by
      calc minFacilityGauge F xBar (a iStar)
          ≤ gauge F (xBar j - a iStar) := minFacilityGauge_le F xBar (a iStar) j
        _ = gauge F (a i₀ - a iStar) := by simp [xBar]
        _ < gauge F (x j - a iStar) := hmauthuan iStar
        _ = minFacilityGauge F x (a iStar) := hiStar
    have hobj_lt : gmwpObj F xBar a < gmwpObj F x a := by
      rw [gmwpObj_def, gmwpObj_def]
      exact Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨iStar, Finset.mem_univ iStar, hlt_star⟩
    exact hobj_lt.not_ge (mem_gmwpGlobalSol_iff.mp hx xBar)
  · let Sx : Finset (EuclideanSpace ℝ (Fin n)) := (Finset.univ.erase j).image x
    let Sa : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image a
    have hcard_lt : Sx.card < Sa.card := by
      have hSx : Sx.card ≤ k - 1 := by
        calc Sx.card ≤ (Finset.univ.erase j).card := Finset.card_image_le
          _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      have hSa : Sa.card = m := by
        rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
      omega
    have hnot_sub : ¬ (Sa ⊆ Sx) := fun hsub ↦ hcard_lt.not_ge (Finset.card_le_card hsub)
    obtain ⟨p, hpSa, hpSx⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨iStar, _, rfl⟩ := Finset.mem_image.mp hpSa
    have hne_star : ∀ s : Fin k, s ≠ j → x s ≠ a iStar := fun s hsj hxs ↦
      hpSx (Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hsj, Finset.mem_univ s⟩, hxs⟩)
    let xHat : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) :=
      WithLp.toLp 2 (Function.update x.ofLp j (a iStar))
    have hle_all : ∀ i : Fin m, minFacilityGauge F xHat (a i) ≤ minFacilityGauge F x (a i) :=
      fun i ↦ by
        obtain ⟨s, hs⟩ := exists_eq_minFacilityGauge F x (a i) hk
        have hsj : s ≠ j := fun h_eq ↦
          hatt (isAttractive_iff_exists_index.mpr ⟨i, h_eq ▸ hs⟩)
        calc minFacilityGauge F xHat (a i)
            ≤ gauge F (xHat s - a i) := minFacilityGauge_le F xHat (a i) s
          _ = gauge F (x s - a i) := by simp [xHat, hsj]
          _ = minFacilityGauge F x (a i) := hs
    have hlt_star : minFacilityGauge F xHat (a iStar) < minFacilityGauge F x (a iStar) := by
      have hhat_nonpos : minFacilityGauge F xHat (a iStar) ≤ 0 := by
        calc minFacilityGauge F xHat (a iStar)
            ≤ gauge F (xHat j - a iStar) := minFacilityGauge_le F xHat (a iStar) j
          _ = 0 := by simp [xHat]
      obtain ⟨s, hs⟩ := exists_eq_minFacilityGauge F x (a iStar) hk
      have hsj : s ≠ j := fun h_eq ↦
        hatt (isAttractive_iff_exists_index.mpr ⟨iStar, h_eq ▸ hs⟩)
      have hx_pos : 0 < minFacilityGauge F x (a iStar) := by
        rw [← hs, gauge_pos_iff_of_isCompact hF_cpt hF_int]
        exact sub_ne_zero.mpr (hne_star s hsj)
      exact hhat_nonpos.trans_lt hx_pos
    have hobj_lt : gmwpObj F xHat a < gmwpObj F x a := by
      rw [gmwpObj_def, gmwpObj_def]
      exact Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨iStar, Finset.mem_univ iStar, hlt_star⟩
    exact hobj_lt.not_ge (mem_gmwpGlobalSol_iff.mp hx xHat)

/-- For $1 \le k \le m$, compact convex $F \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(F)$, and
pairwise distinct demand points $a$, the global optimal solution set $S(a)$ of GMWP is contained in
$\bigl(\bigcap_{i \in I} \mathbb{B}_F[a^i; r^i]\bigr)^k$. -/
theorem gmwpGlobalSol_subset_piLpSet_iInter {n k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} (ha_inj : Function.Injective a) :
    gmwpGlobalSol (k := k) F a ⊆
      piLpSet k (⋂ i : Fin m, genClosedBall F (a i) (demandCoverRadius F a i)) :=
  fun _ hx ↦ mem_piLpSet_iff.mpr
    (mem_iInter_genClosedBall_of_mem_gmwpGlobalSol hk hkm hF_cpt hF_conv hF_int ha_inj hx)

/-- For $1 \le k \le m$, compact convex $F \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(F)$, and
pairwise distinct demand points $a$, the global optimal solution set $S(a)$ of GMWP is compact. -/
theorem isCompact_gmwpGlobalSol {n k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} (ha_inj : Function.Injective a) :
    IsCompact (gmwpGlobalSol (k := k) F a) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  have hQ_cpt : IsCompact (⋂ i : Fin m, genClosedBall F (a i) (demandCoverRadius F a i)) :=
    (isCompact_genClosedBall hF_cpt hF_conv hF_int (a i₀)
      (demandCoverRadius F a i₀)).of_isClosed_subset
      (isClosed_iInter fun i ↦ isClosed_genClosedBall hF_cpt hF_conv hF_int (a i) _)
      (iInter_subset _ i₀)
  exact (isCompact_piLpSet k hQ_cpt).of_isClosed_subset
    (isClosed_gmwpGlobalSol hF_cpt hF_conv hF_int a)
    (gmwpGlobalSol_subset_piLpSet_iInter hk hkm hF_cpt hF_conv hF_int ha_inj)

/-! ### Failure of lower and inner semicontinuity of the global solution mapping -/

/-- One-dimensional closed unit ball $\mathbb{B}[0; 1] \subseteq \mathbb{R}^1$ used in the
non-lower-semicontinuity counterexample for GMWP. -/
noncomputable def ex44UnitBall : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1

theorem ex44UnitBall_def :
    ex44UnitBall = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := rfl

@[simp, grind =] theorem mem_ex44UnitBall_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ ex44UnitBall ↔ ‖x‖ ≤ 1 := by
  rw [ex44UnitBall_def, mem_closedBall_zero_iff]

/-- Canonical embedding of a real scalar $r \in \mathbb{R}$ into `EuclideanSpace ℝ (Fin 1)`. -/
def euc1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ r)

theorem euc1_def (r : ℝ) : euc1 r = WithLp.toLp 2 (fun _ ↦ r) := rfl

@[simp, grind =] theorem euc1_apply (r : ℝ) (i : Fin 1) : euc1 r i = r := rfl

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg v) (abs_nonneg (v 0)), PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_one, Real.norm_eq_abs]

/-- Norm identity $\| \mathrm{euc1}(r) \| = |r|$ in `EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =] theorem norm_euc1 (r : ℝ) : ‖euc1 r‖ = |r| := by
  rw [norm_fin1_eq_abs, euc1_apply]

/-- Minkowski gauge evaluation $\rho_{\mathbb{B}[0; 1]}(\mathrm{euc1}(r)) = |r|$ on
`EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =] theorem gauge_ex44UnitBall (r : ℝ) : gauge ex44UnitBall (euc1 r) = |r| := by
  rw [ex44UnitBall_def, gauge_closedBall zero_le_one, div_one, norm_euc1]

/-- Base $3$-point demand configuration $\bar{a} = (0, 1, 2)$ in $(\mathbb{R}^1)^3$. -/
def ex44BaseData : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![euc1 0, euc1 1, euc1 2]

theorem ex44BaseData_def :
    ex44BaseData = WithLp.toLp 2 ![euc1 0, euc1 1, euc1 2] := rfl

@[simp, grind =] theorem ex44BaseData_zero : ex44BaseData 0 = euc1 0 := rfl
@[simp, grind =] theorem ex44BaseData_one : ex44BaseData 1 = euc1 1 := rfl
@[simp, grind =] theorem ex44BaseData_two : ex44BaseData 2 = euc1 2 := rfl

/-- The demand points of `ex44BaseData` are pairwise distinct. -/
theorem injective_ex44BaseData : Function.Injective ex44BaseData := by
  intro i p hip
  have hval : (ex44BaseData i) 0 = (ex44BaseData p) 0 := congr_arg (fun v ↦ v 0) hip
  fin_cases i <;> fin_cases p <;> simp at hval ⊢

/-- Perturbed $3$-point demand configuration $a_\ell = (0, 1, 2 + 1/\ell)$ in $(\mathbb{R}^1)^3$. -/
noncomputable def ex44PerturbedData (ℓ : ℕ) :
    PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![euc1 0, euc1 1, euc1 (2 + 1 / (ℓ : ℝ))]

theorem ex44PerturbedData_def (ℓ : ℕ) :
    ex44PerturbedData ℓ = WithLp.toLp 2 ![euc1 0, euc1 1, euc1 (2 + 1 / (ℓ : ℝ))] := rfl

@[simp, grind =] theorem ex44PerturbedData_zero (ℓ : ℕ) :
    ex44PerturbedData ℓ 0 = euc1 0 := rfl
@[simp, grind =] theorem ex44PerturbedData_one (ℓ : ℕ) :
    ex44PerturbedData ℓ 1 = euc1 1 := rfl
@[simp, grind =] theorem ex44PerturbedData_two (ℓ : ℕ) :
    ex44PerturbedData ℓ 2 = euc1 (2 + 1 / (ℓ : ℝ)) := rfl

/-- Convergence $a_\ell \to \bar{a}$ in $(\mathbb{R}^1)^3$ as $\ell \to \infty$. -/
theorem tendsto_ex44PerturbedData_atTop :
    Tendsto ex44PerturbedData atTop (𝓝 ex44BaseData) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ ℓ : ℕ, ‖ex44PerturbedData ℓ - ex44BaseData‖ = 1 / (ℓ : ℝ) := fun ℓ ↦ by
    have hnonneg : 0 ≤ 1 / (ℓ : ℝ) := by positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) hnonneg, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, ex44PerturbedData_zero, ex44BaseData_zero, sub_self, norm_zero,
      ex44PerturbedData_one, ex44BaseData_one, ex44PerturbedData_two, ex44BaseData_two,
      norm_fin1_eq_abs, euc1_apply]
    have hsub : 2 + 1 / (ℓ : ℝ) - 2 = 1 / (ℓ : ℝ) := by ring
    rw [hsub, abs_of_nonneg hnonneg]
    ring
  simpa only [hnorm] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Convergence $a_{\ell + 1} \to \bar{a}$ in $(\mathbb{R}^1)^3$ along positive integers
$\ell + 1 \ge 1$. -/
theorem tendsto_ex44PerturbedData :
    Tendsto (fun ℓ : ℕ ↦ ex44PerturbedData (ℓ + 1)) atTop (𝓝 ex44BaseData) :=
  tendsto_ex44PerturbedData_atTop.comp (tendsto_add_atTop_nat 1)

/-- Open rectangle $V = (-1/2, 1/2) \times (1, 3/2)$ in $(\mathbb{R}^1)^2$ witnessing failure of
inner and lower semicontinuity of $S$ at $\bar{a}$. -/
def ex44OpenSet : Set (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) :=
  {x | x 0 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 0 ∈ Ioo (1 : ℝ) (3 / 2)}

theorem ex44OpenSet_def :
    ex44OpenSet = {x | x 0 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 0 ∈ Ioo (1 : ℝ) (3 / 2)} := rfl

@[simp, grind =] theorem mem_ex44OpenSet_iff
    {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))} :
    x ∈ ex44OpenSet ↔ x 0 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 0 ∈ Ioo (1 : ℝ) (3 / 2) :=
  Iff.rfl

/-- Openness of $V = (-1/2, 1/2) \times (1, 3/2)$ in $(\mathbb{R}^1)^2$. -/
theorem isOpen_ex44OpenSet : IsOpen ex44OpenSet := by
  have hc0 : Continuous (fun x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ↦ x 0 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (PiLp.continuous_apply 2 _ 0)
  have hc1 : Continuous (fun x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ↦ x 1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (PiLp.continuous_apply 2 _ 1)
  exact (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1)

/-- Graph witness $\bar{x} = (0, 5/4) \in S(\bar{a}) \cap V$ in $(\mathbb{R}^1)^2$. -/
noncomputable def ex44GraphWitness : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![euc1 0, euc1 (5 / 4)]

theorem ex44GraphWitness_def :
    ex44GraphWitness = WithLp.toLp 2 ![euc1 0, euc1 (5 / 4)] := rfl

@[simp, grind =] theorem ex44GraphWitness_zero : ex44GraphWitness 0 = euc1 0 := rfl
@[simp, grind =] theorem ex44GraphWitness_one : ex44GraphWitness 1 = euc1 (5 / 4) := rfl

private lemma gmwpObj_ex44_threePoint_eq
    (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) (c : ℝ) :
    gmwpObj ex44UnitBall x (WithLp.toLp 2 ![euc1 0, euc1 1, euc1 c]) =
      min |x 0 0| |x 1 0| + min |x 0 0 - 1| |x 1 0 - 1| + min |x 0 0 - c| |x 1 0 - c| := by
  rw [ex44UnitBall_def, gmwpObj_closedBall_one x _ (by decide) (by decide), Fin.sum_univ_three]
  have hinf : ∀ p : EuclideanSpace ℝ (Fin 1),
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun j : Fin 2 ↦ ‖x j - p‖) =
        min |x 0 0 - p 0| |x 1 0 - p 0| := fun p ↦ by
    have hnorm_sub : ∀ j : Fin 2, ‖x j - p‖ = |x j 0 - p 0| := fun j ↦ by
      rw [norm_fin1_eq_abs, PiLp.sub_apply]
    refine le_antisymm (le_min ?_ ?_) ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (hnorm_sub 0)
    · exact (Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq (hnorm_sub 1)
    · rw [Finset.le_inf'_iff]
      intro j _
      fin_cases j
      · exact (min_le_left _ _).trans_eq (hnorm_sub 0).symm
      · exact (min_le_right _ _).trans_eq (hnorm_sub 1).symm
  rw [hinf, hinf, hinf]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, euc1_apply, sub_zero]

private lemma one_le_ex44ScalarObj_ordered {u v c : ℝ} (hc : 2 ≤ c) (huv : u ≤ v) :
    1 ≤ min |u| |v| + min |u - 1| |v - 1| + min |u - c| |v - c| := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp only [min_self]
    have htri : c ≤ |u| + |u - c| := by
      have h := abs_add_le u (c - u)
      rw [add_sub_cancel, abs_of_nonneg (by linarith), abs_sub_comm c u] at h
      exact h
    have hmid : 0 ≤ |u - 1| := abs_nonneg _
    linarith
  · rcases le_total |u - 1| |v - 1| with h1 | h1
    · have hsum_uv : 2 ≤ u + v := by
        have hsq : (u - 1) ^ 2 ≤ (v - 1) ^ 2 := sq_le_sq.mpr h1
        nlinarith
      have huv_abs : |u| ≤ |v| := sq_le_sq.mp (by nlinarith)
      rw [min_eq_left huv_abs, min_eq_left h1]
      have h01 : 1 ≤ |u| + |u - 1| := by
        have h := abs_add_le u (1 - u)
        rw [add_sub_cancel, abs_one, abs_sub_comm 1 u] at h
        exact h
      have hc_nn : 0 ≤ min |u - c| |v - c| := le_min (abs_nonneg _) (abs_nonneg _)
      linarith
    · have hsum_uv : u + v ≤ 2 := by
        have hsq : (v - 1) ^ 2 ≤ (u - 1) ^ 2 := sq_le_sq.mpr h1
        nlinarith
      have hvc_abs : |v - c| ≤ |u - c| := sq_le_sq.mp (by nlinarith)
      rw [min_eq_right h1, min_eq_right hvc_abs]
      have h1c : c - 1 ≤ |v - 1| + |v - c| := by
        have h := abs_add_le (v - 1) (c - v)
        have heq : (v - 1) + (c - v) = c - 1 := by ring
        rw [heq, abs_of_nonneg (by linarith), abs_sub_comm c v] at h
        exact h
      have h0_nn : 0 ≤ min |u| |v| := le_min (abs_nonneg _) (abs_nonneg _)
      linarith

private lemma one_le_ex44ScalarObj {u v c : ℝ} (hc : 2 ≤ c) :
    1 ≤ min |u| |v| + min |u - 1| |v - 1| + min |u - c| |v - c| := by
  rcases le_total u v with huv | hvu
  · exact one_le_ex44ScalarObj_ordered hc huv
  · simpa only [min_comm |v| |u|, min_comm |v - 1| |u - 1|, min_comm |v - c| |u - c|] using
      one_le_ex44ScalarObj_ordered hc hvu

private lemma ex44ScalarObj_eq_one_ordered_iff {u v c : ℝ} (hc : 2 ≤ c) (huv : u ≤ v) :
    min |u| |v| + min |u - 1| |v - 1| + min |u - c| |v - c| = 1 ↔
      (u ∈ Icc 0 1 ∧ v = c) ∨ (c = 2 ∧ u = 0 ∧ v ∈ Icc 1 2) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le huv with rfl | hlt
    · simp only [min_self] at heq
      have htri : c ≤ |u| + |u - c| := by
        have h := abs_add_le u (c - u)
        rw [add_sub_cancel, abs_of_nonneg (by linarith), abs_sub_comm c u] at h
        exact h
      have hmid : 0 ≤ |u - 1| := abs_nonneg _
      linarith
    · rcases le_total |u - 1| |v - 1| with h1 | h1
      · have hsum_uv : 2 ≤ u + v := by
          have hsq : (u - 1) ^ 2 ≤ (v - 1) ^ 2 := sq_le_sq.mpr h1
          nlinarith
        have huv_abs : |u| ≤ |v| := sq_le_sq.mp (by nlinarith)
        rw [min_eq_left huv_abs, min_eq_left h1] at heq
        have h01 : 1 ≤ |u| + |u - 1| := by
          have h := abs_add_le u (1 - u)
          rw [add_sub_cancel, abs_one, abs_sub_comm 1 u] at h
          exact h
        have hc_nn : 0 ≤ min |u - c| |v - c| := le_min (abs_nonneg _) (abs_nonneg _)
        have hu_eq : |u| + |u - 1| = 1 := by linarith
        have hmin_zero : min |u - c| |v - c| = 0 := by linarith
        have hu_mem : u ∈ Icc 0 1 := by
          refine ⟨?_, ?_⟩
          · by_contra hu0
            push Not at hu0
            rw [abs_of_neg hu0, abs_of_neg (by linarith)] at hu_eq
            linarith
          · by_contra hu1
            push Not at hu1
            rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hu_eq
            linarith
        have hvc : v = c := by
          rcases min_choice |u - c| |v - c| with hmin | hmin
          · rw [hmin, abs_eq_zero, sub_eq_zero] at hmin_zero
            linarith [hu_mem.2]
          · rw [hmin, abs_eq_zero, sub_eq_zero] at hmin_zero
            exact hmin_zero
        exact Or.inl ⟨hu_mem, hvc⟩
      · have hsum_uv : u + v ≤ 2 := by
          have hsq : (v - 1) ^ 2 ≤ (u - 1) ^ 2 := sq_le_sq.mpr h1
          nlinarith
        have hvc_abs : |v - c| ≤ |u - c| := sq_le_sq.mp (by nlinarith)
        rw [min_eq_right h1, min_eq_right hvc_abs] at heq
        have h1c : c - 1 ≤ |v - 1| + |v - c| := by
          have h := abs_add_le (v - 1) (c - v)
          have heq' : (v - 1) + (c - v) = c - 1 := by ring
          rw [heq', abs_of_nonneg (by linarith), abs_sub_comm c v] at h
          exact h
        have h0_nn : 0 ≤ min |u| |v| := le_min (abs_nonneg _) (abs_nonneg _)
        have hc2 : c = 2 := by linarith
        subst hc2
        have hv_eq : |v - 1| + |v - 2| = 1 := by linarith
        have hmin_zero : min |u| |v| = 0 := by linarith
        have hv_mem : v ∈ Icc 1 2 := by
          refine ⟨?_, ?_⟩
          · by_contra hv1
            push Not at hv1
            rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hv_eq
            linarith
          · by_contra hv2
            push Not at hv2
            rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hv_eq
            linarith
        have hu0 : u = 0 := by
          rcases min_choice |u| |v| with hmin | hmin
          · rwa [hmin, abs_eq_zero] at hmin_zero
          · rw [hmin, abs_eq_zero] at hmin_zero
            linarith [hv_mem.1]
        exact Or.inr ⟨rfl, hu0, hv_mem⟩
  · rcases h with ⟨⟨hu0, hu1⟩, rfl⟩ | ⟨rfl, rfl, hv1, hv2⟩
    · have m0 : min |u| |v| = u := by
        rw [abs_of_nonneg hu0, abs_of_nonneg (by linarith), min_eq_left huv]
      have m1 : min |u - 1| |v - 1| = 1 - u := by
        rw [abs_sub_comm u 1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          min_eq_left (by linarith)]
      have m2 : min |u - v| |v - v| = 0 := by
        rw [sub_self, abs_zero, min_eq_right (abs_nonneg _)]
      linarith
    · have m0 : min |(0 : ℝ)| |v| = 0 := by
        rw [abs_zero, min_eq_left (abs_nonneg _)]
      have m1 : min |(0 : ℝ) - 1| |v - 1| = v - 1 := by
        have h0 : |(0 : ℝ) - 1| = 1 := by norm_num
        rw [h0, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
      have m2 : min |(0 : ℝ) - 2| |v - 2| = 2 - v := by
        have h0 : |(0 : ℝ) - 2| = 2 := by norm_num
        rw [h0, abs_sub_comm v 2, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
      linarith

private lemma gmwpOptVal_ex44_threePoint {c : ℝ} (hc : 2 ≤ c) :
    gmwpOptVal (k := 2) ex44UnitBall (WithLp.toLp 2 ![euc1 0, euc1 1, euc1 c]) = 1 := by
  refine le_antisymm ?_ (le_gmwpOptVal fun x ↦ ?_)
  · let x₀ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 ![euc1 0, euc1 c]
    refine (gmwpOptVal_le ex44UnitBall x₀ _).trans_eq ?_
    rw [gmwpObj_ex44_threePoint_eq]
    have hx₀ : x₀ 0 0 = 0 ∧ x₀ 1 0 = c := ⟨rfl, rfl⟩
    rw [hx₀.1, hx₀.2]
    exact (ex44ScalarObj_eq_one_ordered_iff hc (by linarith)).mpr
      (Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩)
  · rw [gmwpObj_ex44_threePoint_eq]
    exact one_le_ex44ScalarObj hc

/-- Optimal value $\mathcal{V}(\bar{a}) = 1$ for $F = \mathbb{B}[0; 1]$, $k = 2$, and
$\bar{a} = (0, 1, 2)$. -/
theorem gmwpOptVal_ex44BaseData : gmwpOptVal (k := 2) ex44UnitBall ex44BaseData = 1 :=
  gmwpOptVal_ex44_threePoint le_rfl

/-- Optimal value $\mathcal{V}(a_\ell) = 1$ for $F = \mathbb{B}[0; 1]$, $k = 2$, and
$a_\ell = (0, 1, 2 + 1/\ell)$ with $\ell \ge 1$. -/
theorem gmwpOptVal_ex44PerturbedData {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    gmwpOptVal (k := 2) ex44UnitBall (ex44PerturbedData ℓ) = 1 := by
  have hc : 2 ≤ 2 + 1 / (ℓ : ℝ) := by
    have hpos : 0 ≤ 1 / (ℓ : ℝ) := by positivity
    linarith
  exact gmwpOptVal_ex44_threePoint hc

/-- Exact characterization of the global optimal solution set $S(\bar{a})$ in $(\mathbb{R}^1)^2$
for $F = \mathbb{B}[0; 1]$ and $\bar{a} = (0, 1, 2)$, including both ordered and coordinate-swapped
facility configurations. -/
theorem gmwpGlobalSol_ex44BaseData_eq
    (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) :
    x ∈ gmwpGlobalSol (k := 2) ex44UnitBall ex44BaseData ↔
      (x 0 0 ∈ Icc 0 1 ∧ x 1 0 = 2) ∨ (x 0 0 = 0 ∧ x 1 0 ∈ Icc 1 2) ∨
        (x 1 0 ∈ Icc 0 1 ∧ x 0 0 = 2) ∨ (x 1 0 = 0 ∧ x 0 0 ∈ Icc 1 2) := by
  rw [gmwpGlobalSol_def, mem_ofPred_eq, gmwpOptVal_ex44BaseData, ex44BaseData_def,
    gmwpObj_ex44_threePoint_eq]
  rcases le_total (x 0 0) (x 1 0) with hle | hge
  · rw [ex44ScalarObj_eq_one_ordered_iff le_rfl hle]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h1 | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rcases h with h1 | h2 | ⟨hx1, hx0⟩ | ⟨hx1, hx0⟩
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, h2⟩
      · linarith [hx1.2]
      · linarith [hx0.1]
  · rw [min_comm |x 0 0| |x 1 0|, min_comm |x 0 0 - 1| |x 1 0 - 1|,
      min_comm |x 0 0 - 2| |x 1 0 - 2|, ex44ScalarObj_eq_one_ordered_iff le_rfl hge]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h1 | ⟨_, h2⟩
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
    · rcases h with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | h3 | h4
      · linarith [hx0.2]
      · linarith [hx1.1]
      · exact Or.inl h3
      · exact Or.inr ⟨rfl, h4⟩

/-- Exact characterization of the global optimal solution set $S(a_\ell)$ in $(\mathbb{R}^1)^2$
for $F = \mathbb{B}[0; 1]$ and $a_\ell = (0, 1, 2 + 1/\ell)$ with $\ell \ge 1$, including both
ordered and coordinate-swapped facility configurations. -/
theorem gmwpGlobalSol_ex44PerturbedData_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) :
    x ∈ gmwpGlobalSol (k := 2) ex44UnitBall (ex44PerturbedData ℓ) ↔
      (x 0 0 ∈ Icc 0 1 ∧ x 1 0 = 2 + 1 / (ℓ : ℝ)) ∨
        (x 1 0 ∈ Icc 0 1 ∧ x 0 0 = 2 + 1 / (ℓ : ℝ)) := by
  have hpos : 0 < 1 / (ℓ : ℝ) := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    exact one_div_pos.mpr hℓ_pos
  have hc : 2 ≤ 2 + 1 / (ℓ : ℝ) := by linarith
  have hc_ne : 2 + 1 / (ℓ : ℝ) ≠ 2 := by linarith
  rw [gmwpGlobalSol_def, mem_ofPred_eq, gmwpOptVal_ex44PerturbedData hℓ, ex44PerturbedData_def,
    gmwpObj_ex44_threePoint_eq]
  rcases le_total (x 0 0) (x 1 0) with hle | hge
  · rw [ex44ScalarObj_eq_one_ordered_iff hc hle]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h1 | ⟨hc2, _⟩
      · exact Or.inl h1
      · exact (hc_ne hc2).elim
    · rcases h with h1 | ⟨hx1, hx0⟩
      · exact Or.inl h1
      · linarith [hx1.2]
  · rw [min_comm |x 0 0| |x 1 0|, min_comm |x 0 0 - 1| |x 1 0 - 1|,
      min_comm |x 0 0 - (2 + 1 / (ℓ : ℝ))| |x 1 0 - (2 + 1 / (ℓ : ℝ))|,
      ex44ScalarObj_eq_one_ordered_iff hc hge]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h1 | ⟨hc2, _⟩
      · exact Or.inr h1
      · exact (hc_ne hc2).elim
    · rcases h with ⟨hx0, hx1⟩ | h2
      · linarith [hx0.2]
      · exact Or.inl h2

/-- Concrete coordinate-swapped witness $(2, 0) \in S(\bar{a})$ showing that the ordered set
$([0, 1] \times \{2\}) \cup (\{0\} \times [1, 2])$ omits symmetric global minimizers of GMWP at
$\bar{a} = (0, 1, 2)$. -/
theorem ex44_swapped_mem_and_notMem_unswapped :
    let x_swap : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 ![euc1 2, euc1 0]
    x_swap ∈ gmwpGlobalSol (k := 2) ex44UnitBall ex44BaseData ∧
      ¬ ((x_swap 0 0 ∈ Icc 0 1 ∧ x_swap 1 0 = 2) ∨
        (x_swap 0 0 = 0 ∧ x_swap 1 0 ∈ Icc 1 2)) := by
  dsimp only
  rw [gmwpGlobalSol_ex44BaseData_eq]
  have hx : (WithLp.toLp 2 ![euc1 2, euc1 0] :
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) 0 0 = 2 ∧
    (WithLp.toLp 2 ![euc1 2, euc1 0] :
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) 1 0 = 0 := ⟨rfl, rfl⟩
  rw [hx.1, hx.2]
  norm_num

/-- Concrete coordinate-swapped witness $(3, 0) \in S(a_1)$ showing that the ordered set
$[0, 1] \times \{2 + 1/\ell\}$ omits symmetric global minimizers of GMWP at $a_1 = (0, 1, 3)$. -/
theorem ex44_perturbed_swapped_mem_and_notMem_unswapped :
    let x_swap : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 ![euc1 3, euc1 0]
    x_swap ∈ gmwpGlobalSol (k := 2) ex44UnitBall (ex44PerturbedData 1) ∧
      ¬ (x_swap 0 0 ∈ Icc 0 1 ∧ x_swap 1 0 = 2 + 1 / (1 : ℝ)) := by
  dsimp only
  rw [gmwpGlobalSol_ex44PerturbedData_eq le_rfl]
  have hx : (WithLp.toLp 2 ![euc1 3, euc1 0] :
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) 0 0 = 3 ∧
    (WithLp.toLp 2 ![euc1 3, euc1 0] :
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) 1 0 = 0 := ⟨rfl, rfl⟩
  rw [hx.1, hx.2]
  norm_num

/-- The point $\bar{x} = (0, 5/4)$ belongs simultaneously to $S(\bar{a})$ and $V$. -/
theorem ex44GraphWitness_mem_inter :
    ex44GraphWitness ∈ gmwpGlobalSol (k := 2) ex44UnitBall ex44BaseData ∩ ex44OpenSet := by
  rw [mem_inter_iff, gmwpGlobalSol_ex44BaseData_eq, mem_ex44OpenSet_iff]
  simp only [ex44GraphWitness_zero, ex44GraphWitness_one, euc1_apply]
  norm_num

/-- For every $\ell \ge 1$, the perturbed global solution set $S(a_\ell)$ is disjoint from the open
rectangle $V = (-1/2, 1/2) \times (1, 3/2)$. -/
theorem gmwpGlobalSol_ex44PerturbedData_inter_eq_empty {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    gmwpGlobalSol (k := 2) ex44UnitBall (ex44PerturbedData ℓ) ∩ ex44OpenSet = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hxS, hxV⟩
  rw [gmwpGlobalSol_ex44PerturbedData_eq hℓ] at hxS
  rw [mem_ex44OpenSet_iff] at hxV
  have hpos : 0 < 1 / (ℓ : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hℓ)
  rcases hxS with ⟨_, hx1⟩ | ⟨hx1, _⟩
  · linarith [hxV.2.2]
  · linarith [hx1.2, hxV.2.1]

/-- The global solution mapping $S$ of GMWP with $F = \mathbb{B}[0; 1]$ and $k = 2$ is not inner
semicontinuous at $(\bar{a}, (0, 5/4))$. -/
theorem not_isInnerSemicontinuousAt_gmwpGlobalSol_ex44 :
    ¬ IsInnerSemicontinuousAt (gmwpGlobalSol (k := 2) ex44UnitBall)
      ex44BaseData ex44GraphWitness := by
  intro hinner
  obtain ⟨U, hU, hUV⟩ :=
    isInnerSemicontinuousAt_iff.mp hinner isOpen_ex44OpenSet ex44GraphWitness_mem_inter.2
  obtain ⟨ℓ, hℓU⟩ := (tendsto_ex44PerturbedData.eventually hU).exists
  obtain ⟨y, hyV, hyS⟩ := hUV (ex44PerturbedData (ℓ + 1)) hℓU
  have hemp := gmwpGlobalSol_ex44PerturbedData_inter_eq_empty (Nat.le_add_left 1 ℓ)
  exact eq_empty_iff_forall_notMem.mp hemp y ⟨hyS, hyV⟩

/-- The global solution mapping $S$ of GMWP with $F = \mathbb{B}[0; 1]$ and $k = 2$ is not lower
semicontinuous at $\bar{a} = (0, 1, 2)$, despite $\bar{a}$ having pairwise distinct demand
points. -/
theorem not_isLowerSemicontinuousAt_gmwpGlobalSol_ex44 :
    ¬ IsLowerSemicontinuousAt (gmwpGlobalSol (k := 2) ex44UnitBall) ex44BaseData := fun hlsc ↦
  not_isInnerSemicontinuousAt_gmwpGlobalSol_ex44
    (isLowerSemicontinuousAt_iff_forall_isInnerSemicontinuousAt.mp hlsc
      ex44GraphWitness ex44GraphWitness_mem_inter.1)

/-! ### Upper semicontinuity of the global solution mapping -/

private lemma norm_coord_sub_le_norm {n m : ℕ}
    (a b : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) (q : Fin m) :
    ‖a q - b q‖ ≤ ‖a - b‖ := by
  rw [← PiLp.sub_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2 _ (a - b)]
  exact Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖(a - b) s‖) (Finset.mem_univ q)

private lemma exists_ball_injective {n m : ℕ}
    {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} (ha₀_inj : Function.Injective a₀) :
    ∃ r > 0, ∀ a ∈ Metric.ball a₀ r, Function.Injective a := by
  have hmem : {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) | Function.Injective a} ∈
      𝓝 a₀ := by
    have heq : {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) | Function.Injective a} =
        ⋂ (i : Fin m) (p : Fin m) (_ : i ≠ p), {a | a i ≠ a p} := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter, Function.Injective]
      exact ⟨fun h i p hip haip ↦ hip (h haip),
        fun h i p haip ↦ by_contra fun hip ↦ h i p hip haip⟩
    rw [heq]
    exact iInter_mem.mpr fun i ↦ iInter_mem.mpr fun p ↦ iInter_mem.mpr fun hip ↦
      (isOpen_ne_fun (PiLp.continuous_apply 2 _ i) (PiLp.continuous_apply 2 _ p)).mem_nhds
        (ha₀_inj.ne hip)
  exact Metric.mem_nhds_iff.mp hmem

/-- For $1 \le k \le m$ and compact convex $F \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(F)$,
the global optimal solution mapping $S$ of GMWP is upper semicontinuous at every data vector
$a_0 \in (\mathbb{R}^n)^m$ whose demand points are pairwise distinct. -/
theorem isUpperSemicontinuousAt_gmwpGlobalSol {n k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} (ha₀_inj : Function.Injective a₀) :
    IsUpperSemicontinuousAt (gmwpGlobalSol (k := k) F) a₀ := by
  obtain ⟨r, hr_pos, hr_inj⟩ := exists_ball_injective ha₀_inj
  let i₀ : Fin m := ⟨0, by omega⟩
  let M : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
    (fun p : Fin m ↦ ‖a₀ p - a₀ i₀‖)
  let d : ℝ := 2 * r + 2 * M
  let R₀ : ℝ := (setNorm F * setNorm (InnerProductSpace.oneSidedPolar F) + 1) *
    (setNorm (InnerProductSpace.oneSidedPolar F) * d)
  let γ : ℝ := R₀ * setNorm F + r
  let W : Set (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) :=
    piLpSet k (Metric.closedBall (a₀ i₀) γ)
  have hW_cpt : IsCompact W := isCompact_piLpSet k (isCompact_closedBall (a₀ i₀) γ)
  have heq : gmwpGlobalSol (k := k) (m := m) F = paramGlobalSol (gmwpObj (k := k) (m := m) F) :=
    funext (gmwpGlobalSol_eq_paramGlobalSol F)
  rw [heq]
  refine isUpperSemicontinuousAt_paramGlobalSol
    (continuous_uncurry_gmwpObj hF_cpt hF_conv hF_int)
    ⟨Metric.ball a₀ r, Metric.ball_mem_nhds a₀ hr_pos, W, hW_cpt, fun a ha x hx ↦ ?_⟩
  rw [← heq] at hx
  rw [mem_piLpSet_iff]
  intro j
  have ha_norm : ‖a - a₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using ha
  have hbound_a : ∀ p : Fin m, ‖a p - a₀ i₀‖ ≤ r + M := fun p ↦ by
    have hvec : a p - a₀ i₀ = (a p - a₀ p) + (a₀ p - a₀ i₀) := by abel
    have hp_r : ‖a p - a₀ p‖ ≤ r := ((norm_coord_sub_le_norm a a₀ p).trans_lt ha_norm).le
    have hp_M : ‖a₀ p - a₀ i₀‖ ≤ M :=
      Finset.le_sup' (fun q : Fin m ↦ ‖a₀ q - a₀ i₀‖) (Finset.mem_univ p)
    calc ‖a p - a₀ i₀‖ = ‖(a p - a₀ p) + (a₀ p - a₀ i₀)‖ := by rw [hvec]
      _ ≤ ‖a p - a₀ p‖ + ‖a₀ p - a₀ i₀‖ := norm_add_le _ _
      _ ≤ r + M := add_le_add hp_r hp_M
  have hrad_le : demandCoverRadius F a i₀ ≤ R₀ := by
    rw [demandCoverRadius_def]
    refine mul_le_mul_of_nonneg_left ?_
      (add_nonneg (mul_nonneg (setNorm_nonneg_of_zero_mem_interior hF_int)
        (setNorm_oneSidedPolar_nonneg F)) zero_le_one)
    rw [Finset.sup'_le_iff]
    intro p _
    have hp_d : ‖a i₀ - a p‖ ≤ d := by
      have hvec : a i₀ - a p = (a i₀ - a₀ i₀) - (a p - a₀ i₀) := by abel
      calc ‖a i₀ - a p‖ = ‖(a i₀ - a₀ i₀) - (a p - a₀ i₀)‖ := by rw [hvec]
        _ ≤ ‖a i₀ - a₀ i₀‖ + ‖a p - a₀ i₀‖ := norm_sub_le _ _
        _ ≤ (r + M) + (r + M) := add_le_add (hbound_a i₀) (hbound_a p)
        _ = d := by dsimp only [d]; ring
    exact (gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int (a i₀ - a p)).trans
      (mul_le_mul_of_nonneg_left hp_d (setNorm_oneSidedPolar_nonneg F))
  have hxj_gen : x j ∈ genClosedBall F (a i₀) (demandCoverRadius F a i₀) :=
    mem_iInter.mp
      (mem_iInter_genClosedBall_of_mem_gmwpGlobalSol hk hkm hF_cpt hF_conv hF_int
        (hr_inj a ha) hx j) i₀
  have hxj_ball :=
    genClosedBall_subset_closedBall hF_cpt hF_conv hF_int (a i₀) (demandCoverRadius F a i₀) hxj_gen
  rw [Metric.mem_closedBall, dist_eq_norm] at hxj_ball ⊢
  have hxj_R₀ : ‖x j - a i₀‖ ≤ R₀ * setNorm F := hxj_ball.trans
    (mul_le_mul_of_nonneg_right hrad_le (setNorm_nonneg_of_zero_mem_interior hF_int))
  have hi₀_r : ‖a i₀ - a₀ i₀‖ ≤ r := ((norm_coord_sub_le_norm a a₀ i₀).trans_lt ha_norm).le
  have hvec : x j - a₀ i₀ = (x j - a i₀) + (a i₀ - a₀ i₀) := by abel
  calc ‖x j - a₀ i₀‖ = ‖(x j - a i₀) + (a i₀ - a₀ i₀)‖ := by rw [hvec]
    _ ≤ ‖x j - a i₀‖ + ‖a i₀ - a₀ i₀‖ := norm_add_le _ _
    _ ≤ R₀ * setNorm F + r := add_le_add hxj_R₀ hi₀_r

/-- Euclidean-ball specialization: for $1 \le k \le m$, the global optimal solution mapping of GMWP
with $F = \mathbb{B}[0; 1] \subseteq \mathbb{R}^n$ is upper semicontinuous at every data vector
$a_0$ with pairwise distinct demand points. -/
theorem isUpperSemicontinuousAt_gmwpGlobalSol_closedBall_one {n k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} (ha₀_inj : Function.Injective a₀) :
    IsUpperSemicontinuousAt
      (gmwpGlobalSol (k := k) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) a₀ :=
  isUpperSemicontinuousAt_gmwpGlobalSol hk hkm (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)) ha₀_inj

/-- Classical Euclidean multi-source Weber specialization: for $n \ge 1$, $1 \le k \le m$, and
pairwise distinct demand points $a_0 \in (\mathbb{R}^n)^m$, the global solution mapping of
$x \mapsto \sum_{i \in I} \min_{j \in J} \|x^j - a^i\|$ is upper semicontinuous at $a_0$. -/
theorem isUpperSemicontinuousAt_paramGlobalSol_euclideanWeber {n k m : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hkm : k ≤ m)
    {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} (ha₀_inj : Function.Injective a₀) :
    IsUpperSemicontinuousAt
      (paramGlobalSol (fun (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
        (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) ↦
          ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun j ↦ ‖x j - a i‖))) a₀ := by
  have hobj : gmwpObj (k := k) (m := m) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      fun x a ↦ ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun j ↦ ‖x j - a i‖) :=
    funext₂ fun x a ↦ gmwpObj_closedBall_one x a hn hk
  have hsol : gmwpGlobalSol (k := k) (m := m)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      paramGlobalSol (gmwpObj (k := k) (m := m)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    funext (gmwpGlobalSol_eq_paramGlobalSol _)
  rw [← hobj, ← hsol]
  exact isUpperSemicontinuousAt_gmwpGlobalSol_closedBall_one hk hkm ha₀_inj

end Papers.arxiv_2609_16703.MultiSourceWeber
