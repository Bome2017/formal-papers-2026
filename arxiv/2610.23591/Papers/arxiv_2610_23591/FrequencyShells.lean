module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.Sobolev

/-!
# Frequency Shells, Shell Projectors, Counting Bounds, and $\Lambda(j)$ Support

This module formalizes spherical frequency shells $A_j = \{n \in \mathbb{Z}^d : |n|^2 = j\}$,
shell and cutoff projectors on $L^2(\mathbb{T}^d)$, $\dot{H}^s(\mathbb{T}^d)$, and
$\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$ with heat-semigroup diagonalization
(`lem:Pj`), unboundedness and a summable-reciprocal subsequence of $|A_j|$ for $d \ge 2$
(`lem:Aj count`), and the interaction set $\Lambda(j)$ with linear bounds and outer-product
support vanishing (`lem:Lambda`).

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.2 (`\label{eqn:Pj defn}`, lines 304–314), Section 2.1 (`\label{lem:Pj}`, lines
  355–419), and Section 2.2 (`\label{lem:Lambda}`, lines 441–488).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Frequency Shells `freqShell` ($A_j$) -/

private theorem abs_coord_le_freqSq {d : ℕ} {n : Fin d → ℤ} {j : ℕ} (h : freqSq n ≤ j)
    (i : Fin d) : n i ∈ Finset.Icc (-(j : ℤ)) (j : ℤ) := by
  have hsq : (n i).natAbs ^ 2 ≤ j := le_trans (freqSq_def n ▸
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (n k).natAbs) (Finset.mem_univ i)) h
  have hnat : (n i).natAbs ≤ j := if h0 : (n i).natAbs = 0 then by simp [h0]
    else le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) hsq
  exact Finset.mem_Icc.mpr (abs_le.mp (by simpa [← Int.abs_eq_natAbs] using Int.ofNat_le.mpr hnat))

private theorem card_piFinset_Icc (d k : ℕ) :
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).card = (2 * k + 1) ^ d := by
  rw [Fintype.card_piFinset]; have : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    rw [Int.card_Icc]; omega
  simp [this]

/-- Spherical frequency shell $A_j = \{n \in \mathbb{Z}^d : j \le |n|^2 < j + 1\} =
\{n \in \mathbb{Z}^d : |n|^2 = j\}$. -/
def freqShell (d j : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(j : ℤ)) (j : ℤ)).filter (fun n ↦ freqSq n = j)
theorem freqShell_def (d j : ℕ) : freqShell d j =
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(j : ℤ)) (j : ℤ)).filter
      (fun n ↦ freqSq n = j) := by rw [freqShell]
@[simp] theorem mem_freqShell_iff {d j : ℕ} {n : Fin d → ℤ} :
    n ∈ freqShell d j ↔ freqSq n = j := by
  simp only [freqShell, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ abs_coord_le_freqSq h.le i, h⟩⟩
/-- Real-inequality characterization $n \in A_j \iff j \le |n|^2 < j + 1$
(`\eqref{eqn:Pj defn}`). -/
theorem mem_freqShell_iff_real_ineq {d j : ℕ} {n : Fin d → ℤ} :
    n ∈ freqShell d j ↔ (j : ℝ) ≤ (freqSq n : ℝ) ∧ (freqSq n : ℝ) < (j : ℝ) + 1 := by
  rw [mem_freqShell_iff]; refine ⟨by rintro rfl; exact ⟨le_rfl, by linarith⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have : j ≤ freqSq n := by exact_mod_cast h1
  have : freqSq n < j + 1 := by exact_mod_cast h2
  omega
@[simp] theorem freqShell_zero (d : ℕ) : freqShell d 0 = {0} := by ext n; simp
theorem zero_not_mem_freqShell_of_pos {d j : ℕ} (hj : 1 ≤ j) :
    (0 : Fin d → ℤ) ∉ freqShell d j := by simp only [mem_freqShell_iff, freqSq_zero]; omega
theorem neg_mem_freqShell_iff {d j : ℕ} {n : Fin d → ℤ} :
    (-n) ∈ freqShell d j ↔ n ∈ freqShell d j := by simp
theorem disjoint_freqShell {d j₁ j₂ : ℕ} (h : j₁ ≠ j₂) :
    Disjoint (freqShell d j₁) (freqShell d j₂) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
  h ((mem_freqShell_iff.mp h1).symm.trans (mem_freqShell_iff.mp h2))
/-- Polynomial upper bound $|A_j| \le (2j + 1)^d$ on the cardinality of a frequency shell. -/
theorem card_freqShell_le (d j : ℕ) : (freqShell d j).card ≤ (2 * j + 1) ^ d :=
  (Finset.card_filter_le _ _).trans_eq (card_piFinset_Icc d j)

/-! ### 2. Shell Projectors on $L^2(\mathbb{T}^d)$ and on `Hdot` / `HdotMat` -/

private def shellSym {d : ℕ} (j : ℕ) (n : Fin d → ℤ) : Vec d →L[ℝ] Vec d :=
  if freqSq n = j then ContinuousLinearMap.id ℝ (Vec d) else 0
private def heatSym {d : ℕ} (t : ℝ) (n : Fin d → ℤ) : Vec d →L[ℝ] Vec d :=
  Real.exp (-max t 0 * (freqSq n : ℝ)) • ContinuousLinearMap.id ℝ (Vec d)

/-- Shell projector $P_j$ on full $L^2(\mathbb{T}^d; \mathbb{R}^d)$ with symbol
$\mathbf{1}_{A_j}(n)$. -/
def projShellL2 {d : ℕ} (j : ℕ) :
    Lp (Vec d) 2 (volume : Measure (Torus d)) →L[ℝ] Lp (Vec d) 2 (volume : Measure (Torus d)) :=
  UnitAddTorus.torusOpMultiplierCLM (shellSym j)
    (fun n ↦ show shellSym j (-n) = shellSym j n from by simp [shellSym]) ⟨1, fun n ↦ by
    dsimp only [shellSym]; split_ifs; exacts [ContinuousLinearMap.norm_id_le, by simp]⟩
@[simp] theorem torusCosCoeff_projShellL2 {d : ℕ} (j : ℕ)
    (f : Lp (Vec d) 2 (volume : Measure (Torus d))) (n : Fin d → ℤ) :
    UnitAddTorus.torusCosCoeff (projShellL2 j f) n =
      if freqSq n = j then UnitAddTorus.torusCosCoeff f n else 0 := by
  rw [projShellL2, UnitAddTorus.torusCosCoeff_torusOpMultiplierCLM]; dsimp only [shellSym]
  split_ifs <;> simp
@[simp] theorem torusSinCoeff_projShellL2 {d : ℕ} (j : ℕ)
    (f : Lp (Vec d) 2 (volume : Measure (Torus d))) (n : Fin d → ℤ) :
    UnitAddTorus.torusSinCoeff (projShellL2 j f) n =
      if freqSq n = j then UnitAddTorus.torusSinCoeff f n else 0 := by
  rw [projShellL2, UnitAddTorus.torusSinCoeff_torusOpMultiplierCLM]; dsimp only [shellSym]
  split_ifs <;> simp
/-- Heat semigroup $S(t) = \mathrm{e}^{\max(t, 0)\Delta}$ on full
$L^2(\mathbb{T}^d; \mathbb{R}^d)$. -/
def heatSemigroupL2 {d : ℕ} (t : ℝ) :
    Lp (Vec d) 2 (volume : Measure (Torus d)) →L[ℝ] Lp (Vec d) 2 (volume : Measure (Torus d)) :=
  UnitAddTorus.torusOpMultiplierCLM (heatSym t) (fun _ ↦ by simp [heatSym]) ⟨1, fun n ↦ by
    dsimp only [heatSym]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h : Real.exp (-max t 0 * (freqSq n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [le_max_right t 0, Nat.cast_nonneg (α := ℝ) (freqSq n)])
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_pos _).le).trans
      (by simpa using h)⟩
@[simp] theorem torusCosCoeff_heatSemigroupL2 {d : ℕ} (t : ℝ)
    (f : Lp (Vec d) 2 (volume : Measure (Torus d))) (n : Fin d → ℤ) :
    UnitAddTorus.torusCosCoeff (heatSemigroupL2 t f) n =
      Real.exp (-max t 0 * (freqSq n : ℝ)) • UnitAddTorus.torusCosCoeff f n := by
  rw [heatSemigroupL2, UnitAddTorus.torusCosCoeff_torusOpMultiplierCLM]; simp [heatSym]
@[simp] theorem torusSinCoeff_heatSemigroupL2 {d : ℕ} (t : ℝ)
    (f : Lp (Vec d) 2 (volume : Measure (Torus d))) (n : Fin d → ℤ) :
    UnitAddTorus.torusSinCoeff (heatSemigroupL2 t f) n =
      Real.exp (-max t 0 * (freqSq n : ℝ)) • UnitAddTorus.torusSinCoeff f n := by
  rw [heatSemigroupL2, UnitAddTorus.torusSinCoeff_torusOpMultiplierCLM]; simp [heatSym]
/-- Lemma 2.1: $P_j S(t) f = \mathrm{e}^{-tj} P_j f$ on $L^2(\mathbb{T}^d)$
for $t \ge 0$. -/
theorem projShellL2_heatSemigroupL2 {d : ℕ} (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp (Vec d) 2 (volume : Measure (Torus d))) :
    projShellL2 j (heatSemigroupL2 t f) = Real.exp (-t * (j : ℝ)) • projShellL2 j f := by
  apply UnitAddTorus.eq_of_torusCoeff_eq <;> intro n
  · rw [UnitAddTorus.torusCosCoeff_congr_ae (Lp.coeFn_smul _ _), UnitAddTorus.torusCosCoeff_smul]
    simp only [torusCosCoeff_projShellL2, torusCosCoeff_heatSemigroupL2]
    split_ifs with hn; exacts [by rw [hn, max_eq_left ht], by simp]
  · rw [UnitAddTorus.torusSinCoeff_congr_ae (Lp.coeFn_smul _ _), UnitAddTorus.torusSinCoeff_smul]
    simp only [torusSinCoeff_projShellL2, torusSinCoeff_heatSemigroupL2]
    split_ifs with hn; exacts [by rw [hn, max_eq_left ht], by simp]
/-- Lemma 2.1, commuted order: $S(t) P_j f = \mathrm{e}^{-tj} P_j f$ on
$L^2(\mathbb{T}^d)$ for $t \ge 0$. -/
theorem heatSemigroupL2_projShellL2 {d : ℕ} (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp (Vec d) 2 (volume : Measure (Torus d))) :
    heatSemigroupL2 t (projShellL2 j f) = Real.exp (-t * (j : ℝ)) • projShellL2 j f :=
  (UnitAddTorus.eq_of_torusCoeff_eq (fun _ ↦ by simp) (fun _ ↦ by simp)).trans
    (projShellL2_heatSemigroupL2 j ht f)
/-- Lemma 2.1, norm identity: $\|P_j S(t) f\|_{L^2} =
\mathrm{e}^{-tj} \|P_j f\|_{L^2}$ for $t \ge 0$. -/
theorem norm_projShellL2_heatSemigroupL2 {d : ℕ} (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp (Vec d) 2 (volume : Measure (Torus d))) :
    ‖projShellL2 j (heatSemigroupL2 t f)‖ = Real.exp (-t * (j : ℝ)) * ‖projShellL2 j f‖ := by
  rw [projShellL2_heatSemigroupL2 j ht f, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem summable_projModes {d : ℕ} {ι : Type} [Fintype ι] {s : ℝ} (P : ℕ → Prop)
    [DecidablePred P] (c : (Fin d → ℤ) → EuclideanSpace ℂ ι)
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2) :
    Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖if P (freqSq n) then c n else 0‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
    split_ifs; exacts [le_rfl, by rw [norm_zero, zero_pow two_ne_zero, mul_zero]; positivity]) hsum
private theorem tsum_projModes_le {d : ℕ} {ι : Type} [Fintype ι] {s : ℝ} (P : ℕ → Prop)
    [DecidablePred P] (c : (Fin d → ℤ) → EuclideanSpace ℂ ι)
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2) :
    ∑' n : Fin d → ℤ, (freqSq n : ℝ) ^ s * ‖if P (freqSq n) then c n else 0‖ ^ 2 ≤
      ∑' n : Fin d → ℤ, (freqSq n : ℝ) ^ s * ‖c n‖ ^ 2 := Summable.tsum_le_tsum (fun n ↦ by
  split_ifs; exacts [le_rfl, by rw [norm_zero, zero_pow two_ne_zero, mul_zero]; positivity])
  (summable_projModes P c hsum) hsum

private def mkProjVecRaw {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P] (u : Hdot d s) :
    Hdot d s := Hdot.ofFourierModes (fun n ↦ if P (freqSq n) then Hdot.fourierCoeff u n else 0)
  (by split_ifs <;> simp) (fun n ↦ by simp only [freqSq_neg]; split_ifs <;>
    simp [Hdot.cvecConj_fourierCoeff])
  (summable_projModes P (Hdot.fourierCoeff u) (Hdot.summable_fourierCoeff u))
private theorem norm_mkProjVecRaw_le {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (u : Hdot d s) : ‖mkProjVecRaw P u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [Hdot.norm_sq_eq_tsum, Hdot.norm_sq_eq_tsum u]
    simpa [mkProjVecRaw] using tsum_projModes_le P _ (Hdot.summable_fourierCoeff u))
private def mkProjVec {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P] : Hdot d s →L[ℝ] Hdot d s :=
  LinearMap.mkContinuous
    { toFun := mkProjVecRaw P
      map_add' := fun u v ↦ by
        ext n; simp only [mkProjVecRaw, Hdot.fourierCoeff_ofFourierModes, Hdot.fourierCoeff_add]
        split_ifs <;> simp
      map_smul' := fun r u ↦ by
        ext n; simp only [mkProjVecRaw, Hdot.fourierCoeff_ofFourierModes, Hdot.fourierCoeff_smul]
        split_ifs <;> simp }
    1 fun u ↦ (norm_mkProjVecRaw_le P u).trans_eq (one_mul _).symm
private theorem mkProjVec_apply {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (u : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (mkProjVec P u) n = if P (freqSq n) then Hdot.fourierCoeff u n else 0 :=
  Hdot.fourierCoeff_ofFourierModes _ _ _ _ n

/-- Frequency-shell projector $P_j$ on $\dot{H}^s(\mathbb{T}^d)$. -/
def projShell {d : ℕ} {s : ℝ} (j : ℕ) : Hdot d s →L[ℝ] Hdot d s := mkProjVec (· = j)
/-- Low-frequency cutoff projector $P_{\le J}$ on $\dot{H}^s(\mathbb{T}^d)$. -/
def projLe {d : ℕ} {s : ℝ} (J : ℕ) : Hdot d s →L[ℝ] Hdot d s := mkProjVec (· ≤ J)
/-- High-frequency cutoff projector $P_{> J}$ on $\dot{H}^s(\mathbb{T}^d)$. -/
def projGt {d : ℕ} {s : ℝ} (J : ℕ) : Hdot d s →L[ℝ] Hdot d s := mkProjVec (J < ·)
@[simp] theorem fourierCoeff_projShell {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (projShell j u) n = if freqSq n = j then Hdot.fourierCoeff u n else 0 :=
  mkProjVec_apply _ u n
@[simp] theorem fourierCoeff_projLe {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (projLe J u) n = if freqSq n ≤ J then Hdot.fourierCoeff u n else 0 :=
  mkProjVec_apply _ u n
@[simp] theorem fourierCoeff_projGt {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (projGt J u) n = if J < freqSq n then Hdot.fourierCoeff u n else 0 :=
  mkProjVec_apply _ u n
theorem norm_projShell_le {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d s) : ‖projShell j u‖ ≤ ‖u‖ :=
  norm_mkProjVecRaw_le _ u
theorem norm_projLe_le {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) : ‖projLe J u‖ ≤ ‖u‖ :=
  norm_mkProjVecRaw_le _ u
theorem norm_projGt_le {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) : ‖projGt J u‖ ≤ ‖u‖ :=
  norm_mkProjVecRaw_le _ u
@[simp] theorem projShell_zero_eq_zero {d : ℕ} {s : ℝ} (u : Hdot d s) : projShell 0 u = 0 := by
  ext n; simp only [fourierCoeff_projShell, freqSq_eq_zero_iff, Hdot.fourierCoeff_zero_elem]
  split_ifs with hn; exacts [by subst hn; simp, rfl]
@[simp] theorem projShell_projShell_self {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d s) :
    projShell j (projShell j u) = projShell j u := by
  ext n; simp only [fourierCoeff_projShell]; split_ifs <;> rfl
theorem projShell_projShell_of_ne {d : ℕ} {s : ℝ} {j₁ j₂ : ℕ} (h : j₁ ≠ j₂) (u : Hdot d s) :
    projShell j₁ (projShell j₂ u) = 0 := by
  ext n; simp only [fourierCoeff_projShell, Hdot.fourierCoeff_zero_elem]
  split_ifs with h1 h2; exacts [absurd (h1.symm.trans h2) h, rfl, rfl]
@[simp] theorem projLe_idem {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) :
    projLe J (projLe J u) = projLe J u := by
  ext n; simp only [fourierCoeff_projLe]; split_ifs <;> rfl
@[simp] theorem projGt_idem {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) :
    projGt J (projGt J u) = projGt J u := by
  ext n; simp only [fourierCoeff_projGt]; split_ifs <;> rfl
@[simp] theorem projLe_projGt {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) :
    projLe J (projGt J u) = 0 := by
  ext n; simp only [fourierCoeff_projLe, fourierCoeff_projGt, Hdot.fourierCoeff_zero_elem]
  split_ifs with h1 h2; exacts [absurd h2 (Nat.not_lt_of_ge h1), rfl, rfl]
@[simp] theorem projGt_projLe {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) :
    projGt J (projLe J u) = 0 := by
  ext n; simp only [fourierCoeff_projGt, fourierCoeff_projLe, Hdot.fourierCoeff_zero_elem]
  split_ifs with h1 h2; exacts [absurd h1 (Nat.not_lt_of_ge h2), rfl, rfl]
private theorem inner_mkProjVec_left {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (u v : Hdot d s) : ⟪mkProjVec P u, v⟫_ℝ = ⟪u, mkProjVec P v⟫_ℝ := by
  rw [Hdot.inner_eq_tsum, Hdot.inner_eq_tsum]; congr 1; funext n
  rw [mkProjVec_apply, mkProjVec_apply]; split_ifs <;> simp
theorem inner_projShell_left {d : ℕ} {s : ℝ} (j : ℕ) (u v : Hdot d s) :
    ⟪projShell j u, v⟫_ℝ = ⟪u, projShell j v⟫_ℝ := inner_mkProjVec_left (· = j) u v
theorem inner_projLe_left {d : ℕ} {s : ℝ} (J : ℕ) (u v : Hdot d s) :
    ⟪projLe J u, v⟫_ℝ = ⟪u, projLe J v⟫_ℝ := inner_mkProjVec_left (· ≤ J) u v
theorem inner_projGt_left {d : ℕ} {s : ℝ} (J : ℕ) (u v : Hdot d s) :
    ⟪projGt J u, v⟫_ℝ = ⟪u, projGt J v⟫_ℝ := inner_mkProjVec_left (J < ·) u v
theorem inner_projShell_eq_zero {d : ℕ} {s : ℝ} {j₁ j₂ : ℕ} (h : j₁ ≠ j₂) (u v : Hdot d s) :
    ⟪projShell j₁ u, projShell j₂ v⟫_ℝ = 0 := by
  rw [inner_projShell_left, projShell_projShell_of_ne h, inner_zero_right]
theorem inner_projLe_projGt {d : ℕ} {s : ℝ} (J : ℕ) (u v : Hdot d s) :
    ⟪projLe J u, projGt J v⟫_ℝ = 0 := by rw [inner_projLe_left, projLe_projGt, inner_zero_right]
@[simp] theorem projLe_add_projGt {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) :
    projLe J u + projGt J u = u := by
  ext n; simp only [Hdot.fourierCoeff_add, fourierCoeff_projLe, fourierCoeff_projGt]
  split_ifs <;> first | omega | simp
theorem norm_sq_eq_norm_projLe_sq_add_norm_projGt_sq {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) :
    ‖u‖ ^ 2 = ‖projLe J u‖ ^ 2 + ‖projGt J u‖ ^ 2 := by
  conv_lhs => rw [← projLe_add_projGt J u]
  rw [norm_add_sq_real, inner_projLe_projGt, mul_zero, add_zero]

private theorem projLe_sum_ite {H : Type*} [AddCommMonoid H] (ev : H →+ ℂ) (J k : ℕ) (c : ℂ)
    (P : ℕ → H) (hp : ∀ j, ev (P j) = if k = j then c else 0) :
    (if k ≤ J then c else 0) = ev (∑ j ∈ Finset.range (J + 1), P j) := by
  rw [map_sum ev]; simp_rw [hp, Finset.sum_ite_eq]; by_cases h : k ≤ J <;> simp [h]
theorem projLe_eq_sum_projShell {d : ℕ} {s : ℝ} (J : ℕ) (u : Hdot d s) :
    projLe J u = ∑ j ∈ Finset.range (J + 1), projShell j u := by
  ext n i; rw [fourierCoeff_projLe, apply_ite (fun v : CVec d ↦ v i), PiLp.zero_apply]
  exact projLe_sum_ite (AddMonoidHom.mk ⟨fun w : Hdot d s ↦ Hdot.fourierCoeff w n i, by simp⟩
    fun _ _ ↦ by simp) J (freqSq n) (Hdot.fourierCoeff u n i) (projShell · u)
    fun j ↦ by simp [apply_ite (fun v : CVec d ↦ v i)]

@[simp] theorem projShell_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (j : ℕ) (u : Hdot d s₂) :
    Hdot.embed h (projShell j u) = projShell j (Hdot.embed h u) := by ext n; simp
@[simp] theorem projLe_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (J : ℕ) (u : Hdot d s₂) :
    Hdot.embed h (projLe J u) = projLe J (Hdot.embed h u) := by ext n; simp
@[simp] theorem projGt_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (J : ℕ) (u : Hdot d s₂) :
    Hdot.embed h (projGt J u) = projGt J (Hdot.embed h u) := by ext n; simp
theorem norm_projShell_sq_eq_sum {d : ℕ} {s : ℝ} {j : ℕ} (_hj : 1 ≤ j) (u : Hdot d s) :
    ‖projShell j u‖ ^ 2 = (j : ℝ) ^ s * ∑ n ∈ freqShell d j, ‖Hdot.fourierCoeff u n‖ ^ 2 := by
  rw [Hdot.norm_sq_eq_tsum, tsum_eq_sum (s := freqShell d j) fun n hn ↦ by
    rw [mem_freqShell_iff] at hn; simp [hn], Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [mem_freqShell_iff] at hn; simp [hn]

private def projShellToRaw {d : ℕ} (s₁ s₂ : ℝ) (j : ℕ) (u : Hdot d s₁) : Hdot d s₂ :=
  Hdot.ofFourierModes (fun n ↦ if freqSq n = j then Hdot.fourierCoeff u n else 0)
    (by split_ifs <;> simp) (fun n ↦ by simp only [freqSq_neg]; split_ifs <;>
      simp [Hdot.cvecConj_fourierCoeff])
    (summable_of_ne_finset_zero (s := freqShell d j) fun n hn ↦ by
      rw [mem_freqShell_iff] at hn; simp [hn])
private theorem norm_projShellToRaw_sq {d : ℕ} (s₁ s₂ : ℝ) {j : ℕ} (hj : 1 ≤ j) (u : Hdot d s₁) :
    ‖projShellToRaw s₁ s₂ j u‖ ^ 2 = (j : ℝ) ^ (s₂ - s₁) * ‖projShell j u‖ ^ 2 := by
  have h1 : ‖projShellToRaw s₁ s₂ j u‖ ^ 2 =
      (j : ℝ) ^ s₂ * ∑ n ∈ freqShell d j, ‖Hdot.fourierCoeff u n‖ ^ 2 := by
    rw [Hdot.norm_sq_eq_tsum, tsum_eq_sum (s := freqShell d j) fun n hn ↦ by
      rw [mem_freqShell_iff] at hn; simp [projShellToRaw, hn], Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [mem_freqShell_iff] at hn; simp [projShellToRaw, hn]
  rw [h1, norm_projShell_sq_eq_sum hj u, ← mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hj),
    sub_add_cancel]

/-- Cross-Sobolev shell projector $P_j : \dot{H}^{s_1}(\mathbb{T}^d) \to
\dot{H}^{s_2}(\mathbb{T}^d)$ for arbitrary $s_1, s_2 \in \mathbb{R}$. -/
def projShellTo {d : ℕ} (s₁ s₂ : ℝ) (j : ℕ) : Hdot d s₁ →L[ℝ] Hdot d s₂ :=
  let bound : ℝ := if j = 0 then 0 else (j : ℝ) ^ ((s₂ - s₁) / 2)
  LinearMap.mkContinuous
    { toFun := projShellToRaw s₁ s₂ j
      map_add' := fun u v ↦ by
        ext n; simp only [projShellToRaw, Hdot.fourierCoeff_ofFourierModes, Hdot.fourierCoeff_add]
        split_ifs <;> simp
      map_smul' := fun r u ↦ by
        ext n; simp only [projShellToRaw, Hdot.fourierCoeff_ofFourierModes, Hdot.fourierCoeff_smul]
        split_ifs <;> simp }
    bound fun u ↦ by
      change ‖projShellToRaw s₁ s₂ j u‖ ≤ bound * ‖u‖; by_cases hj : j = 0
      · subst hj; have hz : projShellToRaw s₁ s₂ 0 u = 0 := by
          ext n; simp only [projShellToRaw, Hdot.fourierCoeff_ofFourierModes, freqSq_eq_zero_iff,
            Hdot.fourierCoeff_zero_elem]; split_ifs with hn; exacts [by subst hn; simp, rfl]
        simp [bound, hz]
      · have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hj)
        have hbn : 0 ≤ bound := by simp only [bound, hj, ↓reduceIte]; positivity
        have hbd : bound ^ 2 = (j : ℝ) ^ (s₂ - s₁) := by
          simp only [bound, hj, ↓reduceIte, ← Real.rpow_natCast ((j : ℝ) ^ ((s₂ - s₁) / 2)) 2,
            ← Real.rpow_mul hjpos.le]; ring_nf
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbn (norm_nonneg u))).mp ?_
        rw [norm_projShellToRaw_sq s₁ s₂ (Nat.one_le_iff_ne_zero.mpr hj) u, mul_pow, hbd]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_projShell_le j u) 2) (by positivity)
@[simp] theorem fourierCoeff_projShellTo {d : ℕ} (s₁ s₂ : ℝ) (j : ℕ) (u : Hdot d s₁)
    (n : Fin d → ℤ) : Hdot.fourierCoeff (projShellTo s₁ s₂ j u) n =
      if freqSq n = j then Hdot.fourierCoeff u n else 0 :=
  Hdot.fourierCoeff_ofFourierModes (fun n ↦ if freqSq n = j then Hdot.fourierCoeff u n else 0)
    _ _ _ n
@[simp] theorem projShellTo_self {d : ℕ} (s : ℝ) (j : ℕ) (u : Hdot d s) :
    projShellTo s s j u = projShell j u := by ext n; simp
theorem norm_projShellTo_sq {d : ℕ} (s₁ s₂ : ℝ) {j : ℕ} (hj : 1 ≤ j) (u : Hdot d s₁) :
    ‖projShellTo s₁ s₂ j u‖ ^ 2 = (j : ℝ) ^ (s₂ - s₁) * ‖projShell j u‖ ^ 2 :=
  norm_projShellToRaw_sq s₁ s₂ hj u
theorem norm_projShell_shift_sq {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {j : ℕ} (hj : 1 ≤ j)
    (u : Hdot d s₂) :
    ‖projShell j u‖ ^ 2 = (j : ℝ) ^ (s₂ - s₁) * ‖projShell j (Hdot.embed h u)‖ ^ 2 := by
  rw [norm_projShell_sq_eq_sum hj u, norm_projShell_sq_eq_sum hj (Hdot.embed h u), ← mul_assoc,
    ← Real.rpow_add (Nat.cast_pos.mpr hj), sub_add_cancel]; simp

private theorem vecFourierCoeff_re_im {d : ℕ} (f : Lp (Vec d) 2 (volume : Measure (Torus d)))
    (n : Fin d → ℤ) (i : Fin d) :
    (vecFourierCoeff f n i).re = UnitAddTorus.torusCosCoeff f n i ∧
      (vecFourierCoeff f n i).im = UnitAddTorus.torusSinCoeff f n i := by
  let pr : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hint : Integrable (fun z : Torus d ↦ mFourier (-n) z • (f z i : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp (pr.integrable_comp ((Lp.memLp f).integrable
      one_le_two))).bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun z ↦
        (ContinuousMap.norm_coe_le_norm (mFourier (-n)) z).trans_eq UnitAddTorus.mFourier_norm)
  have hcos := UnitAddTorus.torusCosCoeff_comp_clm pr ((Lp.memLp f).integrable one_le_two) n
  have hsin := UnitAddTorus.torusSinCoeff_comp_clm pr ((Lp.memLp f).integrable one_le_two) n
  refine ⟨?_, ?_⟩
  · rw [← show UnitAddTorus.torusCosCoeff (fun z ↦ f z i) n = UnitAddTorus.torusCosCoeff f n i
        from hcos, vecFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint,
      UnitAddTorus.torusCosCoeff_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_re, smul_eq_mul])
  · rw [← show UnitAddTorus.torusSinCoeff (fun z ↦ f z i) n = UnitAddTorus.torusSinCoeff f n i
        from hsin, vecFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint,
      UnitAddTorus.torusSinCoeff_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_im, smul_eq_mul])
theorem toL2_projShell {d : ℕ} (j : ℕ) (u : Hdot d 0) :
    Hdot.toL2 (projShell j u) = projShellL2 j (Hdot.toL2 u) := by
  apply UnitAddTorus.eq_of_torusCoeff_eq <;> intro n <;> ext i
  · have h1 := (vecFourierCoeff_re_im (Hdot.toL2 (projShell j u)) n i).1
    rw [torusCosCoeff_projShellL2, ← h1]; simp only [Hdot.vecFourierCoeff_toL2,
      fourierCoeff_projShell] at h1 ⊢
    split_ifs <;> simp [← (vecFourierCoeff_re_im (Hdot.toL2 u) n i).1]
  · have h1 := (vecFourierCoeff_re_im (Hdot.toL2 (projShell j u)) n i).2
    rw [torusSinCoeff_projShellL2, ← h1]; simp only [Hdot.vecFourierCoeff_toL2,
      fourierCoeff_projShell] at h1 ⊢
    split_ifs <;> simp [← (vecFourierCoeff_re_im (Hdot.toL2 u) n i).2]

private def mkProjMatRaw {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P] (F : HdotMat d s) :
    HdotMat d s := HdotMat.ofFourierModes
  (fun n ↦ if P (freqSq n) then HdotMat.fourierCoeff F n else 0) (by split_ifs <;> simp)
  (fun n ↦ by simp only [freqSq_neg]; split_ifs <;> simp [HdotMat.cmatConj_fourierCoeff])
  (summable_projModes P (HdotMat.fourierCoeff F) (HdotMat.summable_fourierCoeff F))
private theorem norm_mkProjMatRaw_le {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (F : HdotMat d s) : ‖mkProjMatRaw P F‖ ≤ ‖F‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [HdotMat.norm_sq_eq_tsum, HdotMat.norm_sq_eq_tsum F]
    simpa [mkProjMatRaw] using tsum_projModes_le P _ (HdotMat.summable_fourierCoeff F))
private def mkProjMat {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P] :
    HdotMat d s →L[ℝ] HdotMat d s :=
  LinearMap.mkContinuous
    { toFun := mkProjMatRaw P
      map_add' := fun F G ↦ by
        ext n; simp only [mkProjMatRaw, HdotMat.fourierCoeff_ofFourierModes,
          HdotMat.fourierCoeff_add]
        split_ifs <;> simp
      map_smul' := fun r F ↦ by
        ext n; simp only [mkProjMatRaw, HdotMat.fourierCoeff_ofFourierModes,
          HdotMat.fourierCoeff_smul]
        split_ifs <;> simp }
    1 fun F ↦ (norm_mkProjMatRaw_le P F).trans_eq (one_mul _).symm
private theorem mkProjMat_apply {d : ℕ} {s : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (F : HdotMat d s) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (mkProjMat P F) n =
      if P (freqSq n) then HdotMat.fourierCoeff F n else 0 :=
  HdotMat.fourierCoeff_ofFourierModes _ _ _ _ n

/-- Frequency-shell projector $P_j$ on $\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$. -/
def projShellMat {d : ℕ} {s : ℝ} (j : ℕ) : HdotMat d s →L[ℝ] HdotMat d s := mkProjMat (· = j)
/-- Low-frequency cutoff projector $P_{\le J}$ on
$\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$. -/
def projLeMat {d : ℕ} {s : ℝ} (J : ℕ) : HdotMat d s →L[ℝ] HdotMat d s := mkProjMat (· ≤ J)
/-- High-frequency cutoff projector $P_{> J}$ on
$\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$. -/
def projGtMat {d : ℕ} {s : ℝ} (J : ℕ) : HdotMat d s →L[ℝ] HdotMat d s := mkProjMat (J < ·)
@[simp] theorem fourierCoeff_projShellMat {d : ℕ} {s : ℝ} (j : ℕ) (F : HdotMat d s)
    (n : Fin d → ℤ) : HdotMat.fourierCoeff (projShellMat j F) n =
      if freqSq n = j then HdotMat.fourierCoeff F n else 0 := mkProjMat_apply _ F n
@[simp] theorem fourierCoeff_projLeMat {d : ℕ} {s : ℝ} (J : ℕ) (F : HdotMat d s) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (projLeMat J F) n = if freqSq n ≤ J then HdotMat.fourierCoeff F n else 0 :=
  mkProjMat_apply _ F n
@[simp] theorem fourierCoeff_projGtMat {d : ℕ} {s : ℝ} (J : ℕ) (F : HdotMat d s) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (projGtMat J F) n = if J < freqSq n then HdotMat.fourierCoeff F n else 0 :=
  mkProjMat_apply _ F n
theorem norm_projShellMat_le {d : ℕ} {s : ℝ} (j : ℕ) (F : HdotMat d s) :
    ‖projShellMat j F‖ ≤ ‖F‖ := norm_mkProjMatRaw_le _ F
theorem norm_projLeMat_le {d : ℕ} {s : ℝ} (J : ℕ) (F : HdotMat d s) :
    ‖projLeMat J F‖ ≤ ‖F‖ := norm_mkProjMatRaw_le _ F
theorem norm_projGtMat_le {d : ℕ} {s : ℝ} (J : ℕ) (F : HdotMat d s) :
    ‖projGtMat J F‖ ≤ ‖F‖ := norm_mkProjMatRaw_le _ F
@[simp] theorem projLeMat_add_projGtMat {d : ℕ} {s : ℝ} (J : ℕ) (F : HdotMat d s) :
    projLeMat J F + projGtMat J F = F := by
  ext n; simp only [HdotMat.fourierCoeff_add, fourierCoeff_projLeMat, fourierCoeff_projGtMat]
  split_ifs <;> first | omega | simp
theorem norm_sq_eq_norm_projLeMat_sq_add_norm_projGtMat_sq {d : ℕ} {s : ℝ} (J : ℕ)
    (F : HdotMat d s) : ‖F‖ ^ 2 = ‖projLeMat J F‖ ^ 2 + ‖projGtMat J F‖ ^ 2 := by
  conv_lhs => rw [← projLeMat_add_projGtMat J F]
  have h0 : ⟪projLeMat J F, projGtMat J F⟫_ℝ = 0 := by
    rw [HdotMat.inner_eq_tsum]; convert tsum_zero with n
    simp only [fourierCoeff_projLeMat, fourierCoeff_projGtMat]
    split_ifs with h1 h2; exacts [absurd (Nat.lt_of_lt_of_le h2 h1) (lt_irrefl _), by simp,
      by simp, by simp]
  rw [norm_add_sq_real, h0, mul_zero, add_zero]
theorem projLeMat_eq_sum_projShellMat {d : ℕ} {s : ℝ} (J : ℕ) (F : HdotMat d s) :
    projLeMat J F = ∑ j ∈ Finset.range (J + 1), projShellMat j F := by
  ext n p; rw [fourierCoeff_projLeMat, apply_ite (fun M : CMat d ↦ M p), PiLp.zero_apply]
  exact projLe_sum_ite (AddMonoidHom.mk ⟨fun G : HdotMat d s ↦ HdotMat.fourierCoeff G n p, by simp⟩
    fun _ _ ↦ by simp) J (freqSq n) (HdotMat.fourierCoeff F n p) (projShellMat · F)
    fun j ↦ by simp [apply_ite (fun M : CMat d ↦ M p)]

/-- Smooth finite-sum trigonometric synthesis
$\sum_{n \in A_j} \hat{u}(n) \mathrm{e}^{\mathrm{i} n \cdot x}$ of the shell projection $P_j u$. -/
def projShellSmooth {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d s) : Torus d → Vec d :=
  fun z ↦ WithLp.toLp 2 fun i ↦ (∑ n ∈ freqShell d j, Hdot.fourierCoeff u n i * mFourier n z).re
theorem projShellSmooth_def {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d s) : projShellSmooth j u =
    fun z ↦ WithLp.toLp 2 fun i ↦
      (∑ n ∈ freqShell d j, Hdot.fourierCoeff u n i * mFourier n z).re := by
  funext z; simp [projShellSmooth]
theorem isSmoothVec_projShellSmooth {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d s) :
    IsSmoothVec (projShellSmooth j u) := by
  rw [isSmoothVec_def]; intro i
  rw [show (fun z : Torus d ↦ projShellSmooth j u z i) = fun z ↦ ∑ n ∈ freqShell d j,
      ((Hdot.fourierCoeff u n i).re * (mFourier n z).re -
        (Hdot.fourierCoeff u n i).im * (mFourier n z).im)
    from funext fun z ↦ by simp [projShellSmooth, Complex.re_sum, Complex.mul_re]]
  exact isSmoothScalar_sum (freqShell d j) fun n _ ↦
    ((isSmoothScalar_mFourier_re n).smul _).sub ((isSmoothScalar_mFourier_im n).smul _)
private theorem real_projShellSmooth_sum {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d s) (z : Torus d)
    (i : Fin d) : ((projShellSmooth j u z i : ℝ) : ℂ) =
      ∑ n ∈ freqShell d j, Hdot.fourierCoeff u n i * mFourier n z := by
  rw [projShellSmooth]; refine Complex.conj_eq_iff_re.mp ?_; rw [map_sum]
  refine Finset.sum_equiv (Equiv.neg (Fin d → ℤ)) (fun _ ↦ by simp) fun n _ ↦ ?_
  have hhc := congrArg (fun v : CVec d ↦ v i) (Hdot.cvecConj_fourierCoeff u n)
  simp only [cvecConj_apply] at hhc; rw [map_mul, hhc, Equiv.neg_apply, UnitAddTorus.mFourier_neg]
private theorem mFourierCoeff_const_mul_mFourier {d : ℕ} (c : ℂ) (k n : Fin d → ℤ) :
    mFourierCoeff (fun z : Torus d ↦ c * mFourier k z) n = if k = n then c else 0 := by
  change mFourierCoeff (c • ⇑(mFourier k)) n = _; rw [UnitAddTorus.mFourierCoeff_smul,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, smul_eq_mul, Pi.single_apply]
  by_cases hkn : n = k; exacts [by subst hkn; simp, by simp [hkn, Ne.symm hkn]]
private theorem mFourierCoeff_sum_smul_mFourier {d : ℕ} {α : Type*} (S : Finset α)
    (c : α → ℂ) (k : α → Fin d → ℤ) (n : Fin d → ℤ) :
    mFourierCoeff (fun z : Torus d ↦ ∑ a ∈ S, c a * mFourier (k a) z) n =
      ∑ a ∈ S, if k a = n then c a else 0 := by
  classical
  have h1 (a) : Integrable (fun z : Torus d ↦ c a * mFourier (k a) z) :=
    (continuous_const.mul (mFourier (k a)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint (T : Finset α) : Integrable (fun z : Torus d ↦ ∑ b ∈ T, c b * mFourier (k b) z) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero (Torus d) ℂ volume
    | insert b T hb ih => simp only [Finset.sum_insert hb]; exact (h1 b).add ih
  induction S using Finset.induction_on with | empty => simp [mFourierCoeff] | insert a S ha ih =>
    have heq : (fun z : Torus d ↦ ∑ b ∈ insert a S, c b * mFourier (k b) z) =
        (fun z ↦ c a * mFourier (k a) z) + fun z ↦ ∑ b ∈ S, c b * mFourier (k b) z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [heq, UnitAddTorus.mFourierCoeff_add (h1 a) (hint S), Finset.sum_insert ha, ih,
      mFourierCoeff_const_mul_mFourier]
theorem vecFourierCoeff_projShellSmooth {d : ℕ} {s : ℝ} (j : ℕ) (u : Hdot d s) (n : Fin d → ℤ) :
    vecFourierCoeff (projShellSmooth j u) n =
      if freqSq n = j then Hdot.fourierCoeff u n else 0 := by
  ext i; rw [vecFourierCoeff_apply, show (fun z : Torus d ↦ (projShellSmooth j u z i : ℂ)) =
      fun z ↦ ∑ m ∈ freqShell d j, Hdot.fourierCoeff u m i * mFourier m z from
    funext fun z ↦ real_projShellSmooth_sum j u z i, mFourierCoeff_sum_smul_mFourier,
    Finset.sum_ite_eq']; by_cases hn : freqSq n = j <;> simp [hn]
@[simp] theorem ofSmooth_projShellSmooth {d : ℕ} {s : ℝ} (s' : ℝ) (j : ℕ) (u : Hdot d s)
    (hs : IsSmoothVec (projShellSmooth j u) := isSmoothVec_projShellSmooth j u)
    (h0 : vecFourierCoeff (projShellSmooth j u) 0 = 0 := by
      rw [vecFourierCoeff_projShellSmooth]; split_ifs <;> simp) :
    Hdot.ofSmooth s' (projShellSmooth j u) hs h0 = projShellTo s s' j u := by
  ext n; rw [Hdot.fourierCoeff_ofSmooth, vecFourierCoeff_projShellSmooth, fourierCoeff_projShellTo]

/-! ### 3. Shell-Counting Unboundedness and Subsequence -/

/-- Ball-counting identity (`\eqref{eqn:S=sum r}`): $\sum_{m \le N} |A_m|$ counts all integer
lattice points $n \in \mathbb{Z}^d$ with $|n|^2 \le N$. -/
theorem sum_card_freqShell_le (d N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (freqShell d m).card =
      ((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n ↦ freqSq n ≤ N)).card := by
  have hunion : (Finset.range (N + 1)).biUnion (freqShell d) =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n ↦ freqSq n ≤ N) := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, mem_freqShell_iff, Finset.mem_filter,
      Fintype.mem_piFinset]
    exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨fun i ↦ abs_coord_le_freqSq (h ▸ Nat.lt_succ_iff.mp hm) i,
      h ▸ Nat.lt_succ_iff.mp hm⟩, fun ⟨_, hn⟩ ↦ ⟨freqSq n, Nat.lt_succ_iff.mpr hn, rfl⟩⟩
  rw [← hunion, Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_freqShell hne]
/-- Ball lower bound: every point in the cube $[-k, k]^d$ satisfies $|n|^2 \le d k^2$. -/
theorem pow_le_sum_card_freqShell_mul_sq {d : ℕ} (k : ℕ) :
    (2 * k + 1) ^ d ≤ ∑ m ∈ Finset.range (d * k ^ 2 + 1), (freqShell d m).card := by
  rw [sum_card_freqShell_le]; refine (card_piFinset_Icc d k) ▸ Finset.card_le_card fun n hn ↦ ?_
  simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hn
  have hfreq : freqSq n ≤ d * k ^ 2 := by
    rw [freqSq_def]; refine (Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (Int.ofNat_le.mp
      (by simpa [← Int.abs_eq_natAbs] using abs_le.mpr (hn i))) 2).trans_eq (by simp)
  exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ abs_coord_le_freqSq hfreq i, hfreq⟩

private def gaussPow (m : ℕ) : ℤ × ℤ :=
  Nat.rec (1, 0) (fun _ p ↦ (2 * p.1 - p.2, p.1 + 2 * p.2)) m
private theorem gaussPow_cast (m : ℕ) :
    ((gaussPow m).1 : ℂ) + ((gaussPow m).2 : ℂ) * I = (2 + I) ^ m := by
  induction m with | zero => simp [gaussPow] | succ m ih =>
    change ((2 * (gaussPow m).1 - (gaussPow m).2 : ℤ) : ℂ) +
        ((gaussPow m).1 + 2 * (gaussPow m).2 : ℤ) * I = (2 + I) ^ (m + 1)
    rw [pow_succ, ← ih]; push_cast; linear_combination -((gaussPow m).2 : ℂ) * Complex.I_sq
private theorem gaussPow_normSq (m : ℕ) : (gaussPow m).1 ^ 2 + (gaussPow m).2 ^ 2 = 5 ^ m := by
  induction m with | zero => simp [gaussPow] | succ m ih =>
    change (2 * (gaussPow m).1 - (gaussPow m).2) ^ 2 +
      ((gaussPow m).1 + 2 * (gaussPow m).2) ^ 2 = 5 ^ (m + 1); linarith [pow_succ' (5 : ℤ) m]
private theorem gaussPow_im_ne_zero {m : ℕ} (hm : 1 ≤ m) : (gaussPow m).2 ≠ 0 := by
  have hmod : ((gaussPow m).1 + 2 * (gaussPow m).2) % 5 ≠ 0 ∧
      ((gaussPow m).1 - 2 * (gaussPow m).2) % 5 = 0 := by
    induction m, hm using Nat.le_induction with | base => decide | succ m _ ih =>
      change (2 * (gaussPow m).1 - (gaussPow m).2 + 2 * ((gaussPow m).1 + 2 * (gaussPow m).2)) %
        5 ≠ 0 ∧ (2 * (gaussPow m).1 - (gaussPow m).2 - 2 * ((gaussPow m).1 + 2 * (gaussPow m).2))
        % 5 = 0; have := ih.1; have := ih.2; omega
  intro h0; simp only [h0, mul_zero, add_zero, sub_zero] at hmod; exact hmod.1 hmod.2

private theorem k_add_one_le_card_freqShell_two (k : ℕ) : k + 1 ≤ (freqShell 2 (5 ^ k)).card := by
  let pt (r : ℕ) : Fin 2 → ℤ :=
    ![(gaussPow r).1 * (gaussPow (k - r)).1 + (gaussPow r).2 * (gaussPow (k - r)).2,
      -((gaussPow r).1 * (gaussPow (k - r)).2) + (gaussPow r).2 * (gaussPow (k - r)).1]
  have hsubI (b : ℕ) : (2 - I : ℂ) ^ b = ((gaussPow b).1 : ℂ) - ((gaussPow b).2 : ℂ) * I := by
    have hc := congrArg star (gaussPow_cast b)
    simp only [map_add, map_mul, map_pow, Complex.star_def, conj_I, Complex.conj_ofNat] at hc
    simpa [sub_eq_add_neg, mul_comm, Complex.conj_ofReal] using hc.symm
  have hcast (r : ℕ) : ((pt r 0 : ℤ) : ℂ) + ((pt r 1 : ℤ) : ℂ) * I =
      (2 + I) ^ r * (2 - I) ^ (k - r) := by
    rw [← gaussPow_cast r, hsubI (k - r)]; simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; linear_combination ((gaussPow r).2 : ℂ) * ((gaussPow (k - r)).2 : ℂ) * Complex.I_sq
  have hmem {r : ℕ} (hr : r ≤ k) : pt r ∈ freqShell 2 (5 ^ k) := by
    rw [mem_freqShell_iff]; refine Int.ofNat.inj ?_
    calc (freqSq (pt r) : ℤ) = (pt r 0) ^ 2 + (pt r 1) ^ 2 := by
          rw [freqSq_def, Fin.sum_univ_two]; push_cast; simp
      _ = ((gaussPow r).1 ^ 2 + (gaussPow r).2 ^ 2) *
            ((gaussPow (k - r)).1 ^ 2 + (gaussPow (k - r)).2 ^ 2) := by
          simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      _ = (5 ^ k : ℕ) := by
          rw [gaussPow_normSq r, gaussPow_normSq (k - r)]; push_cast
          rw [← pow_add, Nat.add_sub_of_le hr]
  have hinj : Set.InjOn pt (Finset.range (k + 1)) := by
    intro r hr s hs heq; rw [Finset.coe_range, Set.mem_Iio] at hr hs; by_contra hne
    wlog hrs : r < s generalizing r s
    · exact this hs hr heq.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.not_lt.mp hrs) (Ne.symm hne))
    have hfac : (2 + I : ℂ) ^ r * (2 - I) ^ (k - s) * (2 - I) ^ (s - r) =
        (2 + I : ℂ) ^ r * (2 - I) ^ (k - s) * (2 + I) ^ (s - r) := by
      calc _ = (2 + I : ℂ) ^ r * (2 - I) ^ (k - r) := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_sub_cancel (Nat.lt_succ_iff.mp hs) hrs.le]
        _ = (2 + I : ℂ) ^ s * (2 - I) ^ (k - s) := by
            rw [← hcast r, ← hcast s, congrFun heq 0, congrFun heq 1]
        _ = _ := by rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hrs.le]
    have hne0 : (2 + I : ℂ) ^ r * (2 - I) ^ (k - s) ≠ 0 := mul_ne_zero
      (pow_ne_zero _ fun h ↦ by have := congrArg re h; norm_num at this)
      (pow_ne_zero _ fun h ↦ by have := congrArg re h; norm_num at this)
    have him := congrArg Complex.im (mul_left_cancel₀ hne0 hfac)
    rw [hsubI (s - r), ← gaussPow_cast (s - r)] at him; simp at him
    exact gaussPow_im_ne_zero (Nat.sub_pos_of_lt hrs)
      (by exact_mod_cast (by linarith : ((gaussPow (s - r)).2 : ℝ) = 0))
  exact (Finset.card_range (k + 1)).symm.trans_le (Finset.card_le_card_of_injOn pt
    (fun r hr ↦ hmem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) hinj)

private theorem card_freqShell_two_le {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    (freqShell 2 j).card ≤ (freqShell d j).card := by
  let lift (n : Fin 2 → ℤ) : Fin d → ℤ :=
    fun i ↦ if (i : ℕ) = 0 then n 0 else if (i : ℕ) = 1 then n 1 else 0
  have hfreq (n) : freqSq (lift n) = freqSq n := by
    let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
    rw [freqSq_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨fun h ↦ by simp [Fin.ext_iff, i0, i1] at h, Finset.mem_univ i1⟩),
      Finset.sum_eq_zero fun i hi ↦ by
        have h1 : (i : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h0 : (i : ℕ) ≠ 0 :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp [lift, h0, h1], add_zero, freqSq_def, Fin.sum_univ_two]; simp [lift, i0, i1]
  refine Finset.card_le_card_of_injOn lift (fun n hn ↦ by simp_all [hfreq n])
    fun n₁ _ n₂ _ h ↦ by ext k; fin_cases k <;> [simpa [lift] using congrFun h ⟨0, by omega⟩;
      simpa [lift] using congrFun h ⟨1, by omega⟩]

/-- Lemma 2.2: for $d \ge 2$, the shell cardinalities $|A_j|$ are
unbounded along $j \ge 1$. -/
theorem unbounded_card_freqShell {d : ℕ} (hd : 2 ≤ d) :
    ∀ M : ℕ, ∃ j : ℕ, 1 ≤ j ∧ M ≤ (freqShell d j).card := fun M ↦
  ⟨5 ^ M, Nat.one_le_pow M 5 (by decide), (Nat.le_add_right M 1).trans
    ((k_add_one_le_card_freqShell_two M).trans (card_freqShell_two_le hd (5 ^ M)))⟩
/-- Lemma 2.2, $\limsup$ formulation: $\limsup_{j \to \infty} |A_j| =
\infty$ in $\mathbb{N}_\infty$. -/
theorem limsup_card_freqShell_eq_top {d : ℕ} (hd : 2 ≤ d) :
    Filter.limsup (fun j ↦ ((freqShell d j).card : ℕ∞)) Filter.atTop = ⊤ := by
  rw [eq_top_iff, Filter.le_limsup_iff]; intro y hy; rw [Filter.frequently_atTop]; intro N
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hy.ne_top
  obtain ⟨j, _, hj⟩ := unbounded_card_freqShell hd (max ((2 * N + 1) ^ d + 1) (m + 1))
  have hjN : N ≤ j := by
    by_contra hlt; push Not at hlt
    have := (card_freqShell_le d j).trans (Nat.pow_le_pow_left (by omega : 2 * j + 1 ≤ 2 * N + 1) d)
    have := (le_max_left _ _).trans hj; omega
  exact ⟨j, hjN, Nat.cast_lt.mpr (by have := (le_max_right _ _).trans hj; omega)⟩
/-- Running maximum $\sup_{j \le N} |A_j|$ diverges to $\infty$ as $N \to \infty$ for $d \ge 2$. -/
theorem tendsto_sSup_card_freqShell {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun N ↦ sSup ((fun j ↦ (freqShell d j).card) '' Set.Iic N))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro M; obtain ⟨j, _, hj⟩ := unbounded_card_freqShell hd M
  exact ⟨j, fun N hN ↦ hj.trans (le_csSup (Set.Finite.bddAbove ((Set.finite_Iic N).image _))
    ⟨j, hN, rfl⟩)⟩

/-- Construct an explicit strictly increasing subsequence $(j_k)_{k \in \mathbb{N}}$ with
$j_k \ge 1$ and $|A_{j_k}| \ge 2^k$ for $d \ge 2$. -/
def goodShellSeq (d : ℕ) (hd : 2 ≤ d) : ℕ → ℕ
  | 0 => 5 ^ 1
  | k + 1 => 5 ^ (max (goodShellSeq d hd k + 1) (2 ^ (k + 1)))
theorem strictMono_goodShellSeq {d : ℕ} (hd : 2 ≤ d) : StrictMono (goodShellSeq d hd) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [goodShellSeq]
    have := Nat.lt_pow_self (n := max (goodShellSeq d hd k + 1) (2 ^ (k + 1))) (by decide : 1 < 5)
    omega
theorem one_le_goodShellSeq {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : 1 ≤ goodShellSeq d hd k := by
  cases k with | zero => simp [goodShellSeq] | succ k => exact Nat.one_le_pow _ 5 (by decide)
theorem two_pow_le_card_goodShellSeq {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    2 ^ k ≤ (freqShell d (goodShellSeq d hd k)).card := by
  cases k with
  | zero => exact (by decide : 1 ≤ 2).trans ((k_add_one_le_card_freqShell_two 1).trans
      (card_freqShell_two_le hd (goodShellSeq d hd 0)))
  | succ k => exact (le_max_right _ _).trans ((Nat.le_add_right _ 1).trans
      ((k_add_one_le_card_freqShell_two _).trans (card_freqShell_two_le hd _)))
theorem one_le_card_goodShellSeq {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    1 ≤ (freqShell d (goodShellSeq d hd k)).card :=
  (Nat.one_le_pow k 2 (by decide)).trans (two_pow_le_card_goodShellSeq hd k)
/-- Summability $\sum_k |A_{j_k}|^{-1} < \infty$ along `goodShellSeq`. -/
theorem summable_inv_card_goodShellSeq {d : ℕ} (hd : 2 ≤ d) :
    Summable (fun k : ℕ ↦ ((freqShell d (goodShellSeq d hd k)).card : ℝ)⁻¹) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ inv_anti₀
    (pow_pos (by norm_num : (0 : ℝ) < 2) k) (by exact_mod_cast two_pow_le_card_goodShellSeq hd k))
    (summable_geometric_two.congr fun k ↦ by rw [one_div, inv_pow])

/-! ### 4. $\Lambda(j)$ Arithmetic and Frequency Support -/

/-- Frequency-interaction index set $\Lambda(j) = \{(k, \ell) \in \mathbb{N}^2 :
\sqrt{k + 1} + \sqrt{\ell + 1} \ge \sqrt{j}\}$. -/
def lambdaSet (j : ℕ) : Set (ℕ × ℕ) :=
  {p | Real.sqrt (j : ℝ) ≤ Real.sqrt ((p.1 : ℝ) + 1) + Real.sqrt ((p.2 : ℝ) + 1)}
theorem lambdaSet_def (j : ℕ) : lambdaSet j =
    {p | Real.sqrt (j : ℝ) ≤ Real.sqrt ((p.1 : ℝ) + 1) + Real.sqrt ((p.2 : ℝ) + 1)} := by
  rw [lambdaSet]
@[simp] theorem mem_lambdaSet_iff {j k ℓ : ℕ} : (k, ℓ) ∈ lambdaSet j ↔
    Real.sqrt (j : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) + Real.sqrt ((ℓ : ℝ) + 1) := Iff.rfl
theorem lambdaSet_symm {j k ℓ : ℕ} : (k, ℓ) ∈ lambdaSet j ↔ (ℓ, k) ∈ lambdaSet j := by
  simp [add_comm]
/-- Lemma 2.4 (i): if $(k, \ell) \in \Lambda(j)$, then
$k + \ell \ge \frac{1}{2}j - 2$, $\frac{1}{2}k + \ell \ge \frac{1}{3}j - \frac{3}{2}$, and
$k + \frac{1}{2}\ell \ge \frac{1}{3}j - \frac{3}{2}$. -/
theorem lambdaSet_inequalities {k ℓ j : ℕ} (h : (k, ℓ) ∈ lambdaSet j) :
    (j : ℝ) / 2 - 2 ≤ (k : ℝ) + (ℓ : ℝ) ∧ (j : ℝ) / 3 - 3 / 2 ≤ (k : ℝ) / 2 + (ℓ : ℝ) ∧
      (j : ℝ) / 3 - 3 / 2 ≤ (k : ℝ) + (ℓ : ℝ) / 2 := by
  set a : ℝ := Real.sqrt ((k : ℝ) + 1); set b : ℝ := Real.sqrt ((ℓ : ℝ) + 1)
  have ha2 : a ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (ℓ : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hjle : (j : ℝ) ≤ (a + b) ^ 2 :=
    (Real.sq_sqrt (Nat.cast_nonneg j)).symm ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 2 * b), sq_nonneg (2 * a - b)]
/-- Frequency-addition support lemma (`\label{lem:Lambda}` (ii)): if $(k, \ell) \notin \Lambda(j)$,
then $A_k + A_\ell$ is disjoint from $A_j$. -/
theorem not_mem_lambdaSet_disjoint_sum {d k ℓ j : ℕ} (h : (k, ℓ) ∉ lambdaSet j)
    {n₁ n₂ : Fin d → ℤ} (h₁ : n₁ ∈ freqShell d k) (h₂ : n₂ ∈ freqShell d ℓ) :
    n₁ + n₂ ∉ freqShell d j := by
  intro hn; rw [mem_freqShell_iff] at h₁ h₂ hn; apply h; rw [mem_lambdaSet_iff]
  have htri : ‖freqCVec (n₁ + n₂)‖ ≤ ‖freqCVec n₁‖ + ‖freqCVec n₂‖ :=
    freqCVec_add n₁ n₂ ▸ norm_add_le _ _
  rw [norm_freqCVec, norm_freqCVec, norm_freqCVec, hn, h₁, h₂] at htri
  have hk := Real.sqrt_lt_sqrt (Nat.cast_nonneg k) (by linarith : (k : ℝ) < k + 1)
  have hℓ := Real.sqrt_lt_sqrt (Nat.cast_nonneg ℓ) (by linarith : (ℓ : ℝ) < ℓ + 1)
  linarith
/-- Lemma 2.4 (ii), Fourier-coefficient form: whenever
$(k, \ell) \notin \Lambda(j)$ and $n \in A_j$, the $n$-th Fourier coefficient of
$P_k f \otimes P_\ell g$ vanishes. -/
theorem matFourierCoeff_projShellSmooth_outer_eq_zero {d : ℕ} {s : ℝ} {k ℓ j : ℕ}
    (h : (k, ℓ) ∉ lambdaSet j) (f g : Hdot d s) {n : Fin d → ℤ} (hn : n ∈ freqShell d j) :
    matFourierCoeff (torusOuter (projShellSmooth k f) (projShellSmooth ℓ g)) n = 0 := by
  ext p; rw [matFourierCoeff_apply]
  have hfun : (fun z : Torus d ↦ (torusOuter (projShellSmooth k f) (projShellSmooth ℓ g) z p : ℂ)) =
      fun z ↦ ∑ q ∈ freqShell d k ×ˢ freqShell d ℓ,
        (Hdot.fourierCoeff f q.1 p.1 * Hdot.fourierCoeff g q.2 p.2) * mFourier (q.1 + q.2) z := by
    funext z; simp only [torusOuter_apply, Complex.ofReal_mul]
    rw [real_projShellSmooth_sum k f z p.1, real_projShellSmooth_sum ℓ g z p.2,
      Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n₂ _ ↦ by rw [UnitAddTorus.mFourier_add]; ring
  rw [hfun, mFourierCoeff_sum_smul_mFourier]; refine Finset.sum_eq_zero fun q hq ↦ ?_
  rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
  have hne : q.1 + q.2 ≠ n := fun heq ↦ not_mem_lambdaSet_disjoint_sum h hq1 hq2 (heq ▸ hn)
  simp [hne]
/-- Lemma 2.4 (ii), matrix projector form: whenever
$(k, \ell) \notin \Lambda(j)$ and $P_k f \otimes P_\ell g$ has zero mean,
$P_j(P_k f \otimes P_\ell g) = 0$ in $\dot{H}^{s'}$ for every $s' \in \mathbb{R}$. -/
theorem projShellMat_ofSmooth_projShellSmooth_outer_eq_zero {d : ℕ} {s : ℝ} (s' : ℝ) {k ℓ j : ℕ}
    (h : (k, ℓ) ∉ lambdaSet j) (f g : Hdot d s)
    (hs : IsSmoothMat (torusOuter (projShellSmooth k f) (projShellSmooth ℓ g)) :=
      (isSmoothVec_projShellSmooth k f).torusOuter (isSmoothVec_projShellSmooth ℓ g))
    (h0 : matFourierCoeff (torusOuter (projShellSmooth k f) (projShellSmooth ℓ g)) 0 = 0) :
    projShellMat j (HdotMat.ofSmooth s' (torusOuter (projShellSmooth k f) (projShellSmooth ℓ g))
      hs h0) = 0 := by
  ext n p; rw [fourierCoeff_projShellMat]; split_ifs with hn
  · simp [HdotMat.fourierCoeff_ofSmooth,
      matFourierCoeff_projShellSmooth_outer_eq_zero h f g (mem_freqShell_iff.mpr hn)]
  · simp
/-- Mean-zero subtracted smooth outer product $P_k f \otimes P_\ell g -
\int_{\mathbb{T}^d} (P_k f \otimes P_\ell g)$ has vanishing $P_j$-projection whenever
$(k, \ell) \notin \Lambda(j)$. -/
theorem projShellMat_ofSmooth_sub_const_projShellSmooth_outer_eq_zero {d : ℕ} {s : ℝ} (s' : ℝ)
    {k ℓ j : ℕ} (h : (k, ℓ) ∉ lambdaSet j) (f g : Hdot d s) :
    let F : Torus d → Mat d :=
      fun z ↦ torusOuter (projShellSmooth k f) (projShellSmooth ℓ g) z -
        WithLp.toLp 2 fun p ↦ (matFourierCoeff
          (torusOuter (projShellSmooth k f) (projShellSmooth ℓ g)) 0 p).re
    ∃ (hF : IsSmoothMat F) (hF0 : matFourierCoeff F 0 = 0),
      projShellMat j (HdotMat.ofSmooth s' F hF hF0) = 0 := by
  set G := torusOuter (projShellSmooth k f) (projShellSmooth ℓ g)
  set c0 : Mat d := WithLp.toLp 2 fun p ↦ (matFourierCoeff G 0 p).re
  set F : Torus d → Mat d := fun z ↦ G z - c0
  have houter := (isSmoothVec_projShellSmooth k f).torusOuter (isSmoothVec_projShellSmooth ℓ g)
  have h1c (p) : Integrable (fun z : Torus d ↦ (G z p : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (((isSmoothMat_def _).mp houter p).integrable)
  have hm_sub (n : Fin d → ℤ) (p : Fin d × Fin d) :
      matFourierCoeff F n p = matFourierCoeff G n p - if n = 0 then ((c0 p : ℝ) : ℂ) else 0 := by
    rw [matFourierCoeff_apply, matFourierCoeff_apply, show (fun z : Torus d ↦ (F z p : ℂ)) =
        (fun z ↦ (G z p : ℂ)) + fun _ ↦ -((c0 p : ℝ) : ℂ) from funext fun z ↦ by
        simp [F, sub_eq_add_neg], UnitAddTorus.mFourierCoeff_add (h1c p) (integrable_const _),
      show (fun _ : Torus d ↦ -((c0 p : ℝ) : ℂ)) = fun z ↦ (-((c0 p : ℝ) : ℂ)) * mFourier 0 z
        from funext fun z ↦ by simp [UnitAddTorus.mFourier_zero],
      mFourierCoeff_const_mul_mFourier, sub_eq_add_neg]
    by_cases hn0 : n = 0; exacts [by subst hn0; simp, by simp [hn0, Ne.symm hn0]]
  have hF0 : matFourierCoeff F 0 = 0 := by
    ext p; rw [hm_sub 0 p, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
    have him : (matFourierCoeff G 0 p).im = 0 := by
      rw [matFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, smul_eq_mul,
        one_mul, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (h1c p)]; simp
    exact Complex.ext (by simp [c0]) (by simpa using him)
  refine ⟨(isSmoothMat_def _).mpr fun p ↦ ((isSmoothMat_def _).mp houter p).sub
    (isSmoothScalar_const (c0 p)), hF0, ?_⟩
  ext n p; rw [fourierCoeff_projShellMat]; split_ifs with hn
  · rw [HdotMat.fourierCoeff_ofSmooth, hm_sub n p]
    have hzero := congrArg (fun M : CMat d ↦ M p)
      (matFourierCoeff_projShellSmooth_outer_eq_zero h f g (mem_freqShell_iff.mpr hn))
    simp only [PiLp.zero_apply] at hzero; rw [hzero, zero_sub]
    by_cases hn0 : n = 0
    · subst hn0; exfalso; apply h; have hj0 : j = 0 := by simpa using hn.symm
      rw [mem_lambdaSet_iff, hj0]; simp only [CharP.cast_eq_zero, Real.sqrt_zero]; positivity
    · simp [hn0]
  · simp

end Papers.arxiv_2610_23591
