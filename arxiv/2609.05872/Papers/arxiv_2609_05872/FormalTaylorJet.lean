module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.AlgebraicMainTheorem
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariable Smooth Derivatives and Formal Taylor Series Along Moving Saddles

Develops the multivariable smooth calculus and formal Taylor jet homomorphisms needed for
Section 5.2 (Theorems 5.11 and 5.12) of Jiuhe Liu,
"An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* Coordinate partial derivatives `coordDeriv`, iterated partial derivatives `multiDeriv`, and
  normalized Taylor coefficients `taylorTerm` on open subsets $U \subseteq \mathbb{R}^n$, together
  with Clairaut symmetry (`coordDeriv_comm`) and the multivariable Leibniz rule (`taylorTerm_mul`);
* Formal Taylor series maps `formalTaylorAlong` and `formalTaylorParamAlong` valued in
  `FormalBRSTSeries (SmoothComplexOn I) n m` ($A = C^\infty(I, \mathbb{C})$), proving that
  `formalTaylorAlong` is a ring homomorphism intertwining `coordDeriv k` with `partialX` and
  satisfying the moving-saddle chain rule `seriesDeriv_formalTaylorAlong`.

## Main declarations

* `coordDeriv`, `coordDeriv_comm`: coordinate partial derivatives and Clairaut symmetry on open
  $U \subseteq \mathbb{R}^n$.
* `multiDeriv`, `taylorTerm`, `taylorTerm_mul`: iterated partial derivatives, normalized Taylor
  coefficients, and multivariable Leibniz rule.
* `formalTaylorAlong`, `formalTaylorParamAlong`, `formalTaylorAlong_mul`: formal Taylor series
  along a smooth curve $\tilde{y} : I \to U$ and multiplicative homomorphism property.
* `partialX_formalTaylorAlong_base`, `partialX_formalTaylorParamAlong_base`: intertwining of
  `partialX` with `coordDeriv`.
* `saddleVelocityCoeff`, `saddleVelocitySeries`, `seriesDeriv_formalTaylorAlong`: moving-saddle
  chain rule $\partial_t (\mathrm{Taylor}_{\tilde{y}_t} F) = \sum_k (\partial_t \tilde{y}_t^k)
  \partial_{x^k} (\mathrm{Taylor}_{\tilde{y}_t} F)$.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Section 5.2 formal Taylor identification and moving-saddle chain rule (lines 1078, 1151--1176)
  of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators ContDiff Matrix Topology
open FormalBRSTSeries

section SmoothComplexHelpers

theorem smoothComplexOn_ext {I : Set ℝ} {f g : SmoothComplexOn I}
    (h : ∀ t : I, smoothEval t f = smoothEval t g) : f = g := by
  ext1; funext t; have ht := h t; rwa [smoothEval_apply, smoothEval_apply] at ht

@[simp]
theorem smoothEval_mkSmoothOn {I : Set ℝ} (t : I) (F : ℝ → ℂ) (hF : ContDiffOn ℝ ∞ F I) :
    smoothEval t (mkSmoothOn I F hF) = F t.1 := by rw [smoothEval_apply, mkSmoothOn_coe]

theorem IsFormalPowerSeriesInX.isPureBosonic {A : Type*} [CommRing A] {n m : ℕ}
    {f : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInX f) : IsPureBosonic f :=
  (isFormalPowerSeriesInX_iff.mp hf).1

theorem IsFormalPowerSeriesInX.coeff_eq_zero_of_fst_ne {A : Type*} [CommRing A] {n m : ℕ}
    {f : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInX f) :
    ∀ idx : BosonIndex n m, idx.1 ≠ 0 → f.coeff idx = 0 :=
  (isFormalPowerSeriesInX_iff.mp hf).2

theorem IsFormalPowerSeriesInBaseX.inX {A : Type*} [CommRing A] {n m : ℕ}
    {f : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInBaseX f) :
    IsFormalPowerSeriesInX f :=
  (isFormalPowerSeriesInBaseX_iff.mp hf).1

theorem IsFormalPowerSeriesInBaseX.natAdd_eq_zero {A : Type*} [CommRing A] {n m : ℕ}
    {f : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInBaseX f) :
    ∀ (idx : BosonIndex n m) (a : Fin m), f.coeff idx ≠ 0 → idx.2 (Fin.natAdd n a) = 0 :=
  (isFormalPowerSeriesInBaseX_iff.mp hf).2

end SmoothComplexHelpers

section MultivariableTaylor

/-- Coordinate partial derivative $\frac{\partial F}{\partial y^k}$ on $\mathbb{R}^n$. -/
noncomputable def coordDeriv {n : ℕ} (k : Fin n) (F : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun y ↦ fderiv ℝ F y (Pi.single k 1)

theorem coordDeriv_apply {n : ℕ} (k : Fin n) (F : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    coordDeriv k F y = fderiv ℝ F y (Pi.single k 1) := by rfl

theorem contDiffOn_coordDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (coordDeriv k F) U :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen hU (by simp))

theorem coordDeriv_congr {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hEq : ∀ z ∈ U, F₁ z = F₂ z) {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv k F₁ y = coordDeriv k F₂ y := by
  have hev : F₁ =ᶠ[𝓝 y] F₂ := Filter.eventually_of_mem (hU.mem_nhds hy) hEq
  rw [coordDeriv_apply, coordDeriv_apply, hev.fderiv_eq]

@[simp]
theorem coordDeriv_const {n : ℕ} (k : Fin n) (c : ℝ) (y : Fin n → ℝ) :
    coordDeriv k (fun _ ↦ c) y = 0 := by simp [coordDeriv]

theorem differentiableAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : ContDiffOn ℝ ∞ g U) {y : E} (hy : y ∈ U) :
    DifferentiableAt ℝ g y :=
  (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

theorem coordDeriv_add {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv k (F + G) y = coordDeriv k F y + coordDeriv k G y := by
  rw [coordDeriv_apply, fderiv_add (differentiableAt_of_contDiffOn hU hF hy)
    (differentiableAt_of_contDiffOn hU hG hy)]
  rfl

theorem coordDeriv_sub {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv k (F - G) y = coordDeriv k F y - coordDeriv k G y := by
  rw [coordDeriv_apply, fderiv_sub (differentiableAt_of_contDiffOn hU hF hy)
    (differentiableAt_of_contDiffOn hU hG hy)]
  rfl

theorem coordDeriv_smul {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n)
    (c : ℝ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv k (fun z ↦ c * F z) y = c * coordDeriv k F y := by
  change coordDeriv k (c • F) y = c * coordDeriv k F y
  rw [coordDeriv_apply, fderiv_const_smul (differentiableAt_of_contDiffOn hU hF hy)]
  simp [coordDeriv_apply]

theorem coordDeriv_sum {n : ℕ} {ι : Type*} (S : Finset ι) {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (k : Fin n) {F : ι → (Fin n → ℝ) → ℝ} (hF : ∀ i ∈ S, ContDiffOn ℝ ∞ (F i) U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv k (fun z ↦ ∑ i ∈ S, F i z) y = ∑ i ∈ S, coordDeriv k (F i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hEq : (fun z ↦ ∑ i ∈ insert a T, F i z) =
        F a + fun z ↦ ∑ i ∈ T, F i z := by
      funext z; simp [Finset.sum_insert ha]
    have hsum_cont : ContDiffOn ℝ ∞ (fun z ↦ ∑ i ∈ T, F i z) U :=
      ContDiffOn.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [hEq, coordDeriv_add hU k (hF a (Finset.mem_insert_self a T)) hsum_cont hy,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

theorem coordDeriv_mul {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv k (F * G) y = coordDeriv k F y * G y + F y * coordDeriv k G y := by
  have hd := ((differentiableAt_of_contDiffOn hU hF hy).hasFDerivAt.mul
    (differentiableAt_of_contDiffOn hU hG hy).hasFDerivAt).fderiv
  rw [coordDeriv_apply, hd]
  simp only [add_apply, smul_apply, smul_eq_mul, coordDeriv_apply]
  ring

/-- Clairaut symmetry $\partial_j \partial_k F = \partial_k \partial_j F$ on an open set $U$. -/
theorem coordDeriv_comm {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (j k : Fin n)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv j (coordDeriv k F) y = coordDeriv k (coordDeriv j F) y := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) y :=
    differentiableAt_of_contDiffOn hU (hF.fderiv_of_isOpen hU (by simp)) hy
  have hsecond : ∀ l q : Fin n,
      coordDeriv l (coordDeriv q F) y =
        fderiv ℝ (fderiv ℝ F) y (Pi.single l 1) (Pi.single q 1) := by
    intro l q
    let evalCLM : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single q (1 : ℝ))
    have hc : HasFDerivAt (coordDeriv q F) (evalCLM.comp (fderiv ℝ (fderiv ℝ F) y)) y :=
      evalCLM.hasFDerivAt.comp y hdf.hasFDerivAt
    rw [coordDeriv_apply, hc.fderiv]
    rfl
  rw [hsecond j k, hsecond k j]
  have hsymm : IsSymmSndFDerivAt ℝ F y :=
    (hF.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
  exact hsymm.eq (Pi.single j 1) (Pi.single k 1)

private theorem contDiffOn_iterate_coordDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (k : Fin n) (r : ℕ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ ((coordDeriv k)^[r] F) U := by
  induction r generalizing F with
  | zero => exact hF
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_coordDeriv hU k (ih hF)

private theorem iterate_coordDeriv_congr {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (k : Fin n) (r : ℕ) {F₁ F₂ : (Fin n → ℝ) → ℝ} (hEq : ∀ z ∈ U, F₁ z = F₂ z) :
    ∀ y ∈ U, (coordDeriv k)^[r] F₁ y = (coordDeriv k)^[r] F₂ y := by
  induction r with
  | zero => exact hEq
  | succ r ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact coordDeriv_congr hU k ih hy

private theorem coordDeriv_iterate_comm {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (j k : Fin n) (r : ℕ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ∀ y ∈ U, coordDeriv j ((coordDeriv k)^[r] F) y = (coordDeriv k)^[r] (coordDeriv j F) y := by
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [coordDeriv_comm hU j k (contDiffOn_iterate_coordDeriv hU k r hF) hy]
    exact coordDeriv_congr hU k ih hy

/-- Iterated coordinate partial derivative $\partial^\alpha F$ for a multi-index
$\alpha : \mathrm{Fin}\, n \to \mathbb{N}$. -/
noncomputable def multiDeriv {n : ℕ} (α : Fin n → ℕ) (F : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (List.finRange n).foldr (fun k acc ↦ (coordDeriv k)^[α k] acc) F

private theorem foldr_coordDeriv_zero {n : ℕ} (l : List (Fin n)) (F : (Fin n → ℝ) → ℝ) :
    l.foldr (fun k acc ↦ (coordDeriv k)^[(0 : Fin n → ℕ) k] acc) F = F := by
  induction l with
  | nil => rfl
  | cons k tl ih =>
    dsimp only [List.foldr_cons, Pi.zero_apply, Function.iterate_zero, id_eq]
    exact ih

@[simp]
theorem multiDeriv_zero {n : ℕ} (F : (Fin n → ℝ) → ℝ) :
    multiDeriv (0 : Fin n → ℕ) F = F :=
  foldr_coordDeriv_zero (List.finRange n) F

private theorem contDiffOn_foldr_coordDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (l : List (Fin n)) (α : Fin n → ℕ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (l.foldr (fun k acc ↦ (coordDeriv k)^[α k] acc) F) U := by
  induction l with
  | nil => exact hF
  | cons k tl ih => exact contDiffOn_iterate_coordDeriv hU k (α k) ih

theorem contDiffOn_multiDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (multiDeriv α F) U :=
  contDiffOn_foldr_coordDeriv hU (List.finRange n) α hF

private theorem foldr_coordDeriv_congr {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (l : List (Fin n)) (α : Fin n → ℕ) {F₁ F₂ : (Fin n → ℝ) → ℝ} (hEq : ∀ z ∈ U, F₁ z = F₂ z) :
    ∀ y ∈ U,
      l.foldr (fun k acc ↦ (coordDeriv k)^[α k] acc) F₁ y =
        l.foldr (fun k acc ↦ (coordDeriv k)^[α k] acc) F₂ y := by
  induction l with
  | nil => exact hEq
  | cons k tl ih => exact iterate_coordDeriv_congr hU k (α k) ih

theorem multiDeriv_congr {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hEq : ∀ z ∈ U, F₁ z = F₂ z) {y : Fin n → ℝ} (hy : y ∈ U) :
    multiDeriv α F₁ y = multiDeriv α F₂ y :=
  foldr_coordDeriv_congr hU (List.finRange n) α hEq y hy

private theorem coordDeriv_foldr_comm {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (j : Fin n) (l : List (Fin n)) (α : Fin n → ℕ) {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) :
    ∀ y ∈ U,
      coordDeriv j (l.foldr (fun k acc ↦ (coordDeriv k)^[α k] acc) F) y =
        l.foldr (fun k acc ↦ (coordDeriv k)^[α k] acc) (coordDeriv j F) y := by
  induction l with
  | nil => intro _ _; rfl
  | cons k tl ih =>
    intro y hy
    dsimp only [List.foldr_cons]
    rw [coordDeriv_iterate_comm hU j k (α k) (contDiffOn_foldr_coordDeriv hU tl α hF) y hy]
    exact iterate_coordDeriv_congr hU k (α k) ih y hy

theorem coordDeriv_multiDeriv_comm {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (j : Fin n) (α : Fin n → ℕ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv j (multiDeriv α F) y = multiDeriv α (coordDeriv j F) y :=
  coordDeriv_foldr_comm hU j (List.finRange n) α hF y hy

private theorem foldr_eq_of_forall_mem {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (tl : List (Fin n)) {α₁ α₂ : Fin n → ℕ} (hα : ∀ q ∈ tl, α₁ q = α₂ q)
    (F : (Fin n → ℝ) → ℝ) :
    ∀ z ∈ U,
      tl.foldr (fun q acc ↦ (coordDeriv q)^[α₁ q] acc) F z =
        tl.foldr (fun q acc ↦ (coordDeriv q)^[α₂ q] acc) F z := by
  induction tl with
  | nil => intro _ _; rfl
  | cons q tl' ih =>
    intro z hz
    dsimp only [List.foldr_cons]
    rw [hα q List.mem_cons_self]
    exact iterate_coordDeriv_congr hU q (α₂ q)
      (ih fun r hr ↦ hα r (List.mem_cons_of_mem q hr)) z hz

private theorem foldr_update_succ {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (l : List (Fin n)) (hl : l.Nodup) {j : Fin n} (hj : j ∈ l) (α : Fin n → ℕ)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ∀ y ∈ U,
      l.foldr (fun k acc ↦ (coordDeriv k)^[Function.update α j (α j + 1) k] acc) F y =
        coordDeriv j (l.foldr (fun k acc ↦ (coordDeriv k)^[α k] acc) F) y := by
  induction l with
  | nil => cases hj
  | cons k tl ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hj with hjk | hj_tl
    · subst hjk
      intro y hy
      dsimp only [List.foldr_cons]
      rw [Function.update_self, Function.iterate_succ_apply']
      have htl_eq : ∀ z ∈ U,
          tl.foldr (fun q acc ↦ (coordDeriv q)^[Function.update α j (α j + 1) q] acc) F z =
            tl.foldr (fun q acc ↦ (coordDeriv q)^[α q] acc) F z :=
        foldr_eq_of_forall_mem hU tl
          (fun q hq ↦ Function.update_of_ne (fun hqj : q = j ↦ hl.1 (hqj ▸ hq)) _ _) F
      exact coordDeriv_congr hU j (iterate_coordDeriv_congr hU j (α j) htl_eq) hy
    · intro y hy
      dsimp only [List.foldr_cons]
      have hkj : k ≠ j := fun h ↦ hl.1 (h ▸ hj_tl)
      rw [Function.update_of_ne hkj]
      have step1 := iterate_coordDeriv_congr hU k (α k) (ih hl.2 hj_tl) y hy
      rw [step1]
      exact (coordDeriv_iterate_comm hU j k (α k) (contDiffOn_foldr_coordDeriv hU tl α hF) y
        hy).symm

theorem multiDeriv_update_succ {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (j : Fin n)
    (α : Fin n → ℕ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) {y : Fin n → ℝ}
    (hy : y ∈ U) :
    multiDeriv (Function.update α j (α j + 1)) F y = coordDeriv j (multiDeriv α F) y :=
  foldr_update_succ hU (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j) α hF y hy

private theorem exists_pred_multiIndex {n N : ℕ} {α : Fin n → ℕ}
    (hN : (∑ k : Fin n, α k) = N + 1) :
    ∃ (j : Fin n) (α' : Fin n → ℕ),
      0 < α j ∧
      α' = Function.update α j (α j - 1) ∧
      Function.update α' j (α' j + 1) = α ∧
      α' j + 1 = α j ∧
      (∑ k : Fin n, α' k) = N := by
  obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hN.trans_ne (Nat.succ_ne_zero N))
  have hj_pos : 0 < α j := Nat.pos_of_ne_zero hne
  let α' := Function.update α j (α j - 1)
  refine ⟨j, α', hj_pos, rfl, ?_, ?_, ?_⟩
  · ext k
    by_cases hk : k = j
    · subst hk; simp [α']; omega
    · simp [α', hk]
  · simp [α']; omega
  · have h1 := (Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)).symm
    have h2 := (Finset.add_sum_erase Finset.univ α' (Finset.mem_univ j)).symm
    have her : (∑ k ∈ Finset.univ.erase j, α' k) = ∑ k ∈ Finset.univ.erase j, α k :=
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    have hj' : α' j = α j - 1 := Function.update_self j (α j - 1) α
    omega

private theorem multiDeriv_add_by_deg {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    ∀ (N : ℕ) (α : Fin n → ℕ), (∑ k : Fin n, α k) = N →
      ∀ y ∈ U, multiDeriv α (F + G) y = multiDeriv α F y + multiDeriv α G y
  | 0, α, hN, y, _ => by
    have hα0 : α = 0 := funext fun k ↦ Finset.sum_eq_zero_iff.mp hN k (Finset.mem_univ k)
    subst hα0; simp
  | N + 1, α, hN, y, hy => by
    obtain ⟨j, α', _, _, hα_eq, _, hsum'⟩ := exists_pred_multiIndex hN
    rw [← hα_eq, multiDeriv_update_succ hU j α' (F := F + G) (hF.add hG) hy,
      coordDeriv_congr hU j (multiDeriv_add_by_deg hU hF hG N α' hsum') hy]
    change coordDeriv j (multiDeriv α' F + multiDeriv α' G) y = _
    rw [coordDeriv_add hU j (contDiffOn_multiDeriv hU α' hF) (contDiffOn_multiDeriv hU α' hG) hy,
      ← multiDeriv_update_succ hU j α' hF hy, ← multiDeriv_update_succ hU j α' hG hy]

theorem multiDeriv_add {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    multiDeriv α (F + G) y = multiDeriv α F y + multiDeriv α G y :=
  multiDeriv_add_by_deg hU hF hG (∑ k, α k) α rfl y hy

private theorem multiDeriv_smul_by_deg {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (c : ℝ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ∀ (N : ℕ) (α : Fin n → ℕ), (∑ k : Fin n, α k) = N →
      ∀ y ∈ U, multiDeriv α (fun z ↦ c * F z) y = c * multiDeriv α F y
  | 0, α, hN, y, _ => by
    have hα0 : α = 0 := funext fun k ↦ Finset.sum_eq_zero_iff.mp hN k (Finset.mem_univ k)
    subst hα0; simp
  | N + 1, α, hN, y, hy => by
    obtain ⟨j, α', _, _, hα_eq, _, hsum'⟩ := exists_pred_multiIndex hN
    rw [← hα_eq, multiDeriv_update_succ hU j α' (F := fun z ↦ c * F z) (contDiffOn_const.mul hF) hy,
      coordDeriv_congr hU j (multiDeriv_smul_by_deg hU c hF N α' hsum') hy,
      coordDeriv_smul hU j c (contDiffOn_multiDeriv hU α' hF) hy,
      ← multiDeriv_update_succ hU j α' hF hy]

theorem multiDeriv_smul {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    (c : ℝ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) {y : Fin n → ℝ} (hy : y ∈ U) :
    multiDeriv α (fun z ↦ c * F z) y = c * multiDeriv α F y :=
  multiDeriv_smul_by_deg hU c hF (∑ k, α k) α rfl y hy

theorem multiDeriv_const_of_ne_zero {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {α : Fin n → ℕ} (hα : α ≠ 0) (c : ℝ) {y : Fin n → ℝ} (hy : y ∈ U) :
    multiDeriv α (fun _ ↦ c) y = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  let α' := Function.update α j (α j - 1)
  have hα_eq : Function.update α' j (α' j + 1) = α := by
    ext k; by_cases h : k = j
    · subst h; simp [α']; omega
    · simp [α', h]
  rw [← hα_eq, multiDeriv_update_succ hU j α' contDiffOn_const hy,
    coordDeriv_multiDeriv_comm hU j α' contDiffOn_const hy]
  have hz : coordDeriv j (fun _ : Fin n → ℝ ↦ c) = fun _ ↦ (0 : ℝ) * (0 : ℝ) := by
    funext z; simp
  rw [hz, multiDeriv_smul hU α' 0 contDiffOn_const hy, zero_mul]

/-- Normalized multivariable Taylor coefficient
$\frac{1}{\alpha_1! \cdots \alpha_n!} (\partial^\alpha F)(y)$. -/
noncomputable def taylorTerm {n : ℕ} (α : Fin n → ℕ) (F : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun y ↦ (∏ k : Fin n, ((α k).factorial : ℝ)⁻¹) * multiDeriv α F y

@[simp]
theorem taylorTerm_zero {n : ℕ} (F : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    taylorTerm (0 : Fin n → ℕ) F y = F y := by
  simp [taylorTerm]

theorem contDiffOn_taylorTerm {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (taylorTerm α F) U :=
  contDiffOn_const.mul (contDiffOn_multiDeriv hU α hF)

theorem taylorTerm_congr {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hEq : ∀ z ∈ U, F₁ z = F₂ z) {y : Fin n → ℝ} (hy : y ∈ U) :
    taylorTerm α F₁ y = taylorTerm α F₂ y := by
  simp only [taylorTerm, multiDeriv_congr hU α hEq hy]

theorem taylorTerm_const {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    (c : ℝ) {y : Fin n → ℝ} (hy : y ∈ U) :
    taylorTerm α (fun _ ↦ c) y = if α = 0 then c else 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · simp [hα, taylorTerm, multiDeriv_const_of_ne_zero hU hα c hy]

theorem taylorTerm_add {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    taylorTerm α (F + G) y = taylorTerm α F y + taylorTerm α G y := by
  simp only [taylorTerm, multiDeriv_add hU α hF hG hy, mul_add]

theorem taylorTerm_smul {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    (c : ℝ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) {y : Fin n → ℝ} (hy : y ∈ U) :
    taylorTerm α (fun z ↦ c * F z) y = c * taylorTerm α F y := by
  simp only [taylorTerm, multiDeriv_smul hU α c hF hy]
  ring

/-- Key shift identity $(\alpha_j + 1) \cdot \mathrm{taylorTerm}(\alpha + e_j, F)(y)
= \mathrm{taylorTerm}(\alpha, \partial_j F)(y)$. -/
theorem mul_taylorTerm_update_succ {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (j : Fin n) (α : Fin n → ℕ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    ((α j + 1 : ℕ) : ℝ) * taylorTerm (Function.update α j (α j + 1)) F y =
      taylorTerm α (coordDeriv j F) y := by
  simp only [taylorTerm]
  rw [multiDeriv_update_succ hU j α hF hy, coordDeriv_multiDeriv_comm hU j α hF hy, ← mul_assoc]
  congr 1
  have hp1 : (∏ k : Fin n, ((Function.update α j (α j + 1) k).factorial : ℝ)⁻¹) =
      (((α j + 1).factorial : ℝ)⁻¹) * ∏ k ∈ Finset.univ.erase j, ((α k).factorial : ℝ)⁻¹ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hp2 : (∏ k : Fin n, ((α k).factorial : ℝ)⁻¹) =
      (((α j).factorial : ℝ)⁻¹) * ∏ k ∈ Finset.univ.erase j, ((α k).factorial : ℝ)⁻¹ :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [hp1, hp2, ← mul_assoc]
  congr 1
  have hfac : ((α j + 1).factorial : ℝ) = ((α j + 1 : ℕ) : ℝ) * ((α j).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hpos1 : (((α j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [hfac, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos1, one_mul]

theorem coordDeriv_taylorTerm {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (j : Fin n) (α : Fin n → ℕ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    coordDeriv j (taylorTerm α F) y =
      ((α j + 1 : ℕ) : ℝ) * taylorTerm (Function.update α j (α j + 1)) F y := by
  rw [mul_taylorTerm_update_succ hU j α hF hy]
  unfold taylorTerm
  rw [coordDeriv_smul hU j _ (contDiffOn_multiDeriv hU α hF) hy,
    coordDeriv_multiDeriv_comm hU j α hF hy]

/-- Finite box $\{\gamma : \mathrm{Fin}\, n \to \mathbb{N} \mid \forall k, \gamma_k \le \alpha_k\}$.
-/
def multiIndexBox {n : ℕ} (α : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun k ↦ Finset.range (α k + 1)

@[simp]
theorem mem_multiIndexBox_iff {n : ℕ} {α γ : Fin n → ℕ} :
    γ ∈ multiIndexBox α ↔ ∀ k : Fin n, γ k ≤ α k := by
  simp only [multiIndexBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

@[simp]
theorem multiIndexBox_zero {n : ℕ} :
    multiIndexBox (0 : Fin n → ℕ) = {0} := by
  ext γ
  simp only [mem_multiIndexBox_iff, Pi.zero_apply, Nat.le_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ funext h, fun h k ↦ by rw [h]; rfl⟩

private theorem taylorTerm_mul_by_deg {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    ∀ (N : ℕ) (α : Fin n → ℕ), (∑ k : Fin n, α k) = N →
      ∀ y ∈ U,
        taylorTerm α (F * G) y =
          ∑ γ ∈ multiIndexBox α, taylorTerm γ F y * taylorTerm (α - γ) G y
  | 0, α, hN, y, _ => by
    have hα0 : α = 0 := funext fun k ↦ Finset.sum_eq_zero_iff.mp hN k (Finset.mem_univ k)
    subst hα0
    have h00 : (0 : Fin n → ℕ) - 0 = 0 := rfl
    simp [h00]
  | N + 1, α, hN, y, hy => by
    obtain ⟨j, α', hj_pos, hα'_def, hα_eq, hα'_j, hsum'⟩ := exists_pred_multiIndex hN
    have hlhs : ((α j : ℕ) : ℝ) * taylorTerm α (F * G) y =
        coordDeriv j (fun z ↦ ∑ γ' ∈ multiIndexBox α',
          taylorTerm γ' F z * taylorTerm (α' - γ') G z) y := by
      rw [← coordDeriv_congr hU j (taylorTerm_mul_by_deg hU hF hG N α' hsum') hy]
      have hc := coordDeriv_taylorTerm hU j α' (hF.mul hG) hy
      rw [hα_eq, hα'_j] at hc
      exact hc.symm
    have hrhs_deriv :
        coordDeriv j (fun z ↦ ∑ γ' ∈ multiIndexBox α',
          taylorTerm γ' F z * taylorTerm (α' - γ') G z) y =
        (∑ γ' ∈ multiIndexBox α',
          ((γ' j + 1 : ℕ) : ℝ) * taylorTerm (Function.update γ' j (γ' j + 1)) F y *
            taylorTerm (α' - γ') G y) +
        (∑ γ' ∈ multiIndexBox α',
          ((α' j - γ' j + 1 : ℕ) : ℝ) * taylorTerm γ' F y *
            taylorTerm (Function.update (α' - γ') j ((α' - γ') j + 1)) G y) := by
      rw [coordDeriv_sum (multiIndexBox α') hU j
        (fun γ' _ ↦ (contDiffOn_taylorTerm hU γ' hF).mul
          (contDiffOn_taylorTerm hU (α' - γ') hG)) hy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ' _ ↦ ?_
      change coordDeriv j (taylorTerm γ' F * taylorTerm (α' - γ') G) y = _
      rw [coordDeriv_mul hU j (contDiffOn_taylorTerm hU γ' hF)
        (contDiffOn_taylorTerm hU (α' - γ') hG) hy,
        coordDeriv_taylorTerm hU j γ' hF hy,
        coordDeriv_taylorTerm hU j (α' - γ') hG hy]
      simp only [Pi.sub_apply]
      ring
    have hsum1 :
        (∑ γ' ∈ multiIndexBox α',
          ((γ' j + 1 : ℕ) : ℝ) * taylorTerm (Function.update γ' j (γ' j + 1)) F y *
            taylorTerm (α' - γ') G y) =
        ∑ γ ∈ multiIndexBox α,
          (γ j : ℝ) * (taylorTerm γ F y * taylorTerm (α - γ) G y) := by
      let S₁ := (multiIndexBox α).filter fun γ ↦ 1 ≤ γ j
      trans ∑ γ ∈ S₁, (γ j : ℝ) * (taylorTerm γ F y * taylorTerm (α - γ) G y)
      · refine Finset.sum_nbij' (fun γ' ↦ Function.update γ' j (γ' j + 1))
          (fun γ ↦ Function.update γ j (γ j - 1)) ?_ ?_ ?_ ?_ ?_
        · intro γ' hγ'
          simp only [S₁, Finset.mem_filter, mem_multiIndexBox_iff] at hγ' ⊢
          refine ⟨fun k ↦ ?_, by simp⟩
          by_cases hk : k = j
          · subst hk; have := hγ' k; simp [hα'_def] at this ⊢; omega
          · rw [Function.update_of_ne hk]
            exact le_trans (hγ' k) (by simp [hα'_def, hk])
        · intro γ hγ
          simp only [S₁, Finset.mem_filter, mem_multiIndexBox_iff] at hγ ⊢
          intro k
          by_cases hk : k = j
          · subst hk; have := hγ.1 k; simp [hα'_def]; omega
          · rw [Function.update_of_ne hk, hα'_def, Function.update_of_ne hk]
            exact hγ.1 k
        · intro γ' _; ext k; by_cases hk : k = j <;> simp [hk]
        · intro γ hγ
          simp only [S₁, Finset.mem_filter] at hγ
          ext k
          by_cases hk : k = j
          · subst hk; simp; omega
          · simp [hk]
        · intro γ' hγ'
          simp only [mem_multiIndexBox_iff] at hγ'
          have hsub_eq : α' - γ' = α - Function.update γ' j (γ' j + 1) := by
            ext k
            by_cases hk : k = j
            · subst hk; have := hγ' k; simp [hα'_def] at this ⊢; omega
            · simp [hk, hα'_def]
          rw [hsub_eq, Function.update_self]
          push_cast
          ring
      · refine Finset.sum_subset (Finset.filter_subset _ _) fun γ hγ hnot ↦ ?_
        simp only [S₁, Finset.mem_filter, hγ, true_and, not_le, Nat.lt_one_iff] at hnot
        simp [hnot]
    have hsum2 :
        (∑ γ' ∈ multiIndexBox α',
          ((α' j - γ' j + 1 : ℕ) : ℝ) * taylorTerm γ' F y *
            taylorTerm (Function.update (α' - γ') j ((α' - γ') j + 1)) G y) =
        ∑ γ ∈ multiIndexBox α,
          ((α j - γ j : ℕ) : ℝ) * (taylorTerm γ F y * taylorTerm (α - γ) G y) := by
      have hsub_box : multiIndexBox α' ⊆ multiIndexBox α := fun γ' hγ' ↦ by
        simp only [mem_multiIndexBox_iff] at hγ' ⊢
        intro k
        by_cases hk : k = j
        · subst hk; have := hγ' k; simp [hα'_def] at this; omega
        · have hk_le := hγ' k
          rwa [hα'_def, Function.update_of_ne hk] at hk_le
      trans ∑ γ' ∈ multiIndexBox α',
          ((α j - γ' j : ℕ) : ℝ) * (taylorTerm γ' F y * taylorTerm (α - γ') G y)
      · refine Finset.sum_congr rfl fun γ' hγ' ↦ ?_
        simp only [mem_multiIndexBox_iff] at hγ'
        have hj_le : γ' j ≤ α' j := hγ' j
        have hupd : Function.update (α' - γ') j ((α' - γ') j + 1) = α - γ' := by
          ext k
          by_cases hk : k = j
          · subst hk; simp [hα'_def] at hj_le ⊢; omega
          · simp [hk, hα'_def]
        have hnum : α' j - γ' j + 1 = α j - γ' j := by simp [hα'_def] at hj_le ⊢; omega
        rw [hupd, hnum]
        ring
      · refine Finset.sum_subset hsub_box fun γ hγ hnot ↦ ?_
        simp only [mem_multiIndexBox_iff] at hγ hnot
        push Not at hnot
        obtain ⟨k, hk⟩ := hnot
        have hkj : k = j := by
          by_contra hne
          have := hγ k
          simp [hα'_def, hne] at hk
          omega
        subst hkj
        have h1 := hγ k
        simp only [hα'_def, Function.update_self] at hk
        have hγeq : γ k = α k := by omega
        simp [hγeq]
    rw [hrhs_deriv, hsum1, hsum2, ← Finset.sum_add_distrib] at hlhs
    have hcomb :
        (∑ γ ∈ multiIndexBox α,
          ((γ j : ℝ) * (taylorTerm γ F y * taylorTerm (α - γ) G y) +
            ((α j - γ j : ℕ) : ℝ) * (taylorTerm γ F y * taylorTerm (α - γ) G y))) =
        ((α j : ℕ) : ℝ) * ∑ γ ∈ multiIndexBox α, taylorTerm γ F y * taylorTerm (α - γ) G y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hj_le : γ j ≤ α j := mem_multiIndexBox_iff.mp hγ j
      have hnat : (γ j : ℝ) + ((α j - γ j : ℕ) : ℝ) = ((α j : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hj_le
      rw [← add_mul, hnat]
    rw [hcomb] at hlhs
    have hpos : ((α j : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos hlhs

/-- Multivariable normalized Leibniz rule:
$\mathrm{taylorTerm}(\alpha, F G)(y) = \sum_{\gamma \le \alpha}
  \mathrm{taylorTerm}(\gamma, F)(y) \, \mathrm{taylorTerm}(\alpha - \gamma, G)(y)$. -/
theorem taylorTerm_mul {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (α : Fin n → ℕ)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    taylorTerm α (F * G) y =
      ∑ γ ∈ multiIndexBox α, taylorTerm γ F y * taylorTerm (α - γ) G y :=
  taylorTerm_mul_by_deg hU hF hG (∑ k, α k) α rfl y hy

/-- Spatial partial derivative $\partial_{x^k} \Phi(t, x)$ along the second factor of
$\mathbb{R} \times \mathbb{R}^n$. -/
noncomputable def sndCoordDeriv {n : ℕ} (k : Fin n) (Φ : ℝ × (Fin n → ℝ) → ℝ) :
    ℝ × (Fin n → ℝ) → ℝ :=
  fun p ↦ fderiv ℝ Φ p (0, Pi.single k 1)

theorem contDiffOn_sndCoordDeriv {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n) {Φ : ℝ × (Fin n → ℝ) → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (sndCoordDeriv k Φ) (I ×ˢ U) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single k (1 : ℝ))).contDiff.comp_contDiffOn
    (hΦ.fderiv_of_isOpen (hI.prod hU) (by simp))

theorem sndCoordDeriv_eq_coordDeriv {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n) {Φ : ℝ × (Fin n → ℝ) → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ U)) {t : ℝ} (ht : t ∈ I) {z : Fin n → ℝ} (hz : z ∈ U) :
    sndCoordDeriv k Φ (t, z) = coordDeriv k (fun w ↦ Φ (t, w)) z := by
  have hdΦ : DifferentiableAt ℝ Φ (t, z) :=
    differentiableAt_of_contDiffOn (hI.prod hU) hΦ ⟨ht, hz⟩
  have hin : HasFDerivAt (fun w : Fin n → ℝ ↦ (t, w))
      ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ))) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hcomp : HasFDerivAt (fun w ↦ Φ (t, w))
      ((fderiv ℝ Φ (t, z)).comp
        ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ)))) z :=
    hdΦ.hasFDerivAt.comp z hin
  rw [coordDeriv_apply, hcomp.fderiv]
  rfl

private theorem contDiffOn_iterate_sndCoordDeriv {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n) (r : ℕ)
    {Φ : ℝ × (Fin n → ℝ) → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ U)) :
    ContDiffOn ℝ ∞ ((sndCoordDeriv k)^[r] Φ) (I ×ˢ U) := by
  induction r generalizing Φ with
  | zero => exact hΦ
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_sndCoordDeriv hI hU k (ih hΦ)

private theorem iterate_sndCoordDeriv_eq {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : Fin n) (r : ℕ)
    {Φ : ℝ × (Fin n → ℝ) → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ U)) {t : ℝ} (ht : t ∈ I) :
    ∀ z ∈ U, (sndCoordDeriv k)^[r] Φ (t, z) = (coordDeriv k)^[r] (fun w ↦ Φ (t, w)) z := by
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sndCoordDeriv_eq_coordDeriv hI hU k
        (contDiffOn_iterate_sndCoordDeriv hI hU k r hΦ) ht hz]
    exact coordDeriv_congr hU k ih hz

private theorem contDiffOn_sndFoldr {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (l : List (Fin n)) (α : Fin n → ℕ)
    {Φ : ℝ × (Fin n → ℝ) → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (l.foldr (fun k acc ↦ (sndCoordDeriv k)^[α k] acc) Φ) (I ×ˢ U) := by
  induction l with
  | nil => exact hΦ
  | cons k tl ih => exact contDiffOn_iterate_sndCoordDeriv hI hU k (α k) ih

private theorem sndFoldr_eq_foldr {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (l : List (Fin n)) (α : Fin n → ℕ)
    {Φ : ℝ × (Fin n → ℝ) → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ (I ×ˢ U)) {t : ℝ} (ht : t ∈ I) :
    ∀ z ∈ U,
      l.foldr (fun k acc ↦ (sndCoordDeriv k)^[α k] acc) Φ (t, z) =
        l.foldr (fun k acc ↦ (coordDeriv k)^[α k] acc) (fun w ↦ Φ (t, w)) z := by
  induction l with
  | nil => intro _ _; rfl
  | cons k tl ih =>
    intro z hz
    dsimp only [List.foldr_cons]
    rw [iterate_sndCoordDeriv_eq hI hU k (α k) (contDiffOn_sndFoldr hI hU tl α hΦ) ht z hz]
    exact iterate_coordDeriv_congr hU k (α k) ih z hz

theorem contDiffOn_taylorTerm_paramAlong {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U) (α : Fin n → ℕ)
    {φ : ℝ → (Fin n → ℝ) → ℝ} (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun t ↦ (taylorTerm α (φ t) (y t) : ℂ)) I := by
  have hreal : ContDiffOn ℝ ∞ (fun t ↦ taylorTerm α (φ t) (y t)) I := by
    refine contDiffOn_const.mul ?_
    have hcurve : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t, y t)) I := contDiffOn_id.prodMk hy_smooth
    have hmaps : Set.MapsTo (fun t : ℝ ↦ (t, y t)) I (I ×ˢ U) := fun t ht ↦ ⟨ht, hy_maps ht⟩
    have hcomp := (contDiffOn_sndFoldr hI hU (List.finRange n) α hφ).comp hcurve hmaps
    refine hcomp.congr fun t ht ↦ ?_
    exact (sndFoldr_eq_foldr hI hU (List.finRange n) α hφ ht (y t) (hy_maps ht)).symm
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hreal

theorem contDiffOn_taylorTerm_along {n : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (α : Fin n → ℕ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun t ↦ (taylorTerm α F (y t) : ℂ)) I :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_taylorTerm hU α hF).comp hy_smooth hy_maps)

/-- Multivariable chain rule along a smooth curve $y : \mathbb{R} \to (\mathrm{Fin}\, n \to
\mathbb{R})$: $\frac{d}{dt} G(y_t) = \sum_{k=1}^n \dot{y}_t^k (\partial_k G)(y_t)$. -/
theorem deriv_comp_saddle {n : ℕ} {I : Set ℝ} (hI : IsOpen I) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I)
    (hy_maps : Set.MapsTo y I U) {G : (Fin n → ℝ) → ℝ} (hG : ContDiffOn ℝ ∞ G U)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ ↦ G (y τ)) t =
      ∑ k : Fin n, deriv (fun τ ↦ y τ k) t * coordDeriv k G (y t) := by
  have hy_diff : DifferentiableAt ℝ y t := differentiableAt_of_contDiffOn hI hy_smooth ht
  have hG_diff : DifferentiableAt ℝ G (y t) :=
    differentiableAt_of_contDiffOn hU hG (hy_maps ht)
  have hchain : HasDerivAt (G ∘ y) (fderiv ℝ G (y t) (deriv y t)) t :=
    hG_diff.hasFDerivAt.comp_hasDerivAt t hy_diff.hasDerivAt
  have hcoord_deriv : ∀ k : Fin n, deriv (fun τ ↦ y τ k) t = deriv y t k := fun k ↦ by
    let projCLM : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
    exact (projCLM.hasFDerivAt.comp_hasDerivAt t hy_diff.hasDerivAt).deriv
  have hvec_decomp : deriv y t = ∑ k : Fin n, deriv y t k • Pi.single k (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  change deriv (G ∘ y) t = _
  rw [hchain.deriv, hvec_decomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, hcoord_deriv k, coordDeriv_apply]

theorem deriv_taylorTerm_comp_saddle {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U) (α : Fin n → ℕ)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ ↦ (taylorTerm α F (y τ) : ℂ)) t =
      ∑ k : Fin n,
        ((deriv (fun τ ↦ y τ k) t : ℝ) : ℂ) * (taylorTerm α (coordDeriv k F) (y t) : ℂ) := by
  have hreal_diff : DifferentiableAt ℝ (fun τ ↦ taylorTerm α F (y τ)) t :=
    differentiableAt_of_contDiffOn hI
      ((contDiffOn_taylorTerm hU α hF).comp hy_smooth hy_maps) ht
  have hc : HasDerivAt (fun τ ↦ (taylorTerm α F (y τ) : ℂ))
      (Complex.ofRealCLM (deriv (fun τ ↦ taylorTerm α F (y τ)) t)) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal_diff.hasDerivAt
  rw [hc.deriv, Complex.ofRealCLM_apply,
    deriv_comp_saddle hI hU hy_smooth hy_maps (contDiffOn_taylorTerm hU α hF) ht]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coordDeriv_taylorTerm hU k α hF (hy_maps ht),
    mul_taylorTerm_update_succ hU k α hF (hy_maps ht)]

end MultivariableTaylor

section FormalTaylorSeries

/-- Predicate selecting base bosonic monomial indices $(0, \beta)$ with $\beta_{n+a} = 0$ for all
$a \in \mathrm{Fin}\, m$. -/
def isBaseIndex {n m : ℕ} (idx : BosonIndex n m) : Prop :=
  idx.1 = 0 ∧ ∀ a : Fin m, idx.2 (Fin.natAdd n a) = 0

instance instDecidableIsBaseIndex {n m : ℕ} (idx : BosonIndex n m) :
    Decidable (isBaseIndex idx) :=
  inferInstanceAs (Decidable (idx.1 = 0 ∧ ∀ a : Fin m, idx.2 (Fin.natAdd n a) = 0))

/-- Projection of $\beta : \mathrm{Fin}(n + m) \to_0 \mathbb{N}$ onto the $n$ base coordinates. -/
def projBase {n m : ℕ} (β : Fin (n + m) →₀ ℕ) : Fin n → ℕ :=
  fun k ↦ β (Fin.castAdd m k)

/-- Zero-extended lift of $\alpha : \mathrm{Fin}\, n \to \mathbb{N}$ to
$\mathrm{Fin}(n + m) \to_0 \mathbb{N}$. -/
noncomputable def liftBase {n m : ℕ} (α : Fin n → ℕ) : Fin (n + m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.append α fun _ : Fin m ↦ 0)

@[simp]
theorem liftBase_castAdd {n m : ℕ} (α : Fin n → ℕ) (k : Fin n) :
    (liftBase α : Fin (n + m) →₀ ℕ) (Fin.castAdd m k) = α k := by
  simp [liftBase]

@[simp]
theorem liftBase_natAdd {n m : ℕ} (α : Fin n → ℕ) (a : Fin m) :
    (liftBase α : Fin (n + m) →₀ ℕ) (Fin.natAdd n a) = 0 := by
  simp [liftBase]

@[simp]
theorem projBase_liftBase {n m : ℕ} (α : Fin n → ℕ) :
    projBase (liftBase (m := m) α) = α := by
  ext k; simp [projBase]

theorem liftBase_projBase {n m : ℕ} {β : Fin (n + m) →₀ ℕ}
    (hβ : ∀ a : Fin m, β (Fin.natAdd n a) = 0) :
    liftBase (projBase β) = β := by
  ext j
  refine Fin.addCases (fun k ↦ ?_) (fun a ↦ ?_) j
  · simp [projBase]
  · simp [hβ a]

@[simp]
theorem isBaseIndex_zero_liftBase {n m : ℕ} (α : Fin n → ℕ) :
    isBaseIndex ((0, liftBase α) : BosonIndex n m) :=
  ⟨rfl, liftBase_natAdd α⟩

@[simp]
theorem liftBase_zero {n m : ℕ} :
    liftBase (0 : Fin n → ℕ) = (0 : Fin (n + m) →₀ ℕ) := by
  ext j
  refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j

theorem liftBase_add {n m : ℕ} (α₁ α₂ : Fin n → ℕ) :
    liftBase (m := m) (α₁ + α₂) = liftBase α₁ + liftBase α₂ := by
  ext j
  refine Fin.addCases (fun k ↦ by simp) (fun a ↦ by simp) j

@[simp]
theorem projBase_zero {n m : ℕ} :
    projBase (0 : Fin (n + m) →₀ ℕ) = 0 := by rfl

theorem projBase_add_single_castAdd {n m : ℕ} (β : Fin (n + m) →₀ ℕ) (k : Fin n) :
    projBase (β + Finsupp.single (Fin.castAdd m k) 1) =
      Function.update (projBase β) k (projBase β k + 1) := by
  ext i
  by_cases hik : i = k
  · subst hik; simp [projBase]
  · have hne : Fin.castAdd m i ≠ Fin.castAdd m k := fun h ↦ hik (Fin.castAdd_injective n m h)
    simp [projBase, hik, Finsupp.single_eq_of_ne hne]

/-- For $u \in A[[X^1, \dots, X^{n+m}]]$, $u_{(0, 0)} = \mathrm{algebraMap}\, A\, \dots\,
(\mathrm{constantCoeffBRST}\, u)$. -/
theorem coeff_zero_zero_eq_algebraMap_constantCoeffBRST {A : Type*} [CommRing A] {n m : ℕ}
    {u : FormalBRSTSeries A n m} (hu : IsFormalPowerSeriesInX u) :
    u.coeff (0, 0) = algebraMap A (GhostAlgebra A m) (constantCoeffBRST u) := by
  have hrem := sub_constantCoeffBRST_mem_filtrationSubmodule_one hu
  have hsub0 : (u - ofCoeff (constantCoeffBRST u)).coeff (0, 0) = 0 := by
    by_contra hne
    have hd := mem_filtrationSubmodule_iff.mp hrem (0, 0) hne
    simp [bosonDeg_eq_two_mul_add_length] at hd
  rw [sub_coeff, ofCoeff_def, monomial_coeff_self, sub_eq_zero] at hsub0
  exact hsub0

/-- Characterization of `constantCoeffBRST u` from `u.coeff (0, 0)` for
$u \in A[[X^1, \dots, X^{n+m}]]$. -/
theorem constantCoeffBRST_eq_of_coeff_zero_zero {A : Type*} [CommRing A] {n m : ℕ}
    {u : FormalBRSTSeries A n m} (hu : IsFormalPowerSeriesInX u) {c : A}
    (hc : u.coeff (0, 0) = algebraMap A (GhostAlgebra A m) c) :
    constantCoeffBRST u = c := by
  have halg : algebraMap A (GhostAlgebra A m) (constantCoeffBRST u) =
      algebraMap A (GhostAlgebra A m) c :=
    (coeff_zero_zero_eq_algebraMap_constantCoeffBRST hu).symm.trans hc
  have hempty : (ghostGenBasis A m).ExteriorAlgebra ∅ = 1 := by
    rw [(ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort]; simp
  have hrepr := congrArg (fun v ↦ ((ghostGenBasis A m).ExteriorAlgebra.repr v) ∅) halg
  simpa [Algebra.algebraMap_eq_smul_one, ← hempty, LinearEquiv.map_smul,
    Module.Basis.repr_self] using hrepr

/-- Formal Taylor series in $C^\infty(I, \mathbb{C})[[x^1, \dots, x^n]] \subseteq R$ of a
$t$-independent smooth function $F : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{R}$ along a
smooth moving point $y : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})$. -/
noncomputable def formalTaylorAlong {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (F : (Fin n → ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ F U) :
    FormalBRSTSeries (SmoothComplexOn I) n m where
  coeff idx :=
    if isBaseIndex idx then
      algebraMap (SmoothComplexOn I) (GhostAlgebra (SmoothComplexOn I) m)
        (mkSmoothOn I (fun t ↦ (taylorTerm (projBase idx.2) F (y t) : ℂ))
          (contDiffOn_taylorTerm_along hU hy_smooth hy_maps (projBase idx.2) hF))
    else 0
  finite_deg d :=
    (finite_bosonIndex_le d 0).subset fun idx ⟨hne, hd⟩ ↦ by
      have hb : isBaseIndex idx := by
        by_contra hnb; exact hne (ite_eq_right_iff.mpr (fun h ↦ False.elim (hnb h)))
      exact ⟨by rw [hb.1], hd⟩

theorem formalTaylorAlong_coeff {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (F : (Fin n → ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ F U) (idx : BosonIndex n m) :
    (formalTaylorAlong (m := m) hU hy_smooth hy_maps F hF).coeff idx =
      if isBaseIndex idx then
        algebraMap (SmoothComplexOn I) (GhostAlgebra (SmoothComplexOn I) m)
          (mkSmoothOn I (fun t ↦ (taylorTerm (projBase idx.2) F (y t) : ℂ))
            (contDiffOn_taylorTerm_along hU hy_smooth hy_maps (projBase idx.2) hF))
      else 0 := by rfl

/-- Formal Taylor series in $C^\infty(I, \mathbb{C})[[x^1, \dots, x^n]] \subseteq R$ of a smooth
$t$-dependent family $\phi : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{R}$ along
$(t, y_t) \in I \times U$. -/
noncomputable def formalTaylorParamAlong {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (φ : ℝ → (Fin n → ℝ) → ℝ) (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) (I ×ˢ U)) :
    FormalBRSTSeries (SmoothComplexOn I) n m where
  coeff idx :=
    if isBaseIndex idx then
      algebraMap (SmoothComplexOn I) (GhostAlgebra (SmoothComplexOn I) m)
        (mkSmoothOn I (fun t ↦ (taylorTerm (projBase idx.2) (φ t) (y t) : ℂ))
          (contDiffOn_taylorTerm_paramAlong hI hU hy_smooth hy_maps (projBase idx.2) hφ))
    else 0
  finite_deg d :=
    (finite_bosonIndex_le d 0).subset fun idx ⟨hne, hd⟩ ↦ by
      have hb : isBaseIndex idx := by
        by_contra hnb; exact hne (ite_eq_right_iff.mpr (fun h ↦ False.elim (hnb h)))
      exact ⟨by rw [hb.1], hd⟩

theorem formalTaylorParamAlong_coeff {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (φ : ℝ → (Fin n → ℝ) → ℝ) (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) (I ×ˢ U))
    (idx : BosonIndex n m) :
    (formalTaylorParamAlong (m := m) hI hU hy_smooth hy_maps φ hφ).coeff idx =
      if isBaseIndex idx then
        algebraMap (SmoothComplexOn I) (GhostAlgebra (SmoothComplexOn I) m)
          (mkSmoothOn I (fun t ↦ (taylorTerm (projBase idx.2) (φ t) (y t) : ℂ))
            (contDiffOn_taylorTerm_paramAlong hI hU hy_smooth hy_maps (projBase idx.2) hφ))
      else 0 := by rfl

theorem isFormalPowerSeriesInBaseX_formalTaylorAlong {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I)
    (hy_maps : Set.MapsTo y I U) (F : (Fin n → ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ F U) :
    IsFormalPowerSeriesInBaseX (formalTaylorAlong (m := m) hU hy_smooth hy_maps F hF) := by
  rw [isFormalPowerSeriesInBaseX_iff, isFormalPowerSeriesInX_iff, isPureBosonic_iff]
  refine ⟨⟨fun idx ↦ ?_, fun idx h1 ↦ ?_⟩, fun idx a hne ↦ ?_⟩
  · rw [formalTaylorAlong_coeff]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, map_zero _⟩
  · rw [formalTaylorAlong_coeff]
    exact ite_eq_right_iff.mpr fun hb ↦ False.elim (h1 hb.1)
  · rw [formalTaylorAlong_coeff] at hne
    have hb : isBaseIndex idx := by
      by_contra hnb; exact hne (ite_eq_right_iff.mpr fun h ↦ False.elim (hnb h))
    exact hb.2 a

theorem isFormalPowerSeriesInBaseX_formalTaylorParamAlong {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (φ : ℝ → (Fin n → ℝ) → ℝ) (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) (I ×ˢ U)) :
    IsFormalPowerSeriesInBaseX (formalTaylorParamAlong (m := m) hI hU hy_smooth hy_maps φ hφ) := by
  rw [isFormalPowerSeriesInBaseX_iff, isFormalPowerSeriesInX_iff, isPureBosonic_iff]
  refine ⟨⟨fun idx ↦ ?_, fun idx h1 ↦ ?_⟩, fun idx a hne ↦ ?_⟩
  · rw [formalTaylorParamAlong_coeff]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, map_zero _⟩
  · rw [formalTaylorParamAlong_coeff]
    exact ite_eq_right_iff.mpr fun hb ↦ False.elim (h1 hb.1)
  · rw [formalTaylorParamAlong_coeff] at hne
    have hb : isBaseIndex idx := by
      by_contra hnb; exact hne (ite_eq_right_iff.mpr fun h ↦ False.elim (hnb h))
    exact hb.2 a

theorem formalTaylorAlong_congr {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hF₁ : ContDiffOn ℝ ∞ F₁ U) (hF₂ : ContDiffOn ℝ ∞ F₂ U)
    (hEq : ∀ z ∈ U, F₁ z = F₂ z) :
    formalTaylorAlong (m := m) hU hy_smooth hy_maps F₁ hF₁ =
      formalTaylorAlong (m := m) hU hy_smooth hy_maps F₂ hF₂ := by
  ext idx
  rw [formalTaylorAlong_coeff, formalTaylorAlong_coeff]
  split_ifs with hb
  · congr 1
    apply smoothComplexOn_ext; intro t
    simp [taylorTerm_congr hU (projBase idx.2) hEq (hy_maps t.2)]
  · rfl

theorem formalTaylorAlong_const {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (c : ℝ) :
    formalTaylorAlong (m := m) hU hy_smooth hy_maps (fun _ ↦ c) contDiffOn_const =
      ofCoeff (algebraMap ℂ (SmoothComplexOn I) (c : ℂ)) := by
  ext idx
  rw [formalTaylorAlong_coeff]
  by_cases h0 : idx = (0, 0)
  · subst h0
    have hb : isBaseIndex ((0, 0) : BosonIndex n m) := ⟨rfl, fun _ ↦ rfl⟩
    simp only [hb, ↓reduceIte, ofCoeff_def, monomial_coeff_self]
    congr 1
    apply smoothComplexOn_ext; intro t
    simp
  · rw [ofCoeff_coeff_of_ne h0]
    split_ifs with hb
    · have hproj_ne : projBase idx.2 ≠ 0 := by
        intro hp0
        have h2 : idx.2 = 0 := by
          rw [← liftBase_projBase hb.2, hp0, liftBase_zero]
        exact h0 (Prod.ext hb.1 h2)
      have hsm : mkSmoothOn I (fun t ↦ (taylorTerm (projBase idx.2) (fun _ ↦ c) (y t) : ℂ))
          (contDiffOn_taylorTerm_along hU hy_smooth hy_maps (projBase idx.2) contDiffOn_const) =
          0 := by
        apply smoothComplexOn_ext; intro t
        simp [taylorTerm_const hU (projBase idx.2) c (hy_maps t.2), hproj_ne]
      rw [hsm, map_zero]
    · rfl

@[simp]
theorem formalTaylorAlong_zero {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U) :
    formalTaylorAlong (m := m) hU hy_smooth hy_maps (fun _ ↦ 0) contDiffOn_const = 0 := by
  rw [formalTaylorAlong_const]
  simp [← algebraMap_eq_ofCoeff]

theorem formalTaylorAlong_add {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    formalTaylorAlong (m := m) hU hy_smooth hy_maps (F + G) (hF.add hG) =
      formalTaylorAlong hU hy_smooth hy_maps F hF +
        formalTaylorAlong hU hy_smooth hy_maps G hG := by
  ext idx
  rw [add_coeff, formalTaylorAlong_coeff, formalTaylorAlong_coeff, formalTaylorAlong_coeff]
  split_ifs with hb
  · rw [← RingHom.map_add]
    congr 1
    apply smoothComplexOn_ext; intro t
    simp [taylorTerm_add hU (projBase idx.2) hF hG (hy_maps t.2)]
  · simp

theorem formalTaylorAlong_sub {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    formalTaylorAlong (m := m) hU hy_smooth hy_maps (F - G) (hF.sub hG) =
      formalTaylorAlong hU hy_smooth hy_maps F hF -
        formalTaylorAlong hU hy_smooth hy_maps G hG := by
  ext idx
  rw [sub_coeff, formalTaylorAlong_coeff, formalTaylorAlong_coeff, formalTaylorAlong_coeff]
  split_ifs with hb
  · rw [← RingHom.map_sub]
    congr 1
    apply smoothComplexOn_ext; intro t
    have hsub_fn : F - G = F + fun z ↦ (-1 : ℝ) * G z := by
      funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
    simp only [map_sub, smoothEval_mkSmoothOn, hsub_fn,
      taylorTerm_add hU (projBase idx.2) hF (contDiffOn_const.mul hG) (hy_maps t.2),
      taylorTerm_smul hU (projBase idx.2) (-1) hG (hy_maps t.2)]
    push_cast; ring
  · simp

theorem formalTaylorAlong_smul {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (c : ℝ) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    formalTaylorAlong (m := m) hU hy_smooth hy_maps (fun z ↦ c * F z) (contDiffOn_const.mul hF) =
      (algebraMap ℂ (SmoothComplexOn I) (c : ℂ)) •
        formalTaylorAlong hU hy_smooth hy_maps F hF := by
  ext idx
  rw [smul_coeff, formalTaylorAlong_coeff, formalTaylorAlong_coeff]
  split_ifs with hb
  · rw [Algebra.smul_def, ← RingHom.map_mul]
    congr 1
    apply smoothComplexOn_ext; intro t
    simp [taylorTerm_smul hU (projBase idx.2) c hF (hy_maps t.2)]
  · simp

theorem formalTaylorAlong_sum {n m : ℕ} {ι : Type*} (S : Finset ι) {I : Set ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {F : ι → (Fin n → ℝ) → ℝ} (hF : ∀ i, ContDiffOn ℝ ∞ (F i) U) :
    formalTaylorAlong (m := m) hU hy_smooth hy_maps (fun z ↦ ∑ i ∈ S, F i z)
        (ContDiffOn.sum fun i _ ↦ hF i) =
      ∑ i ∈ S, formalTaylorAlong hU hy_smooth hy_maps (F i) (hF i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [formalTaylorAlong_zero]
  | insert a T ha ih =>
    have hEq : ∀ z ∈ U, (∑ i ∈ insert a T, F i z) = (F a + fun w ↦ ∑ i ∈ T, F i w) z := by
      intro z _; simp [Finset.sum_insert ha]
    have h1 := formalTaylorAlong_congr (m := m) hU hy_smooth hy_maps
      (ContDiffOn.sum fun i _ ↦ hF i)
      ((hF a).add (ContDiffOn.sum fun i _ ↦ hF i)) hEq
    rw [h1]
    change formalTaylorAlong hU hy_smooth hy_maps (F a + fun w ↦ ∑ i ∈ T, F i w) _ = _
    rw [formalTaylorAlong_add hU hy_smooth hy_maps (hF a) (ContDiffOn.sum fun i _ ↦ hF i), ih,
      Finset.sum_insert ha]

/-- `formalTaylorAlong` is a ring homomorphism with respect to pointwise multiplication on $U$. -/
theorem formalTaylorAlong_mul {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {F G : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    formalTaylorAlong (m := m) hU hy_smooth hy_maps (F * G) (hF.mul hG) =
      formalTaylorAlong hU hy_smooth hy_maps F hF *
        formalTaylorAlong hU hy_smooth hy_maps G hG := by
  classical
  let f_ser := formalTaylorAlong (m := m) hU hy_smooth hy_maps F hF
  let g_ser := formalTaylorAlong (m := m) hU hy_smooth hy_maps G hG
  have hf_base := isFormalPowerSeriesInBaseX_formalTaylorAlong (m := m) hU hy_smooth hy_maps F hF
  have hg_base := isFormalPowerSeriesInBaseX_formalTaylorAlong (m := m) hU hy_smooth hy_maps G hG
  ext idx
  by_cases hb : isBaseIndex idx
  · let α := projBase idx.2
    have hidx_eq : idx = (0, liftBase α) := Prod.ext hb.1 (liftBase_projBase hb.2).symm
    let df := max (bosonDeg idx) (bosonDeg idx - minDeg g_ser)
    let dg := max (bosonDeg idx) (bosonDeg idx - minDeg f_ser)
    rw [mul_coeff_eq_sum_of_bounds f_ser g_ser idx (df := df) (dg := dg)
      (le_max_right _ _) (le_max_right _ _)]
    have hcoeff_lhs :
        (formalTaylorAlong (m := m) hU hy_smooth hy_maps (F * G) (hF.mul hG)).coeff idx =
          ∑ γ ∈ multiIndexBox α,
            f_ser.coeff (0, liftBase γ) * g_ser.coeff (0, liftBase (α - γ)) := by
      rw [formalTaylorAlong_coeff]
      simp only [hb, ↓reduceIte]
      have hterm_eq : ∀ γ : Fin n → ℕ,
          f_ser.coeff (0, liftBase γ) * g_ser.coeff (0, liftBase (α - γ)) =
            algebraMap (SmoothComplexOn I) (GhostAlgebra (SmoothComplexOn I) m)
              (mkSmoothOn I (fun t ↦ (taylorTerm γ F (y t) : ℂ))
                (contDiffOn_taylorTerm_along hU hy_smooth hy_maps γ hF) *
              mkSmoothOn I (fun t ↦ (taylorTerm (α - γ) G (y t) : ℂ))
                (contDiffOn_taylorTerm_along hU hy_smooth hy_maps (α - γ) hG)) := fun γ ↦ by
        dsimp only [f_ser, g_ser]
        rw [formalTaylorAlong_coeff, formalTaylorAlong_coeff]
        simp only [isBaseIndex_zero_liftBase, ↓reduceIte, ← RingHom.map_mul]
        congr 1
        apply smoothComplexOn_ext; intro t
        simp
      rw [Finset.sum_congr rfl fun γ _ ↦ hterm_eq γ, ← map_sum]
      congr 1
      apply smoothComplexOn_ext; intro t
      rw [map_sum]
      simp only [smoothEval_mkSmoothOn, map_mul]
      change (taylorTerm α (F * G) (y t.1) : ℂ) = _
      rw [taylorTerm_mul hU α hF hG (hy_maps t.2)]
      push_cast; rfl
    rw [hcoeff_lhs]
    let pairMap : (Fin n → ℕ) → BosonIndex n m × BosonIndex n m :=
      fun γ ↦ ((0, liftBase γ), (0, liftBase (α - γ)))
    let active : Finset (Fin n → ℕ) := (multiIndexBox α).filter fun γ ↦
      f_ser.coeff (0, liftBase γ) ≠ 0 ∧ g_ser.coeff (0, liftBase (α - γ)) ≠ 0
    have hrest :
        (∑ γ ∈ multiIndexBox α,
          f_ser.coeff (0, liftBase γ) * g_ser.coeff (0, liftBase (α - γ))) =
        ∑ γ ∈ active, f_ser.coeff (0, liftBase γ) * g_ser.coeff (0, liftBase (α - γ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun γ hγ hnot ↦ ?_
      simp only [active, Finset.mem_filter, hγ, true_and, not_and_or, not_not] at hnot
      rcases hnot with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [hrest]
    let targetFin : Finset (BosonIndex n m × BosonIndex n m) :=
      ((f_ser.finite_deg df).toFinset ×ˢ (g_ser.finite_deg dg).toFinset).filter
        fun p ↦ p.1 + p.2 = idx
    let targetActive : Finset (BosonIndex n m × BosonIndex n m) :=
      targetFin.filter fun p ↦ f_ser.coeff p.1 ≠ 0 ∧ g_ser.coeff p.2 ≠ 0
    have hrest2 :
        (∑ p ∈ targetFin, f_ser.coeff p.1 * g_ser.coeff p.2) =
        ∑ p ∈ targetActive, f_ser.coeff p.1 * g_ser.coeff p.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      simp only [targetActive, Finset.mem_filter, hp, true_and, not_and_or, not_not] at hnot
      rcases hnot with h1 | h2
      · simp [h1]
      · simp [h2]
    change _ = ∑ p ∈ targetFin, f_ser.coeff p.1 * g_ser.coeff p.2
    rw [hrest2]
    have hactive_decomp : ∀ p ∈ targetActive,
        p.1 = (0, liftBase (projBase p.1.2)) ∧ p.2 = (0, liftBase (α - projBase p.1.2)) ∧
          ∀ k : Fin n, projBase p.1.2 k ≤ α k := by
      intro p hp
      simp only [targetActive, targetFin, Finset.mem_filter] at hp
      have hp1_0 : p.1.1 = 0 := by
        by_contra hne0; exact hp.2.1 (hf_base.inX.coeff_eq_zero_of_fst_ne p.1 hne0)
      have hp2_0 : p.2.1 = 0 := by
        by_contra hne0; exact hp.2.2 (hg_base.inX.coeff_eq_zero_of_fst_ne p.2 hne0)
      have hp1_lam : ∀ a, p.1.2 (Fin.natAdd n a) = 0 := fun a ↦
        hf_base.natAdd_eq_zero p.1 a hp.2.1
      have hp2_lam : ∀ a, p.2.2 (Fin.natAdd n a) = 0 := fun a ↦
        hg_base.natAdd_eq_zero p.2 a hp.2.2
      have hsum_coord : ∀ k : Fin n, projBase p.1.2 k + projBase p.2.2 k = α k := fun k ↦ by
        have hk := congrArg (fun q : BosonIndex n m ↦ q.2 (Fin.castAdd m k)) hp.1.2
        simpa [Prod.snd_add, projBase, α] using hk
      have hp2_proj : projBase p.2.2 = α - projBase p.1.2 :=
        funext fun k ↦ by dsimp only [Pi.sub_apply]; have := hsum_coord k; omega
      refine ⟨Prod.ext hp1_0 (liftBase_projBase hp1_lam).symm, ?_,
        fun k ↦ by have := hsum_coord k; omega⟩
      rw [← hp2_proj]
      exact Prod.ext hp2_0 (liftBase_projBase hp2_lam).symm
    refine Finset.sum_nbij' pairMap (fun p ↦ projBase p.1.2) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro γ hγ
      simp only [active, Finset.mem_filter, mem_multiIndexBox_iff] at hγ
      have hadd_α : γ + (α - γ) = α := funext fun k ↦ Nat.add_sub_of_le (hγ.1 k)
      have hpair_sum : (pairMap γ).1 + (pairMap γ).2 = idx := by
        rw [hidx_eq]
        exact Prod.ext (by simp [pairMap]) (by simp [pairMap, ← liftBase_add, hadd_α])
      have hd1 : 0 ≤ bosonDeg ((0, liftBase γ) : BosonIndex n m) :=
        bosonDeg_nonneg_of_h_nonneg le_rfl
      have hd2 : 0 ≤ bosonDeg ((0, liftBase (α - γ)) : BosonIndex n m) :=
        bosonDeg_nonneg_of_h_nonneg le_rfl
      have hd_sum : bosonDeg ((0, liftBase γ) : BosonIndex n m) +
          bosonDeg ((0, liftBase (α - γ)) : BosonIndex n m) = bosonDeg idx := by
        rw [← bosonDeg_add]; exact congrArg bosonDeg hpair_sum
      simp only [targetActive, targetFin, Finset.mem_filter, Finset.mem_product,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq, pairMap]
      exact ⟨⟨⟨⟨hγ.2.1, le_trans (by omega) (le_max_left _ _)⟩,
        ⟨hγ.2.2, le_trans (by omega) (le_max_left _ _)⟩⟩, hpair_sum⟩, hγ.2⟩
    · intro p hp
      obtain ⟨hp1_eq, hp2_eq, hle⟩ := hactive_decomp p hp
      simp only [targetActive, Finset.mem_filter] at hp
      simp only [active, Finset.mem_filter, mem_multiIndexBox_iff]
      exact ⟨hle, by rw [← hp1_eq]; exact hp.2.1, by rw [← hp2_eq]; exact hp.2.2⟩
    · intro γ _; simp [pairMap]
    · intro p hp
      obtain ⟨hp1_eq, hp2_eq, _⟩ := hactive_decomp p hp
      exact Prod.ext hp1_eq.symm hp2_eq.symm
  · rw [formalTaylorAlong_coeff, mul_coeff]
    simp only [hb, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    by_cases hp1 : f_ser.coeff p.1 = 0
    · rw [hp1, zero_mul]
    · by_cases hp2 : g_ser.coeff p.2 = 0
      · rw [hp2, mul_zero]
      · exfalso
        apply hb
        have h1 : p.1.1 = 0 := by
          by_contra h; exact hp1 (hf_base.inX.coeff_eq_zero_of_fst_ne p.1 h)
        have h2 : p.2.1 = 0 := by
          by_contra h; exact hp2 (hg_base.inX.coeff_eq_zero_of_fst_ne p.2 h)
        refine ⟨by rw [← hp.2, Prod.fst_add, h1, h2, add_zero], fun a ↦ ?_⟩
        rw [← hp.2, Prod.snd_add, Finsupp.add_apply,
          hf_base.natAdd_eq_zero p.1 a hp1, hg_base.natAdd_eq_zero p.2 a hp2, add_zero]

private theorem isBaseIndex_add_single_castAdd {n m : ℕ} (idx : BosonIndex n m) (k : Fin n) :
    isBaseIndex (idx.1, idx.2 + Finsupp.single (Fin.castAdd m k) 1) ↔ isBaseIndex idx := by
  refine ⟨fun h ↦ ⟨h.1, fun a ↦ ?_⟩, fun h ↦ ⟨h.1, fun a ↦ ?_⟩⟩
  · have ha := h.2 a
    have hne : Fin.natAdd n a ≠ Fin.castAdd m k := by
      intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
    simpa [Finsupp.single_eq_of_ne hne] using ha
  · have hne : Fin.natAdd n a ≠ Fin.castAdd m k := by
      intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
    simp [h.2 a, Finsupp.single_eq_of_ne hne]

/-- `partialX (Fin.castAdd m k)` intertwines `formalTaylorAlong` with `coordDeriv k`. -/
theorem partialX_formalTaylorAlong_base {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I)
    (hy_maps : Set.MapsTo y I U) (k : Fin n) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    partialX (Fin.castAdd m k) (formalTaylorAlong (m := m) hU hy_smooth hy_maps F hF) =
      formalTaylorAlong hU hy_smooth hy_maps (coordDeriv k F) (contDiffOn_coordDeriv hU k hF) := by
  ext idx
  rw [partialX_coeff, formalTaylorAlong_coeff, formalTaylorAlong_coeff]
  have hb_iff := isBaseIndex_add_single_castAdd idx k
  by_cases hb : isBaseIndex idx
  · have hb' : isBaseIndex (idx.1, idx.2 + Finsupp.single (Fin.castAdd m k) 1) := hb_iff.mpr hb
    simp only [hb', hb, ↓reduceIte]
    rw [Algebra.smul_def, ← RingHom.map_mul]
    congr 1
    apply smoothComplexOn_ext; intro t
    simp only [map_mul, map_natCast, smoothEval_mkSmoothOn, projBase_add_single_castAdd]
    have hm := mul_taylorTerm_update_succ hU k (projBase idx.2) hF (hy_maps t.2)
    exact_mod_cast hm
  · have hb' : ¬ isBaseIndex (idx.1, idx.2 + Finsupp.single (Fin.castAdd m k) 1) := mt hb_iff.mp hb
    simp only [hb', hb, ↓reduceIte, smul_zero]

theorem partialX_formalTaylorParamAlong_base {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U) (k : Fin n)
    {φ : ℝ → (Fin n → ℝ) → ℝ} (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) (I ×ˢ U)) :
    partialX (Fin.castAdd m k)
        (formalTaylorParamAlong (m := m) hI hU hy_smooth hy_maps φ hφ) =
      formalTaylorParamAlong hI hU hy_smooth hy_maps (fun t ↦ coordDeriv k (φ t))
        ((contDiffOn_sndCoordDeriv hI hU k hφ).congr fun _ hp ↦
          (sndCoordDeriv_eq_coordDeriv hI hU k hφ
            (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp).2).symm) := by
  ext idx
  rw [partialX_coeff, formalTaylorParamAlong_coeff, formalTaylorParamAlong_coeff]
  have hb_iff := isBaseIndex_add_single_castAdd idx k
  by_cases hb : isBaseIndex idx
  · have hb' : isBaseIndex (idx.1, idx.2 + Finsupp.single (Fin.castAdd m k) 1) := hb_iff.mpr hb
    simp only [hb', hb, ↓reduceIte]
    rw [Algebra.smul_def, ← RingHom.map_mul]
    congr 1
    apply smoothComplexOn_ext; intro t
    simp only [map_mul, map_natCast, smoothEval_mkSmoothOn, projBase_add_single_castAdd]
    have hφt : ContDiffOn ℝ ∞ (φ t.1) U :=
      hφ.comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz ↦ ⟨t.2, hz⟩
    have hm := mul_taylorTerm_update_succ hU k (projBase idx.2) hφt (hy_maps t.2)
    exact_mod_cast hm
  · have hb' : ¬ isBaseIndex (idx.1, idx.2 + Finsupp.single (Fin.castAdd m k) 1) := mt hb_iff.mp hb
    simp only [hb', hb, ↓reduceIte, smul_zero]

theorem partialX_of_isFormalPowerSeriesInBaseX_natAdd {A : Type*} [CommRing A] {n m : ℕ}
    {f : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInBaseX f) (a : Fin m) :
    partialX (Fin.natAdd n a) f = 0 := by
  ext idx
  rw [partialX_coeff, zero_coeff]
  have h0 : f.coeff (idx.1, idx.2 + Finsupp.single (Fin.natAdd n a) 1) = 0 := by
    by_contra hne
    have ha := hf.natAdd_eq_zero (idx.1, idx.2 + Finsupp.single (Fin.natAdd n a) 1) a hne
    simp at ha
  rw [h0, smul_zero]

theorem contDiffOn_ofReal_comp_along {n : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)}
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun t ↦ (F (y t) : ℂ)) I :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (hF.comp hy_smooth hy_maps)).congr fun _ _ ↦ rfl

theorem contDiffOn_ofReal_comp_paramAlong {n : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)}
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {φ : ℝ → (Fin n → ℝ) → ℝ} (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun t ↦ (φ t (y t) : ℂ)) I :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hφ.comp (contDiffOn_id.prodMk hy_smooth) fun _ ht ↦ ⟨ht, hy_maps ht⟩)).congr fun _ _ ↦ rfl

theorem constantCoeffBRST_formalTaylorAlong {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I)
    (hy_maps : Set.MapsTo y I U) (F : (Fin n → ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ F U) :
    constantCoeffBRST (formalTaylorAlong (m := m) hU hy_smooth hy_maps F hF) =
      mkSmoothOn I (fun t ↦ (F (y t) : ℂ)) (contDiffOn_ofReal_comp_along hy_smooth hy_maps hF) := by
  refine constantCoeffBRST_eq_of_coeff_zero_zero
    (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps F hF).inX ?_
  have hb0 : isBaseIndex ((0, 0) : BosonIndex n m) := ⟨rfl, fun _ ↦ rfl⟩
  rw [formalTaylorAlong_coeff]
  simp only [hb0, ↓reduceIte]
  congr 1
  apply smoothComplexOn_ext; intro t
  simp

theorem constantCoeffBRST_formalTaylorParamAlong {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    (φ : ℝ → (Fin n → ℝ) → ℝ) (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) (I ×ˢ U)) :
    constantCoeffBRST (formalTaylorParamAlong (m := m) hI hU hy_smooth hy_maps φ hφ) =
      mkSmoothOn I (fun t ↦ (φ t (y t) : ℂ))
        (contDiffOn_ofReal_comp_paramAlong hy_smooth hy_maps hφ) := by
  refine constantCoeffBRST_eq_of_coeff_zero_zero
    (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth hy_maps φ hφ).inX ?_
  have hb0 : isBaseIndex ((0, 0) : BosonIndex n m) := ⟨rfl, fun _ ↦ rfl⟩
  rw [formalTaylorParamAlong_coeff]
  simp only [hb0, ↓reduceIte]
  congr 1
  apply smoothComplexOn_ext; intro t
  simp

private theorem contDiffOn_coord_saddle {n : ℕ} {I : Set ℝ} {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (k : Fin n) :
    ContDiffOn ℝ ∞ (fun t ↦ (y t k : ℂ)) I := by
  let projCLM : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (projCLM.contDiff.comp_contDiffOn hy_smooth)).congr fun _ _ ↦ rfl

/-- Smooth velocity component $\partial_t \tilde{y}_t^k \in C^\infty(I, \mathbb{C})$ of a smooth
saddle curve $\tilde{y} : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})$. -/
noncomputable def saddleVelocityCoeff {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (k : Fin n) : SmoothComplexOn I :=
  smoothDeriv hI (mkSmoothOn I (fun t ↦ (y t k : ℂ)) (contDiffOn_coord_saddle hy_smooth k))

theorem saddleVelocityCoeff_apply {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (k : Fin n) (t : I) :
    smoothEval t (saddleVelocityCoeff hI hy_smooth k) = ((deriv (fun τ ↦ y τ k) t.1 : ℝ) : ℂ) := by
  rw [smoothEval_apply]
  unfold saddleVelocityCoeff
  rw [smoothDeriv_mkSmoothOn]
  let projCLM : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  have hyk_diff : DifferentiableAt ℝ (fun τ ↦ y τ k) t.1 :=
    differentiableAt_of_contDiffOn hI
      ((projCLM.contDiff.comp_contDiffOn hy_smooth).congr fun _ _ ↦ rfl) t.2
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t.1 hyk_diff.hasDerivAt).deriv

/-- Scalar formal series $W^k = \partial_t \tilde{y}_t^k \in C^\infty(I, \mathbb{C}) \subseteq
C^\infty(I, \mathbb{C})[[x^1, \dots, x^n]]$. -/
noncomputable def saddleVelocitySeries {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (k : Fin n) :
    FormalBRSTSeries (SmoothComplexOn I) n m :=
  ofCoeff (saddleVelocityCoeff hI hy_smooth k)

theorem isFormalPowerSeriesInBaseX_saddleVelocitySeries {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (k : Fin n) :
    IsFormalPowerSeriesInBaseX (saddleVelocitySeries (m := m) hI hy_smooth k) := by
  rw [isFormalPowerSeriesInBaseX_iff, isFormalPowerSeriesInX_iff]
  refine ⟨⟨isPureBosonic_ofCoeff _, fun idx h1 ↦ ?_⟩, fun idx a hne ↦ ?_⟩
  · exact ofCoeff_coeff_of_ne (fun h0 ↦ h1 (congrArg Prod.fst h0)) _
  · have h0 : idx = (0, 0) := by
      by_contra hne0; exact hne (ofCoeff_coeff_of_ne hne0 _)
    subst h0; rfl

@[simp]
theorem partialX_saddleVelocitySeries {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (j : Fin (n + m)) (k : Fin n) :
    partialX j (saddleVelocitySeries (m := m) hI hy_smooth k) = 0 :=
  partialX_ofCoeff j _

/-- **Moving-saddle formal chain rule** (`.tex:1166-1170`):
$\frac{\partial}{\partial t} (\mathrm{Taylor}_{\tilde{y}_t} F) =
  \sum_{k=1}^n (\partial_t \tilde{y}_t^k) \frac{\partial}{\partial x^k}
    (\mathrm{Taylor}_{\tilde{y}_t} F)$. -/
theorem seriesDeriv_formalTaylorAlong {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    seriesDeriv (smoothDeriv hI) (formalTaylorAlong (m := m) hU hy_smooth hy_maps F hF) =
      ∑ k : Fin n,
        saddleVelocitySeries hI hy_smooth k *
          partialX (Fin.castAdd m k) (formalTaylorAlong hU hy_smooth hy_maps F hF) := by
  ext idx
  rw [seriesDeriv_coeff, sum_coeff]
  have hrhs_smul :
      (∑ k : Fin n,
        (saddleVelocitySeries hI hy_smooth k *
          partialX (Fin.castAdd m k) (formalTaylorAlong hU hy_smooth hy_maps F hF)).coeff idx) =
      ∑ k : Fin n,
        ((saddleVelocityCoeff hI hy_smooth k) •
          formalTaylorAlong (m := m) hU hy_smooth hy_maps (coordDeriv k F)
            (contDiffOn_coordDeriv hU k hF)).coeff idx := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialX_formalTaylorAlong_base]
    unfold saddleVelocitySeries
    rw [← algebraMap_eq_ofCoeff, ← Algebra.smul_def]
  rw [hrhs_smul, formalTaylorAlong_coeff]
  by_cases hb : isBaseIndex idx
  · simp only [hb, ↓reduceIte, ghostDeriv_algebraMap]
    have hrhs_alg :
        (∑ k : Fin n,
          ((saddleVelocityCoeff hI hy_smooth k) •
            formalTaylorAlong (m := m) hU hy_smooth hy_maps (coordDeriv k F)
              (contDiffOn_coordDeriv hU k hF)).coeff idx) =
        algebraMap (SmoothComplexOn I) (GhostAlgebra (SmoothComplexOn I) m)
          (∑ k : Fin n,
            saddleVelocityCoeff hI hy_smooth k *
              mkSmoothOn I (fun t ↦ (taylorTerm (projBase idx.2) (coordDeriv k F) (y t) : ℂ))
                (contDiffOn_taylorTerm_along hU hy_smooth hy_maps _
                  (contDiffOn_coordDeriv hU k hF))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_coeff, formalTaylorAlong_coeff]
      simp only [hb, ↓reduceIte, Algebra.smul_def, ← RingHom.map_mul]
    rw [hrhs_alg]
    congr 1
    apply smoothComplexOn_ext; intro t
    rw [map_sum, smoothEval_apply, smoothDeriv_mkSmoothOn,
      deriv_taylorTerm_comp_saddle hI hU hy_smooth hy_maps (projBase idx.2) hF t.2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [saddleVelocityCoeff_apply]
  · simp only [hb, ↓reduceIte, map_zero]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_coeff, formalTaylorAlong_coeff]
    simp only [hb, ↓reduceIte, smul_zero]

end FormalTaylorSeries

end Papers.arxiv_2609_05872
