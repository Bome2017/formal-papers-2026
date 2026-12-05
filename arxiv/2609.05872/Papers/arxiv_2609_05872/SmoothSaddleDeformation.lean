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

public import Papers.arxiv_2609_05872.FormalTaylorJet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Smooth Gauge-Fixing Deformations at Fixed and Moving Saddle Points

Formalizes Section 5.2 (Theorems 5.11 and 5.12) of Jiuhe Liu,
"An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* Smooth $(n + m) \times (n + m)$ Hessian--constraint block matrix `saddleBlockMatrix` ($B(t)$) and
  $m \times m$ Faddeev--Popov matrix `saddleFPMatrix` ($P(t)$) along a smooth curve of critical
  points $\tilde{y} : I \to U$, together with their symmetry and invertibility;
* Verification of the Example 3.9 and Theorem 5.1 hypotheses
  (`saddle_boson_mem_filtrationSubmodule_three`, `saddle_ghost_mem_filtrationSubmodule_one`) from
  $\phi_t(\tilde{y}_t) = 0$ and $df(\tilde{y}_t) = 0$;
* **Theorem 5.12** (`isUnit_moving_saddle_denominator`, `gauge_fixing_independence_moving_saddle`):
  gauge-fixing independence of the ratio
  $\frac{\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g \rangle_{B, P}}
        {\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g_0 \rangle_{B, P}}$ along a moving saddle
  $\tilde{y} : I \to U$;
* **Theorem 5.11** (`isUnit_fixed_saddle_denominator`, `gauge_fixing_independence_fixed_saddle`,
  `deformation theorem 1`): stationary saddle specialization $\tilde{y}_t \equiv 0 \in U$.

## Main declarations

* `seriesDeriv_mul_inv_eq_zero_of_proportional`: ratio derivative vanishing from common scalar
  logarithmic derivative in `LaurentPowerSeries A`.
* `mem_filtrationSubmodule_three_of_deriv_zero`: derivative criterion for membership in $F_3$.
* `saddleRealBlockMatrix`, `saddleBlockMatrix`, `saddleRealFPMatrix`, `saddleFPMatrix`: real and
  $C^\infty(I, \mathbb{C})$-valued matrices $B(t)$ and $P(t)$ along $\tilde{y}_t$.
* `isUnit_moving_saddle_denominator`, `gauge_fixing_independence_moving_saddle`: Theorem 5.12.
* `isUnit_fixed_saddle_denominator`, `gauge_fixing_independence_fixed_saddle`: Theorem 5.11.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Section 5.2, Theorem 5.11 (`deformation theorem 1`, lines 1047--1109) and Theorem 5.12
  (lines 1115--1179) of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators ContDiff Matrix Topology
open FormalBRSTSeries

section SaddleDeformationTheorems

/-- Cancellation of common scalar proportionality factors in the derivative of a ratio
$Z / Z_0$ in `LaurentPowerSeries A`. -/
theorem seriesDeriv_mul_inv_eq_zero_of_proportional {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (dt : Derivation R A A) {Z Z₀ : LaurentPowerSeries A} (hZ₀ : IsUnit Z₀)
    {C : A} (hZ : seriesDeriv dt Z = ofCoeff C * Z)
    (hZ₀_deriv : seriesDeriv dt Z₀ = ofCoeff C * Z₀) :
    seriesDeriv dt (Z * (↑hZ₀.unit⁻¹ : LaurentPowerSeries A)) = 0 := by
  let u₀ : (LaurentPowerSeries A)ˣ := hZ₀.unit
  let invZ₀ : LaurentPowerSeries A := ↑u₀⁻¹
  change seriesDeriv dt (Z * invZ₀) = 0
  have hu_mul : Z₀ * invZ₀ = 1 := hZ₀.mul_val_inv
  have h1 : seriesDeriv dt (Z₀ * invZ₀) = 0 := by rw [hu_mul, seriesDeriv_one]
  rw [seriesDeriv_mul, hZ₀_deriv] at h1
  have hd_inv : seriesDeriv dt invZ₀ = -(ofCoeff C * invZ₀) := by
    calc seriesDeriv dt invZ₀
        = (invZ₀ * Z₀) * seriesDeriv dt invZ₀ := by
            rw [mul_comm invZ₀ Z₀, hu_mul, one_mul]
      _ = invZ₀ * (ofCoeff C * Z₀ * invZ₀ + Z₀ * seriesDeriv dt invZ₀) -
            ofCoeff C * (Z₀ * invZ₀) * invZ₀ := by ring
      _ = invZ₀ * 0 - ofCoeff C * 1 * invZ₀ := by rw [h1, hu_mul]
      _ = -(ofCoeff C * invZ₀) := by ring
  rw [seriesDeriv_mul, hZ, hd_inv]
  ring

private theorem partialX_quadForm_first {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (r : Fin (n + m)) :
    partialX r
      (halfSeries * ∑ i : Fin (n + m), ∑ j : Fin (n + m),
        (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j) =
      ∑ j : Fin (n + m), ofCoeff (B r j) * varX j := by
  rw [partialX_mul, halfSeries_def, partialX_ofCoeff, zero_mul, zero_add, ← halfSeries_def,
    map_sum]
  have hinner :
      (∑ i : Fin (n + m),
        partialX r (∑ j : Fin (n + m),
          (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j)) =
      (∑ j : Fin (n + m), ofCoeff (B r j) * varX j) +
        (∑ i : Fin (n + m), ofCoeff (B i r) * varX i) := by
    trans ∑ i : Fin (n + m),
        ((if i = r then ∑ j : Fin (n + m), (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX j
          else 0) + ofCoeff (B i r) * varX i)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      trans (∑ j : Fin (n + m),
          if i = r then (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX j else 0) +
        (∑ j : Fin (n + m),
          if j = r then (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i else 0)
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [partialX_mul, partialX_mul, partialX_ofCoeff, zero_mul, zero_add,
          partialX_varX, partialX_varX]
        split_ifs <;> simp
      · congr 1
        · by_cases hir : i = r <;> simp [hir]
        · simp
    · rw [Finset.sum_add_distrib]
      congr 1
      simp
  rw [hinner]
  have hsymm_sum :
      (∑ i : Fin (n + m), (ofCoeff (B i r) : FormalBRSTSeries A n m) * varX i) =
      ∑ j : Fin (n + m), ofCoeff (B r j) * varX j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hB.apply j r]
  rw [hsymm_sum, ← two_smul ℕ (∑ j : Fin (n + m), (ofCoeff (B r j) : FormalBRSTSeries A n m) *
    varX j), ← Nat.cast_smul_eq_nsmul A 2, Algebra.smul_def, ← mul_assoc, algebraMap_eq_ofCoeff,
    halfSeries_def, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul, Nat.cast_two,
    halfCoeff_mul_two, map_one, one_mul]

private theorem partialX_quadForm_second {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (r s : Fin (n + m)) :
    partialX s (partialX r
      (halfSeries * ∑ i : Fin (n + m), ∑ j : Fin (n + m),
        (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j)) =
      ofCoeff (B r s) := by
  rw [partialX_quadForm_first hB r, map_sum]
  trans ∑ j : Fin (n + m),
      if j = s then (ofCoeff (B r j) : FormalBRSTSeries A n m) else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialX_mul, partialX_ofCoeff, zero_mul, zero_add, partialX_varX]
    split_ifs <;> simp
  · simp

private theorem deg_one_finsupp_eq_single {d : ℕ} {β : Fin d →₀ ℕ}
    (hdeg : (∑ l : Fin d, β l) = 1) :
    ∃ r : Fin d, β = Finsupp.single r 1 := by
  obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hdeg.trans_ne one_ne_zero)
  refine ⟨r, ?_⟩
  have hsplit := (Finset.add_sum_erase Finset.univ (fun l ↦ β l) (Finset.mem_univ r)).symm
  rw [hdeg] at hsplit
  have hr_pos : 1 ≤ β r := Nat.pos_of_ne_zero hr_ne
  have hr_eq : β r = 1 := by omega
  have her_zero : (∑ l ∈ Finset.univ.erase r, β l) = 0 := by omega
  ext l
  by_cases hlr : l = r
  · subst hlr; simp [hr_eq]
  · rw [Finsupp.single_eq_of_ne hlr]
    exact Finset.sum_eq_zero_iff.mp her_zero l (Finset.mem_erase.mpr ⟨hlr, Finset.mem_univ l⟩)

/-- Derivative test for membership in `filtrationSubmodule 3` for a power series in
$A[[X^1, \dots, X^{n+m}]]$ over a $\mathbb{C}$-algebra $A$. -/
theorem mem_filtrationSubmodule_three_of_deriv_zero {A : Type*} [CommRing A] [Algebra ℂ A]
    {n m : ℕ} {Q : FormalBRSTSeries A n m} (hQ : IsFormalPowerSeriesInX Q)
    (h0 : Q.coeff (0, 0) = 0)
    (h1 : ∀ r : Fin (n + m), (partialX r Q).coeff (0, 0) = 0)
    (h2 : ∀ r s : Fin (n + m), (partialX s (partialX r Q)).coeff (0, 0) = 0) :
    Q ∈ filtrationSubmodule 3 := by
  rw [mem_filtrationSubmodule_iff]
  intro idx hne
  have hfst : idx.1 = 0 := by
    by_contra h10; exact hne (hQ.coeff_eq_zero_of_fst_ne idx h10)
  rcases idx with ⟨α_h, β⟩
  dsimp only at hfst
  subst hfst
  have hdeg_eq : bosonDeg ((0, β) : BosonIndex n m) = ((∑ l : Fin (n + m), β l : ℕ) : ℤ) := by
    simp only [bosonDeg_def, mul_zero, zero_add]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    push_cast; rfl
  rw [hdeg_eq]
  by_contra hlt
  push Not at hlt
  have hle2 : (∑ l : Fin (n + m), β l) ≤ 2 := by omega
  interval_cases hsum : ∑ l : Fin (n + m), β l
  · have hβ0 : β = 0 := Finsupp.ext fun l ↦
      Finset.sum_eq_zero_iff.mp hsum l (Finset.mem_univ l)
    subst hβ0
    exact hne h0
  · obtain ⟨r, rfl⟩ := deg_one_finsupp_eq_single hsum
    have hp := h1 r
    rw [partialX_coeff] at hp
    exact hne (by simpa using hp)
  · obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (by decide))
    have hr_pos : 1 ≤ β r := Nat.pos_of_ne_zero hr_ne
    let β' : Fin (n + m) →₀ ℕ := β - Finsupp.single r 1
    have hβ_decomp : β = β' + Finsupp.single r 1 := by
      ext l
      by_cases hlr : l = r
      · subst hlr; simp [β']; omega
      · have hrl : r ≠ l := Ne.symm hlr
        simp [β', hrl]
    have hsum' : (∑ l : Fin (n + m), β' l) = 1 := by
      have h1_sum : (∑ l : Fin (n + m), β l) =
          (∑ l : Fin (n + m), β' l) + ∑ l : Fin (n + m), (Finsupp.single r 1 : Fin _ →₀ ℕ) l := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ congrArg (· l) hβ_decomp
      have hsingle_sum : (∑ l : Fin (n + m), (Finsupp.single r 1 : Fin _ →₀ ℕ) l) = 1 := by
        simp [Finsupp.single_apply]
      omega
    obtain ⟨s, hs⟩ := deg_one_finsupp_eq_single hsum'
    have hp := h2 r s
    rw [partialX_coeff, partialX_coeff] at hp
    simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_one, one_smul] at hp
    rw [hβ_decomp, hs] at hne
    by_cases hsr : s = r
    · subst hsr
      simp only [Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at hp
      have h2eq : (1 + 1 : A) = 2 := by norm_num
      rw [h2eq] at hp
      have hmul := congrArg ((halfCoeff A) • ·) hp
      rw [smul_zero, smul_smul, halfCoeff_mul_two, one_smul] at hmul
      exact hne hmul
    · simp only [Finsupp.single_apply, hsr, ↓reduceIte, zero_add, Nat.cast_one, one_smul] at hp
      exact hne hp

private theorem isFormalPowerSeriesInX_add {A : Type*} [CommRing A] {n m : ℕ}
    {f g : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInX f)
    (hg : IsFormalPowerSeriesInX g) :
    IsFormalPowerSeriesInX (f + g) := by
  rw [isFormalPowerSeriesInX_iff]
  exact ⟨isPureBosonic_add hf.isPureBosonic hg.isPureBosonic,
    fun idx h1 ↦ by
      rw [add_coeff, hf.coeff_eq_zero_of_fst_ne idx h1,
        hg.coeff_eq_zero_of_fst_ne idx h1, add_zero]⟩

private theorem isFormalPowerSeriesInX_neg {A : Type*} [CommRing A] {n m : ℕ}
    {f : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInX f) :
    IsFormalPowerSeriesInX (-f) := by
  rw [isFormalPowerSeriesInX_iff]
  exact ⟨isPureBosonic_iff.mpr fun idx ↦ by
      obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hf.isPureBosonic idx
      exact ⟨-c, by rw [neg_coeff, ← hc, map_neg]⟩,
    fun idx h1 ↦ by rw [neg_coeff, hf.coeff_eq_zero_of_fst_ne idx h1, neg_zero]⟩

private theorem isFormalPowerSeriesInX_sub {A : Type*} [CommRing A] {n m : ℕ}
    {f g : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInX f)
    (hg : IsFormalPowerSeriesInX g) :
    IsFormalPowerSeriesInX (f - g) := by
  rw [sub_eq_add_neg]; exact isFormalPowerSeriesInX_add hf (isFormalPowerSeriesInX_neg hg)

private theorem isFormalPowerSeriesInX_ofCoeff {A : Type*} [CommRing A] {n m : ℕ} (a : A) :
    IsFormalPowerSeriesInX (ofCoeff a : FormalBRSTSeries A n m) :=
  isFormalPowerSeriesInX_iff.mpr
    ⟨isPureBosonic_ofCoeff a,
      fun _ h1 ↦ ofCoeff_coeff_of_ne (fun h0 ↦ h1 (congrArg Prod.fst h0)) a⟩

private theorem isFormalPowerSeriesInX_varX {A : Type*} [CommRing A] {n m : ℕ}
    (j : Fin (n + m)) :
    IsFormalPowerSeriesInX (varX j : FormalBRSTSeries A n m) :=
  isFormalPowerSeriesInX_iff.mpr
    ⟨isPureBosonic_varX j, fun _ h1 ↦ by
      rw [varX_def]; exact monomial_coeff_of_ne (fun h0 ↦ h1 (congrArg Prod.fst h0)) 1⟩

private theorem isFormalPowerSeriesInX_mul {A : Type*} [CommRing A] {n m : ℕ}
    {f g : FormalBRSTSeries A n m} (hf : IsFormalPowerSeriesInX f)
    (hg : IsFormalPowerSeriesInX g) :
    IsFormalPowerSeriesInX (f * g) := by
  rw [isFormalPowerSeriesInX_iff]
  refine ⟨isPureBosonic_mul hf.isPureBosonic hg.isPureBosonic, fun idx h1 ↦ ?_⟩
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter] at hp
  by_cases hp1 : p.1.1 = 0
  · have hp2 : p.2.1 ≠ 0 := fun h2 ↦ h1 (by rw [← hp.2, Prod.fst_add, hp1, h2, add_zero])
    rw [hg.coeff_eq_zero_of_fst_ne p.2 hp2, mul_zero]
  · rw [hf.coeff_eq_zero_of_fst_ne p.1 hp1, zero_mul]

private theorem isFormalPowerSeriesInX_sum {A : Type*} [CommRing A] {n m : ℕ} {ι : Type*}
    (S : Finset ι) (F : ι → FormalBRSTSeries A n m)
    (hF : ∀ i ∈ S, IsFormalPowerSeriesInX (F i)) :
    IsFormalPowerSeriesInX (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hz : (0 : FormalBRSTSeries A n m) = ofCoeff 0 := by
      rw [← algebraMap_eq_ofCoeff, map_zero]
    rw [Finset.sum_empty, hz]; exact isFormalPowerSeriesInX_ofCoeff 0
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact isFormalPowerSeriesInX_add (hF a (Finset.mem_insert_self a T))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Real $(n + m) \times (n + m)$ Hessian--constraint block matrix
$\begin{pmatrix} \partial_i \partial_j f(\tilde{y}_t) & \partial_i \phi_t^a(\tilde{y}_t) \\
\partial_j \phi_t^b(\tilde{y}_t) & 0 \end{pmatrix}$ at parameter $t \in \mathbb{R}$. -/
noncomputable def saddleRealBlockMatrix {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (φ : ℝ → Fin m → (Fin n → ℝ) → ℝ) (y : ℝ → (Fin n → ℝ)) (t : ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  fun r s ↦
    Fin.addCases
      (fun i ↦ Fin.addCases
        (fun j ↦ coordDeriv i (coordDeriv j f) (y t))
        (fun a ↦ coordDeriv i (φ t a) (y t)) s)
      (fun b ↦ Fin.addCases
        (fun j ↦ coordDeriv j (φ t b) (y t))
        (fun _ ↦ 0) s) r

/-- Real $m \times m$ Faddeev--Popov matrix $P_a^b(t) = \sum_{k=1}^n D_a^k(\tilde{y}_t)
\partial_k \phi_t^b(\tilde{y}_t)$ at parameter $t \in \mathbb{R}$. -/
noncomputable def saddleRealFPMatrix {n m : ℕ} (D : Fin m → Fin n → (Fin n → ℝ) → ℝ)
    (φ : ℝ → Fin m → (Fin n → ℝ) → ℝ) (y : ℝ → (Fin n → ℝ)) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun a b ↦ ∑ k : Fin n, D a k (y t) * coordDeriv k (φ t b) (y t)

private theorem contDiffOn_coordDeriv_paramAlong {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U) (k : Fin n)
    {ψ : ℝ → (Fin n → ℝ) → ℝ} (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun t ↦ (coordDeriv k (ψ t) (y t) : ℂ)) I := by
  have h1 := contDiffOn_taylorTerm_paramAlong hI hU hy_smooth hy_maps
    (Function.update (0 : Fin n → ℕ) k 1) hψ
  refine h1.congr fun t ht ↦ ?_
  have hψt : ContDiffOn ℝ ∞ (ψ t) U :=
    hψ.comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz ↦ ⟨ht, hz⟩
  have hm := mul_taylorTerm_update_succ hU k 0 hψt (hy_maps ht)
  simp only [Pi.zero_apply, zero_add, Nat.cast_one, one_mul, taylorTerm_zero] at hm
  exact_mod_cast hm.symm

/-- Smooth $(n + m) \times (n + m)$ Hessian--constraint block matrix $B \in M_{n+m}(C^\infty(I,
\mathbb{C}))$ along $\tilde{y} : I \to U$. -/
noncomputable def saddleBlockMatrix {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ a, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t a z) (I ×ˢ U)) :
    Matrix (Fin (n + m)) (Fin (n + m)) (SmoothComplexOn I) :=
  fun r s ↦
    Fin.addCases
      (fun i ↦ Fin.addCases
        (fun j ↦ mkSmoothOn I (fun t ↦ (coordDeriv i (coordDeriv j f) (y t) : ℂ))
          (contDiffOn_ofReal_comp_along hy_smooth hy_maps
            (contDiffOn_coordDeriv hU i (contDiffOn_coordDeriv hU j hf_smooth))))
        (fun a ↦ mkSmoothOn I (fun t ↦ (coordDeriv i (φ t a) (y t) : ℂ))
          (contDiffOn_coordDeriv_paramAlong hI hU hy_smooth hy_maps i (hφ_smooth a))) s)
      (fun b ↦ Fin.addCases
        (fun j ↦ mkSmoothOn I (fun t ↦ (coordDeriv j (φ t b) (y t) : ℂ))
          (contDiffOn_coordDeriv_paramAlong hI hU hy_smooth hy_maps j (hφ_smooth b)))
        (fun _ ↦ 0) s) r

/-- Smooth $m \times m$ Faddeev--Popov matrix $P \in M_m(C^\infty(I, \mathbb{C}))$ along
$\tilde{y} : I \to U$. -/
noncomputable def saddleFPMatrix {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {D : Fin m → Fin n → (Fin n → ℝ) → ℝ} (hD_smooth : ∀ a k, ContDiffOn ℝ ∞ (D a k) U)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ b, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t b z) (I ×ˢ U)) :
    Matrix (Fin m) (Fin m) (SmoothComplexOn I) :=
  fun a b ↦
    ∑ k : Fin n,
      mkSmoothOn I (fun t ↦ (D a k (y t) : ℂ))
        (contDiffOn_ofReal_comp_along hy_smooth hy_maps (hD_smooth a k)) *
      mkSmoothOn I (fun t ↦ (coordDeriv k (φ t b) (y t) : ℂ))
        (contDiffOn_coordDeriv_paramAlong hI hU hy_smooth hy_maps k (hφ_smooth b))

/-- Critical-value function $A_0(t) = f(\tilde{y}_t) \in C^\infty(I, \mathbb{C})$. -/
noncomputable def saddleCriticalValue {n : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)}
    {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U) : SmoothComplexOn I :=
  mkSmoothOn I (fun t ↦ (f (y t) : ℂ))
    (contDiffOn_ofReal_comp_along hy_smooth hy_maps hf_smooth)

/-- Lifted formal vector fields $D_a$ on $X^1, \dots, X^{n+m}$ obtained from the Taylor series of
$D_a^k$ along $\tilde{y}_t$ on $x^1, \dots, x^n$ and $0$ along $\lambda_1, \dots, \lambda_m$. -/
noncomputable def saddleVectorFieldSeries {n m : ℕ} {I : Set ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)} (hy_smooth : ContDiffOn ℝ ∞ y I)
    (hy_maps : Set.MapsTo y I U) {D : Fin m → Fin n → (Fin n → ℝ) → ℝ}
    (hD_smooth : ∀ a k, ContDiffOn ℝ ∞ (D a k) U) :
    Fin m → Fin (n + m) → FormalBRSTSeries (SmoothComplexOn I) n m :=
  fun a r ↦
    Fin.addCases
      (fun k ↦ formalTaylorAlong (m := m) hU hy_smooth hy_maps (D a k) (hD_smooth a k))
      (fun _ ↦ 0) r

theorem isSymm_saddleBlockMatrix {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ a, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t a z) (I ×ˢ U)) :
    (saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth).IsSymm := by
  ext r s t
  rw [Matrix.transpose_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) r <;>
    refine Fin.addCases (fun j ↦ ?_) (fun a ↦ ?_) s
  · simp only [saddleBlockMatrix, Fin.addCases_left, mkSmoothOn_coe]
    rw [coordDeriv_comm hU j i hf_smooth (hy_maps t.2)]
  · simp [saddleBlockMatrix]
  · simp [saddleBlockMatrix]
  · simp [saddleBlockMatrix]

theorem isUnit_det_saddleBlockMatrix {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ a, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t a z) (I ×ˢ U))
    (hB_inv : ∀ t ∈ I, IsUnit (saddleRealBlockMatrix f φ y t).det) :
    IsUnit (saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth).det := by
  rw [isUnit_smoothComplexOn_iff]
  intro t
  let ev : SmoothComplexOn I →+* ℂ := (smoothEval t).toRingHom
  have hmap_entry :
      ev.mapMatrix (saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth) =
      Complex.ofRealHom.mapMatrix (saddleRealBlockMatrix f φ y t.1) := by
    ext r s
    refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) r <;>
      refine Fin.addCases (fun j ↦ ?_) (fun a ↦ ?_) s <;>
      simp [ev, saddleBlockMatrix, saddleRealBlockMatrix]
  rw [← smoothEval_apply]
  have hdet := RingHom.map_det ev (saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth)
  have hev_det : smoothEval t (saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth).det =
      ev (saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth).det := rfl
  rw [hev_det, hdet, hmap_entry, ← RingHom.map_det, Complex.ofRealHom_eq_coe,
    Complex.ofReal_ne_zero]
  exact (hB_inv t.1 t.2).ne_zero

theorem isUnit_det_saddleFPMatrix {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {D : Fin m → Fin n → (Fin n → ℝ) → ℝ} (hD_smooth : ∀ a k, ContDiffOn ℝ ∞ (D a k) U)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ b, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t b z) (I ×ˢ U))
    (hP_inv : ∀ t ∈ I, IsUnit (saddleRealFPMatrix D φ y t).det) :
    IsUnit (saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth).det := by
  rw [isUnit_smoothComplexOn_iff]
  intro t
  let ev : SmoothComplexOn I →+* ℂ := (smoothEval t).toRingHom
  have hmap_entry :
      ev.mapMatrix (saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth) =
      Complex.ofRealHom.mapMatrix (saddleRealFPMatrix D φ y t.1) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, saddleFPMatrix, saddleRealFPMatrix,
      ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, smoothEval_mkSmoothOn,
      Complex.ofRealHom_eq_coe]
  rw [← smoothEval_apply]
  have hdet := RingHom.map_det ev (saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth)
  have hev_det : smoothEval t (saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth).det =
      ev (saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth).det := rfl
  rw [hev_det, hdet, hmap_entry, ← RingHom.map_det, Complex.ofRealHom_eq_coe,
    Complex.ofReal_ne_zero]
  exact (hP_inv t.1 t.2).ne_zero

private theorem saddle_boson_mem_filtrationSubmodule_three {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ a, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t a z) (I ×ˢ U))
    (hφ_zero : ∀ t ∈ I, ∀ a : Fin m, φ t a (y t) = 0)
    (hdf_zero : ∀ t ∈ I, ∀ k : Fin n, coordDeriv k f (y t) = 0) :
    let f_ser := formalTaylorAlong (m := m) hU hy_smooth hy_maps f hf_smooth
    let φ_ser := fun a ↦ formalTaylorParamAlong (m := m) hI hU hy_smooth hy_maps (φ · a)
      (hφ_smooth a)
    let A₀ := saddleCriticalValue hy_smooth hy_maps hf_smooth
    let B := saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth
    f_ser + (∑ a : Fin m, varLambda a * φ_ser a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3 := by
  intro f_ser φ_ser A₀ B
  have hB : B.IsSymm := isSymm_saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth
  have hf_base := isFormalPowerSeriesInBaseX_formalTaylorAlong (m := m) hU hy_smooth hy_maps f
    hf_smooth
  have hφ_base : ∀ a, IsFormalPowerSeriesInBaseX (φ_ser a) := fun a ↦
    isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth hy_maps (φ · a) (hφ_smooth a)
  have hhalf_inX : IsFormalPowerSeriesInX
      (halfSeries : FormalBRSTSeries (SmoothComplexOn I) n m) := by
    rw [halfSeries_def]; exact isFormalPowerSeriesInX_ofCoeff _
  have hQ_inX : IsFormalPowerSeriesInX
      (f_ser + (∑ a : Fin m, varLambda a * φ_ser a) - ofCoeff A₀ -
        halfSeries * ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) := by
    refine isFormalPowerSeriesInX_sub
      (isFormalPowerSeriesInX_sub
        (isFormalPowerSeriesInX_add hf_base.inX
          (isFormalPowerSeriesInX_sum Finset.univ _ fun a _ ↦
            isFormalPowerSeriesInX_mul (by rw [varLambda_def]; exact isFormalPowerSeriesInX_varX _)
              (hφ_base a).inX))
        (isFormalPowerSeriesInX_ofCoeff A₀))
      (isFormalPowerSeriesInX_mul hhalf_inX
        (isFormalPowerSeriesInX_sum Finset.univ _ fun i _ ↦
          isFormalPowerSeriesInX_sum Finset.univ _ fun j _ ↦
            isFormalPowerSeriesInX_mul
              (isFormalPowerSeriesInX_mul (isFormalPowerSeriesInX_ofCoeff _)
                (isFormalPowerSeriesInX_varX i))
              (isFormalPowerSeriesInX_varX j)))
  have hmul_varX_00 : ∀ (l : Fin (n + m)) (u : FormalBRSTSeries (SmoothComplexOn I) n m),
      IsFormalPowerSeriesInX u → (varX l * u).coeff (0, 0) = 0 := by
    intro l u hu
    have hl1 : (varX l : FormalBRSTSeries (SmoothComplexOn I) n m) ∈ filtrationSubmodule 1 := by
      rw [varX_def, mem_filtrationSubmodule_iff]
      intro idx hne
      have h0 : idx = (0, Finsupp.single l 1) := by
        by_contra hne0; exact hne (monomial_coeff_of_ne hne0 1)
      subst h0; simp [bosonDeg_single_X]
    have hmem := mul_mem_filtrationSubmodule hl1
      (isFormalPowerSeriesInX_mem_filtrationSubmodule_zero hu)
    by_contra hne
    have hd := mem_filtrationSubmodule_iff.mp hmem (0, 0) hne
    simp [bosonDeg_eq_two_mul_add_length] at hd
  refine mem_filtrationSubmodule_three_of_deriv_zero hQ_inX ?_ ?_ ?_
  · rw [sub_coeff, sub_coeff, add_coeff, sum_coeff]
    have hf0 : f_ser.coeff (0, 0) =
        (ofCoeff A₀ : FormalBRSTSeries (SmoothComplexOn I) n m).coeff (0, 0) := by
      rw [coeff_zero_zero_eq_algebraMap_constantCoeffBRST hf_base.inX,
        constantCoeffBRST_formalTaylorAlong, ofCoeff_def, monomial_coeff_self]
      rfl
    have hl0 : (∑ a : Fin m, (varLambda a * φ_ser a).coeff (0, 0)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        rw [varLambda_def]; exact hmul_varX_00 _ _ (hφ_base a).inX
    have hq0 : (halfSeries * ∑ i : Fin (n + m), ∑ j : Fin (n + m),
        ofCoeff (B i j) * varX i * varX j).coeff (0, 0) = 0 := by
      have hh0 : (halfSeries : FormalBRSTSeries (SmoothComplexOn I) n m) ∈
          filtrationSubmodule 0 := isFormalPowerSeriesInX_mem_filtrationSubmodule_zero hhalf_inX
      have hs1 : (∑ i : Fin (n + m), ∑ j : Fin (n + m),
          ofCoeff (B i j) * varX i * varX j) ∈ filtrationSubmodule 1 :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ by
          have hxj : (varX j : FormalBRSTSeries (SmoothComplexOn I) n m) ∈
              filtrationSubmodule 1 := by
            rw [varX_def, mem_filtrationSubmodule_iff]
            intro idx hne
            have h0 : idx = (0, Finsupp.single j 1) := by
              by_contra hne0; exact hne (monomial_coeff_of_ne hne0 1)
            subst h0; simp [bosonDeg_single_X]
          simpa using mul_mem_filtrationSubmodule
            (mul_mem_filtrationSubmodule
              (isFormalPowerSeriesInX_mem_filtrationSubmodule_zero
                (isFormalPowerSeriesInX_ofCoeff _))
              (isFormalPowerSeriesInX_mem_filtrationSubmodule_zero
                (isFormalPowerSeriesInX_varX i))) hxj
      have hm := mul_mem_filtrationSubmodule hh0 hs1
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hm (0, 0) hne
      simp [bosonDeg_eq_two_mul_add_length] at hd
    rw [hf0, hl0, hq0, add_zero, sub_self, sub_zero]
  · intro r
    rw [map_sub, map_sub, map_add, partialX_ofCoeff, sub_zero, partialX_quadForm_first hB r,
      sub_coeff, add_coeff, sum_coeff]
    have hq1 : (∑ j : Fin (n + m), (ofCoeff (B r j) * varX j).coeff (0, 0)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [(commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero _) _).eq]
        exact hmul_varX_00 j _ (isFormalPowerSeriesInX_ofCoeff _)
    rw [hq1, sub_zero]
    refine Fin.addCases (fun k ↦ ?_) (fun a ↦ ?_) r
    · rw [partialX_formalTaylorAlong_base]
      have hfk0 : (formalTaylorAlong (m := m) hU hy_smooth hy_maps (coordDeriv k f)
          (contDiffOn_coordDeriv hU k hf_smooth)).coeff (0, 0) = 0 := by
        rw [coeff_zero_zero_eq_algebraMap_constantCoeffBRST
            (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps _ _).inX,
          constantCoeffBRST_formalTaylorAlong]
        have hsm0 : mkSmoothOn I (fun t ↦ (coordDeriv k f (y t) : ℂ))
            (contDiffOn_ofReal_comp_along hy_smooth hy_maps
              (contDiffOn_coordDeriv hU k hf_smooth)) = 0 := by
          apply smoothComplexOn_ext; intro t
          simp [hdf_zero t.1 t.2 k]
        rw [hsm0, map_zero]
      have hlam_k :
          (partialX (Fin.castAdd m k) (∑ b : Fin m, varLambda b * φ_ser b)).coeff (0, 0) = 0 := by
        rw [map_sum, sum_coeff]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : Fin.natAdd n b ≠ Fin.castAdd m k := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        rw [varLambda_def, partialX_mul, partialX_varX,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul, zero_add,
          partialX_formalTaylorParamAlong_base]
        exact hmul_varX_00 _ _ (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth
          hy_maps _ _).inX
      rw [hfk0, hlam_k, add_zero]
    · rw [partialX_of_isFormalPowerSeriesInBaseX_natAdd hf_base a, zero_coeff, zero_add]
      have hlam_a : partialX (Fin.natAdd n a) (∑ b : Fin m, varLambda b * φ_ser b) = φ_ser a := by
        rw [map_sum]
        trans ∑ b : Fin m, if b = a then φ_ser b else 0
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [varLambda_def, partialX_mul,
            partialX_of_isFormalPowerSeriesInBaseX_natAdd (hφ_base b) a, mul_zero, add_zero,
            partialX_varX]
          by_cases hba : b = a
          · subst hba; simp
          · have hne : Fin.natAdd n b ≠ Fin.natAdd n a := fun h ↦ hba (Fin.natAdd_injective m n h)
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
            simp [hba]
        · simp
      rw [hlam_a, coeff_zero_zero_eq_algebraMap_constantCoeffBRST (hφ_base a).inX,
        constantCoeffBRST_formalTaylorParamAlong]
      have hsm0 : mkSmoothOn I (fun t ↦ (φ t a (y t) : ℂ))
          (contDiffOn_ofReal_comp_paramAlong hy_smooth hy_maps (hφ_smooth a)) = 0 := by
        apply smoothComplexOn_ext; intro t
        simp [hφ_zero t.1 t.2 a]
      rw [hsm0, map_zero]
  · intro r s
    have hquad_rs := partialX_quadForm_second (n := n) (m := m) hB r s
    have hstep_rs :
        partialX s (partialX r
          (f_ser + (∑ a : Fin m, varLambda a * φ_ser a) - ofCoeff A₀ -
            halfSeries * ∑ i : Fin (n + m), ∑ j : Fin (n + m),
              ofCoeff (B i j) * varX i * varX j)) =
        partialX s (partialX r f_ser) +
          partialX s (partialX r (∑ a : Fin m, varLambda a * φ_ser a)) -
          ofCoeff (B r s) := by
      rw [LinearMap.map_sub, LinearMap.map_sub, hquad_rs, LinearMap.map_sub,
        partialX_ofCoeff, sub_zero, LinearMap.map_add, LinearMap.map_add]
    rw [hstep_rs, sub_coeff, add_coeff, ofCoeff_def, monomial_coeff_self]
    have hlam_nat : ∀ a : Fin m,
        partialX (Fin.natAdd n a) (∑ b : Fin m, varLambda b * φ_ser b) = φ_ser a := fun a ↦ by
      rw [map_sum]
      trans ∑ b : Fin m, if b = a then φ_ser b else 0
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [varLambda_def, partialX_mul,
          partialX_of_isFormalPowerSeriesInBaseX_natAdd (hφ_base b) a, mul_zero, add_zero,
          partialX_varX]
        by_cases hba : b = a
        · subst hba; simp
        · have hne : Fin.natAdd n b ≠ Fin.natAdd n a := fun h ↦ hba (Fin.natAdd_injective m n h)
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
          simp [hba]
      · simp
    refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) r <;>
      refine Fin.addCases (fun j ↦ ?_) (fun a ↦ ?_) s
    · rw [partialX_formalTaylorAlong_base, partialX_formalTaylorAlong_base]
      have hlam_ij :
          (partialX (Fin.castAdd m j)
            (partialX (Fin.castAdd m i) (∑ c : Fin m, varLambda c * φ_ser c))).coeff (0, 0) =
          0 := by
        rw [map_sum, map_sum, sum_coeff]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hnei : Fin.natAdd n c ≠ Fin.castAdd m i := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hnej : Fin.natAdd n c ≠ Fin.castAdd m j := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        rw [varLambda_def, partialX_mul, partialX_varX,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnei h)), zero_mul, zero_add,
          partialX_mul, partialX_varX,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnej h)), zero_mul, zero_add,
          partialX_formalTaylorParamAlong_base, partialX_formalTaylorParamAlong_base]
        exact hmul_varX_00 _ _ (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth
          hy_maps _ _).inX
      rw [hlam_ij, add_zero,
        coeff_zero_zero_eq_algebraMap_constantCoeffBRST
          (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps _ _).inX,
        constantCoeffBRST_formalTaylorAlong]
      have hB_ij :
          mkSmoothOn I (fun t ↦ (coordDeriv j (coordDeriv i f) (y t) : ℂ))
            (contDiffOn_ofReal_comp_along hy_smooth hy_maps
              (contDiffOn_coordDeriv hU j (contDiffOn_coordDeriv hU i hf_smooth))) =
          B (Fin.castAdd m i) (Fin.castAdd m j) := by
        simp only [B, saddleBlockMatrix, Fin.addCases_left]
        apply smoothComplexOn_ext; intro t
        rw [smoothEval_mkSmoothOn, smoothEval_mkSmoothOn,
          coordDeriv_comm hU j i hf_smooth (hy_maps t.2)]
      rw [hB_ij, sub_self]
    · rw [partialX_formalTaylorAlong_base,
        partialX_of_isFormalPowerSeriesInBaseX_natAdd
          (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps _ _) a,
        zero_coeff, zero_add, partialX_comm (Fin.natAdd n a) (Fin.castAdd m i), hlam_nat a,
        partialX_formalTaylorParamAlong_base,
        coeff_zero_zero_eq_algebraMap_constantCoeffBRST
          (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth hy_maps _ _).inX,
        constantCoeffBRST_formalTaylorParamAlong]
      have hB_ia :
          mkSmoothOn I (fun t ↦ (coordDeriv i (φ t a) (y t) : ℂ))
            (contDiffOn_ofReal_comp_paramAlong hy_smooth hy_maps
              ((contDiffOn_sndCoordDeriv hI hU i (hφ_smooth a)).congr fun _ hp ↦
                (sndCoordDeriv_eq_coordDeriv hI hU i (hφ_smooth a)
                  (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp).2).symm)) =
          B (Fin.castAdd m i) (Fin.natAdd n a) := by
        simp only [B, saddleBlockMatrix, Fin.addCases_left, Fin.addCases_right]
      rw [hB_ia, sub_self]
    · rw [partialX_of_isFormalPowerSeriesInBaseX_natAdd hf_base b, map_zero, zero_coeff, zero_add,
        hlam_nat b, partialX_formalTaylorParamAlong_base,
        coeff_zero_zero_eq_algebraMap_constantCoeffBRST
          (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth hy_maps _ _).inX,
        constantCoeffBRST_formalTaylorParamAlong]
      have hB_bj :
          mkSmoothOn I (fun t ↦ (coordDeriv j (φ t b) (y t) : ℂ))
            (contDiffOn_ofReal_comp_paramAlong hy_smooth hy_maps
              ((contDiffOn_sndCoordDeriv hI hU j (hφ_smooth b)).congr fun _ hp ↦
                (sndCoordDeriv_eq_coordDeriv hI hU j (hφ_smooth b)
                  (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp).2).symm)) =
          B (Fin.natAdd n b) (Fin.castAdd m j) := by
        simp only [B, saddleBlockMatrix, Fin.addCases_left, Fin.addCases_right]
      rw [hB_bj, sub_self]
    · rw [partialX_of_isFormalPowerSeriesInBaseX_natAdd hf_base b, map_zero, zero_coeff, zero_add,
        hlam_nat b, partialX_of_isFormalPowerSeriesInBaseX_natAdd (hφ_base b) a, zero_coeff]
      simp [B, saddleBlockMatrix]

private theorem saddle_ghost_mem_filtrationSubmodule_one {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {D : Fin m → Fin n → (Fin n → ℝ) → ℝ} (hD_smooth : ∀ a k, ContDiffOn ℝ ∞ (D a k) U)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ b, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t b z) (I ×ˢ U))
    (a b : Fin m) :
    let D_ser := saddleVectorFieldSeries hU hy_smooth hy_maps hD_smooth
    let φ_ser := fun c ↦ formalTaylorParamAlong (m := m) hI hU hy_smooth hy_maps (φ · c)
      (hφ_smooth c)
    let P := saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth
    faddeevPopovOp D_ser φ_ser a b - ofCoeff (P a b) ∈ filtrationSubmodule 1 := by
  intro D_ser φ_ser P
  have hsplit : faddeevPopovOp D_ser φ_ser a b =
      ∑ k : Fin n, D_ser a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (φ_ser b) := by
    rw [faddeevPopovOp_def, Fin.sum_univ_add]
    have h0 : (∑ c : Fin m, D_ser a (Fin.natAdd n c) * partialX (Fin.natAdd n c) (φ_ser b)) =
        0 := Finset.sum_eq_zero fun c _ ↦ by simp [D_ser, saddleVectorFieldSeries]
    rw [h0, add_zero]
  have hL_inX : IsFormalPowerSeriesInX (faddeevPopovOp D_ser φ_ser a b) := by
    rw [hsplit]
    refine isFormalPowerSeriesInX_sum Finset.univ _ fun k _ ↦ ?_
    simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_left, φ_ser,
      partialX_formalTaylorParamAlong_base]
    exact isFormalPowerSeriesInX_mul
      (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps _ _).inX
      (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth hy_maps _ _).inX
  have hconst_sum : ∀ (S : Finset (Fin n))
      (G : Fin n → FormalBRSTSeries (SmoothComplexOn I) n m),
      (∀ k ∈ S, IsFormalPowerSeriesInX (G k)) →
      constantCoeffBRST (∑ k ∈ S, G k) = ∑ k ∈ S, constantCoeffBRST (G k) := by
    intro S G hG
    refine constantCoeffBRST_eq_of_coeff_zero_zero (isFormalPowerSeriesInX_sum S G hG) ?_
    rw [sum_coeff, map_sum]
    exact Finset.sum_congr rfl fun k hk ↦
      coeff_zero_zero_eq_algebraMap_constantCoeffBRST (hG k hk)
  have hconst_mul : ∀ (u v : FormalBRSTSeries (SmoothComplexOn I) n m),
      IsFormalPowerSeriesInX u → IsFormalPowerSeriesInX v →
      constantCoeffBRST (u * v) = constantCoeffBRST u * constantCoeffBRST v := by
    intro u v hu hv
    refine constantCoeffBRST_eq_of_coeff_zero_zero (isFormalPowerSeriesInX_mul hu hv) ?_
    have hu_rem := sub_constantCoeffBRST_mem_filtrationSubmodule_one hu
    have hv_rem := sub_constantCoeffBRST_mem_filtrationSubmodule_one hv
    have hdecomp : u * v =
        ofCoeff (constantCoeffBRST u * constantCoeffBRST v) +
          ((u - ofCoeff (constantCoeffBRST u)) * v +
            ofCoeff (constantCoeffBRST u) * (v - ofCoeff (constantCoeffBRST v))) := by
      have hmul_of : (ofCoeff (constantCoeffBRST u * constantCoeffBRST v) :
          FormalBRSTSeries (SmoothComplexOn I) n m) =
          ofCoeff (constantCoeffBRST u) * ofCoeff (constantCoeffBRST v) := by
        rw [← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, map_mul]
      rw [hmul_of]
      simp only [sub_mul, mul_sub]
      abel
    have hrem1 : (u - ofCoeff (constantCoeffBRST u)) * v +
        ofCoeff (constantCoeffBRST u) * (v - ofCoeff (constantCoeffBRST v)) ∈
        filtrationSubmodule 1 := by
      refine (filtrationSubmodule 1).add_mem ?_ ?_
      · simpa using mul_mem_filtrationSubmodule hu_rem
          (isFormalPowerSeriesInX_mem_filtrationSubmodule_zero hv)
      · simpa using mul_mem_filtrationSubmodule
          (isFormalPowerSeriesInX_mem_filtrationSubmodule_zero (isFormalPowerSeriesInX_ofCoeff _))
          hv_rem
    have hr0 : ((u - ofCoeff (constantCoeffBRST u)) * v +
        ofCoeff (constantCoeffBRST u) * (v - ofCoeff (constantCoeffBRST v))).coeff (0, 0) = 0 := by
      by_contra hne
      have hd := mem_filtrationSubmodule_iff.mp hrem1 (0, 0) hne
      simp [bosonDeg_eq_two_mul_add_length] at hd
    rw [hdecomp, add_coeff, hr0, add_zero, ofCoeff_def, monomial_coeff_self]
  have hP_eq : P a b = constantCoeffBRST (faddeevPopovOp D_ser φ_ser a b) := by
    rw [hsplit, hconst_sum Finset.univ _ fun k _ ↦ by
      simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_left, φ_ser,
        partialX_formalTaylorParamAlong_base]
      exact isFormalPowerSeriesInX_mul
        (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps _ _).inX
        (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth hy_maps _ _).inX]
    simp only [P, saddleFPMatrix]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_left, φ_ser,
      partialX_formalTaylorParamAlong_base]
    rw [hconst_mul _ _
      (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps _ _).inX
      (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth hy_maps _ _).inX,
      constantCoeffBRST_formalTaylorAlong, constantCoeffBRST_formalTaylorParamAlong]
  rw [hP_eq]
  exact sub_constantCoeffBRST_mem_filtrationSubmodule_one hL_inX

/-- **Theorem 5.12 denominator invertibility**: Under the moving-saddle hypotheses,
$\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g_0 \rangle_{B, P}$ is a unit in
`LaurentPowerSeries (SmoothComplexOn I)`. -/
theorem isUnit_moving_saddle_denominator {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {D : Fin m → Fin n → (Fin n → ℝ) → ℝ} (hD_smooth : ∀ a k, ContDiffOn ℝ ∞ (D a k) U)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    {g₀ : (Fin n → ℝ) → ℝ} (hg₀_smooth : ContDiffOn ℝ ∞ g₀ U)
    (hg₀_ne : ∀ t ∈ I, g₀ (y t) ≠ 0)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ a, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t a z) (I ×ˢ U))
    (hφ_zero : ∀ t ∈ I, ∀ a : Fin m, φ t a (y t) = 0)
    (hdf_zero : ∀ t ∈ I, ∀ k : Fin n, coordDeriv k f (y t) = 0) :
    let B := saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth
    let P := saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth
    let A₀ := saddleCriticalValue hy_smooth hy_maps hf_smooth
    let D_ser := saddleVectorFieldSeries hU hy_smooth hy_maps hD_smooth
    let f_ser := formalTaylorAlong (m := m) hU hy_smooth hy_maps f hf_smooth
    let g₀_ser := formalTaylorAlong (m := m) hU hy_smooth hy_maps g₀ hg₀_smooth
    let φ_ser := fun a ↦ formalTaylorParamAlong (m := m) hI hU hy_smooth hy_maps (φ · a)
      (hφ_smooth a)
    IsUnit
      (wickExpectation B P
        (expSeries (iOverHFaddeevPopovIntAction f_ser φ_ser (faddeevPopovOp D_ser φ_ser) A₀ B P) *
          g₀_ser)) := by
  intro B P A₀ D_ser f_ser g₀_ser φ_ser
  have hBoson := saddle_boson_mem_filtrationSubmodule_three hI hU hy_smooth hy_maps hf_smooth
    hφ_smooth hφ_zero hdf_zero
  have hGhost := saddle_ghost_mem_filtrationSubmodule_one hI hU hy_smooth hy_maps hD_smooth
    hφ_smooth
  have hSint : iOverHFaddeevPopovIntAction f_ser φ_ser (faddeevPopovOp D_ser φ_ser) A₀ B P ∈
      filtrationSubmodule 1 :=
    iOverHFaddeevPopovIntAction_mem_filtrationSubmodule_one hBoson hGhost
  have hg₀_inX : IsFormalPowerSeriesInX g₀_ser :=
    (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps g₀ hg₀_smooth).inX
  have hu_g₀ : IsUnit (constantCoeffBRST g₀_ser) := by
    rw [constantCoeffBRST_formalTaylorAlong, isUnit_smoothComplexOn_iff]
    intro t
    rw [mkSmoothOn_coe]
    exact_mod_cast hg₀_ne t.1 t.2
  exact isUnit_wickExpectation_expSeries_mul B P hSint hg₀_inX hu_g₀

/-- **Theorem 5.12 (moving-saddle gauge-fixing independence)**:
Let $U \subseteq \mathbb{R}^n$ and $I \subseteq \mathbb{R}$ be open sets, let $D_a = D_a^k
\frac{\partial}{\partial y^k}$ ($a = 1, \dots, m$) be smooth vector fields on $U$ generating an
action $[D_a, D_b] = f_{ab}^c D_c$ of a unimodular Lie algebra $\mathfrak{g}$, let $f : U \to
\mathbb{R}$ be a smooth $\mathfrak{g}$-invariant function and $g, g_0 : U \to \mathbb{R}$ smooth
$\mathfrak{g}$-invariant densities, let $\phi^a : I \times U \to \mathbb{R}$ be smooth gauge-fixing
functions, and let $\tilde{y} : I \to U$ be a smooth curve of gauge-fixed critical points such that
$\phi_t(\tilde{y}_t) = 0$, $df(\tilde{y}_t) = 0$, the Hessian--constraint block matrix $B(t)$ and
Faddeev--Popov matrix $P(t)$ at $\tilde{y}_t$ are invertible, and $g_0(\tilde{y}_t) \ne 0$ for
every $t \in I$. Identifying $f, g, g_0, D_a^k, \phi_t^a$ with their formal Taylor series at
$\tilde{y}_t$, we have
$$\frac{\partial}{\partial t} \left(
  \frac{\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g \rangle_{B, P}}
       {\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g_0 \rangle_{B, P}}
\right) = 0.$$ -/
theorem gauge_fixing_independence_moving_saddle {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {y : ℝ → (Fin n → ℝ)}
    (hy_smooth : ContDiffOn ℝ ∞ y I) (hy_maps : Set.MapsTo y I U)
    {fStruct : Fin m → Fin m → Fin m → ℝ} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin n → (Fin n → ℝ) → ℝ} (hD_smooth : ∀ a k, ContDiffOn ℝ ∞ (D a k) U)
    (hBracket : ∀ (a b : Fin m) (l : Fin n), ∀ z ∈ U,
      (∑ k : Fin n, (D a k z * coordDeriv k (D b l) z - D b k z * coordDeriv k (D a l) z)) =
        ∑ c : Fin m, fStruct a b c * D c l z)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    (hf_inv : ∀ (a : Fin m), ∀ z ∈ U, ∑ k : Fin n, D a k z * coordDeriv k f z = 0)
    {g g₀ : (Fin n → ℝ) → ℝ}
    (hg_smooth : ContDiffOn ℝ ∞ g U)
    (hg_inv : ∀ (a : Fin m), ∀ z ∈ U,
      ∑ k : Fin n, (D a k z * coordDeriv k g z + coordDeriv k (D a k) z * g z) = 0)
    (hg₀_smooth : ContDiffOn ℝ ∞ g₀ U)
    (hg₀_inv : ∀ (a : Fin m), ∀ z ∈ U,
      ∑ k : Fin n, (D a k z * coordDeriv k g₀ z + coordDeriv k (D a k) z * g₀ z) = 0)
    (hg₀_ne : ∀ t ∈ I, g₀ (y t) ≠ 0)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ a, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t a z) (I ×ˢ U))
    (hφ_zero : ∀ t ∈ I, ∀ a : Fin m, φ t a (y t) = 0)
    (hdf_zero : ∀ t ∈ I, ∀ k : Fin n, coordDeriv k f (y t) = 0)
    (hB_inv : ∀ t ∈ I, IsUnit (saddleRealBlockMatrix f φ y t).det)
    (hP_inv : ∀ t ∈ I, IsUnit (saddleRealFPMatrix D φ y t).det) :
    let B := saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth
    let P := saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth
    let A₀ := saddleCriticalValue hy_smooth hy_maps hf_smooth
    let D_ser := saddleVectorFieldSeries hU hy_smooth hy_maps hD_smooth
    let f_ser := formalTaylorAlong (m := m) hU hy_smooth hy_maps f hf_smooth
    let g_ser := formalTaylorAlong (m := m) hU hy_smooth hy_maps g hg_smooth
    let φ_ser := fun a ↦ formalTaylorParamAlong (m := m) hI hU hy_smooth hy_maps (φ · a)
      (hφ_smooth a)
    let Sint := iOverHFaddeevPopovIntAction f_ser φ_ser (faddeevPopovOp D_ser φ_ser) A₀ B P
    let hZ₀ := isUnit_moving_saddle_denominator hI hU hy_smooth hy_maps hD_smooth hf_smooth
      hg₀_smooth hg₀_ne hφ_smooth hφ_zero hdf_zero
    seriesDeriv (smoothDeriv hI)
      (wickExpectation B P (expSeries Sint * g_ser) *
        (↑hZ₀.unit⁻¹ : LaurentPowerSeries (SmoothComplexOn I))) = 0 := by
  intro B P A₀ D_ser f_ser g_ser φ_ser Sint hZ₀
  let g₀_ser := formalTaylorAlong (m := m) hU hy_smooth hy_maps g₀ hg₀_smooth
  let liftR : ℝ →+* SmoothComplexOn I := (algebraMap ℂ (SmoothComplexOn I)).comp Complex.ofRealHom
  let fStruct_ser : Fin m → Fin m → Fin m → SmoothComplexOn I :=
    fun a b c ↦ liftR (fStruct a b c)
  have hLie_orig := isUnimodularLieStructure_iff.mp hLie
  have hLie_ser : IsUnimodularLieStructure fStruct_ser := by
    rw [isUnimodularLieStructure_iff]
    refine ⟨fun a b c ↦ ?_, fun a b c d ↦ ?_, fun b ↦ ?_⟩
    · dsimp only [fStruct_ser]; rw [hLie_orig.1 a b c, map_neg]
    · dsimp only [fStruct_ser]
      have h := congrArg liftR (hLie_orig.2.1 a b c d)
      simpa [map_sum, map_add, map_mul] using h
    · dsimp only [fStruct_ser]
      have h := congrArg liftR (hLie_orig.2.2 b)
      simpa [map_sum] using h
  have hB : B.IsSymm := isSymm_saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth
  have hBdet : IsUnit B.det :=
    isUnit_det_saddleBlockMatrix hI hU hy_smooth hy_maps hf_smooth hφ_smooth hB_inv
  have hPdet : IsUnit P.det :=
    isUnit_det_saddleFPMatrix hI hU hy_smooth hy_maps hD_smooth hφ_smooth hP_inv
  have hD_bos : ∀ a r, IsPureBosonic (D_ser a r) := by
    intro a r
    refine Fin.addCases (fun k ↦ ?_) (fun b ↦ ?_) r
    · simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_left]
      exact (isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps _
        (hD_smooth a k)).inX.isPureBosonic
    · simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_right]
      have hz : (0 : FormalBRSTSeries (SmoothComplexOn I) n m) = ofCoeff 0 := by
        rw [← algebraMap_eq_ofCoeff, map_zero]
      rw [hz]; exact isPureBosonic_ofCoeff 0
  have hD_lam : ∀ a b : Fin m, D_ser a (Fin.natAdd n b) = 0 := fun _ _ ↦ by
    simp [D_ser, saddleVectorFieldSeries]
  have hAct : IsFormalLieAction fStruct_ser D_ser := by
    rw [isFormalLieAction_iff]
    intro a b r
    refine Fin.addCases (fun l ↦ ?_) (fun d ↦ ?_) r
    · rw [Fin.sum_univ_add]
      have htail0 :
          (∑ c : Fin m,
            (D_ser a (Fin.natAdd n c) * partialX (Fin.natAdd n c) (D_ser b (Fin.castAdd m l)) -
              D_ser b (Fin.natAdd n c) * partialX (Fin.natAdd n c) (D_ser a (Fin.castAdd m l)))) =
          0 := Finset.sum_eq_zero fun c _ ↦ by simp [hD_lam]
      rw [htail0, add_zero]
      simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_left,
        partialX_formalTaylorAlong_base]
      have hlhs :
          (∑ k : Fin n,
            (formalTaylorAlong (m := m) hU hy_smooth hy_maps (D a k) (hD_smooth a k) *
                formalTaylorAlong hU hy_smooth hy_maps (coordDeriv k (D b l))
                  (contDiffOn_coordDeriv hU k (hD_smooth b l)) -
              formalTaylorAlong hU hy_smooth hy_maps (D b k) (hD_smooth b k) *
                formalTaylorAlong hU hy_smooth hy_maps (coordDeriv k (D a l))
                  (contDiffOn_coordDeriv hU k (hD_smooth a l)))) =
          formalTaylorAlong (m := m) hU hy_smooth hy_maps
            (fun z ↦ ∑ k : Fin n,
              (D a k z * coordDeriv k (D b l) z - D b k z * coordDeriv k (D a l) z))
            (ContDiffOn.sum fun k _ ↦
              ((hD_smooth a k).mul (contDiffOn_coordDeriv hU k (hD_smooth b l))).sub
                ((hD_smooth b k).mul (contDiffOn_coordDeriv hU k (hD_smooth a l)))) := by
        rw [formalTaylorAlong_sum Finset.univ hU hy_smooth hy_maps fun k ↦
          ((hD_smooth a k).mul (contDiffOn_coordDeriv hU k (hD_smooth b l))).sub
            ((hD_smooth b k).mul (contDiffOn_coordDeriv hU k (hD_smooth a l)))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← formalTaylorAlong_mul, ← formalTaylorAlong_mul, ← formalTaylorAlong_sub]
        rfl
      have hrhs :
          (∑ c : Fin m,
            fStruct_ser a b c •
              formalTaylorAlong (m := m) hU hy_smooth hy_maps (D c l) (hD_smooth c l)) =
          formalTaylorAlong (m := m) hU hy_smooth hy_maps
            (fun z ↦ ∑ c : Fin m, fStruct a b c * D c l z)
            (ContDiffOn.sum fun c _ ↦ contDiffOn_const.mul (hD_smooth c l)) := by
        rw [formalTaylorAlong_sum Finset.univ hU hy_smooth hy_maps fun c ↦
          contDiffOn_const.mul (hD_smooth c l)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [formalTaylorAlong_smul]
        rfl
      rw [hlhs, hrhs]
      exact formalTaylorAlong_congr hU hy_smooth hy_maps _ _ (hBracket a b l)
    · simp only [hD_lam, map_zero, mul_zero, sub_self, Finset.sum_const_zero, smul_zero]
  have hf_ser : IsInvariantSeries D_ser f_ser := by
    rw [isInvariantSeries_iff]
    refine ⟨(isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps f hf_smooth).inX,
      fun a ↦ ?_⟩
    rw [Fin.sum_univ_add]
    have htail0 : (∑ c : Fin m, D_ser a (Fin.natAdd n c) * partialX (Fin.natAdd n c) f_ser) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [hD_lam]
    rw [htail0, add_zero]
    simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_left, f_ser,
      partialX_formalTaylorAlong_base]
    have hlhs :
        (∑ k : Fin n,
          formalTaylorAlong (m := m) hU hy_smooth hy_maps (D a k) (hD_smooth a k) *
            formalTaylorAlong hU hy_smooth hy_maps (coordDeriv k f)
              (contDiffOn_coordDeriv hU k hf_smooth)) =
        formalTaylorAlong (m := m) hU hy_smooth hy_maps
          (fun z ↦ ∑ k : Fin n, D a k z * coordDeriv k f z)
          (ContDiffOn.sum fun k _ ↦
            (hD_smooth a k).mul (contDiffOn_coordDeriv hU k hf_smooth)) := by
      rw [formalTaylorAlong_sum Finset.univ hU hy_smooth hy_maps fun k ↦
        (hD_smooth a k).mul (contDiffOn_coordDeriv hU k hf_smooth)]
      exact Finset.sum_congr rfl fun k _ ↦ (formalTaylorAlong_mul hU hy_smooth hy_maps _ _).symm
    rw [hlhs, formalTaylorAlong_congr hU hy_smooth hy_maps _ contDiffOn_const (hf_inv a),
      formalTaylorAlong_zero]
  have hdens : ∀ {ρ : (Fin n → ℝ) → ℝ} (hρ_smooth : ContDiffOn ℝ ∞ ρ U),
      (∀ (a : Fin m), ∀ z ∈ U,
        ∑ k : Fin n, (D a k z * coordDeriv k ρ z + coordDeriv k (D a k) z * ρ z) = 0) →
      IsInvariantDensity D_ser (formalTaylorAlong (m := m) hU hy_smooth hy_maps ρ hρ_smooth) := by
    intro ρ hρ_smooth hρ_inv
    rw [isInvariantDensity_iff]
    refine ⟨(isFormalPowerSeriesInBaseX_formalTaylorAlong hU hy_smooth hy_maps ρ hρ_smooth).inX,
      fun a ↦ ?_⟩
    rw [Fin.sum_univ_add]
    have htail0 :
        (∑ c : Fin m,
          (D_ser a (Fin.natAdd n c) *
              partialX (Fin.natAdd n c) (formalTaylorAlong hU hy_smooth hy_maps ρ hρ_smooth) +
            partialX (Fin.natAdd n c) (D_ser a (Fin.natAdd n c)) *
              formalTaylorAlong hU hy_smooth hy_maps ρ hρ_smooth)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [hD_lam]
    rw [htail0, add_zero]
    simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_left,
      partialX_formalTaylorAlong_base]
    have hlhs :
        (∑ k : Fin n,
          (formalTaylorAlong (m := m) hU hy_smooth hy_maps (D a k) (hD_smooth a k) *
              formalTaylorAlong hU hy_smooth hy_maps (coordDeriv k ρ)
                (contDiffOn_coordDeriv hU k hρ_smooth) +
            formalTaylorAlong hU hy_smooth hy_maps (coordDeriv k (D a k))
                (contDiffOn_coordDeriv hU k (hD_smooth a k)) *
              formalTaylorAlong hU hy_smooth hy_maps ρ hρ_smooth)) =
        formalTaylorAlong (m := m) hU hy_smooth hy_maps
          (fun z ↦ ∑ k : Fin n, (D a k z * coordDeriv k ρ z + coordDeriv k (D a k) z * ρ z))
          (ContDiffOn.sum fun k _ ↦
            ((hD_smooth a k).mul (contDiffOn_coordDeriv hU k hρ_smooth)).add
              ((contDiffOn_coordDeriv hU k (hD_smooth a k)).mul hρ_smooth)) := by
      rw [formalTaylorAlong_sum Finset.univ hU hy_smooth hy_maps fun k ↦
        ((hD_smooth a k).mul (contDiffOn_coordDeriv hU k hρ_smooth)).add
          ((contDiffOn_coordDeriv hU k (hD_smooth a k)).mul hρ_smooth)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← formalTaylorAlong_mul, ← formalTaylorAlong_mul, ← formalTaylorAlong_add]
      rfl
    rw [hlhs, formalTaylorAlong_congr hU hy_smooth hy_maps _ contDiffOn_const (hρ_inv a),
      formalTaylorAlong_zero]
  have hg_ser : IsInvariantDensity D_ser g_ser := hdens hg_smooth hg_inv
  have hg₀_ser : IsInvariantDensity D_ser g₀_ser := hdens hg₀_smooth hg₀_inv
  have hφ_inX : ∀ a, IsFormalPowerSeriesInX (φ_ser a) := fun a ↦
    (isFormalPowerSeriesInBaseX_formalTaylorParamAlong hI hU hy_smooth hy_maps _ (hφ_smooth a)).inX
  have hBoson := saddle_boson_mem_filtrationSubmodule_three hI hU hy_smooth hy_maps hf_smooth
    hφ_smooth hφ_zero hdf_zero
  have hGhost := saddle_ghost_mem_filtrationSubmodule_one hI hU hy_smooth hy_maps hD_smooth
    hφ_smooth
  let W : Fin n → FormalBRSTSeries (SmoothComplexOn I) n m :=
    saddleVelocitySeries hI hy_smooth
  have hW : ∀ k, IsFormalPowerSeriesInBaseX (W k) :=
    isFormalPowerSeriesInBaseX_saddleVelocitySeries hI hy_smooth
  have hdf_chain :
      seriesDeriv (smoothDeriv hI) f_ser =
        ∑ k : Fin n, W k * partialX (Fin.castAdd m k) f_ser :=
    seriesDeriv_formalTaylorAlong hI hU hy_smooth hy_maps hf_smooth
  have hdg_chain : ∀ {ρ : (Fin n → ℝ) → ℝ} (hρ_smooth : ContDiffOn ℝ ∞ ρ U),
      seriesDeriv (smoothDeriv hI) (formalTaylorAlong (m := m) hU hy_smooth hy_maps ρ hρ_smooth) =
        ∑ k : Fin n,
          partialX (Fin.castAdd m k)
            (W k * formalTaylorAlong (m := m) hU hy_smooth hy_maps ρ hρ_smooth) := by
    intro ρ hρ_smooth
    rw [seriesDeriv_formalTaylorAlong hI hU hy_smooth hy_maps hρ_smooth]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialX_mul, partialX_saddleVelocitySeries, zero_mul, zero_add]
  have hdD_chain : ∀ (a : Fin m) (j : Fin n),
      seriesDeriv (smoothDeriv hI) (D_ser a (Fin.castAdd m j)) =
        ∑ k : Fin n,
          (W k * partialX (Fin.castAdd m k) (D_ser a (Fin.castAdd m j)) -
            D_ser a (Fin.castAdd m k) * partialX (Fin.castAdd m k) (W j)) := by
    intro a j
    simp only [D_ser, saddleVectorFieldSeries, Fin.addCases_left]
    rw [seriesDeriv_formalTaylorAlong hI hU hy_smooth hy_maps (hD_smooth a j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialX_saddleVelocitySeries, mul_zero, sub_zero]
  have hmain_g := smooth_algebraic_gauge_fixing_independence hI hB hBdet hPdet hLie_ser hD_bos
    hD_lam hAct hf_ser hφ_inX hBoson hGhost hg_ser hW hdf_chain (hdg_chain hg_smooth) hdD_chain
  have hmain_g₀ := smooth_algebraic_gauge_fixing_independence hI hB hBdet hPdet hLie_ser hD_bos
    hD_lam hAct hf_ser hφ_inX hBoson hGhost hg₀_ser hW hdf_chain (hdg_chain hg₀_smooth) hdD_chain
  exact seriesDeriv_mul_inv_eq_zero_of_proportional (smoothDeriv hI) hZ₀ hmain_g hmain_g₀

/-- **Theorem 5.11 denominator invertibility** (`deformation theorem 1`): stationary saddle
$\tilde{y}_t \equiv 0 \in U$. -/
theorem isUnit_fixed_saddle_denominator {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (h0U : (0 : Fin n → ℝ) ∈ U)
    {D : Fin m → Fin n → (Fin n → ℝ) → ℝ} (hD_smooth : ∀ a k, ContDiffOn ℝ ∞ (D a k) U)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    {g₀ : (Fin n → ℝ) → ℝ} (hg₀_smooth : ContDiffOn ℝ ∞ g₀ U)
    (hg₀_ne : g₀ 0 ≠ 0)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ a, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t a z) (I ×ˢ U))
    (hφ_zero : ∀ t ∈ I, ∀ a : Fin m, φ t a 0 = 0)
    (hdf_zero : ∀ k : Fin n, coordDeriv k f 0 = 0) :
    let h0_maps : Set.MapsTo (fun _ : ℝ ↦ (0 : Fin n → ℝ)) I U := fun _ _ ↦ h0U
    let B := saddleBlockMatrix hI hU contDiffOn_const h0_maps hf_smooth hφ_smooth
    let P := saddleFPMatrix hI hU contDiffOn_const h0_maps hD_smooth hφ_smooth
    let A₀ := saddleCriticalValue contDiffOn_const h0_maps hf_smooth
    let D_ser := saddleVectorFieldSeries hU contDiffOn_const h0_maps hD_smooth
    let f_ser := formalTaylorAlong (m := m) hU contDiffOn_const h0_maps f hf_smooth
    let g₀_ser := formalTaylorAlong (m := m) hU contDiffOn_const h0_maps g₀ hg₀_smooth
    let φ_ser := fun a ↦ formalTaylorParamAlong (m := m) hI hU contDiffOn_const h0_maps (φ · a)
      (hφ_smooth a)
    IsUnit
      (wickExpectation B P
        (expSeries (iOverHFaddeevPopovIntAction f_ser φ_ser (faddeevPopovOp D_ser φ_ser) A₀ B P) *
          g₀_ser)) :=
  isUnit_moving_saddle_denominator hI hU contDiffOn_const (fun _ _ ↦ h0U) hD_smooth hf_smooth
    hg₀_smooth (fun _ _ ↦ hg₀_ne) hφ_smooth hφ_zero (fun _ _ ↦ hdf_zero)

/-- **Theorem 5.11 (`deformation theorem 1`, fixed-saddle gauge-fixing independence)**:
Stationary saddle specialization $\tilde{y}_t \equiv 0 \in U$ of Theorem 5.12: when $0 \in U$,
$\phi_t(0) = 0$ and $df(0) = 0$ for all $t \in I$, $g_0(0) \ne 0$, and the block matrices $B(t)$
and $P(t)$ at $x = 0$ are invertible for all $t \in I$, identifying $f, g, g_0, D_a^k, \phi_t^a$
with their formal Taylor series at $0$ gives
$$\frac{\partial}{\partial t} \left(
  \frac{\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g \rangle_{B, P}}
       {\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g_0 \rangle_{B, P}}
\right) = 0.$$ -/
theorem gauge_fixing_independence_fixed_saddle {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (h0U : (0 : Fin n → ℝ) ∈ U)
    {fStruct : Fin m → Fin m → Fin m → ℝ} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin n → (Fin n → ℝ) → ℝ} (hD_smooth : ∀ a k, ContDiffOn ℝ ∞ (D a k) U)
    (hBracket : ∀ (a b : Fin m) (l : Fin n), ∀ z ∈ U,
      (∑ k : Fin n, (D a k z * coordDeriv k (D b l) z - D b k z * coordDeriv k (D a l) z)) =
        ∑ c : Fin m, fStruct a b c * D c l z)
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f U)
    (hf_inv : ∀ (a : Fin m), ∀ z ∈ U, ∑ k : Fin n, D a k z * coordDeriv k f z = 0)
    {g g₀ : (Fin n → ℝ) → ℝ}
    (hg_smooth : ContDiffOn ℝ ∞ g U)
    (hg_inv : ∀ (a : Fin m), ∀ z ∈ U,
      ∑ k : Fin n, (D a k z * coordDeriv k g z + coordDeriv k (D a k) z * g z) = 0)
    (hg₀_smooth : ContDiffOn ℝ ∞ g₀ U)
    (hg₀_inv : ∀ (a : Fin m), ∀ z ∈ U,
      ∑ k : Fin n, (D a k z * coordDeriv k g₀ z + coordDeriv k (D a k) z * g₀ z) = 0)
    (hg₀_ne : g₀ 0 ≠ 0)
    {φ : ℝ → Fin m → (Fin n → ℝ) → ℝ}
    (hφ_smooth : ∀ a, ContDiffOn ℝ ∞ (Function.uncurry fun t z ↦ φ t a z) (I ×ˢ U))
    (hφ_zero : ∀ t ∈ I, ∀ a : Fin m, φ t a 0 = 0)
    (hdf_zero : ∀ k : Fin n, coordDeriv k f 0 = 0)
    (hB_inv : ∀ t ∈ I, IsUnit (saddleRealBlockMatrix f φ (fun _ ↦ 0) t).det)
    (hP_inv : ∀ t ∈ I, IsUnit (saddleRealFPMatrix D φ (fun _ ↦ 0) t).det) :
    let h0_maps : Set.MapsTo (fun _ : ℝ ↦ (0 : Fin n → ℝ)) I U := fun _ _ ↦ h0U
    let B := saddleBlockMatrix hI hU contDiffOn_const h0_maps hf_smooth hφ_smooth
    let P := saddleFPMatrix hI hU contDiffOn_const h0_maps hD_smooth hφ_smooth
    let A₀ := saddleCriticalValue contDiffOn_const h0_maps hf_smooth
    let D_ser := saddleVectorFieldSeries hU contDiffOn_const h0_maps hD_smooth
    let f_ser := formalTaylorAlong (m := m) hU contDiffOn_const h0_maps f hf_smooth
    let g_ser := formalTaylorAlong (m := m) hU contDiffOn_const h0_maps g hg_smooth
    let φ_ser := fun a ↦ formalTaylorParamAlong (m := m) hI hU contDiffOn_const h0_maps (φ · a)
      (hφ_smooth a)
    let Sint := iOverHFaddeevPopovIntAction f_ser φ_ser (faddeevPopovOp D_ser φ_ser) A₀ B P
    let hZ₀ := isUnit_fixed_saddle_denominator hI hU h0U hD_smooth hf_smooth hg₀_smooth hg₀_ne
      hφ_smooth hφ_zero hdf_zero
    seriesDeriv (smoothDeriv hI)
      (wickExpectation B P (expSeries Sint * g_ser) *
        (↑hZ₀.unit⁻¹ : LaurentPowerSeries (SmoothComplexOn I))) = 0 :=
  gauge_fixing_independence_moving_saddle hI hU contDiffOn_const (fun _ _ ↦ h0U) hLie hD_smooth
    hBracket hf_smooth hf_inv hg_smooth hg_inv hg₀_smooth hg₀_inv (fun _ _ ↦ hg₀_ne) hφ_smooth
    hφ_zero (fun _ _ ↦ hdf_zero) hB_inv hP_inv

end SaddleDeformationTheorems

end Papers.arxiv_2609_05872
