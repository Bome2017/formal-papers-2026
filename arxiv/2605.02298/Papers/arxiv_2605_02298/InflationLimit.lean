module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Permuton.BrownianSeparable
public import PaperLib.Probability.Permuton.OrderFunction
public import Papers.arxiv_2605_02298.Defs
public import Papers.arxiv_2605_02298.FractalGrid

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Real

/-!
# Uniform Permutation Inflation, Limit Bijections, and Claim 5.2

This module constructs the uniform permutation inflation operator `permInflation` and the iterated
inflation limit theory used in Section 5 (`\label{sec:regular_approx}`) of Balázs Maga,
*On the approximation of permutons* (`arXiv:2605.02298v1`):

1. **Uniform permutation inflation (`permInflation`)**:
   - `permInflation π τ` defines $\pi[\tau, \tau, \dots, \tau] \in \mathrm{Sym}(M \cdot n)$ for
     $\pi \in \mathrm{Sym}(M)$ and $\tau \in \mathrm{Sym}(n)$, matching the lexicographic
     base-square embedding `(i, j) ↦ j + n * i` and `(π i, τ j) ↦ τ j + n * π i`.
   - `empiricalPermuton_permInflation` proves that
     $\widehat{\pi[\tau, \dots, \tau]} = \mathrm{rescaledPermuton}\,\pi\,(\lambda \_,\,
     \widehat{\tau})$ as permutons, and `support_empiricalPermuton_permInflation_subset`
     establishes the nested support inclusion
     $\mathrm{supp}\,\widehat{\pi[\tau, \dots, \tau]} \subseteq \mathrm{supp}\,\widehat{\pi}$.
2. **Iterated inflation sequence and limit bijection (`iteratedInflation`)**:
   - Given `τ : ∀ k, Equiv.Perm (Fin (ns k))` with `1 ≤ ns k`, `iteratedInflation ns τ k` builds
     $\pi_k \in \mathrm{Sym}(N_k)$ inductively
     ($\pi_0 = 1$, $\pi_{k+1} = \pi_k[\tau_k, \dots, \tau_k]$).
   - `iteratedInflation_empiricalPermuton_mem_permFamily` shows $\widehat{\pi_{k+1}} \in
     \mathrm{Perm}(\pi_k)$ and `support_iteratedInflation_succ_subset` shows nested supports
     $\mathrm{supp}\,\widehat{\pi_{k+1}} \subseteq \mathrm{supp}\,\widehat{\pi_k}$.
   - `iteratedInflationLimitFun` constructs the almost-everywhere defined limit function
     $f : \mathbb{R} \to \mathbb{R}$ via nested vertical base-square intervals on `[0, 1)`, proving
     `isAEMeasurePreservingBijection_iteratedInflationLimitFun`
     (`ProbabilityTheory.IsAEMeasurePreservingBijection f`), weak convergence
     `tendsto_empiricalPermuton_iteratedInflation` ($\widehat{\pi_k} \to \mu_f$), and support
     containment inside $\bigcap_k \mathrm{supp}\,\widehat{\pi_k}$
     (`graph_iteratedInflationLimitFun_subset_iInter_support`).
3. **Claim 5.2 (`claim_controlled_growth_holder`)**:
   - Under `StrictMono ns`, `2 ≤ ns 0`, `0 < α < 1`, and $N_{k+1}^\alpha \le \beta N_k$,
     `iteratedInflationLimitFun ns τ` is $\alpha$-Hölder at every point $x \in F_{k_0, r}$ (with
     $0 < r < 1 / 2$), hence on the dense Hausdorff-dimension-$1$ set $\bigcup_{k_0} F_{k_0, r}$.

## Main declarations

* `Papers.«arxiv-2605.02298».permInflation`,
  `Papers.«arxiv-2605.02298».empiricalPermuton_permInflation`,
  `Papers.«arxiv-2605.02298».support_empiricalPermuton_permInflation_subset`.
* `Papers.«arxiv-2605.02298».iteratedInflation`,
  `Papers.«arxiv-2605.02298».support_iteratedInflation_succ_subset`,
  `Papers.«arxiv-2605.02298».iteratedInflationLimitFun`,
  `Papers.«arxiv-2605.02298».measurePreserving_iteratedInflationLimitFun`,
  `Papers.«arxiv-2605.02298».isAEMeasurePreservingBijection_iteratedInflationLimitFun`,
  `Papers.«arxiv-2605.02298».tendsto_empiricalPermuton_iteratedInflation`,
  `Papers.«arxiv-2605.02298».graph_iteratedInflationLimitFun_subset_iInter_support`.
* `Papers.«arxiv-2605.02298».IsPointwiseHolderAt`,
  `Papers.«arxiv-2605.02298».claim_controlled_growth_holder`,
  `Papers.«arxiv-2605.02298».exists_dense_dimH_one_holder_iteratedInflation`.

## Source correspondence

Corresponds to Section 5 (`\label{sec:regular_approx}`) of `arXiv:2605.02298v1`:
* Uniform permutation inflation $\pi_{k-1}[\tau_k, \dots, \tau_k]$ and limit bijection $f$:
  `permInflation`, `iteratedInflation`, `iteratedInflationLimitFun`,
  `isAEMeasurePreservingBijection_iteratedInflationLimitFun`,
  `tendsto_empiricalPermuton_iteratedInflation`.
* Claim 5.2 (`\label{claim:controlled_growth_holder}`):
  `claim_controlled_growth_holder`, `exists_dense_dimH_one_holder_iteratedInflation`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2605_02298

/-! ### 1. Uniform Permutation Inflation `π[τ, …, τ]` and Support Nesting -/

private lemma finset_sum_measure_apply_inf {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- Uniform permutation inflation `π[τ, τ, …, τ] : Equiv.Perm (Fin (M * n))` replacing each
entry `(i, π i)` of `π : Equiv.Perm (Fin M)` by a copy of `τ : Equiv.Perm (Fin n)`. -/
def permInflation {M n : ℕ} (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (M * n)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr π τ).trans finProdFinEquiv)

/-- Definitional unfolding of `permInflation`. -/
theorem permInflation_def {M n : ℕ} (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n)) :
    permInflation π τ = finProdFinEquiv.symm.trans ((Equiv.prodCongr π τ).trans finProdFinEquiv) :=
  rfl

/-- Explicit application formula for `permInflation π τ` on `finProdFinEquiv (i, j)`. -/
@[simp, grind =]
theorem permInflation_apply_finProdFinEquiv {M n : ℕ} (π : Equiv.Perm (Fin M))
    (τ : Equiv.Perm (Fin n)) (i : Fin M) (j : Fin n) :
    permInflation π τ (finProdFinEquiv (i, j)) = finProdFinEquiv (π i, τ j) := by
  simp [permInflation_def]

/-- Quotient formula for `permInflation π τ k`. -/
theorem divNat_permInflation {M n : ℕ} (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n))
    (k : Fin (M * n)) :
    (permInflation π τ k).divNat = π k.divNat := by
  have h : permInflation π τ k = finProdFinEquiv (π k.divNat, τ k.modNat) := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
    simp [permInflation_def]
  rw [h]
  exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)

/-- Remainder formula for `permInflation π τ k`. -/
theorem modNat_permInflation {M n : ℕ} (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n))
    (k : Fin (M * n)) :
    (permInflation π τ k).modNat = τ k.modNat := by
  have h : permInflation π τ k = finProdFinEquiv (π k.divNat, τ k.modNat) := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
    simp [permInflation_def]
  rw [h]
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)

/-- Numerical formula `(permInflation π τ k).1 = (τ k.modNat).1 + n * (π k.divNat).1`. -/
theorem val_permInflation {M n : ℕ} (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n))
    (k : Fin (M * n)) :
    (permInflation π τ k).1 = (τ k.modNat).1 + n * (π k.divNat).1 := by
  have h : permInflation π τ k = finProdFinEquiv (π k.divNat, τ k.modNat) := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
    simp [permInflation_def]
  rw [h]
  rfl

private lemma empiricalCell_sub_eq_affine {M n : ℕ} [NeZero M] [NeZero n]
    (i : Fin M) (j : Fin n) (a : Fin M) (b : Fin n) :
    empiricalCell (M * n) (finProdFinEquiv (i, j)) (finProdFinEquiv (a, b)) =
      (fun p : ℝ × ℝ ↦ (((i : ℝ) + p.1) / (M : ℝ), ((a : ℝ) + p.2) / (M : ℝ))) ''
        empiricalCell n j b := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hIcc : ∀ (u : Fin M) (v : Fin n),
      (fun t : ℝ ↦ ((u : ℝ) + t) / (M : ℝ)) ''
          Set.Icc ((v : ℝ) / (n : ℝ)) (((v : ℝ) + 1) / (n : ℝ)) =
        Set.Icc (((finProdFinEquiv (u, v) : Fin (M * n)) : ℝ) / ((M * n : ℕ) : ℝ))
          ((((finProdFinEquiv (u, v) : Fin (M * n)) : ℝ) + 1) / ((M * n : ℕ) : ℝ)) := by
    intro u v
    have hval : ((finProdFinEquiv (u, v) : Fin (M * n)) : ℝ) =
        (v : ℝ) + (n : ℝ) * (u : ℝ) := by
      change (((v.1 + n * u.1 : ℕ) : ℝ)) = (v : ℝ) + (n : ℝ) * (u : ℝ)
      push_cast; ring
    rw [hval]
    ext x
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hM_pos hn_pos) hM_pos,
        div_le_div_iff₀ hM_pos (mul_pos hM_pos hn_pos)]
      have h1 : (v : ℝ) ≤ t * (n : ℝ) := (div_le_iff₀ hn_pos).mp ht1
      have h2 : t * (n : ℝ) ≤ (v : ℝ) + 1 := (le_div_iff₀ hn_pos).mp ht2
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ⟨hx1, hx2⟩
      refine ⟨(M : ℝ) * x - (u : ℝ), ?_, ?_⟩
      · rw [le_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
        rw [Nat.cast_mul] at hx1 hx2
        have h1 : (v : ℝ) + (n : ℝ) * (u : ℝ) ≤ x * ((M : ℝ) * (n : ℝ)) :=
          (div_le_iff₀ (mul_pos hM_pos hn_pos)).mp hx1
        have h2 : x * ((M : ℝ) * (n : ℝ)) ≤ (v : ℝ) + (n : ℝ) * (u : ℝ) + 1 :=
          (le_div_iff₀ (mul_pos hM_pos hn_pos)).mp hx2
        exact ⟨by nlinarith, by nlinarith⟩
      · field_simp [hM_ne]; ring
  rw [empiricalCell_def, empiricalCell_def]
  ext ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_image, Prod.exists]
  constructor
  · intro ⟨hx, hy⟩
    have hx_im : x ∈ (fun t : ℝ ↦ ((i : ℝ) + t) / (M : ℝ)) ''
        Set.Icc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)) := by
      rw [hIcc i j]; exact hx
    have hy_im : y ∈ (fun t : ℝ ↦ ((a : ℝ) + t) / (M : ℝ)) ''
        Set.Icc ((b : ℝ) / (n : ℝ)) (((b : ℝ) + 1) / (n : ℝ)) := by
      rw [hIcc a b]; exact hy
    rcases hx_im with ⟨t₁, ht₁, rfl⟩
    rcases hy_im with ⟨t₂, ht₂, rfl⟩
    exact ⟨t₁, t₂, ⟨ht₁, ht₂⟩, rfl⟩
  · rintro ⟨t₁, t₂, ⟨ht₁, ht₂⟩, hxy⟩
    rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hIcc i j]; exact ⟨t₁, ht₁, rfl⟩
    · rw [← hIcc a b]; exact ⟨t₂, ht₂, rfl⟩

private lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf, ih]

/-- The empirical permuton of `permInflation π τ` coincides with placing copies of
`empiricalPermuton τ` inside the base squares of `π`. -/
theorem empiricalPermuton_permInflation {M n : ℕ} [NeZero M] [NeZero n]
    (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n)) :
    empiricalPermuton (permInflation π τ) =
      rescaledPermuton π (fun _ ↦ empiricalPermuton τ) := by
  have _ : NeZero (M * n) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne n)⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine Permuton.ext ?_
  rw [toMeasure_empiricalPermuton, toMeasure_rescaledPermuton,
    empiricalPermutonMeasure_def, rescaledPermMeasure_def]
  have hsum_split :
      (∑ k : Fin (M * n),
        ENNReal.ofReal ((M * n : ℕ) : ℝ) •
          volume.restrict (empiricalCell (M * n) k (permInflation π τ k))) =
      ∑ i : Fin M, ∑ j : Fin n,
        ENNReal.ofReal ((M * n : ℕ) : ℝ) •
          volume.restrict
            (empiricalCell (M * n) (finProdFinEquiv (i, j))
              (finProdFinEquiv (π i, τ j))) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [permInflation_apply_finProdFinEquiv]
  rw [hsum_split]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (((i : ℝ) + p.1) / (M : ℝ), ((π i : ℝ) + p.2) / (M : ℝ))
  have hm_f : Measurable f := by fun_prop
  rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_def,
    map_finset_sum_measure Finset.univ _ hm_f]
  have hterm_eq : ∀ j : Fin n,
      ENNReal.ofReal ((M * n : ℕ) : ℝ) •
        volume.restrict (empiricalCell (M * n) (finProdFinEquiv (i, j))
          (finProdFinEquiv (π i, τ j))) =
      ENNReal.ofReal (M : ℝ)⁻¹ •
        (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n j (τ j))).map f := fun j ↦ by
    have hvol_map :
        (volume.restrict (empiricalCell n j (τ j))).map f =
          ENNReal.ofReal ((M : ℝ) ^ 2) •
            volume.restrict (empiricalCell (M * n) (finProdFinEquiv (i, j))
              (finProdFinEquiv (π i, τ j))) := by
      have hf_eq : f = fun p : ℝ × ℝ ↦
          ((M : ℝ)⁻¹ * p.1 + (i : ℝ) / (M : ℝ), (M : ℝ)⁻¹ * p.2 + (π i : ℝ) / (M : ℝ)) := by
        ext p <;> dsimp [f] <;> field_simp [hM_ne] <;> ring
      have hmap_vol : (volume : Measure (ℝ × ℝ)).map f =
          ENNReal.ofReal ((M : ℝ) ^ 2) • (volume : Measure (ℝ × ℝ)) := by
        have hf_prod : f = Prod.map
            (fun x ↦ (M : ℝ)⁻¹ * x + (i : ℝ) / (M : ℝ))
            (fun y ↦ (M : ℝ)⁻¹ * y + (π i : ℝ) / (M : ℝ)) := by
          ext p <;> simp [hf_eq]
        rw [hf_prod, Measure.volume_eq_prod,
          ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          TauCeti.map_volume_mul_add (inv_ne_zero hM_ne),
          TauCeti.map_volume_mul_add (inv_ne_zero hM_ne),
          inv_inv, abs_of_pos hM_pos, Measure.prod_smul_left, Measure.prod_smul_right,
          smul_smul, ← ENNReal.ofReal_mul hM_pos.le, sq]
      ext s hs
      rw [Measure.map_apply hm_f hs, Measure.restrict_apply (hs.preimage hm_f), smul_apply,
        smul_eq_mul, Measure.restrict_apply hs]
      have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ by
        rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
        dsimp [f] at h1 h2
        have h1' : p₁.1 = p₂.1 := by
          have := (div_left_inj₀ hM_ne).mp h1
          linarith
        have h2' : p₁.2 = p₂.2 := by
          have := (div_left_inj₀ hM_ne).mp h2
          linarith
        exact Prod.ext h1' h2'
      have hpre_eq : f ⁻¹' s ∩ empiricalCell n j (τ j) =
          f ⁻¹' (s ∩ empiricalCell (M * n) (finProdFinEquiv (i, j))
            (finProdFinEquiv (π i, τ j))) := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_preimage, and_congr_right_iff]
        intro _
        rw [empiricalCell_sub_eq_affine i j (π i) (τ j)]
        exact hf_inj.mem_set_image.symm
      rw [hpre_eq, ← Measure.map_apply hm_f
        (hs.inter (measurableSet_empiricalCell _ _ _)), hmap_vol, smul_apply, smul_eq_mul]
    have hmap_smul : (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n j (τ j))).map f =
        ENNReal.ofReal (n : ℝ) • (volume.restrict (empiricalCell n j (τ j))).map f := by
      ext s hs
      rw [Measure.map_apply hm_f hs, smul_apply, smul_apply, Measure.map_apply hm_f hs]
    rw [hmap_smul, hvol_map, smul_smul, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.cast_mul, sq]
    field_simp [hM_ne, hn_ne]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm_eq j]
  ext s hs
  rw [finset_sum_measure_apply_inf, smul_apply, smul_eq_mul, finset_sum_measure_apply_inf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul]

/-- `empiricalPermuton (permInflation π τ)` belongs to `PermFamily π`. -/
theorem empiricalPermuton_permInflation_mem_permFamily {M n : ℕ} [NeZero M] [NeZero n]
    (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n)) :
    empiricalPermuton (permInflation π τ) ∈ PermFamily π := by
  rw [empiricalPermuton_permInflation]
  exact rescaledPermuton_mem_permFamily π _

private lemma iUnion_empiricalCell_eq_support {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (⋃ i : Fin n, empiricalCell n i (σ i)) = (empiricalPermuton σ).toMeasure.support := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hcl : IsClosed (⋃ i : Fin n, empiricalCell n i (σ i)) := by
    refine isClosed_iUnion_of_finite fun i ↦ ?_
    rw [empiricalCell_def]
    exact isClosed_Icc.prod isClosed_Icc
  have hnull : (empiricalPermuton σ).toMeasure (⋃ i : Fin n, empiricalCell n i (σ i))ᶜ = 0 := by
    rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_def, finset_sum_measure_apply_inf]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.compl
      (MeasurableSet.iUnion fun j ↦ measurableSet_empiricalCell n j (σ j)))]
    have hemp : (⋃ j : Fin n, empiricalCell n j (σ j))ᶜ ∩ empiricalCell n i (σ i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun p ⟨hc, hi⟩ ↦ hc (Set.mem_iUnion.mpr ⟨i, hi⟩)
    rw [hemp, measure_empty, mul_zero]
  refine Subset.antisymm ?_ (Measure.support_subset_of_isClosed hcl hnull)
  intro p hp
  rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
  rw [Measure.support_eq_forall_isOpen]
  intro U hpU hU_open
  have hvol_pos : 0 < volume (U ∩ empiricalCell n i (σ i)) := by
    have hnhds : U ∈ 𝓝 p := hU_open.mem_nhds hpU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let len := min (δ / 2) (1 / (2 * (n : ℝ)))
    have hlen_pos : 0 < len := lt_min (half_pos hδ_pos) (by positivity)
    let x0 := ((i : ℝ) / (n : ℝ))
    let x1 := (((i : ℝ) + 1) / (n : ℝ))
    let y0 := ((σ i : ℝ) / (n : ℝ))
    let y1 := (((σ i : ℝ) + 1) / (n : ℝ))
    have hx_sub : x1 - x0 = 1 / (n : ℝ) := by
      dsimp [x0, x1]; have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hne]; ring
    have hy_sub : y1 - y0 = 1 / (n : ℝ) := by
      dsimp [y0, y1]; have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hne]; ring
    rw [empiricalCell_def, Set.mem_prod] at hi
    rcases hi with ⟨hpx, hpy⟩
    rw [Set.mem_Icc] at hpx hpy
    let ax := if p.1 - len < x0 then x0 else p.1 - len
    let bx := if p.1 - len < x0 then x0 + len else p.1
    let ay := if p.2 - len < y0 then y0 else p.2 - len
    let by_ := if p.2 - len < y0 then y0 + len else p.2
    have hax_bx : ax < bx := by
      dsimp [ax, bx]; split_ifs <;> linarith
    have hay_by : ay < by_ := by
      dsimp [ay, by_]; split_ifs <;> linarith
    have hsub_rect : Set.Ioo ax bx ×ˢ Set.Ioo ay by_ ⊆ U ∩ empiricalCell n i (σ i) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hlen_le_n : len ≤ 1 / (n : ℝ) := by
        refine (min_le_right _ _).trans ?_
        exact div_le_div_of_nonneg_left zero_le_one hn_pos (by linarith)
      have hlen_half : len ≤ δ / 2 := min_le_left _ _
      have hu_cell : u ∈ Set.Icc x0 x1 := by
        dsimp [ax, bx] at hu
        split_ifs at hu with h
        · exact ⟨hu.1.le, hu.2.le.trans (by linarith [hx_sub])⟩
        · exact ⟨(not_lt.mp h).trans hu.1.le, hu.2.le.trans hpx.2⟩
      have hv_cell : v ∈ Set.Icc y0 y1 := by
        dsimp [ay, by_] at hv
        split_ifs at hv with h
        · exact ⟨hv.1.le, hv.2.le.trans (by linarith [hy_sub])⟩
        · exact ⟨(not_lt.mp h).trans hv.1.le, hv.2.le.trans hpy.2⟩
      have hu_dist : |u - p.1| < δ := by
        dsimp [ax, bx] at hu
        split_ifs at hu with h
        · exact abs_lt.mpr ⟨by linarith [hpx.1, hu.1, hlen_half, hδ_pos],
            by linarith [hu.2, hlen_half, hδ_pos]⟩
        · exact abs_lt.mpr ⟨by linarith [hu.1, hlen_half, hδ_pos],
            by linarith [hu.2, hlen_half, hδ_pos]⟩
      have hv_dist : |v - p.2| < δ := by
        dsimp [ay, by_] at hv
        split_ifs at hv with h
        · exact abs_lt.mpr ⟨by linarith [hpy.1, hv.1, hlen_half, hδ_pos],
            by linarith [hv.2, hlen_half, hδ_pos]⟩
        · exact abs_lt.mpr ⟨by linarith [hv.1, hlen_half, hδ_pos],
            by linarith [hv.2, hlen_half, hδ_pos]⟩
      have hdist : dist (u, v) p < δ :=
        max_lt_iff.mpr ⟨by simpa [Real.dist_eq] using hu_dist,
          by simpa [Real.dist_eq] using hv_dist⟩
      exact ⟨hball hdist, by rw [empiricalCell_def]; exact ⟨hu_cell, hv_cell⟩⟩
    have hrect_pos : 0 < volume (Set.Ioo ax bx ×ˢ Set.Ioo ay by_) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hax_bx)).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hay_by)).ne'
    exact hrect_pos.trans_le (measure_mono hsub_rect)
  rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_def, finset_sum_measure_apply_inf]
  have hi_pos :
      0 < (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n i (σ i))) U := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hU_open.measurableSet]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hn_pos).ne' hvol_pos.ne'
  refine hi_pos.trans_le (Finset.single_le_sum (f := fun j : Fin n ↦
      (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n j (σ j))) U)
    (fun _ _ ↦ bot_le) (Finset.mem_univ i))

/-- Exact support formula for `empiricalPermuton σ` as the finite union of closed base squares. -/
theorem support_empiricalPermuton {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (empiricalPermuton σ).toMeasure.support = ⋃ i : Fin n, empiricalCell n i (σ i) :=
  (iUnion_empiricalCell_eq_support σ).symm

/-- **Nested support inclusion**:
`supp (empiricalPermuton (permInflation π τ)) ⊆ supp (empiricalPermuton π)`. -/
theorem support_empiricalPermuton_permInflation_subset {M n : ℕ} [NeZero M] [NeZero n]
    (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n)) :
    (empiricalPermuton (permInflation π τ)).toMeasure.support ⊆
      (empiricalPermuton π).toMeasure.support := by
  have _ : NeZero (M * n) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne n)⟩
  rw [support_empiricalPermuton, support_empiricalPermuton]
  intro p hp
  rcases Set.mem_iUnion.mp hp with ⟨k, hk⟩
  refine Set.mem_iUnion.mpr ⟨k.divNat, ?_⟩
  have hkn : k = finProdFinEquiv (k.divNat, k.modNat) := (finProdFinEquiv.apply_symm_apply k).symm
  have hpk : permInflation π τ k = finProdFinEquiv (π k.divNat, τ k.modNat) := by
    conv_lhs => rw [hkn]
    rw [permInflation_apply_finProdFinEquiv]
  have hk' : p ∈ empiricalCell (M * n) (finProdFinEquiv (k.divNat, k.modNat))
      (finProdFinEquiv (π k.divNat, τ k.modNat)) := by
    conv at hk => arg 1; arg 2; rw [hkn]
    conv at hk => arg 1; arg 3; rw [hpk]
    exact hk
  rw [empiricalCell_sub_eq_affine] at hk'
  rcases hk' with ⟨q, hq_mem, rfl⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hq01 : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    have hq_sub : empiricalCell n k.modNat (τ k.modNat) ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
      rw [empiricalCell_def]
      rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
      exact ⟨⟨le_trans (by positivity) ha1, ha2.trans ((div_le_one hn_pos).mpr
        (by exact_mod_cast Nat.succ_le_of_lt k.modNat.isLt))⟩,
        ⟨le_trans (by positivity) hb1, hb2.trans ((div_le_one hn_pos).mpr
          (by exact_mod_cast Nat.succ_le_of_lt (τ k.modNat).isLt))⟩⟩
    exact hq_sub hq_mem
  rw [empiricalCell_def]
  refine ⟨⟨div_le_div_of_nonneg_right (by linarith [hq01.1.1]) hM_pos.le,
      div_le_div_of_nonneg_right (by linarith [hq01.1.2]) hM_pos.le⟩,
    ⟨div_le_div_of_nonneg_right (by linarith [hq01.2.1]) hM_pos.le,
      div_le_div_of_nonneg_right (by linarith [hq01.2.2]) hM_pos.le⟩⟩

/-! ### 2. Iterated Uniform Inflations, Limit Bijection `f`, and Weak Convergence -/

/-- Iterated uniform permutation inflation sequence `π_k ∈ Equiv.Perm (Fin (gridMeshProd ns k))`,
with `π_0 = 1` and `π_{k + 1} = permInflation (π_k) (τ_k)`. -/
def iteratedInflation (ns : ℕ → ℕ) (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) :
    ∀ k : ℕ, Equiv.Perm (Fin (gridMeshProd ns k))
  | 0 => 1
  | k + 1 => permInflation (iteratedInflation ns τ k) (τ k)

/-- At level `0`, `iteratedInflation ns τ 0 = 1`. -/
@[simp]
theorem iteratedInflation_zero (ns : ℕ → ℕ) (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) :
    iteratedInflation ns τ 0 = 1 := rfl

/-- Step recursion for `iteratedInflation`. -/
@[simp]
theorem iteratedInflation_succ (ns : ℕ → ℕ) (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) :
    iteratedInflation ns τ (k + 1) = permInflation (iteratedInflation ns τ k) (τ k) := rfl

theorem neZero_gridMeshProd {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k) (k : ℕ) :
    NeZero (gridMeshProd ns k) :=
  ⟨(gridMeshProd_pos hns k).ne'⟩

/-- Every step of `iteratedInflation` lies in the `PermFamily` of the previous permutation. -/
theorem iteratedInflation_empiricalPermuton_mem_permFamily {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) :
    let _ : NeZero (gridMeshProd ns (k + 1)) := neZero_gridMeshProd hns (k + 1)
    let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
    empiricalPermuton (iteratedInflation ns τ (k + 1)) ∈
      PermFamily (iteratedInflation ns τ k) := by
  let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
  let _ : NeZero (ns k) := ⟨(Nat.pos_of_ne_zero (by have := hns k; omega)).ne'⟩
  let _ : NeZero (gridMeshProd ns (k + 1)) := neZero_gridMeshProd hns (k + 1)
  have h := empiricalPermuton_permInflation_mem_permFamily (iteratedInflation ns τ k) (τ k)
  exact h

/-- Nested support inclusions along the iterated inflation sequence:
`supp (empiricalPermuton (π_{k + 1})) ⊆ supp (empiricalPermuton (π_k))`. -/
theorem support_iteratedInflation_succ_subset {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) :
    let _ : NeZero (gridMeshProd ns (k + 1)) := neZero_gridMeshProd hns (k + 1)
    let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
    (empiricalPermuton (iteratedInflation ns τ (k + 1))).toMeasure.support ⊆
      (empiricalPermuton (iteratedInflation ns τ k)).toMeasure.support := by
  let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
  let _ : NeZero (ns k) := ⟨(Nat.pos_of_ne_zero (by have := hns k; omega)).ne'⟩
  let _ : NeZero (gridMeshProd ns (k + 1)) := neZero_gridMeshProd hns (k + 1)
  have h := support_empiricalPermuton_permInflation_subset (iteratedInflation ns τ k) (τ k)
  exact h

/-- Monotonicity of supports across arbitrary levels `k ≤ m`. -/
theorem support_iteratedInflation_subset_of_le {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) {k m : ℕ} (hkm : k ≤ m) :
    let _ : NeZero (gridMeshProd ns m) := neZero_gridMeshProd hns m
    let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
    (empiricalPermuton (iteratedInflation ns τ m)).toMeasure.support ⊆
      (empiricalPermuton (iteratedInflation ns τ k)).toMeasure.support := by
  induction hkm with
  | refl => exact Subset.rfl
  | step _ ih => exact (support_iteratedInflation_succ_subset hns τ _).trans ih

/-- Level-`k` horizontal grid index `floor(x * N_k)` clamped into `Fin (gridMeshProd ns k)`. -/
def iterXIdx (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k) (k : ℕ) (x : ℝ) :
    Fin (gridMeshProd ns k) :=
  ⟨min (gridMeshProd ns k - 1) ⌊x * (gridMeshProd ns k : ℝ)⌋₊, by
    have hpos := gridMeshProd_pos hns k; omega⟩

private lemma mem_gridInterval_iterXIdx {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ∈ gridInterval (gridMeshProd ns k) (iterXIdx ns hns k x) := by
  have hpos := gridMeshProd_pos hns k
  have hN_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) := Nat.cast_pos.mpr hpos
  rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
  · have hfl_lt : ⌊x * (gridMeshProd ns k : ℝ)⌋₊ < gridMeshProd ns k :=
      (Nat.floor_lt (mul_nonneg hx.1 hN_pos.le)).mpr (by nlinarith)
    have hmin : min (gridMeshProd ns k - 1) ⌊x * (gridMeshProd ns k : ℝ)⌋₊ =
        ⌊x * (gridMeshProd ns k : ℝ)⌋₊ := min_eq_right (by omega)
    rw [mem_gridInterval_iff]; dsimp [iterXIdx]; rw [hmin]
    exact ⟨(div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hx.1 hN_pos.le)),
      (le_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (x * (gridMeshProd ns k : ℝ))).le⟩
  · have hfl : ⌊(1 : ℝ) * (gridMeshProd ns k : ℝ)⌋₊ = gridMeshProd ns k := by
      rw [one_mul]; exact Nat.floor_natCast (gridMeshProd ns k)
    have hmin : min (gridMeshProd ns k - 1) ⌊(1 : ℝ) * (gridMeshProd ns k : ℝ)⌋₊ =
        gridMeshProd ns k - 1 := by rw [hfl]; omega
    rw [mem_gridInterval_iff]; dsimp [iterXIdx]; rw [hmin]
    have hcast : ((gridMeshProd ns k - 1 : ℕ) : ℝ) + 1 = (gridMeshProd ns k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hpos
    exact ⟨(div_le_one hN_pos).mpr (by linarith), by rw [hcast, div_self hN_pos.ne']⟩

/-- Level-`k` vertical grid index `π_k (iterXIdx ns hns k x)`. -/
def iterYIdx (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) (x : ℝ) : Fin (gridMeshProd ns k) :=
  iteratedInflation ns τ k (iterXIdx ns hns k x)

/-- Level-`k` left endpoint `J_k^-(x)` of the vertical interval above `x`. -/
def iterYLeft (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) (x : ℝ) : ℝ :=
  ((iterYIdx ns hns τ k x : ℝ)) / (gridMeshProd ns k : ℝ)

/-- Level-`k` right endpoint `J_k^+(x)` of the vertical interval above `x`. -/
def iterYRight (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) (x : ℝ) : ℝ :=
  ((iterYIdx ns hns τ k x : ℝ) + 1) / (gridMeshProd ns k : ℝ)

/-- Level-`k` base square `Q_k(x)` above `x`. -/
def iterBaseSquare (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) (x : ℝ) : Set (ℝ × ℝ) :=
  let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
  empiricalCell (gridMeshProd ns k) (iterXIdx ns hns k x) (iterYIdx ns hns τ k x)

private lemma iterXIdx_succ_divNat {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k) (k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (iterXIdx ns hns (k + 1) x).divNat = iterXIdx ns hns k x := by
  have hNk_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) :=
    Nat.cast_pos.mpr (gridMeshProd_pos hns k)
  have hnk_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (hns k)
  have hfl1 : ⌊x * (gridMeshProd ns k : ℝ)⌋₊ < gridMeshProd ns k :=
    (Nat.floor_lt (mul_nonneg hx.1 hNk_pos.le)).mpr (by nlinarith [hx.2])
  have hfl2 : ⌊x * ((gridMeshProd ns k * ns k : ℕ) : ℝ)⌋₊ < gridMeshProd ns k * ns k := by
    refine (Nat.floor_lt (mul_nonneg hx.1 (by positivity))).mpr ?_
    rw [Nat.cast_mul]
    exact mul_lt_of_lt_one_left (mul_pos hNk_pos hnk_pos) hx.2
  have hm1 : (iterXIdx ns hns k x).1 = ⌊x * (gridMeshProd ns k : ℝ)⌋₊ := by
    change min (gridMeshProd ns k - 1) ⌊x * (gridMeshProd ns k : ℝ)⌋₊ = _
    exact min_eq_right (Nat.le_sub_one_of_lt hfl1)
  have hm2 : (iterXIdx ns hns (k + 1) x).1 =
      ⌊x * ((gridMeshProd ns k : ℝ) * (ns k : ℝ))⌋₊ := by
    change min (gridMeshProd ns k * ns k - 1) ⌊x * ((gridMeshProd ns k * ns k : ℕ) : ℝ)⌋₊ = _
    rw [min_eq_right (Nat.le_sub_one_of_lt hfl2), Nat.cast_mul]
  apply Fin.ext
  change (iterXIdx ns hns (k + 1) x).1 / ns k = (iterXIdx ns hns k x).1
  rw [hm1, hm2, ← Nat.floor_div_natCast]
  congr 1; field_simp [hnk_pos.ne']

/-- Nesting of vertical intervals `J_{k+1}(x) ⊆ J_k(x)` for all `x ∈ [0, 1)`. -/
theorem iterYInterval_succ_subset {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    gridInterval (gridMeshProd ns (k + 1)) (iterYIdx ns hns τ (k + 1) x) ⊆
      gridInterval (gridMeshProd ns k) (iterYIdx ns hns τ k x) := by
  let idxX : Fin (gridMeshProd ns k * ns k) := iterXIdx ns hns (k + 1) x
  have hdiv : (iterYIdx ns hns τ (k + 1) x).divNat = iterYIdx ns hns τ k x := by
    have h1 : (permInflation (iteratedInflation ns τ k) (τ k) idxX).divNat =
        iteratedInflation ns τ k idxX.divNat := divNat_permInflation _ _ idxX
    exact h1.trans (congrArg (iteratedInflation ns τ k) (iterXIdx_succ_divNat hns k hx))
  simpa [hdiv] using gridInterval_mul_subset_divNat (iterYIdx ns hns τ (k + 1) x)

/-- Base squares `Q_k(x)` are nested for all `x ∈ [0, 1)`. -/
theorem iterBaseSquare_succ_subset {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    iterBaseSquare ns hns τ (k + 1) x ⊆ iterBaseSquare ns hns τ k x := by
  let _ : NeZero (gridMeshProd ns (k + 1)) := neZero_gridMeshProd hns (k + 1)
  let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
  have hX := gridInterval_mul_subset_divNat (iterXIdx ns hns (k + 1) x)
  rw [iterXIdx_succ_divNat hns k hx] at hX
  have hY := iterYInterval_succ_subset hns τ k hx
  intro ⟨u, v⟩ huv
  rw [iterBaseSquare, empiricalCell_def] at huv ⊢
  exact ⟨hX huv.1, hY huv.2⟩

private lemma measurable_iterXIdx (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k) (k : ℕ) :
    Measurable (iterXIdx ns hns k) := by
  intro s _
  have hpre : iterXIdx ns hns k ⁻¹' s = ⋃ q ∈ s, iterXIdx ns hns k ⁻¹' {q} := by ext x; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun q _ ↦ ?_
  have heq : iterXIdx ns hns k ⁻¹' {q} =
      {x : ℝ | min (gridMeshProd ns k - 1) ⌊x * (gridMeshProd ns k : ℝ)⌋₊ = q.1} := by
    ext x; simp [iterXIdx, Fin.ext_iff]
  rw [heq]
  exact (measurable_const.min (Nat.measurable_floor.comp
    (measurable_id.mul measurable_const))) (measurableSet_singleton q.1)

private lemma measurable_iterYIdx (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) :
    Measurable (iterYIdx ns hns τ k) :=
  (measurable_of_countable (iteratedInflation ns τ k)).comp (measurable_iterXIdx ns hns k)

private lemma measurable_iterYLeft (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (k : ℕ) :
    Measurable (iterYLeft ns hns τ k) := by
  have hm_val : Measurable (fun x : ℝ ↦ ((iterYIdx ns hns τ k x : Fin (gridMeshProd ns k)) : ℝ)) :=
    (measurable_of_countable (fun i : Fin (gridMeshProd ns k) ↦ (i : ℝ))).comp
      (measurable_iterYIdx ns hns τ k)
  exact hm_val.div_const (gridMeshProd ns k : ℝ)

/-- Almost-everywhere defined limit function `f(x) = sup_k J_k^-(x)` on `[0, 1)` (defaulting to
`0` outside `[0, 1)`). -/
def iteratedInflationLimitFun (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then ⨆ k : ℕ, iterYLeft ns hns τ k x else 0

/-- Definitional unfolding of `iteratedInflationLimitFun`. -/
theorem iteratedInflationLimitFun_def (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) (x : ℝ) :
    iteratedInflationLimitFun ns hns τ x =
      if x ∈ Set.Ico (0 : ℝ) 1 then ⨆ k : ℕ, iterYLeft ns hns τ k x else 0 := rfl

/-- Borel measurability of `iteratedInflationLimitFun`. -/
theorem measurable_iteratedInflationLimitFun (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) :
    Measurable (iteratedInflationLimitFun ns hns τ) :=
  Measurable.ite measurableSet_Ico
    (Measurable.iSup fun k ↦ measurable_iterYLeft ns hns τ k) measurable_const

/-- For every `x ∈ [0, 1)` and every level `k`, `f(x)` belongs to `J_k(x)` and `(x, f(x))`
belongs to the base square `Q_k(x)`. -/
theorem mem_iterBaseSquare_iteratedInflationLimitFun {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    iteratedInflationLimitFun ns hns τ x ∈
        gridInterval (gridMeshProd ns k) (iterYIdx ns hns τ k x) ∧
      (x, iteratedInflationLimitFun ns hns τ x) ∈ iterBaseSquare ns hns τ k x := by
  have hle : ∀ j, iterYLeft ns hns τ j x ≤ iterYRight ns hns τ j x := fun j ↦
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hstep : ∀ j,
      Set.Icc (iterYLeft ns hns τ (j + 1) x) (iterYRight ns hns τ (j + 1) x) ⊆
        Set.Icc (iterYLeft ns hns τ j x) (iterYRight ns hns τ j x) := fun j ↦
    iterYInterval_succ_subset hns τ j hx
  have hmono : ∀ j, iterYLeft ns hns τ j x ≤ iterYLeft ns hns τ (j + 1) x := fun j ↦
    (hstep j ⟨le_rfl, hle (j + 1)⟩).1
  have hanti : ∀ j, iterYRight ns hns τ (j + 1) x ≤ iterYRight ns hns τ j x := fun j ↦
    (hstep j ⟨hle (j + 1), le_rfl⟩).2
  have hsup_mem := Dynamics.iSup_mem_Icc_of_nested hle hmono hanti k
  have hf_eq : iteratedInflationLimitFun ns hns τ x = ⨆ j : ℕ, iterYLeft ns hns τ j x := by
    rw [iteratedInflationLimitFun_def, ite_eq_left_iff]; intro hnot; exact absurd hx hnot
  rw [hf_eq]
  refine ⟨hsup_mem, ?_⟩
  rw [iterBaseSquare, empiricalCell_def]
  exact ⟨mem_gridInterval_iterXIdx hns k ⟨hx.1, hx.2.le⟩, hsup_mem⟩

/-- For every `x ∈ [0, 1)`, `(x, f(x))` lies in `⋂_k supp (empiricalPermuton (π_k))`. -/
theorem graph_iteratedInflationLimitFun_subset_iInter_support {ns : ℕ → ℕ}
    (hns : ∀ k, 1 ≤ ns k) (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k)))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
    (x, iteratedInflationLimitFun ns hns τ x) ∈
      (empiricalPermuton (iteratedInflation ns τ k)).toMeasure.support := by
  intro _
  rw [support_empiricalPermuton]
  exact Set.mem_iUnion.mpr ⟨iterXIdx ns hns k x,
    (mem_iterBaseSquare_iteratedInflationLimitFun hns τ hx k).2⟩

theorem one_le_ns_of_strictMono {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (k : ℕ) : 1 ≤ ns k := by
  have : k + 1 ≤ ns k := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hns_mono (Nat.lt_succ_self k)))
  omega

private lemma gridMeshProd_ge_two_pow {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (k : ℕ) : 2 ^ k ≤ gridMeshProd ns k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk2 : 2 ≤ ns k := by
      rcases k with _ | k'
      · exact hns0
      · have h0lt := hns_mono (Nat.zero_lt_succ k')
        exact le_trans hns0 h0lt.le
    rw [gridMeshProd_succ, pow_succ]
    exact Nat.mul_le_mul ih hk2

private lemma iterXIdx_ne_eventually {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) (hxy : x ≠ y) :
    ∃ K : ℕ, ∀ k ≥ K,
      iterXIdx ns (one_le_ns_of_strictMono hns_mono hns0) k x ≠
        iterXIdx ns (one_le_ns_of_strictMono hns_mono hns0) k y := by
  let hns := one_le_ns_of_strictMono hns_mono hns0
  have htend : Tendsto (fun k : ℕ ↦ 1 / (gridMeshProd ns k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k ↦ by
        calc k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
          _ ≤ gridMeshProd ns k := gridMeshProd_ge_two_pow hns_mono hns0 k) tendsto_id))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hxy))))
  refine ⟨K, fun k hk heq ↦ ?_⟩
  have hmem_x := mem_gridInterval_iterXIdx hns k ⟨hx.1, hx.2.le⟩
  have hmem_y := mem_gridInterval_iterXIdx hns k ⟨hy.1, hy.2.le⟩
  change x ∈ gridInterval (gridMeshProd ns k) (iterXIdx ns hns k x) at hmem_x
  change y ∈ gridInterval (gridMeshProd ns k) (iterXIdx ns hns k y) at hmem_y
  rw [heq] at hmem_x
  rw [mem_gridInterval_iff] at hmem_x hmem_y
  have hN_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) := Nat.cast_pos.mpr (gridMeshProd_pos hns k)
  have hdiff : ((iterXIdx ns hns k y : ℝ) + 1) / (gridMeshProd ns k : ℝ) -
      (iterXIdx ns hns k y : ℝ) / (gridMeshProd ns k : ℝ) = 1 / (gridMeshProd ns k : ℝ) := by
    field_simp [hN_pos.ne']; ring
  have habs : |x - y| ≤ 1 / (gridMeshProd ns k : ℝ) :=
    abs_le.mpr ⟨by linarith [hmem_x.1, hmem_y.2, hdiff], by linarith [hmem_x.2, hmem_y.1, hdiff]⟩
  exact (habs.trans_lt (hK k hk)).not_ge le_rfl

private lemma gridInterval_disjoint_compl_rat {N : ℕ} (hN : 0 < N) {a b : Fin N} (hab : a ≠ b)
    {v : ℝ} (hv_nrat : ¬ ∃ q : ℚ, (q : ℝ) = v) :
    ¬ (v ∈ gridInterval N a ∧ v ∈ gridInterval N b) := by
  intro ⟨ha, hb⟩
  rw [mem_gridInterval_iff] at ha hb
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · have hstep : ((a : ℝ) + 1) / (N : ℝ) ≤ (b : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hN_pos.le
    have hv_eq : v = (b : ℝ) / (N : ℝ) := le_antisymm (ha.2.trans hstep) hb.1
    exact hv_nrat ⟨(b : ℚ) / (N : ℚ), by push_cast; exact hv_eq.symm⟩
  · have hstep : ((b : ℝ) + 1) / (N : ℝ) ≤ (a : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hN_pos.le
    have hv_eq : v = (a : ℝ) / (N : ℝ) := le_antisymm (hb.2.trans hstep) ha.1
    exact hv_nrat ⟨(a : ℚ) / (N : ℚ), by push_cast; exact hv_eq.symm⟩

private lemma open_lower_bound_empiricalPermuton_iteratedInflation {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) :
    let hns := one_le_ns_of_strictMono hns_mono hns0
    let f := iteratedInflationLimitFun ns hns τ
    let μs : ℕ → Permuton := fun k ↦
      let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
      empiricalPermuton (iteratedInflation ns τ k)
    ∀ G : Set (ℝ × ℝ), IsOpen G →
      graphMeasure f G ≤ liminf (fun k ↦ (μs k).toMeasure G) atTop := by
  intro hns f μs G hG
  have hf_meas : Measurable f := measurable_iteratedInflationLimitFun ns hns τ
  have hm_gf : Measurable (fun x : ℝ ↦ (x, f x)) := by fun_prop
  rw [graphMeasure_def, Measure.map_apply hm_gf hG.measurableSet]
  let H : Set ℝ := (fun x : ℝ ↦ (x, f x)) ⁻¹' G
  have hH_meas : MeasurableSet H := hG.measurableSet.preimage hm_gf
  let H_good : Set ℝ := H ∩ Set.Ioo (0 : ℝ) 1
  have hae_Ioo : (H : Set ℝ) =ᵐ[unitUniformMeasure] H_good := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with x hx
    exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  change unitUniformMeasure H ≤ _
  rw [measure_congr hae_Ioo]
  have hmesh_tend : Tendsto (fun k : ℕ ↦ 1 / (gridMeshProd ns k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k ↦ by
        calc k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
          _ ≤ gridMeshProd ns k := gridMeshProd_ge_two_pow hns_mono hns0 k) tendsto_id))
  let B : ℕ → Set ℝ := fun k ↦
    {x ∈ H_good | Metric.ball (x, f x) (2 / (gridMeshProd ns k : ℝ)) ⊆ G}
  have hB_mono : Monotone B := fun k₁ k₂ hk x ⟨hxH, hxB⟩ ↦ ⟨hxH, fun q hq ↦ by
    refine hxB (Metric.mem_ball'.mpr ?_)
    have hq' := Metric.mem_ball'.mp hq
    have hN_le : (gridMeshProd ns k₁ : ℝ) ≤ (gridMeshProd ns k₂ : ℝ) := by
      exact_mod_cast gridMeshProd_mono hns hk
    have hpos₁ : (0 : ℝ) < (gridMeshProd ns k₁ : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns k₁)
    exact hq'.trans_le (div_le_div_of_nonneg_left (by norm_num) hpos₁ hN_le)⟩
  have hB_union : (⋃ k : ℕ, B k) = H_good := by
    refine Subset.antisymm (Set.iUnion_subset fun _ _ hx ↦ hx.1) fun x hx ↦ ?_
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds hx.1)
    have h2_tend : Tendsto (fun k : ℕ ↦ 2 / (gridMeshProd ns k : ℝ)) atTop (𝓝 0) := by
      have hmul := hmesh_tend.const_mul 2
      rw [mul_zero] at hmul
      exact hmul.congr fun k ↦ by ring
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h2_tend.eventually (gt_mem_nhds hδ_pos))
    exact Set.mem_iUnion.mpr ⟨K, hx, fun q hq ↦
      hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hq).trans (hK K le_rfl)))⟩
  have htend_B : Tendsto (fun k : ℕ ↦ unitUniformMeasure (B k)) atTop
      (𝓝 (unitUniformMeasure H_good)) := by
    rw [← hB_union]; exact tendsto_measure_iUnion_atTop hB_mono
  have hstep_le : ∀ k : ℕ, unitUniformMeasure (B k) ≤ (μs k).toMeasure G := fun k ↦ by
    classical
    let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
    let goodIdx : Finset (Fin (gridMeshProd ns k)) :=
      Finset.univ.filter fun i ↦
        empiricalCell (gridMeshProd ns k) i (iteratedInflation ns τ k i) ⊆ G
    have hsub_union : B k ⊆ ⋃ i ∈ goodIdx, gridInterval (gridMeshProd ns k) i := by
      intro x hxB
      have hi_good : iterXIdx ns hns k x ∈ goodIdx := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq ↦ ?_⟩
        refine hxB.2 (Metric.mem_ball.mpr ?_)
        have hq_mem : q ∈ iterBaseSquare ns hns τ k x := hq
        have hxf_mem : (x, f x) ∈ iterBaseSquare ns hns τ k x :=
          (mem_iterBaseSquare_iteratedInflationLimitFun hns τ ⟨hxB.1.2.1.le, hxB.1.2.2⟩ k).2
        have hN_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) :=
          Nat.cast_pos.mpr (gridMeshProd_pos hns k)
        have hN_ne : (gridMeshProd ns k : ℝ) ≠ 0 := hN_pos.ne'
        rw [iterBaseSquare, empiricalCell_def, Set.mem_prod] at hq_mem hxf_mem
        have hx1 : |q.1 - x| ≤ 1 / (gridMeshProd ns k : ℝ) := by
          have hq1 := hq_mem.1; have hx1' := hxf_mem.1
          rw [Set.mem_Icc] at hq1 hx1'
          have hsub : ((iterXIdx ns hns k x : ℝ) + 1) / (gridMeshProd ns k : ℝ) -
              (iterXIdx ns hns k x : ℝ) / (gridMeshProd ns k : ℝ) =
              1 / (gridMeshProd ns k : ℝ) := by field_simp [hN_ne]; ring
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hy1 : |q.2 - f x| ≤ 1 / (gridMeshProd ns k : ℝ) := by
          have hq2 := hq_mem.2; have hy1' := hxf_mem.2
          rw [Set.mem_Icc] at hq2 hy1'
          have hsub : ((iterYIdx ns hns τ k x : ℝ) + 1) / (gridMeshProd ns k : ℝ) -
              (iterYIdx ns hns τ k x : ℝ) / (gridMeshProd ns k : ℝ) =
              1 / (gridMeshProd ns k : ℝ) := by field_simp [hN_ne]; ring
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Prod.dist_eq, max_lt_iff]
        have hlt : 1 / (gridMeshProd ns k : ℝ) < 2 / (gridMeshProd ns k : ℝ) :=
          div_lt_div_of_pos_right (by norm_num) hN_pos
        exact ⟨hx1.trans_lt hlt, hy1.trans_lt hlt⟩
      exact Set.mem_biUnion hi_good (mem_gridInterval_iterXIdx hns k ⟨hxB.1.2.1.le, hxB.1.2.2.le⟩)
    have hNk_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns k)
    have hNk_ne : (gridMeshProd ns k : ℝ) ≠ 0 := hNk_pos.ne'
    have hgrid_meas : ∀ i : Fin (gridMeshProd ns k),
        unitUniformMeasure (gridInterval (gridMeshProd ns k) i) =
          ENNReal.ofReal (gridMeshProd ns k : ℝ)⁻¹ := fun i ↦ by
      have hsub_i := gridInterval_subset_Icc_zero_one (gridMeshProd ns k) i
      rw [unitUniformMeasure_def, gridInterval_def, Measure.restrict_apply measurableSet_Icc,
        ← gridInterval_def, Set.inter_eq_left.mpr hsub_i, gridInterval_def, Real.volume_Icc]
      congr 1; field_simp [hNk_ne]; ring
    have hB_le_card :
        unitUniformMeasure (B k) ≤
          (goodIdx.card : ℝ≥0∞) * ENNReal.ofReal (gridMeshProd ns k : ℝ)⁻¹ := by
      calc
        unitUniformMeasure (B k) ≤
            unitUniformMeasure (⋃ i ∈ goodIdx, gridInterval (gridMeshProd ns k) i) :=
          measure_mono hsub_union
        _ ≤ ∑ i ∈ goodIdx, unitUniformMeasure (gridInterval (gridMeshProd ns k) i) :=
          measure_biUnion_finset_le goodIdx _
        _ = ∑ _i ∈ goodIdx, ENNReal.ofReal (gridMeshProd ns k : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun i _ ↦ hgrid_meas i
        _ = (goodIdx.card : ℝ≥0∞) * ENNReal.ofReal (gridMeshProd ns k : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le_mu :
        (goodIdx.card : ℝ≥0∞) * ENNReal.ofReal (gridMeshProd ns k : ℝ)⁻¹ ≤
          (μs k).toMeasure G := by
      have hterm : ∀ i ∈ goodIdx,
          ENNReal.ofReal (gridMeshProd ns k : ℝ)⁻¹ ≤
            (ENNReal.ofReal (gridMeshProd ns k : ℝ) •
              volume.restrict (empiricalCell (gridMeshProd ns k) i
                (iteratedInflation ns τ k i))) G := fun i hi ↦ by
        have hsub : empiricalCell (gridMeshProd ns k) i (iteratedInflation ns τ k i) ⊆ G :=
          (Finset.mem_filter.mp hi).2
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hG.measurableSet,
          Set.inter_eq_right.mpr hsub, volume_empiricalCell,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_inv_cancel₀ hNk_ne, ENNReal.ofReal_one, one_mul]
      calc
        (goodIdx.card : ℝ≥0∞) * ENNReal.ofReal (gridMeshProd ns k : ℝ)⁻¹ =
            ∑ _i ∈ goodIdx, ENNReal.ofReal (gridMeshProd ns k : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ goodIdx,
              (ENNReal.ofReal (gridMeshProd ns k : ℝ) •
                volume.restrict (empiricalCell (gridMeshProd ns k) i
                  (iteratedInflation ns τ k i))) G := Finset.sum_le_sum hterm
        _ ≤ ∑ i : Fin (gridMeshProd ns k),
              (ENNReal.ofReal (gridMeshProd ns k : ℝ) •
                volume.restrict (empiricalCell (gridMeshProd ns k) i
                  (iteratedInflation ns τ k i))) G :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ goodIdx)
        _ = (μs k).toMeasure G := by
          dsimp [μs]
          rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_def,
            finset_sum_measure_apply_inf]
    exact hB_le_card.trans hcard_le_mu
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_B.eventually (lt_mem_nhds hy))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  exact eventually_atTop.mpr ⟨K, fun k hk ↦ (hK k hk).le.trans (hstep_le k)⟩

private lemma graphMeasure_eq_of_forall_isClosed_le {f : ℝ → ℝ} (hf : Measurable f)
    {ν : Permuton} (hclosed : ∀ F : Set (ℝ × ℝ), IsClosed F → graphMeasure f F ≤ ν.toMeasure F) :
    ν.toMeasure = graphMeasure f := by
  have _ : IsProbabilityMeasure ν.toMeasure := ν.isPermuton.isProbabilityMeasure
  have _ : IsProbabilityMeasure (graphMeasure f) := isProbabilityMeasure_graphMeasure hf
  have hopen : ∀ G : Set (ℝ × ℝ), IsOpen G → ν.toMeasure G ≤ graphMeasure f G := fun G hG ↦ by
    have h1 := hclosed Gᶜ hG.isClosed_compl
    rw [measure_compl hG.measurableSet (measure_ne_top _ _),
      measure_compl hG.measurableSet (measure_ne_top _ _),
      measure_univ, measure_univ] at h1
    exact (ENNReal.sub_le_sub_iff_left (measure_mono (Set.subset_univ G) |>.trans_eq measure_univ)
      ENNReal.one_ne_top).mp h1
  have hclosed_eq : ∀ F : Set (ℝ × ℝ), IsClosed F → ν.toMeasure F = graphMeasure f F := by
    intro F hF
    refine le_antisymm ?_ (hclosed F hF)
    obtain ⟨rs, hrs_lim, hrs_prop⟩ := exists_null_frontiers_thickening (graphMeasure f) F
    have hrs_pos : ∀ n, 0 < rs n := fun n ↦ (hrs_prop n).1
    have hthick : ∀ n, ν.toMeasure F ≤ graphMeasure f (Metric.cthickening (rs n) F) := fun n ↦
      (measure_mono (Metric.self_subset_thickening (hrs_pos n) F)).trans
        ((hopen _ Metric.isOpen_thickening).trans
          (measure_mono (Metric.thickening_subset_cthickening (rs n) F)))
    have hlim : Tendsto (fun n ↦ graphMeasure f (Metric.cthickening (rs n) F))
        atTop (𝓝 (graphMeasure f F)) :=
      (tendsto_measure_cthickening_of_isClosed ⟨1, by simp, measure_ne_top _ _⟩ hF).comp hrs_lim
    exact ge_of_tendsto hlim (Eventually.of_forall hthick)
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed ?_ ?_
  · rw [BorelSpace.measurable_eq (α := ℝ × ℝ), borel_eq_generateFrom_isClosed]
  · exact fun F hF ↦ hclosed_eq F hF
  · exact hclosed_eq Set.univ isClosed_univ

/-- Weak convergence of `empiricalPermuton (iteratedInflation ns τ k)` to
`Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) _`, together with
`MeasurePreserving` of the limit function `iteratedInflationLimitFun ns hns τ`. -/
theorem measurePreserving_and_tendsto_iteratedInflation {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) :
    let hns := one_le_ns_of_strictMono hns_mono hns0
    ∃ hmp : MeasurePreserving (iteratedInflationLimitFun ns hns τ)
        unitUniformMeasure unitUniformMeasure,
      Tendsto
        (fun k : ℕ ↦
          let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
          empiricalPermuton (iteratedInflation ns τ k))
        atTop (𝓝 (Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) hmp)) := by
  let hns := one_le_ns_of_strictMono hns_mono hns0
  let f := iteratedInflationLimitFun ns hns τ
  have hf_meas : Measurable f := measurable_iteratedInflationLimitFun ns hns τ
  let μs : ℕ → Permuton := fun k ↦
    let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
    empiricalPermuton (iteratedInflation ns τ k)
  have hopen := open_lower_bound_empiricalPermuton_iteratedInflation hns_mono hns0 τ
  have _ : CompactSpace Permuton := Permuton.instCompactSpace
  have _ : FirstCountableTopology Permuton := by
    let _ : TopologicalSpace.PseudoMetrizableSpace Permuton :=
      Permuton.isClosedEmbedding_toProbMeasure.isInducing.pseudoMetrizableSpace
    infer_instance
  have hsubseq_eq : ∀ (ν : Permuton) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ μs (φ k)) atTop (𝓝 ν) → ν.toMeasure = graphMeasure f := by
    intro ν φ hφ_mono hφ_lim
    have hprob_lim : Tendsto (fun k ↦ (μs (φ k)).toProbMeasure) atTop (𝓝 ν.toProbMeasure) :=
      (Permuton.isClosedEmbedding_toProbMeasure.continuous.tendsto ν).comp hφ_lim
    refine graphMeasure_eq_of_forall_isClosed_le hf_meas fun F hF ↦ ?_
    obtain ⟨rs, hrs_lim, hrs_prop⟩ := exists_null_frontiers_thickening ν.toMeasure F
    have hrs_pos : ∀ n, 0 < rs n := fun n ↦ (hrs_prop n).1
    have hstep_thick : ∀ m, graphMeasure f F ≤ ν.toMeasure (Metric.cthickening (rs m) F) :=
      fun m ↦ by
        let U := Metric.thickening (rs m) F
        let K := Metric.cthickening (rs m) F
        have h1 : graphMeasure f F ≤ graphMeasure f U :=
          measure_mono (Metric.self_subset_thickening (hrs_pos m) F)
        have h2 : graphMeasure f U ≤ liminf (fun k ↦ (μs (φ k)).toMeasure U) atTop :=
          (hopen U Metric.isOpen_thickening).trans (liminf_le_liminf_of_le hφ_mono.tendsto_atTop)
        have h3 : liminf (fun k ↦ (μs (φ k)).toMeasure U) atTop ≤
            limsup (fun k ↦ (μs (φ k)).toMeasure U) atTop :=
          liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
        have h4 : limsup (fun k ↦ (μs (φ k)).toMeasure U) atTop ≤
            limsup (fun k ↦ (μs (φ k)).toMeasure K) atTop :=
          limsup_le_limsup (Eventually.of_forall fun k ↦
            measure_mono (Metric.thickening_subset_cthickening (rs m) F))
        have h5 : limsup (fun k ↦ (μs (φ k)).toMeasure K) atTop ≤ ν.toMeasure K := by
          simpa only [Permuton.toMeasure_toProbMeasure] using
            ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprob_lim
              Metric.isClosed_cthickening
        exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have hlim : Tendsto (fun m ↦ ν.toMeasure (Metric.cthickening (rs m) F))
        atTop (𝓝 (ν.toMeasure F)) :=
      (tendsto_measure_cthickening_of_isClosed ⟨1, by simp, measure_ne_top _ _⟩ hF).comp hrs_lim
    exact ge_of_tendsto hlim (Eventually.of_forall hstep_thick)
  obtain ⟨ν₀, -, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := μs) (fun _ ↦ Set.mem_univ _)
  have hν₀_eq : ν₀.toMeasure = graphMeasure f := hsubseq_eq ν₀ φ₀ hφ₀_mono hφ₀_lim
  have hperm_gf : IsPermuton (graphMeasure f) := hν₀_eq ▸ ν₀.isPermuton
  have hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure :=
    ⟨hf_meas, (isPermuton_graphMeasure_iff hf_meas).mp hperm_gf⟩
  refine ⟨hmp, ?_⟩
  let ν_lim := Permuton.ofMeasurePreserving f hmp
  change Tendsto μs atTop (𝓝 ν_lim)
  refine tendsto_of_subseq_tendsto fun ns' hns' ↦ ?_
  obtain ⟨ν', -, ψ, hψ_mono, hψ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun m ↦ μs (ns' m)) (fun _ ↦ Set.mem_univ _)
  obtain ⟨θ, hθ_mono, hcomp_mono⟩ :
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ StrictMono (ns' ∘ ψ ∘ θ) :=
    strictMono_subseq_of_tendsto_atTop (hns'.comp hψ_mono.tendsto_atTop)
  have hθ_lim : Tendsto (fun m ↦ μs (ns' (ψ (θ m)))) atTop (𝓝 ν') :=
    hψ_lim.comp hθ_mono.tendsto_atTop
  have hν'_eq : ν'.toMeasure = ν_lim.toMeasure :=
    (hsubseq_eq ν' (ns' ∘ ψ ∘ θ) hcomp_mono hθ_lim).trans
      (Permuton.toMeasure_ofMeasurePreserving f hmp).symm
  have hν'_permuton : ν' = ν_lim := Permuton.ext hν'_eq
  rw [hν'_permuton] at hψ_lim
  exact ⟨ψ, hψ_lim⟩

/-- `iteratedInflationLimitFun` preserves `unitUniformMeasure` when `StrictMono ns` and
`2 ≤ ns 0`. -/
theorem measurePreserving_iteratedInflationLimitFun {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) :
    MeasurePreserving (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ)
      unitUniformMeasure unitUniformMeasure :=
  (measurePreserving_and_tendsto_iteratedInflation hns_mono hns0 τ).1

/-- Weak convergence of `empiricalPermuton (iteratedInflation ns τ k)` to the graph permuton
`Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) hmp`. -/
theorem tendsto_empiricalPermuton_iteratedInflation {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) :
    let hns := one_le_ns_of_strictMono hns_mono hns0
    let hmp := measurePreserving_iteratedInflationLimitFun hns_mono hns0 τ
    Tendsto
      (fun k : ℕ ↦
        let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
        empiricalPermuton (iteratedInflation ns τ k))
      atTop (𝓝 (Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) hmp)) :=
  (measurePreserving_and_tendsto_iteratedInflation hns_mono hns0 τ).2

/-- `iteratedInflationLimitFun` is an almost-everywhere measure-preserving bijection on `[0, 1]`,
being injective outside the null set `f ⁻¹' ℚ ∪ {0, 1}`. -/
theorem isAEMeasurePreservingBijection_iteratedInflationLimitFun {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) :
    IsAEMeasurePreservingBijection
      (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ) := by
  let hns := one_le_ns_of_strictMono hns_mono hns0
  let f := iteratedInflationLimitFun ns hns τ
  have hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure :=
    measurePreserving_iteratedInflationLimitFun hns_mono hns0 τ
  rw [isAEMeasurePreservingBijection_def]
  let N : Set ℝ := (f ⁻¹' Set.range ((↑) : ℚ → ℝ)) ∪ {0, 1}
  have hrat_meas : MeasurableSet (Set.range ((↑) : ℚ → ℝ)) :=
    (Set.countable_range _).measurableSet
  have hN_meas : MeasurableSet N :=
    (hrat_meas.preimage hmp.measurable).union
      ((measurableSet_singleton 0).union (measurableSet_singleton 1))
  have hrat_null : unitUniformMeasure (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    Set.Countable.measure_zero (Set.countable_range _) _
  have hN_null : unitUniformMeasure N = 0 := by
    rw [measure_union_null_iff]
    refine ⟨?_, Set.Countable.measure_zero (by simp) _⟩
    rw [← hmp.measure_preimage hrat_meas.nullMeasurableSet] at hrat_null
    exact hrat_null
  refine ⟨hmp.measurable, hmp, N, hN_meas, hN_null, fun x hx y hy heq ↦ ?_⟩
  by_contra hxy
  have hx01 : x ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hx.1.1, lt_of_le_of_ne hx.1.2 fun h1 ↦ hx.2 (Or.inr (Or.inr h1))⟩
  have hy01 : y ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hy.1.1, lt_of_le_of_ne hy.1.2 fun h1 ↦ hy.2 (Or.inr (Or.inr h1))⟩
  obtain ⟨K, hK⟩ := iterXIdx_ne_eventually hns_mono hns0 hx01 hy01 hxy
  have hXne : iterXIdx ns hns K x ≠ iterXIdx ns hns K y := hK K le_rfl
  have hYne : iterYIdx ns hns τ K x ≠ iterYIdx ns hns τ K y :=
    fun h ↦ hXne ((iteratedInflation ns τ K).injective h)
  have hfx := (mem_iterBaseSquare_iteratedInflationLimitFun hns τ hx01 K).1
  have hfy := (mem_iterBaseSquare_iteratedInflationLimitFun hns τ hy01 K).1
  rw [heq] at hfx
  exact gridInterval_disjoint_compl_rat (gridMeshProd_pos hns K) hYne
    (fun ⟨q, hq⟩ ↦ hy.2 (Or.inl ⟨q, hq⟩)) ⟨hfx, hfy⟩

/-! ### 3. Pointwise Hölder Regularity and Claim 5.2 (`claim_controlled_growth_holder`) -/

/-- Pointwise `α`-Hölder continuity of `f : ℝ → ℝ` at `x ∈ [0, 1]` on `[0, 1]`:
there exists `C > 0` such that `|f y - f x| ≤ C * |y - x| ^ α` for all `y ∈ [0, 1]`. -/
def IsPointwiseHolderAt (f : ℝ → ℝ) (α x : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y - f x| ≤ C * |y - x| ^ α

/-- Definitional unfolding of `IsPointwiseHolderAt`. -/
theorem isPointwiseHolderAt_def (f : ℝ → ℝ) (α x : ℝ) :
    IsPointwiseHolderAt f α x ↔
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y - f x| ≤ C * |y - x| ^ α := Iff.rfl

private lemma exists_gridInterval_mem_fractalDescendantIntervals {ns : ℕ → ℕ} {r : ℝ} {k : ℕ}
    {I : Set ℝ} (hk : 1 ≤ k) (hI : I ∈ fractalDescendantIntervals ns r k) :
    ∃ q : Fin (gridMeshProd ns k),
      gridInterval (gridMeshProd ns k) q ∈ fractalDescendantIntervals ns r k ∧
      I = gridInterval (gridMeshProd ns k) q := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hI' := hI
  rw [fractalDescendantIntervals_succ] at hI'
  rcases hI' with ⟨⟨q, rfl⟩, _⟩
  exact ⟨q, hI, rfl⟩

/-- **Controlled-growth pointwise Hölder regularity on `F_{k₀, r}`**:
for `StrictMono ns`, `2 ≤ ns 0`, `0 < α`, `0 < r`, `β > 0`, and
`∀ k, (gridMeshProd ns (k + 1) : ℝ) ^ α ≤ β * (gridMeshProd ns k : ℝ)`,
`iteratedInflationLimitFun ns hns τ` is pointwise `α`-Hölder at every `x ∈ fractalGridSet ns k₀ r`.
-/
theorem claim_controlled_growth_holder {ns : ℕ → ℕ} (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) {α β : ℝ} (hα0 : 0 < α) (hβ : 0 < β)
    (hgrowth : ∀ k : ℕ, (gridMeshProd ns (k + 1) : ℝ) ^ α ≤ β * (gridMeshProd ns k : ℝ))
    (k₀ : ℕ) {r : ℝ} (hr0 : 0 < r)
    {x : ℝ} (hx : x ∈ fractalGridSet ns k₀ r) :
    IsPointwiseHolderAt
      (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ) α x := by
  let hns := one_le_ns_of_strictMono hns_mono hns0
  let f := iteratedInflationLimitFun ns hns τ
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := fractalGridSet_subset_Icc ns k₀ r hx
  have hx_lt1 : x < 1 := by
    by_contra h1
    have hx1 : x = 1 := le_antisymm hx01.2 (not_lt.mp h1)
    rw [mem_fractalGridSet_iff] at hx
    let K := max k₀ 1
    obtain ⟨I, hI_mem, hxI⟩ := hx K (le_max_left _ _)
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    have hI_mem' : I ∈ fractalDescendantIntervals ns r (m + 1) := by
      have hm_eq' : K = m + 1 := hm_eq
      rwa [← hm_eq']
    obtain ⟨q, hq_desc, rfl⟩ :=
      exists_gridInterval_mem_fractalDescendantIntervals (by omega : 1 ≤ m + 1) hI_mem'
    have hspec := (gridInterval_mem_fractalDescendantIntervals_succ_iff r m q).mp hq_desc
    have hmod_le : q.1 % ns m + 1 ≤ ns m - 1 := by
      have h1r : (1 - r) * (ns m : ℝ) < (ns m : ℝ) := by
        have hn_pos : (0 : ℝ) < (ns m : ℝ) := Nat.cast_pos.mpr (hns m); nlinarith
      have hcast : ((q.1 % ns m + 1 : ℕ) : ℝ) < (ns m : ℝ) := by
        push_cast; exact hspec.2.trans_lt h1r
      have hlt : q.1 % ns m + 1 < ns m := by exact_mod_cast hcast
      omega
    have hq_lt_last : q.1 + 1 < gridMeshProd ns (m + 1) := by
      have hdiv_lt : q.1 / ns m < gridMeshProd ns m := by
        rw [Nat.div_lt_iff_lt_mul (hns m), ← gridMeshProd_succ]; exact q.isLt
      have hdiv_le : q.1 / ns m + 1 ≤ gridMeshProd ns m := Nat.succ_le_of_lt hdiv_lt
      have hmod_lt : q.1 % ns m + 1 < ns m := by
        have := hns m; omega
      have hdecomp : q.1 = ns m * (q.1 / ns m) + q.1 % ns m :=
        (Nat.div_add_mod' q.1 (ns m)).symm.trans (by rw [mul_comm])
      change q.1 + 1 < gridMeshProd ns m * ns m
      calc
        q.1 + 1 = ns m * (q.1 / ns m) + (q.1 % ns m + 1) := by omega
        _ < ns m * (q.1 / ns m) + ns m := Nat.add_lt_add_left hmod_lt _
        _ = ns m * (q.1 / ns m + 1) := by ring
        _ ≤ ns m * gridMeshProd ns m := Nat.mul_le_mul_left _ hdiv_le
        _ = gridMeshProd ns m * ns m := Nat.mul_comm _ _
    have hsup_lt : (((q : ℝ) + 1) / (gridMeshProd ns (m + 1) : ℝ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (gridMeshProd_pos hns (m + 1)))]
      exact_mod_cast hq_lt_last
    rw [hx1, mem_gridInterval_iff] at hxI; linarith
  have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx01.1, hx_lt1⟩
  let K₀ := max k₀ 1
  have hI_k : ∀ k ≥ K₀,
      ∃ q : Fin (gridMeshProd ns k),
        gridInterval (gridMeshProd ns k) q ∈ fractalDescendantIntervals ns r k ∧
        x ∈ gridInterval (gridMeshProd ns k) q := fun k hk ↦ by
    rw [mem_fractalGridSet_iff] at hx
    obtain ⟨I, hI_mem, hxI⟩ := hx k ((le_max_left k₀ 1).trans hk)
    obtain ⟨q, hq_mem, rfl⟩ :=
      exists_gridInterval_mem_fractalDescendantIntervals (by omega : 1 ≤ k) hI_mem
    exact ⟨q, hq_mem, hxI⟩
  let M_K₀ : ℝ := max ((gridMeshProd ns (K₀ + 1) : ℝ) ^ α / r ^ α) (β / r ^ α)
  have hM_pos : 0 < M_K₀ := by
    refine lt_max_of_lt_right ?_
    exact div_pos hβ (Real.rpow_pos_of_pos hr0 α)
  have hIco_desc : ∀ k ≥ K₀,
      ∃ q : Fin (gridMeshProd ns k),
        x ∈ Set.Icc
          (((q.1 : ℝ) + r) / (gridMeshProd ns k : ℝ))
          (((q.1 : ℝ) + 1 - r) / (gridMeshProd ns k : ℝ)) := by
    intro k hk
    obtain ⟨qnext, hqnext_mem, hx_qnext⟩ := hI_k (k + 1) (by omega)
    have hspec := (gridInterval_mem_fractalDescendantIntervals_succ_iff r k qnext).mp hqnext_mem
    refine ⟨qnext.divNat, ?_⟩
    have hN_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns k)
    have hn_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (hns k)
    have hN1_eq : (gridMeshProd ns (k + 1) : ℝ) = (gridMeshProd ns k : ℝ) * (ns k : ℝ) := by
      rw [gridMeshProd_succ, Nat.cast_mul]
    have hdecomp : qnext.1 = qnext.divNat.1 * ns k + qnext.1 % ns k := by
      have hdiv_add : qnext.1 / ns k * ns k + qnext.1 % ns k = qnext.1 := by
        simpa [Nat.mul_comm] using Nat.div_add_mod qnext.1 (ns k)
      exact hdiv_add.symm
    rw [mem_gridInterval_iff] at hx_qnext
    have hlow : (((qnext.divNat : ℝ) + r) / (gridMeshProd ns k : ℝ)) ≤ x := by
      have h1 : (qnext.divNat : ℝ) * (ns k : ℝ) + r * (ns k : ℝ) ≤ (qnext : ℝ) := by
        rw [hdecomp]; push_cast; linarith [hspec.1]
      have h2 : ((qnext.divNat : ℝ) + r) / (gridMeshProd ns k : ℝ) ≤
          (qnext : ℝ) / (gridMeshProd ns (k + 1) : ℝ) := by
        rw [hN1_eq, div_le_div_iff₀ hN_pos (mul_pos hN_pos hn_pos)]
        nlinarith
      exact h2.trans hx_qnext.1
    have hhigh : x ≤ (((qnext.divNat : ℝ) + 1 - r) / (gridMeshProd ns k : ℝ)) := by
      have h1 : (qnext : ℝ) + 1 ≤ (qnext.divNat : ℝ) * (ns k : ℝ) + (1 - r) * (ns k : ℝ) := by
        rw [hdecomp]; push_cast; linarith [hspec.2]
      have h2 : ((qnext : ℝ) + 1) / (gridMeshProd ns (k + 1) : ℝ) ≤
          ((qnext.divNat : ℝ) + 1 - r) / (gridMeshProd ns k : ℝ) := by
        rw [hN1_eq, div_le_div_iff₀ (mul_pos hN_pos hn_pos) hN_pos]
        nlinarith
      exact hx_qnext.2.trans h2
    exact ⟨hlow, hhigh⟩
  have hx_mem_Ico : ∀ k ≥ K₀, ∃ q : Fin (gridMeshProd ns k),
      iterXIdx ns hns k x = q ∧
      x ∈ Set.Ico ((q.1 : ℝ) / (gridMeshProd ns k : ℝ))
        (((q.1 : ℝ) + 1) / (gridMeshProd ns k : ℝ)) ∧
      ((q.1 : ℝ) + r) / (gridMeshProd ns k : ℝ) ≤ x ∧
      x ≤ ((q.1 : ℝ) + 1 - r) / (gridMeshProd ns k : ℝ) := by
    intro k hk
    obtain ⟨q, hq_sub⟩ := hIco_desc k hk
    have hNk_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns k)
    have h1 : (q.1 : ℝ) / (gridMeshProd ns k : ℝ) ≤ x := by
      have hle : (q.1 : ℝ) / (gridMeshProd ns k : ℝ) ≤ ((q.1 : ℝ) + r) / (gridMeshProd ns k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hNk_pos.le
      exact hle.trans hq_sub.1
    have h2 : x < ((q.1 : ℝ) + 1) / (gridMeshProd ns k : ℝ) := by
      have hlt : ((q.1 : ℝ) + 1 - r) / (gridMeshProd ns k : ℝ) <
          ((q.1 : ℝ) + 1) / (gridMeshProd ns k : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hNk_pos
      exact hq_sub.2.trans_lt hlt
    have hidx : iterXIdx ns hns k x = q := by
      apply Fin.ext
      have hxN_ge : (q.1 : ℝ) ≤ x * (gridMeshProd ns k : ℝ) := (div_le_iff₀ hNk_pos).mp h1
      have hxN_lt : x * (gridMeshProd ns k : ℝ) < (q.1 : ℝ) + 1 := (lt_div_iff₀ hNk_pos).mp h2
      have hfl : ⌊x * (gridMeshProd ns k : ℝ)⌋₊ = q.1 :=
        Nat.floor_eq_iff (mul_nonneg hx_Ico.1 hNk_pos.le) |>.mpr ⟨hxN_ge, hxN_lt⟩
      dsimp [iterXIdx]
      rw [hfl]
      exact min_eq_right (Nat.le_sub_one_of_lt q.isLt)
    exact ⟨q, hidx, ⟨h1, h2⟩, hq_sub.1, hq_sub.2⟩
  refine ⟨M_K₀, hM_pos, fun y hy01 ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp [Real.zero_rpow hα0.ne']
  have hxy_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
  let hy_in : ℕ → Prop := fun k ↦
    let q := iterXIdx ns hns k x
    y ∈ Set.Ico ((q.1 : ℝ) / (gridMeshProd ns k : ℝ))
      (((q.1 : ℝ) + 1) / (gridMeshProd ns k : ℝ))
  have hbound_of_outside : ∀ k ≥ K₀, ¬ hy_in k →
      r / (gridMeshProd ns k : ℝ) ≤ |y - x| := fun k hk hnot ↦ by
    obtain ⟨q, hidx, _, hlow, hhigh⟩ := hx_mem_Ico k hk
    have hNk_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns k)
    dsimp [hy_in] at hnot
    rw [hidx] at hnot
    simp only [Set.mem_Ico, not_and, not_lt] at hnot
    by_cases hleft : (q.1 : ℝ) / (gridMeshProd ns k : ℝ) ≤ y
    · have hright := hnot hleft
      have hsub : ((q.1 : ℝ) + 1) / (gridMeshProd ns k : ℝ) -
          ((q.1 : ℝ) + 1 - r) / (gridMeshProd ns k : ℝ) = r / (gridMeshProd ns k : ℝ) := by
        field_simp [hNk_pos.ne']; ring
      have hpos : r / (gridMeshProd ns k : ℝ) ≤ y - x := by linarith
      exact hpos.trans (le_abs_self _)
    · have hy_lt : y < (q.1 : ℝ) / (gridMeshProd ns k : ℝ) := lt_of_not_ge hleft
      have hsub : ((q.1 : ℝ) + r) / (gridMeshProd ns k : ℝ) -
          (q.1 : ℝ) / (gridMeshProd ns k : ℝ) = r / (gridMeshProd ns k : ℝ) := by
        field_simp [hNk_pos.ne']; ring
      have hpos : r / (gridMeshProd ns k : ℝ) ≤ x - y := by linarith
      have hneg : x - y ≤ |y - x| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact hpos.trans hneg
  by_cases hyK₀ : hy_in K₀
  · have hevent : ∃ k, K₀ ≤ k ∧ ¬ hy_in (k + 1) := by
      by_contra hnone
      push Not at hnone
      have hall : ∀ k ≥ K₀, hy_in k := by
        intro k hk
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction t with
        | zero => simpa using hyK₀
        | succ t ih =>
          rw [← Nat.add_assoc]
          exact hnone (K₀ + t) (Nat.le_add_right K₀ t)
      have hmesh_tend : Tendsto (fun k : ℕ ↦ 1 / (gridMeshProd ns k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun k ↦ by
            calc k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
              _ ≤ gridMeshProd ns k := gridMeshProd_ge_two_pow hns_mono hns0 k) tendsto_id))
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hmesh_tend.eventually (gt_mem_nhds hxy_pos))
      let m := max K K₀
      have hm_in : y ∈ Set.Ico
          ((iterXIdx ns hns m x : ℝ) / (gridMeshProd ns m : ℝ))
          (((iterXIdx ns hns m x : ℝ) + 1) / (gridMeshProd ns m : ℝ)) :=
        hall m (le_max_right _ _)
      have hxm_in : x ∈ Set.Ico
          ((iterXIdx ns hns m x : ℝ) / (gridMeshProd ns m : ℝ))
          (((iterXIdx ns hns m x : ℝ) + 1) / (gridMeshProd ns m : ℝ)) := by
        obtain ⟨q, hidx, hIco, _⟩ := hx_mem_Ico m (le_max_right _ _)
        simpa [hidx] using hIco
      have hNm_pos : (0 : ℝ) < (gridMeshProd ns m : ℝ) :=
        Nat.cast_pos.mpr (gridMeshProd_pos hns m)
      have hsub : ((iterXIdx ns hns m x : ℝ) + 1) / (gridMeshProd ns m : ℝ) -
          (iterXIdx ns hns m x : ℝ) / (gridMeshProd ns m : ℝ) = 1 / (gridMeshProd ns m : ℝ) := by
        field_simp [hNm_pos.ne']; ring
      have habs : |y - x| ≤ 1 / (gridMeshProd ns m : ℝ) :=
        abs_le.mpr ⟨by linarith [hm_in.1, hxm_in.2, hsub], by linarith [hm_in.2, hxm_in.1, hsub]⟩
      exact (habs.trans_lt (hK m (le_max_left _ _))).not_ge le_rfl
    let S : Set ℕ := {k : ℕ | K₀ ≤ k ∧ ¬ hy_in (k + 1)}
    have hS_ne : S.Nonempty := hevent
    let k := Nat.find hS_ne
    have hk_spec : K₀ ≤ k ∧ ¬ hy_in (k + 1) := Nat.find_spec hS_ne
    have hk_in : hy_in k := by
      by_cases hkk₀ : k = K₀
      · rwa [hkk₀]
      · have hk_pred : k - 1 < k := by omega
        have hnot_pred := Nat.find_min hS_ne hk_pred
        simp only [S, Set.mem_ofPred_eq, not_and, not_not] at hnot_pred
        have hk_ge : K₀ ≤ k - 1 := by omega
        have hsucc : k - 1 + 1 = k := by omega
        rw [← hsucc]
        exact hnot_pred hk_ge
    have hgap : r / (gridMeshProd ns (k + 1) : ℝ) ≤ |y - x| :=
      hbound_of_outside (k + 1) (by omega) hk_spec.2
    have hNk_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns k)
    have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := by
      have hlt1 : (((iterXIdx ns hns k x : ℝ) + 1) / (gridMeshProd ns k : ℝ)) ≤ 1 := by
        rw [div_le_one hNk_pos]
        exact_mod_cast Nat.succ_le_of_lt (iterXIdx ns hns k x).isLt
      have hge0 : 0 ≤ (iterXIdx ns hns k x : ℝ) / (gridMeshProd ns k : ℝ) := by positivity
      exact ⟨hge0.trans hk_in.1, hk_in.2.trans_le hlt1⟩
    have hy_idx : iterXIdx ns hns k y = iterXIdx ns hns k x := by
      apply Fin.ext
      have hyN_ge : (iterXIdx ns hns k x : ℝ) ≤ y * (gridMeshProd ns k : ℝ) :=
        (div_le_iff₀ hNk_pos).mp hk_in.1
      have hyN_lt : y * (gridMeshProd ns k : ℝ) < (iterXIdx ns hns k x : ℝ) + 1 :=
        (lt_div_iff₀ hNk_pos).mp hk_in.2
      have hfl : ⌊y * (gridMeshProd ns k : ℝ)⌋₊ = (iterXIdx ns hns k x).1 :=
        Nat.floor_eq_iff (mul_nonneg hy_Ico.1 hNk_pos.le) |>.mpr ⟨hyN_ge, hyN_lt⟩
      dsimp [iterXIdx]
      rw [hfl]
      exact min_eq_right (Nat.le_sub_one_of_lt (iterXIdx ns hns k x).isLt)
    have hY_eq : iterYIdx ns hns τ k y = iterYIdx ns hns τ k x := by
      dsimp [iterYIdx]; rw [hy_idx]
    have hfx_J := (mem_iterBaseSquare_iteratedInflationLimitFun hns τ hx_Ico k).1
    have hfy_J := (mem_iterBaseSquare_iteratedInflationLimitFun hns τ hy_Ico k).1
    rw [hY_eq] at hfy_J
    rw [mem_gridInterval_iff] at hfx_J hfy_J
    have hdiff_J : ((iterYIdx ns hns τ k x : ℝ) + 1) / (gridMeshProd ns k : ℝ) -
        (iterYIdx ns hns τ k x : ℝ) / (gridMeshProd ns k : ℝ) = 1 / (gridMeshProd ns k : ℝ) := by
      field_simp [hNk_pos.ne']; ring
    have hf_diff : |f y - f x| ≤ 1 / (gridMeshProd ns k : ℝ) :=
      abs_le.mpr ⟨by linarith [hfy_J.1, hfx_J.2, hdiff_J],
        by linarith [hfy_J.2, hfx_J.1, hdiff_J]⟩
    have hNk1_pos : (0 : ℝ) < (gridMeshProd ns (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns (k + 1))
    have hrpow : (r / (gridMeshProd ns (k + 1) : ℝ)) ^ α ≤ |y - x| ^ α :=
      Real.rpow_le_rpow (by positivity) hgap hα0.le
    rw [Real.div_rpow hr0.le hNk1_pos.le] at hrpow
    have hgrowth_k := hgrowth k
    calc
      |f y - f x| ≤ 1 / (gridMeshProd ns k : ℝ) := hf_diff
      _ ≤ β / (gridMeshProd ns (k + 1) : ℝ) ^ α := by
        rw [div_le_div_iff₀ hNk_pos (Real.rpow_pos_of_pos hNk1_pos _)]
        linarith
      _ = (β / r ^ α) * (r ^ α / (gridMeshProd ns (k + 1) : ℝ) ^ α) := by
        have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr0 α).ne'
        field_simp [hrα]
      _ ≤ M_K₀ * |y - x| ^ α :=
        mul_le_mul (le_max_right _ _) hrpow (by positivity) hM_pos.le
  · have hgap : r / (gridMeshProd ns K₀ : ℝ) ≤ |y - x| :=
      hbound_of_outside K₀ le_rfl hyK₀
    have hfx_01 : f x ∈ Set.Icc (0 : ℝ) 1 := by
      exact gridInterval_subset_Icc_zero_one _ _
        (mem_iterBaseSquare_iteratedInflationLimitFun hns τ hx_Ico 0).1
    have hfy_01 : f y ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hy1' : y < 1
      · exact gridInterval_subset_Icc_zero_one _ _
          (mem_iterBaseSquare_iteratedInflationLimitFun hns τ ⟨hy01.1, hy1'⟩ 0).1
      · have hy_eq1 : y = 1 := le_antisymm hy01.2 (not_lt.mp hy1')
        subst hy_eq1
        have hf1 : f 1 = 0 := by simp [f, iteratedInflationLimitFun_def]
        rw [hf1]
        exact ⟨le_rfl, zero_le_one⟩
    have hf_diff : |f y - f x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hfy_01.1, hfx_01.2], by linarith [hfy_01.2, hfx_01.1]⟩
    have hNK₀_pos : (0 : ℝ) < (gridMeshProd ns K₀ : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns K₀)
    have hNK₁_pos : (0 : ℝ) < (gridMeshProd ns (K₀ + 1) : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns (K₀ + 1))
    have hgap1 : r / (gridMeshProd ns (K₀ + 1) : ℝ) ≤ |y - x| := by
      have hmono : (gridMeshProd ns K₀ : ℝ) ≤ (gridMeshProd ns (K₀ + 1) : ℝ) := by
        exact_mod_cast gridMeshProd_mono hns (Nat.le_succ K₀)
      exact (div_le_div_of_nonneg_left hr0.le hNK₀_pos hmono).trans hgap
    have hrpow : r ^ α / (gridMeshProd ns (K₀ + 1) : ℝ) ^ α ≤ |y - x| ^ α := by
      rw [← Real.div_rpow hr0.le hNK₁_pos.le]
      exact Real.rpow_le_rpow (by positivity) hgap1 hα0.le
    calc
      |f y - f x| ≤ 1 := hf_diff
      _ = ((gridMeshProd ns (K₀ + 1) : ℝ) ^ α / r ^ α) *
          (r ^ α / (gridMeshProd ns (K₀ + 1) : ℝ) ^ α) := by
        have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr0 α).ne'
        have hNα : (gridMeshProd ns (K₀ + 1) : ℝ) ^ α ≠ 0 :=
          (Real.rpow_pos_of_pos hNK₁_pos α).ne'
        field_simp [hrα, hNα]
      _ ≤ M_K₀ * |y - x| ^ α :=
        mul_le_mul (le_max_left _ _) hrpow (by positivity) hM_pos.le

/-- **Global dense Hausdorff-dimension-1 Hölder regularity under controlled grid growth**:
for `StrictMono ns`, `2 ≤ ns 0`, `0 < α`, `β > 0`, and
`∀ k, (gridMeshProd ns (k + 1) : ℝ) ^ α ≤ β * (gridMeshProd ns k : ℝ)`, the set of points in
`[0, 1]` at which `iteratedInflationLimitFun ns hns τ` is `α`-Hölder is dense in `[0, 1]` and has
Hausdorff dimension `1`. -/
theorem exists_dense_dimH_one_holder_iteratedInflation {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k))) {α β : ℝ} (hα0 : 0 < α) (hβ : 0 < β)
    (hgrowth : ∀ k : ℕ, (gridMeshProd ns (k + 1) : ℝ) ^ α ≤ β * (gridMeshProd ns k : ℝ)) :
    closure {x ∈ Set.Icc (0 : ℝ) 1 |
        IsPointwiseHolderAt
          (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ) α x} =
      Set.Icc (0 : ℝ) 1 ∧
    dimH {x ∈ Set.Icc (0 : ℝ) 1 |
        IsPointwiseHolderAt
          (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ) α x} = 1 := by
  have h1ns0 : 1 ≤ ns 0 := le_trans (by norm_num : 1 ≤ 2) hns0
  have hr0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hr1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hU_sub : (⋃ k₀ : ℕ, fractalGridSet ns k₀ (1 / 4 : ℝ)) ⊆
      {x ∈ Set.Icc (0 : ℝ) 1 |
        IsPointwiseHolderAt
          (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ) α x} := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨k₀, hxk₀⟩
    exact ⟨fractalGridSet_subset_Icc ns k₀ (1 / 4 : ℝ) hxk₀,
      claim_controlled_growth_holder hns_mono hns0 τ hα0 hβ hgrowth k₀ hr0 hxk₀⟩
  refine ⟨Subset.antisymm (closure_minimal (fun _ hx ↦ hx.1) isClosed_Icc) ?_,
    le_antisymm (Dynamics.dimH_le_one _) ?_⟩
  · exact (closure_iUnion_fractalGridSet_eq_Icc hns_mono h1ns0 hr1).symm.trans_subset
      (closure_mono hU_sub)
  · rw [← dimH_iUnion_fractalGridSet_eq_one hns_mono h1ns0 hr1]
    exact dimH_mono hU_sub

end Papers.arxiv_2605_02298
