module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2602_05065.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expected Initial Sharpness for Deep Linear Networks

This module formalizes Proposition 1 (`prop:initial_sharpness`, `main.tex:848-871`) of Xu,
Beneventano, Chuang, and Ziyin, *Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model*
(`arXiv:2602.05065v1`), under standard Lean axioms.

## Main definitions

- `WeightEntryIdx`: flat Sigma index type for all scalar entries of a `WeightTuple D dims`.
- `gaussianInitMeasure`: canonical i.i.d. Gaussian product measure `Measure.pi` on
  `WeightEntryIdx D dims → ℝ` with entry law `N(0, σ_k²)` at layer `k`.
- `gaussianInitWeights`: `WeightTuple D dims` constructed from a sample `WeightEntryIdx D dims → ℝ`.

## Main results

- `prop_initial_sharpness`: expected initial sharpness `𝔼[T(W)]` for a `D`-layer linear network
  with independent zero-mean entries of layerwise variance `σ_k²`.
- `prop_initial_sharpness_gaussian`: specialization to `gaussianInitMeasure` and
  `gaussianInitWeights`.
- `prop_initial_sharpness_uniform`: specialization to uniform hidden widths `1 ≤ k < D`
  (`dims k = d` with free input/output widths `dims 0` and `dims D`) and uniform variance `s²`.
- `prop_initial_sharpness_xavier_uniform`: Xavier initialization corollary (`σ_k² = 2 / (d + d)`,
  `d > 0`) for uniform hidden widths `1 ≤ k < D` with free `dims 0` and `dims D`.
- `prop_initial_sharpness_kaiming_uniform`: Kaiming linear-activation corollary (`σ_k² = 1 / d`,
  `d > 0`) for uniform hidden widths `1 ≤ k < D` with free `dims 0` and `dims D`.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1):
  Proposition 1 (`prop:initial_sharpness`, `848-871`), eq. (851), eq. (856), and Xavier/Kaiming
  initialization corollaries (`871`).

## Formalization notes

- `prop_initial_sharpness_uniform`, `prop_initial_sharpness_xavier_uniform`, and
  `prop_initial_sharpness_kaiming_uniform` assume uniform hidden widths `dims k = d` only for
  `1 ≤ k < D`, keeping the input dimension `dims 0` and output dimension `dims D` free.
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  simpa [Pi.pow_apply, integral_id_gaussianReal] using hvar

/-! ### Section 4: Expected Initial Sharpness (Proposition 1) -/

/-- Flat index type for all scalar entries of a `D`-layer `WeightTuple D dims`. -/
abbrev WeightEntryIdx (D : ℕ) (dims : ℕ → ℕ) :=
  Σ k : Fin D, Fin (dims (k.val + 1)) × Fin (dims k.val)

private def entryOfTuple {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (idx : WeightEntryIdx D dims) : ℝ := W idx.1 idx.2.1 idx.2.2

private def prefixFilter (D : ℕ) (dims : ℕ → ℕ) (k : ℕ) : Finset (WeightEntryIdx D dims) :=
  Finset.univ.filter fun idx ↦ idx.1.val < k

private def layerFilter (D : ℕ) (dims : ℕ → ℕ) (k : ℕ) : Finset (WeightEntryIdx D dims) :=
  Finset.univ.filter fun idx ↦ idx.1.val = k

private def suffixFilter (D : ℕ) (dims : ℕ → ℕ) (k : ℕ) : Finset (WeightEntryIdx D dims) :=
  Finset.univ.filter fun idx ↦ k ≤ idx.1.val

private lemma prefixProdAux_factor {D : ℕ} {dims : ℕ → ℕ} (k : ℕ) (hk : k ≤ D) :
    ∃ g : (prefixFilter D dims k → ℝ) → Matrix (Fin (dims k)) (Fin (dims 0)) ℝ,
      (∀ i j, Measurable fun x ↦ g x i j) ∧
      ∀ W : WeightTuple D dims, prefixProdAux W k hk = g (fun idx ↦ entryOfTuple W idx.1) := by
  induction k with
  | zero => exact ⟨fun _ ↦ 1, fun _ _ ↦ measurable_const, fun W ↦ prefixProdAux_zero W hk⟩
  | succ m ih =>
    obtain ⟨g, hg_m, hg_eq⟩ := ih (Nat.le_of_lt hk)
    let rest : (prefixFilter D dims (m + 1) → ℝ) → (prefixFilter D dims m → ℝ) := fun x idx ↦
      x ⟨idx.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp idx.2).2; omega⟩⟩
    let matW : (prefixFilter D dims (m + 1) → ℝ) → Matrix (Fin (dims (m + 1))) (Fin (dims m)) ℝ :=
      fun x i j ↦ x ⟨⟨⟨m, hk⟩, i, j⟩, by simp [prefixFilter]⟩
    refine ⟨fun x ↦ matW x * g (rest x), fun i j ↦ ?_,
      fun W ↦ by rw [prefixProdAux_succ, hg_eq]; rfl⟩
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply _).mul
      ((hg_m r j).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))

private lemma suffixProdAux_factor {D : ℕ} {dims : ℕ → ℕ} (k : ℕ) (hk : k ≤ D) :
    ∃ g : (suffixFilter D dims k → ℝ) → Matrix (Fin (dims D)) (Fin (dims k)) ℝ,
      (∀ i j, Measurable fun x ↦ g x i j) ∧
      ∀ W : WeightTuple D dims, suffixProdAux W k hk = g (fun idx ↦ entryOfTuple W idx.1) := by
  induction hd : D - k generalizing k with
  | zero =>
    have hEq : k = D := by omega
    subst hEq
    exact ⟨fun _ ↦ 1, fun _ _ ↦ measurable_const, fun W ↦ by simp [suffixProdAux_self]⟩
  | succ m ih =>
    have hlt : k < D := by omega
    obtain ⟨g, hg_m, hg_eq⟩ := ih (k + 1) hlt (by omega)
    let rest : (suffixFilter D dims k → ℝ) → (suffixFilter D dims (k + 1) → ℝ) := fun x idx ↦
      x ⟨idx.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp idx.2).2; omega⟩⟩
    let matW : (suffixFilter D dims k → ℝ) → Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ :=
      fun x i j ↦ x ⟨⟨⟨k, hlt⟩, i, j⟩, by simp [suffixFilter]⟩
    refine ⟨fun x ↦ g (rest x) * matW x, fun i j ↦ ?_,
      fun W ↦ by rw [suffixProdAux_lt W hlt, hg_eq]; rfl⟩
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun r _ ↦
      ((hg_m i r).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).mul
        (measurable_pi_apply _)

private lemma random_bilinear_expected_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {M : Ω → Matrix (Fin n) (Fin n) ℝ} {v : ℝ}
    (hIndep : ∀ a b r s, IndepFun (fun ω ↦ A ω a r * A ω b s) (fun ω ↦ M ω r s) μ)
    (hA_mul : ∀ a b r s, Integrable (fun ω ↦ A ω a r * A ω b s) μ ∧
      ∫ ω, A ω a r * A ω b s ∂μ = if (a, r) = (b, s) then v else 0)
    (hM_int : ∀ r s, Integrable (fun ω ↦ M ω r s) μ) :
    (∀ a b, Integrable (fun ω ↦ (A ω * M ω * (A ω)ᵀ) a b) μ) ∧
      ∫ ω, (A ω * M ω * (A ω)ᵀ).trace ∂μ = (m : ℝ) * v * ∫ ω, (M ω).trace ∂μ := by
  have hexp : ∀ ω a b, (A ω * M ω * (A ω)ᵀ) a b =
      ∑ r : Fin n, ∑ s : Fin n, (A ω a r * A ω b s) * M ω r s := fun ω a b ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hint : ∀ a b r s, Integrable (fun ω ↦ (A ω a r * A ω b s) * M ω r s) μ := fun a b r s ↦
    (hIndep a b r s).integrable_mul (hA_mul a b r s).1 (hM_int r s)
  refine ⟨fun a b ↦ ?_, ?_⟩
  · rw [show (fun ω ↦ (A ω * M ω * (A ω)ᵀ) a b) = _ from funext fun ω ↦ hexp ω a b]
    exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint a b r s
  · rw [show (fun ω ↦ (A ω * M ω * (A ω)ᵀ).trace) =
        fun ω ↦ ∑ a, ∑ r, ∑ s, (A ω a r * A ω a s) * M ω r s from
      funext fun ω ↦ Finset.sum_congr rfl fun a _ ↦ hexp ω a a,
      integral_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint a a r s]
    have hinner : ∀ a : Fin m,
        ∫ ω, ∑ r, ∑ s, (A ω a r * A ω a s) * M ω r s ∂μ = v * ∫ ω, (M ω).trace ∂μ := fun a ↦ by
      rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint a a r s]
      have hsr : ∀ r : Fin n,
          ∫ ω, ∑ s, (A ω a r * A ω a s) * M ω r s ∂μ = v * ∫ ω, M ω r r ∂μ := fun r ↦ by
        rw [integral_finsetSum _ fun s _ ↦ hint a a r s, Finset.sum_eq_single r]
        · rw [(hIndep a a r r).integral_fun_mul_eq_mul_integral
            (hA_mul a a r r).1.aestronglyMeasurable
            (hM_int r r).aestronglyMeasurable, (hA_mul a a r r).2]
          simp
        · intro s _ hne
          rw [(hIndep a a r s).integral_fun_mul_eq_mul_integral
            (hA_mul a a r s).1.aestronglyMeasurable
            (hM_int r s).aestronglyMeasurable, (hA_mul a a r s).2]
          have hne' : (a, r) ≠ (a, s) := fun h ↦ hne (Prod.mk.inj h).2.symm
          simp [hne']
        · intro hr; exact absurd (Finset.mem_univ r) hr
      simp_rw [hsr, ← Finset.mul_sum]
      rw [← integral_finsetSum _ fun r _ ↦ hM_int r r]; rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma entry_mul_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : ℕ} {dims : ℕ → ℕ} {σ : Fin D → ℝ} {W : Ω → WeightTuple D dims}
    (hIndep : iIndepFun (fun idx : WeightEntryIdx D dims ↦ fun ω ↦ entryOfTuple (W ω) idx) μ)
    (hInt : ∀ (k : Fin D) i j, Integrable (fun ω ↦ W ω k i j) μ)
    (hSqInt : ∀ (k : Fin D) i j, Integrable (fun ω ↦ (W ω k i j) ^ 2) μ)
    (hMean : ∀ (k : Fin D) i j, ∫ ω, W ω k i j ∂μ = 0)
    (hVar : ∀ (k : Fin D) i j, ∫ ω, (W ω k i j) ^ 2 ∂μ = (σ k) ^ 2)
    (k : Fin D) (i₁ i₂ : Fin (dims (k.val + 1))) (j₁ j₂ : Fin (dims k.val)) :
    Integrable (fun ω ↦ W ω k i₁ j₁ * W ω k i₂ j₂) μ ∧
      ∫ ω, W ω k i₁ j₁ * W ω k i₂ j₂ ∂μ = if (i₁, j₁) = (i₂, j₂) then (σ k) ^ 2 else 0 := by
  by_cases h : (i₁, j₁) = (i₂, j₂)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp only [↓reduceIte]
    rw [show (fun ω ↦ W ω k i₁ j₁ * W ω k i₁ j₁) = fun ω ↦ (W ω k i₁ j₁) ^ 2 from
      funext fun _ ↦ by ring]
    exact ⟨hSqInt k i₁ j₁, hVar k i₁ j₁⟩
  · simp only [h, ↓reduceIte]
    have hne : (⟨k, i₁, j₁⟩ : WeightEntryIdx D dims) ≠ ⟨k, i₂, j₂⟩ := fun heq ↦
      h (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
    have hind : IndepFun (fun ω ↦ W ω k i₁ j₁) (fun ω ↦ W ω k i₂ j₂) μ := hIndep.indepFun hne
    exact ⟨hind.integrable_mul (hInt k i₁ j₁) (hInt k i₂ j₂), by
      rw [hind.integral_fun_mul_eq_mul_integral (hInt k i₁ j₁).aestronglyMeasurable
        (hInt k i₂ j₂).aestronglyMeasurable, hMean k i₁ j₁, zero_mul]⟩

private lemma prefixProdAux_expected_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : ℕ} {dims : ℕ → ℕ} {σ : Fin D → ℝ}
    {W : Ω → WeightTuple D dims} (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (hIndep : iIndepFun (fun idx : WeightEntryIdx D dims ↦ fun ω ↦ entryOfTuple (W ω) idx) μ)
    (hMeas : ∀ idx : WeightEntryIdx D dims, Measurable fun ω ↦ entryOfTuple (W ω) idx)
    (hInt : ∀ (k : Fin D) i j, Integrable (fun ω ↦ W ω k i j) μ)
    (hSqInt : ∀ (k : Fin D) i j, Integrable (fun ω ↦ (W ω k i j) ^ 2) μ)
    (hMean : ∀ (k : Fin D) i j, ∫ ω, W ω k i j ∂μ = 0)
    (hVar : ∀ (k : Fin D) i j, ∫ ω, (W ω k i j) ^ 2 ∂μ = (σ k) ^ 2) :
    ∀ (k : ℕ) (hk : k ≤ D),
      (∀ r s, Integrable (fun ω ↦
        (prefixProdAux (W ω) k hk * Sx * (prefixProdAux (W ω) k hk)ᵀ) r s) μ) ∧
      ∫ ω, (prefixProdAux (W ω) k hk * Sx * (prefixProdAux (W ω) k hk)ᵀ).trace ∂μ =
        Sx.trace * ∏ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < k),
          ((dims (j.val + 1) : ℝ) * (σ j) ^ 2) := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun r s ↦ by simp [prefixProdAux_zero], by simp [prefixProdAux_zero]⟩
  | succ m ih =>
    obtain ⟨hP_int, hP_tr⟩ := ih (Nat.le_of_lt hk)
    let P : Ω → Matrix (Fin (dims m)) (Fin (dims m)) ℝ := fun ω ↦
      prefixProdAux (W ω) m (Nat.le_of_lt hk) * Sx * (prefixProdAux (W ω) m (Nat.le_of_lt hk))ᵀ
    obtain ⟨gP, hgP_m, hgP_eq⟩ := prefixProdAux_factor (D := D) (dims := dims) m (Nat.le_of_lt hk)
    have hind_sets := hIndep.indepFun_finset (layerFilter D dims m) (prefixFilter D dims m)
      (Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
        simp only [layerFilter, prefixFilter, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega) hMeas
    have hstep := random_bilinear_expected_trace (A := fun ω ↦ W ω ⟨m, hk⟩) (M := P)
      (v := (σ ⟨m, hk⟩) ^ 2)
      (fun a b r s ↦ by
        have hm1 : Measurable (fun x : layerFilter D dims m → ℝ ↦
            x ⟨⟨⟨m, hk⟩, a, r⟩, by simp [layerFilter]⟩ *
              x ⟨⟨⟨m, hk⟩, b, s⟩, by simp [layerFilter]⟩) :=
          (measurable_pi_apply _).mul (measurable_pi_apply _)
        have hm2 : Measurable (fun x : prefixFilter D dims m → ℝ ↦ (gP x * Sx * (gP x)ᵀ) r s) := by
          rw [show (fun x ↦ (gP x * Sx * (gP x)ᵀ) r s) = fun x ↦
            ∑ u : Fin (dims 0), (∑ v : Fin (dims 0), gP x r v * Sx v u) * gP x s u from
              funext fun x ↦ by simp [Matrix.mul_apply]]
          exact Finset.measurable_sum _ fun u _ ↦
            (Finset.measurable_sum _ fun v _ ↦ (hgP_m r v).mul measurable_const).mul (hgP_m s u)
        convert hind_sets.comp hm1 hm2 using 1
        · ext ω; rfl
        · ext ω; dsimp only [P, Function.comp_apply]; rw [hgP_eq (W ω)])
      (fun a b r s ↦ entry_mul_integral hIndep hInt hSqInt hMean hVar ⟨m, hk⟩ a b r s) hP_int
    have hmat : ∀ ω, prefixProdAux (W ω) (m + 1) hk * Sx * (prefixProdAux (W ω) (m + 1) hk)ᵀ =
        W ω ⟨m, hk⟩ * P ω * (W ω ⟨m, hk⟩)ᵀ := fun ω ↦ by
      simp only [P, prefixProdAux_succ, Matrix.transpose_mul, Matrix.mul_assoc]
    refine ⟨fun a b ↦ by simpa only [hmat] using hstep.1 a b, ?_⟩
    simp_rw [hmat]
    rw [hstep.2, hP_tr]
    have hfilt : Finset.univ.filter (fun j : Fin D ↦ j.val < m + 1) =
        insert ⟨m, hk⟩ (Finset.univ.filter (fun j : Fin D ↦ j.val < m)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.prod_insert (by simp)]; ring

private lemma suffixProdAux_expected_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : ℕ} {dims : ℕ → ℕ} {σ : Fin D → ℝ}
    {W : Ω → WeightTuple D dims}
    (hIndep : iIndepFun (fun idx : WeightEntryIdx D dims ↦ fun ω ↦ entryOfTuple (W ω) idx) μ)
    (hMeas : ∀ idx : WeightEntryIdx D dims, Measurable fun ω ↦ entryOfTuple (W ω) idx)
    (hInt : ∀ (k : Fin D) i j, Integrable (fun ω ↦ W ω k i j) μ)
    (hSqInt : ∀ (k : Fin D) i j, Integrable (fun ω ↦ (W ω k i j) ^ 2) μ)
    (hMean : ∀ (k : Fin D) i j, ∫ ω, W ω k i j ∂μ = 0)
    (hVar : ∀ (k : Fin D) i j, ∫ ω, (W ω k i j) ^ 2 ∂μ = (σ k) ^ 2) :
    ∀ (k : ℕ) (hk : k ≤ D),
      (∀ r s, Integrable (fun ω ↦
        ((suffixProdAux (W ω) k hk)ᵀ * suffixProdAux (W ω) k hk) r s) μ) ∧
      ∫ ω, ((suffixProdAux (W ω) k hk)ᵀ * suffixProdAux (W ω) k hk).trace ∂μ =
        (dims D : ℝ) * ∏ j ∈ Finset.univ.filter (fun j : Fin D ↦ k ≤ j.val),
          ((dims j.val : ℝ) * (σ j) ^ 2) := by
  intro k hk
  induction hd : D - k generalizing k with
  | zero =>
    have hEq : k = D := by omega
    subst k
    have hempty : Finset.univ.filter (fun j : Fin D ↦ D ≤ j.val) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact j.isLt
    exact ⟨fun r s ↦ by simp [suffixProdAux_self],
      by rw [hempty]; simp [suffixProdAux_self, Matrix.trace_one]⟩
  | succ m ih =>
    have hlt : k < D := by omega
    obtain ⟨hQ_int, hQ_tr⟩ := ih (k + 1) hlt (by omega)
    let Q : Ω → Matrix (Fin (dims (k + 1))) (Fin (dims (k + 1))) ℝ := fun ω ↦
      (suffixProdAux (W ω) (k + 1) hlt)ᵀ * suffixProdAux (W ω) (k + 1) hlt
    obtain ⟨gQ, hgQ_m, hgQ_eq⟩ := suffixProdAux_factor (D := D) (dims := dims) (k + 1) hlt
    have hind_sets := hIndep.indepFun_finset (layerFilter D dims k) (suffixFilter D dims (k + 1))
      (Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
        simp only [layerFilter, suffixFilter, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega) hMeas
    have hstep := random_bilinear_expected_trace (A := fun ω ↦ (W ω ⟨k, hlt⟩)ᵀ) (M := Q)
      (v := (σ ⟨k, hlt⟩) ^ 2)
      (fun a b r s ↦ by
        have hm1 : Measurable (fun x : layerFilter D dims k → ℝ ↦
            x ⟨⟨⟨k, hlt⟩, r, a⟩, by simp [layerFilter]⟩ *
              x ⟨⟨⟨k, hlt⟩, s, b⟩, by simp [layerFilter]⟩) :=
          (measurable_pi_apply _).mul (measurable_pi_apply _)
        have hm2 : Measurable (fun x : suffixFilter D dims (k + 1) → ℝ ↦ ((gQ x)ᵀ * gQ x) r s) := by
          rw [show (fun x ↦ ((gQ x)ᵀ * gQ x) r s) = fun x ↦ ∑ u : Fin (dims D), gQ x u r * gQ x u s
            from funext fun x ↦ by simp [Matrix.mul_apply]]
          exact Finset.measurable_sum _ fun u _ ↦ (hgQ_m u r).mul (hgQ_m u s)
        convert hind_sets.comp hm1 hm2 using 1
        · ext ω; rfl
        · ext ω; dsimp only [Q, Function.comp_apply]; rw [hgQ_eq (W ω)])
      (fun a b r s ↦ by
        have hem := entry_mul_integral hIndep hInt hSqInt hMean hVar ⟨k, hlt⟩ r s a b
        refine ⟨hem.1, ?_⟩
        simp only [Matrix.transpose_apply]
        rw [hem.2]
        by_cases h : (a, r) = (b, s)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
        · have h' : (r, a) ≠ (s, b) := fun h2 ↦
            h (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1)
          simp [h, h']) hQ_int
    have hmat : ∀ ω, (suffixProdAux (W ω) k hk)ᵀ * suffixProdAux (W ω) k hk =
        (W ω ⟨k, hlt⟩)ᵀ * Q ω * ((W ω ⟨k, hlt⟩)ᵀ)ᵀ := fun ω ↦ by
      simp only [Q, suffixProdAux_lt (W ω) hlt, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    refine ⟨fun a b ↦ by simpa only [hmat] using hstep.1 a b, ?_⟩
    simp_rw [hmat]
    rw [hstep.2, hQ_tr]
    have hfilt : Finset.univ.filter (fun j : Fin D ↦ k ≤ j.val) =
        insert ⟨k, hlt⟩ (Finset.univ.filter (fun j : Fin D ↦ k + 1 ≤ j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.prod_insert (by simp)]; ring

private lemma prod_dims_split {D : ℕ} (dims : ℕ → ℕ) (k : Fin D) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin D ↦ k.val + 1 ≤ j.val), (dims j.val : ℝ)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < k.val), (dims (j.val + 1) : ℝ)) =
      ∏ m ∈ Finset.Ico 1 D, (dims m : ℝ) := by
  have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin D ↦ k.val + 1 ≤ j.val), (dims j.val : ℝ)) =
      ∏ m ∈ Finset.Ico (k.val + 1) D, (dims m : ℝ) :=
    Finset.prod_nbij (fun j : Fin D ↦ j.val)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < k.val), (dims (j.val + 1) : ℝ)) =
      ∏ m ∈ Finset.Ico 1 (k.val + 1), (dims m : ℝ) :=
    Finset.prod_nbij (fun j : Fin D ↦ j.val + 1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.succ_pos _, Nat.succ_lt_succ (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun m hm ↦ by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2, mul_comm, Finset.prod_Ico_consecutive _ (by omega) k.isLt]

private lemma prod_sigma_split {D : ℕ} (σ : Fin D → ℝ) (k : Fin D) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin D ↦ k.val + 1 ≤ j.val), (σ j) ^ 2) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < k.val), (σ j) ^ 2) =
      ∏ j ∈ Finset.univ.erase k, (σ j) ^ 2 := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)]
  congr 1; ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    and_true]
  omega

/-- Expected initial sharpness for a `D`-layer linear network with independent zero-mean entries
of layerwise variance `σ_k²` (Proposition 1, eq. 851 of `main.tex`). -/
theorem prop_initial_sharpness {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : ℕ} {dims : ℕ → ℕ} {σ : Fin D → ℝ}
    {W : Ω → WeightTuple D dims} (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (hIndep : iIndepFun (fun idx : WeightEntryIdx D dims ↦ fun ω ↦ W ω idx.1 idx.2.1 idx.2.2) μ)
    (hMeas : ∀ idx : WeightEntryIdx D dims, Measurable fun ω ↦ W ω idx.1 idx.2.1 idx.2.2)
    (hInt : ∀ (k : Fin D) i j, Integrable (fun ω ↦ W ω k i j) μ)
    (hSqInt : ∀ (k : Fin D) i j, Integrable (fun ω ↦ (W ω k i j) ^ 2) μ)
    (hMean : ∀ (k : Fin D) i j, ∫ ω, W ω k i j ∂μ = 0)
    (hVar : ∀ (k : Fin D) i j, ∫ ω, (W ω k i j) ^ 2 ∂μ = (σ k) ^ 2) :
    ∫ ω, linearNetSharpness (W ω) Sx ∂μ =
      (dims D : ℝ) * (∏ k ∈ Finset.Ico 1 D, (dims k : ℝ)) * Sx.trace *
        ∑ k : Fin D, ∏ j ∈ Finset.univ.erase k, (σ j) ^ 2 := by
  have hIndep' : iIndepFun (fun idx : WeightEntryIdx D dims ↦ fun ω ↦ entryOfTuple (W ω) idx) μ :=
    hIndep
  have hMeas' : ∀ idx : WeightEntryIdx D dims, Measurable fun ω ↦ entryOfTuple (W ω) idx := hMeas
  have hterm_indep : ∀ k : Fin D,
      IndepFun (fun ω ↦ ((suffixProd (W ω) k)ᵀ * suffixProd (W ω) k).trace)
        (fun ω ↦ (prefixProd (W ω) k * Sx * (prefixProd (W ω) k)ᵀ).trace) μ := fun k ↦ by
    obtain ⟨gQ, hgQ_m, hgQ_eq⟩ := suffixProdAux_factor (D := D) (dims := dims) (k.val + 1) k.isLt
    obtain ⟨gP, hgP_m, hgP_eq⟩ :=
      prefixProdAux_factor (D := D) (dims := dims) k.val (Nat.le_of_lt k.isLt)
    have hind := hIndep'.indepFun_finset (suffixFilter D dims (k.val + 1))
      (prefixFilter D dims k.val) (Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
        simp only [suffixFilter, prefixFilter, Finset.mem_filter, Finset.mem_univ, true_and]
          at h1 h2
        omega) hMeas'
    have hmQ : Measurable (fun x : suffixFilter D dims (k.val + 1) → ℝ ↦
        ((gQ x)ᵀ * gQ x).trace) := by
      rw [show (fun x ↦ ((gQ x)ᵀ * gQ x).trace) = fun x ↦
        ∑ r : Fin (dims (k.val + 1)), ∑ u : Fin (dims D), gQ x u r * gQ x u r from
          funext fun x ↦ by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]]
      exact Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun u _ ↦
        (hgQ_m u r).mul (hgQ_m u r)
    have hmP : Measurable (fun x : prefixFilter D dims k.val → ℝ ↦
        (gP x * Sx * (gP x)ᵀ).trace) := by
      rw [show (fun x ↦ (gP x * Sx * (gP x)ᵀ).trace) = fun x ↦ ∑ r : Fin (dims k.val),
        ∑ u : Fin (dims 0), (∑ v : Fin (dims 0), gP x r v * Sx v u) * gP x r u from
          funext fun x ↦ by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]]
      exact Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun u _ ↦
        (Finset.measurable_sum _ fun v _ ↦ (hgP_m r v).mul measurable_const).mul (hgP_m r u)
    convert hind.comp hmQ hmP using 1
    · ext ω; dsimp only [Function.comp_apply]; rw [suffixProd_def, hgQ_eq (W ω)]
    · ext ω; dsimp only [Function.comp_apply]; rw [prefixProd_def, hgP_eq (W ω)]
  have hQ_res := suffixProdAux_expected_trace hIndep' hMeas' hInt hSqInt hMean hVar
  have hP_res := prefixProdAux_expected_trace Sx hIndep' hMeas' hInt hSqInt hMean hVar
  have hQ_int : ∀ k : Fin D,
      Integrable (fun ω ↦ ((suffixProd (W ω) k)ᵀ * suffixProd (W ω) k).trace) μ := fun k ↦ by
    rw [show (fun ω ↦ ((suffixProd (W ω) k)ᵀ * suffixProd (W ω) k).trace) =
        fun ω ↦ ∑ r : Fin (dims (k.val + 1)),
          ((suffixProdAux (W ω) (k.val + 1) k.isLt)ᵀ *
            suffixProdAux (W ω) (k.val + 1) k.isLt) r r from
      funext fun ω ↦ by rw [suffixProd_def]; rfl]
    exact integrable_finsetSum _ fun r _ ↦ (hQ_res (k.val + 1) k.isLt).1 r r
  have hP_int : ∀ k : Fin D,
      Integrable (fun ω ↦ (prefixProd (W ω) k * Sx * (prefixProd (W ω) k)ᵀ).trace) μ := fun k ↦ by
    rw [show (fun ω ↦ (prefixProd (W ω) k * Sx * (prefixProd (W ω) k)ᵀ).trace) =
        fun ω ↦ ∑ r : Fin (dims k.val),
          (prefixProdAux (W ω) k.val (Nat.le_of_lt k.isLt) * Sx *
            (prefixProdAux (W ω) k.val (Nat.le_of_lt k.isLt))ᵀ) r r from
      funext fun ω ↦ by rw [prefixProd_def]; rfl]
    exact integrable_finsetSum _ fun r _ ↦ (hP_res k.val (Nat.le_of_lt k.isLt)).1 r r
  have hprod_int : ∀ k : Fin D,
      Integrable (fun ω ↦ ((suffixProd (W ω) k)ᵀ * suffixProd (W ω) k).trace *
        (prefixProd (W ω) k * Sx * (prefixProd (W ω) k)ᵀ).trace) μ := fun k ↦
    (hterm_indep k).integrable_mul (hQ_int k) (hP_int k)
  rw [show (fun ω ↦ linearNetSharpness (W ω) Sx) = fun ω ↦ ∑ k : Fin D,
        ((suffixProd (W ω) k)ᵀ * suffixProd (W ω) k).trace *
          (prefixProd (W ω) k * Sx * (prefixProd (W ω) k)ᵀ).trace from
      funext fun ω ↦ linearNetSharpness_def (W ω) Sx,
    integral_finsetSum _ fun k _ ↦ hprod_int k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hterm_indep k).integral_fun_mul_eq_mul_integral (hQ_int k).aestronglyMeasurable
    (hP_int k).aestronglyMeasurable,
    show (fun ω ↦ ((suffixProd (W ω) k)ᵀ * suffixProd (W ω) k).trace) =
      fun ω ↦ ((suffixProdAux (W ω) (k.val + 1) k.isLt)ᵀ *
        suffixProdAux (W ω) (k.val + 1) k.isLt).trace from
      funext fun ω ↦ by rw [suffixProd_def],
    show (fun ω ↦ (prefixProd (W ω) k * Sx * (prefixProd (W ω) k)ᵀ).trace) =
      fun ω ↦ (prefixProdAux (W ω) k.val (Nat.le_of_lt k.isLt) * Sx *
        (prefixProdAux (W ω) k.val (Nat.le_of_lt k.isLt))ᵀ).trace from
      funext fun ω ↦ by rw [prefixProd_def],
    (hQ_res (k.val + 1) k.isLt).2, (hP_res k.val (Nat.le_of_lt k.isLt)).2]
  simp only [Finset.prod_mul_distrib]
  calc
    (dims D : ℝ) *
        ((∏ x ∈ Finset.univ.filter (fun j : Fin D ↦ k.val + 1 ≤ j.val), (dims x.val : ℝ)) *
          ∏ x ∈ Finset.univ.filter (fun j : Fin D ↦ k.val + 1 ≤ j.val), σ x ^ 2) *
        (Sx.trace *
          ((∏ x ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < k.val), (dims (x.val + 1) : ℝ)) *
            ∏ x ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < k.val), σ x ^ 2))
      = (dims D : ℝ) *
          ((∏ x ∈ Finset.univ.filter (fun j : Fin D ↦ k.val + 1 ≤ j.val), (dims x.val : ℝ)) *
            ∏ x ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < k.val), (dims (x.val + 1) : ℝ)) *
          Sx.trace *
          ((∏ x ∈ Finset.univ.filter (fun j : Fin D ↦ k.val + 1 ≤ j.val), σ x ^ 2) *
            ∏ x ∈ Finset.univ.filter (fun j : Fin D ↦ j.val < k.val), σ x ^ 2) := by ring
    _ = (dims D : ℝ) * (∏ m ∈ Finset.Ico 1 D, (dims m : ℝ)) * Sx.trace *
          ∏ j ∈ Finset.univ.erase k, σ j ^ 2 := by rw [prod_dims_split dims k, prod_sigma_split σ k]

/-- Canonical product Gaussian measure on all entries of a `D`-layer linear network, where each
entry of layer `k` is distributed as `N(0, σ_k²)`. -/
noncomputable def gaussianInitMeasure (D : ℕ) (dims : ℕ → ℕ) (σ : Fin D → ℝ) :
    Measure (WeightEntryIdx D dims → ℝ) :=
  Measure.pi fun idx ↦ gaussianReal 0 ⟨(σ idx.1) ^ 2, sq_nonneg _⟩

/-- Weight tuple constructed from a sample `ω : WeightEntryIdx D dims → ℝ`. -/
def gaussianInitWeights {D : ℕ} {dims : ℕ → ℕ} (ω : WeightEntryIdx D dims → ℝ) :
    WeightTuple D dims :=
  fun k i j ↦ ω ⟨k, i, j⟩

/-- Proposition 1 (`prop:initial_sharpness`, eq. 851) instantiated on the canonical i.i.d. Gaussian
product measure `Measure.pi` of `gaussianReal 0 ⟨σ_k², _⟩`. -/
theorem prop_initial_sharpness_gaussian (D : ℕ) (dims : ℕ → ℕ) (σ : Fin D → ℝ)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    ∫ ω, linearNetSharpness (gaussianInitWeights ω) Sx ∂gaussianInitMeasure D dims σ =
      (dims D : ℝ) * (∏ k ∈ Finset.Ico 1 D, (dims k : ℝ)) * Sx.trace *
        ∑ k : Fin D, ∏ j ∈ Finset.univ.erase k, (σ j) ^ 2 := by
  let ν : WeightEntryIdx D dims → Measure ℝ :=
    fun idx ↦ gaussianReal 0 ⟨(σ idx.1) ^ 2, sq_nonneg _⟩
  have : ∀ idx, IsProbabilityMeasure (ν idx) :=
    fun idx ↦ instIsProbabilityMeasureGaussianReal 0 ⟨(σ idx.1) ^ 2, sq_nonneg _⟩
  have : IsProbabilityMeasure (gaussianInitMeasure D dims σ) := by
    dsimp only [gaussianInitMeasure]; exact Measure.pi.instIsProbabilityMeasure _
  have hmp : ∀ idx, MeasurePreserving (Function.eval idx) (gaussianInitMeasure D dims σ) (ν idx) :=
    fun idx ↦ measurePreserving_eval ν idx
  refine prop_initial_sharpness Sx (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun idx ↦ measurable_pi_apply idx) ?_ ?_ ?_ ?_
  · intro k i j
    have h1 : Integrable (id : ℝ → ℝ) (ν ⟨k, i, j⟩) := (memLp_id_gaussianReal 1).integrable le_rfl
    exact ((hmp ⟨k, i, j⟩).integrable_comp h1.aestronglyMeasurable).mpr h1
  · intro k i j
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (ν ⟨k, i, j⟩) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact ((hmp ⟨k, i, j⟩).integrable_comp h2.aestronglyMeasurable).mpr h2
  · intro k i j
    have h1 : ∫ ω, Function.eval (⟨k, i, j⟩ : WeightEntryIdx D dims) ω
        ∂gaussianInitMeasure D dims σ = ∫ x : ℝ, x ∂ν ⟨k, i, j⟩ := by
      have hm := (hmp ⟨k, i, j⟩).map_eq
      rw [← hm]
      exact (integral_map (hmp ⟨k, i, j⟩).measurable.aemeasurable
        (continuous_id.aestronglyMeasurable)).symm
    simpa [ν, gaussianInitWeights] using h1.trans integral_id_gaussianReal
  · intro k i j
    have h2 : ∫ ω, Function.eval (⟨k, i, j⟩ : WeightEntryIdx D dims) ω ^ 2
        ∂gaussianInitMeasure D dims σ = ∫ x : ℝ, x ^ 2 ∂ν ⟨k, i, j⟩ := by
      have hm := (hmp ⟨k, i, j⟩).map_eq
      rw [← hm]
      exact (integral_map (hmp ⟨k, i, j⟩).measurable.aemeasurable
        ((continuous_pow 2).aestronglyMeasurable)).symm
    have h3 : ∫ x : ℝ, x ^ 2 ∂ν ⟨k, i, j⟩ = (σ k) ^ 2 := by
      change ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 ⟨(σ k) ^ 2, sq_nonneg _⟩ =
        ((⟨(σ k) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ)
      exact integral_sq_gaussianReal_zero ⟨(σ k) ^ 2, sq_nonneg _⟩
    exact h2.trans h3

/-- Uniform-width and uniform-variance specialization of Proposition 1 (eq. 856):
if `dims k = d` for all `1 ≤ k < D` and `σ k = s` for all `k`, then
`𝔼[T(W)] = D · d_y · Tr(Sx) · (d s²)^{D-1}`. -/
theorem prop_initial_sharpness_uniform {D d : ℕ} (dims : ℕ → ℕ) (σ : Fin D → ℝ)
    (s : ℝ) (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (hdims : ∀ k, 1 ≤ k → k < D → dims k = d) (hσ : ∀ k : Fin D, σ k = s) :
    ∫ ω, linearNetSharpness (gaussianInitWeights ω) Sx ∂gaussianInitMeasure D dims σ =
      (D : ℝ) * (dims D : ℝ) * Sx.trace * ((d : ℝ) * s ^ 2) ^ (D - 1) := by
  rw [prop_initial_sharpness_gaussian]
  have hprod_d : ∏ k ∈ Finset.Ico 1 D, (dims k : ℝ) = (d : ℝ) ^ (D - 1) := by
    rw [Finset.prod_congr rfl fun k hk ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk; rw [hdims k h1 h2], Finset.prod_const, Nat.card_Ico]
  have hsum_s : ∑ k : Fin D, ∏ j ∈ Finset.univ.erase k, (σ j) ^ 2 =
      (D : ℝ) * (s ^ 2) ^ (D - 1) := by
    have hterm : ∀ k : Fin D, ∏ j ∈ Finset.univ.erase k, (σ j) ^ 2 = (s ^ 2) ^ (D - 1) := fun k ↦ by
      rw [Finset.prod_congr rfl fun j _ ↦ by rw [hσ j], Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hprod_d, hsum_s, mul_pow]; ring

/-- Xavier initialization corollary for uniform-width networks (`main.tex:871`):
taking `d_k = d > 0` and `σ_k² = 2 / (d + d)`, expected initial sharpness is `D · d_y · Tr(Sx)`. -/
theorem prop_initial_sharpness_xavier_uniform {D d : ℕ} (hd : 0 < d)
    (dims : ℕ → ℕ) (σ : Fin D → ℝ) (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (hdims : ∀ k, 1 ≤ k → k < D → dims k = d)
    (hxavier : ∀ k : Fin D, σ k = Real.sqrt (2 / ((d : ℝ) + (d : ℝ)))) :
    ∫ ω, linearNetSharpness (gaussianInitWeights ω) Sx ∂gaussianInitMeasure D dims σ =
      (D : ℝ) * (dims D : ℝ) * Sx.trace := by
  rw [prop_initial_sharpness_uniform dims σ (Real.sqrt (2 / ((d : ℝ) + (d : ℝ)))) Sx hdims hxavier]
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hone : (d : ℝ) * (Real.sqrt (2 / ((d : ℝ) + (d : ℝ)))) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hdpos.ne']; ring
  rw [hone, one_pow, mul_one]

/-- Kaiming linear-activation initialization corollary for uniform-width networks (`main.tex:871`):
taking `d_k = d > 0` and `σ_k² = 1 / d`, expected initial sharpness is `D · d_y · Tr(Sx)`. -/
theorem prop_initial_sharpness_kaiming_uniform {D d : ℕ} (hd : 0 < d)
    (dims : ℕ → ℕ) (σ : Fin D → ℝ) (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (hdims : ∀ k, 1 ≤ k → k < D → dims k = d)
    (hkaiming : ∀ k : Fin D, σ k = Real.sqrt (1 / (d : ℝ))) :
    ∫ ω, linearNetSharpness (gaussianInitWeights ω) Sx ∂gaussianInitMeasure D dims σ =
      (D : ℝ) * (dims D : ℝ) * Sx.trace := by
  rw [prop_initial_sharpness_uniform dims σ (Real.sqrt (1 / (d : ℝ))) Sx hdims hkaiming]
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hone : (d : ℝ) * (Real.sqrt (1 / (d : ℝ))) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hdpos.ne']
  rw [hone, one_pow, mul_one]

end Papers.arxiv_2602_05065

end
