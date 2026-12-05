module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand

/-!
# Cover-Free Indexed Families

This module develops `Finset.IsCoverFreeFamily`, the logarithmic probabilistic existence theorem
`Finset.exists_isCoverFreeFamily_log`, and the polynomial Erdős–Frankl–Füredi / Linial existence
theorems `Finset.exists_isCoverFreeFamily_poly` and `Finset.exists_isCoverFreeFamily_quad`,
supporting Linial's LOCAL color reduction in Section 5 (`\label{sec:marker-efficient}`) of
Dogon–Vidick (`arXiv:2607.20135v1`).

## Main declarations

- `Finset.IsCoverFreeFamily`: $\Delta$-cover-free indexed family predicate, with `_def`,
  `Finset.isCoverFreeFamily_iff_sdiff_nonempty`, `Finset.isCoverFreeFamily_iff_not_subset`,
  monotonicity, embedding, reindexing, and singleton lemmas.
- `Finset.exists_isCoverFreeFamily_log`: existence of a $\Delta$-cover-free family of $N$ sets
  in `Fin (5 * ⌈(Δ : ℝ) ^ 2 * Real.log N⌉₊)`.
- `Finset.exists_isCoverFreeFamily_poly`, `Finset.exists_isCoverFreeFamily_quad`: polynomial
  cover-free constructions yielding `Fin (576 * Δ ^ 2)` and `Fin (1764 * Δ ^ 2)`.

## Source correspondence

From `main_v1.tex` (`arXiv:2607.20135v1`):

- `\label{lem:loca_alg_col_red}`: `Finset.IsCoverFreeFamily`,
  `Finset.exists_isCoverFreeFamily_log`, `Finset.exists_isCoverFreeFamily_poly`,
  `Finset.exists_isCoverFreeFamily_quad`.
-/

@[expose] public section

namespace Papers.arxiv_2607_20135

namespace Finset

open _root_.Finset

/-- An indexed family `S : ι → Finset α` is `Δ`-cover-free if for every index `c₀ : ι` and every
finite set `K : Finset ι` with `c₀ ∉ K` and `K.card ≤ Δ`, some element of `S c₀` belongs to none
of the sets `S c` for `c ∈ K`. -/
def IsCoverFreeFamily (Δ : ℕ) {ι α : Type*} (S : ι → Finset α) : Prop :=
  ∀ (c₀ : ι) (K : Finset ι), c₀ ∉ K → K.card ≤ Δ → ∃ x ∈ S c₀, ∀ c ∈ K, x ∉ S c

/-- Definitional unfolding of `Finset.IsCoverFreeFamily`. -/
theorem isCoverFreeFamily_def (Δ : ℕ) {ι α : Type*} (S : ι → Finset α) :
    IsCoverFreeFamily Δ S ↔
      ∀ (c₀ : ι) (K : Finset ι), c₀ ∉ K → K.card ≤ Δ → ∃ x ∈ S c₀, ∀ c ∈ K, x ∉ S c :=
  Iff.rfl

@[simp, grind =]
theorem isCoverFreeFamily_iff_sdiff_nonempty {Δ : ℕ} {ι α : Type*} [DecidableEq α]
    {S : ι → Finset α} :
    IsCoverFreeFamily Δ S ↔
      ∀ (c₀ : ι) (K : Finset ι), c₀ ∉ K → K.card ≤ Δ → (S c₀ \ K.biUnion S).Nonempty := by
  rw [isCoverFreeFamily_def]
  refine forall₂_congr fun c₀ K ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  simp [Finset.Nonempty, Finset.mem_sdiff, Finset.mem_biUnion]

/-- Characterization of `Finset.IsCoverFreeFamily` via non-containment in `K.biUnion S`. -/
theorem isCoverFreeFamily_iff_not_subset {Δ : ℕ} {ι α : Type*} [DecidableEq α]
    {S : ι → Finset α} :
    IsCoverFreeFamily Δ S ↔
      ∀ (c₀ : ι) (K : Finset ι), c₀ ∉ K → K.card ≤ Δ → ¬ S c₀ ⊆ K.biUnion S := by
  rw [isCoverFreeFamily_def]
  refine forall₂_congr fun c₀ K ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  simp [Finset.subset_iff]

/-- Monotonicity of `Finset.IsCoverFreeFamily` in the degree parameter `Δ`. -/
theorem IsCoverFreeFamily.mono_left {Δ₁ Δ₂ : ℕ} {ι α : Type*} {S : ι → Finset α}
    (hS : IsCoverFreeFamily Δ₂ S) (hΔ : Δ₁ ≤ Δ₂) : IsCoverFreeFamily Δ₁ S :=
  fun c₀ K hc₀ hK ↦ hS c₀ K hc₀ (hK.trans hΔ)

/-- Mapping the ground type along an embedding preserves `Finset.IsCoverFreeFamily`. -/
theorem IsCoverFreeFamily.map_embedding {Δ : ℕ} {ι α β : Type*} {S : ι → Finset α}
    (hS : IsCoverFreeFamily Δ S) (e : α ↪ β) :
    IsCoverFreeFamily Δ (fun c ↦ (S c).map e) := by
  intro c₀ K hc₀ hK
  obtain ⟨x, hx, hnot⟩ := hS c₀ K hc₀ hK
  refine ⟨e x, Finset.mem_map_of_mem e hx, fun c hc hmem ↦ ?_⟩
  obtain ⟨y, hy, hyeq⟩ := Finset.mem_map.mp hmem
  exact hnot c hc (e.injective hyeq ▸ hy)

/-- Precomposing an indexed cover-free family with an injective reindexing preserves
`Finset.IsCoverFreeFamily`. -/
theorem IsCoverFreeFamily.comp_injective {Δ : ℕ} {ι κ α : Type*} {S : κ → Finset α}
    (hS : IsCoverFreeFamily Δ S) {g : ι → κ} (hg : Function.Injective g) :
    IsCoverFreeFamily Δ (S ∘ g) := by
  classical
  intro c₀ K hc₀ hK
  have hnotMem : g c₀ ∉ K.image g := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun c hc heq ↦ hc₀ (hg heq ▸ hc)
  obtain ⟨x, hx, hnot⟩ := hS (g c₀) (K.image g) hnotMem (Finset.card_image_le.trans hK)
  exact ⟨x, hx, fun c hc ↦ hnot (g c) (Finset.mem_image_of_mem g hc)⟩

/-- Any injective assignment of singletons forms a `Δ`-cover-free family for every `Δ`. -/
theorem isCoverFreeFamily_singletons (Δ : ℕ) {ι α : Type*} {f : ι → α}
    (hf : Function.Injective f) :
    IsCoverFreeFamily Δ (fun c ↦ {f c}) := by
  intro c₀ K hc₀ _
  refine ⟨f c₀, Finset.mem_singleton_self _, fun c hc hmem ↦ hc₀ ?_⟩
  rw [Finset.mem_singleton] at hmem
  exact hf hmem.symm ▸ hc

private lemma six_pow_le_choose_five_mul_two_mul (k : ℕ) :
    6 ^ k ≤ Nat.choose (5 * k) (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let A := (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1)
    let B := (2 * k + 2) * (2 * k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1))
    have hsub1 : 5 * k - 2 * k = 3 * k := by omega
    have hsub2 : 5 * (k + 1) - 2 * (k + 1) = 3 * k + 3 := by omega
    have h5eq : 5 * (k + 1) = 5 * k + 5 := by ring
    have h2eq : 2 * (k + 1) = 2 * k + 2 := by ring
    have hfac5 : (5 * (k + 1)).factorial = A * (5 * k).factorial := by
      rw [h5eq]
      simp only [A, Nat.factorial_succ]
      ring
    have hfac2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [h2eq]
      simp only [Nat.factorial_succ]
      ring
    have hfac3 : (3 * k + 3).factorial =
        (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
      simp only [Nat.factorial_succ]
      ring
    have hid1 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 5 * k by omega)
    rw [hsub1] at hid1
    have hid2 :=
      Nat.choose_mul_factorial_mul_factorial (show 2 * (k + 1) ≤ 5 * (k + 1) by omega)
    rw [hsub2, hfac5, hfac2, hfac3] at hid2
    have hmul :
        (Nat.choose (5 * (k + 1)) (2 * (k + 1)) * B) * ((2 * k).factorial * (3 * k).factorial) =
        (Nat.choose (5 * k) (2 * k) * A) * ((2 * k).factorial * (3 * k).factorial) := by
      calc (Nat.choose (5 * (k + 1)) (2 * (k + 1)) * B) *
            ((2 * k).factorial * (3 * k).factorial)
          = Nat.choose (5 * (k + 1)) (2 * (k + 1)) *
              ((2 * k + 2) * (2 * k + 1) * (2 * k).factorial) *
              ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial) := by
            simp only [B]; ring
        _ = A * (5 * k).factorial := hid2
        _ = A * (Nat.choose (5 * k) (2 * k) * (2 * k).factorial * (3 * k).factorial) := by
            rw [← hid1]
        _ = (Nat.choose (5 * k) (2 * k) * A) * ((2 * k).factorial * (3 * k).factorial) := by
            ring
    have hfpos : 0 < (2 * k).factorial * (3 * k).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hCB : Nat.choose (5 * (k + 1)) (2 * (k + 1)) * B = Nat.choose (5 * k) (2 * k) * A :=
      Nat.eq_of_mul_eq_mul_right hfpos hmul
    have hAB : 6 * B ≤ A := by
      have hid : A = 6 * B +
          (k + 1) * (2477 * k ^ 4 + 4630 * k ^ 3 + 2935 * k ^ 2 + 710 * k + 48) := by
        dsimp [A, B]; ring
      omega
    have hBpos : 0 < B := by positivity
    have hstep : 6 * Nat.choose (5 * k) (2 * k) ≤ Nat.choose (5 * (k + 1)) (2 * (k + 1)) := by
      refine Nat.le_of_mul_le_mul_right ?_ hBpos
      calc 6 * Nat.choose (5 * k) (2 * k) * B
          = Nat.choose (5 * k) (2 * k) * (6 * B) := by ring
        _ ≤ Nat.choose (5 * k) (2 * k) * A := Nat.mul_le_mul_left _ hAB
        _ = Nat.choose (5 * (k + 1)) (2 * (k + 1)) * B := hCB.symm
    calc 6 ^ (k + 1) = 6 * 6 ^ k := by ring
      _ ≤ 6 * Nat.choose (5 * k) (2 * k) := Nat.mul_le_mul_left 6 ih
      _ ≤ Nat.choose (5 * (k + 1)) (2 * (k + 1)) := hstep

private lemma choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hkn : k + 1 ≤ n
    · have h1 : Nat.choose n (k + 1) ≤ Nat.choose n (k + 1) * (k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h2 : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
        simpa using Nat.choose_succ_right_eq n k
      calc Nat.choose n (k + 1) ≤ Nat.choose n k * (n - k) := h2 ▸ h1
        _ ≤ n ^ k * n := Nat.mul_le_mul ih (Nat.sub_le n k)
        _ = n ^ (k + 1) := by ring
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkn)]
      exact Nat.zero_le _

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {w : β → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion t, w x ≤ ∑ a ∈ s, ∑ x ∈ t a, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, w x ≤ ∑ x ∈ t a, w x + ∑ x ∈ s.biUnion t, w x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := w)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, w x := Finset.sum_nonneg fun x _ ↦ hw x
      linarith
    linarith

private lemma prod_bound_prob_two {N M : ℕ} (hN : 2 ≤ N)
    (hM : M = 5 * ⌈(2 : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊) :
    (N : ℝ) * (Nat.choose (N - 1) 2 : ℝ) * (1 - (1 / 3 : ℝ) * (1 - 1 / 3) ^ 2) ^ M < 1 := by
  let L : ℕ := ⌈(2 : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊
  have hL_pos : 1 ≤ L := by
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    exact Nat.ceil_pos.mpr (by positivity)
  have hqval : (1 - (1 / 3 : ℝ) * (1 - 1 / 3) ^ 2) = 23 / 27 := by norm_num
  have h23 : (23 / 27 : ℝ) ^ 5 < 9 / 20 := by norm_num
  have he3 : Real.exp 3 < 21 := by
    have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 3 < (68 / 25 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by omega)
    rw [hexp3]
    linarith [show (68 / 25 : ℝ) ^ 3 < 21 by norm_num]
  let u : ℝ := (23 / 27 : ℝ) ^ 5 * Real.exp (3 / 4 : ℝ)
  have hu_pos : 0 < u := by positivity
  have hu4 : u ^ 4 < 1 := by
    have h1 : u ^ 4 = ((23 / 27 : ℝ) ^ 5) ^ 4 * Real.exp 3 := by
      dsimp [u]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      norm_num
    have h2 : ((23 / 27 : ℝ) ^ 5) ^ 4 < (9 / 20 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h23 (by positivity) (by omega)
    rw [h1]
    nlinarith [Real.exp_pos 3, show (9 / 20 : ℝ) ^ 4 * 21 < 1 by norm_num]
  have hu_lt : u < 1 := by
    by_contra hge
    have h1 : 1 ≤ u ^ 4 := one_le_pow₀ (not_lt.mp hge)
    linarith
  have huL_lt : u ^ L < 1 := by
    calc u ^ L ≤ u ^ 1 := pow_le_pow_of_le_one hu_pos.le hu_lt.le hL_pos
      _ = u := pow_one u
      _ < 1 := hu_lt
  have huL_eq : u ^ L = (23 / 27 : ℝ) ^ M * Real.exp (3 * (L : ℝ) / 4) := by
    dsimp [u]
    rw [mul_pow, ← pow_mul, ← hM, ← Real.exp_nat_mul]
    congr 2
    ring
  have hN3_le : (N : ℝ) ^ 3 ≤ Real.exp (3 * (L : ℝ) / 4) := by
    have hceil : (2 : ℝ) ^ 2 * Real.log (N : ℝ) ≤ (L : ℝ) :=
      Nat.le_ceil ((2 : ℝ) ^ 2 * Real.log (N : ℝ))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN3_exp : (N : ℝ) ^ 3 = Real.exp (3 * Real.log (N : ℝ)) := by
      rw [show (3 : ℝ) * Real.log (N : ℝ) = (3 : ℕ) * Real.log (N : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hN_pos]
    rw [hN3_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcomb_nat : N * Nat.choose (N - 1) 2 ≤ N ^ 3 := by
    calc N * Nat.choose (N - 1) 2 ≤ N * (N - 1) ^ 2 := Nat.mul_le_mul_left N (choose_le_pow _ 2)
      _ ≤ N * N ^ 2 := Nat.mul_le_mul_left N (Nat.pow_le_pow_left (Nat.sub_le N 1) 2)
      _ = N ^ 3 := by ring
  have hcomb : (N : ℝ) * (Nat.choose (N - 1) 2 : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast hcomb_nat
  rw [hqval]
  calc (N : ℝ) * (Nat.choose (N - 1) 2 : ℝ) * (23 / 27 : ℝ) ^ M
      ≤ (N : ℝ) ^ 3 * (23 / 27 : ℝ) ^ M := by gcongr
    _ ≤ Real.exp (3 * (L : ℝ) / 4) * (23 / 27 : ℝ) ^ M := by gcongr
    _ = u ^ L := by rw [huL_eq, mul_comm]
    _ < 1 := huL_lt

private lemma prod_bound_prob_ge_three {Δ N M : ℕ} (hΔ : 3 ≤ Δ) (hN : 2 ≤ N)
    (hM : M = 5 * ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊) :
    (N : ℝ) * (Nat.choose (N - 1) Δ : ℝ) *
      (1 - (1 / ((Δ : ℝ) + 1)) * (1 - 1 / ((Δ : ℝ) + 1)) ^ Δ) ^ M < 1 := by
  let p : ℝ := 1 / ((Δ : ℝ) + 1)
  let q : ℝ := p * (1 - p) ^ Δ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hp_pos : 0 < p := by positivity
  have hp1_pos : 0 < 1 - p := by
    have : 1 - p = (Δ : ℝ) / ((Δ : ℝ) + 1) := by dsimp [p]; field_simp; ring
    rw [this]; positivity
  have hq_pos : 0 < q := by positivity
  have hq_lt_one : q < 1 := by
    have hp_lt : p < 1 := by
      dsimp [p]
      rw [div_lt_one (by positivity)]
      linarith
    have hpow_le : (1 - p) ^ Δ ≤ 1 := pow_le_one₀ hp1_pos.le (by linarith)
    nlinarith
  have he_pow : (1 + 1 / (Δ : ℝ)) ^ Δ < Real.exp 1 := by
    have hlt := Real.add_one_lt_exp (show (1 / (Δ : ℝ)) ≠ 0 by positivity)
    rw [add_comm] at hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (show Δ ≠ 0 by omega)
    rw [← Real.exp_nat_mul] at hpow
    have hmul : (Δ : ℝ) * (1 / (Δ : ℝ)) = 1 := by field_simp
    rwa [hmul] at hpow
  have hq_ident : q * (((Δ : ℝ) + 1) * (1 + 1 / (Δ : ℝ)) ^ Δ) = 1 := by
    have hbase : (1 - p) * (1 + 1 / (Δ : ℝ)) = 1 := by
      dsimp [p]; field_simp; ring
    have hpow : (1 - p) ^ Δ * (1 + 1 / (Δ : ℝ)) ^ Δ = 1 := by
      rw [← mul_pow, hbase, one_pow]
    calc q * (((Δ : ℝ) + 1) * (1 + 1 / (Δ : ℝ)) ^ Δ)
        = (p * ((Δ : ℝ) + 1)) * ((1 - p) ^ Δ * (1 + 1 / (Δ : ℝ)) ^ Δ) := by
          dsimp [q]; ring
      _ = 1 * 1 := by
          rw [hpow]
          have hpD : p * ((Δ : ℝ) + 1) = 1 := by dsimp [p]; field_simp
          rw [hpD]
      _ = 1 := mul_one 1
  have hq_gt : 1 < q * ((Δ : ℝ) + 1) * Real.exp 1 := by
    have hpos_qD : 0 < q * ((Δ : ℝ) + 1) := by positivity
    calc 1 = (q * ((Δ : ℝ) + 1)) * (1 + 1 / (Δ : ℝ)) ^ Δ := by
          rw [mul_assoc, hq_ident]
      _ < (q * ((Δ : ℝ) + 1)) * Real.exp 1 := mul_lt_mul_of_pos_left he_pow hpos_qD
  have hquad : Real.exp 1 * ((Δ : ℝ) + 1) ^ 2 < 5 * (Δ : ℝ) ^ 2 := by
    have hΔ3 : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hsq : 9 * ((Δ : ℝ) + 1) ^ 2 ≤ 16 * (Δ : ℝ) ^ 2 := by nlinarith
    have he1 : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hM_ge : 5 * (Δ : ℝ) ^ 2 * Real.log (N : ℝ) ≤ (M : ℝ) := by
    rw [hM, Nat.cast_mul, Nat.cast_ofNat]
    have hceil := Nat.le_ceil ((Δ : ℝ) ^ 2 * Real.log (N : ℝ))
    linarith
  have hqM_gt : ((Δ : ℝ) + 1) * Real.log (N : ℝ) < q * (M : ℝ) := by
    have hpos1 : 0 < ((Δ : ℝ) + 1) * Real.log (N : ℝ) := by positivity
    have hpos2 : 0 < q * Real.log (N : ℝ) := by positivity
    calc ((Δ : ℝ) + 1) * Real.log (N : ℝ)
        = 1 * (((Δ : ℝ) + 1) * Real.log (N : ℝ)) := (one_mul _).symm
      _ < (q * ((Δ : ℝ) + 1) * Real.exp 1) * (((Δ : ℝ) + 1) * Real.log (N : ℝ)) :=
          mul_lt_mul_of_pos_right hq_gt hpos1
      _ = (Real.exp 1 * ((Δ : ℝ) + 1) ^ 2) * (q * Real.log (N : ℝ)) := by ring
      _ < (5 * (Δ : ℝ) ^ 2) * (q * Real.log (N : ℝ)) :=
          mul_lt_mul_of_pos_right hquad hpos2
      _ = q * (5 * (Δ : ℝ) ^ 2 * Real.log (N : ℝ)) := by ring
      _ ≤ q * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge hq_pos.le
  have hM_ne : M ≠ 0 := by
    have hceil_pos : 0 < ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  have h1q_pow : (1 - q) ^ M < Real.exp (- (((Δ : ℝ) + 1) * Real.log (N : ℝ))) := by
    have hlt : 1 - q < Real.exp (-q) := by
      have h := Real.add_one_lt_exp (show -q ≠ 0 by linarith)
      linarith
    have hpow := pow_lt_pow_left₀ hlt (by linarith) hM_ne
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_lt_exp.mpr ?_)
    linarith
  have hcomb_nat : N * Nat.choose (N - 1) Δ ≤ N ^ (Δ + 1) := by
    calc N * Nat.choose (N - 1) Δ ≤ N * (N - 1) ^ Δ := Nat.mul_le_mul_left N (choose_le_pow _ Δ)
      _ ≤ N * N ^ Δ := Nat.mul_le_mul_left N (Nat.pow_le_pow_left (Nat.sub_le N 1) Δ)
      _ = N ^ (Δ + 1) := by ring
  have hN_exp : (N : ℝ) ^ (Δ + 1) = Real.exp (((Δ : ℝ) + 1) * Real.log (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [show ((Δ : ℝ) + 1) * Real.log (N : ℝ) = ((Δ + 1 : ℕ) : ℝ) * Real.log (N : ℝ) by
      push_cast; rfl, Real.exp_nat_mul, Real.exp_log hN_pos]
  have hcomb : (N : ℝ) * (Nat.choose (N - 1) Δ : ℝ) ≤
      Real.exp (((Δ : ℝ) + 1) * Real.log (N : ℝ)) := by
    rw [← hN_exp]
    exact_mod_cast hcomb_nat
  calc (N : ℝ) * (Nat.choose (N - 1) Δ : ℝ) * (1 - q) ^ M
      ≤ Real.exp (((Δ : ℝ) + 1) * Real.log (N : ℝ)) * (1 - q) ^ M :=
        mul_le_mul_of_nonneg_right hcomb (pow_nonneg (by linarith) M)
    _ < Real.exp (((Δ : ℝ) + 1) * Real.log (N : ℝ)) *
          Real.exp (- (((Δ : ℝ) + 1) * Real.log (N : ℝ))) :=
        mul_lt_mul_of_pos_left h1q_pow (Real.exp_pos _)
    _ = Real.exp 0 := by rw [← Real.exp_add]; ring_nf
    _ = 1 := Real.exp_zero

private lemma exists_isCoverFreeFamily_prob {Δ N M : ℕ} (hΔ : 2 ≤ Δ) (hN : 2 ≤ N)
    (hMN : M < N) (hM : M = 5 * ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊) :
    ∃ S : Fin N → Finset (Fin M), IsCoverFreeFamily Δ S := by
  classical
  have hlog_gt_half : (1 / 2 : ℝ) < Real.log (N : ℝ) := by
    have h2le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hexphalf : Real.exp (1 / 2 : ℝ) < 2 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rwa [Real.lt_log_iff_exp_lt (by positivity)]
    exact lt_of_lt_of_le hlog2 (Real.log_le_log (by positivity) h2le)
  have hΔ_le_pred : Δ ≤ N - 1 := by
    have hΔsq : (Δ : ℝ) ≤ (Δ : ℝ) ^ 2 * Real.log (N : ℝ) := by
      have hΔ2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      nlinarith
    have hceil_ge : Δ ≤ ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊ := by
      have h := hΔsq.trans (Nat.le_ceil ((Δ : ℝ) ^ 2 * Real.log (N : ℝ)))
      exact_mod_cast h
    omega
  let p : ℝ := 1 / ((Δ : ℝ) + 1)
  let q : ℝ := p * (1 - p) ^ Δ
  have hp_pos : 0 < p := by positivity
  have hp1_pos : 0 < 1 - p := by
    have : 1 - p = (Δ : ℝ) / ((Δ : ℝ) + 1) := by dsimp [p]; field_simp; ring
    rw [this]; positivity
  have hq_pos : 0 < q := by positivity
  let bWeight : Bool → ℝ := fun b ↦ if b then p else 1 - p
  have hb_nonneg : ∀ b, 0 ≤ bWeight b := fun b ↦ by
    cases b <;> simp [bWeight, hp_pos.le, hp1_pos.le]
  have hb_sum : ∑ b : Bool, bWeight b = 1 := by
    simp [bWeight]
  let colWeight : (Fin N → Bool) → ℝ := fun g ↦ ∏ c : Fin N, bWeight (g c)
  have hcol_nonneg : ∀ g, 0 ≤ colWeight g := fun g ↦ Finset.prod_nonneg fun c _ ↦ hb_nonneg (g c)
  have hcol_sum : ∑ g : Fin N → Bool, colWeight g = 1 := by
    have h := (Finset.sum_pow' (Finset.univ : Finset Bool) bWeight N).symm
    simp only [Fintype.piFinset_univ] at h
    dsimp [colWeight]
    rw [h, hb_sum, one_pow]
  let matWeight : (Fin M → Fin N → Bool) → ℝ := fun f ↦ ∏ x : Fin M, colWeight (f x)
  have hmat_nonneg : ∀ f, 0 ≤ matWeight f := fun f ↦ Finset.prod_nonneg fun x _ ↦ hcol_nonneg (f x)
  have hmat_sum : ∑ f : Fin M → Fin N → Bool, matWeight f = 1 := by
    have h := (Finset.sum_pow' (Finset.univ : Finset (Fin N → Bool)) colWeight M).symm
    simp only [Fintype.piFinset_univ] at h
    dsimp [matWeight]
    rw [h, hcol_sum, one_pow]
  let goodCols (c₀ : Fin N) (K : Finset (Fin N)) : Finset (Fin N → Bool) :=
    Fintype.piFinset fun c ↦ if c = c₀ then {true} else if c ∈ K then {false} else Finset.univ
  let badCols (c₀ : Fin N) (K : Finset (Fin N)) : Finset (Fin N → Bool) :=
    Finset.univ \ goodCols c₀ K
  let badMats (c₀ : Fin N) (K : Finset (Fin N)) : Finset (Fin M → Fin N → Bool) :=
    Fintype.piFinset fun _ : Fin M ↦ badCols c₀ K
  have hbad_weight : ∀ (c₀ : Fin N) (K : Finset (Fin N)), c₀ ∉ K → K.card = Δ →
      ∑ f ∈ badMats c₀ K, matWeight f = (1 - q) ^ M := by
    intro c₀ K hc₀ hKcard
    have hgood_sum : ∑ g ∈ goodCols c₀ K, colWeight g = q := by
      have hsum_prod : ∑ g ∈ goodCols c₀ K, colWeight g =
          ∏ c : Fin N, ∑ b ∈ (if c = c₀ then ({true} : Finset Bool)
            else if c ∈ K then {false} else Finset.univ), bWeight b := by
        dsimp [goodCols, colWeight]
        exact (Finset.prod_univ_sum (ι := Fin N)
          (fun c ↦ if c = c₀ then ({true} : Finset Bool)
            else if c ∈ K then {false} else Finset.univ)
          (fun _ b ↦ bWeight b)).symm
      trans ∏ c : Fin N, ∑ b ∈ (if c = c₀ then ({true} : Finset Bool)
          else if c ∈ K then {false} else Finset.univ), bWeight b
      · exact hsum_prod
      have hfactor : ∀ c : Fin N,
          (∑ b ∈ (if c = c₀ then ({true} : Finset Bool)
            else if c ∈ K then {false} else Finset.univ), bWeight b) =
            if c = c₀ then p else if c ∈ K then 1 - p else 1 := by
        intro c
        split_ifs
        · simp [bWeight]
        · simp [bWeight]
        · exact hb_sum
      have hprod_split :
          (∏ c : Fin N, if c = c₀ then p else if c ∈ K then 1 - p else 1) =
          (if c₀ = c₀ then p else if c₀ ∈ K then 1 - p else 1) *
            ∏ c ∈ Finset.univ.erase c₀,
              if c = c₀ then p else if c ∈ K then 1 - p else 1 :=
        (Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
          (fun c ↦ if c = c₀ then p else if c ∈ K then 1 - p else 1) (Finset.mem_univ c₀)).symm
      calc (∏ c : Fin N, ∑ b ∈ (if c = c₀ then ({true} : Finset Bool)
              else if c ∈ K then {false} else Finset.univ), bWeight b)
          = ∏ c : Fin N, if c = c₀ then p else if c ∈ K then 1 - p else 1 :=
            Finset.prod_congr rfl fun c _ ↦ hfactor c
        _ = (if c₀ = c₀ then p else if c₀ ∈ K then 1 - p else 1) *
              ∏ c ∈ Finset.univ.erase c₀,
                if c = c₀ then p else if c ∈ K then 1 - p else 1 := hprod_split
        _ = p * ∏ c ∈ Finset.univ.erase c₀, if c ∈ K then 1 - p else 1 := by
            rw [ite_eq_left rfl]
            congr 1
            refine Finset.prod_congr rfl fun c hc ↦ ?_
            exact ite_eq_right (Finset.ne_of_mem_erase hc)
        _ = q := by
            have hKprod : (∏ c ∈ Finset.univ.erase c₀, if c ∈ K then 1 - p else 1) =
                ∏ c : Fin N, if c ∈ K then 1 - p else 1 := by
              rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
                (fun c ↦ if c ∈ K then 1 - p else 1) (Finset.mem_univ c₀),
                ite_eq_right hc₀, one_mul]
            rw [hKprod, Finset.prod_ite_mem_eq, Finset.prod_const, hKcard]
    have hbad_col_sum : ∑ g ∈ badCols c₀ K, colWeight g = 1 - q := by
      dsimp [badCols]
      have hs := Finset.sum_sdiff (Finset.subset_univ (goodCols c₀ K)) (f := colWeight)
      linarith [hcol_sum, hgood_sum]
    have h := (Finset.sum_pow' (badCols c₀ K) colWeight M).symm
    dsimp [badMats, matWeight]
    rw [h, hbad_col_sum]
  let badPairs : Finset (Fin N × Finset (Fin N)) :=
    Finset.univ.biUnion fun c₀ : Fin N ↦
      ((Finset.univ.erase c₀).powersetCard Δ).map
        ⟨fun K ↦ (c₀, K), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hbadPairs_card : badPairs.card = N * Nat.choose (N - 1) Δ := by
    dsimp [badPairs]
    rw [Finset.card_biUnion]
    · simp [Finset.card_erase_of_mem]
    · intro c₁ _ c₂ _ hne
      change Disjoint
        (((Finset.univ.erase c₁).powersetCard Δ).map
          ⟨fun K ↦ (c₁, K), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
        (((Finset.univ.erase c₂).powersetCard Δ).map
          ⟨fun K ↦ (c₂, K), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
      rw [Finset.disjoint_left]
      intro pair hp1 hp2
      obtain ⟨K₁, _, hK₁⟩ := Finset.mem_map.mp hp1
      obtain ⟨K₂, _, hK₂⟩ := Finset.mem_map.mp hp2
      have hfst1 : c₁ = pair.1 := congrArg Prod.fst hK₁
      have hfst2 : c₂ = pair.1 := congrArg Prod.fst hK₂
      exact hne (hfst1.trans hfst2.symm)
  have hbadPairs_mem : ∀ pair ∈ badPairs, pair.1 ∉ pair.2 ∧ pair.2.card = Δ := by
    intro pair hpair
    dsimp [badPairs] at hpair
    obtain ⟨c₀, _, hmap⟩ := Finset.mem_biUnion.mp hpair
    obtain ⟨K, hK, rfl⟩ := Finset.mem_map.mp hmap
    rw [Finset.mem_powersetCard] at hK
    exact ⟨fun hc₀ ↦ (Finset.mem_erase.mp (hK.1 hc₀)).1 rfl, hK.2⟩
  let allBad : Finset (Fin M → Fin N → Bool) := badPairs.biUnion fun pair ↦ badMats pair.1 pair.2
  have hallBad_sum : ∑ f ∈ allBad, matWeight f < 1 := by
    have hle := sum_biUnion_le_of_nonneg badPairs (fun pair ↦ badMats pair.1 pair.2) hmat_nonneg
    have hconst : ∑ pair ∈ badPairs, ∑ f ∈ badMats pair.1 pair.2, matWeight f =
        (N : ℝ) * (Nat.choose (N - 1) Δ : ℝ) * (1 - q) ^ M := by
      have hcongr : ∑ pair ∈ badPairs, ∑ f ∈ badMats pair.1 pair.2, matWeight f =
          ∑ _pair ∈ badPairs, (1 - q) ^ M := by
        refine Finset.sum_congr rfl fun pair hpair ↦ ?_
        obtain ⟨hc₀, hK⟩ := hbadPairs_mem pair hpair
        exact hbad_weight pair.1 pair.2 hc₀ hK
      rw [hcongr, Finset.sum_const, hbadPairs_card, nsmul_eq_mul, Nat.cast_mul]
    have hlt1 : (N : ℝ) * (Nat.choose (N - 1) Δ : ℝ) * (1 - q) ^ M < 1 := by
      rcases eq_or_ne Δ 2 with rfl | hne2
      · have h2 := prod_bound_prob_two hN hM
        have hqeq : q = 1 / 3 * (1 - 1 / 3) ^ 2 := by dsimp [q, p]; norm_num
        rwa [hqeq]
      · exact prod_bound_prob_ge_three (by omega) hN hM
    linarith
  have hexists_good : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hall : allBad = Finset.univ :=
      Finset.eq_univ_of_forall fun f ↦ by
        by_contra hnot
        have : f ∈ Finset.univ \ allBad := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hnot⟩
        rw [hemp] at this
        exact Finset.notMem_empty f this
    rw [hall] at hallBad_sum
    linarith [hmat_sum]
  obtain ⟨f, hf⟩ := hexists_good
  have hf_not_bad : f ∉ allBad := (Finset.mem_sdiff.mp hf).2
  refine ⟨fun c ↦ Finset.univ.filter (fun x ↦ f x c = true), fun c₀ K₀ hc₀ hK₀ ↦ ?_⟩
  have hK₀_sub : K₀ ⊆ Finset.univ.erase c₀ := fun c hc ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hc₀ (heq ▸ hc), Finset.mem_univ c⟩
  have herase_card : (Finset.univ.erase c₀).card = N - 1 := by simp [Finset.card_erase_of_mem]
  have hΔ_le_erase : Δ ≤ (Finset.univ.erase c₀).card := herase_card.symm ▸ hΔ_le_pred
  obtain ⟨K, hK₀K, hKsub, hKcard⟩ :=
    Finset.exists_subsuperset_card_eq hK₀_sub hK₀ hΔ_le_erase
  have hpair_mem : (c₀, K) ∈ badPairs := by
    dsimp [badPairs]
    refine Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ c₀, Finset.mem_map.mpr ⟨K, ?_, rfl⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨hKsub, hKcard⟩
  have hf_not_K : f ∉ badMats c₀ K := fun hmem ↦
    hf_not_bad (Finset.mem_biUnion.mpr ⟨(c₀, K), hpair_mem, hmem⟩)
  dsimp [badMats] at hf_not_K
  rw [Fintype.mem_piFinset, not_forall] at hf_not_K
  obtain ⟨x, hx_not_bad⟩ := hf_not_K
  have hx_good : f x ∈ goodCols c₀ K := by
    dsimp [badCols] at hx_not_bad
    rw [Finset.mem_sdiff, not_and, not_not] at hx_not_bad
    exact hx_not_bad (Finset.mem_univ _)
  dsimp [goodCols] at hx_good
  rw [Fintype.mem_piFinset] at hx_good
  have htrue : f x c₀ = true := by
    have h := hx_good c₀
    simpa using h
  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, htrue⟩, fun c hc hxmem ↦ ?_⟩
  have hfalse : f x c = false := by
    have h := hx_good c
    have hcK : c ∈ K := hK₀K hc
    have hcne : c ≠ c₀ := fun heq ↦ hc₀ (heq ▸ hc)
    rw [ite_eq_right hcne, ite_eq_left hcK, Finset.mem_singleton] at h
    exact h
  have htrue_c := (Finset.mem_filter.mp hxmem).2
  rw [hfalse] at htrue_c
  exact Bool.false_ne_true htrue_c

/-- Existence of a `Δ`-cover-free family of `N` subsets in
`Fin (5 * ⌈(Δ : ℝ) ^ 2 * Real.log N⌉₊)` for every `1 ≤ Δ` and `2 ≤ N`. -/
theorem exists_isCoverFreeFamily_log {Δ N : ℕ} (hΔ : 1 ≤ Δ) (hN : 2 ≤ N) :
    ∃ S : Fin N → Finset (Fin (5 * ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊)),
      IsCoverFreeFamily Δ S := by
  let M := 5 * ⌈(Δ : ℝ) ^ 2 * Real.log (N : ℝ)⌉₊
  by_cases hNM : N ≤ M
  · refine ⟨fun c ↦ {Fin.castLE hNM c}, isCoverFreeFamily_singletons Δ ?_⟩
    exact fun c₁ c₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  · have hMN : M < N := not_le.mp hNM
    rcases eq_or_ne Δ 1 with rfl | hΔne1
    · let k := ⌈Real.log (N : ℝ)⌉₊
      have hMk : M = 5 * k := by simp [M, k]
      have hk_pos : 1 ≤ k :=
        Nat.ceil_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
      have hN_le_6k : N ≤ 6 ^ k := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have he6 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
        have hreal : (N : ℝ) ≤ ((6 ^ k : ℕ) : ℝ) := by
          calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hN_pos).symm
            _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil _)
            _ = (Real.exp 1) ^ k := by
              rw [← Real.exp_nat_mul]
              simp
            _ ≤ (6 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg 1) he6 k
            _ = ((6 ^ k : ℕ) : ℝ) := by norm_cast
        exact_mod_cast hreal
      have hN_le_choose : N ≤ Nat.choose (5 * k) (2 * k) :=
        hN_le_6k.trans (six_pow_le_choose_five_mul_two_mul k)
      let ℱ : Finset (Finset (Fin (5 * k))) :=
        (Finset.univ : Finset (Fin (5 * k))).powersetCard (2 * k)
      have hℱ_card : ℱ.card = Nat.choose (5 * k) (2 * k) := by simp [ℱ]
      let e := ℱ.equivFin
      let S₀ : Fin N → Finset (Fin (5 * k)) := fun c ↦
        (e.symm ⟨c.1, lt_of_lt_of_le c.2 (hℱ_card.symm ▸ hN_le_choose)⟩).1
      have hS₀_inj : Function.Injective S₀ := by
        intro c₁ c₂ h
        have hsub : e.symm ⟨c₁.1, lt_of_lt_of_le c₁.2 (hℱ_card.symm ▸ hN_le_choose)⟩ =
            e.symm ⟨c₂.1, lt_of_lt_of_le c₂.2 (hℱ_card.symm ▸ hN_le_choose)⟩ := Subtype.ext h
        have hfin : (⟨c₁.1, lt_of_lt_of_le c₁.2 (hℱ_card.symm ▸ hN_le_choose)⟩ : Fin ℱ.card) =
            ⟨c₂.1, lt_of_lt_of_le c₂.2 (hℱ_card.symm ▸ hN_le_choose)⟩ := e.symm.injective hsub
        exact Fin.ext (congrArg (Fin.val (n := ℱ.card)) hfin)
      have hS₀_card : ∀ c, (S₀ c).card = 2 * k := fun c ↦
        (Finset.mem_powersetCard.mp (e.symm _).2).2
      have hS₀_cf : IsCoverFreeFamily 1 S₀ := by
        classical
        rw [isCoverFreeFamily_iff_not_subset]
        intro c₀ K hc₀ hK hsub
        rcases K.eq_empty_or_nonempty with rfl | hKne
        · simp only [Finset.biUnion_empty, Finset.subset_empty] at hsub
          have hcard0 := hS₀_card c₀
          rw [hsub, Finset.card_empty] at hcard0
          omega
        · obtain ⟨c₁, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hK (Finset.card_pos.mpr hKne))
          rw [Finset.singleton_biUnion] at hsub
          have hc1_ne : c₀ ≠ c₁ := fun heq ↦ hc₀ (heq ▸ Finset.mem_singleton_self c₁)
          have heq_set : S₀ c₀ = S₀ c₁ :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hS₀_card, hS₀_card])
          exact hc1_ne (hS₀_inj heq_set)
      exact ⟨fun c ↦ (S₀ c).map (Fin.castOrderIso hMk.symm).toEquiv.toEmbedding,
        hS₀_cf.map_embedding _⟩
    · exact exists_isCoverFreeFamily_prob (by omega) hN hMN rfl

private noncomputable def polyOfTuple {K : Type*} [Semiring K] (a : Fin 4 → K) : Polynomial K :=
  (Finset.univ : Finset (Fin 4)).sum (fun i ↦ Polynomial.monomial (i : ℕ) (a i))

private lemma coeff_finset_sum_poly {ι K : Type*} [Semiring K] (s : Finset ι)
    (f : ι → Polynomial K) (k : ℕ) :
    (s.sum f).coeff k = s.sum (fun i ↦ (f i).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma polyOfTuple_coeff {K : Type*} [Semiring K] (a : Fin 4 → K) (i : Fin 4) :
    (polyOfTuple a).coeff (i : ℕ) = a i := by
  rw [polyOfTuple, coeff_finset_sum_poly]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    have hval : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hne
    exact ite_eq_right hval
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma polyOfTuple_injective {K : Type*} [Semiring K] :
    Function.Injective (polyOfTuple (K := K)) := by
  intro a b h
  ext i
  rw [← polyOfTuple_coeff a i, ← polyOfTuple_coeff b i, h]

private lemma polyOfTuple_degree_le {K : Type*} [Semiring K] (a : Fin 4 → K) :
    (polyOfTuple a).degree ≤ 3 := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  have hk' : 3 < k := WithBot.coe_lt_coe.mp hk
  rw [polyOfTuple, coeff_finset_sum_poly]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact ite_eq_right (by omega)

private lemma exists_isCoverFreeFamily_poly_aux {Δ N M : ℕ} (m : ℕ) (hm0 : m ≠ 0)
    (hΔ : 3 * Δ ≤ m) (hN : N ≤ (m + 1) ^ 4) (hM : (2 * m) ^ 2 ≤ M) :
    ∃ S : Fin N → Finset (Fin M), IsCoverFreeFamily Δ S := by
  classical
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
  have : Fact p.Prime := ⟨hp⟩
  let graphSet (a : Fin 4 → ZMod p) : Finset (ZMod p × ZMod p) :=
    Finset.univ.map ⟨fun x : ZMod p ↦ (x, (polyOfTuple a).eval x),
      fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hgraph_card : ∀ a, (graphSet a).card = p := fun a ↦ by
    simp [graphSet]
  have hinter_le : ∀ a b : Fin 4 → ZMod p, a ≠ b → (graphSet a ∩ graphSet b).card ≤ 3 := by
    intro a b hab
    let P := polyOfTuple a - polyOfTuple b
    have hP_ne : P ≠ 0 := sub_ne_zero.mpr (polyOfTuple_injective.ne hab)
    have hP_deg : P.degree ≤ 3 := by
      calc P.degree ≤ max (polyOfTuple a).degree (polyOfTuple b).degree :=
            Polynomial.degree_sub_le _ _
        _ ≤ 3 := max_le (polyOfTuple_degree_le a) (polyOfTuple_degree_le b)
    have hinj : Set.InjOn (Prod.fst : ZMod p × ZMod p → ZMod p)
        (↑(graphSet a ∩ graphSet b) : Set (ZMod p × ZMod p)) := by
      rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (rfl : x₁ = x₂)
      rw [Finset.mem_coe, Finset.mem_inter] at h₁ h₂
      obtain ⟨u₁, _, hu₁⟩ := Finset.mem_map.mp h₁.1
      obtain ⟨u₂, _, hu₂⟩ := Finset.mem_map.mp h₂.1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu₂
      rfl
    have hsub_roots : (graphSet a ∩ graphSet b).image Prod.fst ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp hmem
      obtain ⟨u₁, _, hu₁⟩ := Finset.mem_map.mp ha'
      obtain ⟨u₂, _, hu₂⟩ := Finset.mem_map.mp hb'
      obtain ⟨rfl, hy₁⟩ := Prod.mk.inj hu₁
      obtain ⟨rfl, hy₂⟩ := Prod.mk.inj hu₂
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, Polynomial.IsRoot, hy₁.trans hy₂.symm]
    have hroots_card : Multiset.card P.roots ≤ 3 := by
      have hcr : (Multiset.card P.roots : WithBot ℕ) ≤ P.degree := Polynomial.card_roots hP_ne
      exact WithBot.coe_le_coe.mp (hcr.trans hP_deg)
    calc (graphSet a ∩ graphSet b).card
        = ((graphSet a ∩ graphSet b).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ 3 := hroots_card
  have hgraph_cf : IsCoverFreeFamily Δ graphSet := by
    rw [isCoverFreeFamily_iff_not_subset]
    intro a₀ K ha₀ hK hsub
    have hsub' : graphSet a₀ ⊆ K.biUnion (fun b ↦ graphSet a₀ ∩ graphSet b) := fun z hz ↦ by
      obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp (hsub hz)
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_inter.mpr ⟨hz, hzb⟩⟩
    have hcard_le : (graphSet a₀).card ≤ ∑ b ∈ K, (graphSet a₀ ∩ graphSet b).card :=
      (Finset.card_le_card hsub').trans Finset.card_biUnion_le
    have hsum_le : ∑ b ∈ K, (graphSet a₀ ∩ graphSet b).card ≤ ∑ _b ∈ K, 3 := by
      refine Finset.sum_le_sum fun b hb ↦ hinter_le a₀ b (fun heq ↦ ha₀ (heq ▸ hb))
    rw [hgraph_card] at hcard_le
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    have hpk : p ≤ K.card * 3 := hcard_le.trans hsum_le
    omega
  have hN_le_p4 : N ≤ Fintype.card (Fin 4 → ZMod p) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact hN.trans (Nat.pow_le_pow_left (by omega) 4)
  have hp2_le_M : Fintype.card (ZMod p × ZMod p) ≤ M := by
    simp only [Fintype.card_prod, ZMod.card]
    calc p * p = p ^ 2 := (sq p).symm
      _ ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hp2m 2
      _ ≤ M := hM
  let eDom := (Fintype.equivFin (Fin 4 → ZMod p)).symm
  let eCod : ZMod p × ZMod p ↪ Fin M :=
    (Fintype.equivFin (ZMod p × ZMod p)).toEmbedding.trans (Fin.castLEEmb hp2_le_M)
  let g : Fin N → (Fin 4 → ZMod p) := fun c ↦ eDom (Fin.castLE hN_le_p4 c)
  have hg : Function.Injective g :=
    eDom.injective.comp (Fin.castLEEmb hN_le_p4).injective
  exact ⟨fun c ↦ (graphSet (g c)).map eCod, (hgraph_cf.comp_injective hg).map_embedding eCod⟩

/-- Polynomial cover-free construction: for `1 ≤ Δ` and `N ≤ (Δ + 2) ^ 4`, there exists a
`Δ`-cover-free family of `N` subsets in `Fin (576 * Δ ^ 2)`. -/
theorem exists_isCoverFreeFamily_poly {Δ N : ℕ} (hΔ : 1 ≤ Δ) (hN : N ≤ (Δ + 2) ^ 4) :
    ∃ S : Fin N → Finset (Fin (576 * Δ ^ 2)), IsCoverFreeFamily Δ S := by
  refine exists_isCoverFreeFamily_poly_aux (4 * (Δ + 2)) (by omega) (by omega) ?_ (by nlinarith)
  exact hN.trans (Nat.pow_le_pow_left (by omega) 4)

/-- Polynomial cover-free construction at scale `(21 * Δ) ^ 4`: for `1 ≤ Δ` and
`N ≤ (21 * Δ) ^ 4`, there exists a `Δ`-cover-free family of `N` subsets in
`Fin (1764 * Δ ^ 2)`. -/
theorem exists_isCoverFreeFamily_quad {Δ N : ℕ} (hΔ : 1 ≤ Δ) (hN : N ≤ (21 * Δ) ^ 4) :
    ∃ S : Fin N → Finset (Fin (1764 * Δ ^ 2)), IsCoverFreeFamily Δ S := by
  refine exists_isCoverFreeFamily_poly_aux (21 * Δ) (by omega) (by omega) ?_ (by nlinarith)
  exact hN.trans (Nat.pow_le_pow_left (by omega) 4)

end Finset

end Papers.arxiv_2607_20135
