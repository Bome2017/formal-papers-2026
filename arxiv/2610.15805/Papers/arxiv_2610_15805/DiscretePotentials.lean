module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15805.CorrectedGeometry

/-!
# Discrete Potential Estimates

Formalization of the discrete inverse-power field decomposition (`lemma_field_decomposition`),
normalized field suprema (`fieldSup`, `fieldMaxSup`), negative-binomial Taylor remainder bounds,
local sibling and transmission estimates (`lemma_field_local`), evaluation-error expansion and
remainder bounds (`lemma_field_evaluation`), cluster-error cancellation bounds
(`lemma_field_cluster`), and the uniform inductive discrete potential estimate
(`lemma_higher_potential`) with multiplicative constants independent of the deformation constant.
All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_15805

open Real Set

/-! ### Field Decomposition -/

section FieldDecomposition

variable {N : ℕ} (r : ℝ) (a : ∀ k, (Fin k → Fin N) → ℝ)
  (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)

/-- Sibling inverse-power field sum `S_{n+1,d}(p)` over siblings of `p`. -/
noncomputable def fieldSibling (n d : ℕ) (p : Fin (n + 1) → Fin N) : ℝ :=
  ∑ m ∈ Finset.univ.erase (p (Fin.last n)),
    ((treePt r a Q (n + 1) p - treePt r a Q (n + 1) (Fin.snoc (Fin.init p) m)) ^ d)⁻¹

/-- Definitional formula for `fieldSibling`. -/
theorem fieldSibling_def (n d : ℕ) (p : Fin (n + 1) → Fin N) :
    fieldSibling r a Q n d p =
      ∑ m ∈ Finset.univ.erase (p (Fin.last n)),
        ((treePt r a Q (n + 1) p - treePt r a Q (n + 1) (Fin.snoc (Fin.init p) m)) ^ d)⁻¹ := by
  rfl

/-- Evaluation error `E^{ev}_{n+1,d}(p)` comparing child `p` and parent `Fin.init p`. -/
noncomputable def fieldEvalErr (n d : ℕ) (p : Fin (n + 1) → Fin N) : ℝ :=
  (N : ℝ) * ∑ z ∈ Finset.univ.erase (Fin.init p),
    (((treePt r a Q (n + 1) p - treePt r a Q n z) ^ d)⁻¹ -
      ((treePt r a Q n (Fin.init p) - treePt r a Q n z) ^ d)⁻¹)

/-- Definitional formula for `fieldEvalErr`. -/
theorem fieldEvalErr_def (n d : ℕ) (p : Fin (n + 1) → Fin N) :
    fieldEvalErr r a Q n d p =
      (N : ℝ) * ∑ z ∈ Finset.univ.erase (Fin.init p),
        (((treePt r a Q (n + 1) p - treePt r a Q n z) ^ d)⁻¹ -
          ((treePt r a Q n (Fin.init p) - treePt r a Q n z) ^ d)⁻¹) := by
  rfl

/-- Cluster error `E^{cl}_{n+1,d}(p)` comparing non-sibling children to their parents. -/
noncomputable def fieldClusterErr (n d : ℕ) (p : Fin (n + 1) → Fin N) : ℝ :=
  ∑ z ∈ Finset.univ.erase (Fin.init p),
    ((∑ m : Fin N, ((treePt r a Q (n + 1) p - treePt r a Q (n + 1) (Fin.snoc z m)) ^ d)⁻¹) -
      (N : ℝ) * ((treePt r a Q (n + 1) p - treePt r a Q n z) ^ d)⁻¹)

/-- Definitional formula for `fieldClusterErr`. -/
theorem fieldClusterErr_def (n d : ℕ) (p : Fin (n + 1) → Fin N) :
    fieldClusterErr r a Q n d p =
      ∑ z ∈ Finset.univ.erase (Fin.init p),
        ((∑ m : Fin N, ((treePt r a Q (n + 1) p - treePt r a Q (n + 1) (Fin.snoc z m)) ^ d)⁻¹) -
          (N : ℝ) * ((treePt r a Q (n + 1) p - treePt r a Q n z) ^ d)⁻¹) := by
  rfl

/-- Algebraic decomposition of `discreteField` at generation `n + 1` into sibling,
transmitted parent, evaluation-error, and cluster-error contributions. -/
theorem lemma_field_decomposition (n d : ℕ) (p : Fin (n + 1) → Fin N) :
    discreteField r a Q (n + 1) d p =
      fieldSibling r a Q n d p + (N : ℝ) * discreteField r a Q n d (Fin.init p) +
        fieldEvalErr r a Q n d p + fieldClusterErr r a Q n d p := by
  let f : (Fin (n + 1) → Fin N) → ℝ :=
    fun y ↦ ((treePt r a Q (n + 1) p - treePt r a Q (n + 1) y) ^ d)⁻¹
  let e : (Fin n → Fin N) × Fin N ≃ (Fin (n + 1) → Fin N) :=
    ⟨fun zm ↦ Fin.snoc zm.1 zm.2, fun y ↦ (Fin.init y, y (Fin.last n)),
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hsplit : ∑ y ∈ Finset.univ.erase p, f y =
      (∑ m ∈ Finset.univ.erase (p (Fin.last n)), f (Fin.snoc (Fin.init p) m)) +
        ∑ z ∈ Finset.univ.erase (Fin.init p), ∑ m : Fin N, f (Fin.snoc z m) := by
    have htot := Equiv.sum_comp e f
    rw [Fintype.sum_prod_type] at htot
    simp only [e, Equiv.coe_fn_mk] at htot
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.init p)),
      ← Finset.add_sum_erase Finset.univ (fun m ↦ f (Fin.snoc (Fin.init p) m))
        (Finset.mem_univ (p (Fin.last n))), Fin.snoc_init_self] at htot
    linarith [Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)]
  have hcancel : (N : ℝ) * discreteField r a Q n d (Fin.init p) +
      fieldEvalErr r a Q n d p + fieldClusterErr r a Q n d p =
      ∑ z ∈ Finset.univ.erase (Fin.init p), ∑ m : Fin N, f (Fin.snoc z m) := by
    rw [discreteField_def, fieldEvalErr_def, fieldClusterErr_def, ← mul_add,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [f]
    ring
  rw [discreteField_def, show ∑ y ∈ Finset.univ.erase p,
      ((treePt r a Q (n + 1) p - treePt r a Q (n + 1) y) ^ d)⁻¹ =
      ∑ y ∈ Finset.univ.erase p, f y from rfl, hsplit, ← hcancel,
    show ∑ m ∈ Finset.univ.erase (p (Fin.last n)), f (Fin.snoc (Fin.init p) m) =
      fieldSibling r a Q n d p from rfl]
  ring

/-- At generation `1`, `discreteField` reduces solely to the sibling sum `fieldSibling`. -/
theorem discreteField_one_eq_fieldSibling (d : ℕ) (p : Fin 1 → Fin N) :
    discreteField r a Q 1 d p = fieldSibling r a Q 0 d p := by
  have hempty : (Finset.univ.erase (Fin.init p) : Finset (Fin 0 → Fin N)) = ∅ := by
    ext z; simp [Subsingleton.elim z (Fin.init p)]
  rw [lemma_field_decomposition, discreteField_zero, fieldEvalErr_def, fieldClusterErr_def,
    hempty, Finset.sum_empty, Finset.sum_empty]
  ring

end FieldDecomposition

/-! ### Normalized Field Suprema -/

section NormalizedSuprema

variable {N : ℕ} (r : ℝ) (a : ∀ k, (Fin k → Fin N) → ℝ)
  (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)

/-- Normalized generation-`n`, order-`d` discrete field supremum `X_{n,d}`. -/
noncomputable def fieldSup (n d : ℕ) : ℝ :=
  if h : 1 ≤ N then
    (Finset.univ : Finset (Fin n → Fin N)).sup' ⟨fun _ ↦ ⟨0, h⟩, Finset.mem_univ _⟩
      (fun p ↦ |scaledDiscreteField r a Q n d p| / ((N : ℝ) * (tauParam N r) ^ d))
  else 0

/-- Definitional formula for `fieldSup`. -/
theorem fieldSup_def (n d : ℕ) :
    fieldSup r a Q n d =
      if h : 1 ≤ N then
        (Finset.univ : Finset (Fin n → Fin N)).sup' ⟨fun _ ↦ ⟨0, h⟩, Finset.mem_univ _⟩
          (fun p ↦ |scaledDiscreteField r a Q n d p| / ((N : ℝ) * (tauParam N r) ^ d))
      else 0 := by
  rfl

/-- At generation `0`, `fieldSup` vanishes identically. -/
@[simp] theorem fieldSup_zero (d : ℕ) : fieldSup r a Q 0 d = 0 := by
  rw [fieldSup_def]
  split_ifs with h
  · refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by simp) ?_
    exact le_trans (by simp) (Finset.le_sup'
      (fun p : Fin 0 → Fin N ↦ |scaledDiscreteField r a Q 0 d p| / ((N : ℝ) * (tauParam N r) ^ d))
      (Finset.mem_univ (fun _ ↦ ⟨0, h⟩)))
  · rfl

/-- `fieldSup` is nonnegative whenever `0 ≤ r`. -/
theorem fieldSup_nonneg {r : ℝ} (hr : 0 ≤ r) (a : ∀ k, (Fin k → Fin N) → ℝ)
    (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ) (n d : ℕ) : 0 ≤ fieldSup r a Q n d := by
  rw [fieldSup_def]
  split_ifs with h
  · have htau : 0 ≤ tauParam N r := tauParam_nonneg N hr
    exact le_trans (div_nonneg (abs_nonneg _) (by positivity)) (Finset.le_sup'
      (fun p : Fin n → Fin N ↦ |scaledDiscreteField r a Q n d p| / ((N : ℝ) * (tauParam N r) ^ d))
      (Finset.mem_univ (fun _ ↦ ⟨0, h⟩)))
  · exact le_rfl

/-- Pointwise bound on normalized `|scaledDiscreteField|` by `fieldSup`. -/
theorem abs_scaledDiscreteField_div_le_fieldSup (hN : 1 ≤ N) (n d : ℕ) (p : Fin n → Fin N) :
    |scaledDiscreteField r a Q n d p| / ((N : ℝ) * (tauParam N r) ^ d) ≤ fieldSup r a Q n d := by
  rw [fieldSup_def]; split_ifs
  exact Finset.le_sup'
    (fun w : Fin n → Fin N ↦ |scaledDiscreteField r a Q n d w| / ((N : ℝ) * (tauParam N r) ^ d))
    (Finset.mem_univ p)

/-- Upper bound for `fieldSup` from a uniform pointwise bound. -/
theorem fieldSup_le_of_forall {n d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p : Fin n → Fin N,
      |scaledDiscreteField r a Q n d p| / ((N : ℝ) * (tauParam N r) ^ d) ≤ B) :
    fieldSup r a Q n d ≤ B := by
  rw [fieldSup_def]
  split_ifs with hN
  · exact Finset.sup'_le _ _ fun p _ ↦ h p
  · exact hB

/-- Maximum normalized discrete field `X_n = max_{1 ≤ d ≤ M} X_{n,d}`. -/
noncomputable def fieldMaxSup (M n : ℕ) : ℝ :=
  if h : 1 ≤ M then
    (Finset.Icc 1 M).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun d ↦ fieldSup r a Q n d)
  else 0

/-- Definitional formula for `fieldMaxSup`. -/
theorem fieldMaxSup_def (M n : ℕ) :
    fieldMaxSup r a Q M n =
      if h : 1 ≤ M then
        (Finset.Icc 1 M).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun d ↦ fieldSup r a Q n d)
      else 0 := by
  rfl

/-- At generation `0`, `fieldMaxSup` vanishes identically. -/
@[simp] theorem fieldMaxSup_zero (M : ℕ) : fieldMaxSup r a Q M 0 = 0 := by
  rw [fieldMaxSup_def]
  split_ifs with h
  · refine le_antisymm (Finset.sup'_le _ _ fun d _ ↦ by simp) ?_
    exact le_trans (by simp) (Finset.le_sup' (fun d ↦ fieldSup r a Q 0 d)
      (Finset.mem_Icc.mpr ⟨le_rfl, h⟩))
  · rfl

/-- `fieldMaxSup` is nonnegative whenever `0 ≤ r`. -/
theorem fieldMaxSup_nonneg {r : ℝ} (hr : 0 ≤ r) (a : ∀ k, (Fin k → Fin N) → ℝ)
    (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ) (M n : ℕ) : 0 ≤ fieldMaxSup r a Q M n := by
  rw [fieldMaxSup_def]
  split_ifs with h
  · exact (fieldSup_nonneg hr a Q n 1).trans
      (Finset.le_sup' (fun d ↦ fieldSup r a Q n d) (Finset.mem_Icc.mpr ⟨le_rfl, h⟩))
  · exact le_rfl

/-- Each order `1 ≤ d ≤ M` is bounded above by `fieldMaxSup`. -/
theorem fieldSup_le_fieldMaxSup {M n d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    fieldSup r a Q n d ≤ fieldMaxSup r a Q M n := by
  rw [fieldMaxSup_def]
  split_ifs with h
  · exact Finset.le_sup' (fun k ↦ fieldSup r a Q n k) (Finset.mem_Icc.mpr ⟨hd1, hdM⟩)
  · exact absurd (hd1.trans hdM) h

/-- Upper bound for `fieldMaxSup` from a uniform bound over `1 ≤ d ≤ M`. -/
theorem fieldMaxSup_le_of_forall {M n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ d, 1 ≤ d → d ≤ M → fieldSup r a Q n d ≤ B) :
    fieldMaxSup r a Q M n ≤ B := by
  rw [fieldMaxSup_def]
  split_ifs with hM
  · exact Finset.sup'_le _ _ fun d hd ↦ h d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
  · exact hB

end NormalizedSuprema

/-! ### Negative-Binomial Taylor Remainder Bounds -/

section NegBinomTaylor

/-- Negative-binomial Taylor coefficient `c_{d,t} = (-1)^t * Nat.choose (d + t - 1) t`. -/
def negBinomCoeff (d t : ℕ) : ℝ := (-1 : ℝ) ^ t * (Nat.choose (d + t - 1) t : ℝ)

/-- Definitional formula for `negBinomCoeff`. -/
theorem negBinomCoeff_def (d t : ℕ) :
    negBinomCoeff d t = (-1 : ℝ) ^ t * (Nat.choose (d + t - 1) t : ℝ) := by
  rfl

/-- At `t = 0`, `negBinomCoeff d 0 = 1`. -/
@[simp] theorem negBinomCoeff_zero (d : ℕ) : negBinomCoeff d 0 = 1 := by
  rw [negBinomCoeff_def]; simp

/-- At `t = 1`, `negBinomCoeff d 1 = -d`. -/
theorem negBinomCoeff_one (d : ℕ) : negBinomCoeff d 1 = -(d : ℝ) := by
  rw [negBinomCoeff_def, Nat.add_sub_cancel, Nat.choose_one_right]; ring

private lemma negBinomCoeff_add_shift {d t : ℕ} (hd : 1 ≤ d) :
    negBinomCoeff (d + 1) (t + 1) + negBinomCoeff (d + 1) t = negBinomCoeff d (t + 1) := by
  rw [negBinomCoeff_def, negBinomCoeff_def, negBinomCoeff_def]
  have h1 : d + 1 + (t + 1) - 1 = (d + t) + 1 := by omega
  have h2 : d + 1 + t - 1 = d + t := by omega
  have h3 : d + (t + 1) - 1 = d + t := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ (d + t) t, Nat.cast_add, pow_succ]
  ring

private lemma one_add_mul_negBinom_sum {d : ℕ} (hd : 1 ≤ d) (K : ℕ) (u : ℝ) :
    (1 + u) * (∑ t ∈ Finset.range (K + 1), negBinomCoeff (d + 1) t * u ^ t) =
      (∑ t ∈ Finset.range (K + 1), negBinomCoeff d t * u ^ t) +
        negBinomCoeff (d + 1) K * u ^ (K + 1) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      negBinomCoeff_zero, pow_one]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ _ (K + 1), mul_add, ih, Finset.sum_range_succ _ (K + 1)]
    have hstep := negBinomCoeff_add_shift (t := K) hd
    linear_combination u ^ (K + 1) * hstep

private lemma one_add_mul_geom_alt (K : ℕ) (u : ℝ) :
    (1 + u) * (∑ t ∈ Finset.range (K + 1), negBinomCoeff 1 t * u ^ t) =
      1 + negBinomCoeff 1 K * u ^ (K + 1) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      negBinomCoeff_zero, pow_one]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hc : ∀ m : ℕ, negBinomCoeff 1 m = (-1 : ℝ) ^ m := fun m ↦ by
      rw [negBinomCoeff_def, Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one]
    rw [hc K, hc (K + 1), pow_succ (-1 : ℝ) K]
    ring

/-- Uniform negative-binomial Taylor remainder bound for `((1 + u)^d)⁻¹` on `|u| ≤ 1 / 4`. -/
theorem abs_inv_one_add_pow_sub_sum_le {d : ℕ} (hd : 1 ≤ d) (K : ℕ) :
    ∃ C > 0, ∀ {u : ℝ}, |u| ≤ 1 / 4 →
      |((1 + u) ^ d)⁻¹ - ∑ t ∈ Finset.range (K + 1), negBinomCoeff d t * u ^ t| ≤
        C * |u| ^ (K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  induction m with
  | zero =>
    refine ⟨4 / 3, by norm_num, fun {u} hu ↦ ?_⟩
    have h1u : 3 / 4 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
    have h1u_pos : 0 < 1 + u := by linarith
    have hid := one_add_mul_geom_alt K u
    have hdiff : (1 + u)⁻¹ - ∑ t ∈ Finset.range (K + 1), negBinomCoeff 1 t * u ^ t =
        -(negBinomCoeff 1 K * u ^ (K + 1)) / (1 + u) := by
      field_simp [h1u_pos.ne']
      linarith
    have hc : |negBinomCoeff 1 K| = 1 := by
      rw [negBinomCoeff_def, Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one,
        abs_neg_one_pow]
    rw [zero_add, pow_one, hdiff, abs_div, abs_neg, abs_mul, hc, one_mul, abs_pow,
      abs_of_pos h1u_pos]
    calc |u| ^ (K + 1) / (1 + u) ≤ |u| ^ (K + 1) / (3 / 4) := by gcongr
      _ = (4 / 3) * |u| ^ (K + 1) := by ring
  | succ m ih =>
    obtain ⟨C, hCpos, hbd⟩ := ih (Nat.succ_pos m)
    set c := |negBinomCoeff (m + 2) K|
    refine ⟨(4 / 3) * (C + c), by positivity, fun {u} hu ↦ ?_⟩
    have h1u : 3 / 4 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
    have h1u_pos : 0 < 1 + u := by linarith
    have hid := one_add_mul_negBinom_sum (d := m + 1) (Nat.succ_pos m) K u
    have hdiff : ((1 + u) ^ (m + 2))⁻¹ -
          ∑ t ∈ Finset.range (K + 1), negBinomCoeff (m + 2) t * u ^ t =
        (((1 + u) ^ (m + 1))⁻¹ - ∑ t ∈ Finset.range (K + 1), negBinomCoeff (m + 1) t * u ^ t -
          negBinomCoeff (m + 2) K * u ^ (K + 1)) / (1 + u) := by
      rw [pow_succ (1 + u) (m + 1), mul_inv]
      field_simp [h1u_pos.ne']
      linear_combination -((1 + u) ^ (m + 1)) * hid
    rw [hdiff, abs_div, abs_of_pos h1u_pos]
    have hnum : |((1 + u) ^ (m + 1))⁻¹ -
          ∑ t ∈ Finset.range (K + 1), negBinomCoeff (m + 1) t * u ^ t -
          negBinomCoeff (m + 2) K * u ^ (K + 1)| ≤ (C + c) * |u| ^ (K + 1) := by
      calc _ ≤ |((1 + u) ^ (m + 1))⁻¹ -
              ∑ t ∈ Finset.range (K + 1), negBinomCoeff (m + 1) t * u ^ t| +
              |negBinomCoeff (m + 2) K * u ^ (K + 1)| := abs_sub _ _
        _ ≤ C * |u| ^ (K + 1) + c * |u| ^ (K + 1) := by
            rw [abs_mul, abs_pow]; exact add_le_add (hbd hu) le_rfl
        _ = (C + c) * |u| ^ (K + 1) := by ring
    calc _ ≤ ((C + c) * |u| ^ (K + 1)) / (3 / 4) :=
          div_le_div₀ (by positivity) hnum (by norm_num) h1u
      _ = (4 / 3) * (C + c) * |u| ^ (K + 1) := by ring

/-- Quadratic Taylor remainder bound for `((1 - u)^d)⁻¹ - (1 + d * u)` on `|u| ≤ 1 / 4`. -/
theorem abs_inv_one_sub_pow_sub_linear_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ {u : ℝ}, |u| ≤ 1 / 4 → |((1 - u) ^ d)⁻¹ - (1 + (d : ℝ) * u)| ≤ C * u ^ 2 := by
  obtain ⟨C, hCpos, hbd⟩ := abs_inv_one_add_pow_sub_sum_le hd 1
  refine ⟨C, hCpos, fun {u} hu ↦ ?_⟩
  have hspec := hbd (u := -u) (by rwa [abs_neg])
  rw [show (1 : ℝ) + -u = 1 - u by ring, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, pow_zero, mul_one, negBinomCoeff_zero, pow_one,
    negBinomCoeff_one d, abs_neg, sq_abs] at hspec
  simpa only [show (1 : ℝ) + -(d : ℝ) * -u = 1 + (d : ℝ) * u by ring] using hspec

end NegBinomTaylor

/-! ### Local Sibling, Transmission, and Evaluation-Error Estimates -/

section FieldLocalAndEvaluation

private lemma treeScale_child_div_parent_le {N : ℕ} {r C₁ : ℝ} {n : ℕ}
    {a : ∀ k, (Fin k → Fin N) → ℝ} {p : Fin (n + 1) → Fin N}
    (hr : 0 < r) (ha_parent : 1 ≤ a n (Fin.init p)) (ha_child : 0 ≤ a (n + 1) p)
    (ha_hi : a (n + 1) p ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (p (Fin.last n)))) :
    treeScale r a (n + 1) p / treeScale r a n (Fin.init p) ≤
      C₁ * (N : ℝ) * r * Real.sin (chebAngle N (p (Fin.last n))) := by
  have ha0 : 0 < a n (Fin.init p) := lt_of_lt_of_le one_pos ha_parent
  rw [treeScale_def, treeScale_def, pow_succ]
  calc a (n + 1) p * (r ^ n * r) / (a n (Fin.init p) * r ^ n)
      = a (n + 1) p * r / a n (Fin.init p) := by field_simp [ha0.ne', hr.ne']
    _ ≤ a (n + 1) p * r := div_le_self (mul_nonneg ha_child hr.le) ha_parent
    _ ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (p (Fin.last n))) * r := by gcongr
    _ = C₁ * (N : ℝ) * r * Real.sin (chebAngle N (p (Fin.last n))) := by ring

private lemma treeScale_child_div_parent_le_tau {N : ℕ} (hN : 1 ≤ N) {r C₁ : ℝ} (hC₁ : 0 < C₁)
    {n : ℕ} {a : ∀ k, (Fin k → Fin N) → ℝ} {p : Fin (n + 1) → Fin N}
    (hr : 0 < r) (ha_parent : 1 ≤ a n (Fin.init p)) (ha_child : 0 ≤ a (n + 1) p)
    (ha_hi : a (n + 1) p ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (p (Fin.last n)))) :
    treeScale r a (n + 1) p / treeScale r a n (Fin.init p) ≤ C₁ * tauParam N r / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc treeScale r a (n + 1) p / treeScale r a n (Fin.init p)
      ≤ C₁ * (N : ℝ) * r * Real.sin (chebAngle N (p (Fin.last n))) :=
        treeScale_child_div_parent_le hr ha_parent ha_child ha_hi
    _ ≤ C₁ * (N : ℝ) * r * 1 := by gcongr; exact Real.sin_le_one _
    _ = C₁ * tauParam N r / (N : ℝ) := by rw [tauParam_def]; field_simp [hNpos.ne']

/-- Local sibling field estimate and parent-to-child transmission estimate, with constants
depending only on `M` and `C₁` (never on `C_Q`). -/
theorem lemma_field_local {M : ℕ} {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C_sib > 0, ∃ C_tr > 0,
      ∀ {N : ℕ}, 2 ≤ N → ∀ {r C_Q : ℝ}, 0 < r → 0 < C_Q → tauParam N r ≤ 1 →
        C_Q * tauParam N r ≤ 1 / 2 → C_Q * tauParam N r * Real.log (N : ℝ) ≤ 1 →
        ∀ (n : ℕ) {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ}
          (p : Fin (n + 1) → Fin N),
          1 ≤ a n (Fin.init p) → 1 ≤ a (n + 1) p →
          a (n + 1) p ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (p (Fin.last n))) →
          ContinuousOn (Q n (Fin.init p)) (Set.Icc (-1 : ℝ) 1) →
          DifferentiableOn ℝ (Q n (Fin.init p)) (Set.Ioo (-1 : ℝ) 1) →
          (∀ t ∈ Set.Ioo (-1 : ℝ) 1,
            |deriv (Q n (Fin.init p)) t - 1| ≤ C_Q * tauParam N r) →
          ∀ d, 1 ≤ d → d ≤ M →
            ((N : ℝ) * (treeScale r a (n + 1) p) ^ d * |fieldSibling r a Q n d p| ≤
                C_sib * (N : ℝ) * (tauParam N r) ^ d) ∧
              (1 ≤ n → ((N : ℝ) * (treeScale r a (n + 1) p) ^ d *
                  ((N : ℝ) * |discreteField r a Q n d (Fin.init p)|)) /
                  ((N : ℝ) * (tauParam N r) ^ d) ≤
                C_tr * tauParam N r * fieldSup r a Q n d) := by
  obtain ⟨C_log, hClog_pos, hlog_bd⟩ := sum_inv_abs_chebNode_sub_le
  classical
  let cw : ℕ → ℝ := fun d ↦
    if hd : 2 ≤ d then (sum_sin_rpow_div_bilip_chebNode_sub_pow_le hd).choose else 1
  have hcw_pos : ∀ d, 0 < cw d := fun d ↦ by
    dsimp only [cw]; split_ifs with hd
    · exact (sum_sin_rpow_div_bilip_chebNode_sub_pow_le hd).choose_spec.1
    · exact one_pos
  have hC_sib1_pos : 0 < C₁ / 2 + 2 * C₁ * C_log := by positivity
  let C_sib2 : ℝ := ∑ d ∈ Finset.Icc 2 M, C₁ ^ d * cw d * 2 ^ d
  have hCsib2_nn : 0 ≤ C_sib2 :=
    Finset.sum_nonneg fun d _ ↦ by have := (hcw_pos d).le; positivity
  refine ⟨(C₁ / 2 + 2 * C₁ * C_log) + C_sib2, by linarith, (max C₁ 1) ^ M,
    by have : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left _ _); positivity,
    fun {N} hN {r C_Q} hr0 hCQ htau1 hCQ_half hCQ_log n {a Q} p ha_par ha_ch ha_hi
      hQ_cont hQ_diff hQ_deriv d hd1 hdM ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have htau_pos : 0 < tauParam N r := tauParam_pos hN1 hr0
  have hδ0 : 0 ≤ C_Q * tauParam N r := by positivity
  let q := Fin.init p; let j := p (Fin.last n)
  have hρq_pos : 0 < treeScale r a n q := treeScale_pos hr0 (lt_of_lt_of_le one_pos ha_par)
  have hρp_pos : 0 < treeScale r a (n + 1) p := treeScale_pos hr0 (lt_of_lt_of_le one_pos ha_ch)
  have hsinj : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos hN1 j
  have hratio_sin := treeScale_child_div_parent_le hr0 ha_par (zero_le_one.trans ha_ch) ha_hi
  have hratio_tau :=
    treeScale_child_div_parent_le_tau hN1 hC₁ hr0 ha_par (zero_le_one.trans ha_ch) ha_hi
  constructor
  · have hsib_eq : fieldSibling r a Q n d p = ((treeScale r a n q) ^ d)⁻¹ *
        ∑ m ∈ Finset.univ.erase j, ((Q n q (chebNode N j) - Q n q (chebNode N m)) ^ d)⁻¹ := by
      rw [fieldSibling_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [treePt_succ, treePt_snoc, add_sub_add_left_eq_sub, ← mul_sub, ← treeScale_def,
        mul_pow, mul_inv]
    have hlhs : (N : ℝ) * (treeScale r a (n + 1) p) ^ d * |fieldSibling r a Q n d p| =
        (N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d *
          |∑ m ∈ Finset.univ.erase j,
            ((Q n q (chebNode N j) - Q n q (chebNode N m)) ^ d)⁻¹| := by
      rw [hsib_eq, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hρq_pos d)), div_pow]
      ring
    rw [hlhs]
    rcases eq_or_lt_of_le hd1 with rfl | hd2
    · have hsum1 : |∑ m ∈ Finset.univ.erase j, (Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹| ≤
          1 / (2 * Real.sin (chebAngle N j) ^ 2) +
            2 * (C_Q * tauParam N r) * (C_log * (N : ℝ) * Real.log (N : ℝ) /
              Real.sin (chebAngle N j)) := by
        have hdecomp : ∑ m ∈ Finset.univ.erase j,
              (Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹ =
            (∑ m ∈ Finset.univ.erase j, (chebNode N j - chebNode N m)⁻¹) +
              ∑ m ∈ Finset.univ.erase j,
                ((Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹ -
                  (chebNode N j - chebNode N m)⁻¹) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hmain : |∑ m ∈ Finset.univ.erase j, (chebNode N j - chebNode N m)⁻¹| ≤
            1 / (2 * Real.sin (chebAngle N j) ^ 2) := by
          have hden : 0 < 2 * Real.sin (chebAngle N j) ^ 2 := mul_pos two_pos (pow_pos hsinj 2)
          rw [sum_inv_chebNode_sub hN j, one_sub_chebNode_sq j, abs_div, abs_of_pos hden]
          exact div_le_div_of_nonneg_right (abs_chebNode_le_one j) hden.le
        have herr : ∀ m ∈ Finset.univ.erase j,
            |(Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹ - (chebNode N j - chebNode N m)⁻¹| ≤
              2 * (C_Q * tauParam N r) * |chebNode N j - chebNode N m|⁻¹ := fun m hm ↦ by
          have hu_ne : chebNode N j - chebNode N m ≠ 0 :=
            sub_ne_zero.mpr ((chebNode_inj hN1).ne (Finset.mem_erase.mp hm).1.symm)
          have hlip := abs_sub_sub_le_of_deriv_sub_one_le hQ_cont hQ_diff hδ0 hQ_deriv
            (chebNode_mem_Icc j) (chebNode_mem_Icc m)
          have hbi := (bilip_of_deriv_sub_one_le hQ_cont hQ_diff hδ0 hQ_deriv hCQ_half
            (chebNode_mem_Icc j) (chebNode_mem_Icc m)).1
          have hv_pos : 0 < |Q n q (chebNode N j) - Q n q (chebNode N m)| :=
            lt_of_lt_of_le (half_pos (abs_pos.mpr hu_ne)) hbi
          have hv_ne : Q n q (chebNode N j) - Q n q (chebNode N m) ≠ 0 := abs_pos.mp hv_pos
          rw [show (Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹ -
                (chebNode N j - chebNode N m)⁻¹ =
              -((Q n q (chebNode N j) - Q n q (chebNode N m)) - (chebNode N j - chebNode N m)) /
                ((Q n q (chebNode N j) - Q n q (chebNode N m)) *
                  (chebNode N j - chebNode N m)) by field_simp [hv_ne, hu_ne]; ring,
            abs_div, abs_neg, abs_mul]
          calc _ ≤ (C_Q * tauParam N r * |chebNode N j - chebNode N m|) /
                ((|chebNode N j - chebNode N m| / 2) * |chebNode N j - chebNode N m|) :=
              div_le_div₀ (by positivity) hlip (by positivity)
                (mul_le_mul_of_nonneg_right hbi (abs_nonneg _))
            _ = 2 * (C_Q * tauParam N r) * |chebNode N j - chebNode N m|⁻¹ := by
              have := abs_pos.mpr hu_ne; field_simp [this.ne']
        have hrem : |∑ m ∈ Finset.univ.erase j,
              ((Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹ -
                (chebNode N j - chebNode N m)⁻¹)| ≤
            2 * (C_Q * tauParam N r) *
              (C_log * (N : ℝ) * Real.log (N : ℝ) / Real.sin (chebAngle N j)) :=
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum herr)).trans
            ((Finset.mul_sum _ _ _).symm.trans_le
              (mul_le_mul_of_nonneg_left (hlog_bd hN j) (by positivity)))
        rw [hdecomp]
        exact (abs_add_le _ _).trans (add_le_add hmain hrem)
      have hterm1 : C₁ * (N : ℝ) * r * Real.sin (chebAngle N j) *
          (1 / (2 * Real.sin (chebAngle N j) ^ 2)) ≤ (C₁ / 2) * tauParam N r := by
        have hinv_sin : (Real.sin (chebAngle N j))⁻¹ ≤ (N : ℝ) := by
          rw [← inv_inv (N : ℝ)]; exact inv_anti₀ (inv_pos.mpr hNpos) (sin_chebAngle_ge_inv hN1 j)
        calc _ = (C₁ / 2) * (N : ℝ) * r * (Real.sin (chebAngle N j))⁻¹ := by
              field_simp [hsinj.ne']
          _ ≤ (C₁ / 2) * (N : ℝ) * r * (N : ℝ) := by gcongr
          _ = (C₁ / 2) * tauParam N r := by rw [tauParam_def]; ring
      have hterm2 : C₁ * (N : ℝ) * r * Real.sin (chebAngle N j) *
          (2 * (C_Q * tauParam N r) * (C_log * (N : ℝ) * Real.log (N : ℝ) /
            Real.sin (chebAngle N j))) ≤ (2 * C₁ * C_log) * tauParam N r := by
        calc _ = (2 * C₁ * C_log) * tauParam N r * (C_Q * tauParam N r * Real.log (N : ℝ)) := by
              rw [tauParam_def]; field_simp [hsinj.ne']
          _ ≤ (2 * C₁ * C_log) * tauParam N r * 1 := by gcongr
          _ = (2 * C₁ * C_log) * tauParam N r := mul_one _
      simp only [pow_one]
      have hmul_le := mul_le_mul hratio_sin hsum1 (abs_nonneg _) (by positivity)
      have htot : treeScale r a (n + 1) p / treeScale r a n q *
            |∑ m ∈ Finset.univ.erase j, (Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹| ≤
          (C₁ / 2 + 2 * C₁ * C_log) * tauParam N r := by
        rw [mul_add] at hmul_le; linarith
      calc (N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) *
            |∑ m ∈ Finset.univ.erase j, (Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹|
          = (N : ℝ) * ((treeScale r a (n + 1) p / treeScale r a n q) *
              |∑ m ∈ Finset.univ.erase j,
                (Q n q (chebNode N j) - Q n q (chebNode N m))⁻¹|) := by ring
        _ ≤ (N : ℝ) * ((C₁ / 2 + 2 * C₁ * C_log) * tauParam N r) :=
            mul_le_mul_of_nonneg_left htot hNpos.le
        _ ≤ ((C₁ / 2 + 2 * C₁ * C_log) + C_sib2) * (N : ℝ) * tauParam N r := by
            nlinarith [mul_pos hNpos htau_pos]
    · have hd2' : 2 ≤ d := hd2
      have hcw_eq : cw d = (sum_sin_rpow_div_bilip_chebNode_sub_pow_le hd2').choose := by
        simp [cw, hd2']
      have hw := ((sum_sin_rpow_div_bilip_chebNode_sub_pow_le hd2').choose_spec.2) hN
        (a := 0) le_rfl (Nat.cast_nonneg d) j (Q := Q n q)
        (c_L := 1 / 2) (by norm_num) fun m _ ↦ by
          linarith [(bilip_of_deriv_sub_one_le hQ_cont hQ_diff hδ0 hQ_deriv hCQ_half
            (chebNode_mem_Icc j) (chebNode_mem_Icc m)).1]
      simp only [Real.rpow_zero, sub_zero, Real.rpow_natCast, one_div, inv_pow,
        div_inv_eq_mul] at hw
      rw [← hcw_eq] at hw
      have hsumd : |∑ m ∈ Finset.univ.erase j,
            ((Q n q (chebNode N j) - Q n q (chebNode N m)) ^ d)⁻¹| ≤
          (cw d * 2 ^ d) * (N : ℝ) ^ d / Real.sin (chebAngle N j) ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ = ∑ m ∈ Finset.univ.erase j,
              (|Q n q (chebNode N j) - Q n q (chebNode N m)| ^ d)⁻¹ :=
            Finset.sum_congr rfl fun m _ ↦ by rw [abs_inv, abs_pow]
          _ ≤ cw d * 2 ^ d * (N : ℝ) ^ d / Real.sin (chebAngle N j) ^ d := hw
      have hsingle : C₁ ^ d * cw d * 2 ^ d ≤ C_sib2 :=
        Finset.single_le_sum (f := fun k ↦ C₁ ^ k * cw k * 2 ^ k)
          (fun k _ ↦ by have := (hcw_pos k).le; positivity) (Finset.mem_Icc.mpr ⟨hd2', hdM⟩)
      have hprod : (treeScale r a (n + 1) p / treeScale r a n q) ^ d *
            |∑ m ∈ Finset.univ.erase j,
              ((Q n q (chebNode N j) - Q n q (chebNode N m)) ^ d)⁻¹| ≤
          (C₁ ^ d * cw d * 2 ^ d) * (tauParam N r) ^ d := by
        calc _ ≤ (C₁ * (N : ℝ) * r * Real.sin (chebAngle N j)) ^ d *
              ((cw d * 2 ^ d) * (N : ℝ) ^ d / Real.sin (chebAngle N j) ^ d) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hratio_sin d) hsumd (abs_nonneg _)
              (by positivity)
          _ = (C₁ ^ d * cw d * 2 ^ d) * (tauParam N r) ^ d := by
            have hne : Real.sin (chebAngle N j) ^ d ≠ 0 := (pow_pos hsinj d).ne'
            rw [tauParam_def]; simp only [mul_pow]; field_simp [hne]; ring
      calc (N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d *
            |∑ m ∈ Finset.univ.erase j,
              ((Q n q (chebNode N j) - Q n q (chebNode N m)) ^ d)⁻¹|
          = (N : ℝ) * ((treeScale r a (n + 1) p / treeScale r a n q) ^ d *
              |∑ m ∈ Finset.univ.erase j,
                ((Q n q (chebNode N j) - Q n q (chebNode N m)) ^ d)⁻¹|) := by ring
        _ ≤ (N : ℝ) * ((C₁ ^ d * cw d * 2 ^ d) * (tauParam N r) ^ d) :=
            mul_le_mul_of_nonneg_left hprod hNpos.le
        _ ≤ ((C₁ / 2 + 2 * C₁ * C_log) + C_sib2) * (N : ℝ) * (tauParam N r) ^ d := by
            have : C₁ ^ d * cw d * 2 ^ d ≤ (C₁ / 2 + 2 * C₁ * C_log) + C_sib2 := by linarith
            calc _ = (C₁ ^ d * cw d * 2 ^ d) * ((N : ℝ) * (tauParam N r) ^ d) := by ring
              _ ≤ ((C₁ / 2 + 2 * C₁ * C_log) + C_sib2) * ((N : ℝ) * (tauParam N r) ^ d) :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = _ := by ring
  · intro _
    have hX := abs_scaledDiscreteField_div_le_fieldSup r a Q hN1 n d q
    have hX_nn : 0 ≤ fieldSup r a Q n d := fieldSup_nonneg hr0.le a Q n d
    have hsc_abs : |scaledDiscreteField r a Q n d q| =
        (N : ℝ) * (treeScale r a n q) ^ d * |discreteField r a Q n d q| := by
      rw [scaledDiscreteField_def, abs_mul, abs_of_pos (by positivity)]
    have hrewrite : ((N : ℝ) * (treeScale r a (n + 1) p) ^ d *
          ((N : ℝ) * |discreteField r a Q n d q|)) / ((N : ℝ) * (tauParam N r) ^ d) =
        (N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d *
          (|scaledDiscreteField r a Q n d q| / ((N : ℝ) * (tauParam N r) ^ d)) := by
      rw [hsc_abs, div_pow]; field_simp [hNpos.ne', hρq_pos.ne', htau_pos.ne']
    have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ (Nat.one_le_cast.mpr hN1) hd1
    have htau_pow : (tauParam N r) ^ d ≤ tauParam N r := by
      simpa using pow_le_pow_of_le_one htau_pos.le htau1 hd1
    have hC1_pow : C₁ ^ d ≤ (max C₁ 1) ^ M :=
      (pow_le_pow_left₀ hC₁.le (le_max_left C₁ 1) d).trans
        (pow_le_pow_right₀ (le_max_right C₁ 1) hdM)
    have hpref : (N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d ≤
        (max C₁ 1) ^ M * tauParam N r := by
      calc _ ≤ (N : ℝ) * (C₁ * tauParam N r / (N : ℝ)) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_tau d) hNpos.le
        _ = C₁ ^ d * ((N : ℝ) / (N : ℝ) ^ d) * (tauParam N r) ^ d := by
            rw [div_pow, mul_pow]; ring
        _ ≤ C₁ ^ d * 1 * (tauParam N r) ^ d := by
            gcongr; exact (div_le_one (pow_pos hNpos d)).mpr hN_pow
        _ ≤ (max C₁ 1) ^ M * tauParam N r := by
            rw [mul_one]; exact mul_le_mul hC1_pow htau_pow (by positivity) (by positivity)
    rw [hrewrite]
    exact mul_le_mul hpref hX (div_nonneg (abs_nonneg _) (by positivity)) (by positivity)

/-- Evaluation-error remainder `R^{ev}_{n+1,d}(p)` after subtracting the order `1 ≤ t ≤ M - d`
negative-binomial Taylor terms from `fieldEvalErr`. -/
noncomputable def fieldEvalRem {N : ℕ} (r : ℝ) (a : ∀ k, (Fin k → Fin N) → ℝ)
    (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ) (M n d : ℕ) (p : Fin (n + 1) → Fin N) : ℝ :=
  fieldEvalErr r a Q n d p -
    (N : ℝ) * ∑ t ∈ Finset.Icc 1 (M - d),
      negBinomCoeff d t * (treePt r a Q (n + 1) p - treePt r a Q n (Fin.init p)) ^ t *
        discreteField r a Q n (d + t) (Fin.init p)

/-- Definitional formula for `fieldEvalRem`. -/
theorem fieldEvalRem_def {N : ℕ} (r : ℝ) (a : ∀ k, (Fin k → Fin N) → ℝ)
    (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ) (M n d : ℕ) (p : Fin (n + 1) → Fin N) :
    fieldEvalRem r a Q M n d p =
      fieldEvalErr r a Q n d p -
        (N : ℝ) * ∑ t ∈ Finset.Icc 1 (M - d),
          negBinomCoeff d t * (treePt r a Q (n + 1) p - treePt r a Q n (Fin.init p)) ^ t *
            discreteField r a Q n (d + t) (Fin.init p) := by
  rfl

/-- Expansion identity decomposing `fieldEvalErr` into its Taylor terms and `fieldEvalRem`. -/
theorem fieldEvalErr_eq_sum_add_rem {N : ℕ} (r : ℝ) (a : ∀ k, (Fin k → Fin N) → ℝ)
    (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ) (M n d : ℕ) (p : Fin (n + 1) → Fin N) :
    fieldEvalErr r a Q n d p =
      (N : ℝ) * ∑ t ∈ Finset.Icc 1 (M - d),
        negBinomCoeff d t * (treePt r a Q (n + 1) p - treePt r a Q n (Fin.init p)) ^ t *
          discreteField r a Q n (d + t) (Fin.init p) +
        fieldEvalRem r a Q M n d p := by
  rw [fieldEvalRem_def]; ring

/-- Bounds on the explicit Taylor terms and remainder in `fieldEvalErr`, with constants
depending only on `M` and `C₁` (never on `C_Q`). -/
theorem lemma_field_evaluation {M : ℕ} (hM : 2 ≤ M) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C_exp > 0, ∃ C_rem > 0,
      ∀ {N : ℕ}, 2 ≤ N → ∀ {s r : ℝ}, 0 < s → s < 1 / 2 → 0 < r → (N : ℝ) * r ^ s = 1 →
        tauParam N r ≤ 1 → 48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst →
        (16 * C₁ / chebGapConst) * tauParam N r ≤ 1 / 4 →
        ∀ (n : ℕ), 1 ≤ n →
          ∀ {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
            (∀ w : Fin 0 → Fin N, a 0 w = 1) →
            (∀ k ≤ n + 1, ∀ w : Fin k → Fin N, 1 ≤ a k w) →
            (∀ k, k + 1 ≤ n + 1 → ∀ w : Fin (k + 1) → Fin N,
              a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
            (∀ k < n + 1, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
            (∀ k < n + 1, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
              |chebNode N j - chebNode N l| / 2 ≤
                  |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
                |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
                  2 * |chebNode N j - chebNode N l|) →
            ∀ d, 1 ≤ d → d ≤ M → ∀ p : Fin (n + 1) → Fin N,
              (∀ t, 1 ≤ t → t ≤ M - d →
                ((N : ℝ) * (treeScale r a (n + 1) p) ^ d *
                    |(N : ℝ) * (treePt r a Q (n + 1) p - treePt r a Q n (Fin.init p)) ^ t *
                      discreteField r a Q n (d + t) (Fin.init p)|) /
                    ((N : ℝ) * (tauParam N r) ^ d) ≤
                  C_exp * (tauParam N r) ^ (t + 1) * fieldSup r a Q n (d + t)) ∧
              ((N : ℝ) * (treeScale r a (n + 1) p) ^ d * |fieldEvalRem r a Q M n d p|) /
                  ((N : ℝ) * (tauParam N r) ^ d) ≤
                C_rem * (tauParam N r) ^ (M + 1) := by
  classical
  let ct : ℕ → ℝ := fun d ↦
    if hd : 1 ≤ d then (abs_inv_one_add_pow_sub_sum_le hd (M - d)).choose else 1
  have hct_pos : ∀ d, 0 < ct d := fun d ↦ by
    dsimp only [ct]; split_ifs with hd
    · exact (abs_inv_one_add_pow_sub_sum_le hd (M - d)).choose_spec.1
    · exact one_pos
  let C_tay : ℝ := ∑ d ∈ Finset.Icc 1 M, ct d
  have hCtay_pos : 0 < C_tay := lt_of_lt_of_le (hct_pos 1)
    (Finset.single_le_sum (fun d _ ↦ (hct_pos d).le) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  obtain ⟨C_sum, hCsum_pos, hsum_est⟩ :=
    sum_treeScale_pow_div_abs_sub_pow_le (d := M + 1) (by omega) hC₁
  have hM1 : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨(max C₁ 1) ^ M * 2 ^ M, by positivity,
    (max C₁ 1) ^ M * 2 ^ (M + 1) * C_tay * C_sum, by positivity,
    fun {N} hN {s r} hs0 hs1 hr0 hr htau1 hsmall htau_ev n _ {a Q} ha0 ha_lo ha_hi hQ_bdd
      hQ_bilip d hd1 hdM p ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have htau_pos : 0 < tauParam N r := tauParam_pos hN1 hr0
  let q := Fin.init p; let j := p (Fin.last n)
  set h := treePt r a Q (n + 1) p - treePt r a Q n q
  have ha_par : 1 ≤ a n q := ha_lo n (Nat.le_succ n) q
  have ha_ch : 1 ≤ a (n + 1) p := ha_lo (n + 1) le_rfl p
  have hρq_pos : 0 < treeScale r a n q := treeScale_pos hr0 (lt_of_lt_of_le one_pos ha_par)
  have hρp_pos : 0 < treeScale r a (n + 1) p := treeScale_pos hr0 (lt_of_lt_of_le one_pos ha_ch)
  have hh_eq : h = treeScale r a n q * Q n q (chebNode N j) := by
    dsimp only [h, q, j]; rw [treePt_succ, treeScale_def, add_sub_cancel_left]
  have hh_le : |h| ≤ 2 * treeScale r a n q := by
    rw [hh_eq, abs_mul, abs_of_pos hρq_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hQ_bdd n (Nat.lt_succ_self n) q j) hρq_pos.le
  have hratio_tau := treeScale_child_div_parent_le_tau hN1 hC₁ hr0 ha_par
    (zero_le_one.trans ha_ch) (ha_hi n le_rfl p)
  have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ d := by
    simpa using pow_le_pow_right₀ (Nat.one_le_cast.mpr hN1) hd1
  have hC1_pow : C₁ ^ d ≤ (max C₁ 1) ^ M :=
    (pow_le_pow_left₀ hC₁.le (le_max_left C₁ 1) d).trans
      (pow_le_pow_right₀ (le_max_right C₁ 1) hdM)
  have hpref_div : (N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d /
      (tauParam N r) ^ d ≤ (max C₁ 1) ^ M := by
    calc _ ≤ (N : ℝ) * (C₁ * tauParam N r / (N : ℝ)) ^ d / (tauParam N r) ^ d := by
          gcongr
      _ = C₁ ^ d * ((N : ℝ) / (N : ℝ) ^ d) := by
          rw [div_pow, mul_pow]; field_simp [hNpos.ne', htau_pos.ne']
      _ ≤ C₁ ^ d * 1 := by gcongr; exact (div_le_one (pow_pos hNpos d)).mpr hN_pow
      _ ≤ (max C₁ 1) ^ M := by rw [mul_one]; exact hC1_pow
  constructor
  · intro t ht1 htM
    have hX := abs_scaledDiscreteField_div_le_fieldSup r a Q hN1 n (d + t) q
    have hsc_abs : |scaledDiscreteField r a Q n (d + t) q| =
        (N : ℝ) * (treeScale r a n q) ^ (d + t) * |discreteField r a Q n (d + t) q| := by
      rw [scaledDiscreteField_def, abs_mul, abs_of_pos (by positivity)]
    have hrew : ((N : ℝ) * (treeScale r a (n + 1) p) ^ d *
          |(N : ℝ) * h ^ t * discreteField r a Q n (d + t) q|) /
          ((N : ℝ) * (tauParam N r) ^ d) =
        ((N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d / (tauParam N r) ^ d) *
          (|h| / treeScale r a n q) ^ t * (tauParam N r) ^ (d + t) *
          (|scaledDiscreteField r a Q n (d + t) q| / ((N : ℝ) * (tauParam N r) ^ (d + t))) := by
      rw [abs_mul, abs_mul, abs_of_pos hNpos, abs_pow, hsc_abs, div_pow, div_pow, pow_add, pow_add]
      field_simp [hNpos.ne', hρq_pos.ne', htau_pos.ne']
    have hh_div : (|h| / treeScale r a n q) ^ t ≤ 2 ^ M :=
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hρq_pos).mpr hh_le) t).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have htau_dt : (tauParam N r) ^ (d + t) ≤ (tauParam N r) ^ (t + 1) :=
      pow_le_pow_of_le_one htau_pos.le htau1 (by omega)
    rw [hrew]
    calc _ ≤ (max C₁ 1) ^ M * 2 ^ M * (tauParam N r) ^ (t + 1) * fieldSup r a Q n (d + t) := by
          gcongr
      _ = ((max C₁ 1) ^ M * 2 ^ M) * (tauParam N r) ^ (t + 1) * fieldSup r a Q n (d + t) := by
          ring
  · have hrem_sum : fieldEvalRem r a Q M n d p =
        (N : ℝ) * ∑ z ∈ Finset.univ.erase q,
          (((treePt r a Q (n + 1) p - treePt r a Q n z) ^ d)⁻¹ -
            ∑ t ∈ Finset.range (M - d + 1),
              negBinomCoeff d t * h ^ t * ((treePt r a Q n q - treePt r a Q n z) ^ (d + t))⁻¹) := by
      rw [fieldEvalRem_def, fieldEvalErr_def, ← mul_sub]
      congr 1
      have hswap : ∑ t ∈ Finset.Icc 1 (M - d),
            negBinomCoeff d t * h ^ t * discreteField r a Q n (d + t) q =
          ∑ z ∈ Finset.univ.erase q, ∑ t ∈ Finset.Icc 1 (M - d),
            negBinomCoeff d t * h ^ t * ((treePt r a Q n q - treePt r a Q n z) ^ (d + t))⁻¹ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [discreteField_def, Finset.mul_sum]
      rw [hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hrange : Finset.range (M - d + 1) = insert 0 (Finset.Icc 1 (M - d)) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), negBinomCoeff_zero, pow_zero, one_mul, one_mul,
        add_zero]
      ring
    have hct_eq : ct d = (abs_inv_one_add_pow_sub_sum_le hd1 (M - d)).choose := by
      dsimp only [ct]; split_ifs; rfl
    have hct_spec : ∀ {u : ℝ}, |u| ≤ 1 / 4 →
        |((1 + u) ^ d)⁻¹ - ∑ t ∈ Finset.range (M - d + 1), negBinomCoeff d t * u ^ t| ≤
          ct d * |u| ^ (M - d + 1) := by
      rw [hct_eq]; exact (abs_inv_one_add_pow_sub_sum_le hd1 (M - d)).choose_spec.2
    have hterm_rem : ∀ z ∈ Finset.univ.erase q,
        |((treePt r a Q (n + 1) p - treePt r a Q n z) ^ d)⁻¹ -
            ∑ t ∈ Finset.range (M - d + 1),
              negBinomCoeff d t * h ^ t * ((treePt r a Q n q - treePt r a Q n z) ^ (d + t))⁻¹| ≤
          ct d * 2 ^ (M + 1) * (treeScale r a n q) ^ (M - d + 1) /
            |treePt r a Q n q - treePt r a Q n z| ^ (M + 1) := fun z hz ↦ by
      have hzq : z ≠ q := (Finset.mem_erase.mp hz).1
      set w := treePt r a Q n q - treePt r a Q n z
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr fun heq ↦ hzq.symm
        (treePt_inj_prefix hN hs0 hs1 hC₁ hr0 hr ha0 (fun k hk ↦ ha_lo k (by omega))
          (fun k hk ↦ ha_hi k (by omega)) (fun k hk ↦ hQ_bdd k (by omega))
          (fun k hk ↦ hQ_bilip k (by omega)) hsmall le_rfl heq)
      have hw_pos : 0 < |w| := abs_pos.mpr hw_ne
      have hrel := treeScale_add_div_abs_sub_le hN hs0 hs1 hC₁ hr0 hr ha0
        (fun k hk ↦ ha_lo k (by omega)) (fun k hk ↦ ha_hi k (by omega))
        (fun k hk ↦ hQ_bdd k (by omega)) (fun k hk ↦ hQ_bilip k (by omega)) hsmall hzq
      have hρz_nn : 0 ≤ treeScale r a n z :=
        (treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n (Nat.le_succ n) z))).le
      have hu_le : |h / w| ≤ 1 / 4 := by
        rw [abs_div]
        calc |h| / |w| ≤ (2 * treeScale r a n q) / |w| := by gcongr
          _ ≤ 2 * ((treeScale r a n q + treeScale r a n z) / |w|) := by
              rw [mul_div_assoc]; gcongr; linarith
          _ ≤ 2 * ((8 * C₁ / chebGapConst) * tauParam N r) :=
              mul_le_mul_of_nonneg_left hrel zero_le_two
          _ = (16 * C₁ / chebGapConst) * tauParam N r := by ring
          _ ≤ 1 / 4 := htau_ev
      have hfac : ((treePt r a Q (n + 1) p - treePt r a Q n z) ^ d)⁻¹ -
            ∑ t ∈ Finset.range (M - d + 1), negBinomCoeff d t * h ^ t * (w ^ (d + t))⁻¹ =
          (w ^ d)⁻¹ * (((1 + h / w) ^ d)⁻¹ -
            ∑ t ∈ Finset.range (M - d + 1), negBinomCoeff d t * (h / w) ^ t) := by
        have hpw : treePt r a Q (n + 1) p - treePt r a Q n z = w * (1 + h / w) := by
          calc treePt r a Q (n + 1) p - treePt r a Q n z = w + h := by dsimp only [w, h]; ring
            _ = w * (1 + h / w) := by field_simp [hw_ne]
        rw [hpw, mul_pow, mul_inv, mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [div_pow, pow_add, mul_inv]; ring
      rw [hfac, abs_mul, abs_inv, abs_pow]
      have htay := hct_spec hu_le
      have h2le : (2 : ℝ) ^ (M - d + 1) ≤ 2 ^ (M + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (|w| ^ d)⁻¹ * |((1 + h / w) ^ d)⁻¹ -
              ∑ t ∈ Finset.range (M - d + 1), negBinomCoeff d t * (h / w) ^ t|
          ≤ (|w| ^ d)⁻¹ * (ct d * |h / w| ^ (M - d + 1)) :=
            mul_le_mul_of_nonneg_left htay (by positivity)
        _ = ct d * |h| ^ (M - d + 1) / |w| ^ (M + 1) := by
            rw [abs_div, div_pow, show M + 1 = d + (M - d + 1) by omega, pow_add]
            field_simp [hw_pos.ne']
            ring
        _ ≤ ct d * (2 * treeScale r a n q) ^ (M - d + 1) / |w| ^ (M + 1) := by
            gcongr; exact (hct_pos d).le
        _ = ct d * 2 ^ (M - d + 1) * (treeScale r a n q) ^ (M - d + 1) / |w| ^ (M + 1) := by
            rw [mul_pow]; ring
        _ ≤ ct d * 2 ^ (M + 1) * (treeScale r a n q) ^ (M - d + 1) / |w| ^ (M + 1) := by
            have := (hct_pos d).le; gcongr
    have hrem_bd : |fieldEvalRem r a Q M n d p| ≤
        (N : ℝ) * (ct d * 2 ^ (M + 1) * (treeScale r a n q) ^ (M - d + 1)) *
          ∑ z ∈ Finset.univ.erase q, (|treePt r a Q n q - treePt r a Q n z| ^ (M + 1))⁻¹ := by
      rw [hrem_sum, abs_mul, abs_of_pos hNpos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hNpos.le
      calc _ ≤ ∑ z ∈ Finset.univ.erase q,
            ct d * 2 ^ (M + 1) * (treeScale r a n q) ^ (M - d + 1) /
              |treePt r a Q n q - treePt r a Q n z| ^ (M + 1) := Finset.sum_le_sum hterm_rem
        _ = (ct d * 2 ^ (M + 1) * (treeScale r a n q) ^ (M - d + 1)) *
            ∑ z ∈ Finset.univ.erase q, (|treePt r a Q n q - treePt r a Q n z| ^ (M + 1))⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
    have hgeom := hsum_est hN hs0 hs1 hr0 hr htau1 n ha0 (fun k hk ↦ ha_lo k (by omega))
      (fun k hk ↦ ha_hi k (by omega)) (fun k hk ↦ hQ_bdd k (by omega))
      (fun k hk ↦ hQ_bilip k (by omega)) hsmall 0 (Nat.zero_le _) q
    simp only [Nat.sub_zero, pow_zero, mul_one] at hgeom
    have hgeom' : (treeScale r a n q) ^ (M + 1) *
          ∑ z ∈ Finset.univ.erase q, (|treePt r a Q n q - treePt r a Q n z| ^ (M + 1))⁻¹ ≤
        C_sum * (tauParam N r) ^ (M + 1) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm).trans_le hgeom
    have hct_le : ct d ≤ C_tay :=
      Finset.single_le_sum (fun k _ ↦ (hct_pos k).le) (Finset.mem_Icc.mpr ⟨hd1, hdM⟩)
    calc ((N : ℝ) * (treeScale r a (n + 1) p) ^ d * |fieldEvalRem r a Q M n d p|) /
          ((N : ℝ) * (tauParam N r) ^ d)
        ≤ ((N : ℝ) * (treeScale r a (n + 1) p) ^ d *
            ((N : ℝ) * (ct d * 2 ^ (M + 1) * (treeScale r a n q) ^ (M - d + 1)) *
              ∑ z ∈ Finset.univ.erase q,
                (|treePt r a Q n q - treePt r a Q n z| ^ (M + 1))⁻¹)) /
            ((N : ℝ) * (tauParam N r) ^ d) := by gcongr
      _ = ((N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d / (tauParam N r) ^ d) *
            (ct d * 2 ^ (M + 1)) *
            ((treeScale r a n q) ^ (M + 1) *
              ∑ z ∈ Finset.univ.erase q,
                (|treePt r a Q n q - treePt r a Q n z| ^ (M + 1))⁻¹) := by
            rw [div_pow, show (treeScale r a n q) ^ (M + 1) =
              (treeScale r a n q) ^ d * (treeScale r a n q) ^ (M - d + 1) by
              rw [← pow_add, show d + (M - d + 1) = M + 1 by omega]]
            field_simp [hNpos.ne', hρq_pos.ne', htau_pos.ne']
      _ ≤ (max C₁ 1) ^ M * (C_tay * 2 ^ (M + 1)) * (C_sum * (tauParam N r) ^ (M + 1)) := by
            have hct_nn := (hct_pos d).le
            have hsum_nn : 0 ≤ (treeScale r a n q) ^ (M + 1) *
                ∑ z ∈ Finset.univ.erase q,
                  (|treePt r a Q n q - treePt r a Q n z| ^ (M + 1))⁻¹ :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
            exact mul_le_mul (mul_le_mul hpref_div (by gcongr) (by positivity) (by positivity))
              hgeom' hsum_nn (by positivity)
      _ = ((max C₁ 1) ^ M * 2 ^ (M + 1) * C_tay * C_sum) * (tauParam N r) ^ (M + 1) := by ring

end FieldLocalAndEvaluation

/-! ### Cluster-Error Estimate and Uniform Higher-Order Potential Bound -/

section FieldClusterAndMain

/-- Cluster-error estimate `N * ρ_p ^ d * |E^{cl}_{n+1,d}(p)| ≤ C_cl * N * τ ^ (d + 2)` and its
normalized form, with constant depending only on `M` and `C₁` (never on `C_Q`). -/
theorem lemma_field_cluster {M : ℕ} (hM : 2 ≤ M) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C_cl > 0,
      ∀ {N : ℕ}, 2 ≤ N → ∀ {s r : ℝ}, 0 < s → s < 1 / 2 → 0 < r → (N : ℝ) * r ^ s = 1 →
        tauParam N r ≤ 1 → 48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst →
        (32 * C₁ / chebGapConst) * tauParam N r ≤ 1 / 4 →
        ∀ (n : ℕ), 1 ≤ n →
          ∀ {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
            (∀ w : Fin 0 → Fin N, a 0 w = 1) →
            (∀ k ≤ n + 1, ∀ w : Fin k → Fin N, 1 ≤ a k w) →
            (∀ k, k + 1 ≤ n + 1 → ∀ w : Fin (k + 1) → Fin N,
              a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
            (∀ k < n + 1, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
            (∀ k < n + 1, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
              |chebNode N j - chebNode N l| / 2 ≤
                  |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
                |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
                  2 * |chebNode N j - chebNode N l|) →
            (∀ z : Fin n → Fin N, ∑ m : Fin N, Q n z (chebNode N m) = 0) →
            ∀ d, 1 ≤ d → d ≤ M → ∀ p : Fin (n + 1) → Fin N,
              (N : ℝ) * (treeScale r a (n + 1) p) ^ d * |fieldClusterErr r a Q n d p| ≤
                  C_cl * (N : ℝ) * (tauParam N r) ^ (d + 2) ∧
                ((N : ℝ) * (treeScale r a (n + 1) p) ^ d * |fieldClusterErr r a Q n d p|) /
                    ((N : ℝ) * (tauParam N r) ^ d) ≤
                  C_cl * (tauParam N r) ^ 2 := by
  classical
  let c2 : ℕ → ℝ := fun d ↦
    if hd : 1 ≤ d then (abs_inv_one_sub_pow_sub_linear_le hd).choose else 1
  have hc2_pos : ∀ d, 0 < c2 d := fun d ↦ by
    dsimp only [c2]; split_ifs with hd
    · exact (abs_inv_one_sub_pow_sub_linear_le hd).choose_spec.1
    · exact one_pos
  let cs : ℕ → ℝ := fun d ↦
    (sum_treeScale_pow_div_abs_sub_pow_le (d := d + 2) (by omega) hC₁).choose
  have hcs_pos : ∀ d, 0 < cs d := fun d ↦
    (sum_treeScale_pow_div_abs_sub_pow_le (d := d + 2) (by omega) hC₁).choose_spec.1
  let C_prod : ℝ := ∑ d ∈ Finset.Icc 1 M, c2 d * cs d
  have hCprod_pos : 0 < C_prod := lt_of_lt_of_le (mul_pos (hc2_pos 1) (hcs_pos 1))
    (Finset.single_le_sum (fun d _ ↦ mul_nonneg (hc2_pos d).le (hcs_pos d).le)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hM1 : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left _ _)
  set C_cl : ℝ := (max C₁ 1) ^ M * 4 * 2 ^ (M + 2) * C_prod
  refine ⟨C_cl, by positivity, fun {N} hN {s r} hs0 hs1 hr0 hr htau1 hsmall htau_cl n _ {a Q}
    ha0 ha_lo ha_hi hQ_bdd hQ_bilip hQ_bary d hd1 hdM p ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have htau_pos : 0 < tauParam N r := tauParam_pos hN1 hr0
  let q := Fin.init p; let j := p (Fin.last n)
  set h := treePt r a Q (n + 1) p - treePt r a Q n q
  have ha_par : 1 ≤ a n q := ha_lo n (Nat.le_succ n) q
  have ha_ch : 1 ≤ a (n + 1) p := ha_lo (n + 1) le_rfl p
  have hρq_pos : 0 < treeScale r a n q := treeScale_pos hr0 (lt_of_lt_of_le one_pos ha_par)
  have hρp_pos : 0 < treeScale r a (n + 1) p := treeScale_pos hr0 (lt_of_lt_of_le one_pos ha_ch)
  have hh_le : |h| ≤ 2 * treeScale r a n q := by
    have hh_eq : h = treeScale r a n q * Q n q (chebNode N j) := by
      dsimp only [h, q, j]; rw [treePt_succ, treeScale_def, add_sub_cancel_left]
    rw [hh_eq, abs_mul, abs_of_pos hρq_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hQ_bdd n (Nat.lt_succ_self n) q j) hρq_pos.le
  have hc2_eq : c2 d = (abs_inv_one_sub_pow_sub_linear_le hd1).choose := by
    dsimp only [c2]; split_ifs; rfl
  have hc2_spec : ∀ {u : ℝ}, |u| ≤ 1 / 4 →
      |((1 - u) ^ d)⁻¹ - (1 + (d : ℝ) * u)| ≤ c2 d * u ^ 2 := by
    rw [hc2_eq]; exact (abs_inv_one_sub_pow_sub_linear_le hd1).choose_spec.2
  have hterm_cl : ∀ z ∈ Finset.univ.erase q,
      |(∑ m : Fin N, ((treePt r a Q (n + 1) p - treePt r a Q (n + 1) (Fin.snoc z m)) ^ d)⁻¹) -
          (N : ℝ) * ((treePt r a Q (n + 1) p - treePt r a Q n z) ^ d)⁻¹| ≤
        4 * 2 ^ (M + 2) * c2 d * (N : ℝ) * (treeScale r a n z) ^ 2 /
          |treePt r a Q n q - treePt r a Q n z| ^ (d + 2) := fun z hz ↦ by
    have hzq : z ≠ q := (Finset.mem_erase.mp hz).1
    set w := treePt r a Q n q - treePt r a Q n z
    set v := treePt r a Q (n + 1) p - treePt r a Q n z
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr fun heq ↦ hzq.symm
      (treePt_inj_prefix hN hs0 hs1 hC₁ hr0 hr ha0 (fun k hk ↦ ha_lo k (by omega))
        (fun k hk ↦ ha_hi k (by omega)) (fun k hk ↦ hQ_bdd k (by omega))
        (fun k hk ↦ hQ_bilip k (by omega)) hsmall le_rfl heq)
    have hw_pos : 0 < |w| := abs_pos.mpr hw_ne
    have hrel := treeScale_add_div_abs_sub_le hN hs0 hs1 hC₁ hr0 hr ha0
      (fun k hk ↦ ha_lo k (by omega)) (fun k hk ↦ ha_hi k (by omega))
      (fun k hk ↦ hQ_bdd k (by omega)) (fun k hk ↦ hQ_bilip k (by omega)) hsmall hzq
    have hρz_pos : 0 < treeScale r a n z :=
      treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n (Nat.le_succ n) z))
    have hh_w : |h| ≤ (1 / 2) * |w| := by
      have : |h| / |w| ≤ 1 / 2 := calc
        |h| / |w| ≤ (2 * treeScale r a n q) / |w| := by gcongr
        _ ≤ 2 * ((treeScale r a n q + treeScale r a n z) / |w|) := by
            rw [mul_div_assoc]; gcongr; linarith
        _ ≤ 2 * ((8 * C₁ / chebGapConst) * tauParam N r) :=
            mul_le_mul_of_nonneg_left hrel zero_le_two
        _ ≤ (32 * C₁ / chebGapConst) * tauParam N r := by
            have h0 : 0 ≤ C₁ / chebGapConst * tauParam N r := by
              have := chebGapConst_pos; have := tauParam_nonneg N hr0.le; positivity
            have h1 : 2 * (8 * C₁ / chebGapConst * tauParam N r) =
                16 * (C₁ / chebGapConst * tauParam N r) := by ring
            have h2 : (32 * C₁ / chebGapConst) * tauParam N r =
                32 * (C₁ / chebGapConst * tauParam N r) := by ring
            linarith
        _ ≤ 1 / 2 := htau_cl.trans (by norm_num)
      rwa [div_le_iff₀ hw_pos] at this
    have hv_ge : |w| / 2 ≤ |v| := by
      have hvw : v = w + h := by dsimp only [v, w, h]; ring
      have := abs_sub_abs_le_abs_sub w (-h)
      rw [sub_neg_eq_add, abs_neg, ← hvw] at this; linarith
    have hv_pos : 0 < |v| := lt_of_lt_of_le (half_pos hw_pos) hv_ge
    have hv_ne : v ≠ 0 := abs_pos.mp hv_pos
    let u : Fin N → ℝ := fun m ↦ treeScale r a n z * Q n z (chebNode N m)
    have hu_sum : ∑ m : Fin N, u m = 0 := by
      dsimp only [u]; rw [← Finset.mul_sum, hQ_bary z, mul_zero]
    have hu_le : ∀ m : Fin N, |u m| ≤ 2 * treeScale r a n z := fun m ↦ by
      dsimp only [u]; rw [abs_mul, abs_of_pos hρz_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hQ_bdd n (Nat.lt_succ_self n) z m) hρz_pos.le
    have hu_div : ∀ m : Fin N, |u m / v| ≤ 1 / 4 := fun m ↦ by
      rw [abs_div]
      calc |u m| / |v| ≤ (2 * treeScale r a n z) / (|w| / 2) :=
            div_le_div₀ (by positivity) (hu_le m) (half_pos hw_pos) hv_ge
        _ = 4 * (treeScale r a n z / |w|) := by ring
        _ ≤ 4 * ((treeScale r a n q + treeScale r a n z) / |w|) := by gcongr; linarith
        _ ≤ 4 * ((8 * C₁ / chebGapConst) * tauParam N r) :=
            mul_le_mul_of_nonneg_left hrel (by norm_num)
        _ = (32 * C₁ / chebGapConst) * tauParam N r := by ring
        _ ≤ 1 / 4 := htau_cl
    have hrew_z : (∑ m : Fin N, ((treePt r a Q (n + 1) p -
            treePt r a Q (n + 1) (Fin.snoc z m)) ^ d)⁻¹) - (N : ℝ) * (v ^ d)⁻¹ =
        (v ^ d)⁻¹ * ∑ m : Fin N, (((1 - u m / v) ^ d)⁻¹ - (1 + (d : ℝ) * (u m / v))) := by
      have hlin : ∑ m : Fin N, (1 + (d : ℝ) * (u m / v)) = (N : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, show ∑ m : Fin N, (d : ℝ) * (u m / v) =
            ((d : ℝ) / v) * ∑ m : Fin N, u m by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hu_sum, mul_zero, add_zero]
      rw [Finset.sum_sub_distrib, hlin, mul_sub, Finset.mul_sum, mul_comm (v ^ d)⁻¹ (N : ℝ)]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpy : treePt r a Q (n + 1) p - treePt r a Q (n + 1) (Fin.snoc z m) =
          v * (1 - u m / v) := by
        calc treePt r a Q (n + 1) p - treePt r a Q (n + 1) (Fin.snoc z m)
            = v - u m := by rw [treePt_snoc_eq_add_treeScale]; dsimp only [v, u]; ring
          _ = v * (1 - u m / v) := by field_simp [hv_ne]
      rw [hpy, mul_pow, mul_inv]
    rw [hrew_z, abs_mul, abs_inv, abs_pow]
    have hsum_m : |∑ m : Fin N, (((1 - u m / v) ^ d)⁻¹ - (1 + (d : ℝ) * (u m / v)))| ≤
        (N : ℝ) * (c2 d * (4 * (treeScale r a n z) ^ 2 / |v| ^ 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _m : Fin N, c2 d * (4 * (treeScale r a n z) ^ 2 / |v| ^ 2) :=
            Finset.sum_le_sum fun m _ ↦ by
              have hq := hc2_spec (hu_div m)
              refine hq.trans (mul_le_mul_of_nonneg_left ?_ (hc2_pos d).le)
              rw [div_pow, ← sq_abs (u m), ← sq_abs v]
              calc |u m| ^ 2 / |v| ^ 2 ≤ (2 * treeScale r a n z) ^ 2 / |v| ^ 2 := by
                    gcongr; exact hu_le m
                _ = 4 * (treeScale r a n z) ^ 2 / |v| ^ 2 := by ring
        _ = (N : ℝ) * (c2 d * (4 * (treeScale r a n z) ^ 2 / |v| ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hv_pow : (|v| ^ (d + 2))⁻¹ ≤ 2 ^ (M + 2) * (|w| ^ (d + 2))⁻¹ := by
      have h1 : (|w| / 2) ^ (d + 2) ≤ |v| ^ (d + 2) :=
        pow_le_pow_left₀ (half_pos hw_pos).le hv_ge (d + 2)
      have h2 := inv_anti₀ (pow_pos (half_pos hw_pos) (d + 2)) h1
      rw [div_pow, inv_div, div_eq_mul_inv] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (by positivity))
    calc (|v| ^ d)⁻¹ * |∑ m : Fin N, (((1 - u m / v) ^ d)⁻¹ - (1 + (d : ℝ) * (u m / v)))|
        ≤ (|v| ^ d)⁻¹ * ((N : ℝ) * (c2 d * (4 * (treeScale r a n z) ^ 2 / |v| ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_m (by positivity)
      _ = 4 * c2 d * (N : ℝ) * (treeScale r a n z) ^ 2 * (|v| ^ (d + 2))⁻¹ := by
          rw [pow_add]; field_simp [hv_pos.ne']
      _ ≤ 4 * c2 d * (N : ℝ) * (treeScale r a n z) ^ 2 * (2 ^ (M + 2) * (|w| ^ (d + 2))⁻¹) := by
          have := (hc2_pos d).le; gcongr
      _ = 4 * 2 ^ (M + 2) * c2 d * (N : ℝ) * (treeScale r a n z) ^ 2 / |w| ^ (d + 2) := by
          rw [div_eq_mul_inv]; ring
  have hcl_sum : |fieldClusterErr r a Q n d p| ≤
      4 * 2 ^ (M + 2) * c2 d * (N : ℝ) *
        ∑ z ∈ Finset.univ.erase q,
          (treeScale r a n z) ^ 2 / |treePt r a Q n q - treePt r a Q n z| ^ (d + 2) := by
    rw [fieldClusterErr_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_cl).trans_eq ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgeom : ∑ z ∈ Finset.univ.erase q,
        (treeScale r a n q) ^ d * (treeScale r a n z) ^ 2 /
          |treePt r a Q n q - treePt r a Q n z| ^ (d + 2) ≤
      cs d * (tauParam N r) ^ (d + 2) := by
    simpa only [Nat.add_sub_cancel] using
      (sum_treeScale_pow_div_abs_sub_pow_le (d := d + 2) (by omega) hC₁).choose_spec.2
        hN hs0 hs1 hr0 hr htau1 n ha0 (fun k hk ↦ ha_lo k (by omega))
        (fun k hk ↦ ha_hi k (by omega)) (fun k hk ↦ hQ_bdd k (by omega))
        (fun k hk ↦ hQ_bilip k (by omega)) hsmall 2 (by omega) q
  have hgeom' : (treeScale r a n q) ^ d *
        ∑ z ∈ Finset.univ.erase q,
          (treeScale r a n z) ^ 2 / |treePt r a Q n q - treePt r a Q n z| ^ (d + 2) ≤
      cs d * (tauParam N r) ^ (d + 2) := by
    rw [Finset.mul_sum]
    exact (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans hgeom
  have hratio_tau := treeScale_child_div_parent_le_tau hN1 hC₁ hr0 ha_par
    (zero_le_one.trans ha_ch) (ha_hi n le_rfl p)
  have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ d := by
    simpa using pow_le_pow_right₀ (Nat.one_le_cast.mpr hN1) hd1
  have hC1_pow : C₁ ^ d ≤ (max C₁ 1) ^ M :=
    (pow_le_pow_left₀ hC₁.le (le_max_left C₁ 1) d).trans
      (pow_le_pow_right₀ (le_max_right C₁ 1) hdM)
  have hpref_cl : (N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d ≤
      (max C₁ 1) ^ M := by
    calc _ ≤ (N : ℝ) * (C₁ * tauParam N r / (N : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_tau d) hNpos.le
      _ = C₁ ^ d * ((N : ℝ) / (N : ℝ) ^ d) * (tauParam N r) ^ d := by rw [div_pow, mul_pow]; ring
      _ ≤ C₁ ^ d * 1 * 1 := by
          gcongr
          · exact (div_le_one (pow_pos hNpos d)).mpr hN_pow
          · exact pow_le_one₀ htau_pos.le htau1
      _ ≤ (max C₁ 1) ^ M := by rw [mul_one, mul_one]; exact hC1_pow
  have hc2cs_le : c2 d * cs d ≤ C_prod :=
    Finset.single_le_sum (fun k _ ↦ mul_nonneg (hc2_pos k).le (hcs_pos k).le)
      (Finset.mem_Icc.mpr ⟨hd1, hdM⟩)
  have hmain : (N : ℝ) * (treeScale r a (n + 1) p) ^ d * |fieldClusterErr r a Q n d p| ≤
      C_cl * (N : ℝ) * (tauParam N r) ^ (d + 2) := by
    have hsum_nn : 0 ≤ (treeScale r a n q) ^ d *
        ∑ z ∈ Finset.univ.erase q,
          (treeScale r a n z) ^ 2 / |treePt r a Q n q - treePt r a Q n z| ^ (d + 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    calc _ ≤ (N : ℝ) * (treeScale r a (n + 1) p) ^ d *
          (4 * 2 ^ (M + 2) * c2 d * (N : ℝ) *
            ∑ z ∈ Finset.univ.erase q,
              (treeScale r a n z) ^ 2 / |treePt r a Q n q - treePt r a Q n z| ^ (d + 2)) := by
          gcongr
      _ = (N : ℝ) * (4 * 2 ^ (M + 2) * c2 d) *
            ((N : ℝ) * (treeScale r a (n + 1) p / treeScale r a n q) ^ d) *
            ((treeScale r a n q) ^ d *
              ∑ z ∈ Finset.univ.erase q,
                (treeScale r a n z) ^ 2 / |treePt r a Q n q - treePt r a Q n z| ^ (d + 2)) := by
          rw [div_pow]; field_simp [hρq_pos.ne']
      _ ≤ (N : ℝ) * (4 * 2 ^ (M + 2) * c2 d) * (max C₁ 1) ^ M *
            (cs d * (tauParam N r) ^ (d + 2)) := by
          have := (hc2_pos d).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpref_cl (by positivity)) hgeom' hsum_nn
            (by positivity)
      _ = ((max C₁ 1) ^ M * 4 * 2 ^ (M + 2) * (c2 d * cs d)) *
            ((N : ℝ) * (tauParam N r) ^ (d + 2)) := by ring
      _ ≤ C_cl * ((N : ℝ) * (tauParam N r) ^ (d + 2)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_cl]; gcongr) (by positivity)
      _ = C_cl * (N : ℝ) * (tauParam N r) ^ (d + 2) := by ring
  refine ⟨hmain, (div_le_iff₀ (by positivity)).mpr ?_⟩
  exact hmain.trans_eq (by rw [pow_add]; ring)

/-- Uniform discrete potential bound `|Λ_{m,d}(p)| ≤ C_Λ * N * τ ^ d` for all `1 ≤ m ≤ n`,
`1 ≤ d ≤ M`, and `p : Fin m → Fin N`, where `C_Λ` depends only on `M` and `C₁` (never on `C_Q`). -/
theorem lemma_higher_potential {M : ℕ} (hM : 2 ≤ M) {s C₁ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) :
    ∃ C_Λ > 0, ∀ {C_Q : ℝ}, 0 < C_Q → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
        ∀ (n : ℕ) {a : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
          (∀ w : Fin 0 → Fin N, a 0 w = 1) →
          (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a k w) →
          (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
            a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
          (∀ k < n, ∀ w : Fin k → Fin N, ContinuousOn (Q k w) (Set.Icc (-1 : ℝ) 1)) →
          (∀ k < n, ∀ w : Fin k → Fin N, DifferentiableOn ℝ (Q k w) (Set.Ioo (-1 : ℝ) 1)) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
            |deriv (Q k w) t - 1| ≤ C_Q * tauParam N r) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∑ j : Fin N, Q k w (chebNode N j) = 0) →
          ∀ m, 1 ≤ m → m ≤ n → ∀ d, 1 ≤ d → d ≤ M → ∀ p : Fin m → Fin N,
            |scaledDiscreteField r a Q m d p| ≤ C_Λ * (N : ℝ) * (tauParam N r) ^ d := by
  obtain ⟨C_sib, hCsib_pos, C_tr, hCtr_pos, hlocal⟩ := lemma_field_local (M := M) hC₁
  obtain ⟨C_exp, hCexp_pos, C_rem, hCrem_pos, heval⟩ := lemma_field_evaluation hM hC₁
  obtain ⟨C_cl, hCcl_pos, hcl⟩ := lemma_field_cluster hM hC₁
  set C_nbc : ℝ := ∑ d ∈ Finset.Icc 1 M, ∑ t ∈ Finset.Icc 1 M, |negBinomCoeff d t|
  have hCnbc_nn : 0 ≤ C_nbc :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set C₀ : ℝ := C_sib + C_rem + C_cl
  set C_rec : ℝ := C_tr + C_nbc * C_exp
  have hC₀_pos : 0 < C₀ := by positivity
  have hCrec_pos : 0 < C_rec := by positivity
  refine ⟨2 * C₀, by positivity, fun {C_Q} hCQ ↦ ?_⟩
  have hM1 : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hcpos := chebGapConst_pos
  set ε : ℝ := min (min (min (1 / (2 * C_Q)) (chebGapConst / (48 * max C₁ 1)))
    (min (chebGapConst / (128 * C₁)) (1 / (2 * C_rec)))) 1
  have hε_pos : 0 < ε := lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))) one_pos
  obtain ⟨N₁, hN₁, htau_le⟩ := exists_tauParam_le hs0 hs1 hε_pos
  obtain ⟨N₂, hN₂, hlog_le⟩ := exists_tauParam_mul_log_le hs0 hs1 (inv_pos.mpr hCQ)
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), fun {N} hN {r} hr0 hr n {a Q} ha0 ha_lo ha_hi
    hQ_cont hQ_diff hQ_deriv hQ_bary ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₁.trans ((le_max_left N₁ N₂).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have htau_pos : 0 < tauParam N r := tauParam_pos hN1 hr0
  have htau := htau_le ((le_max_left N₁ N₂).trans hN) hr0 hr
  have htau1 : tauParam N r ≤ 1 := htau.trans (min_le_right _ _)
  have hδ0 : 0 ≤ C_Q * tauParam N r := by positivity
  have hCQ_half : C_Q * tauParam N r ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (htau.trans (((min_le_left _ _).trans
      (min_le_left _ _)).trans (min_le_left _ _))) hCQ.le).trans_eq (by field_simp [hCQ.ne'])
  have hCQ_log : C_Q * tauParam N r * Real.log (N : ℝ) ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hlog_le ((le_max_right N₁ N₂).trans hN) hr0 hr)
      hCQ.le).trans_eq (mul_inv_cancel₀ hCQ.ne')
  have hsmall : 48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst :=
    (show _ = (48 * max C₁ 1) * tauParam N r by rw [tauParam_def]; ring).trans_le
      ((mul_le_mul_of_nonneg_left (htau.trans (((min_le_left _ _).trans
        (min_le_left _ _)).trans (min_le_right _ _))) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
  have htau_cl : (32 * C₁ / chebGapConst) * tauParam N r ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (htau.trans (((min_le_left _ _).trans
      (min_le_right _ _)).trans (min_le_left _ _))) (by positivity)).trans_eq
      (by field_simp [hC₁.ne', hcpos.ne']; ring)
  have htau_ev : (16 * C₁ / chebGapConst) * tauParam N r ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (by gcongr; norm_num) htau_pos.le).trans htau_cl
  have htau_rec : C_rec * tauParam N r ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (htau.trans (((min_le_left _ _).trans
      (min_le_right _ _)).trans (min_le_right _ _))) hCrec_pos.le).trans_eq
      (by field_simp [hCrec_pos.ne'])
  have hQ_bdd := fun k hk w (j : Fin N) ↦ abs_le_two_of_deriv_sub_one_le (hQ_cont k hk w)
    (hQ_diff k hk w) hδ0 (hQ_deriv k hk w) hCQ_half hN1 (hQ_bary k hk w) (chebNode_mem_Icc j)
  have hQ_bilip := fun k hk w (j l : Fin N) ↦ bilip_of_deriv_sub_one_le (hQ_cont k hk w)
    (hQ_diff k hk w) hδ0 (hQ_deriv k hk w) hCQ_half (chebNode_mem_Icc j) (chebNode_mem_Icc l)
  have hind : ∀ m, 1 ≤ m → m ≤ n → fieldMaxSup r a Q M m ≤ 2 * C₀ := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · refine fieldMaxSup_le_of_forall r a Q (by positivity) fun d hd1 hdM ↦
          fieldSup_le_of_forall r a Q (by positivity) fun p ↦ ?_
        have hloc := (hlocal hN2 hr0 hCQ htau1 hCQ_half hCQ_log 0 p (ha_lo 0 (by omega) _)
          (ha_lo 1 hmn p) (ha_hi 0 hmn p) (hQ_cont 0 (by omega) _) (hQ_diff 0 (by omega) _)
          (hQ_deriv 0 (by omega) _) d hd1 hdM).1
        have hsc : |scaledDiscreteField r a Q 1 d p| =
            (N : ℝ) * (treeScale r a 1 p) ^ d * |fieldSibling r a Q 0 d p| := by
          have hρp : 0 < treeScale r a 1 p :=
            treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo 1 hmn p))
          rw [scaledDiscreteField_def, discreteField_one_eq_fieldSibling, abs_mul,
            abs_of_pos (by positivity)]
        rw [hsc, div_le_iff₀ (by positivity)]
        have hC_le : C_sib ≤ 2 * C₀ := by dsimp only [C₀]; linarith
        exact (hloc.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
      · have hih : fieldMaxSup r a Q M k ≤ 2 * C₀ := ih hk_pos (by omega)
        have hXk_nn : 0 ≤ fieldMaxSup r a Q M k := fieldMaxSup_nonneg hr0.le a Q M k
        refine fieldMaxSup_le_of_forall r a Q (by positivity) fun d hd1 hdM ↦
          fieldSup_le_of_forall r a Q (by positivity) fun p ↦ ?_
        have hloc := hlocal hN2 hr0 hCQ htau1 hCQ_half hCQ_log k p (ha_lo k (by omega) _)
          (ha_lo (k + 1) hmn p) (ha_hi k hmn p) (hQ_cont k (by omega) _)
          (hQ_diff k (by omega) _) (hQ_deriv k (by omega) _) d hd1 hdM
        have hev := heval hN2 hs0 hs1 hr0 hr htau1 hsmall htau_ev k hk_pos ha0
          (fun j hj ↦ ha_lo j (by omega)) (fun j hj ↦ ha_hi j (by omega))
          (fun j hj ↦ hQ_bdd j (by omega)) (fun j hj ↦ hQ_bilip j (by omega)) d hd1 hdM p
        have hclu := (hcl hN2 hs0 hs1 hr0 hr htau1 hsmall htau_cl k hk_pos ha0
          (fun j hj ↦ ha_lo j (by omega)) (fun j hj ↦ ha_hi j (by omega))
          (fun j hj ↦ hQ_bdd j (by omega)) (fun j hj ↦ hQ_bilip j (by omega))
          (fun z ↦ hQ_bary k (by omega) z) d hd1 hdM p).2
        have hρp : 0 < treeScale r a (k + 1) p :=
          treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo (k + 1) hmn p))
        set denom := (N : ℝ) * (tauParam N r) ^ d
        set fac := (N : ℝ) * (treeScale r a (k + 1) p) ^ d
        have hden_pos : 0 < denom := by positivity
        have hfac_pos : 0 < fac := by positivity
        have htri : |discreteField r a Q (k + 1) d p| ≤ |fieldSibling r a Q k d p| +
            (N : ℝ) * |discreteField r a Q k d (Fin.init p)| +
            (∑ t ∈ Finset.Icc 1 (M - d), |negBinomCoeff d t| *
              |(N : ℝ) * (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                discreteField r a Q k (d + t) (Fin.init p)|) +
            |fieldEvalRem r a Q M k d p| + |fieldClusterErr r a Q k d p| := by
          rw [lemma_field_decomposition, fieldEvalErr_eq_sum_add_rem r a Q M k d p]
          have h1 := abs_add_le (fieldSibling r a Q k d p +
            (N : ℝ) * discreteField r a Q k d (Fin.init p) +
            ((N : ℝ) * ∑ t ∈ Finset.Icc 1 (M - d), negBinomCoeff d t *
              (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
              discreteField r a Q k (d + t) (Fin.init p) + fieldEvalRem r a Q M k d p))
            (fieldClusterErr r a Q k d p)
          have h2 := abs_add_le (fieldSibling r a Q k d p +
            (N : ℝ) * discreteField r a Q k d (Fin.init p))
            ((N : ℝ) * ∑ t ∈ Finset.Icc 1 (M - d), negBinomCoeff d t *
              (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
              discreteField r a Q k (d + t) (Fin.init p) + fieldEvalRem r a Q M k d p)
          have h3 := abs_add_le (fieldSibling r a Q k d p)
            ((N : ℝ) * discreteField r a Q k d (Fin.init p))
          have h4 := abs_add_le ((N : ℝ) * ∑ t ∈ Finset.Icc 1 (M - d), negBinomCoeff d t *
              (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
              discreteField r a Q k (d + t) (Fin.init p))
            (fieldEvalRem r a Q M k d p)
          have h5 : |(N : ℝ) * ∑ t ∈ Finset.Icc 1 (M - d), negBinomCoeff d t *
                (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                discreteField r a Q k (d + t) (Fin.init p)| ≤
              ∑ t ∈ Finset.Icc 1 (M - d), |negBinomCoeff d t| *
                |(N : ℝ) * (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                  discreteField r a Q k (d + t) (Fin.init p)| := by
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
            rw [show (N : ℝ) * (negBinomCoeff d t *
                  (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                  discreteField r a Q k (d + t) (Fin.init p)) =
                negBinomCoeff d t * ((N : ℝ) *
                  (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                  discreteField r a Q k (d + t) (Fin.init p)) by ring, abs_mul]
          rw [abs_mul, abs_of_pos hNpos] at h3
          linarith
        have hsum_ev : fac * (∑ t ∈ Finset.Icc 1 (M - d), |negBinomCoeff d t| *
              |(N : ℝ) * (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                discreteField r a Q k (d + t) (Fin.init p)|) / denom ≤
            C_nbc * C_exp * tauParam N r * fieldMaxSup r a Q M k := by
          rw [Finset.mul_sum, Finset.sum_div]
          have hterm : ∀ t ∈ Finset.Icc 1 (M - d),
              fac * (|negBinomCoeff d t| *
                |(N : ℝ) * (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                  discreteField r a Q k (d + t) (Fin.init p)|) / denom ≤
                |negBinomCoeff d t| * (C_exp * tauParam N r * fieldMaxSup r a Q M k) :=
              fun t ht ↦ by
            obtain ⟨ht1, htM⟩ := Finset.mem_Icc.mp ht
            rw [show fac * (|negBinomCoeff d t| *
                  |(N : ℝ) * (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                    discreteField r a Q k (d + t) (Fin.init p)|) / denom =
                |negBinomCoeff d t| * (fac * |(N : ℝ) *
                  (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                  discreteField r a Q k (d + t) (Fin.init p)| / denom) by ring]
            refine mul_le_mul_of_nonneg_left ((hev.1 t ht1 htM).trans ?_) (abs_nonneg _)
            have hpow : (tauParam N r) ^ (t + 1) ≤ tauParam N r := by
              simpa using pow_le_pow_of_le_one htau_pos.le htau1 (by omega : 1 ≤ t + 1)
            have hXdt : fieldSup r a Q k (d + t) ≤ fieldMaxSup r a Q M k :=
              fieldSup_le_fieldMaxSup r a Q (by omega) (by omega)
            have hXdt_nn : 0 ≤ fieldSup r a Q k (d + t) := fieldSup_nonneg hr0.le a Q k (d + t)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hCexp_pos.le) hXdt hXdt_nn
              (by positivity)
          have hsub : ∑ t ∈ Finset.Icc 1 (M - d), |negBinomCoeff d t| ≤ C_nbc :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le M d))
              fun _ _ _ ↦ abs_nonneg _).trans
              (Finset.single_le_sum (f := fun j ↦ ∑ t ∈ Finset.Icc 1 M, |negBinomCoeff j t|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_Icc.mpr ⟨hd1, hdM⟩))
          calc _ ≤ (∑ t ∈ Finset.Icc 1 (M - d), |negBinomCoeff d t|) *
                (C_exp * tauParam N r * fieldMaxSup r a Q M k) :=
              (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
            _ ≤ C_nbc * (C_exp * tauParam N r * fieldMaxSup r a Q M k) :=
              mul_le_mul_of_nonneg_right hsub (by positivity)
            _ = C_nbc * C_exp * tauParam N r * fieldMaxSup r a Q M k := by ring
        have h1 : fac * |fieldSibling r a Q k d p| / denom ≤ C_sib :=
          (div_le_iff₀ hden_pos).mpr (by linarith [hloc.1])
        have h2 : fac * ((N : ℝ) * |discreteField r a Q k d (Fin.init p)|) / denom ≤
            C_tr * tauParam N r * fieldMaxSup r a Q M k :=
          (hloc.2 hk_pos).trans (mul_le_mul_of_nonneg_left
            (fieldSup_le_fieldMaxSup r a Q hd1 hdM) (by positivity))
        have h3 : fac * |fieldEvalRem r a Q M k d p| / denom ≤ C_rem :=
          hev.2.trans (mul_le_of_le_one_right hCrem_pos.le (pow_le_one₀ htau_pos.le htau1))
        have h4 : fac * |fieldClusterErr r a Q k d p| / denom ≤ C_cl :=
          hclu.trans (mul_le_of_le_one_right hCcl_pos.le (pow_le_one₀ htau_pos.le htau1))
        have hsc : |scaledDiscreteField r a Q (k + 1) d p| / denom =
            fac * |discreteField r a Q (k + 1) d p| / denom := by
          rw [scaledDiscreteField_def, abs_mul, abs_of_pos hfac_pos]
        rw [hsc]
        have hstep : fac * |discreteField r a Q (k + 1) d p| / denom ≤
            C₀ + C_rec * tauParam N r * fieldMaxSup r a Q M k := by
          have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri hfac_pos.le)
            hden_pos.le
          have hlin : fac * (|fieldSibling r a Q k d p| +
                (N : ℝ) * |discreteField r a Q k d (Fin.init p)| +
                (∑ t ∈ Finset.Icc 1 (M - d), |negBinomCoeff d t| *
                  |(N : ℝ) * (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                    discreteField r a Q k (d + t) (Fin.init p)|) +
                |fieldEvalRem r a Q M k d p| + |fieldClusterErr r a Q k d p|) / denom =
              fac * |fieldSibling r a Q k d p| / denom +
              fac * ((N : ℝ) * |discreteField r a Q k d (Fin.init p)|) / denom +
              fac * (∑ t ∈ Finset.Icc 1 (M - d), |negBinomCoeff d t| *
                |(N : ℝ) * (treePt r a Q (k + 1) p - treePt r a Q k (Fin.init p)) ^ t *
                  discreteField r a Q k (d + t) (Fin.init p)|) / denom +
              fac * |fieldEvalRem r a Q M k d p| / denom +
              fac * |fieldClusterErr r a Q k d p| / denom := by ring
          rw [hlin] at hmul
          have : C₀ + C_rec * tauParam N r * fieldMaxSup r a Q M k =
              C_sib + C_tr * tauParam N r * fieldMaxSup r a Q M k +
              C_nbc * C_exp * tauParam N r * fieldMaxSup r a Q M k + C_rem + C_cl := by
            dsimp only [C₀, C_rec]; ring
          linarith
        have hhalf : C_rec * tauParam N r * fieldMaxSup r a Q M k ≤ (1 / 2) * (2 * C₀) :=
          mul_le_mul htau_rec hih hXk_nn (by norm_num)
        linarith
  intro m hm1 hmn d hd1 hdM p
  have hbd : |scaledDiscreteField r a Q m d p| / ((N : ℝ) * (tauParam N r) ^ d) ≤ 2 * C₀ :=
    ((abs_scaledDiscreteField_div_le_fieldSup r a Q hN1 m d p).trans
      (fieldSup_le_fieldMaxSup r a Q hd1 hdM)).trans (hind m hm1 hmn)
  exact ((div_le_iff₀ (by positivity)).mp hbd).trans_eq (by ring)

end FieldClusterAndMain

end Papers.arxiv_2610_15805
